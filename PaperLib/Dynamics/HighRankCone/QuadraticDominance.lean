module

public import PaperLib.Dynamics.HighRankCone.Cone
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.LinearAlgebra.Matrix.Signature

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.ODE.Gronwall

/-!
# Quadratic Lyapunov-Cone Inequalities, Matrix Inertia Congruence, and Strong Monotonicity

Quadratic linear-matrix-inequality (LMI) and matrix-inertia congruence foundations for smooth
dynamical systems monotone with respect to symmetric quadratic cones
$C^-(Q) = \{x \in \mathbb{R}^n \mid \langle x, Q x\rangle \le 0\}$:

1. **Quadratic Lyapunov-cone inequalities (`Dynamics.QuadConeLMI`)**:
   the symmetric LMI $P A + A^\top P \preceq -2 s P - \sigma I_n$, with inner-product,
   `dotProduct`, convexity, Bochner-integral averaging, index reindexing, and congruence pullback
   lemmas (`Dynamics.QuadConeLMI.congr`).
2. **Real symmetric matrix inertia (`Dynamics.HasMatrixInertia`)**:
   the inertia triple $\mathrm{In}(Q) = (\nu(Q), \zeta(Q), \pi(Q))$ linked to
   `Dynamics.quadraticCone`, positive definiteness, `Matrix.signature`, congruence invariance
   (`Dynamics.HasMatrixInertia.congr`), and block-diagonal / lower-triangular congruences
   (`Dynamics.HasMatrixInertia.fromBlocks_zero`, `Dynamics.HasMatrixInertia.lowerTriangularCongr`).
3. **Time-varying quadratic Lyapunov-cone inequalities (`Dynamics.TimeVaryingQuadConeLMI`) and
   strong cone monotonicity**:
   differential Lyapunov-cone dissipation along nonautonomous linear and convex-domain nonlinear
   ODEs (`Dynamics.mem_interior_quadraticCone_of_timeVaryingQuadConeLMI`,
   `Dynamics.mem_interior_quadraticCone_of_quadConeLMI`,
   `Dynamics.exists_exp_decay_of_quadConeLMI_posDef`,
   `Dynamics.stronglyConeMonotone_of_quadConeLMI_fderiv`,
   `Dynamics.coneStronglyOrdered_of_quadConeLMI_flow`), plus a rank-$1$ $\mathbb{R}^3$ witness
   (`Dynamics.rankOneLMIWitness_spec`).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Dynamics

private lemma toEuclideanLin_mul_apply {l m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    Matrix.toEuclideanLin (A * B) v =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_left_eq_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ)
    (u : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m) :
    inner ℝ (Matrix.toEuclideanLin M u) v =
      inner ℝ u (Matrix.toEuclideanLin Mᵀ v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
    Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-! ### 1. Quadratic Lyapunov-Cone Linear Matrix Inequalities -/

section QuadConeLMISection

/-- Symmetric quadratic Lyapunov-cone LMI $P A + A^\top P \preceq -2 s P - \sigma I_n$ on
$\mathbb{R}^n$, expressed via the Euclidean quadratic form. -/
def QuadConeLMI {n : Type*} [Fintype n] [DecidableEq n]
    (P A : Matrix n n ℝ) (s σ : ℝ) : Prop :=
  ∀ v : EuclideanSpace ℝ n,
    inner ℝ v (Matrix.toEuclideanLin (P * A + Aᵀ * P) v) ≤
      -2 * s * inner ℝ v (Matrix.toEuclideanLin P v) - σ * ‖v‖ ^ 2

theorem quadConeLMI_def {n : Type*} [Fintype n] [DecidableEq n]
    (P A : Matrix n n ℝ) (s σ : ℝ) :
    QuadConeLMI P A s σ =
      (∀ v : EuclideanSpace ℝ n,
        inner ℝ v (Matrix.toEuclideanLin (P * A + Aᵀ * P) v) ≤
          -2 * s * inner ℝ v (Matrix.toEuclideanLin P v) - σ * ‖v‖ ^ 2) :=
  rfl

theorem quadConeLMI_iff {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℝ} {s σ : ℝ} :
    QuadConeLMI P A s σ ↔
      ∀ v : EuclideanSpace ℝ n,
        inner ℝ v (Matrix.toEuclideanLin (P * A + Aᵀ * P) v) ≤
          -2 * s * inner ℝ v (Matrix.toEuclideanLin P v) - σ * ‖v‖ ^ 2 :=
  Iff.rfl

private lemma inner_toEuclideanLin_symm_mul {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.IsHermitian) (A : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    inner ℝ v (Matrix.toEuclideanLin (P * A + Aᵀ * P) v) =
      2 * inner ℝ (Matrix.toEuclideanLin P v) (Matrix.toEuclideanLin A v) := by
  have hsymm : (Matrix.toEuclideanLin P).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hP
  have h1 : inner ℝ v (Matrix.toEuclideanLin (P * A) v) =
      inner ℝ (Matrix.toEuclideanLin P v) (Matrix.toEuclideanLin A v) := by
    rw [toEuclideanLin_mul_apply]
    exact (hsymm v (Matrix.toEuclideanLin A v)).symm
  have h2 : inner ℝ v (Matrix.toEuclideanLin (Aᵀ * P) v) =
      inner ℝ (Matrix.toEuclideanLin P v) (Matrix.toEuclideanLin A v) := by
    rw [toEuclideanLin_mul_apply, ← inner_toEuclideanLin_left_eq_transpose, real_inner_comm]
  rw [map_add, LinearMap.add_apply, inner_add_right, h1, h2]
  ring

/-- Inner-product characterization of `QuadConeLMI` for real symmetric matrices $P$:
$2 \langle P v, A v\rangle \le -2 s \langle v, P v\rangle - \sigma \|v\|^2$. -/
theorem quadConeLMI_iff_inner_mul {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℝ} (hP : P.IsHermitian) {s σ : ℝ} :
    QuadConeLMI P A s σ ↔
      ∀ v : EuclideanSpace ℝ n,
        2 * inner ℝ (Matrix.toEuclideanLin P v) (Matrix.toEuclideanLin A v) ≤
          -2 * s * inner ℝ v (Matrix.toEuclideanLin P v) - σ * ‖v‖ ^ 2 := by
  rw [quadConeLMI_iff]
  refine forall_congr' fun v ↦ ?_
  rw [inner_toEuclideanLin_symm_mul hP A v]

/-- Coordinate `dotProduct` characterization of `QuadConeLMI` on `n → ℝ`. -/
theorem quadConeLMI_iff_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℝ} {s σ : ℝ} :
    QuadConeLMI P A s σ ↔
      ∀ v : n → ℝ,
        v ⬝ᵥ (P * A + Aᵀ * P) *ᵥ v ≤
          -2 * s * (v ⬝ᵥ P *ᵥ v) - σ * (v ⬝ᵥ v) := by
  have hnorm : ∀ w : EuclideanSpace ℝ n,
      ‖w‖ ^ 2 = (WithLp.equiv 2 (n → ℝ) w) ⬝ᵥ (WithLp.equiv 2 (n → ℝ) w) := fun w ↦ by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  have hq : ∀ (M : Matrix n n ℝ) (w : EuclideanSpace ℝ n),
      inner ℝ w (Matrix.toEuclideanLin M w) =
        (WithLp.equiv 2 (n → ℝ) w) ⬝ᵥ M *ᵥ (WithLp.equiv 2 (n → ℝ) w) := fun M w ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [Matrix.toLpLin_apply]
  rw [quadConeLMI_iff]
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · have hw := h ((WithLp.equiv 2 (n → ℝ)).symm v)
    simpa only [hq, hnorm, Equiv.apply_symm_apply] using hw
  · simpa only [hq, hnorm] using h (WithLp.equiv 2 (n → ℝ) w)

/-- Reindexing invariance of `QuadConeLMI` under any finite index equivalence `e : m ≃ n`. -/
theorem quadConeLMI_reindex_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {P A : Matrix m m ℝ} {s σ : ℝ} :
    QuadConeLMI (Matrix.reindex e e P) (Matrix.reindex e e A) s σ ↔ QuadConeLMI P A s σ := by
  rw [quadConeLMI_iff_dotProduct, quadConeLMI_iff_dotProduct]
  have hdot : ∀ (M : Matrix m m ℝ) (v : n → ℝ),
      v ⬝ᵥ (Matrix.reindex e e M) *ᵥ v = (v ∘ e) ⬝ᵥ M *ᵥ (v ∘ e) := fun M v ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← e.sum_comp]
    simp
  have hnorm : ∀ v : n → ℝ, v ⬝ᵥ v = (v ∘ e) ⬝ᵥ (v ∘ e) := fun v ↦ by
    simp only [dotProduct]
    exact (e.sum_comp fun i ↦ v i * v i).symm
  have hmat : Matrix.reindex e e P * Matrix.reindex e e A +
      (Matrix.reindex e e A)ᵀ * Matrix.reindex e e P =
      Matrix.reindex e e (P * A + Aᵀ * P) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hmat]
  refine ⟨fun h u ↦ ?_, fun h v ↦ ?_⟩
  · have hu := h (u ∘ e.symm)
    simpa only [hdot, hnorm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hu
  · simpa only [hdot, hnorm] using h (v ∘ e)

theorem QuadConeLMI.mono_sigma {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℝ} {s σ₁ σ₂ : ℝ}
    (h : QuadConeLMI P A s σ₁) (hσ : σ₂ ≤ σ₁) : QuadConeLMI P A s σ₂ := by
  rw [quadConeLMI_iff] at h ⊢
  intro v
  have hv := h v
  have hsq : σ₂ * ‖v‖ ^ 2 ≤ σ₁ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hσ (sq_nonneg _)
  linarith

theorem QuadConeLMI.add {n : Type*} [Fintype n] [DecidableEq n]
    {P A₁ A₂ : Matrix n n ℝ} {s₁ s₂ σ₁ σ₂ : ℝ}
    (h₁ : QuadConeLMI P A₁ s₁ σ₁) (h₂ : QuadConeLMI P A₂ s₂ σ₂) :
    QuadConeLMI P (A₁ + A₂) (s₁ + s₂) (σ₁ + σ₂) := by
  rw [quadConeLMI_iff] at h₁ h₂ ⊢
  intro v
  have hmat : P * (A₁ + A₂) + (A₁ + A₂)ᵀ * P =
      (P * A₁ + A₁ᵀ * P) + (P * A₂ + A₂ᵀ * P) := by
    rw [Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul]
    abel
  rw [hmat, map_add, LinearMap.add_apply, inner_add_right]
  have hv₁ := h₁ v
  have hv₂ := h₂ v
  linarith

theorem QuadConeLMI.smul_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℝ} {c s σ : ℝ}
    (hc : 0 ≤ c) (h : QuadConeLMI P A s σ) :
    QuadConeLMI P (c • A) (c * s) (c * σ) := by
  rw [quadConeLMI_iff] at h ⊢
  intro v
  have hmat : P * (c • A) + (c • A)ᵀ * P = c • (P * A + Aᵀ * P) := by
    rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, smul_add]
  rw [hmat, map_smul, LinearMap.smul_apply, real_inner_smul_right]
  have hv := mul_le_mul_of_nonneg_left (h v) hc
  linarith

private lemma toEuclideanLin_intervalIntegral {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n]
    (F : ℝ → Matrix m n ℝ) {a b : ℝ} (hF : ContinuousOn F (uIcc a b))
    (v : EuclideanSpace ℝ n) :
    Matrix.toEuclideanLin (∫ r in a..b, F r) v =
      ∫ r in a..b, Matrix.toEuclideanLin (F r) v := by
  let L : Matrix m n ℝ →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ Matrix.toEuclideanLin M v
        map_add' := fun M₁ M₂ ↦ by simp
        map_smul' := fun c M ↦ by simp }
  exact (L.intervalIntegral_comp_comm
    (hF.integrableOn_uIcc (μ := volume)).intervalIntegrable).symm

/-- **Bochner integral averaging of `QuadConeLMI`**: if $P$ is fixed and $A : \mathbb{R} \to
M_n(\mathbb{R})$ is continuous on $[0, 1]$ with `QuadConeLMI P (A r) s σ` for all $r \in [0, 1]$,
then $\int_0^1 A(r)\,dr$ satisfies `QuadConeLMI P (∫ r in 0..1, A r) s σ`. -/
theorem QuadConeLMI.integral_Icc {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} {A : ℝ → Matrix n n ℝ} {s σ : ℝ}
    (hA_cont : ContinuousOn A (Icc (0 : ℝ) 1))
    (hA : ∀ r ∈ Icc (0 : ℝ) 1, QuadConeLMI P (A r) s σ) :
    QuadConeLMI P (∫ r in (0 : ℝ)..1, A r) s σ := by
  rw [quadConeLMI_iff]
  intro v
  have hAu : ContinuousOn A (uIcc (0 : ℝ) 1) := by simpa [uIcc_of_le zero_le_one] using hA_cont
  let transCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := fun M₁ M₂ ↦ Matrix.transpose_add M₁ M₂
        map_smul' := fun c M ↦ Matrix.transpose_smul c M }
  have hAu_trans : ContinuousOn (fun r ↦ (A r)ᵀ) (uIcc (0 : ℝ) 1) :=
    transCLM.continuous.comp_continuousOn hAu
  have hF : ContinuousOn (fun r ↦ P * A r + (A r)ᵀ * P) (uIcc (0 : ℝ) 1) :=
    (continuousOn_const.mul hAu).add (hAu_trans.mul continuousOn_const)
  have hint_eq : P * (∫ r in (0 : ℝ)..1, A r) + (∫ r in (0 : ℝ)..1, A r)ᵀ * P =
      ∫ r in (0 : ℝ)..1, (P * A r + (A r)ᵀ * P) := by
    let mulL : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ P * M
          map_add' := fun M₁ M₂ ↦ Matrix.mul_add P M₁ M₂
          map_smul' := fun c M ↦ Matrix.mul_smul P c M }
    let mulR : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ Mᵀ * P
          map_add' := fun M₁ M₂ ↦ by rw [Matrix.transpose_add, Matrix.add_mul]
          map_smul' := fun c M ↦ by ext i j; simp }
    have hAu_int : IntervalIntegrable A volume 0 1 :=
      (hAu.integrableOn_uIcc (μ := volume)).intervalIntegrable
    have h1 := mulL.intervalIntegral_comp_comm hAu_int
    have h2 := mulR.intervalIntegral_comp_comm hAu_int
    have h3 := intervalIntegral.integral_add
      (mulL.continuous.comp_continuousOn hAu |>.integrableOn_uIcc (μ := volume)).intervalIntegrable
      (mulR.continuous.comp_continuousOn hAu |>.integrableOn_uIcc (μ := volume)).intervalIntegrable
    dsimp [mulL, mulR] at h1 h2 h3
    rw [h1, h2] at h3
    exact h3.symm
  rw [hint_eq, toEuclideanLin_intervalIntegral _ hF v]
  let innerL : EuclideanSpace ℝ n →L[ℝ] ℝ := innerSL ℝ v
  have hlin_cont : ContinuousOn
      (fun r ↦ Matrix.toEuclideanLin (P * A r + (A r)ᵀ * P) v) (uIcc (0 : ℝ) 1) := by
    simpa [Matrix.toEuclideanCLM_apply] using
      (Matrix.continuous_toEuclideanCLM.comp_continuousOn hF).clm_apply continuousOn_const
  have h4 := innerL.intervalIntegral_comp_comm
    (hlin_cont.integrableOn_uIcc (μ := volume)).intervalIntegrable
  dsimp [innerL] at h4
  rw [← h4]
  have hind_cont : ContinuousOn
      (fun r ↦ inner ℝ v (Matrix.toEuclideanLin (P * A r + (A r)ᵀ * P) v)) (uIcc (0 : ℝ) 1) :=
    continuous_inner.comp_continuousOn (continuousOn_const.prodMk hlin_cont)
  have hle : ∫ r in (0 : ℝ)..1,
      inner ℝ v (Matrix.toEuclideanLin (P * A r + (A r)ᵀ * P) v) ≤
      ∫ _ in (0 : ℝ)..1,
        (-2 * s * inner ℝ v (Matrix.toEuclideanLin P v) - σ * ‖v‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hind_cont.integrableOn_uIcc (μ := volume)).intervalIntegrable
      intervalIntegrable_const fun r hr ↦ hA r hr v
  simpa using hle

/-- Congruence pullback of `QuadConeLMI` under an invertible change of coordinates $T$:
if $P (T^{-1} M T) + (T^{-1} M T)^\top P \preceq -2 s P - \sigma I_n$, then
$\tilde{P} = T^{-\top} P T^{-1}$ satisfies `QuadConeLMI \tilde{P} M s (\sigma / (\|T\| + 1)^2)`. -/
theorem QuadConeLMI.congr {n : Type*} [Fintype n] [DecidableEq n]
    {P M T : Matrix n n ℝ} {s σ : ℝ}
    (hT : IsUnit T.det) (hσ : 0 ≤ σ)
    (hLMI : QuadConeLMI P (T⁻¹ * M * T) s σ) :
    QuadConeLMI (T⁻¹ᵀ * P * T⁻¹) M s
      (σ / (‖Matrix.toEuclideanCLM (𝕜 := ℝ) T‖ + 1) ^ 2) := by
  rw [quadConeLMI_iff] at hLMI ⊢
  intro v
  set u : EuclideanSpace ℝ n := Matrix.toEuclideanLin T⁻¹ v
  have hTu : Matrix.toEuclideanLin T u = v := by
    rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hT]
    ext i
    simp
  have hv_norm : ‖v‖ ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℝ) T‖ + 1) * ‖u‖ := by
    rw [← hTu]
    have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) T u‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) T‖ * ‖u‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) T‖ * ‖u‖ ≤
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) T‖ + 1) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    simpa [Matrix.toEuclideanCLM_apply] using hle.trans h1
  have hpos_den : 0 < (‖Matrix.toEuclideanCLM (𝕜 := ℝ) T‖ + 1) ^ 2 := by positivity
  have hP_eq : inner ℝ v (Matrix.toEuclideanLin (T⁻¹ᵀ * P * T⁻¹) v) =
      inner ℝ u (Matrix.toEuclideanLin P u) := by
    simpa [u, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.inner_toEuclideanLin_toEuclideanLin T⁻¹ P v).symm
  have hPM_eq :
      inner ℝ v (Matrix.toEuclideanLin ((T⁻¹ᵀ * P * T⁻¹) * M + Mᵀ * (T⁻¹ᵀ * P * T⁻¹)) v) =
      inner ℝ u (Matrix.toEuclideanLin (P * (T⁻¹ * M * T) + (T⁻¹ * M * T)ᵀ * P) u) := by
    have hTinv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT
    have hmat : (T⁻¹ᵀ * P * T⁻¹) * M + Mᵀ * (T⁻¹ᵀ * P * T⁻¹) =
        T⁻¹ᵀ * (P * (T⁻¹ * M * T) + (T⁻¹ * M * T)ᵀ * P) * T⁻¹ := by
      calc (T⁻¹ᵀ * P * T⁻¹) * M + Mᵀ * (T⁻¹ᵀ * P * T⁻¹)
          = (T⁻¹ᵀ * P * T⁻¹) * (M * (T * T⁻¹)) + (T * T⁻¹)ᵀ * Mᵀ * (T⁻¹ᵀ * P * T⁻¹) := by
            rw [hTinv, Matrix.mul_one, Matrix.transpose_one, Matrix.one_mul]
        _ = T⁻¹ᵀ * (P * (T⁻¹ * M * T) + (T⁻¹ * M * T)ᵀ * P) * T⁻¹ := by
            simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [hmat]
    simpa [u, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.inner_toEuclideanLin_toEuclideanLin T⁻¹
        (P * (T⁻¹ * M * T) + (T⁻¹ * M * T)ᵀ * P) v).symm
  rw [hPM_eq, hP_eq]
  have hu := hLMI u
  have hv_sq : ‖v‖ ^ 2 ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℝ) T‖ + 1) ^ 2 * ‖u‖ ^ 2 := by
    nlinarith [norm_nonneg v, norm_nonneg u]
  have hdiv : σ / (‖Matrix.toEuclideanCLM (𝕜 := ℝ) T‖ + 1) ^ 2 * ‖v‖ ^ 2 ≤ σ * ‖u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos_den]
    have h1 := mul_le_mul_of_nonneg_left hv_sq hσ
    linarith
  linarith

end QuadConeLMISection

/-! ### 2. Real Symmetric Matrix Inertia, Congruence, and Quadratic Cones -/

section MatrixInertiaSection

/-- A real $n \times n$ matrix $Q$ has inertia $(\mathrm{neg}, \mathrm{nzero}, \mathrm{pos})$ if $Q$
is symmetric (`Q.IsHermitian`) with $\mathrm{neg}$ strictly negative, $\mathrm{nzero}$ zero, and
$\mathrm{pos}$ strictly positive eigenvalues (counted with algebraic/spectral multiplicity). -/
def HasMatrixInertia {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (neg nzero pos : ℕ) : Prop :=
  ∃ hQ : Q.IsHermitian,
    Fintype.card {i : Fin n // hQ.eigenvalues i < 0} = neg ∧
    Fintype.card {i : Fin n // hQ.eigenvalues i = 0} = nzero ∧
    Fintype.card {i : Fin n // 0 < hQ.eigenvalues i} = pos

theorem hasMatrixInertia_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (neg nzero pos : ℕ) :
    HasMatrixInertia Q neg nzero pos =
      (∃ hQ : Q.IsHermitian,
        Fintype.card {i : Fin n // hQ.eigenvalues i < 0} = neg ∧
        Fintype.card {i : Fin n // hQ.eigenvalues i = 0} = nzero ∧
        Fintype.card {i : Fin n // 0 < hQ.eigenvalues i} = pos) :=
  rfl

theorem hasMatrixInertia_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {neg nzero pos : ℕ} :
    HasMatrixInertia Q neg nzero pos ↔
      ∃ hQ : Q.IsHermitian,
        Fintype.card {i : Fin n // hQ.eigenvalues i < 0} = neg ∧
        Fintype.card {i : Fin n // hQ.eigenvalues i = 0} = nzero ∧
        Fintype.card {i : Fin n // 0 < hQ.eigenvalues i} = pos :=
  Iff.rfl

theorem HasMatrixInertia.isHermitian {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {neg nzero pos : ℕ}
    (h : HasMatrixInertia Q neg nzero pos) : Q.IsHermitian :=
  h.1

private lemma card_eigenvalues_partition {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) :
    Fintype.card {i : Fin n // hQ.eigenvalues i < 0} +
      Fintype.card {i : Fin n // hQ.eigenvalues i = 0} +
      Fintype.card {i : Fin n // 0 < hQ.eigenvalues i} = n := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i ↦ hQ.eigenvalues i < 0)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun i : Fin n ↦ ¬ hQ.eigenvalues i < 0))
    (fun i ↦ hQ.eigenvalues i = 0)
  have hfilt : (Finset.univ.filter (fun i : Fin n ↦ ¬ hQ.eigenvalues i < 0)).filter
      (fun i ↦ hQ.eigenvalues i = 0) =
      Finset.univ.filter (fun i : Fin n ↦ hQ.eigenvalues i = 0) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hi; linarith
  have hpos : (Finset.univ.filter (fun i : Fin n ↦ ¬ hQ.eigenvalues i < 0)).filter
      (fun i ↦ ¬ hQ.eigenvalues i = 0) =
      Finset.univ.filter (fun i : Fin n ↦ 0 < hQ.eigenvalues i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2),
      fun h ↦ ⟨not_lt.mpr h.le, h.ne'⟩⟩
  rw [hfilt, hpos] at h2
  rw [Finset.card_fin] at h1
  simp only [Fintype.card_subtype]
  omega

theorem HasMatrixInertia.sum_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {neg nzero pos : ℕ}
    (h : HasMatrixInertia Q neg nzero pos) : neg + nzero + pos = n := by
  rcases h with ⟨hQ, hneg, hzero, hpos⟩
  rw [← hneg, ← hzero, ← hpos]
  exact card_eigenvalues_partition hQ

theorem HasMatrixInertia.isUnit_det {n p : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (h : HasMatrixInertia Q p 0 (n - p)) : IsUnit Q.det :=
  have := h.sum_eq; isUnit_det_of_card_neg_pos (by omega) h.1 h.2.1 h.2.2.2

theorem HasMatrixInertia.isKCone {n p : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hp1 : 1 ≤ p) (h : HasMatrixInertia Q p 0 (n - p)) :
    IsKCone p (quadraticCone Q) :=
  have := h.sum_eq; isKCone_quadraticCone hp1 (by omega) h.1 h.2.1 h.2.2.2

theorem HasMatrixInertia.isKSolid {n p : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hp1 : 1 ≤ p) (h : HasMatrixInertia Q p 0 (n - p)) :
    IsKSolid p (quadraticCone Q) :=
  have := h.sum_eq; isKSolid_quadraticCone hp1 (by omega) h.1 h.2.1 h.2.2.2

theorem HasMatrixInertia.isComplementedCone {n p : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (h : HasMatrixInertia Q p 0 (n - p)) :
    IsComplementedCone p (quadraticCone Q) :=
  have := h.sum_eq; isComplementedCone_quadraticCone (by omega) h.1 h.2.2.2

theorem HasMatrixInertia.interior_quadraticCone_eq {n p : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hpn : p < n) (h : HasMatrixInertia Q p 0 (n - p)) :
    interior (quadraticCone Q) =
      {x : EuclideanSpace ℝ (Fin n) | inner ℝ x (Matrix.toEuclideanLin Q x) < 0} :=
  interior_quadraticCone_eq_of_lt hpn h.1 h.2.1 h.2.2.2

/-- A real symmetric $n \times n$ matrix $Q$ with inertia $(0, 0, n)$ is positive definite:
$\langle x, Q x\rangle > 0$ for all $x \neq 0$ and $\langle x, Q x\rangle \ge 0$ for all $x$. -/
theorem HasMatrixInertia.posDef_inner_pos {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (h : HasMatrixInertia Q 0 0 n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < inner ℝ x (Matrix.toEuclideanLin Q x) := by
  have hunit := (by simpa using h : HasMatrixInertia Q 0 0 (n - 0)).isUnit_det
  rcases h with ⟨hQ, hneg, _, _⟩
  obtain ⟨_, Hc, hrank, hinter⟩ := isComplementedCone_quadraticCone_of_isUnit_det hQ hunit hneg
  rw [finrank_euclideanSpace_fin, add_zero] at hrank
  have hHc : Hc = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa [finrank_euclideanSpace_fin] using hrank)
  by_contra! hle
  have hx_mem : x ∈ quadraticCone Q := mem_quadraticCone_iff.mpr hle
  rw [show quadraticCone Q = ({0} : Set (EuclideanSpace ℝ (Fin n))) by simpa [hHc] using hinter,
    mem_singleton_iff] at hx_mem
  exact hx hx_mem

theorem HasMatrixInertia.posDef_inner_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (h : HasMatrixInertia Q 0 0 n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ inner ℝ x (Matrix.toEuclideanLin Q x) := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (h.posDef_inner_pos hx).le

/-- Inertia of a real diagonal matrix `Matrix.diagonal d` counted directly from the signs of `d`. -/
theorem hasMatrixInertia_diagonal {n : ℕ} (d : Fin n → ℝ) :
    HasMatrixInertia (Matrix.diagonal d)
      (Finset.univ.filter (fun i ↦ d i < 0)).card
      (Finset.univ.filter (fun i ↦ d i = 0)).card
      (Finset.univ.filter (fun i ↦ 0 < d i)).card :=
  ⟨Matrix.isHermitian_diagonal d,
    by rw [card_eigenvalues_diagonal d (· < 0), Fintype.card_subtype],
    by rw [card_eigenvalues_diagonal d (· = 0), Fintype.card_subtype],
    by rw [card_eigenvalues_diagonal d (0 < ·), Fintype.card_subtype]⟩

private lemma signature_eq_card_pos_sub_neg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) :
    Matrix.signature Q =
      (Fintype.card {i : Fin n // 0 < hQ.eigenvalues i} : ℤ) -
        (Fintype.card {i : Fin n // hQ.eigenvalues i < 0} : ℤ) := by
  classical
  let U : Matrix (Fin n) (Fin n) ℝ := (hQ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUU : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hQ.eigenvectorUnitary.prop
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hdetU : IsUnit U.det := by
    have hdet1 : U.det * U.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hUU
    exact ⟨⟨U.det, U.det, hdet1, hdet1⟩, rfl⟩
  have hspec : Q = U * Matrix.diagonal hQ.eigenvalues * Uᵀ := by
    have h := hQ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have h1 : Matrix.signature Q = Matrix.signature (Matrix.diagonal hQ.eigenvalues) := by
    conv_lhs => rw [hspec]
    exact Matrix.signature_congr hdetU _
  rw [h1, Matrix.signature_diagonal]
  set sPos := Finset.univ.filter (fun i : Fin n ↦ 0 < hQ.eigenvalues i)
  set sNeg := Finset.univ.filter (fun i : Fin n ↦ hQ.eigenvalues i < 0)
  have hsum : (∑ i : Fin n, if 0 < hQ.eigenvalues i then (1 : ℤ)
      else if hQ.eigenvalues i < 0 then -1 else 0) =
      (sPos.card : ℤ) - (sNeg.card : ℤ) := by
    have hsplit : ∀ i : Fin n,
        (if 0 < hQ.eigenvalues i then (1 : ℤ) else if hQ.eigenvalues i < 0 then -1 else 0) =
        (if 0 < hQ.eigenvalues i then (1 : ℤ) else 0) -
          (if hQ.eigenvalues i < 0 then (1 : ℤ) else 0) := fun i ↦ by
      rcases lt_trichotomy (hQ.eigenvalues i) 0 with h | h | h
      · simp [h, asymm h]
      · simp [h]
      · simp [h, h.not_gt]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_boole]
    simp [sPos, sNeg]
  simpa [sPos, sNeg, Fintype.card_subtype] using hsum

/-- Determining real symmetric matrix inertia `(p, 0, n - p)` from invertibility and
`Matrix.signature`. -/
theorem HasMatrixInertia.of_signature {n p : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (hdet : IsUnit Q.det) (hp : p ≤ n)
    (hsig : Matrix.signature Q = ((n - p : ℕ) : ℤ) - (p : ℤ)) :
    HasMatrixInertia Q p 0 (n - p) := by
  have hdet_ne : Q.det ≠ 0 := hdet.ne_zero
  rw [hQ.det_eq_prod_eigenvalues] at hdet_ne
  have hne : ∀ i : Fin n, hQ.eigenvalues i ≠ 0 := fun i ↦
    (Finset.prod_ne_zero_iff.mp hdet_ne) i (Finset.mem_univ i)
  have hzero : Fintype.card {i : Fin n // hQ.eigenvalues i = 0} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ hne i hi⟩
  have hpart := card_eigenvalues_partition hQ
  rw [hzero, add_zero] at hpart
  have hsig_eq := signature_eq_card_pos_sub_neg hQ
  rw [hsig] at hsig_eq
  have hneg_eq : Fintype.card {i : Fin n // hQ.eigenvalues i < 0} = p := by omega
  have hpos_eq : Fintype.card {i : Fin n // 0 < hQ.eigenvalues i} = n - p := by omega
  exact ⟨hQ, hneg_eq, hzero, hpos_eq⟩

/-- **Congruence invariance of matrix inertia**: if $\det S \neq 0$, then $S^\top Q S$ has the exact
same inertia $(p, 0, n - p)$ as $Q$. -/
theorem HasMatrixInertia.congr {n p : ℕ} {Q S : Matrix (Fin n) (Fin n) ℝ}
    (hQ : HasMatrixInertia Q p 0 (n - p)) (hS : IsUnit S.det) :
    HasMatrixInertia (Sᵀ * Q * S) p 0 (n - p) := by
  obtain ⟨hQ_sym, hneg, _, hpos⟩ := hQ
  have hp : p ≤ n := by
    have := card_eigenvalues_partition hQ_sym
    omega
  have hunitQ : IsUnit Q.det := by
    have hpart := card_eigenvalues_partition hQ_sym
    exact isUnit_det_of_card_neg_pos (by omega) hQ_sym hneg hpos
  have hsymm : (Sᵀ * Q * S).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial (A := Q), hQ_sym.eq]
  have hdet : IsUnit (Sᵀ * Q * S).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hS.mul hunitQ).mul hS
  have hsig : Matrix.signature (Sᵀ * Q * S) = ((n - p : ℕ) : ℤ) - (p : ℤ) := by
    have hST : IsUnit (Sᵀ).det := by simpa using hS
    have h1 : Matrix.signature (Sᵀ * Q * S) = Matrix.signature Q := by
      simpa using Matrix.signature_congr hST Q
    rw [h1, signature_eq_card_pos_sub_neg hQ_sym, hneg, hpos]
  exact HasMatrixInertia.of_signature hsymm hdet hp hsig

/-- **Block-diagonal additivity of matrix inertia**: if $\mathrm{In}(P_r) = (p, 0, n_r - p)$ and
$\mathrm{In}(P_f) = (0, 0, n_f)$, then $\mathrm{In}(\mathrm{diag}(P_r, P_f)) =
(p, 0, n_r + n_f - p)$. -/
theorem HasMatrixInertia.fromBlocks_zero {n_r n_f p : ℕ}
    {P_r : Matrix (Fin n_r) (Fin n_r) ℝ} {P_f : Matrix (Fin n_f) (Fin n_f) ℝ}
    (hPr : HasMatrixInertia P_r p 0 (n_r - p)) (hPf : HasMatrixInertia P_f 0 0 n_f) :
    let e : Fin n_r ⊕ Fin n_f ≃ Fin (n_r + n_f) := finSumFinEquiv
    HasMatrixInertia (Matrix.reindex e e (Matrix.fromBlocks P_r 0 0 P_f))
      p 0 (n_r + n_f - p) := by
  classical
  intro e
  set P := Matrix.fromBlocks P_r 0 0 P_f
  set Q : Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ := Matrix.reindex e e P
  obtain ⟨hPr_sym, hneg_r, _, hpos_r⟩ := hPr
  obtain ⟨hPf_sym, hneg_f, _, hpos_f⟩ := hPf
  have hp_nr : p ≤ n_r := by
    have := card_eigenvalues_partition hPr_sym
    omega
  have hQ_symm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Q, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    rcases e.symm i with a | a <;> rcases e.symm j with b | b <;> simp [P]
    · simpa using (congrFun (congrFun hPr_sym.eq b) a).symm
    · simpa using (congrFun (congrFun hPf_sym.eq b) a).symm
  have hP_det : IsUnit P.det := by
    rw [Matrix.det_fromBlocks_zero₁₂]
    have hpart_r := card_eigenvalues_partition hPr_sym
    have hpart_f := card_eigenvalues_partition hPf_sym
    exact (isUnit_det_of_card_neg_pos (by omega) hPr_sym hneg_r hpos_r).mul
      (isUnit_det_of_card_neg_pos (by omega) hPf_sym hneg_f hpos_f)
  have hQ_det : IsUnit Q.det := by
    have hdet : Q.det = P.det := Matrix.det_reindex_self e P
    rwa [hdet]
  have hQ_sig : Matrix.signature Q = (((n_r + n_f) - p : ℕ) : ℤ) - (p : ℤ) := by
    have hre : Q = P.submatrix e.symm e.symm := rfl
    rw [hre, Matrix.signature_submatrix_equiv_self, Matrix.signature_fromBlocks_zero,
      signature_eq_card_pos_sub_neg hPr_sym, signature_eq_card_pos_sub_neg hPf_sym,
      hneg_r, hpos_r, hneg_f, hpos_f]
    omega
  exact HasMatrixInertia.of_signature hQ_symm hQ_det (by omega) hQ_sig

/-- Lower-triangular block matrix $T_{\mathrm{inv}} = \begin{bmatrix} I_{n_r} & 0 \\ L & I_{n_f}
\end{bmatrix}$ has determinant $1$ and preserves inertia $(p, 0, n_r + n_f - p)$ of
$\mathrm{diag}(P_r, P_f)$ under congruence. -/
theorem HasMatrixInertia.lowerTriangularCongr {n_r n_f p : ℕ}
    {P_r : Matrix (Fin n_r) (Fin n_r) ℝ} {P_f : Matrix (Fin n_f) (Fin n_f) ℝ}
    (hPr : HasMatrixInertia P_r p 0 (n_r - p)) (hPf : HasMatrixInertia P_f 0 0 n_f)
    (L : Matrix (Fin n_f) (Fin n_r) ℝ) :
    let e : Fin n_r ⊕ Fin n_f ≃ Fin (n_r + n_f) := finSumFinEquiv
    let T_inv : Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ :=
      Matrix.reindex e e (Matrix.fromBlocks 1 0 L 1)
    let P_blk : Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ :=
      Matrix.reindex e e (Matrix.fromBlocks P_r 0 0 P_f)
    IsUnit T_inv.det ∧ HasMatrixInertia (T_invᵀ * P_blk * T_inv) p 0 (n_r + n_f - p) := by
  intro e T_inv P_blk
  have hdet : IsUnit T_inv.det := by
    have hd : T_inv.det = (Matrix.fromBlocks (1 : Matrix (Fin n_r) (Fin n_r) ℝ) 0 L
        (1 : Matrix (Fin n_f) (Fin n_f) ℝ)).det :=
      Matrix.det_reindex_self e _
    rw [hd, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one (n := Fin n_r), Matrix.det_one, one_mul]
    exact isUnit_one
  exact ⟨hdet, (HasMatrixInertia.fromBlocks_zero hPr hPf).congr hdet⟩

end MatrixInertiaSection

/-! ### 3. Time-Varying Quadratic Cones, Strong Monotonicity, and Exponential Stability -/

section MonotonicityTheorems

/-- Differential Lyapunov-cone dissipation $\dot P(t) + P(t) M(t) + M(t)^\top P(t) \preceq
-2 \lambda P(t) - \sigma I_n$ on $[t_0, \infty)$ for a time-varying family of symmetric matrices
$P(t)$. -/
def TimeVaryingQuadConeLMI {n : ℕ} (P P' M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t₀ lam σ : ℝ) : Prop :=
  ∀ t ∈ Ici t₀,
    (P t).IsHermitian ∧
    HasDerivWithinAt P (P' t) (Ici t₀) t ∧
    ∀ v : EuclideanSpace ℝ (Fin n),
      inner ℝ v (Matrix.toEuclideanLin (P' t + P t * M t + (M t)ᵀ * P t) v) ≤
        -2 * lam * inner ℝ v (Matrix.toEuclideanLin (P t) v) - σ * ‖v‖ ^ 2

theorem timeVaryingQuadConeLMI_def {n : ℕ} (P P' M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t₀ lam σ : ℝ) :
    TimeVaryingQuadConeLMI P P' M t₀ lam σ =
      (∀ t ∈ Ici t₀,
        (P t).IsHermitian ∧
        HasDerivWithinAt P (P' t) (Ici t₀) t ∧
        ∀ v : EuclideanSpace ℝ (Fin n),
          inner ℝ v (Matrix.toEuclideanLin (P' t + P t * M t + (M t)ᵀ * P t) v) ≤
            -2 * lam * inner ℝ v (Matrix.toEuclideanLin (P t) v) - σ * ‖v‖ ^ 2) :=
  rfl

theorem timeVaryingQuadConeLMI_iff {n : ℕ} {P P' M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {t₀ lam σ : ℝ} :
    TimeVaryingQuadConeLMI P P' M t₀ lam σ ↔
      ∀ t ∈ Ici t₀,
        (P t).IsHermitian ∧
        HasDerivWithinAt P (P' t) (Ici t₀) t ∧
        ∀ v : EuclideanSpace ℝ (Fin n),
          inner ℝ v (Matrix.toEuclideanLin (P' t + P t * M t + (M t)ᵀ * P t) v) ≤
            -2 * lam * inner ℝ v (Matrix.toEuclideanLin (P t) v) - σ * ‖v‖ ^ 2 :=
  Iff.rfl

private lemma hasDerivWithinAt_quadForm_timeVarying {n : ℕ}
    {P P' M : ℝ → Matrix (Fin n) (Fin n) ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ t : ℝ}
    (hP_deriv : HasDerivWithinAt P (P' t) (Ici t₀) t)
    (hy_deriv : HasDerivWithinAt y (Matrix.toEuclideanLin (M t) (y t)) (Ici t₀) t) :
    HasDerivWithinAt (fun s ↦ inner ℝ (y s) (Matrix.toEuclideanLin (P s) (y s)))
      (inner ℝ (y t) (Matrix.toEuclideanLin (P' t + P t * M t + (M t)ᵀ * P t) (y t)))
      (Ici t₀) t := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.toEuclideanCLM (𝕜 := ℝ)
        map_add' := fun A B ↦ map_add _ A B
        map_smul' := fun c A ↦ map_smul _ c A }
  have hCLM : HasDerivWithinAt (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (P s))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (P' t)) (Ici t₀) t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t hP_deriv
  have hPy : HasDerivWithinAt (fun s ↦ Matrix.toEuclideanLin (P s) (y s))
      (Matrix.toEuclideanLin (P' t) (y t) +
        Matrix.toEuclideanLin (P t) (Matrix.toEuclideanLin (M t) (y t))) (Ici t₀) t := by
    simpa [Matrix.toEuclideanCLM_apply] using hCLM.clm_apply hy_deriv
  have hquad := HasDerivWithinAt.inner ℝ hy_deriv hPy
  refine hquad.congr_deriv ?_
  have hsymm : inner ℝ (Matrix.toEuclideanLin (M t) (y t)) (Matrix.toEuclideanLin (P t) (y t)) =
      inner ℝ (y t) (Matrix.toEuclideanLin ((M t)ᵀ * P t) (y t)) := by
    rw [toEuclideanLin_mul_apply, inner_toEuclideanLin_left_eq_transpose]
  have hmul : Matrix.toEuclideanLin (P t) (Matrix.toEuclideanLin (M t) (y t)) =
      Matrix.toEuclideanLin (P t * M t) (y t) :=
    (toEuclideanLin_mul_apply (P t) (M t) (y t)).symm
  rw [hsymm, hmul, inner_add_right]
  simp only [map_add, LinearMap.add_apply, inner_add_right]

private lemma linear_ode_ne_zero_of_ne_zero {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ t : ℝ}
    (hM_cont : ContinuousOn M (Icc t₀ t))
    (hy_deriv : ∀ τ ∈ Icc t₀ t,
      HasDerivWithinAt y (Matrix.toEuclideanLin (M τ) (y τ)) (Icc t₀ t) τ)
    (hy0 : y t₀ ≠ 0) :
    ∀ τ ∈ Icc t₀ t, y τ ≠ 0 := by
  intro τ hτ hyτ
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Matrix.continuous_toEuclideanCLM.comp_continuousOn hM_cont)
  have hbound : ∀ s ∈ Icc t₀ t, ‖Matrix.toEuclideanLin (M s) (y s)‖ ≤ max K 0 * ‖y s‖ := by
    intro s hs
    have h1 : ‖Matrix.toEuclideanLin (M s) (y s)‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M s)‖ * ‖y s‖ :=
      ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) (M s)) (y s)
    have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M s)‖ ≤ max K 0 :=
      (hK s hs).trans (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hy_deriv hbound hτ hyτ
    t₀ ⟨le_rfl, hτ.1.trans hτ.2⟩
  exact hy0 hzero

/-- **Exponential quadratic Lyapunov dissipation and strong cone monotonicity (time-varying)**:
if $P, M$ satisfy `TimeVaryingQuadConeLMI P P' M t₀ lam σ` with $M$ continuous and $\sigma > 0$,
then along any forward solution $y'(t) = M(t) y(t)$ on $[t_0, \infty)$:
1. $t \mapsto e^{2\lambda (t - t_0)} \langle y(t), P(t) y(t)\rangle$ is antitone on $[t_0, \infty)$
   (and strictly decreasing whenever $y(t_0) \neq 0$);
2. if $y(t_0) \in C^-(P(t_0)) \setminus \{0\}$, then $y(t) \in \mathrm{int}(C^-(P(t)))$ for
   every $t > t_0$. -/
theorem mem_interior_quadraticCone_of_timeVaryingQuadConeLMI {n : ℕ}
    {P P' M : ℝ → Matrix (Fin n) (Fin n) ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    {t₀ lam σ : ℝ} (hσ : 0 < σ)
    (hLMI : TimeVaryingQuadConeLMI P P' M t₀ lam σ)
    (hM_cont : ContinuousOn M (Ici t₀))
    (hy_deriv : ∀ t ∈ Ici t₀,
      HasDerivWithinAt y (Matrix.toEuclideanLin (M t) (y t)) (Ici t₀) t) :
    (∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ →
      Real.exp (2 * lam * (t₂ - t₀)) * inner ℝ (y t₂) (Matrix.toEuclideanLin (P t₂) (y t₂)) ≤
        Real.exp (2 * lam * (t₁ - t₀)) * inner ℝ (y t₁) (Matrix.toEuclideanLin (P t₁) (y t₁))) ∧
    (∀ t : ℝ, t₀ < t →
      y t₀ ∈ quadraticCone (P t₀) \ {0} →
      y t ∈ interior (quadraticCone (P t))) := by
  let g : ℝ → ℝ := fun t ↦
    Real.exp (2 * lam * (t - t₀)) * inner ℝ (y t) (Matrix.toEuclideanLin (P t) (y t))
  have hg_deriv : ∀ t ∈ Ici t₀,
      HasDerivWithinAt g
        (Real.exp (2 * lam * (t - t₀)) *
          (2 * lam * inner ℝ (y t) (Matrix.toEuclideanLin (P t) (y t)) +
            inner ℝ (y t) (Matrix.toEuclideanLin (P' t + P t * M t + (M t)ᵀ * P t) (y t))))
        (Ici t₀) t := by
    intro t ht
    obtain ⟨_, hP_d, _⟩ := hLMI t ht
    have hexp : HasDerivWithinAt (fun s ↦ Real.exp (2 * lam * (s - t₀)))
        (Real.exp (2 * lam * (t - t₀)) * (2 * lam)) (Ici t₀) t := by
      have hlin : HasDerivWithinAt (fun s ↦ 2 * lam * (s - t₀)) (2 * lam) (Ici t₀) t := by
        simpa using ((hasDerivWithinAt_id t (Ici t₀)).sub_const t₀).const_mul (2 * lam)
      exact (Real.hasDerivAt_exp _).comp_hasDerivWithinAt t hlin
    have hq := hasDerivWithinAt_quadForm_timeVarying hP_d (hy_deriv t ht)
    refine (hexp.mul hq).congr_deriv ?_
    ring
  have hg_cont : ContinuousOn g (Ici t₀) := fun t ht ↦ (hg_deriv t ht).continuousWithinAt
  have hg_anti : ∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ → g t₂ ≤ g t₁ := by
    intro t₁ t₂ ht₁ ht₁₂
    rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
    · exact le_rfl
    have hsub : Icc t₁ t₂ ⊆ Ici t₀ := fun s hs ↦ ht₁.trans hs.1
    have hderiv_Ioo : ∀ s ∈ Ioo t₁ t₂,
        HasDerivAt g
          (Real.exp (2 * lam * (s - t₀)) *
            (2 * lam * inner ℝ (y s) (Matrix.toEuclideanLin (P s) (y s)) +
              inner ℝ (y s) (Matrix.toEuclideanLin (P' s + P s * M s + (M s)ᵀ * P s) (y s))))
          s := fun s hs ↦
      (hg_deriv s (ht₁.trans hs.1.le)).hasDerivAt
        (mem_of_superset (Ioi_mem_nhds (ht₁.trans_lt hs.1)) Ioi_subset_Ici_self)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt (hg_cont.mono hsub) hderiv_Ioo
    obtain ⟨_, _, hLMI_c⟩ := hLMI c (ht₁.trans hc.1.le)
    have hneg : Real.exp (2 * lam * (c - t₀)) *
        (2 * lam * inner ℝ (y c) (Matrix.toEuclideanLin (P c) (y c)) +
          inner ℝ (y c) (Matrix.toEuclideanLin (P' c + P c * M c + (M c)ᵀ * P c) (y c))) ≤ 0 := by
      have h1 : 2 * lam * inner ℝ (y c) (Matrix.toEuclideanLin (P c) (y c)) +
          inner ℝ (y c) (Matrix.toEuclideanLin (P' c + P c * M c + (M c)ᵀ * P c) (y c)) ≤
          -σ * ‖y c‖ ^ 2 := by
        linarith [hLMI_c (y c)]
      have h2 : -σ * ‖y c‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖y c‖]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (h1.trans h2)
    rw [hslope, div_le_iff₀ (sub_pos.mpr hlt), zero_mul] at hneg
    linarith
  refine ⟨hg_anti, fun t ht ⟨hy_cone, hy_ne⟩ ↦ ?_⟩
  have hsub : Icc t₀ t ⊆ Ici t₀ := Icc_subset_Ici_self
  have hy_deriv_Icc : ∀ τ ∈ Icc t₀ t,
      HasDerivWithinAt y (Matrix.toEuclideanLin (M τ) (y τ)) (Icc t₀ t) τ :=
    fun τ hτ ↦ (hy_deriv τ hτ.1).mono hsub
  have hne_all : ∀ τ ∈ Icc t₀ t, y τ ≠ 0 :=
    linear_ode_ne_zero_of_ne_zero (hM_cont.mono hsub) hy_deriv_Icc hy_ne
  have hderiv_Ioo : ∀ s ∈ Ioo t₀ t,
      HasDerivAt g
        (Real.exp (2 * lam * (s - t₀)) *
          (2 * lam * inner ℝ (y s) (Matrix.toEuclideanLin (P s) (y s)) +
            inner ℝ (y s) (Matrix.toEuclideanLin (P' s + P s * M s + (M s)ᵀ * P s) (y s))))
        s := fun s hs ↦
    (hg_deriv s hs.1.le).hasDerivAt
      (mem_of_superset (Ioi_mem_nhds hs.1) Ioi_subset_Ici_self)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ ht (hg_cont.mono hsub) hderiv_Ioo
  obtain ⟨_, _, hLMI_c⟩ := hLMI c hc.1.le
  have hyc_ne : y c ≠ 0 := hne_all c ⟨hc.1.le, hc.2.le⟩
  have hyc_pos : 0 < ‖y c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyc_ne)
  have hstrict : Real.exp (2 * lam * (c - t₀)) *
      (2 * lam * inner ℝ (y c) (Matrix.toEuclideanLin (P c) (y c)) +
        inner ℝ (y c) (Matrix.toEuclideanLin (P' c + P c * M c + (M c)ᵀ * P c) (y c))) < 0 := by
    have h1 : 2 * lam * inner ℝ (y c) (Matrix.toEuclideanLin (P c) (y c)) +
        inner ℝ (y c) (Matrix.toEuclideanLin (P' c + P c * M c + (M c)ᵀ * P c) (y c)) ≤
        -σ * ‖y c‖ ^ 2 := by
      linarith [hLMI_c (y c)]
    have h2 : -σ * ‖y c‖ ^ 2 < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (h1.trans_lt h2)
  rw [hslope, div_lt_iff₀ (sub_pos.mpr ht), zero_mul] at hstrict
  have hg0 : g t₀ ≤ 0 := by
    simpa [g] using mem_quadraticCone_iff.mp hy_cone
  have hgt : g t < 0 := by linarith
  have hqt : inner ℝ (y t) (Matrix.toEuclideanLin (P t) (y t)) < 0 := by
    by_contra! hnonneg
    have : 0 ≤ g t := mul_nonneg (Real.exp_pos _).le hnonneg
    linarith
  exact subset_interior_quadraticCone (P t) hqt

/-- **Constant-cone specialization**: if $P$ is symmetric and `QuadConeLMI P (M t) lam σ` holds for
all $t \ge t_0$ ($\sigma > 0$), then every nonzero solution of $y'(t) = M(t) y(t)$ starting in
$C^-(P) \setminus \{0\}$ enters $\mathrm{int}(C^-(P))$ immediately for all $t > t_0$. -/
theorem mem_interior_quadraticCone_of_quadConeLMI {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ lam σ : ℝ}
    (hP : P.IsHermitian) (hσ : 0 < σ)
    (hLMI : ∀ t ∈ Ici t₀, QuadConeLMI P (M t) lam σ)
    (hM_cont : ContinuousOn M (Ici t₀))
    (hy_deriv : ∀ t ∈ Ici t₀,
      HasDerivWithinAt y (Matrix.toEuclideanLin (M t) (y t)) (Ici t₀) t) :
    (∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ →
      Real.exp (2 * lam * (t₂ - t₀)) * inner ℝ (y t₂) (Matrix.toEuclideanLin P (y t₂)) ≤
        Real.exp (2 * lam * (t₁ - t₀)) * inner ℝ (y t₁) (Matrix.toEuclideanLin P (y t₁))) ∧
    (∀ t : ℝ, t₀ < t → y t₀ ∈ quadraticCone P \ {0} → y t ∈ interior (quadraticCone P)) := by
  have htv : TimeVaryingQuadConeLMI (fun _ ↦ P) (fun _ ↦ 0) M t₀ lam σ := fun t ht ↦
    ⟨hP, hasDerivWithinAt_const t (Ici t₀) P, fun v ↦ by
      simpa using hLMI t ht v⟩
  exact mem_interior_quadraticCone_of_timeVaryingQuadConeLMI hσ htv hM_cont hy_deriv

/-- **Global exponential stability for $p = 0$**: if $P$ is symmetric and positive definite
($\mathrm{In}(P) = (0, 0, n)$) and `QuadConeLMI P (M t) lam σ` holds for all $t \in \mathbb{R}$ with
$\lambda \ge 0$ and $\sigma > 0$, then every solution of $y'(t) = M(t) y(t)$ decays exponentially
with uniform constants independent of $t_0$. -/
theorem exists_exp_decay_of_quadConeLMI_posDef {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {lam σ : ℝ} (hP : HasMatrixInertia P 0 0 n) (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hLMI : ∀ t : ℝ, QuadConeLMI P (M t) lam σ) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ (t₀ : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n)),
        (∀ t, HasDerivAt y (Matrix.toEuclideanLin (M t) (y t)) t) →
        ∀ t ≥ t₀, ‖y t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖y t₀‖ := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun t₀ y _ t _ ↦ ?_⟩
    have hy0 : y t₀ = 0 := by ext i; exact Fin.elim0 i
    have hyt : y t = 0 := by ext i; exact Fin.elim0 i
    simp [hy0, hyt]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨hPsym, hneg, hzero, _⟩ := hP
  have heig_pos : ∀ i : Fin n, 0 < hPsym.eigenvalues i := fun i ↦
    lt_of_le_of_ne (not_lt.mp fun h ↦ (Fintype.card_eq_zero_iff.mp hneg).false ⟨i, h⟩)
      (fun h ↦ (Fintype.card_eq_zero_iff.mp hzero).false ⟨i, h.symm⟩)
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  let c_min : ℝ := Finset.univ.inf' huniv_ne hPsym.eigenvalues
  let c_max : ℝ := Finset.univ.sup' huniv_ne hPsym.eigenvalues
  have hcmin_pos : 0 < c_min := (Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ heig_pos i
  have hcmax_pos : 0 < c_max := hcmin_pos.trans_le
    ((Finset.inf'_le hPsym.eigenvalues (Finset.mem_univ ⟨0, hn_pos⟩)).trans
      (Finset.le_sup' hPsym.eigenvalues (Finset.mem_univ ⟨0, hn_pos⟩)))
  let b := hPsym.eigenvectorBasis
  have hnorm_eq : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖v‖ ^ 2 = ∑ i : Fin n, inner ℝ (b i) v ^ 2 := fun v ↦ by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner v v]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm v (b i), sq]
  have hquad_eq : ∀ v : EuclideanSpace ℝ (Fin n),
      inner ℝ v (Matrix.toEuclideanLin P v) =
        ∑ i : Fin n, hPsym.eigenvalues i * inner ℝ (b i) v ^ 2 := fun v ↦ by
    have hPv : Matrix.toEuclideanLin P v =
        ∑ i : Fin n, (hPsym.eigenvalues i * inner ℝ (b i) v) • b i := by
      conv_lhs => rw [← b.sum_repr' v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hbi : Matrix.toEuclideanLin P (b i) = hPsym.eigenvalues i • b i := by
        ext j; simpa [b, Matrix.toLpLin_apply] using congrFun (hPsym.mulVec_eigenvectorBasis i) j
      rw [map_smul, hbi, smul_smul, mul_comm]
    rw [hPv, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [real_inner_smul_right, real_inner_comm v (b i)]; ring
  have hbounds : ∀ v : EuclideanSpace ℝ (Fin n),
      c_min * ‖v‖ ^ 2 ≤ inner ℝ v (Matrix.toEuclideanLin P v) ∧
      inner ℝ v (Matrix.toEuclideanLin P v) ≤ c_max * ‖v‖ ^ 2 := fun v ↦ by
    rw [hquad_eq v, hnorm_eq v, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _),
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ i)) (sq_nonneg _)⟩
  let μ : ℝ := 2 * lam + σ / c_max
  have hμ_pos : 0 < μ := by positivity
  refine ⟨Real.sqrt (c_max / c_min), μ / 2, Real.sqrt_pos.mpr (div_pos hcmax_pos hcmin_pos),
    half_pos hμ_pos, fun t₀ y hy t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ inner ℝ (y s) (Matrix.toEuclideanLin P (y s))
  let V' : ℝ → ℝ := fun s ↦ inner ℝ (y s) (Matrix.toEuclideanLin (P * M s + (M s)ᵀ * P) (y s))
  have hV_deriv : ∀ s : ℝ, HasDerivAt V (V' s) s := fun s ↦ by
    have hPy : HasDerivAt (fun τ ↦ Matrix.toEuclideanLin P (y τ))
        (Matrix.toEuclideanLin P (Matrix.toEuclideanLin (M s) (y s))) s :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P).hasFDerivAt.comp_hasDerivAt s (hy s)
    refine (HasDerivAt.inner ℝ (hy s) hPy).congr_deriv ?_
    have hsymm : inner ℝ (Matrix.toEuclideanLin (M s) (y s)) (Matrix.toEuclideanLin P (y s)) =
        inner ℝ (y s) (Matrix.toEuclideanLin ((M s)ᵀ * P) (y s)) := by
      rw [toEuclideanLin_mul_apply, inner_toEuclideanLin_left_eq_transpose]
    rw [hsymm, ← toEuclideanLin_mul_apply P (M s) (y s), ← inner_add_right, ← LinearMap.add_apply,
      ← map_add]
  have hV_le : ∀ s : ℝ, V' s ≤ -μ * V s := fun s ↦ by
    have hlmi := hLMI s (y s)
    have hσ_term : (σ / c_max) * V s ≤ σ * ‖y s‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (hbounds (y s)).2 (by positivity)).trans_eq
        (by field_simp [hcmax_pos.ne'])
    dsimp [V, V', μ]; linarith
  have hV_bound := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul
    (fun s _ ↦ hV_deriv s) (fun s _ ↦ hV_le s) ht
  have hy_sq : ‖y t‖ ^ 2 ≤ (c_max / c_min) * (Real.exp (-(μ * (t - t₀))) * ‖y t₀‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right (hbounds (y t₀)).2
      (Real.exp_pos (-(μ * (t - t₀)))).le
    have hlow : ‖y t‖ ^ 2 * c_min ≤ V t := (mul_comm _ _).trans_le (hbounds (y t)).1
    have hdiv := (le_div_iff₀ hcmin_pos).mpr (hlow.trans (hV_bound.trans hmul))
    exact hdiv.trans_eq (by ring)
  have hsqrt := Real.sqrt_le_sqrt hy_sq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hexp_sqrt :
      Real.sqrt (Real.exp (-(μ * (t - t₀)))) = Real.exp (-(μ / 2) * (t - t₀)) := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 1; ring
  rw [hexp_sqrt, ← mul_assoc] at hsqrt
  exact hsqrt

private lemma sub_eq_integral_fderiv_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {f' : E → E →L[ℝ] E} {s : Set E} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x)
    (hf' : ContinuousOn f' s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f x - f y = ∫ r in (0 : ℝ)..1, f' (y + r • (x - y)) (x - y) := by
  let γ : ℝ → E := fun r ↦ y + r • (x - y)
  have hγ_maps : MapsTo γ (Icc (0 : ℝ) 1) s := fun r hr ↦ by
    convert hs hy hx (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r) using 1
    dsimp [γ]; module
  have hcomp_deriv : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivAt (f ∘ γ) (f' (γ r) (x - y)) r := fun r hr ↦
    (hf (γ r) (hγ_maps hr)).comp_hasDerivAt r
      (by simpa [γ] using ((hasDerivAt_id r).smul_const (x - y)).const_add y)
  have hcomp_cont : ContinuousOn (fun r ↦ f' (γ r) (x - y)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (hf'.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      hγ_maps).clm_apply continuousOn_const
  simpa [γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun r hr ↦ (hcomp_deriv r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ hcomp_deriv r (Ioo_subset_Icc_self hr))
    hcomp_cont.intervalIntegrable).symm

private lemma segment_mem_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) {u₁ u₂ : ℝ → E} {t₀ : ℝ}
    (hu₁ : ∀ t ∈ Ici t₀, u₁ t ∈ Ω) (hu₂ : ∀ t ∈ Ici t₀, u₂ t ∈ Ω) :
    ∀ t ∈ Ici t₀, ∀ r ∈ Icc (0 : ℝ) 1, u₂ t + r • (u₁ t - u₂ t) ∈ Ω := by
  intro t ht r hr
  convert hΩ (hu₂ t ht) (hu₁ t ht) (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r) using 1
  module

private lemma continuousOn_segment_integral_fderiv {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω)
    {DF : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hDF_cont : ContinuousOn (Function.uncurry DF) (Ici t₀ ×ˢ Ω))
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu₁_cont : ContinuousOn u₁ (Ici t₀)) (hu₁_mem : ∀ t ∈ Ici t₀, u₁ t ∈ Ω)
    (hu₂_cont : ContinuousOn u₂ (Ici t₀)) (hu₂_mem : ∀ t ∈ Ici t₀, u₂ t ∈ Ω) :
    ContinuousOn
      (fun t ↦ ∫ r in (0 : ℝ)..1, DF t (u₂ t + r • (u₁ t - u₂ t))) (Ici t₀) := by
  have hseg := segment_mem_convex hΩ hu₁_mem hu₂_mem
  let G : ℝ × ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun q ↦ DF q.1 (u₂ q.1 + q.2 • (u₁ q.1 - u₂ q.1))
  have hG_cont : ContinuousOn G (Ici t₀ ×ˢ Icc (0 : ℝ) 1) := by
    have hmap : MapsTo (fun q : ℝ × ℝ ↦ (q.1, u₂ q.1 + q.2 • (u₁ q.1 - u₂ q.1)))
        (Ici t₀ ×ˢ Icc (0 : ℝ) 1) (Ici t₀ ×ˢ Ω) :=
      fun ⟨t, r⟩ ⟨ht, hr⟩ ↦ ⟨ht, hseg t ht r hr⟩
    have hu2 : ContinuousOn (fun q : ℝ × ℝ ↦ u₂ q.1) (Ici t₀ ×ˢ Icc (0 : ℝ) 1) :=
      hu₂_cont.comp continuous_fst.continuousOn fun _ h ↦ h.1
    have hu1 : ContinuousOn (fun q : ℝ × ℝ ↦ u₁ q.1) (Ici t₀ ×ˢ Icc (0 : ℝ) 1) :=
      hu₁_cont.comp continuous_fst.continuousOn fun _ h ↦ h.1
    have hdiff : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 • (u₁ q.1 - u₂ q.1))
        (Ici t₀ ×ˢ Icc (0 : ℝ) 1) :=
      continuous_snd.continuousOn.smul (hu1.sub hu2)
    exact hDF_cont.comp (continuous_fst.continuousOn.prodMk (hu2.add hdiff)) hmap
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  intro t ht
  set U : Set ℝ := Ici t₀ ∩ Icc (t - 1) (t + 1)
  have hU_mem : U ∈ 𝓝[Ici t₀] t :=
    inter_mem_nhdsWithin (Ici t₀) (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨C, hC⟩ := ((isCompact_Icc.of_isClosed_subset (isClosed_Ici.inter isClosed_Icc)
    inter_subset_right).prod isCompact_Icc).exists_bound_of_continuousOn
    (hG_cont.mono (Set.prod_mono inter_subset_left Subset.rfl))
  have hcont_U : ContinuousOn (fun s ↦ ∫ r in Ioc (0 : ℝ) 1, G (s, r)) U := by
    refine continuousOn_of_dominated (bound := fun _ ↦ max C 0) ?_ ?_ ?_ ?_
    · exact fun s hs ↦ (hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun r hr ↦ ⟨hs.1, Ioc_subset_Icc_self hr⟩).aestronglyMeasurable measurableSet_Ioc
    · exact fun s hs ↦ (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr ↦
        (hC (s, r) ⟨hs, Ioc_subset_Icc_self hr⟩).trans (le_max_left _ _))
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr ↦
        hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs ↦ ⟨hs.1, Ioc_subset_Icc_self hr⟩)
  exact (hcont_U t ⟨ht, by linarith, by linarith⟩).mono_of_mem_nhdsWithin hU_mem

private lemma hasDerivWithinAt_sub_segment_integral {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω)
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {DF : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hF : ∀ t ∈ Ici t₀, ∀ x ∈ Ω,
      HasFDerivAt (F t) (Matrix.toEuclideanCLM (𝕜 := ℝ) (DF t x)) x)
    (hDF_cont : ContinuousOn (Function.uncurry DF) (Ici t₀ ×ˢ Ω))
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu₁_mem : ∀ t ∈ Ici t₀, u₁ t ∈ Ω)
    (hu₁_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt u₁ (F t (u₁ t)) (Ici t₀) t)
    (hu₂_mem : ∀ t ∈ Ici t₀, u₂ t ∈ Ω)
    (hu₂_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt u₂ (F t (u₂ t)) (Ici t₀) t) :
    ∀ t ∈ Ici t₀, HasDerivWithinAt (fun s ↦ u₁ s - u₂ s)
      (Matrix.toEuclideanLin
        (∫ r in (0 : ℝ)..1, DF t (u₂ t + r • (u₁ t - u₂ t))) (u₁ t - u₂ t)) (Ici t₀) t := by
  intro t ht
  refine ((hu₁_deriv t ht).sub (hu₂_deriv t ht)).congr_deriv ?_
  have hDF_slice : ContinuousOn (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (DF t x)) Ω :=
    Matrix.continuous_toEuclideanCLM.comp_continuousOn
      (hDF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht, hx⟩)
  have hftc := sub_eq_integral_fderiv_segment hΩ (hF t ht) hDF_slice
    (hu₁_mem t ht) (hu₂_mem t ht)
  have hcont_r : ContinuousOn (fun r : ℝ ↦ DF t (u₂ t + r • (u₁ t - u₂ t))) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hDF_cont.comp
      (continuous_const.prodMk
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      fun r hr ↦ ⟨ht, segment_mem_convex hΩ hu₁_mem hu₂_mem t ht r hr⟩
  rw [hftc, toEuclideanLin_intervalIntegral _ hcont_r (u₁ t - u₂ t)]
  rfl

/-- **Nonlinear convex-domain strong cone monotonicity (time-varying cone)**: if $\Omega \subseteq
\mathbb{R}^n$ is convex and the segment-averaged Jacobian $M(t) = \int_0^1 D_x F(t, u_2(t) +
r(u_1(t) - u_2(t)))\,dr$ satisfies `TimeVaryingQuadConeLMI P P' M t₀ lam σ` ($\sigma > 0$), then
$u_1(t_0) - u_2(t_0) \in C^-(P(t_0)) \setminus \{0\} \implies u_1(t) - u_2(t) \in
\mathrm{int}(C^-(P(t)))$ for all $t > t_0$. -/
theorem stronglyConeMonotone_of_timeVaryingQuadConeLMI_fderiv {n : ℕ}
    {P P' : ℝ → Matrix (Fin n) (Fin n) ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {DF : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {t₀ lam σ : ℝ} (hσ : 0 < σ) (hΩ : Convex ℝ Ω)
    (hF : ∀ t ∈ Ici t₀, ∀ x ∈ Ω,
      HasFDerivAt (F t) (Matrix.toEuclideanCLM (𝕜 := ℝ) (DF t x)) x)
    (hDF_cont : ContinuousOn (Function.uncurry DF) (Ici t₀ ×ˢ Ω))
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu₁_cont : ContinuousOn u₁ (Ici t₀)) (hu₁_mem : ∀ t ∈ Ici t₀, u₁ t ∈ Ω)
    (hu₁_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt u₁ (F t (u₁ t)) (Ici t₀) t)
    (hu₂_cont : ContinuousOn u₂ (Ici t₀)) (hu₂_mem : ∀ t ∈ Ici t₀, u₂ t ∈ Ω)
    (hu₂_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt u₂ (F t (u₂ t)) (Ici t₀) t)
    (hLMI : TimeVaryingQuadConeLMI P P'
      (fun t ↦ ∫ r in (0 : ℝ)..1, DF t (u₂ t + r • (u₁ t - u₂ t))) t₀ lam σ) :
    (∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ →
      Real.exp (2 * lam * (t₂ - t₀)) *
          inner ℝ (u₁ t₂ - u₂ t₂) (Matrix.toEuclideanLin (P t₂) (u₁ t₂ - u₂ t₂)) ≤
        Real.exp (2 * lam * (t₁ - t₀)) *
          inner ℝ (u₁ t₁ - u₂ t₁) (Matrix.toEuclideanLin (P t₁) (u₁ t₁ - u₂ t₁))) ∧
    (∀ t : ℝ, t₀ < t →
      u₁ t₀ - u₂ t₀ ∈ quadraticCone (P t₀) \ {0} →
      u₁ t - u₂ t ∈ interior (quadraticCone (P t))) :=
  mem_interior_quadraticCone_of_timeVaryingQuadConeLMI hσ hLMI
    (continuousOn_segment_integral_fderiv hΩ hDF_cont hu₁_cont hu₁_mem hu₂_cont hu₂_mem)
    (hasDerivWithinAt_sub_segment_integral hΩ hF hDF_cont hu₁_mem hu₁_deriv hu₂_mem hu₂_deriv)

/-- **Nonlinear convex-domain strong cone monotonicity**: if $\Omega \subseteq \mathbb{R}^n$ is
convex, $P$ is symmetric, and the Jacobian $D_x F(t, x)$ satisfies
`QuadConeLMI P (D_x F(t, x)) lam σ` ($\sigma > 0$) on $[t_0, \infty) \times \Omega$, then any two
solutions $u_1, u_2$ staying in $\Omega$ satisfy $u_1(t_0) - u_2(t_0) \in C^-(P) \setminus \{0\}
\implies u_1(t) - u_2(t) \in \mathrm{int}(C^-(P))$ for all $t > t_0$. -/
theorem stronglyConeMonotone_of_quadConeLMI_fderiv {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {DF : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {t₀ lam σ : ℝ} (hP : P.IsHermitian) (hσ : 0 < σ) (hΩ : Convex ℝ Ω)
    (hF : ∀ t ∈ Ici t₀, ∀ x ∈ Ω,
      HasFDerivAt (F t) (Matrix.toEuclideanCLM (𝕜 := ℝ) (DF t x)) x)
    (hDF_cont : ContinuousOn (Function.uncurry DF) (Ici t₀ ×ˢ Ω))
    (hLMI : ∀ t ∈ Ici t₀, ∀ x ∈ Ω, QuadConeLMI P (DF t x) lam σ)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu₁_cont : ContinuousOn u₁ (Ici t₀)) (hu₁_mem : ∀ t ∈ Ici t₀, u₁ t ∈ Ω)
    (hu₁_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt u₁ (F t (u₁ t)) (Ici t₀) t)
    (hu₂_cont : ContinuousOn u₂ (Ici t₀)) (hu₂_mem : ∀ t ∈ Ici t₀, u₂ t ∈ Ω)
    (hu₂_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt u₂ (F t (u₂ t)) (Ici t₀) t) :
    (∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ →
      Real.exp (2 * lam * (t₂ - t₀)) *
          inner ℝ (u₁ t₂ - u₂ t₂) (Matrix.toEuclideanLin P (u₁ t₂ - u₂ t₂)) ≤
        Real.exp (2 * lam * (t₁ - t₀)) *
          inner ℝ (u₁ t₁ - u₂ t₁) (Matrix.toEuclideanLin P (u₁ t₁ - u₂ t₁))) ∧
    (∀ t : ℝ, t₀ < t →
      u₁ t₀ - u₂ t₀ ∈ quadraticCone P \ {0} →
      u₁ t - u₂ t ∈ interior (quadraticCone P)) := by
  have hM_LMI : ∀ t ∈ Ici t₀,
      QuadConeLMI P (∫ r in (0 : ℝ)..1, DF t (u₂ t + r • (u₁ t - u₂ t))) lam σ := by
    intro t ht
    refine QuadConeLMI.integral_Icc ?_ fun r hr ↦
      hLMI t ht _ (segment_mem_convex hΩ hu₁_mem hu₂_mem t ht r hr)
    exact hDF_cont.comp
      (continuous_const.prodMk
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      fun r hr ↦ ⟨ht, segment_mem_convex hΩ hu₁_mem hu₂_mem t ht r hr⟩
  exact mem_interior_quadraticCone_of_quadConeLMI hP hσ hM_LMI
    (continuousOn_segment_integral_fderiv hΩ hDF_cont hu₁_cont hu₁_mem hu₂_cont hu₂_mem)
    (hasDerivWithinAt_sub_segment_integral hΩ hF hDF_cont hu₁_mem hu₁_deriv hu₂_mem hu₂_deriv)

/-- **Global flow strong monotonicity from `QuadConeLMI`**: if a continuous flow
$\Phi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ solves $u'(t) = F(u(t))$ where
$D F(x)$ is continuous and satisfies `QuadConeLMI P (D F x) lam σ` ($\sigma > 0$, $P$ symmetric),
then $\Phi$ is strongly monotone with respect to $C^-(P)$. -/
theorem coneStronglyOrdered_of_quadConeLMI_flow {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {DF : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam σ : ℝ} (hP : P.IsHermitian) (hσ : 0 < σ)
    (hF : ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (DF x)) x)
    (hDF_cont : Continuous DF)
    (hLMI : ∀ x, QuadConeLMI P (DF x) lam σ)
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    (hΦ : ∀ x t, HasDerivAt (fun s ↦ Φ s x) (F (Φ t x)) t)
    {x y : EuclideanSpace ℝ (Fin n)} (hne : x ≠ y)
    (hord : ConeOrdered (quadraticCone P) x y) {t : ℝ} (ht : 0 < t) :
    ConeStronglyOrdered (quadraticCone P) (Φ t x) (Φ t y) := by
  have hres := stronglyConeMonotone_of_quadConeLMI_fderiv (t₀ := 0) (lam := lam) (σ := σ)
    hP hσ convex_univ (fun _ _ z _ ↦ hF z) (hDF_cont.comp continuous_snd).continuousOn
    (fun _ _ z _ ↦ hLMI z)
    (Φ.continuous continuous_id continuous_const).continuousOn
    (fun _ _ ↦ mem_univ _)
    (fun s _ ↦ (hΦ x s).hasDerivWithinAt)
    (Φ.continuous continuous_id continuous_const).continuousOn
    (fun _ _ ↦ mem_univ _)
    (fun s _ ↦ (hΦ y s).hasDerivWithinAt)
  have h0 : Φ 0 x - Φ 0 y ∈ quadraticCone P \ {0} := by
    rw [Φ.map_zero_apply, Φ.map_zero_apply]
    exact ⟨hord, sub_ne_zero.mpr hne⟩
  simpa [coneStronglyOrdered_iff] using hres.2 t ht h0

end MonotonicityTheorems

/-! ### 4. Concrete $\mathbb{R}^3$ Witnesses -/

section ConcreteWitnesses

/-- Concrete $3 \times 3$ symmetric metric matrix $\mathrm{diag}(-1, 1, 1)$ defining a rank-$1$
quadratic cone in $\mathbb{R}^3$. -/
def rankOneLMIWitnessMetric : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-1, 1, 1]

/-- Concrete $3 \times 3$ linear system matrix $\mathrm{diag}(1, -2, -2)$ satisfying
`QuadConeLMI rankOneLMIWitnessMetric rankOneLMIWitnessDynamics 1 1`. -/
def rankOneLMIWitnessDynamics : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, -2, -2]

/-- Concrete witness of a rank-$1$ complemented $1$-solid quadratic cone in $\mathbb{R}^3$
satisfying `QuadConeLMI` with rate $\lambda = 1$ and margin $\sigma = 1$. -/
theorem rankOneLMIWitness_spec :
    HasMatrixInertia rankOneLMIWitnessMetric 1 0 2 ∧
      IsKSolid 1 (quadraticCone rankOneLMIWitnessMetric) ∧
      IsComplementedCone 1 (quadraticCone rankOneLMIWitnessMetric) ∧
      QuadConeLMI rankOneLMIWitnessMetric rankOneLMIWitnessDynamics 1 1 := by
  have hin : HasMatrixInertia rankOneLMIWitnessMetric 1 0 2 := by
    have hdiag := hasMatrixInertia_diagonal ![-1, 1, 1]
    have h1 : (Finset.univ.filter fun i : Fin 3 ↦ (![-1, 1, 1] : Fin 3 → ℝ) i < 0) = {0} := by
      ext i; fin_cases i <;> simp
    have h2 : (Finset.univ.filter fun i : Fin 3 ↦ (![-1, 1, 1] : Fin 3 → ℝ) i = 0) = ∅ := by
      ext i; fin_cases i <;> simp
    have h3 : (Finset.univ.filter fun i : Fin 3 ↦ (0 : ℝ) < ![-1, 1, 1] i) = {1, 2} := by
      ext i; fin_cases i <;> simp
    rw [h1, h2, h3, Finset.card_singleton, Finset.card_empty, Finset.card_pair (by decide)] at hdiag
    exact hdiag
  refine ⟨hin, hin.isKSolid le_rfl, hin.isComplementedCone, ?_⟩
  rw [quadConeLMI_iff_dotProduct]
  intro v
  have hdiag : rankOneLMIWitnessMetric * rankOneLMIWitnessDynamics +
      rankOneLMIWitnessDynamicsᵀ * rankOneLMIWitnessMetric =
      Matrix.diagonal ![-2, -4, -4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rankOneLMIWitnessMetric, rankOneLMIWitnessDynamics] <;> norm_num
  rw [hdiag]
  simp only [dotProduct, Matrix.mulVec_diagonal, rankOneLMIWitnessMetric, Fin.sum_univ_three]
  norm_num
  linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

end ConcreteWitnesses

end Dynamics
