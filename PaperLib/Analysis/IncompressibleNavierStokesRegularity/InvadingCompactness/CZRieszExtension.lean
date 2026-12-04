module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.PressureRiesz
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Fourier.HessianMultiplier
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension

/-!
# Calderón–Zygmund $L^p$ Extension of the 3D Riesz–Hessian Operator and Constant-Drift Cancellation

This module builds the (under standard Lean axioms) Calderón–Zygmund $L^p$ extension infrastructure
for the
three-dimensional Riesz–Hessian pressure operator `hessianRealCLM` and the constant-drift
cancellation identity for distributional convective Hessians:

1. **$L^p$ Calderón–Zygmund extension of `hessianRealCLM` ($1 < p < \infty$)**:
   combining `exists_eLpNorm_hessianRealCLM_le` with `ContinuousLinearMap.strongTypeExtension`, we
   construct bounded real-linear operators
   `hessianRealExtCLM p i j : Lp ℝ p volume →L[ℝ] Lp ℝ p volume` agreeing almost everywhere with
   `hessianRealCLM i j` on $L^2(\mathbb{R}^3) \cap L^p(\mathbb{R}^3)$ and controlled by a universal
   constant `hessianRealExtConst p`.
2. **Slicewise $L^{3/2}$ Riesz–Hessian pressure decomposition**:
   given $w \in L^3(B_\rho(x_0); \mathbb{R}^3)$ and $p \in L^1_{\mathrm{loc}}(B_\rho(x_0))$
   satisfying the distributional pressure Poisson equation on $B_\rho(x_0)$, we construct
   $\pi_1 \in L^{3/2}(\mathbb{R}^3)$ with
   $\int_{\mathbb{R}^3} |\pi_1|^{3/2} \le C_{\mathrm{CZ}} \int_{B_\rho(x_0)} \|w\|^3$
   such that $p - \pi_1$ is weakly harmonic on $B_\rho(x_0)$ (`exists_pressure_decomp_ball_l32`).
   The proof truncates $w$ at level $N$ to pass through $L^2 \cap L^{3/2}$, applies the $L^2$
   Schwartz–Hessian pairing identity, and passes to the limit $N \to \infty$ via dominated
   convergence and Hölder's inequality.
3. **Constant-drift algebraic cancellation**:
   for a distributionally divergence-free vector field $w$ with $\|w\|^2 \in L^1(B_\rho(x_0))$ and
   any constant drift $a \in \mathbb{R}^3$, shifting $w \mapsto w - a$ leaves the distributional
   convective Hessian pairing $\sum_{i,j} \int \partial_i \partial_j \varphi \, w_i w_j$ invariant
   (`convective_hessian_sub_const_eq`).

## Main declarations

* `IncompressibleNavierStokes.exists_hessianRealExt`
* `IncompressibleNavierStokes.hessianRealExtConst`
* `IncompressibleNavierStokes.hessianRealExtCLM`
* `IncompressibleNavierStokes.norm_hessianRealExtCLM_le`
* `IncompressibleNavierStokes.eLpNorm_hessianRealExtCLM_le`
* `IncompressibleNavierStokes.hessianRealExtCLM_ae_eq_hessianRealCLM`
* `IncompressibleNavierStokes.czHessianL32Const`
* `IncompressibleNavierStokes.czHessianL32Const_pos`
* `IncompressibleNavierStokes.integrableOn_norm_sq_of_cube`
* `IncompressibleNavierStokes.exists_pressure_decomp_ball_l32`
* `IncompressibleNavierStokes.convective_hessian_sub_const_eq`
-/

public section
noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter InnerProductSpace TopologicalSpace
open scoped Distributions ENNReal Gradient Laplacian LineDeriv NNReal
  RealInnerProductSpace SchwartzMap Topology

/-! ### Calderón–Zygmund $L^p$ extension of `hessianRealCLM` ($1 < p < \infty$) -/

private lemma exists_hessianRealExt_raw {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ (C : ℝ≥0) (S : Fin 3 → Fin 3 → Lp ℝ p (volume : Measure Vec3) →L[ℝ]
        Lp ℝ p (volume : Measure Vec3)),
      (∀ i j, ‖S i j‖ ≤ C) ∧
      (∀ i j (f : Lp ℝ 2 (volume : Measure Vec3)) (hf : MemLp f p volume),
        (S i j (hf.toLp f) : Vec3 → ℝ) =ᵐ[volume] (hessianRealCLM i j f : Vec3 → ℝ)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_hessianRealCLM_le hp hp_top
  refine ⟨C, fun i j ↦ (hessianRealCLM i j).strongTypeExtension C
      (fun f _ ↦ hC i j f) hp_top,
    fun i j ↦ (hessianRealCLM i j).norm_strongTypeExtension_le C
      (fun f _ ↦ hC i j f) hp_top,
    fun i j f hf ↦ (hessianRealCLM i j).strongTypeExtension_apply_of_memLp C
      (fun g _ ↦ hC i j g) hp_top f hf⟩

/-- Existence of bounded Calderón–Zygmund $L^p(\mathbb{R}^3)$ extensions of the real Riesz–Hessian
operators `hessianRealCLM i j` for every $1 < p < \infty$, agreeing almost everywhere with
`hessianRealCLM i j` on $L^2(\mathbb{R}^3) \cap L^p(\mathbb{R}^3)$. -/
theorem exists_hessianRealExt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ (C : ℝ≥0) (S : Fin 3 → Fin 3 → Lp ℝ p (volume : Measure Vec3) →L[ℝ]
        Lp ℝ p (volume : Measure Vec3)),
      (∀ i j (f : Lp ℝ p (volume : Measure Vec3)), ‖S i j f‖ ≤ C * ‖f‖) ∧
      (∀ i j (f : Lp ℝ 2 (volume : Measure Vec3)) (hf : MemLp f p volume),
        (S i j (hf.toLp f) : Vec3 → ℝ) =ᵐ[volume] (hessianRealCLM i j f : Vec3 → ℝ)) := by
  obtain ⟨C, S, hnorm, hag⟩ := exists_hessianRealExt_raw hp hp_top
  refine ⟨C, S, fun i j f ↦ ?_, hag⟩
  exact (S i j).le_opNorm f |>.trans (mul_le_mul_of_nonneg_right (hnorm i j) (norm_nonneg f))

/-- Universal $L^p(\mathbb{R}^3)$ Calderón–Zygmund bound constant for the extended real
Riesz–Hessian operators `hessianRealExtCLM` ($1 < p < \infty$). -/
def hessianRealExtConst {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) : ℝ≥0 :=
  (exists_hessianRealExt_raw hp hp_top).choose

/-- The Calderón–Zygmund $L^p(\mathbb{R}^3)$ extension of `hessianRealCLM i j` for
$1 < p < \infty$. -/
def hessianRealExtCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) (i j : Fin 3) :
    Lp ℝ p (volume : Measure Vec3) →L[ℝ] Lp ℝ p (volume : Measure Vec3) :=
  (exists_hessianRealExt_raw hp hp_top).choose_spec.choose i j

/-- Operator-norm bound for `hessianRealExtCLM`. -/
theorem norm_hessianRealExtCLM_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (i j : Fin 3) :
    ‖hessianRealExtCLM hp hp_top i j‖ ≤ hessianRealExtConst hp hp_top :=
  (exists_hessianRealExt_raw hp hp_top).choose_spec.choose_spec.1 i j

/-- Pointwise norm bound for `hessianRealExtCLM`. -/
theorem norm_hessianRealExtCLM_apply_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (i j : Fin 3) (f : Lp ℝ p (volume : Measure Vec3)) :
    ‖hessianRealExtCLM hp hp_top i j f‖ ≤ hessianRealExtConst hp hp_top * ‖f‖ :=
  ((hessianRealExtCLM hp hp_top i j).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_hessianRealExtCLM_le hp hp_top i j) (norm_nonneg f))

/-- `eLpNorm` bound for `hessianRealExtCLM`. -/
theorem eLpNorm_hessianRealExtCLM_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (i j : Fin 3) (f : Lp ℝ p (volume : Measure Vec3)) :
    eLpNorm (hessianRealExtCLM hp hp_top i j f) p volume ≤
      hessianRealExtConst hp hp_top * eLpNorm f p volume :=
  ContinuousLinearMap.eLpNorm_apply_le_of_norm_le
    (hessianRealExtCLM hp hp_top i j) (norm_hessianRealExtCLM_le hp hp_top i j) f

/-- Almost-everywhere agreement of `hessianRealExtCLM` with `hessianRealCLM` on
$L^2(\mathbb{R}^3) \cap L^p(\mathbb{R}^3)$. -/
theorem hessianRealExtCLM_ae_eq_hessianRealCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (i j : Fin 3) (f : Lp ℝ 2 (volume : Measure Vec3)) (hf : MemLp f p volume) :
    (hessianRealExtCLM hp hp_top i j (hf.toLp f) : Vec3 → ℝ) =ᵐ[volume]
      (hessianRealCLM i j f : Vec3 → ℝ) :=
  (exists_hessianRealExt_raw hp hp_top).choose_spec.choose_spec.2 i j f hf

@[simp]
theorem hessianRealExtCLM_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (i j : Fin 3) :
    hessianRealExtCLM hp hp_top i j 0 = 0 :=
  map_zero _

theorem hessianRealExtConst_nonneg {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    (0 : ℝ) ≤ (hessianRealExtConst hp hp_top : ℝ) :=
  NNReal.coe_nonneg _

/-! ### Schwartz-pairing and $L^{3/2}$ Riesz–Hessian pressure decomposition on arbitrary balls -/

lemma one_lt_three_halves_ennreal : (1 : ℝ≥0∞) < ENNReal.ofReal (3 / 2) := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

lemma one_le_three_halves_ennreal : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 2) :=
  one_lt_three_halves_ennreal.le

private lemma three_halves_ennreal_ne_zero : ENNReal.ofReal (3 / 2 : ℝ) ≠ 0 := by
  rw [ne_eq, ENNReal.ofReal_eq_zero]; norm_num

private lemma three_halves_ennreal_toReal : (ENNReal.ofReal (3 / 2 : ℝ)).toReal = 3 / 2 :=
  ENNReal.toReal_ofReal (by norm_num)

private lemma holderConjugate_three_halves_three : Real.HolderConjugate (3 / 2 : ℝ) 3 := by
  rw [Real.holderConjugate_iff]
  norm_num

instance : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 2)) := ⟨one_le_three_halves_ennreal⟩

/-- Universal positive Calderón–Zygmund constant for the slicewise $L^{3/2}$ Riesz–Hessian pressure
estimate $\int_{\mathbb{R}^3} |\pi_1|^{3/2} \le C_{\mathrm{CZ}} \int_{B_\rho(x_0)} \|w\|^3$. -/
def czHessianL32Const : ℝ :=
  (9 * ((hessianRealExtConst one_lt_three_halves_ennreal ENNReal.ofReal_ne_top : ℝ) + 1)) ^
    (3 / 2 : ℝ)

lemma czHessianL32Const_def :
    czHessianL32Const =
      (9 * ((hessianRealExtConst one_lt_three_halves_ennreal ENNReal.ofReal_ne_top : ℝ) + 1)) ^
        (3 / 2 : ℝ) := by
  unfold czHessianL32Const
  rfl

/-- Positivity of `czHessianL32Const`. -/
theorem czHessianL32Const_pos : 0 < czHessianL32Const := by
  rw [czHessianL32Const_def]
  positivity

@[simp]
theorem czHessianL32Const_nonneg : 0 ≤ czHessianL32Const :=
  czHessianL32Const_pos.le

private lemma abs_coord_mul_coord_le_norm_sq (v : Vec3) (i j : Fin 3) :
    |v i * v j| ≤ ‖v‖ ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le v j) (abs_nonneg _) (norm_nonneg _)

/-- On a Euclidean ball $B_\rho(x_0)$, $L^3$ integrability of $w$ implies $L^2$ integrability of
$w$. -/
theorem integrableOn_norm_sq_of_cube {x₀ : Vec3} {ρ : ℝ} {w : Vec3 → Vec3}
    (hw_m : AEStronglyMeasurable w (volume.restrict (ball x₀ ρ)))
    (hw3 : IntegrableOn (fun x ↦ ‖w x‖ ^ 3) (ball x₀ ρ) volume) :
    IntegrableOn (fun x ↦ ‖w x‖ ^ 2) (ball x₀ ρ) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (ball x₀ ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hdom : Integrable (fun x ↦ (1 : ℝ) + ‖w x‖ ^ 3) (volume.restrict (ball x₀ ρ)) :=
    (integrable_const (1 : ℝ)).add hw3
  refine hdom.mono' (hw_m.norm.pow 2) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_or_gt ‖w x‖ 1 with h1 | h1
  · have hsq : ‖w x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w x)]
    linarith [pow_nonneg (norm_nonneg (w x)) 3]
  · nlinarith [sq_nonneg (‖w x‖ - 1)]

private lemma schwartz_ofReal_lineDerivOp_ball {x₀ : Vec3} {ρ : ℝ}
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) (v : Vec3) (x : Vec3) :
    ∂_{v} ((φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff)) x = (∂_{v} φ x : ℂ) := by
  let φS : 𝓢(Vec3, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  have hcoe : (φS : Vec3 → ℂ) = fun y ↦ (φ y : ℂ) :=
    funext fun y ↦ HasCompactSupport.toSchwartzMap_toFun _ _ y
  have hd : HasFDerivAt (fun y ↦ (φ y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (φ : Vec3 → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hcoe, hd.fderiv, ContinuousLinearMap.comp_apply,
    TestFunction.lineDerivOp_apply_eq_fderiv]
  rfl

private lemma schwartz_ofReal_lineDerivOp_lineDerivOp_ball {x₀ : Vec3} {ρ : ℝ}
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) (v u : Vec3) (x : Vec3) :
    ∂_{v} (∂_{u} ((φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff))) x = (∂_{v} (∂_{u} φ) x : ℂ) := by
  let φS : 𝓢(Vec3, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  let dφS : 𝓢(Vec3, ℂ) := ∂_{u} φS
  let duφ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) := ∂_{u} φ
  have hfun : (dφS : Vec3 → ℂ) = fun y ↦ (duφ y : ℂ) :=
    funext fun y ↦ schwartz_ofReal_lineDerivOp_ball φ u y
  have hd : HasFDerivAt (fun y ↦ (duφ y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (duφ : Vec3 → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (duφ.contDiff.differentiable (by simp) x).hasFDerivAt
  change ∂_{v} dφS x = (∂_{v} duφ x : ℂ)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun, hd.fderiv, ContinuousLinearMap.comp_apply,
    TestFunction.lineDerivOp_apply_eq_fderiv]
  rfl

private lemma schwartz_ofReal_laplacian_ball {x₀ : Vec3} {ρ : ℝ}
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) (x : Vec3) :
    Δ ((φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff)) x = (Δ (φ : Vec3 → ℝ) x : ℂ) := by
  let φS : 𝓢(Vec3, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  have hcoe : (φS : Vec3 → ℂ) = fun y ↦ Complex.ofRealCLM (φ y) :=
    funext fun y ↦ HasCompactSupport.toSchwartzMap_toFun _ _ y
  rw [SchwartzMap.laplacian_apply, hcoe]
  exact ((φ.contDiff.of_le (by simp)).contDiffAt).laplacian_CLM_comp_left
    (l := Complex.ofRealCLM)

private lemma integral_laplacian_mul_hessianRealCLM {x₀ : Vec3} {ρ : ℝ}
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) (i j : Fin 3)
    (g : Lp ℝ 2 (volume : Measure Vec3)) :
    (∫ x, Δ (φ : Vec3 → ℝ) x * (hessianRealCLM i j g : Vec3 → ℝ) x) =
      ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x * g x := by
  let φS : 𝓢(Vec3, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  let gc : Lp ℂ 2 (volume : Measure Vec3) := Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3) g
  let T : Lp ℂ 2 (volume : Measure Vec3) →L[ℂ] Lp ℂ 2 (volume : Measure Vec3) :=
    Lp.fourierMultiplierCLM ℂ (TauCeti.hessianSymbolLp (single i (1 : ℝ)) (single j (1 : ℝ)))
  have hL : (∫ x, Δ (φ : Vec3 → ℝ) x * (hessianRealCLM i j g : Vec3 → ℝ) x) =
      (inner ℂ ((Δ φS).toLp 2) (T gc)).re := by
    rw [L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ (T gc))]
    refine integral_congr_ae ?_
    filter_upwards [(Δ φS).coeFn_toLp 2 volume, Complex.reCLM.coeFn_compLpL (T gc)] with x h1 h2
    rw [hessianRealCLM_apply, h1, h2, schwartz_ofReal_laplacian_ball φ x,
      Complex.reCLM_apply, RCLike.inner_apply, Complex.reCLM_apply, Complex.conj_ofReal,
      mul_comm ((T gc : Vec3 → ℂ) x), Complex.re_ofReal_mul]
  let dφS : 𝓢(Vec3, ℂ) := ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φS)
  have hadj : inner ℂ ((Δ φS).toLp 2) (T gc) = inner ℂ (dφS.toLp 2) gc := by
    rw [← ContinuousLinearMap.adjoint_inner_left T, Lp.adjoint_fourierMultiplierCLM,
      TauCeti.star_hessianSymbolLp,
      ← SchwartzMap.toLp_lineDerivOp_lineDerivOp_eq_fourierMultiplierCLM φS]
  rw [hL, hadj, L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ gc)]
  refine integral_congr_ae ?_
  filter_upwards [dφS.coeFn_toLp 2 volume, Complex.ofRealCLM.coeFn_compLpL g] with x h1 h2
  rw [h1, h2, schwartz_ofReal_lineDerivOp_lineDerivOp_ball φ _ _ x,
    Complex.reCLM_apply, RCLike.inner_apply, Complex.ofRealCLM_apply, Complex.conj_ofReal,
    Complex.re_ofReal_mul, Complex.ofReal_re, mul_comm]

private lemma integral_laplacian_mul_hessianRealExtCLM_l32 {x₀ : Vec3} {ρ : ℝ} (hρ : 0 < ρ)
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) (i j : Fin 3)
    {w : Vec3 → Vec3}
    (hw_m : AEStronglyMeasurable w (volume.restrict (ball x₀ ρ)))
    (hw3 : IntegrableOn (fun x ↦ ‖w x‖ ^ 3) (ball x₀ ρ) volume)
    (hf : MemLp ((ball x₀ ρ).indicator (fun x ↦ w x i * w x j))
      (ENNReal.ofReal (3 / 2)) volume) :
    let S := hessianRealExtCLM one_lt_three_halves_ennreal ENNReal.ofReal_ne_top i j
    (∫ x, Δ (φ : Vec3 → ℝ) x *
        (S (hf.toLp ((ball x₀ ρ).indicator (fun x ↦ w x i * w x j))) : Vec3 → ℝ) x) =
      ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
        (w x i * w x j) := by
  set p : ℝ≥0∞ := ENNReal.ofReal (3 / 2)
  set S : Lp ℝ p (volume : Measure Vec3) →L[ℝ] Lp ℝ p (volume : Measure Vec3) :=
    hessianRealExtCLM one_lt_three_halves_ennreal ENNReal.ofReal_ne_top i j
  set f : Vec3 → ℝ := (ball x₀ ρ).indicator (fun x ↦ w x i * w x j)
  set w0 : Vec3 → Vec3 := hw_m.mk w
  have hw0_sm : StronglyMeasurable w0 := hw_m.stronglyMeasurable_mk
  have hw0_ae : w =ᵐ[volume.restrict (ball x₀ ρ)] w0 := hw_m.ae_eq_mk
  set wN : ℕ → Vec3 → Vec3 := fun N x ↦ if ‖w0 x‖ ≤ (N : ℝ) then w0 x else 0
  set fN : ℕ → Vec3 → ℝ := fun N ↦ (ball x₀ ρ).indicator (fun x ↦ wN N x i * wN N x j)
  have hwN_sm : ∀ N, StronglyMeasurable (wN N) := fun N ↦ by
    have hset : MeasurableSet {x : Vec3 | ‖w0 x‖ ≤ (N : ℝ)} :=
      measurableSet_Iic.preimage hw0_sm.norm.measurable
    exact StronglyMeasurable.ite hset hw0_sm stronglyMeasurable_const
  have hfN_m : ∀ N, AEStronglyMeasurable (fN N) volume := fun N ↦
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr <|
      (((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable (hwN_sm N)).mul
        ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
          (hwN_sm N))).aestronglyMeasurable
  have hf_eq_w0 : f =ᵐ[volume] (ball x₀ ρ).indicator (fun x ↦ w0 x i * w0 x j) := by
    have hae : ∀ᵐ x ∂volume, x ∈ ball x₀ ρ → w x = w0 x :=
      (ae_restrict_iff' measurableSet_ball).mp hw0_ae
    filter_upwards [hae] with x hx
    by_cases hmem : x ∈ ball x₀ ρ
    · simp only [f, indicator_of_mem hmem, hx hmem]
    · simp only [f, indicator_of_notMem hmem]
  have hfN_bound : ∀ N, ∀ᵐ x ∂volume, |fN N x| ≤ (ball x₀ ρ).indicator (fun y ↦ ‖w y‖ ^ 2) x := by
    intro N
    have hae : ∀ᵐ x ∂volume, x ∈ ball x₀ ρ → w x = w0 x :=
      (ae_restrict_iff' measurableSet_ball).mp hw0_ae
    filter_upwards [hae] with x hx
    by_cases hmem : x ∈ ball x₀ ρ
    · simp only [fN, indicator_of_mem hmem]
      by_cases hle : ‖w0 x‖ ≤ (N : ℝ)
      · have hwN_eq : wN N x = w0 x := by
          simp only [wN, ite_eq_left_iff]; exact fun h ↦ (h hle).elim
        rw [hwN_eq, ← hx hmem]
        exact abs_coord_mul_coord_le_norm_sq (w x) i j
      · have hwN_eq : wN N x = 0 := by
          simp only [wN, ite_eq_right_iff]; exact fun h ↦ (hle h).elim
        simp [hwN_eq]
    · simp [fN, indicator_of_notMem hmem]
  have hfN_bound_N : ∀ N x, |fN N x| ≤ (ball x₀ ρ).indicator (fun _ ↦ (N : ℝ) ^ 2) x :=
    fun N x ↦ by
      by_cases hx : x ∈ ball x₀ ρ
      · simp only [fN, indicator_of_mem hx]
        by_cases hle : ‖w0 x‖ ≤ (N : ℝ)
        · have hwN_eq : wN N x = w0 x := by
            simp only [wN, ite_eq_left_iff]; exact fun h ↦ (h hle).elim
          rw [hwN_eq]
          exact (abs_coord_mul_coord_le_norm_sq (w0 x) i j).trans
            (pow_le_pow_left₀ (norm_nonneg _) hle 2)
        · have hwN_eq : wN N x = 0 := by
            simp only [wN, ite_eq_right_iff]; exact fun h ↦ (hle h).elim
          simp [hwN_eq]
      · simp [fN, indicator_of_notMem hx]
  have hball_ne_top : (volume : Measure Vec3) (ball x₀ ρ) ≠ ∞ := by
    rw [Measure.addHaar_ball (volume : Measure Vec3) x₀ hρ.le]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top).ne
  have hfN_lp2 : ∀ N, MemLp (fN N) 2 volume := fun N ↦ by
    refine (memLp_two_iff_integrable_sq_norm (hfN_m N)).mpr ?_
    have hconst : Integrable ((ball x₀ ρ).indicator (fun _ : Vec3 ↦ ((N : ℝ) ^ 2) ^ 2)) volume :=
      (integrableOn_const (hs := hball_ne_top)).integrable_indicator measurableSet_ball
    refine hconst.mono' ((hfN_m N).norm.pow 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    by_cases hx : x ∈ ball x₀ ρ
    · have hle := hfN_bound_N N x
      rw [indicator_of_mem hx] at hle ⊢
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    · simp [fN, indicator_of_notMem hx]
  have hdom3 : Integrable ((ball x₀ ρ).indicator (fun x ↦ ‖w x‖ ^ 3)) volume :=
    hw3.integrable_indicator measurableSet_ball
  have hfN_lpp : ∀ N, MemLp (fN N) p volume := fun N ↦ by
    rw [← integrable_norm_rpow_iff (hfN_m N) three_halves_ennreal_ne_zero ENNReal.ofReal_ne_top,
      three_halves_ennreal_toReal]
    refine hdom3.mono' ((hfN_m N).norm.aemeasurable.pow_const (3 / 2 : ℝ)).aestronglyMeasurable
      ((hfN_bound N).mono fun x hle ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
    by_cases hx : x ∈ ball x₀ ρ
    · rw [indicator_of_mem hx] at hle ⊢
      calc |fN N x| ^ (3 / 2 : ℝ)
          ≤ (‖w x‖ ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (abs_nonneg _) hle (by norm_num)
        _ = ‖w x‖ ^ 3 := by
            rw [← Real.rpow_natCast ‖w x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
            norm_num
    · simp [fN, indicator_of_notMem hx]
  have hfN_pt : ∀ᵐ x ∂volume, Tendsto (fun N ↦ fN N x) atTop (𝓝 (f x)) := by
    filter_upwards [hf_eq_w0] with x hx
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖w0 x‖) fun N hN ↦ ?_
    have hle : ‖w0 x‖ ≤ (N : ℝ) := (Nat.le_ceil ‖w0 x‖).trans (by exact_mod_cast hN)
    rw [hx]
    by_cases hmem : x ∈ ball x₀ ρ
    · have hwN_eq : wN N x = w0 x := by
        simp only [wN, ite_eq_left_iff]; exact fun h ↦ (h hle).elim
      simp [fN, indicator_of_mem hmem, hwN_eq]
    · simp [fN, indicator_of_notMem hmem]
  have hfN_tend_lp : Tendsto (fun N ↦ (hfN_lpp N).toLp (fN N)) atTop (𝓝 (hf.toLp f)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fN hfN_lpp f hf]
    have hint_diff : Tendsto (fun N ↦ ∫ x, ‖fN N x - f x‖ ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _x : Vec3, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ 2 ^ (3 / 2 : ℝ) * (ball x₀ ρ).indicator (fun y ↦ ‖w y‖ ^ 3) x)
        (fun N ↦ (((hfN_m N).sub hf.aestronglyMeasurable).norm.aemeasurable.pow_const
          (3 / 2 : ℝ)).aestronglyMeasurable)
        (hdom3.const_mul _)
        (fun N ↦ (hfN_bound N).mono fun x hfn ↦ ?_)
        (hfN_pt.mono fun x hxpt ↦ ?_)
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
        by_cases hx : x ∈ ball x₀ ρ
        · rw [indicator_of_mem hx] at hfn ⊢
          have h1 : |fN N x - f x| ≤ 2 * ‖w x‖ ^ 2 := by
            have hfx : |f x| ≤ ‖w x‖ ^ 2 := by
              simpa only [f, indicator_of_mem hx] using abs_coord_mul_coord_le_norm_sq (w x) i j
            linarith [abs_sub (fN N x) (f x)]
          calc |fN N x - f x| ^ (3 / 2 : ℝ)
              ≤ (2 * ‖w x‖ ^ 2) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow (abs_nonneg _) h1 (by norm_num)
            _ = 2 ^ (3 / 2 : ℝ) * (‖w x‖ ^ 2) ^ (3 / 2 : ℝ) :=
                Real.mul_rpow (by norm_num) (sq_nonneg _)
            _ = 2 ^ (3 / 2 : ℝ) * ‖w x‖ ^ 3 := by
                congr 1
                rw [← Real.rpow_natCast ‖w x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
                norm_num
        · simp [fN, f, indicator_of_notMem hx]
      · have hsub : Tendsto (fun N ↦ ‖fN N x - f x‖) atTop (𝓝 0) := by
          have hs : Tendsto (fun N ↦ fN N x - f x) atTop (𝓝 (f x - f x)) :=
            hxpt.sub tendsto_const_nhds
          rw [sub_self] at hs
          simpa only [norm_zero] using hs.norm
        simpa only [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using
          hsub.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2))
    have hnorm_tend : Tendsto (fun N ↦ (∫ x, ‖fN N x - f x‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ))
        atTop (𝓝 0) := by
      simpa only [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
        hint_diff.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 3))
    have heq : (fun N ↦ eLpNorm (fN N - f) p volume) =
        fun N ↦ ENNReal.ofReal ((∫ x, ‖fN N x - f x‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)) := by
      funext N
      have hsub_lp : MemLp (fN N - f) p volume := (hfN_lpp N).sub hf
      rw [hsub_lp.eLpNorm_eq_integral_rpow_norm three_halves_ennreal_ne_zero
        ENNReal.ofReal_ne_top, three_halves_ennreal_toReal]
      norm_num
    rw [heq, ← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm_tend
  have hS_tend : Tendsto (fun N ↦ S ((hfN_lpp N).toLp (fN N))) atTop (𝓝 (S (hf.toLp f))) :=
    (S.continuous.tendsto _).comp hfN_tend_lp
  let Δφ_tf : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) :=
    LineDeriv.laplacianCLM ℝ Vec3 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) φ
  have hΔφ_l3 : MemLp (fun x ↦ Δ (φ : Vec3 → ℝ) x) (ENNReal.ofReal 3) volume := by
    have h1 : MemLp (Δφ_tf : Vec3 → ℝ) (ENNReal.ofReal 3) volume :=
      Δφ_tf.continuous.memLp_of_hasCompactSupport Δφ_tf.hasCompactSupport
    have hfun : (fun x ↦ Δ (φ : Vec3 → ℝ) x) = (Δφ_tf : Vec3 → ℝ) :=
      funext fun x ↦ (TestFunction.laplacianCLM_apply φ x).symm
    rwa [hfun]
  have hLHS_tend : Tendsto (fun N ↦
        ∫ x, Δ (φ : Vec3 → ℝ) x * (S ((hfN_lpp N).toLp (fN N)) : Vec3 → ℝ) x)
      atTop (𝓝 (∫ x, Δ (φ : Vec3 → ℝ) x * (S (hf.toLp f) : Vec3 → ℝ) x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set CΔ : ℝ := (∫ x, ‖Δ (φ : Vec3 → ℝ) x‖ ^ (3 : ℝ)) ^ (1 / 3 : ℝ)
    have hCΔ_nn : 0 ≤ CΔ := Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
    have hnorm_zero : Tendsto (fun N ↦ ‖S ((hfN_lpp N).toLp (fN N)) - S (hf.toLp f)‖)
        atTop (𝓝 0) := by
      simpa only [← dist_eq_norm] using (tendsto_iff_dist_tendsto_zero.mp hS_tend)
    have hmul_zero : Tendsto (fun N ↦ ‖S ((hfN_lpp N).toLp (fN N)) - S (hf.toLp f)‖ * CΔ)
        atTop (𝓝 0) := by
      simpa only [zero_mul] using hnorm_zero.mul_const CΔ
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hmul_zero) ε hε
    refine ⟨M, fun N hN ↦ ?_⟩
    set gN : Lp ℝ p (volume : Measure Vec3) := S ((hfN_lpp N).toLp (fN N))
    set g : Lp ℝ p (volume : Measure Vec3) := S (hf.toLp f)
    have hint_gN : Integrable (fun x ↦ Δ (φ : Vec3 → ℝ) x * (gN : Vec3 → ℝ) x) volume := by
      simpa only [Δφ_tf, smul_eq_mul, TestFunction.laplacianCLM_apply] using
        Δφ_tf.integrable_smul
          (((Lp.memLp gN).locallyIntegrable one_le_three_halves_ennreal).locallyIntegrableOn _)
    have hint_g : Integrable (fun x ↦ Δ (φ : Vec3 → ℝ) x * (g : Vec3 → ℝ) x) volume := by
      simpa only [Δφ_tf, smul_eq_mul, TestFunction.laplacianCLM_apply] using
        Δφ_tf.integrable_smul
          (((Lp.memLp g).locallyIntegrable one_le_three_halves_ennreal).locallyIntegrableOn _)
    have hsub_eq : (∫ x, Δ (φ : Vec3 → ℝ) x * (gN : Vec3 → ℝ) x) -
        (∫ x, Δ (φ : Vec3 → ℝ) x * (g : Vec3 → ℝ) x) =
        ∫ x, Δ (φ : Vec3 → ℝ) x * ((gN - g : Lp ℝ p (volume : Measure Vec3)) : Vec3 → ℝ) x := by
      rw [← integral_sub hint_gN hint_g]
      refine integral_congr_ae ((Lp.coeFn_sub gN g).mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, Pi.sub_apply, mul_sub]
    have hdist_le : dist (∫ x, Δ (φ : Vec3 → ℝ) x * (gN : Vec3 → ℝ) x)
        (∫ x, Δ (φ : Vec3 → ℝ) x * (g : Vec3 → ℝ) x) ≤ ‖gN - g‖ * CΔ := by
      rw [Real.dist_eq, hsub_eq, ← Real.norm_eq_abs]
      calc ‖∫ x, Δ (φ : Vec3 → ℝ) x *
              ((gN - g : Lp ℝ p (volume : Measure Vec3)) : Vec3 → ℝ) x‖
          ≤ ∫ x, ‖Δ (φ : Vec3 → ℝ) x *
              ((gN - g : Lp ℝ p (volume : Measure Vec3)) : Vec3 → ℝ) x‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ x, ‖((gN - g : Lp ℝ p (volume : Measure Vec3)) : Vec3 → ℝ) x‖ *
              ‖Δ (φ : Vec3 → ℝ) x‖ := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [norm_mul, mul_comm]
        _ ≤ (∫ x, ‖((gN - g : Lp ℝ p (volume : Measure Vec3)) : Vec3 → ℝ) x‖ ^ (3 / 2 : ℝ)) ^
              (1 / (3 / 2 : ℝ)) * CΔ :=
            integral_mul_norm_le_Lp_mul_Lq holderConjugate_three_halves_three
              (Lp.memLp (gN - g)) hΔφ_l3
        _ = ‖gN - g‖ * CΔ := by
            congr 1
            have hpow := Lp.integral_norm_rpow_eq_norm_rpow three_halves_ennreal_ne_zero
              ENNReal.ofReal_ne_top (gN - g)
            rw [three_halves_ennreal_toReal] at hpow
            rw [hpow, ← Real.rpow_mul (norm_nonneg _)]
            norm_num
    have hM' := hM N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) hCΔ_nn)] at hM'
    exact lt_of_le_of_lt hdist_le hM'
  -- Agreement with `hessianRealCLM` on `L² ∩ L^{3/2}` for each `N`
  have hterm_eq : ∀ N,
      (∫ x, Δ (φ : Vec3 → ℝ) x * (S ((hfN_lpp N).toLp (fN N)) : Vec3 → ℝ) x) =
        ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x * fN N x := by
    intro N
    have hmemp2 : MemLp ((hfN_lp2 N).toLp (fN N) : Vec3 → ℝ) p volume :=
      (hfN_lpp N).ae_eq (hfN_lp2 N).coeFn_toLp.symm
    have htoLp_eq : hmemp2.toLp ((hfN_lp2 N).toLp (fN N) : Vec3 → ℝ) =
        (hfN_lpp N).toLp (fN N) :=
      Lp.ext (hmemp2.coeFn_toLp.trans (hfN_lp2 N).coeFn_toLp |>.trans (hfN_lpp N).coeFn_toLp.symm)
    have hae := hessianRealExtCLM_ae_eq_hessianRealCLM one_lt_three_halves_ennreal
      ENNReal.ofReal_ne_top i j ((hfN_lp2 N).toLp (fN N)) hmemp2
    rw [htoLp_eq] at hae
    have h1 : (∫ x, Δ (φ : Vec3 → ℝ) x * (S ((hfN_lpp N).toLp (fN N)) : Vec3 → ℝ) x) =
        ∫ x, Δ (φ : Vec3 → ℝ) x * (hessianRealCLM i j ((hfN_lp2 N).toLp (fN N)) : Vec3 → ℝ) x :=
      integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [h1, integral_laplacian_mul_hessianRealCLM φ i j ((hfN_lp2 N).toLp (fN N))]
    refine integral_congr_ae ((hfN_lp2 N).coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
  -- Pass to limit on the RHS via dominated convergence
  let dφ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) :=
    ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ)
  obtain ⟨Cd, hCd⟩ := dφ.hasCompactSupport.exists_bound_of_continuousOn dφ.continuous.continuousOn
  have hCd_all : ∀ x, |dφ x| ≤ max Cd 0 := fun x ↦ by
    by_cases hx : x ∈ tsupport (dφ : Vec3 → ℝ)
    · have hle : ‖dφ x‖ ≤ Cd := hCd x hx
      rw [Real.norm_eq_abs] at hle
      exact hle.trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact le_max_right _ _
  have hw2_int : Integrable ((ball x₀ ρ).indicator (fun x ↦ ‖w x‖ ^ 2)) volume :=
    (integrableOn_norm_sq_of_cube hw_m hw3).integrable_indicator measurableSet_ball
  have hRHS_tend : Tendsto (fun N ↦ ∫ x, dφ x * fN N x) atTop (𝓝 (∫ x, dφ x * f x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ max Cd 0 * (ball x₀ ρ).indicator (fun y ↦ ‖w y‖ ^ 2) x)
      (fun N ↦ dφ.continuous.aestronglyMeasurable.mul (hfN_m N))
      (hw2_int.const_mul _)
      (fun N ↦ (hfN_bound N).mono fun x hfn ↦ ?_)
      (hfN_pt.mono fun x hxpt ↦ tendsto_const_nhds.mul hxpt)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCd_all x) hfn (abs_nonneg _) (le_max_right _ _)
  have hRHS_eq : (∫ x, dφ x * f x) = ∫ x, dφ x * (w x i * w x j) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ ball x₀ ρ
    · simp [f, indicator_of_mem hx]
    · have hd0 : dφ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx (dφ.tsupport_subset hm)
      simp [f, indicator_of_notMem hx, hd0]
  rw [← hRHS_eq]
  have hLHS_tend' : Tendsto (fun N ↦ ∫ x, dφ x * fN N x) atTop
      (𝓝 (∫ x, Δ (φ : Vec3 → ℝ) x * (S (hf.toLp f) : Vec3 → ℝ) x)) := by
    simpa only [hterm_eq] using hLHS_tend
  exact tendsto_nhds_unique hLHS_tend' hRHS_tend

private lemma lp_coeFn_sum_fin3 {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (f : Fin 3 → Lp E p μ) :
    ((∑ i : Fin 3, f i : Lp E p μ) : α → E) =ᵐ[μ] fun x ↦ ∑ i : Fin 3, (f i : α → E) x := by
  have hsum : (∑ i : Fin 3, f i) = f 0 + f 1 + f 2 := by
    rw [Fin.sum_univ_three, add_assoc]
  rw [hsum]
  filter_upwards [Lp.coeFn_add (f 0 + f 1) (f 2), Lp.coeFn_add (f 0) (f 1)] with x h1 h2
  rw [h1, Pi.add_apply, h2, Pi.add_apply, Fin.sum_univ_three, add_assoc]

private lemma integral_sum_fin3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Fin 3 → α → ℝ} (hf : ∀ i : Fin 3, Integrable (f i) μ) :
    (∫ x, ∑ i : Fin 3, f i x ∂μ) = ∑ i : Fin 3, ∫ x, f i x ∂μ := by
  have hfun : (fun x ↦ ∑ i : Fin 3, f i x) = fun x ↦ (f 0 x + f 1 x) + f 2 x := by
    funext x; rw [Fin.sum_univ_three, add_assoc]
  rw [hfun]
  have hadd1 : (∫ x, (f 0 x + f 1 x) + f 2 x ∂μ) =
      (∫ x, f 0 x + f 1 x ∂μ) + ∫ x, f 2 x ∂μ :=
    integral_add ((hf 0).add (hf 1)) (hf 2)
  have hadd2 : (∫ x, f 0 x + f 1 x ∂μ) = (∫ x, f 0 x ∂μ) + ∫ x, f 1 x ∂μ :=
    integral_add (hf 0) (hf 1)
  rw [hadd1, hadd2, Fin.sum_univ_three, add_assoc]

private lemma integrable_sum_fin3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Fin 3 → α → ℝ} (hf : ∀ i : Fin 3, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i : Fin 3, f i x) μ := by
  have hfun : (fun x ↦ ∑ i : Fin 3, f i x) = fun x ↦ (f 0 x + f 1 x) + f 2 x := by
    funext x; rw [Fin.sum_univ_three, add_assoc]
  rw [hfun]
  exact ((hf 0).add (hf 1)).add (hf 2)

/-- **Slicewise $L^{3/2}$ Riesz–Hessian pressure decomposition on an arbitrary ball $B_\rho(x_0)$**:
if $w \in L^3(B_\rho(x_0); \mathbb{R}^3)$ and $p \in L^1_{\mathrm{loc}}(B_\rho(x_0))$ satisfy the
distributional pressure Poisson equation on $B_\rho(x_0)$, then there exists
$\pi_1 \in L^{3/2}(\mathbb{R}^3)$ such that
$\int_{\mathbb{R}^3} |\pi_1|^{3/2} \le \mathrm{czHessianL32Const} \int_{B_\rho(x_0)} \|w\|^3$
and $p - \pi_1$ is weakly harmonic on $B_\rho(x_0)$. -/
theorem exists_pressure_decomp_ball_l32 {x₀ : Vec3} {ρ : ℝ} (hρ : 0 < ρ)
    {w : Vec3 → Vec3} {p : Vec3 → ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict (ball x₀ ρ)))
    (hw3 : IntegrableOn (fun x ↦ ‖w x‖ ^ 3) (ball x₀ ρ) volume)
    (hp_loc : LocallyIntegrableOn p (ball x₀ ρ) volume)
    (hpois : ∀ φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ),
      (∫ x, Δ (φ : Vec3 → ℝ) x * p x) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
            (w x i * w x j) = 0) :
    ∃ π₁ : Vec3 → ℝ, MemLp π₁ (ENNReal.ofReal (3 / 2)) volume ∧
      (∫ x, |π₁ x| ^ (3 / 2 : ℝ)) ≤ czHessianL32Const * ∫ x in ball x₀ ρ, ‖w x‖ ^ 3 ∧
      TauCeti.WeaklyHarmonicOn volume ⟨ball x₀ ρ, isOpen_ball⟩
        (fun x ↦ p x - π₁ x) := by
  set q : ℝ≥0∞ := ENNReal.ofReal (3 / 2)
  set C : ℝ≥0 := hessianRealExtConst one_lt_three_halves_ennreal ENNReal.ofReal_ne_top
  set S : Fin 3 → Fin 3 → Lp ℝ q (volume : Measure Vec3) →L[ℝ]
      Lp ℝ q (volume : Measure Vec3) :=
    hessianRealExtCLM one_lt_three_halves_ennreal ENNReal.ofReal_ne_top
  let f : Fin 3 → Fin 3 → Vec3 → ℝ := fun i j ↦
    (ball x₀ ρ).indicator (fun x ↦ w x i * w x j)
  have hdom3 : Integrable ((ball x₀ ρ).indicator (fun x ↦ ‖w x‖ ^ 3)) volume :=
    hw3.integrable_indicator measurableSet_ball
  have hf_rpow_le : ∀ (i j : Fin 3) (x : Vec3),
      |f i j x| ^ (3 / 2 : ℝ) ≤ (ball x₀ ρ).indicator (fun y ↦ ‖w y‖ ^ 3) x := fun i j x ↦ by
    by_cases hx : x ∈ ball x₀ ρ
    · rw [indicator_of_mem hx]
      have hfx : |f i j x| ≤ ‖w x‖ ^ 2 := by
        simpa only [f, indicator_of_mem hx] using abs_coord_mul_coord_le_norm_sq (w x) i j
      exact (Real.rpow_le_rpow (abs_nonneg _) hfx (by norm_num)).trans_eq <| by
        rw [← Real.rpow_natCast ‖w x‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    · simp [f, indicator_of_notMem hx]
  have hf_lp : ∀ i j : Fin 3, MemLp (f i j) q volume := fun i j ↦ by
    have hm : AEStronglyMeasurable (f i j) volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr <|
        ((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hw_m).mul
          ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hw_m)
    rw [← integrable_norm_rpow_iff hm three_halves_ennreal_ne_zero ENNReal.ofReal_ne_top,
      three_halves_ennreal_toReal]
    refine hdom3.mono' (hm.norm.aemeasurable.pow_const (3 / 2 : ℝ)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
    exact hf_rpow_le i j x
  let F : Fin 3 → Fin 3 → Lp ℝ q (volume : Measure Vec3) := fun i j ↦ (hf_lp i j).toLp (f i j)
  let π₁Lp : Lp ℝ q (volume : Measure Vec3) := -∑ i : Fin 3, ∑ j : Fin 3, S i j (F i j)
  let π₁ : Vec3 → ℝ := (π₁Lp : Vec3 → ℝ)
  have hπ₁_lp : MemLp π₁ q volume := Lp.memLp π₁Lp
  have hF_norm : ∀ i j : Fin 3,
      ‖F i j‖ ≤ (∫ x in ball x₀ ρ, ‖w x‖ ^ 3) ^ (2 / 3 : ℝ) := fun i j ↦ by
    have hpow_le : ‖F i j‖ ^ (3 / 2 : ℝ) ≤ ∫ x in ball x₀ ρ, ‖w x‖ ^ 3 := by
      have h1 := Lp.integral_norm_rpow_eq_norm_rpow three_halves_ennreal_ne_zero
        ENNReal.ofReal_ne_top (F i j)
      rw [three_halves_ennreal_toReal] at h1
      have hcongr : (∫ x, ‖(F i j : Vec3 → ℝ) x‖ ^ (3 / 2 : ℝ)) =
          ∫ x, |f i j x| ^ (3 / 2 : ℝ) :=
        integral_congr_ae ((hf_lp i j).coeFn_toLp.mono fun x hx ↦ by
          dsimp only; rw [hx, Real.norm_eq_abs])
      rw [← h1, hcongr]
      have hint := (hf_lp i j).integrable_norm_rpow three_halves_ennreal_ne_zero
        ENNReal.ofReal_ne_top
      rw [three_halves_ennreal_toReal] at hint
      have hle := integral_mono_ae (by simpa only [Real.norm_eq_abs] using hint) hdom3
        (Eventually.of_forall (hf_rpow_le i j))
      rwa [integral_indicator measurableSet_ball] at hle
    calc ‖F i j‖ = (‖F i j‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
      _ ≤ (∫ x in ball x₀ ρ, ‖w x‖ ^ 3) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow_le (by norm_num)
  have hπ₁_norm : ‖π₁Lp‖ ≤
      9 * ((C : ℝ) + 1) * (∫ x in ball x₀ ρ, ‖w x‖ ^ 3) ^ (2 / 3 : ℝ) := by
    have h2 : ∀ i j : Fin 3,
        ‖S i j (F i j)‖ ≤ ((C : ℝ) + 1) * (∫ x in ball x₀ ρ, ‖w x‖ ^ 3) ^ (2 / 3 : ℝ) :=
      fun i j ↦ (norm_hessianRealExtCLM_apply_le one_lt_three_halves_ennreal
        ENNReal.ofReal_ne_top i j (F i j)).trans <|
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (hF_norm i j) (by positivity))
    calc ‖π₁Lp‖
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖S i j (F i j)‖ := by
          rw [norm_neg]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
            ((C : ℝ) + 1) * (∫ x in ball x₀ ρ, ‖w x‖ ^ 3) ^ (2 / 3 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h2 i j
      _ = 9 * ((C : ℝ) + 1) * (∫ x in ball x₀ ρ, ‖w x‖ ^ 3) ^ (2 / 3 : ℝ) := by
          simp [Finset.sum_const]; ring
  have hπ₁_l32 : (∫ x, |π₁ x| ^ (3 / 2 : ℝ)) ≤
      czHessianL32Const * ∫ x in ball x₀ ρ, ‖w x‖ ^ 3 := by
    have heq := Lp.integral_norm_rpow_eq_norm_rpow three_halves_ennreal_ne_zero
      ENNReal.ofReal_ne_top π₁Lp
    rw [three_halves_ennreal_toReal] at heq
    have hint_eq : (∫ x, |π₁ x| ^ (3 / 2 : ℝ)) = ‖π₁Lp‖ ^ (3 / 2 : ℝ) := by
      simpa only [Real.norm_eq_abs] using heq
    have hw_nn : 0 ≤ ∫ x in ball x₀ ρ, ‖w x‖ ^ 3 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ pow_nonneg (norm_nonneg _) 3
    rw [hint_eq, czHessianL32Const_def]
    calc ‖π₁Lp‖ ^ (3 / 2 : ℝ)
        ≤ (9 * ((C : ℝ) + 1) * (∫ x in ball x₀ ρ, ‖w x‖ ^ 3) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hπ₁_norm (by norm_num)
      _ = (9 * ((C : ℝ) + 1)) ^ (3 / 2 : ℝ) *
            ((∫ x in ball x₀ ρ, ‖w x‖ ^ 3) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hw_nn _)
      _ = (9 * ((C : ℝ) + 1)) ^ (3 / 2 : ℝ) * ∫ x in ball x₀ ρ, ‖w x‖ ^ 3 := by
          rw [← Real.rpow_mul hw_nn]; norm_num
  refine ⟨π₁, hπ₁_lp, hπ₁_l32, TauCeti.weaklyHarmonicOn_iff.mpr ⟨?_, fun φ ↦ ?_⟩⟩
  · exact hp_loc.sub
      ((hπ₁_lp.locallyIntegrable one_le_three_halves_ennreal).locallyIntegrableOn (ball x₀ ρ))
  · let Δφ_tf : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) :=
      LineDeriv.laplacianCLM ℝ Vec3 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) φ
    have hint_S : ∀ i j : Fin 3,
        Integrable (fun x ↦ Δ (φ : Vec3 → ℝ) x * (S i j (F i j) : Vec3 → ℝ) x) volume :=
      fun i j ↦ by
        simpa only [Δφ_tf, smul_eq_mul, TestFunction.laplacianCLM_apply] using
          Δφ_tf.integrable_smul (((Lp.memLp (S i j (F i j))).locallyIntegrable
            one_le_three_halves_ennreal).locallyIntegrableOn (ball x₀ ρ))
    have hπ₁_ae : (π₁ : Vec3 → ℝ) =ᵐ[volume]
        fun x ↦ -∑ i : Fin 3, ∑ j : Fin 3, (S i j (F i j) : Vec3 → ℝ) x := by
      have houter := lp_coeFn_sum_fin3 (fun i ↦ ∑ j : Fin 3, S i j (F i j))
      have hall := ae_all_iff.mpr fun i ↦ lp_coeFn_sum_fin3 (fun j ↦ S i j (F i j))
      filter_upwards [Lp.coeFn_neg (∑ i : Fin 3, ∑ j : Fin 3, S i j (F i j)), houter, hall] with
        x h1 h2 h3
      change (π₁Lp : Vec3 → ℝ) x = _
      rw [h1, Pi.neg_apply, h2]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ h3 i)
    have hπ₁_int_eq : (∫ x, Δ (φ : Vec3 → ℝ) x * π₁ x) =
        -∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
            (w x i * w x j) := by
      have h1 : (∫ x, Δ (φ : Vec3 → ℝ) x * π₁ x) =
          ∫ x, -(∑ i : Fin 3, ∑ j : Fin 3,
            Δ (φ : Vec3 → ℝ) x * (S i j (F i j) : Vec3 → ℝ) x) :=
        integral_congr_ae (hπ₁_ae.mono fun x hx ↦ by
          dsimp only; rw [hx, mul_neg, Finset.mul_sum]
          exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _))
      rw [h1, integral_neg, integral_sum_fin3 fun i ↦ integrable_sum_fin3 fun j ↦ hint_S i j]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ (integral_sum_fin3 fun j ↦ hint_S i j).trans ?_
      exact Finset.sum_congr rfl fun j _ ↦
        integral_laplacian_mul_hessianRealExtCLM_l32 hρ φ i j hw_m hw3 (hf_lp i j)
    have hp_int : Integrable (fun x ↦ Δ (φ : Vec3 → ℝ) x * p x) volume := by
      simpa only [Δφ_tf, smul_eq_mul, TestFunction.laplacianCLM_apply] using
        Δφ_tf.integrable_smul hp_loc
    have hπ₁_int : Integrable (fun x ↦ Δ (φ : Vec3 → ℝ) x * π₁ x) volume := by
      simpa only [Δφ_tf, smul_eq_mul, TestFunction.laplacianCLM_apply] using
        Δφ_tf.integrable_smul
          ((hπ₁_lp.locallyIntegrable one_le_three_halves_ennreal).locallyIntegrableOn (ball x₀ ρ))
    have hsub_eq : (fun x ↦ Δ (φ : Vec3 → ℝ) x • (p x - π₁ x)) =
        fun x ↦ Δ (φ : Vec3 → ℝ) x * p x - Δ (φ : Vec3 → ℝ) x * π₁ x :=
      funext fun x ↦ by rw [smul_eq_mul, mul_sub]
    rw [hsub_eq, integral_sub hp_int hπ₁_int, hπ₁_int_eq]
    linarith [hpois φ]

/-! ### Constant-drift algebraic cancellation for the convective Hessian -/

private lemma fderiv_single_eq_gradient_coord (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    fderiv ℝ f x (single i (1 : ℝ)) = ∇ f x i := by
  have hi : ∇ f x i = ⟪∇ f x, single i (1 : ℝ)⟫ := by
    rw [PiLp.inner_apply]; simp
  rw [hi, inner_gradient_left]

private lemma sum_integral_lineDeriv_lineDeriv_mul_coord_eq_zero {x₀ : Vec3} {ρ : ℝ}
    {w : Vec3 → Vec3} (hdiv : IsDistributionalDivFreeOn (ball x₀ ρ) w)
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) (j : Fin 3) :
    ∑ i : Fin 3,
      ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x * w x i = 0 := by
  let ψ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) := ∂_{(single j (1 : ℝ) : Vec3)} φ
  have hdiv_ψ : ∫ x in ball x₀ ρ, ⟪w x, ∇ (ψ : Vec3 → ℝ) x⟫ = 0 :=
    hdiv.2 ψ ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset
  have hwi_loc : ∀ i : Fin 3, LocallyIntegrableOn (fun x ↦ w x i) (ball x₀ ρ) volume := fun i ↦
    (proj i : Vec3 →L[ℝ] ℝ).locallyIntegrableOn_comp hdiv.1
  have hint_i : ∀ i : Fin 3,
      Integrable (fun x ↦ ∂_{(single i (1 : ℝ) : Vec3)} ψ x * w x i) volume := fun i ↦ by
    let dψ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) := ∂_{(single i (1 : ℝ) : Vec3)} ψ
    simpa only [dψ, smul_eq_mul] using dψ.integrable_smul (hwi_loc i)
  have hsum_int :
      (∑ i : Fin 3, ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} ψ x * w x i) =
        ∫ x, ⟪w x, ∇ (ψ : Vec3 → ℝ) x⟫ := by
    rw [← integral_sum_fin3 hint_i]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TestFunction.lineDerivOp_apply_eq_fderiv, fderiv_single_eq_gradient_coord]
    simp [mul_comm]
  rw [hsum_int]
  have hcompl : (∫ x, ⟪w x, ∇ (ψ : Vec3 → ℝ) x⟫) =
      ∫ x in ball x₀ ρ, ⟪w x, ∇ (ψ : Vec3 → ℝ) x⟫ := by
    rw [← setIntegral_univ, ← integral_indicator measurableSet_ball,
      ← integral_indicator MeasurableSet.univ]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ ball x₀ ρ
    · simp [indicator_of_mem hx]
    · have h0 : ∇ (ψ : Vec3 → ℝ) x = 0 :=
        TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset hm)
      rw [indicator_of_notMem hx, indicator_of_mem (mem_univ x), h0, inner_zero_right]
  rw [hcompl, hdiv_ψ]

/-- **Constant-drift algebraic cancellation for the convective Hessian**:
if $w$ is distributionally divergence-free on $B_\rho(x_0)$ with $\|w\|^2 \in L^1(B_\rho(x_0))$,
then for every constant drift $a \in \mathbb{R}^3$ and test function
$\varphi \in \mathcal{D}(B_\rho(x_0))$, shifting $w \mapsto w - a$ leaves the distributional
convective Hessian pairing unchanged:
$$\sum_{i,j=0}^2 \int \partial_i \partial_j \varphi \, (w_i - a_i)(w_j - a_j)
  = \sum_{i,j=0}^2 \int \partial_i \partial_j \varphi \, w_i w_j.$$ -/
theorem convective_hessian_sub_const_eq {x₀ : Vec3} {ρ : ℝ} {w : Vec3 → Vec3}
    (hdiv : IsDistributionalDivFreeOn (ball x₀ ρ) w)
    (hw2 : IntegrableOn (fun x ↦ ‖w x‖ ^ 2) (ball x₀ ρ) volume)
    (a : Vec3) (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) :
    ∑ i : Fin 3, ∑ j : Fin 3,
      ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
        ((w x i - a i) * (w x j - a j)) =
    ∑ i : Fin 3, ∑ j : Fin 3,
      ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
        (w x i * w x j) := by
  have hw_m : AEStronglyMeasurable w (volume.restrict (ball x₀ ρ)) :=
    hdiv.1.aestronglyMeasurable
  have hwi_loc : ∀ k : Fin 3, LocallyIntegrableOn (fun x ↦ w x k) (ball x₀ ρ) volume := fun k ↦
    (proj k : Vec3 →L[ℝ] ℝ).locallyIntegrableOn_comp hdiv.1
  have hww_loc : ∀ i j : Fin 3,
      LocallyIntegrableOn (fun x ↦ w x i * w x j) (ball x₀ ρ) volume := fun i j ↦ by
    have hint_ij : IntegrableOn (fun x ↦ w x i * w x j) (ball x₀ ρ) volume :=
      hw2.mono' (((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hw_m).mul
        ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hw_m))
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_coord_mul_coord_le_norm_sq (w x) i j)
    exact hint_ij.locallyIntegrableOn
  have hsplit : ∀ i j : Fin 3,
      (∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
        ((w x i - a i) * (w x j - a j))) =
      (∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x * (w x i * w x j)) -
      a j * (∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x * w x i) -
      a i * (∫ x, ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)} φ) x * w x j) +
      a i * a j *
        (∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x) := by
    intro i j
    let dφ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) :=
      ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ)
    have h1 : Integrable (fun x ↦ dφ x * (w x i * w x j)) volume := by
      simpa only [dφ, smul_eq_mul] using dφ.integrable_smul (hww_loc i j)
    have h2 : Integrable (fun x ↦ a j * (dφ x * w x i)) volume :=
      (show Integrable (fun x ↦ dφ x * w x i) volume from by
        simpa only [dφ, smul_eq_mul] using dφ.integrable_smul (hwi_loc i)).const_mul (a j)
    have h3 : Integrable (fun x ↦ a i * (dφ x * w x j)) volume :=
      (show Integrable (fun x ↦ dφ x * w x j) volume from by
        simpa only [dφ, smul_eq_mul] using dφ.integrable_smul (hwi_loc j)).const_mul (a i)
    have h4 : Integrable (fun x ↦ a i * a j * dφ x) volume :=
      (dφ.continuous.integrable_of_hasCompactSupport dφ.hasCompactSupport).const_mul (a i * a j)
    have hpt : (fun x ↦ dφ x * ((w x i - a i) * (w x j - a j))) =
        fun x ↦ ((dφ x * (w x i * w x j) - a j * (dφ x * w x i)) - a i * (dφ x * w x j)) +
          a i * a j * dφ x := by
      funext x; ring
    have hcomm : (∫ x, dφ x * w x j) =
        ∫ x, ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)} φ) x * w x j :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [dφ, TestFunction.lineDerivOp_comm φ (single i (1 : ℝ)) (single j (1 : ℝ))])
    change (∫ x, dφ x * ((w x i - a i) * (w x j - a j))) = _
    rw [hpt]
    have hs1 : (∫ x, dφ x * (w x i * w x j) - a j * (dφ x * w x i)) =
        (∫ x, dφ x * (w x i * w x j)) - ∫ x, a j * (dφ x * w x i) := integral_sub h1 h2
    have hs2 : (∫ x, (dφ x * (w x i * w x j) - a j * (dφ x * w x i)) - a i * (dφ x * w x j)) =
        (∫ x, dφ x * (w x i * w x j) - a j * (dφ x * w x i)) - ∫ x, a i * (dφ x * w x j) :=
      integral_sub (h1.sub h2) h3
    have ha : (∫ x, ((dφ x * (w x i * w x j) - a j * (dφ x * w x i)) - a i * (dφ x * w x j)) +
          a i * a j * dφ x) =
        (∫ x, (dφ x * (w x i * w x j) - a j * (dφ x * w x i)) - a i * (dφ x * w x j)) +
          ∫ x, a i * a j * dφ x := integral_add ((h1.sub h2).sub h3) h4
    rw [ha, hs2, hs1, integral_const_mul, integral_const_mul, integral_const_mul, hcomm]
  have hconst_zero : ∀ i j : Fin 3,
      (∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x) = 0 := fun i j ↦ by
    simpa only [← TestFunction.lineDerivOp_apply] using
      TestFunction.integral_lineDeriv_eq_zero (μ := (volume : Measure Vec3))
        (∂_{(single j (1 : ℝ) : Vec3)} φ) (single i (1 : ℝ))
  simp_rw [hsplit, hconst_zero, mul_zero, add_zero]
  have hsum_a : ∀ j : Fin 3,
      ∑ i : Fin 3, a j *
        (∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x * w x i) = 0 :=
    fun j ↦ by
      rw [← Finset.mul_sum, sum_integral_lineDeriv_lineDeriv_mul_coord_eq_zero hdiv φ j, mul_zero]
  have hsum_b : ∀ i : Fin 3,
      ∑ j : Fin 3, a i *
        (∫ x, ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)} φ) x * w x j) = 0 :=
    fun i ↦ by
      rw [← Finset.mul_sum, sum_integral_lineDeriv_lineDeriv_mul_coord_eq_zero hdiv φ i, mul_zero]
  simp only [Finset.sum_sub_distrib, hsum_b, sub_zero]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ a j *
      ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x * w x i)]
  simp only [hsum_a, Finset.sum_const_zero, sub_zero]

end IncompressibleNavierStokes
end
