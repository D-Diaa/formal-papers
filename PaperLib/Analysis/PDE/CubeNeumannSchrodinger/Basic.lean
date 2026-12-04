module

public import PaperLib.Analysis.PDE.CubeNeumannSchrodinger.Compactness
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
public import TauCeti.MeasureTheory.Function.Lp.Order

import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Neumann Schrödinger Bilinear Form, Lax–Milgram Inverse, and Positivity on $(0, 1)^d$

This module constructs the weak Neumann Schrödinger bilinear form and Lax–Milgram inverse
operator for $-\Delta + V$ on the unit cube $(0, 1)^d$ with an essentially bounded potential
$V \in L^\infty((0, 1)^d)$ satisfying $V \ge V_{\min} > 0$ a.e.:

* `potentialMulL2`: bounded multiplication operator $f \mapsto V \cdot f$ on $L^2((0, 1)^d)$.
* `schrodingerForm`: continuous symmetric bilinear form
  $a_V(u, v) = \langle \nabla u, \nabla v \rangle_{L^2} + \int_{(0, 1)^d} V u v$ on $H^1((0, 1)^d)$,
  together with coercivity (`isCoercive_schrodingerForm`) and upper/lower energy bounds.
* `schrodingerInvW1p`, `schrodingerInvL2`: Lax–Milgram weak solution maps
  $L^2((0, 1)^d) \to H^1((0, 1)^d)$ and $S_V : L^2((0, 1)^d) \to L^2((0, 1)^d)$, proved to be
  symmetric (`isSymmetric_schrodingerInvL2`), compact (`isCompactOperator_schrodingerInvL2`),
  injective (`schrodingerInvL2_injective`), strictly positive (`inner_schrodingerInvL2_self_pos`),
  and positivity-preserving (`schrodingerInvL2_nonneg` via Stampacchia truncation).

## Main declarations

* `TauCeti.PDE.potentialMulL2`, `TauCeti.PDE.potentialMulL2_apply_ae`
* `TauCeti.PDE.schrodingerForm`, `TauCeti.PDE.schrodingerForm_def`,
  `TauCeti.PDE.schrodingerForm_apply`, `TauCeti.PDE.schrodingerForm_eq_setIntegral`,
  `TauCeti.PDE.schrodingerForm_symm`, `TauCeti.PDE.schrodingerForm_self_ge`,
  `TauCeti.PDE.mul_norm_value_sq_le_schrodingerForm`, `TauCeti.PDE.isCoercive_schrodingerForm`,
  `TauCeti.PDE.schrodingerForm_self_le`, `TauCeti.PDE.schrodingerForm_self_le_one_add`
* `TauCeti.PDE.schrodingerInvW1p`, `TauCeti.PDE.schrodingerInvW1p_def`,
  `TauCeti.PDE.schrodingerForm_schrodingerInvW1p`, `TauCeti.PDE.eq_schrodingerInvW1p`,
  `TauCeti.PDE.schrodingerInvL2`, `TauCeti.PDE.schrodingerInvL2_def`,
  `TauCeti.PDE.schrodingerInvL2_apply`, `TauCeti.PDE.isSymmetric_schrodingerInvL2`,
  `TauCeti.PDE.inner_schrodingerInvL2_symm`, `TauCeti.PDE.isCompactOperator_schrodingerInvL2`,
  `TauCeti.PDE.schrodingerInvL2_injective`, `TauCeti.PDE.inner_schrodingerInvL2_self_pos`,
  `TauCeti.PDE.norm_schrodingerInvL2_le`, `TauCeti.PDE.schrodingerInvL2_nonneg`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Real

section SchrodingerForm

variable {d : ℕ}

/-- The Sobolev value map $H^1((0, 1)^d) \to L^2((0, 1)^d)$ typed with `L2Cube`. -/
private abbrev valueLCube (d : ℕ) : H1Cube d →L[ℝ] L2Cube d :=
  TauCeti.W1p.valueL (mu := volume) (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2)

/-- The Sobolev gradient map $H^1((0, 1)^d) \to L^2((0, 1)^d; \mathbb{R}^d)$ typed over
`unitOpenCube d`. -/
private abbrev gradientLCube (d : ℕ) :
    H1Cube d →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (SpectralBarron.unitOpenCube d)) :=
  TauCeti.W1p.gradientL (mu := volume) (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2)

/-- Pointwise multiplication by $V \in L^\infty((0, 1)^d)$ preserves $L^2((0, 1)^d)$. -/
private lemma memLp_potential_mul {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) (f : L2Cube d) :
    MemLp (fun x ↦ V x * f x) 2 (volume.restrict (SpectralBarron.unitOpenCube d)) := by
  set C : ℝ := (eLpNorm V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))).toReal
  have hfin : eLpNorm V ∞ (volume.restrict (SpectralBarron.unitOpenCube d)) ≠ ∞ :=
    hV.eLpNorm_lt_top.ne
  have hae : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d),
      ‖V x * f x‖ ≤ C * ‖f x‖ := by
    filter_upwards [ae_le_eLpNormEssSup (f := V)
      (μ := volume.restrict (SpectralBarron.unitOpenCube d))] with x hx
    rw [norm_mul]
    have hVx : ‖V x‖ ≤ C := by
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
        ofReal_norm, eLpNorm_exponent_top hV.aestronglyMeasurable]
      exact hx
    exact mul_le_mul_of_nonneg_right hVx (norm_nonneg _)
  have hnorm :
      MemLp (fun x ↦ C * ‖f x‖) 2 (volume.restrict (SpectralBarron.unitOpenCube d)) :=
    (Lp.memLp f).norm.const_mul C
  refine hnorm.mono' (hV.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hae] with x hx
  exact hx

/-- Bounded multiplication operator $f \mapsto V \cdot f$ on $L^2((0, 1)^d)$ for
$V \in L^\infty((0, 1)^d)$. -/
def potentialMulL2 (d : ℕ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) :
    L2Cube d →L[ℝ] L2Cube d :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_potential_mul hV f).toLp (fun x ↦ V x * f x)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_potential_mul hV (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_potential_mul hV f).toLp _) ((memLp_potential_mul hV g).toLp _),
          (memLp_potential_mul hV f).coeFn_toLp, (memLp_potential_mul hV g).coeFn_toLp,
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_potential_mul hV (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_potential_mul hV f).toLp _),
          (memLp_potential_mul hV f).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    (eLpNorm V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))).toReal fun f ↦ by
      have hfin : eLpNorm V ∞ (volume.restrict (SpectralBarron.unitOpenCube d)) ≠ ∞ :=
        hV.eLpNorm_lt_top.ne
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_potential_mul hV f).coeFn_toLp,
        ae_le_eLpNormEssSup (f := V)
          (μ := volume.restrict (SpectralBarron.unitOpenCube d))] with x hx hVx
      rw [LinearMap.coe_mk, AddHom.coe_mk, hx, norm_mul]
      have hle :
          ‖V x‖ ≤
            (eLpNorm V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))).toReal := by
        rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
          ofReal_norm, eLpNorm_exponent_top hV.aestronglyMeasurable]
        exact hVx
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- Almost-everywhere evaluation of `potentialMulL2`. -/
lemma potentialMulL2_apply_ae {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) (f : L2Cube d) :
    ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d),
      potentialMulL2 d V hV f x = V x * f x :=
  (memLp_potential_mul hV f).coeFn_toLp

/-- The Neumann Schrödinger bilinear form on $H^1((0, 1)^d)$:
$$
a_V(u, v) = \langle \nabla u, \nabla v \rangle_{L^2((0, 1)^d)}
  + \int_{(0, 1)^d} V(x)\,u(x)\,v(x)\,dx.
$$ -/
def schrodingerForm (d : ℕ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) :
    H1Cube d →L[ℝ] H1Cube d →L[ℝ] ℝ :=
  (innerSL ℝ
      (E := Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (SpectralBarron.unitOpenCube d)))).bilinearComp
      (gradientLCube d) (gradientLCube d) +
    (innerSL ℝ (E := L2Cube d)).bilinearComp
      ((potentialMulL2 d V hV).comp (valueLCube d)) (valueLCube d)

/-- Definitional expansion of `schrodingerForm`. -/
lemma schrodingerForm_def (d : ℕ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) :
    schrodingerForm d V hV =
      (innerSL ℝ
          (E := Lp (EuclideanSpace ℝ (Fin d)) 2
            (volume.restrict (SpectralBarron.unitOpenCube d)))).bilinearComp
          (TauCeti.W1p.gradientL (mu := volume)
            (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2))
          (TauCeti.W1p.gradientL (mu := volume)
            (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2)) +
        (innerSL ℝ (E := L2Cube d)).bilinearComp
          ((potentialMulL2 d V hV).comp
            (TauCeti.W1p.valueL (mu := volume)
              (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2)))
          (TauCeti.W1p.valueL (mu := volume)
            (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2)) := by
  rfl

/-- Evaluation of `schrodingerForm` as gradient inner product plus potential integral. -/
@[grind =]
theorem schrodingerForm_apply (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) (u v : H1Cube d) :
    schrodingerForm d V hV u v =
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ +
        ∫ x in SpectralBarron.unitOpenCube d,
          V x * (TauCeti.W1p.value u x * TauCeti.W1p.value v x) := by
  unfold schrodingerForm
  rw [add_apply, add_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    innerSL_apply_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact congrArg₂ (inner ℝ) (TauCeti.W1p.gradientL_apply u) (TauCeti.W1p.gradientL_apply v)
  · set uVal : L2Cube d := TauCeti.W1p.value u
    set vVal : L2Cube d := TauCeti.W1p.value v
    have hvu : valueLCube d u = uVal := TauCeti.W1p.valueL_apply u
    have hvv : valueLCube d v = vVal := TauCeti.W1p.valueL_apply v
    rw [hvu, hvv, L2.inner_def (potentialMulL2 d V hV uVal) vVal]
    refine integral_congr_ae ?_
    filter_upwards [potentialMulL2_apply_ae hV uVal] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx]
    change vVal x * (V x * uVal x) = V x * (uVal x * vVal x)
    ring

/-- Integrability of the potential pairing `x ↦ V x * (u x * v x)` on $(0, 1)^d$. -/
lemma integrable_potential_mul_value {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) (u v : H1Cube d) :
    Integrable (fun x ↦ V x * (TauCeti.W1p.value u x * TauCeti.W1p.value v x))
      (volume.restrict (SpectralBarron.unitOpenCube d)) := by
  have h := L2.integrable_inner (𝕜 := ℝ) (potentialMulL2 d V hV (TauCeti.W1p.value u))
    (TauCeti.W1p.value v : L2Cube d)
  refine h.congr ?_
  filter_upwards [potentialMulL2_apply_ae hV (TauCeti.W1p.value u)] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx]
  change TauCeti.W1p.value v x * (V x * TauCeti.W1p.value u x) = _
  ring

/-- Combined set-integral representation of `schrodingerForm`. -/
theorem schrodingerForm_eq_setIntegral (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) (u v : H1Cube d) :
    schrodingerForm d V hV u v =
      ∫ x in SpectralBarron.unitOpenCube d,
        (⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
          V x * (TauCeti.W1p.value u x * TauCeti.W1p.value v x)) := by
  rw [schrodingerForm_apply]
  have hgrad_inner :
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ =
        ∫ x in SpectralBarron.unitOpenCube d,
          ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ :=
    L2.inner_def (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)
  have hgrad_int :
      Integrable (fun x ↦ ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ)
        (volume.restrict (SpectralBarron.unitOpenCube d)) :=
    L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)
  rw [hgrad_inner, ← integral_add hgrad_int (integrable_potential_mul_value hV u v)]

/-- Symmetry of `schrodingerForm`. -/
theorem schrodingerForm_symm (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) (u v : H1Cube d) :
    schrodingerForm d V hV u v = schrodingerForm d V hV v u := by
  simp only [schrodingerForm_apply, real_inner_comm, mul_comm (TauCeti.W1p.value u _)]

private lemma mul_norm_value_sq_le_setIntegral_potential {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x)
    (u : H1Cube d) :
    V_min * ‖TauCeti.W1p.value u‖ ^ 2 ≤
      ∫ x in SpectralBarron.unitOpenCube d,
        V x * (TauCeti.W1p.value u x * TauCeti.W1p.value u x) := by
  have hint_sq :
      ∫ x in SpectralBarron.unitOpenCube d, TauCeti.W1p.value u x ^ 2 =
        ‖TauCeti.W1p.value u‖ ^ 2 :=
    TauCeti.W1p.integral_value_sq_eq_norm_value_sq u
  have hmem_sq :
      Integrable (fun x ↦ TauCeti.W1p.value u x ^ 2)
        (volume.restrict (SpectralBarron.unitOpenCube d)) :=
    (Lp.memLp (TauCeti.W1p.value u)).integrable_sq
  rw [← hint_sq, ← integral_const_mul]
  refine integral_mono_ae (hmem_sq.const_mul V_min) (integrable_potential_mul_value hV u u) ?_
  filter_upwards [hV_lower] with x hx
  rw [sq]
  exact mul_le_mul_of_nonneg_right hx (mul_self_nonneg _)

private lemma setIntegral_potential_le_mul_norm_value_sq {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_max : ℝ}
    (hV_upper : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V x ≤ V_max)
    (u : H1Cube d) :
    ∫ x in SpectralBarron.unitOpenCube d,
        V x * (TauCeti.W1p.value u x * TauCeti.W1p.value u x) ≤
      V_max * ‖TauCeti.W1p.value u‖ ^ 2 := by
  have hint_sq :
      ∫ x in SpectralBarron.unitOpenCube d, TauCeti.W1p.value u x ^ 2 =
        ‖TauCeti.W1p.value u‖ ^ 2 :=
    TauCeti.W1p.integral_value_sq_eq_norm_value_sq u
  have hmem_sq :
      Integrable (fun x ↦ TauCeti.W1p.value u x ^ 2)
        (volume.restrict (SpectralBarron.unitOpenCube d)) :=
    (Lp.memLp (TauCeti.W1p.value u)).integrable_sq
  rw [← hint_sq, ← integral_const_mul]
  refine integral_mono_ae (integrable_potential_mul_value hV u u) (hmem_sq.const_mul V_max) ?_
  filter_upwards [hV_upper] with x hx
  rw [sq]
  exact mul_le_mul_of_nonneg_right hx (mul_self_nonneg _)

/-- Lower coercivity bound for `schrodingerForm` when $V \ge V_{\min}$ a.e. on $(0, 1)^d$. -/
theorem schrodingerForm_self_ge {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x)
    (u : H1Cube d) :
    min 1 V_min * ‖u‖ ^ 2 ≤ schrodingerForm d V hV u u := by
  rw [schrodingerForm_apply, real_inner_self_eq_norm_sq,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
  have hint_ge := mul_norm_value_sq_le_setIntegral_potential hV hV_lower u
  nlinarith [min_le_left 1 V_min, min_le_right 1 V_min, sq_nonneg ‖TauCeti.W1p.gradient u‖,
    sq_nonneg ‖TauCeti.W1p.value u‖]

/-- Lower bound `V_min * ‖W1p.value u‖ ^ 2 ≤ schrodingerForm d V hV u u`. -/
theorem mul_norm_value_sq_le_schrodingerForm {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x)
    (u : H1Cube d) :
    V_min * ‖TauCeti.W1p.value u‖ ^ 2 ≤ schrodingerForm d V hV u u := by
  rw [schrodingerForm_apply, real_inner_self_eq_norm_sq]
  have hint_ge := mul_norm_value_sq_le_setIntegral_potential hV hV_lower u
  linarith [sq_nonneg ‖TauCeti.W1p.gradient u‖]

/-- **Coercivity of `schrodingerForm`**: whenever $V \ge V_{\min} > 0$ a.e. on $(0, 1)^d$,
`schrodingerForm d V hV` is coercive on $H^1((0, 1)^d)$ with constant $\min(1, V_{\min}) > 0$. -/
theorem isCoercive_schrodingerForm {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    IsCoercive (schrodingerForm d V hV) := by
  refine ⟨min 1 V_min, lt_min one_pos hV_min, fun u ↦ ?_⟩
  simpa only [mul_assoc, ← sq] using schrodingerForm_self_ge hV hV_lower u

/-- Upper energy bound for `schrodingerForm` when $V \le V_{\max}$ a.e. on $(0, 1)^d$. -/
theorem schrodingerForm_self_le {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_max : ℝ}
    (hV_upper : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V x ≤ V_max)
    (u : H1Cube d) :
    schrodingerForm d V hV u u ≤ max 1 V_max * ‖u‖ ^ 2 := by
  rw [schrodingerForm_apply, real_inner_self_eq_norm_sq,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
  have hint_le := setIntegral_potential_le_mul_norm_value_sq hV hV_upper u
  nlinarith [le_max_left 1 V_max, le_max_right 1 V_max, sq_nonneg ‖TauCeti.W1p.gradient u‖,
    sq_nonneg ‖TauCeti.W1p.value u‖]

/-- Upper energy bound `schrodingerForm d V hV u u ≤ (1 + V_max) * ‖u‖ ^ 2` when
$0 \le V_{\max}$. -/
theorem schrodingerForm_self_le_one_add {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_max : ℝ}
    (hV_max : 0 ≤ V_max)
    (hV_upper : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V x ≤ V_max)
    (u : H1Cube d) :
    schrodingerForm d V hV u u ≤ (1 + V_max) * ‖u‖ ^ 2 :=
  (schrodingerForm_self_le hV hV_upper u).trans <|
    mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith)) (sq_nonneg _)

/-- The Lax–Milgram weak Neumann Schrödinger inverse into $H^1((0, 1)^d)$: sends
$f \in L^2((0, 1)^d)$ to the unique $u \in H^1((0, 1)^d)$ solving
$a_V(u, v) = \langle f, v \rangle_{L^2}$ for all $v \in H^1((0, 1)^d)$. -/
def schrodingerInvW1p (d : ℕ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    L2Cube d →L[ℝ] H1Cube d :=
  (isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionMap (valueLCube d)

/-- Definitional expansion of `schrodingerInvW1p`. -/
lemma schrodingerInvW1p_def (d : ℕ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    schrodingerInvW1p d V hV hV_min hV_lower =
      (isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionMap
        (TauCeti.W1p.valueL (mu := volume)
          (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2)) := by
  rfl

/-- Weak variational equation characterizing `schrodingerInvW1p`. -/
theorem schrodingerForm_schrodingerInvW1p {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x)
    (f : L2Cube d) (v : H1Cube d) :
    schrodingerForm d V hV (schrodingerInvW1p d V hV hV_min hV_lower f) v =
      ⟪f, (TauCeti.W1p.value v : L2Cube d)⟫_ℝ := by
  unfold schrodingerInvW1p
  rw [(isCoercive_schrodingerForm hV hV_min hV_lower).apply_formSolutionMap (valueLCube d) f v]
  congr 1
  exact TauCeti.W1p.valueL_apply v

/-- Uniqueness of the weak Neumann Schrödinger solution in $H^1((0, 1)^d)$. -/
theorem eq_schrodingerInvW1p {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x)
    {f : L2Cube d} {u : H1Cube d}
    (hu : ∀ v : H1Cube d,
      schrodingerForm d V hV u v = ⟪f, (TauCeti.W1p.value v : L2Cube d)⟫_ℝ) :
    u = schrodingerInvW1p d V hV hV_min hV_lower f := by
  unfold schrodingerInvW1p
  refine (isCoercive_schrodingerForm hV hV_min hV_lower).eq_formSolutionMap (valueLCube d)
    fun v ↦ ?_
  rw [hu v]
  congr 1
  exact (TauCeti.W1p.valueL_apply v).symm

/-- The $L^2$-valued weak Neumann Schrödinger inverse $S_V : L^2((0, 1)^d) \to L^2((0, 1)^d)$. -/
def schrodingerInvL2 (d : ℕ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    L2Cube d →L[ℝ] L2Cube d :=
  (isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionOperator (valueLCube d)

/-- Definitional expansion of `schrodingerInvL2`. -/
lemma schrodingerInvL2_def (d : ℕ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    schrodingerInvL2 d V hV hV_min hV_lower =
      (isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionOperator
        (TauCeti.W1p.valueL (mu := volume)
          (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2)) := by
  rfl

/-- Evaluation of `schrodingerInvL2` as the value component of `schrodingerInvW1p`. -/
@[simp, grind =]
theorem schrodingerInvL2_apply {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x)
    (f : L2Cube d) :
    schrodingerInvL2 d V hV hV_min hV_lower f =
      TauCeti.W1p.value (schrodingerInvW1p d V hV hV_min hV_lower f) := by
  unfold schrodingerInvL2 schrodingerInvW1p
  rw [(isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionOperator_apply (valueLCube d) f]
  exact TauCeti.W1p.valueL_apply _

/-- Symmetry (self-adjointness) of `schrodingerInvL2` on $L^2((0, 1)^d)$. -/
theorem isSymmetric_schrodingerInvL2 {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    LinearMap.IsSymmetric ((schrodingerInvL2 d V hV hV_min hV_lower : L2Cube d →L[ℝ] L2Cube d) :
      L2Cube d →ₗ[ℝ] L2Cube d) :=
  (isCoercive_schrodingerForm hV hV_min hV_lower).isSymmetric_formSolutionOperator (valueLCube d)
    (schrodingerForm_symm V hV)

/-- Inner-product symmetry of `schrodingerInvL2`. -/
theorem inner_schrodingerInvL2_symm {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x)
    (f g : L2Cube d) :
    ⟪schrodingerInvL2 d V hV hV_min hV_lower f, g⟫_ℝ =
      ⟪f, schrodingerInvL2 d V hV hV_min hV_lower g⟫_ℝ :=
  isSymmetric_schrodingerInvL2 hV hV_min hV_lower f g

/-- Compactness of `schrodingerInvL2` on $L^2((0, 1)^d)$. -/
theorem isCompactOperator_schrodingerInvL2 {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    IsCompactOperator (schrodingerInvL2 d V hV hV_min hV_lower) :=
  (isCoercive_schrodingerForm hV hV_min hV_lower).isCompactOperator_formSolutionOperator
    (isCompactOperator_valueL_unitOpenCube d)

/-- Injectivity of `schrodingerInvL2` on $L^2((0, 1)^d)$. -/
theorem schrodingerInvL2_injective {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    Function.Injective (schrodingerInvL2 d V hV hV_min hV_lower) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hker :
      LinearMap.ker
          ((isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionOperator (valueLCube d) :
            L2Cube d →ₗ[ℝ] L2Cube d) = ⊥ := by
    rw [← Module.End.eigenspace_zero]
    exact (isCoercive_schrodingerForm hV hV_min
        hV_lower).eigenspace_formSolutionOperator_zero_eq_bot
      (J := valueLCube d) (denseRange_valueL_unitOpenCube d)
  have hfmem : f ∈ LinearMap.ker
      ((isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionOperator (valueLCube d) :
        L2Cube d →ₗ[ℝ] L2Cube d) := LinearMap.mem_ker.mpr hf
  rw [hker] at hfmem
  exact (Submodule.mem_bot ℝ).mp hfmem

/-- Strict positivity of the quadratic form of `schrodingerInvL2` for every nonzero
$f \in L^2((0, 1)^d)$. -/
theorem inner_schrodingerInvL2_self_pos {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x)
    {f : L2Cube d} (hf : f ≠ 0) :
    0 < ⟪schrodingerInvL2 d V hV hV_min hV_lower f, f⟫_ℝ := by
  have hinner :
      ⟪schrodingerInvL2 d V hV hV_min hV_lower f, f⟫_ℝ =
        schrodingerForm d V hV (schrodingerInvW1p d V hV hV_min hV_lower f)
          (schrodingerInvW1p d V hV hV_min hV_lower f) := by
    rw [real_inner_comm]
    exact (isCoercive_schrodingerForm hV hV_min hV_lower).inner_formSolutionOperator_self
      (valueLCube d) f
  rw [hinner]
  have hu_ne : schrodingerInvW1p d V hV hV_min hV_lower f ≠ 0 := fun h0 ↦
    hf (schrodingerInvL2_injective hV hV_min hV_lower (by
      rw [schrodingerInvL2_apply, h0, ← TauCeti.W1p.valueL_apply, map_zero, map_zero]; rfl))
  obtain ⟨C, hC, hcoerc⟩ := isCoercive_schrodingerForm hV hV_min hV_lower
  have hnorm_pos : 0 < ‖schrodingerInvW1p d V hV hV_min hV_lower f‖ := norm_pos_iff.mpr hu_ne
  have hbound := hcoerc (schrodingerInvW1p d V hV hV_min hV_lower f)
  nlinarith [mul_pos hC hnorm_pos]

/-- Operator-norm upper bound `‖schrodingerInvL2‖ ≤ V_min⁻¹`. -/
theorem norm_schrodingerInvL2_le {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    ‖schrodingerInvL2 d V hV hV_min hV_lower‖ ≤ V_min⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hV_min.le) fun f ↦ ?_
  set u := schrodingerInvW1p d V hV hV_min hV_lower f
  set uVal : L2Cube d := TauCeti.W1p.value u
  have h1 : V_min * ‖uVal‖ ^ 2 ≤ schrodingerForm d V hV u u :=
    mul_norm_value_sq_le_schrodingerForm hV hV_lower u
  have h2 : schrodingerForm d V hV u u = ⟪f, uVal⟫_ℝ :=
    schrodingerForm_schrodingerInvW1p hV hV_min hV_lower f u
  have h3 : ⟪f, uVal⟫_ℝ ≤ ‖f‖ * ‖uVal‖ := real_inner_le_norm _ _
  have hval : schrodingerInvL2 d V hV hV_min hV_lower f = uVal :=
    schrodingerInvL2_apply hV hV_min hV_lower f
  rw [hval]
  rcases eq_or_lt_of_le (norm_nonneg uVal) with h0 | hpos
  · rw [← h0]; positivity
  · rw [inv_mul_eq_div, le_div_iff₀' hV_min]
    nlinarith

/-- **Stampacchia positivity of `schrodingerInvL2`**: if $0 \le f$ in $L^2((0, 1)^d)$ (i.e.
$0 \le f(x)$ a.e.), then $0 \le S_V f$ in $L^2((0, 1)^d)$. -/
theorem schrodingerInvL2_nonneg {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x)
    {f : L2Cube d} (hf : 0 ≤ f) :
    0 ≤ schrodingerInvL2 d V hV hV_min hV_lower f := by
  let μ := volume.restrict (SpectralBarron.unitOpenCube d)
  set u := schrodingerInvW1p d V hV hV_min hV_lower f
  set uVal : L2Cube d := TauCeti.W1p.value u
  set v : H1Cube d := TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top le_rfl (-u)
  set vVal : L2Cube d := TauCeti.W1p.value v
  have hint_g : Integrable (fun x ↦ ‖TauCeti.W1p.gradient v x‖ ^ 2) μ :=
    (Lp.memLp (TauCeti.W1p.gradient v)).norm.integrable_sq
  have hint_vsq : Integrable (fun x ↦ V_min * TauCeti.W1p.value v x ^ 2) μ :=
    ((Lp.memLp (TauCeti.W1p.value v)).integrable_sq).const_mul V_min
  have hint_u : Integrable (fun x ↦
      ⟪TauCeti.W1p.gradient (-u) x, TauCeti.W1p.gradient v x⟫_ℝ +
        V x * (TauCeti.W1p.value (-u) x * TauCeti.W1p.value v x)) μ :=
    (L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.gradient (-u)) (TauCeti.W1p.gradient v)).add
      (integrable_potential_mul_value hV (-u) v)
  have hint_f : Integrable (fun x ↦ f x * TauCeti.W1p.value v x) μ :=
    (Lp.memLp f).integrable_mul (Lp.memLp vVal)
  have hint_v : Integrable (fun x ↦ ‖TauCeti.W1p.gradient v x‖ ^ 2 +
      V_min * TauCeti.W1p.value v x ^ 2) μ := hint_g.add hint_vsq
  have hsum_eq : ∫ x, ((⟪TauCeti.W1p.gradient (-u) x, TauCeti.W1p.gradient v x⟫_ℝ +
      V x * (TauCeti.W1p.value (-u) x * TauCeti.W1p.value v x)) +
      f x * TauCeti.W1p.value v x) ∂μ = 0 := by
    rw [integral_add hint_u hint_f, ← schrodingerForm_eq_setIntegral V hV (-u) v, map_neg,
      neg_apply, schrodingerForm_schrodingerInvW1p]
    have hinner : ⟪f, vVal⟫_ℝ = ∫ x, f x * TauCeti.W1p.value v x ∂μ := by
      rw [L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _)
    change -⟪f, vVal⟫_ℝ + ∫ x, f x * TauCeti.W1p.value v x ∂μ = 0
    rw [hinner, neg_add_cancel]
  have hval_ae :
      ∀ᵐ x ∂μ, vVal x = max (TauCeti.W1p.value (-u) x - 0) 0 :=
    TauCeti.W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top le_rfl (-u)
  have hgrad_ae :
      ∀ᵐ x ∂μ, TauCeti.W1p.gradient v x =
        {y | (0 : ℝ) < TauCeti.W1p.value (-u) y}.indicator (TauCeti.W1p.gradient (-u)) x :=
    TauCeti.W1p.gradient_posPartAbove_ae ENNReal.ofNat_ne_top le_rfl (-u)
  have hle :
      ∫ x, (‖TauCeti.W1p.gradient v x‖ ^ 2 +
        V_min * TauCeti.W1p.value v x ^ 2) ∂μ ≤ 0 := by
    rw [← hsum_eq]
    refine integral_mono_ae hint_v (hint_u.add hint_f) ?_
    filter_upwards [(Lp.coeFn_nonneg f).2 hf, hV_lower, hval_ae, hgrad_ae]
      with x hfx hVx hval hgrad
    rw [Pi.zero_apply] at hfx
    change ‖TauCeti.W1p.gradient v x‖ ^ 2 + V_min * vVal x ^ 2 ≤
      ⟪TauCeti.W1p.gradient (-u) x, TauCeti.W1p.gradient v x⟫_ℝ +
        V x * (TauCeti.W1p.value (-u) x * vVal x) + f x * vVal x
    rw [hval, hgrad]
    by_cases hx : 0 < TauCeti.W1p.value (-u) x
    · rw [Set.indicator_of_mem (show x ∈ {y | (0 : ℝ) < TauCeti.W1p.value (-u) y} from hx),
        sub_zero, max_eq_left hx.le, real_inner_self_eq_norm_sq]
      nlinarith [mul_nonneg hfx hx.le,
        mul_le_mul_of_nonneg_right hVx (sq_nonneg (TauCeti.W1p.value (-u) x))]
    · rw [Set.indicator_of_notMem (show x ∉ {y | (0 : ℝ) < TauCeti.W1p.value (-u) y} from hx),
        sub_zero, max_eq_right (not_lt.mp hx)]
      simp
  rw [integral_add hint_g hint_vsq, integral_const_mul] at hle
  have hg_eq : ∫ x, ‖TauCeti.W1p.gradient v x‖ ^ 2 ∂μ = ‖TauCeti.W1p.gradient v‖ ^ 2 :=
    TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq v
  have hv_eq : ∫ x, TauCeti.W1p.value v x ^ 2 ∂μ = ‖vVal‖ ^ 2 :=
    TauCeti.W1p.integral_value_sq_eq_norm_value_sq v
  rw [hg_eq, hv_eq] at hle
  have hv0 : vVal = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg ‖TauCeti.W1p.gradient v‖, sq_nonneg ‖vVal‖]
  have hneg_ae : ∀ᵐ x ∂μ, TauCeti.W1p.value (-u) x = -uVal x :=
    TauCeti.W1p.value_neg_ae u
  have huVal_nonneg : (0 : L2Cube d) ≤ uVal := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hval_ae, Lp.coeFn_zero ℝ 2 μ, hneg_ae] with x hvx hz hneg
    rw [hv0, hz, Pi.zero_apply, sub_zero, hneg] at hvx
    rw [Pi.zero_apply]
    linarith [le_max_left (-uVal x) 0]
  rw [schrodingerInvL2_apply]
  exact huVal_nonneg

end SchrodingerForm

end TauCeti.PDE
