module

public import Mathlib.Analysis.Normed.Group.Submodule
public import TauCeti.Analysis.InnerProductSpace.Positive.MetricChange.Orientation
public import TauCeti.LinearAlgebra.CliffordAlgebra.BaseChange
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Map

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.NhdsWithin
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.InnerProductSpace.Positive.FunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Positive.MetricChange.Smooth
import TauCeti.Analysis.InnerProductSpace.Positive.Sylvester
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Complex
import TauCeti.LinearAlgebra.CliffordAlgebra.Module.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.SpinorNorm

/-!
# Bourguignon–Gauduchon Metric Gauge and Spinor Isometry

Develops the canonical Bourguignon–Gauduchon metric gauge isomorphism
`b^g_h = (A^g_h)^{-1/2} : (V, g) ≃ (V, h)` between positive inner products on a real inner product
space `(V, g)`, its smooth Fréchet derivative `-(1 / 2) • (·)♯` at `g`, equivariant lifts to
orthonormal frames, orthogonal/special orthogonal groups, Clifford algebras, Spin groups, and
Hermitian Clifford spinor modules, and the symmetric energy–momentum tensor governing first-order
metric variations of Dirac operators.

All results are proved under standard Lean axioms.

## References

* J.-P. Bourguignon and P. Gauduchon, *Spineurs, opérateurs de Dirac et variations de métriques*,
  Comm. Math. Phys. 144 (1992), 581–599.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989.
-/

public section
noncomputable section
namespace Geometry.SpinWeylBourguignonGaud
open InnerProductSpace CliffordAlgebra QuadraticMap
open scoped InnerProductSpace ContDiff ComplexOrder
local postfix:1024 "♯" => InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ)

/-! ## Section 1: Bourguignon–Gauduchon Metric Gauge, Uniqueness & Fréchet Derivative -/

section Gauge

/-- The subspace of continuous symmetric real bilinear forms on `V`. -/
def symBilinSubmodule (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Submodule ℝ (V →L[ℝ] V →L[ℝ] ℝ) where
  carrier := {k | ∀ u v, k u v = k v u}
  add_mem' ha hb u v := by simp [ha u v, hb u v]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hk u v := by simp [hk u v]

/-- The ambient inner product `innerSL ℝ` as an element of `symBilinSubmodule V`. -/
def innerSLSymBilin (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    symBilinSubmodule V := ⟨innerSL ℝ, fun _ _ ↦ real_inner_comm _ _⟩

/-- The Riesz operator map `k ↦ k♯` as `(V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V)`. -/
def rieszBilinCLM (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun k ↦ k♯
      map_add' := fun _ _ ↦ by
        ext u; apply ext_inner_right ℝ; intro v; simp [inner_add_left]
      map_smul' := fun _ _ ↦ by
        ext u; apply ext_inner_right ℝ; intro v; simp [inner_smul_left, smul_eq_mul] }

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

@[simp] theorem mem_symBilinSubmodule_iff {k : V →L[ℝ] V →L[ℝ] ℝ} :
    k ∈ symBilinSubmodule V ↔ ∀ u v, k u v = k v u := by rfl

@[simp] theorem coe_innerSLSymBilin :
    (innerSLSymBilin V : V →L[ℝ] V →L[ℝ] ℝ) = innerSL ℝ := by rfl

section Complete
variable [CompleteSpace V]

/-- The canonical Bourguignon–Gauduchon metric gauge `b^g_h = (A^g_h)^{-1/2} : V ≃L[ℝ] V`. -/
def bgGauge (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) : V ≃L[ℝ] V :=
  h.metricChangeEquiv hH

theorem bgGauge_def (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    bgGauge h hH = h.metricChangeEquiv hH := by rfl

@[simp] theorem coe_bgGauge (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    (bgGauge h hH : V →L[ℝ] V) = h.metricChangeTransport := by
  rw [bgGauge, ContinuousLinearMap.coe_metricChangeEquiv]

@[simp] theorem coe_bgGauge_symm (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    ((bgGauge h hH).symm : V →L[ℝ] V) = CFC.sqrt h♯ := by
  rw [bgGauge, ContinuousLinearMap.coe_metricChangeEquiv_symm]

@[simp] theorem bgGauge_apply (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) (v : V) :
    bgGauge h hH v = h.metricChangeTransport v := by
  rw [bgGauge, ContinuousLinearMap.metricChangeEquiv_apply]

@[simp] theorem bgGauge_symm_apply (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) (v : V) :
    (bgGauge h hH).symm v = CFC.sqrt h♯ v := by
  rw [bgGauge, ContinuousLinearMap.metricChangeEquiv_symm_apply]

@[simp] theorem bgGauge_innerSL (hR : IsStrictlyPositive (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)♯) :
    bgGauge (innerSL ℝ) hR = ContinuousLinearEquiv.refl ℝ V := by
  rw [bgGauge, ContinuousLinearMap.metricChangeEquiv_innerSL hR]

/-- The canonical Bourguignon–Gauduchon metric gauge `b^h_k : V ≃L[ℝ] V` between `h` and `k`. -/
def bgGaugeBetween (h k : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (hK : IsStrictlyPositive k♯) : V ≃L[ℝ] V :=
  (h.metricChangeEquiv hH).symm.trans
    (((k.bilinearComp h.metricChangeTransport h.metricChangeTransport).metricChangeEquiv
      (ContinuousLinearMap.isStrictlyPositive_bilinearComp_metricChangeTransport h k hH hK)).trans
      (h.metricChangeEquiv hH))

@[simp] theorem coe_bgGaugeBetween (h k : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (hK : IsStrictlyPositive k♯) :
    (bgGaugeBetween h k hH hK : V →L[ℝ] V) = h.metricChangeBetween k := by
  ext x; simp [bgGaugeBetween, ContinuousLinearMap.metricChangeBetween_def]

@[simp] theorem bgGaugeBetween_apply (h k : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (hK : IsStrictlyPositive k♯) (v : V) :
    bgGaugeBetween h k hH hK v = h.metricChangeBetween k v := by
  rw [← ContinuousLinearEquiv.coe_coe, coe_bgGaugeBetween]

@[simp] theorem bgGaugeBetween_self (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    bgGaugeBetween h h hH hH = ContinuousLinearEquiv.refl ℝ V := by
  ext x; simp [ContinuousLinearMap.metricChangeBetween_self h hH]

@[simp] theorem bgGaugeBetween_innerSL (k : V →L[ℝ] V →L[ℝ] ℝ)
    (hR : IsStrictlyPositive (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)♯) (hK : IsStrictlyPositive k♯) :
    bgGaugeBetween (innerSL ℝ) k hR hK = bgGauge k hK := by ext x; simp

theorem bgGaugeBetween_symm (h k : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (hK : IsStrictlyPositive k♯) :
    (bgGaugeBetween h k hH hK).symm = bgGaugeBetween k h hK hH := by
  let S : V →L[ℝ] V := ((bgGaugeBetween h k hH hK).symm : V →L[ℝ] V)
  have hTS (x : V) : h.metricChangeBetween k (S x) = x := by
    rw [← coe_bgGaugeBetween h k hH hK]; exact (bgGaugeBetween h k hH hK).apply_symm_apply x
  have hiso (u v : V) : h (S u) (S v) = k u v := by
    rw [← ContinuousLinearMap.apply_metricChangeBetween_metricChangeBetween h k hH hK, hTS, hTS]
  have hsymh (u v : V) : h u v = h v u := by
    rw [← continuousLinearMapOfBilin_apply (𝕜 := ℝ) h,
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hH.nonneg).inner_left_eq_inner_right,
      real_inner_comm, continuousLinearMapOfBilin_apply]
  have hS_eq : k.metricChangeBetween h = S := by
    rw [ContinuousLinearMap.metricChangeBetween_eq_iff k h hK hH]
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_, hiso⟩
    · rw [← hiso (S u) v, ← hiso u (S v)]
      have heq := ContinuousLinearMap.apply_metricChangeBetween_left_eq_right
        h k hH (S (S u)) (S (S v))
      rw [hTS, hTS] at heq; exact heq.symm
    · rw [← hiso (S u) u, hsymh (S (S u)) (S u)]
      have hpos : 0 ≤ h (h.metricChangeBetween k (S (S u))) (S (S u)) := by
        rcases eq_or_ne (S (S u)) 0 with h0 | hne
        · simp [h0]
        · exact (ContinuousLinearMap.apply_metricChangeBetween_pos h k hH hK hne).le
      rwa [hTS (S u)] at hpos
  ext x; rw [bgGaugeBetween_apply, hS_eq]; rfl

theorem bgGaugeBetween_comp_bgGauge (h k : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (hK : IsStrictlyPositive k♯) (x : V) :
    bgGaugeBetween h k hH hK (bgGauge h hH x) =
      bgGauge k hK (h.metricChangeCompositionCorrection k hH hK x) := by
  simpa [mul_apply_eq_comp] using congrArg (fun L : V →L[ℝ] V ↦ L x)
    (ContinuousLinearMap.metricChangeBetween_mul_metricChangeTransport h k hH hK)

end Complete

section FiniteDim

variable [FiniteDimensional ℝ V]

theorem bgGauge_isSymmetric (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    ((bgGauge h hH : V →L[ℝ] V) : V →ₗ[ℝ] V).IsSymmetric := by
  rw [coe_bgGauge]
  exact (ContinuousLinearMap.isPositive_iff _).mp (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (ContinuousLinearMap.isStrictlyPositive_metricChangeTransport hH).nonneg) |>.1

theorem bgGauge_isStrictlyPositive (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    IsStrictlyPositive (bgGauge h hH : V →L[ℝ] V) := by
  rw [coe_bgGauge]; exact ContinuousLinearMap.isStrictlyPositive_metricChangeTransport hH

theorem bgGauge_det_pos (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    0 < (bgGauge h hH : V →L[ℝ] V).det := by
  rw [coe_bgGauge]; exact ContinuousLinearMap.det_metricChangeTransport_pos hH

theorem bgGauge_isometry (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) (u v : V) :
    h (bgGauge h hH u) (bgGauge h hH v) = ⟪u, v⟫_ℝ := by
  simp [ContinuousLinearMap.apply_metricChangeTransport_metricChangeTransport hH]

theorem bgGauge_eq_of_nonneg_isometry (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯)
    {S : V →L[ℝ] V} (hS : 0 ≤ S) (hiso : ∀ u v, h (S u) (S v) = ⟪u, v⟫_ℝ) :
    S = (bgGauge h hH : V →L[ℝ] V) := by
  rw [coe_bgGauge]
  have hSHS : S * h♯ * S = 1 := by
    ext u; apply ext_inner_right ℝ; intro v
    rw [mul_apply_eq_comp, mul_apply_eq_comp, one_apply_eq_self,
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hS).inner_left_eq_inner_right,
      InnerProductSpace.continuousLinearMapOfBilin_apply, hiso]
  exact ((ContinuousLinearMap.metricChangeTransport_eq_iff hH).mpr ⟨hS, hSHS⟩).symm

theorem bgGauge_eq_of_isSymmetric_nonneg_isometry (h : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) {S : V →L[ℝ] V} (hsym : (S : V →ₗ[ℝ] V).IsSymmetric)
    (hnonneg : ∀ v, 0 ≤ ⟪S v, v⟫_ℝ) (hiso : ∀ u v, h (S u) (S v) = ⟪u, v⟫_ℝ) :
    S = (bgGauge h hH : V →L[ℝ] V) :=
  bgGauge_eq_of_nonneg_isometry h hH (ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.isPositive_iff S).mpr ⟨hsym, hnonneg⟩)) hiso

/-- **Bourguignon–Gauduchon Gauge Theorem**: `b^g_h` is `g`-symmetric, strictly positive,
orientation-preserving, an isometry `(V, g) ≅ (V, h)`, and the unique positive self-adjoint
isometry from `(V, g)` to `(V, h)`. -/
theorem bourguignonGauduchonGauge_uniquePosSymm
    (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    ((bgGauge h hH : V →L[ℝ] V) : V →ₗ[ℝ] V).IsSymmetric ∧
      IsStrictlyPositive (bgGauge h hH : V →L[ℝ] V) ∧ 0 < (bgGauge h hH : V →L[ℝ] V).det ∧
      (∀ u v, h (bgGauge h hH u) (bgGauge h hH v) = ⟪u, v⟫_ℝ) ∧
      (∀ S : V →L[ℝ] V, 0 ≤ S → (∀ u v, h (S u) (S v) = ⟪u, v⟫_ℝ) →
        S = (bgGauge h hH : V →L[ℝ] V)) :=
  ⟨bgGauge_isSymmetric h hH, bgGauge_isStrictlyPositive h hH, bgGauge_det_pos h hH,
    bgGauge_isometry h hH, fun _ hS hiso ↦ bgGauge_eq_of_nonneg_isometry h hH hS hiso⟩

theorem bgGauge_orthonormal (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯)
    {ι : Type*} [DecidableEq ι] {b : ι → V} (hb : Orthonormal ℝ b) (i j : ι) :
    h (bgGauge h hH (b i)) (bgGauge h hH (b j)) = if i = j then 1 else 0 := by
  simp [ContinuousLinearMap.apply_metricChangeTransport_of_orthonormal hH hb i j]

theorem bgGauge_orthonormalBasis_apply (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V) (i j : ι) :
    h (bgGauge h hH (b i)) (bgGauge h hH (b j)) = if i = j then 1 else 0 :=
  bgGauge_orthonormal h hH b.orthonormal i j

@[simp] theorem rieszBilinCLM_apply (k : V →L[ℝ] V →L[ℝ] ℝ) : rieszBilinCLM V k = k♯ := by
  rw [rieszBilinCLM]; rfl

/-- Positive definite symmetric bilinear forms form an open cone inside `symBilinSubmodule V`. -/
theorem isOpen_strictlyPositive_symBilin :
    IsOpen {k : symBilinSubmodule V | IsStrictlyPositive (k : V →L[ℝ] V →L[ℝ] ℝ)♯} := by
  rw [Metric.isOpen_iff]; intro k₀ hk₀
  let k0 : V →L[ℝ] V →L[ℝ] ℝ := k₀
  let T := k0.metricChangeTransport
  refine ⟨(‖T‖ ^ 2 + 1)⁻¹, by positivity, fun k hk ↦ ?_⟩
  rw [Set.mem_ofPred_eq, isStrictlyPositive_continuousLinearMapOfBilin_iff]
  refine ⟨k.2, fun v hv ↦ ?_⟩
  have hk₀_pos := (isStrictlyPositive_continuousLinearMapOfBilin_iff.mp hk₀).2 v hv
  have hv_norm : ‖v‖ ≤ ‖T‖ * ‖CFC.sqrt k0♯ v‖ := by
    simpa [T, k0, ContinuousLinearMap.metricChangeTransport_apply_sqrt_apply hk₀ v] using
      T.le_opNorm (CFC.sqrt k0♯ v)
  have hsqrt : ‖CFC.sqrt k0♯ v‖ ^ 2 = k0 v v := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.inner_sqrt_apply_sqrt_apply hk₀.nonneg]
  have hsq : ‖v‖ ^ 2 ≤ ‖T‖ ^ 2 * k0 v v :=
    (pow_le_pow_left₀ (norm_nonneg _) hv_norm 2).trans_eq (by rw [mul_pow, hsqrt])
  have hlow : (‖T‖ ^ 2 + 1)⁻¹ * ‖v‖ ^ 2 < k0 v v :=
    (inv_mul_lt_iff₀ (by positivity)).mpr (by nlinarith [hk₀_pos])
  have hdist : ‖k₀ - k‖ < (‖T‖ ^ 2 + 1)⁻¹ := by
    simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hk
  let d : V →L[ℝ] V →L[ℝ] ℝ := ((k₀ - k : symBilinSubmodule V) : V →L[ℝ] V →L[ℝ] ℝ)
  have hnorm_le : |k0 v v - (k : V →L[ℝ] V →L[ℝ] ℝ) v v| ≤ ‖k₀ - k‖ * ‖v‖ ^ 2 := by
    rw [show k0 v v - (k : V →L[ℝ] V →L[ℝ] ℝ) v v = d v v by simp [d, k0], ← Real.norm_eq_abs]
    calc ‖d v v‖ ≤ ‖d v‖ * ‖v‖ := (d v).le_opNorm v
      _ ≤ ‖k₀ - k‖ * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (d.le_opNorm v) (norm_nonneg _)
      _ = ‖k₀ - k‖ * ‖v‖ ^ 2 := by ring
  linarith [(abs_lt.mp (hnorm_le.trans_lt
    (mul_lt_mul_of_pos_right hdist (sq_pos_of_pos (norm_pos_iff.mpr hv))))).2]

theorem contDiffOn_metricChangeTransport_symBilin {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun k : symBilinSubmodule V ↦ (k : V →L[ℝ] V →L[ℝ] ℝ).metricChangeTransport)
      {k : symBilinSubmodule V | IsStrictlyPositive (k : V →L[ℝ] V →L[ℝ] ℝ)♯} :=
  (ContinuousLinearMap.contDiffOn_metricChangeTransport (E := V) (n := n)).comp
    (symBilinSubmodule V).subtypeL.contDiff.contDiffOn fun _ hk ↦ hk

theorem contDiffAt_metricChangeTransport_symBilin {n : ℕ∞ω} :
    ContDiffAt ℝ n (fun k : symBilinSubmodule V ↦ (k : V →L[ℝ] V →L[ℝ] ℝ).metricChangeTransport)
      (innerSLSymBilin V) :=
  contDiffOn_metricChangeTransport_symBilin.contDiffAt <| isOpen_strictlyPositive_symBilin.mem_nhds
    (by rw [Set.mem_ofPred_eq, coe_innerSLSymBilin, continuousLinearMapOfBilin_innerSL]
        exact isStrictlyPositive_one)

/-- Full Fréchet derivative of `metricChangeTransport` at `innerSL ℝ` on `symBilinSubmodule V`. -/
theorem hasFDerivAt_metricChangeTransport_symBilin :
    HasFDerivAt (fun k : symBilinSubmodule V ↦ (k : V →L[ℝ] V →L[ℝ] ℝ).metricChangeTransport)
      ((-(1 / 2 : ℝ) • rieszBilinCLM V).comp (symBilinSubmodule V).subtypeL)
      (innerSLSymBilin V) := by
  let g : symBilinSubmodule V → V →L[ℝ] V := fun k ↦ (k : V →L[ℝ] V →L[ℝ] ℝ).metricChangeTransport
  have hg_diff : DifferentiableAt ℝ g (innerSLSymBilin V) :=
    (contDiffAt_metricChangeTransport_symBilin (n := 1)).differentiableAt one_ne_zero
  have hderiv_eval (k : symBilinSubmodule V) :
      fderiv ℝ g (innerSLSymBilin V) k = -(1 / 2 : ℝ) • (k : V →L[ℝ] V →L[ℝ] ℝ)♯ := by
    let K := (k : V →L[ℝ] V →L[ℝ] ℝ)♯
    let γ : ℝ → symBilinSubmodule V := fun t ↦ innerSLSymBilin V + t • k
    have hγ : HasDerivAt γ k 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const k).const_add (innerSLSymBilin V)
    have hγ0 : γ 0 = innerSLSymBilin V := by simp [γ]
    have hφ := (hγ0.symm ▸ hg_diff.hasFDerivAt).comp_hasDerivAt 0 hγ
    have hψ : HasDerivAt (fun t : ℝ ↦ (1 : V →L[ℝ] V) + t • K) K 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const K).const_add (1 : V →L[ℝ] V)
    have hev : (fun t : ℝ ↦ (g ∘ γ) t * ((1 : V →L[ℝ] V) + t • K) * (g ∘ γ) t) =ᶠ[nhds 0]
        fun _ ↦ (1 : V →L[ℝ] V) := by
      filter_upwards [hγ.continuousAt.preimage_mem_nhds (by
        rw [hγ0]; exact isOpen_strictlyPositive_symBilin.mem_nhds (by
          rw [Set.mem_ofPred_eq, coe_innerSLSymBilin, continuousLinearMapOfBilin_innerSL]
          exact isStrictlyPositive_one))] with t ht
      rw [← show (γ t : V →L[ℝ] V →L[ℝ] ℝ)♯ = (1 : V →L[ℝ] V) + t • K by
        ext u; apply ext_inner_right ℝ; intro v
        simp [γ, K, inner_add_left, inner_smul_left, continuousLinearMapOfBilin_apply, smul_eq_mul]]
      exact ContinuousLinearMap.metricChangeTransport_mul_mul_self ht
    have hzero := ((hφ.mul hψ).mul hφ).unique
      ((hasDerivAt_const (0 : ℝ) (1 : V →L[ℝ] V)).congr_of_eventuallyEq hev)
    have hg0 : g (innerSLSymBilin V) = 1 := by simp [g]
    simp only [Function.comp_def, Pi.mul_apply, hγ0, zero_smul, add_zero, hg0, mul_one,
      one_mul] at hzero
    let D := fderiv ℝ g (innerSLSymBilin V) k
    have h2 : (2 : ℝ) • D = -K := eq_neg_of_add_eq_zero_left
      (by rw [two_smul, add_assoc, add_comm D K, ← add_assoc]; exact hzero)
    change D = -(1 / 2 : ℝ) • K
    rw [show D = ((1 / 2 : ℝ) * 2) • D by norm_num, mul_smul, h2, smul_neg, neg_smul]
  convert hg_diff.hasFDerivAt using 1
  ext k x; simpa using (congrArg (fun L : V →L[ℝ] V ↦ L x) (hderiv_eval k)).symm

theorem hasFDerivWithinAt_metricChangeTransport_symBilin :
    HasFDerivWithinAt (fun k : V →L[ℝ] V →L[ℝ] ℝ ↦ k.metricChangeTransport)
      (-(1 / 2 : ℝ) • rieszBilinCLM V) (symBilinSubmodule V : Set (V →L[ℝ] V →L[ℝ] ℝ))
      (innerSL ℝ) := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp (hasFDerivAt_metricChangeTransport_symBilin (V := V)).isLittleO)
      hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδpos, fun k hkball hksym ↦ ?_⟩
  let k' : symBilinSubmodule V := ⟨k, hksym⟩
  let g0 : V →L[ℝ] V →L[ℝ] ℝ := innerSLSymBilin V
  have hnorm : ‖k' - innerSLSymBilin V‖ = ‖k - g0‖ :=
    (Submodule.norm_coe (k' - innerSLSymBilin V)).symm
  simpa only [Submodule.coe_sub, coe_innerSLSymBilin, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, smul_apply, rieszBilinCLM_apply, hnorm, k', g0] using
    hδ (y := k') hkball

theorem hasDerivAt_metricChangeTransport_innerSL {k : V →L[ℝ] V →L[ℝ] ℝ}
    (hk : ∀ u v, k u v = k v u) :
    HasDerivAt
      (fun t : ℝ ↦ ((innerSLSymBilin V : V →L[ℝ] V →L[ℝ] ℝ) + t • k).metricChangeTransport)
      (-(1 / 2 : ℝ) • k♯) 0 := by
  let k' : symBilinSubmodule V := ⟨k, hk⟩
  have hγ : HasDerivAt (fun t : ℝ ↦ innerSLSymBilin V + t • k') k' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const k').const_add (innerSLSymBilin V)
  have hf : HasFDerivAt
      (fun m : symBilinSubmodule V ↦ (m : V →L[ℝ] V →L[ℝ] ℝ).metricChangeTransport)
      ((-(1 / 2 : ℝ) • rieszBilinCLM V).comp (symBilinSubmodule V).subtypeL)
      (innerSLSymBilin V + (0 : ℝ) • k') := by
    simpa using (hasFDerivAt_metricChangeTransport_symBilin (V := V))
  simpa [Function.comp_def, k'] using hf.comp_hasDerivAt 0 hγ

end FiniteDim
end Gauge

/-! ## Section 2: Quadratic Forms, Frame Lifts, Clifford Algebras & Spin Groups -/

section CliffordSpinLifts

/-- The Riemannian negative-definite quadratic form `v ↦ -h v v`. -/
def metricNegQuad {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h : V →L[ℝ] V →L[ℝ] ℝ) : QuadraticForm ℝ V where
  toFun v := -h v v
  toFun_smul a v := by simp [smul_eq_mul]; ring
  exists_companion' :=
    ⟨LinearMap.mk₂ ℝ (fun u v ↦ -(h u v + h v u))
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring),
      fun _ _ ↦ by simp; ring⟩

/-- The canonical negative-definite quadratic form `v ↦ -‖v‖ ^ 2` of `V`. -/
@[expose]
def ambientNegQuad (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    QuadraticForm ℝ V := metricNegQuad (innerSL ℝ)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

@[simp] theorem metricNegQuad_apply (h : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    metricNegQuad h v = -h v v := by rw [metricNegQuad]; rfl

@[simp] theorem ambientNegQuad_apply (v : V) : ambientNegQuad V v = -‖v‖ ^ 2 := by
  rw [ambientNegQuad, metricNegQuad_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq]

theorem neg_ambientNegQuad_posDef : (-ambientNegQuad V).PosDef := by
  rw [QuadraticMap.posDef_iff_nonneg]; exact ⟨fun _ ↦ by simp, fun _ hx ↦ by simpa using hx⟩

theorem metricNegQuad_neg_posDef [FiniteDimensional ℝ V]
    (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) : (-metricNegQuad h).PosDef := by
  rw [QuadraticMap.posDef_iff_nonneg]
  have hpos := (isStrictlyPositive_continuousLinearMapOfBilin_iff.mp hH).2
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx0 <;> [simp; simpa using (hpos x hx0).le]
  · by_contra hx0; exact (hpos x hx0).ne' (by simpa using hx)

theorem metricNegQuad_nondegenerate [FiniteDimensional ℝ V]
    (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) : (metricNegQuad h).Nondegenerate :=
  (QuadraticMap.nondegenerate_neg _).mp (metricNegQuad_neg_posDef h hH).anisotropic.nondegenerate

section Complete
variable [CompleteSpace V]

/-- The quadratic isometry equivalence `(V, -‖·‖²) ≃qᵢ (V, -h)` induced by `bgGauge h hH`. -/
def bgQuadraticIsometryEquiv (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    (ambientNegQuad V).IsometryEquiv (metricNegQuad h) where
  toLinearEquiv := (bgGauge h hH).toLinearEquiv
  map_app' v := by simp [ContinuousLinearMap.apply_metricChangeTransport_metricChangeTransport hH]

@[simp] theorem coe_bgQuadraticIsometryEquiv (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    ((bgQuadraticIsometryEquiv h hH : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) =
      ((bgGauge h hH : V →L[ℝ] V) : V →ₗ[ℝ] V) := by rw [bgQuadraticIsometryEquiv]; rfl

@[simp] theorem bgQuadraticIsometryEquiv_apply (h : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (v : V) :
    bgQuadraticIsometryEquiv h hH v = bgGauge h hH v := by rw [bgQuadraticIsometryEquiv]; rfl

@[simp] theorem bgQuadraticIsometryEquiv_symm_apply (h : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (v : V) :
    (bgQuadraticIsometryEquiv h hH).symm v = (bgGauge h hH).symm v := by
  rw [bgQuadraticIsometryEquiv]; rfl

@[simp] theorem bgQuadraticIsometryEquiv_innerSL
    (hR : IsStrictlyPositive (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)♯) :
    bgQuadraticIsometryEquiv (innerSL ℝ) hR = QuadraticMap.IsometryEquiv.refl (ambientNegQuad V) :=
  DFunLike.ext _ _ fun _ ↦ by simp; rfl

/-- The quadratic isometry equivalence `(V, -h) ≃qᵢ (V, -k)` induced by `bgGaugeBetween`. -/
def bgQuadraticIsometryEquivBetween (h k : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (hK : IsStrictlyPositive k♯) :
    (metricNegQuad h).IsometryEquiv (metricNegQuad k) where
  toLinearEquiv := (bgGaugeBetween h k hH hK).toLinearEquiv
  map_app' v := by
    simp [ContinuousLinearMap.apply_metricChangeBetween_metricChangeBetween h k hH hK]

@[simp] theorem bgQuadraticIsometryEquivBetween_apply (h k : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (hK : IsStrictlyPositive k♯) (v : V) :
    bgQuadraticIsometryEquivBetween h k hH hK v = bgGaugeBetween h k hH hK v := by
  rw [bgQuadraticIsometryEquivBetween]; rfl

@[simp] theorem bgQuadraticIsometryEquivBetween_symm (h k : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (hK : IsStrictlyPositive k♯) :
    (bgQuadraticIsometryEquivBetween h k hH hK).symm = bgQuadraticIsometryEquivBetween k h hK hH :=
  DFunLike.ext _ _ fun v ↦ by
    change (bgGaugeBetween h k hH hK).symm v = bgGaugeBetween k h hK hH v; rw [bgGaugeBetween_symm]

@[simp] theorem bgQuadraticIsometryEquivBetween_self (h : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) :
    bgQuadraticIsometryEquivBetween h h hH hH = QuadraticMap.IsometryEquiv.refl (metricNegQuad h) :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- The orthogonal composition correction as a self-isometry of `ambientNegQuad V`. -/
def bgCorrectionIsometryEquiv (h k : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (hK : IsStrictlyPositive k♯) :
    (ambientNegQuad V).IsometryEquiv (ambientNegQuad V) where
  toLinearEquiv := (h.metricChangeCompositionCorrection k hH hK).toLinearEquiv
  map_app' v := by
    rw [ambientNegQuad_apply, ambientNegQuad_apply]
    exact congrArg (fun r : ℝ ↦ -r ^ 2) ((h.metricChangeCompositionCorrection k hH hK).norm_map' v)

@[simp] theorem bgCorrectionIsometryEquiv_apply (h k : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (hK : IsStrictlyPositive k♯) (v : V) :
    bgCorrectionIsometryEquiv h k hH hK v = h.metricChangeCompositionCorrection k hH hK v := by
  rw [bgCorrectionIsometryEquiv]; rfl

theorem bgQuadraticIsometryEquiv_trans_between (h k : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (hK : IsStrictlyPositive k♯) :
    (bgQuadraticIsometryEquiv h hH).trans (bgQuadraticIsometryEquivBetween h k hH hK) =
      (bgCorrectionIsometryEquiv h k hH hK).trans (bgQuadraticIsometryEquiv k hK) :=
  DFunLike.ext _ _ fun v ↦ by
    simp only [QuadraticMap.IsometryEquiv.trans_apply, bgQuadraticIsometryEquiv_apply,
      bgQuadraticIsometryEquivBetween_apply, bgCorrectionIsometryEquiv_apply,
      bgGaugeBetween_comp_bgGauge]

/-- The Clifford algebra isomorphism `Cl(V, -g) ≃ₐ[ℝ] Cl(V, -h)` induced by `b^g_h`. -/
def bgCliffordEquiv (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    CliffordAlgebra (ambientNegQuad V) ≃ₐ[ℝ] CliffordAlgebra (metricNegQuad h) :=
  CliffordAlgebra.equivOfIsometry (bgQuadraticIsometryEquiv h hH)

@[simp] theorem bgCliffordEquiv_ι (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) (v : V) :
    bgCliffordEquiv h hH (ι (ambientNegQuad V) v) = ι (metricNegQuad h) (bgGauge h hH v) := by
  rw [bgCliffordEquiv, CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]; simp

@[simp] theorem bgCliffordEquiv_symm_ι (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯)
    (v : V) : (bgCliffordEquiv h hH).symm (ι (metricNegQuad h) v) =
      ι (ambientNegQuad V) ((bgGauge h hH).symm v) := by
  rw [bgCliffordEquiv, CliffordAlgebra.equivOfIsometry_symm,
    CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]; simp

@[simp] theorem bgCliffordEquiv_innerSL
    (hR : IsStrictlyPositive (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)♯) :
    bgCliffordEquiv (innerSL ℝ) hR = AlgEquiv.refl := by
  apply AlgEquiv.ext; intro x; change bgCliffordEquiv (innerSL ℝ) hR x = x
  induction x using CliffordAlgebra.induction with
  | algebraMap _ => rw [AlgEquiv.commutes]; rfl
  | ι _ => rw [bgCliffordEquiv_ι, bgGauge_innerSL, ContinuousLinearEquiv.refl_apply]; rfl
  | mul _ _ ha hb => rw [map_mul, ha, hb]; rfl | add _ _ ha hb => rw [map_add, ha, hb]; rfl

/-- The even Clifford algebra isomorphism `Cl⁰(V, -g) ≃ₐ[ℝ] Cl⁰(V, -h)` induced by `b^g_h`. -/
def bgEvenCliffordEquiv (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    even (ambientNegQuad V) ≃ₐ[ℝ] even (metricNegQuad h) :=
  CliffordAlgebra.evenEquivOfIsometry (bgQuadraticIsometryEquiv h hH)

/-- The Spin group isomorphism `Spin(V, -g) ≃* Spin(V, -h)` induced by `b^g_h`. -/
def bgSpinEquiv (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    spinGroup (ambientNegQuad V) ≃* spinGroup (metricNegQuad h) :=
  (bgQuadraticIsometryEquiv h hH).spinGroupEquiv

@[simp] theorem coe_bgSpinEquiv_apply (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯)
    (s : spinGroup (ambientNegQuad V)) : (bgSpinEquiv h hH s : CliffordAlgebra (metricNegQuad h)) =
      bgCliffordEquiv h hH (s : CliffordAlgebra (ambientNegQuad V)) := by
  rw [bgSpinEquiv, bgCliffordEquiv, QuadraticMap.IsometryEquiv.spinGroupEquiv_apply,
    QuadraticMap.Isometry.coe_spinGroupMap_apply, CliffordAlgebra.equivOfIsometry_apply]

@[simp] theorem bgSpinEquiv_innerSL
    (hR : IsStrictlyPositive (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)♯) :
    bgSpinEquiv (innerSL ℝ) hR = MulEquiv.refl (spinGroup (ambientNegQuad V)) := by
  apply MulEquiv.ext; intro s; apply Subtype.ext
  change (bgSpinEquiv (innerSL ℝ) hR s : CliffordAlgebra (metricNegQuad (innerSL ℝ))) =
    (s : CliffordAlgebra (ambientNegQuad V))
  rw [coe_bgSpinEquiv_apply, bgCliffordEquiv_innerSL]; rfl

/-- Conjugation isomorphism `O(V, -g) ≃* O(V, -h)` induced by `b^g_h`. -/
def bgOrthogonalCongr (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    TauCeti.QuadraticMap.orthogonalGroup (ambientNegQuad V) ≃*
      TauCeti.QuadraticMap.orthogonalGroup (metricNegQuad h) :=
  (bgQuadraticIsometryEquiv h hH).orthogonalGroupCongr

/-- Conjugation isomorphism `SO(V, -g) ≃* SO(V, -h)` induced by `b^g_h`. -/
def bgSpecialOrthogonalCongr (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    TauCeti.QuadraticMap.specialOrthogonalGroup (ambientNegQuad V) ≃*
      TauCeti.QuadraticMap.specialOrthogonalGroup (metricNegQuad h) :=
  (bgQuadraticIsometryEquiv h hH).specialOrthogonalGroupCongr

@[simp] theorem coe_bgOrthogonalCongr_apply (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯)
    (A : TauCeti.QuadraticMap.orthogonalGroup (ambientNegQuad V)) (v : V) :
    (bgOrthogonalCongr h hH A : V ≃ₗ[ℝ] V) v =
      bgGauge h hH ((A : V ≃ₗ[ℝ] V) ((bgGauge h hH).symm v)) := by
  rw [bgOrthogonalCongr, QuadraticMap.IsometryEquiv.coe_orthogonalGroupCongr_apply]; simp

@[simp] theorem coe_bgSpecialOrthogonalCongr_apply (h : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯)
    (A : TauCeti.QuadraticMap.specialOrthogonalGroup (ambientNegQuad V)) (v : V) :
    (bgSpecialOrthogonalCongr h hH A : V ≃ₗ[ℝ] V) v =
      bgGauge h hH ((A : V ≃ₗ[ℝ] V) ((bgGauge h hH).symm v)) := by
  rw [bgSpecialOrthogonalCongr,
    QuadraticMap.IsometryEquiv.coe_specialOrthogonalGroupCongr_apply]; simp

theorem bgSpecialOrthogonalCongr_spinToSpecialOrthogonal (h : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (s : spinGroup (ambientNegQuad V)) :
    bgSpecialOrthogonalCongr h hH (CliffordAlgebra.spinToSpecialOrthogonal (ambientNegQuad V) s) =
      CliffordAlgebra.spinToSpecialOrthogonal (metricNegQuad h) (bgSpinEquiv h hH s) :=
  (bgQuadraticIsometryEquiv h hH).specialOrthogonalGroupCongr_spinToSpecialOrthogonal s

theorem bgGauge_spinVectorAction (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯)
    (s : spinGroup (ambientNegQuad V)) (v : V) :
    bgGauge h hH (CliffordAlgebra.spinVectorAction (ambientNegQuad V) s v) =
      CliffordAlgebra.spinVectorAction (metricNegQuad h) (bgSpinEquiv h hH s) (bgGauge h hH v) := by
  have hact := (bgQuadraticIsometryEquiv h hH).apply_spinVectorAction_symm_spinGroupMap
    (bgSpinEquiv h hH s) v
  rwa [← QuadraticMap.IsometryEquiv.spinGroupEquiv_apply,
    ← QuadraticMap.IsometryEquiv.spinGroupEquiv_symm, bgSpinEquiv,
      MulEquiv.symm_apply_apply] at hact
end Complete

section FiniteDimLift
variable [FiniteDimensional ℝ V]
theorem exists_spinLift_metricChangeCompositionCorrection (h k : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (hK : IsStrictlyPositive k♯) :
    ∃ s : spinGroup (ambientNegQuad V), ∀ v : V,
      CliffordAlgebra.spinVectorAction (ambientNegQuad V) s v =
        h.metricChangeCompositionCorrection k hH hK v := by
  let C := h.metricChangeCompositionCorrection k hH hK
  have hmemO : C.toLinearEquiv ∈ TauCeti.QuadraticMap.orthogonalGroup (ambientNegQuad V) :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun m ↦ by
      simp only [ambientNegQuad_apply, LinearIsometryEquiv.coe_toLinearEquiv, C]
      rw [LinearIsometryEquiv.norm_map]
  have hdet1 : ((C : V ≃ₗᵢ[ℝ] V) : V →L[ℝ] V).det = 1 := by
    rw [← Unitary.coe_symm_linearIsometryEquiv_apply]
    exact TauCeti.mem_specialOrthogonalGroup_iff.mp
      (ContinuousLinearMap.metricChangeCompositionCorrection_mem_specialOrthogonalGroup h k hH hK)
  have hmemSO : C.toLinearEquiv ∈ TauCeti.QuadraticMap.specialOrthogonalGroup (ambientNegQuad V) :=
    TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.mpr
      ⟨hmemO, Units.ext (by rw [LinearEquiv.coe_det]; exact hdet1)⟩
  obtain ⟨s, hs⟩ := CliffordAlgebra.spinToSpecialOrthogonal_surjective_of_negDef
    (ambientNegQuad V) neg_ambientNegQuad_posDef ⟨_, hmemSO⟩
  exact ⟨s, fun v ↦ by
    simpa [CliffordAlgebra.coe_spinToSpecialOrthogonal_apply, C] using congrArg
      (fun g : TauCeti.QuadraticMap.specialOrthogonalGroup (ambientNegQuad V) ↦
        (g : V ≃ₗ[ℝ] V) v) hs⟩

theorem bgSpinEquiv_trans_between (h k : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (hK : IsStrictlyPositive k♯)
    {s : spinGroup (ambientNegQuad V)} (hs : ∀ v,
      CliffordAlgebra.spinVectorAction (ambientNegQuad V) s v =
        h.metricChangeCompositionCorrection k hH hK v)
    (x : spinGroup (ambientNegQuad V)) :
    (bgQuadraticIsometryEquivBetween h k hH hK).spinGroupEquiv (bgSpinEquiv h hH x) =
      bgSpinEquiv k hK (s * x * s⁻¹) := by
  have hcomp := congrArg (fun e ↦ e.spinGroupEquiv x)
    (bgQuadraticIsometryEquiv_trans_between h k hH hK)
  rw [QuadraticMap.IsometryEquiv.spinGroupEquiv_trans,
    QuadraticMap.IsometryEquiv.spinGroupEquiv_trans, MulEquiv.trans_apply, MulEquiv.trans_apply,
    (bgCorrectionIsometryEquiv h k hH hK).spinGroupEquiv_eq_conj s hs] at hcomp
  simpa [bgSpinEquiv, MulAut.conj_apply] using hcomp
end FiniteDimLift
end CliffordSpinLifts

/-! ## Section 3: Hermitian Clifford Modules & Spinor Gauge Isometries -/
section HermitianClifford
/-- A Hermitian Clifford module over `(V, Q)`: a complex inner product space `W` with an
`ℝ`-algebra representation `rep : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W` where vectors act
skew-adjointly. -/
@[ext] structure HermitianCliffordModule {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] where
  /-- The underlying `ℝ`-algebra representation `CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W`. -/
  rep : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W
  skewAdjoint : ∀ (v : V) (ψ φ : W), ⟪rep (ι Q v) ψ, φ⟫_ℂ = -⟪ψ, rep (ι Q v) φ⟫_ℂ
namespace HermitianCliffordModule
section Basic
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
/-- Clifford multiplication `v · ψ = S.rep (ι Q v) ψ`. -/
def cliffordMul (S : HermitianCliffordModule Q W) (v : V) (ψ : W) : W := S.rep (ι Q v) ψ

theorem cliffordMul_def (S : HermitianCliffordModule Q W) (v : V) (ψ : W) :
    S.cliffordMul v ψ = S.rep (ι Q v) ψ := by rw [cliffordMul]

@[simp] theorem cliffordMul_zero_left (S : HermitianCliffordModule Q W) (ψ : W) :
    S.cliffordMul 0 ψ = 0 := by simp [cliffordMul_def]

@[simp] theorem cliffordMul_add_left (S : HermitianCliffordModule Q W) (u v : V) (ψ : W) :
    S.cliffordMul (u + v) ψ = S.cliffordMul u ψ + S.cliffordMul v ψ := by simp [cliffordMul_def]

@[simp] theorem cliffordMul_smul_left (S : HermitianCliffordModule Q W) (r : ℝ) (v : V) (ψ : W) :
    S.cliffordMul (r • v) ψ = r • S.cliffordMul v ψ := by
  rw [cliffordMul_def, cliffordMul_def, map_smul, map_smul, Algebra.smul_def, mul_apply_eq_comp,
    IsScalarTower.algebraMap_apply ℝ ℂ (Module.End ℂ W), Module.algebraMap_end_apply,
    algebraMap_smul]

@[simp] theorem cliffordMul_zero_right (S : HermitianCliffordModule Q W) (v : V) :
    S.cliffordMul v 0 = 0 := by simp [cliffordMul_def]

@[simp] theorem cliffordMul_add_right (S : HermitianCliffordModule Q W) (v : V) (ψ φ : W) :
    S.cliffordMul v (ψ + φ) = S.cliffordMul v ψ + S.cliffordMul v φ := by simp [cliffordMul_def]

@[simp] theorem cliffordMul_smul_right (S : HermitianCliffordModule Q W) (v : V) (c : ℂ) (ψ : W) :
    S.cliffordMul v (c • ψ) = c • S.cliffordMul v ψ := by simp [cliffordMul_def]

@[simp] theorem cliffordMul_cliffordMul (S : HermitianCliffordModule Q W) (v : V) (ψ : W) :
    S.cliffordMul v (S.cliffordMul v ψ) = Q v • ψ := by
  rw [cliffordMul_def, cliffordMul_def, ← mul_apply_eq_comp, CliffordAlgebra.comp_ι_sq_scalar,
    IsScalarTower.algebraMap_apply ℝ ℂ (Module.End ℂ W), Module.algebraMap_end_apply,
    algebraMap_smul]

theorem cliffordMul_add_swap (S : HermitianCliffordModule Q W) (u v : V) (ψ : W) :
    S.cliffordMul u (S.cliffordMul v ψ) + S.cliffordMul v (S.cliffordMul u ψ) =
      QuadraticMap.polar Q u v • ψ := by
  simpa [cliffordMul_def, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one] using
    congrArg (fun T : Module.End ℂ W ↦ T ψ) (S.rep.map_cliffordAlgebraι_mul_add_swap u v)

@[simp] theorem inner_cliffordMul_left (S : HermitianCliffordModule Q W) (v : V) (ψ φ : W) :
    ⟪S.cliffordMul v ψ, φ⟫_ℂ = -⟪ψ, S.cliffordMul v φ⟫_ℂ := by
  rw [cliffordMul_def, cliffordMul_def]; exact S.skewAdjoint v ψ φ

theorem inner_cliffordMul_right (S : HermitianCliffordModule Q W) (v : V) (ψ φ : W) :
    ⟪ψ, S.cliffordMul v φ⟫_ℂ = -⟪S.cliffordMul v ψ, φ⟫_ℂ := by
  rw [S.inner_cliffordMul_left, neg_neg]

theorem inner_cliffordMul_cliffordMul (S : HermitianCliffordModule Q W) (v : V) (ψ φ : W) :
    ⟪S.cliffordMul v ψ, S.cliffordMul v φ⟫_ℂ = (-(Q v : ℂ)) * ⟪ψ, φ⟫_ℂ := by
  rw [S.inner_cliffordMul_left, S.cliffordMul_cliffordMul]
  change -⟪ψ, (Q v : ℂ) • φ⟫_ℂ = _; rw [inner_smul_right]; ring

theorem norm_sq_cliffordMul (S : HermitianCliffordModule Q W) (v : V) (ψ : W) :
    ‖S.cliffordMul v ψ‖ ^ 2 = (-Q v) * ‖ψ‖ ^ 2 := by
  have hre := congrArg RCLike.re (S.inner_cliffordMul_cliffordMul v ψ ψ)
  rwa [inner_self_eq_norm_sq, RCLike.re_to_complex, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq] at hre

theorem norm_cliffordMul_of_nonneg (S : HermitianCliffordModule Q W)
    {v : V} (hv : 0 ≤ -Q v) (ψ : W) : ‖S.cliffordMul v ψ‖ = Real.sqrt (-Q v) * ‖ψ‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [S.norm_sq_cliffordMul, mul_pow, Real.sq_sqrt hv]

theorem inner_rep_left (S : HermitianCliffordModule Q W) (a : CliffordAlgebra Q) (ψ φ : W) :
    ⟪S.rep a ψ, φ⟫_ℂ = ⟪ψ, S.rep (star a) φ⟫_ℂ := by
  induction a using CliffordAlgebra.induction generalizing ψ φ with
  | algebraMap r =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, star_algebraMap]
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right]; simp
  | ι v => simpa [star_ι] using S.skewAdjoint v ψ φ
  | mul a b ha hb => simp only [map_mul, mul_apply_eq_comp, star_mul]; rw [ha, hb]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, star_add, inner_add_left, inner_add_right, ha, hb]

/-- Unitary representation of `spinGroup Q` on `W`. -/
def spinAction (S : HermitianCliffordModule Q W) (s : spinGroup Q) : W ≃ₗᵢ[ℂ] W where
  toFun := S.rep (s : CliffordAlgebra Q); invFun := S.rep (star (s : CliffordAlgebra Q))
  left_inv _ := by
    rw [← mul_apply_eq_comp, ← map_mul, spinGroup.star_mul_self_of_mem s.2, map_one,
      one_apply_eq_self]
  right_inv _ := by
    rw [← mul_apply_eq_comp, ← map_mul, spinGroup.mul_star_self_of_mem s.2, map_one,
      one_apply_eq_self]
  map_add' := map_add _; map_smul' := map_smul _
  norm_map' ψ := by
    have h : ⟪S.rep (s : CliffordAlgebra Q) ψ, S.rep (s : CliffordAlgebra Q) ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      rw [S.inner_rep_left, ← mul_apply_eq_comp, ← map_mul,
        spinGroup.star_mul_self_of_mem s.2, map_one, one_apply_eq_self]
    have hre := congrArg RCLike.re h
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre

@[simp] theorem spinAction_apply (S : HermitianCliffordModule Q W) (s : spinGroup Q) (ψ : W) :
    S.spinAction s ψ = S.rep (s : CliffordAlgebra Q) ψ := by rw [spinAction]; rfl

@[simp] theorem spinAction_symm_apply (S : HermitianCliffordModule Q W) (s : spinGroup Q)
    (ψ : W) : (S.spinAction s).symm ψ = S.rep (star (s : CliffordAlgebra Q)) ψ := by
  rw [spinAction]; rfl

@[simp] theorem spinAction_one (S : HermitianCliffordModule Q W) :
    S.spinAction 1 = LinearIsometryEquiv.refl ℂ W := by ext ψ; simp

@[simp] theorem spinAction_mul (S : HermitianCliffordModule Q W) (s₁ s₂ : spinGroup Q) :
    S.spinAction (s₁ * s₂) = (S.spinAction s₂).trans (S.spinAction s₁) := by ext ψ; simp [map_mul]

@[simp] theorem spinAction_inv (S : HermitianCliffordModule Q W) (s : spinGroup Q) :
    S.spinAction s⁻¹ = (S.spinAction s).symm := by
  ext ψ; apply (S.spinAction s).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.trans_apply, ← S.spinAction_mul,
    mul_inv_cancel, S.spinAction_one]; rfl

theorem inner_spinAction_spinAction (S : HermitianCliffordModule Q W) (s : spinGroup Q)
    (ψ φ : W) : ⟪S.spinAction s ψ, S.spinAction s φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  (S.spinAction s).inner_map_map ψ φ

theorem spinAction_cliffordMul (S : HermitianCliffordModule Q W) (s : spinGroup Q) (v : V)
    (ψ : W) : S.spinAction s (S.cliffordMul v ψ) =
      S.cliffordMul (CliffordAlgebra.spinVectorAction Q s v) (S.spinAction s ψ) := by
  simp only [spinAction_apply, cliffordMul_def, ← mul_apply_eq_comp, ← map_mul]
  rw [← CliffordAlgebra.ι_spinVectorAction_apply_mul Q s v]
end Basic

section AmbientNorm
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
@[simp] theorem norm_cliffordMul_ambientNegQuad
    (S : HermitianCliffordModule (ambientNegQuad V) W) (v : V) (ψ : W) :
    ‖S.cliffordMul v ψ‖ = ‖v‖ * ‖ψ‖ := by
  simpa [Real.sqrt_sq (norm_nonneg v)] using S.norm_cliffordMul_of_nonneg (v := v) (by simp) ψ

/-- Continuous `ℂ`-linear operator of Clifford multiplication by `v`. -/
def cliffordMulCLM (S : HermitianCliffordModule (ambientNegQuad V) W) (v : V) : W →L[ℂ] W :=
  LinearMap.mkContinuous (S.rep (ι (ambientNegQuad V) v)) ‖v‖ fun ψ ↦
    (S.norm_cliffordMul_ambientNegQuad v ψ).le

@[simp] theorem cliffordMulCLM_apply (S : HermitianCliffordModule (ambientNegQuad V) W)
    (v : V) (ψ : W) : S.cliffordMulCLM v ψ = S.cliffordMul v ψ := by
  rw [cliffordMulCLM, cliffordMul_def]; rfl
end AmbientNorm

section Transport
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
  {Q₁ : QuadraticForm ℝ V₁} {Q₂ : QuadraticForm ℝ V₂}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
/-- Pushforward of a Hermitian Clifford module along a quadratic isometry `e : Q₁ ≃ Q₂`. -/
def transportAlong (S : HermitianCliffordModule Q₁ W) (e : Q₁.IsometryEquiv Q₂) :
    HermitianCliffordModule Q₂ W where
  rep := S.rep.comp (CliffordAlgebra.equivOfIsometry e).symm.toAlgHom
  skewAdjoint v ψ φ := by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, CliffordAlgebra.equivOfIsometry_symm,
      CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
    exact S.skewAdjoint (e.symm v) ψ φ

@[simp] theorem transportAlong_cliffordMul (S : HermitianCliffordModule Q₁ W)
    (e : Q₁.IsometryEquiv Q₂) (v : V₂) (ψ : W) :
    (S.transportAlong e).cliffordMul v ψ = S.cliffordMul (e.symm v) ψ := by
  rw [cliffordMul_def, transportAlong, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    CliffordAlgebra.equivOfIsometry_symm, CliffordAlgebra.equivOfIsometry_apply,
    CliffordAlgebra.map_apply_ι, cliffordMul_def]; rfl

theorem transportAlong_spinAction (S : HermitianCliffordModule Q₁ W)
    (e : Q₁.IsometryEquiv Q₂) (s : spinGroup Q₁) (ψ : W) :
    (S.transportAlong e).spinAction (e.spinGroupEquiv s) ψ = S.spinAction s ψ := by
  rw [spinAction_apply, spinAction_apply, transportAlong, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    QuadraticMap.IsometryEquiv.spinGroupEquiv_apply, QuadraticMap.Isometry.coe_spinGroupMap_apply,
    ← CliffordAlgebra.equivOfIsometry_apply, AlgEquiv.symm_apply_apply]

@[simp] theorem transportAlong_refl (S : HermitianCliffordModule Q₁ W) :
    S.transportAlong (QuadraticMap.IsometryEquiv.refl Q₁) = S := by
  ext1; apply CliffordAlgebra.hom_ext; ext v ψ; simp [transportAlong,
    CliffordAlgebra.equivOfIsometry_refl]

theorem transportAlong_trans {V₃ : Type*} [AddCommGroup V₃] [Module ℝ V₃]
    {Q₃ : QuadraticForm ℝ V₃} (S : HermitianCliffordModule Q₁ W)
    (e₁₂ : Q₁.IsometryEquiv Q₂) (e₂₃ : Q₂.IsometryEquiv Q₃) :
    (S.transportAlong e₁₂).transportAlong e₂₃ = S.transportAlong (e₁₂.trans e₂₃) := by
  ext1; apply CliffordAlgebra.hom_ext; ext v ψ
  simp [transportAlong, CliffordAlgebra.equivOfIsometry_symm,
    CliffordAlgebra.equivOfIsometry_apply]; rfl
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
/-- Transport of a Hermitian Clifford module from `g` to `h` via `b^g_h`. -/
def transport (S : HermitianCliffordModule (ambientNegQuad V) W)
    (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    HermitianCliffordModule (metricNegQuad h) W :=
  S.transportAlong (bgQuadraticIsometryEquiv h hH)

@[simp] theorem transport_cliffordMul (S : HermitianCliffordModule (ambientNegQuad V) W)
    (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) (v : V) (ψ : W) :
    (S.transport h hH).cliffordMul v ψ = S.cliffordMul ((bgGauge h hH).symm v) ψ := by
  rw [transport, transportAlong_cliffordMul, bgQuadraticIsometryEquiv_symm_apply]

theorem transport_spinAction (S : HermitianCliffordModule (ambientNegQuad V) W)
    (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) (s : spinGroup (ambientNegQuad V))
    (ψ : W) : (S.transport h hH).spinAction (bgSpinEquiv h hH s) ψ = S.spinAction s ψ := by
  rw [transport, bgSpinEquiv, transportAlong_spinAction]

@[simp] theorem transport_innerSL (S : HermitianCliffordModule (ambientNegQuad V) W)
    (hR : IsStrictlyPositive (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)♯) :
    S.transport (innerSL ℝ) hR = S := by
  ext1; apply CliffordAlgebra.hom_ext; ext v ψ
  change (S.transport (innerSL ℝ) hR).cliffordMul v ψ = S.cliffordMul v ψ; simp

/-- Transport of a Hermitian Clifford module from `h` to `k` via `b^h_k`. -/
def transportBetween {h k : V →L[ℝ] V →L[ℝ] ℝ} (S : HermitianCliffordModule (metricNegQuad h) W)
    (hH : IsStrictlyPositive h♯) (hK : IsStrictlyPositive k♯) :
    HermitianCliffordModule (metricNegQuad k) W :=
  S.transportAlong (bgQuadraticIsometryEquivBetween h k hH hK)

@[simp] theorem transportBetween_cliffordMul {h k : V →L[ℝ] V →L[ℝ] ℝ}
    (S : HermitianCliffordModule (metricNegQuad h) W) (hH : IsStrictlyPositive h♯)
    (hK : IsStrictlyPositive k♯) (v : V) (ψ : W) :
    (S.transportBetween hH hK).cliffordMul v ψ =
      S.cliffordMul ((bgGaugeBetween h k hH hK).symm v) ψ := by
  rw [transportBetween, transportAlong_cliffordMul, bgQuadraticIsometryEquivBetween_symm,
    bgQuadraticIsometryEquivBetween_apply, bgGaugeBetween_symm]
end Transport
end HermitianCliffordModule

/-- A unitary intertwiner between Hermitian Clifford modules along `e : Q₁.IsometryEquiv Q₂`. -/
@[ext] structure CliffordModuleIsometry {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] {Q₁ : QuadraticForm ℝ V₁} {Q₂ : QuadraticForm ℝ V₂}
    {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℂ W₂]
    (e : Q₁.IsometryEquiv Q₂)
    (S₁ : HermitianCliffordModule Q₁ W₁) (S₂ : HermitianCliffordModule Q₂ W₂) where
  /-- The underlying unitary equivalence `W₁ ≃ₗᵢ[ℂ] W₂`. -/
  toLinearIsometryEquiv : W₁ ≃ₗᵢ[ℂ] W₂
  map_cliffordMul' : ∀ (v : V₁) (ψ : W₁),
    toLinearIsometryEquiv (S₁.cliffordMul v ψ) = S₂.cliffordMul (e v) (toLinearIsometryEquiv ψ)
namespace CliffordModuleIsometry
section General
variable {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
  [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup V₃] [Module ℝ V₃]
  {Q₁ : QuadraticForm ℝ V₁} {Q₂ : QuadraticForm ℝ V₂} {Q₃ : QuadraticForm ℝ V₃}
  {W₁ W₂ W₃ : Type*} [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℂ W₂]
  [NormedAddCommGroup W₃] [InnerProductSpace ℂ W₃]
section Pair
variable {e : Q₁.IsometryEquiv Q₂}
  {S₁ : HermitianCliffordModule Q₁ W₁} {S₂ : HermitianCliffordModule Q₂ W₂}
instance : FunLike (CliffordModuleIsometry e S₁ S₂) W₁ W₂ where
  coe β := β.toLinearIsometryEquiv
  coe_injective β₁ β₂ h := by ext ψ; exact congrFun h ψ

@[simp] theorem coe_toLinearIsometryEquiv (β : CliffordModuleIsometry e S₁ S₂) (ψ : W₁) :
    β.toLinearIsometryEquiv ψ = β ψ := by rfl

theorem inner_map_map (β : CliffordModuleIsometry e S₁ S₂) (ψ φ : W₁) :
    ⟪β ψ, β φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := β.toLinearIsometryEquiv.inner_map_map ψ φ

theorem map_cliffordMul (β : CliffordModuleIsometry e S₁ S₂) (v : V₁) (ψ : W₁) :
    β (S₁.cliffordMul v ψ) = S₂.cliffordMul (e v) (β ψ) := β.map_cliffordMul' v ψ

theorem map_rep (β : CliffordModuleIsometry e S₁ S₂) (a : CliffordAlgebra Q₁) (ψ : W₁) :
    β (S₁.rep a ψ) = S₂.rep (CliffordAlgebra.equivOfIsometry e a) (β ψ) := by
  have hcomp := CliffordAlgebra.comp_eq_map_comp_of_forall_ι (f := e.toIsometry)
    (U := β.toLinearIsometryEquiv.toLinearMap) (fun v ↦ by
      ext ψ; simpa [HermitianCliffordModule.cliffordMul_def] using β.map_cliffordMul v ψ) a
  simpa [CliffordAlgebra.equivOfIsometry_apply] using LinearMap.congr_fun hcomp ψ

theorem map_spinAction (β : CliffordModuleIsometry e S₁ S₂) (s : spinGroup Q₁) (ψ : W₁) :
    β (S₁.spinAction s ψ) = S₂.spinAction (e.spinGroupEquiv s) (β ψ) := by
  rw [HermitianCliffordModule.spinAction_apply, HermitianCliffordModule.spinAction_apply,
    QuadraticMap.IsometryEquiv.spinGroupEquiv_apply, QuadraticMap.Isometry.coe_spinGroupMap_apply,
    ← CliffordAlgebra.equivOfIsometry_apply]
  exact β.map_rep (s : CliffordAlgebra Q₁) ψ

/-- Inverse of a unitary Clifford-module intertwiner. -/
def symm (β : CliffordModuleIsometry e S₁ S₂) : CliffordModuleIsometry e.symm S₂ S₁ where
  toLinearIsometryEquiv := β.toLinearIsometryEquiv.symm
  map_cliffordMul' v ψ := β.toLinearIsometryEquiv.injective <| by
    rw [β.toLinearIsometryEquiv.apply_symm_apply, coe_toLinearIsometryEquiv, β.map_cliffordMul,
      QuadraticMap.IsometryEquiv.apply_symm_apply, ← coe_toLinearIsometryEquiv,
      β.toLinearIsometryEquiv.apply_symm_apply]
end Pair
/-- Identity intertwiner of a Hermitian Clifford module. -/
def refl (S : HermitianCliffordModule Q₁ W₁) :
    CliffordModuleIsometry (QuadraticMap.IsometryEquiv.refl Q₁) S S where
  toLinearIsometryEquiv := LinearIsometryEquiv.refl ℂ W₁; map_cliffordMul' _ _ := rfl

@[simp] theorem toLinearIsometryEquiv_refl (S : HermitianCliffordModule Q₁ W₁) :
    (refl S).toLinearIsometryEquiv = LinearIsometryEquiv.refl ℂ W₁ := by rw [refl]

/-- Composition of unitary Clifford-module intertwiners. -/
def trans {e₁₂ : Q₁.IsometryEquiv Q₂} {e₂₃ : Q₂.IsometryEquiv Q₃}
    {S₁ : HermitianCliffordModule Q₁ W₁} {S₂ : HermitianCliffordModule Q₂ W₂}
    {S₃ : HermitianCliffordModule Q₃ W₃} (β₁₂ : CliffordModuleIsometry e₁₂ S₁ S₂)
    (β₂₃ : CliffordModuleIsometry e₂₃ S₂ S₃) :
    CliffordModuleIsometry (e₁₂.trans e₂₃) S₁ S₃ where
  toLinearIsometryEquiv := β₁₂.toLinearIsometryEquiv.trans β₂₃.toLinearIsometryEquiv
  map_cliffordMul' v ψ := by simp [β₁₂.map_cliffordMul, β₂₃.map_cliffordMul]
end General
end CliffordModuleIsometry

section SpinorGauge
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
section CompleteSpinor
variable [CompleteSpace V]
/-- The canonical Bourguignon–Gauduchon unitary spinor gauge isomorphism `β^g_h : S ≃ S_h`. -/
def bgSpinorIsometry (S : HermitianCliffordModule (ambientNegQuad V) W)
    (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    CliffordModuleIsometry (bgQuadraticIsometryEquiv h hH) S (S.transport h hH) where
  toLinearIsometryEquiv := LinearIsometryEquiv.refl ℂ W
  map_cliffordMul' v ψ := by
    rw [HermitianCliffordModule.transport_cliffordMul]
    simp only [bgQuadraticIsometryEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]; rfl

@[simp] theorem toLinearIsometryEquiv_bgSpinorIsometry
    (S : HermitianCliffordModule (ambientNegQuad V) W) (h : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) :
    (bgSpinorIsometry S h hH).toLinearIsometryEquiv = LinearIsometryEquiv.refl ℂ W := by
  rw [bgSpinorIsometry]

@[simp] theorem bgSpinorIsometry_apply (S : HermitianCliffordModule (ambientNegQuad V) W)
    (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) (ψ : W) :
    bgSpinorIsometry S h hH ψ = ψ := by
  rw [← CliffordModuleIsometry.coe_toLinearIsometryEquiv, toLinearIsometryEquiv_bgSpinorIsometry]
  rfl

/-- Relative Bourguignon–Gauduchon unitary spinor gauge isomorphism `β^h_k : S ≃ S_{h→k}`. -/
def bgSpinorIsometryBetween {h k : V →L[ℝ] V →L[ℝ] ℝ}
    (S : HermitianCliffordModule (metricNegQuad h) W)
    (hH : IsStrictlyPositive h♯) (hK : IsStrictlyPositive k♯) :
    CliffordModuleIsometry (bgQuadraticIsometryEquivBetween h k hH hK)
      S (S.transportBetween hH hK) where
  toLinearIsometryEquiv := LinearIsometryEquiv.refl ℂ W
  map_cliffordMul' v ψ := by
    rw [HermitianCliffordModule.transportBetween_cliffordMul]
    simp only [bgQuadraticIsometryEquivBetween_apply, ContinuousLinearEquiv.symm_apply_apply]; rfl

/-- Unitary spinor gauge from an equivalence `S₁.transport h hH ≃ S₂`. -/
def bgSpinorIsometryOfEquiv {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℂ W₂] (h : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : IsStrictlyPositive h♯) (S₁ : HermitianCliffordModule (ambientNegQuad V) W₁)
    (S₂ : HermitianCliffordModule (metricNegQuad h) W₂)
    (U : CliffordModuleIsometry (QuadraticMap.IsometryEquiv.refl (metricNegQuad h))
      (S₁.transport h hH) S₂) : CliffordModuleIsometry (bgQuadraticIsometryEquiv h hH) S₁ S₂ where
  toLinearIsometryEquiv := U.toLinearIsometryEquiv
  map_cliffordMul' v ψ := by
    have hU := U.map_cliffordMul (bgGauge h hH v) ψ
    rw [HermitianCliffordModule.transport_cliffordMul, ContinuousLinearEquiv.symm_apply_apply] at hU
    simpa [bgQuadraticIsometryEquiv_apply] using hU
end CompleteSpinor

section FiniteDimSpinor
variable [FiniteDimensional ℝ V]
/-- Unitary Spin intertwiner realizing the Bourguignon–Gauduchon composition cocycle. -/
def bgSpinorCompositionIntertwiner (S : HermitianCliffordModule (ambientNegQuad V) W)
    {h k : V →L[ℝ] V →L[ℝ] ℝ} (hH : IsStrictlyPositive h♯) (hK : IsStrictlyPositive k♯)
    {s : spinGroup (ambientNegQuad V)}
    (hs : ∀ v, CliffordAlgebra.spinVectorAction (ambientNegQuad V) s v =
      h.metricChangeCompositionCorrection k hH hK v) :
    CliffordModuleIsometry (QuadraticMap.IsometryEquiv.refl (metricNegQuad k))
      ((S.transport h hH).transportBetween hH hK) (S.transport k hK) where
  toLinearIsometryEquiv := S.spinAction s
  map_cliffordMul' Z ψ := by
    simp only [HermitianCliffordModule.transportBetween_cliffordMul,
      HermitianCliffordModule.transport_cliffordMul, QuadraticMap.IsometryEquiv.refl_apply,
      S.spinAction_cliffordMul]
    congr 1
    have hcomp := congrArg (bgGauge k hK).symm (bgGaugeBetween_comp_bgGauge h k hH hK
      ((bgGauge h hH).symm ((bgGaugeBetween h k hH hK).symm Z)))
    simp only [ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.symm_apply_apply] at hcomp
    rw [hs]; exact hcomp.symm

/-- **Bourguignon–Gauduchon Spinor Isometry Theorem**:
`bgSpinorIsometry S h hH` is unitary, intertwines Clifford multiplication along `b^g_h`, is
equivariant for `bgSpinEquiv`, equals the identity at `h = g`, and satisfies the composition law
for `g → h → k` via a Spin-group lift of `metricChangeCompositionCorrection`. -/
theorem bourguignonGauduchon_spinorIsometry_clifford
    (S : HermitianCliffordModule (ambientNegQuad V) W)
    (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯) :
    (∀ ψ φ, ⟪bgSpinorIsometry S h hH ψ, bgSpinorIsometry S h hH φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) ∧
      (∀ (X : V) (ψ : W), bgSpinorIsometry S h hH (S.cliffordMul X ψ) =
          (S.transport h hH).cliffordMul (bgGauge h hH X) (bgSpinorIsometry S h hH ψ)) ∧
      (∀ (s : spinGroup (ambientNegQuad V)) (ψ : W), bgSpinorIsometry S h hH (S.spinAction s ψ) =
          (S.transport h hH).spinAction (bgSpinEquiv h hH s) (bgSpinorIsometry S h hH ψ)) ∧
      (∀ hR : IsStrictlyPositive (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)♯,
        (bgSpinorIsometry S (innerSL ℝ) hR).toLinearIsometryEquiv =
          LinearIsometryEquiv.refl ℂ W) ∧
      (∀ (k : V →L[ℝ] V →L[ℝ] ℝ) (hK : IsStrictlyPositive k♯),
        ∃ s : spinGroup (ambientNegQuad V),
          (∀ v, CliffordAlgebra.spinVectorAction (ambientNegQuad V) s v =
            h.metricChangeCompositionCorrection k hH hK v) ∧
          (∀ Z ψ, S.spinAction s (((S.transport h hH).transportBetween hH hK).cliffordMul Z ψ) =
              (S.transport k hK).cliffordMul Z (S.spinAction s ψ)) ∧
          (∀ (x : spinGroup (ambientNegQuad V)) (ψ : W),
            S.spinAction s (((S.transport h hH).transportBetween hH hK).spinAction
                ((bgQuadraticIsometryEquivBetween h k hH hK).spinGroupEquiv
                  (bgSpinEquiv h hH x)) ψ) =
              (S.transport k hK).spinAction (bgSpinEquiv k hK (s * x * s⁻¹))
                (S.spinAction s ψ))) := by
  refine ⟨fun ψ φ ↦ (bgSpinorIsometry S h hH).inner_map_map ψ φ,
    fun X ψ ↦ (bgSpinorIsometry S h hH).map_cliffordMul X ψ,
    fun s ψ ↦ (bgSpinorIsometry S h hH).map_spinAction s ψ,
    fun hR ↦ toLinearIsometryEquiv_bgSpinorIsometry S (innerSL ℝ) hR, fun k hK ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_spinLift_metricChangeCompositionCorrection h k hH hK
  let U := bgSpinorCompositionIntertwiner S hH hK hs
  refine ⟨s, hs, fun Z ψ ↦ U.map_cliffordMul Z ψ, fun x ψ ↦ ?_⟩
  have hU := U.map_spinAction
    ((bgQuadraticIsometryEquivBetween h k hH hK).spinGroupEquiv (bgSpinEquiv h hH x)) ψ
  rw [QuadraticMap.IsometryEquiv.spinGroupEquiv_refl, MulEquiv.refl_apply] at hU
  rw [← bgSpinEquiv_trans_between h k hH hK hs x]; exact hU

/-- Existence of a unitary spinor gauge between any two irreducible finite-dimensional Hermitian
Clifford modules `S₁` (over `ambientNegQuad V`) and `S₂` (over `metricNegQuad h`). -/
theorem exists_cliffordModuleIsometry_of_bijective {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁] [FiniteDimensional ℂ W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℂ W₂] [FiniteDimensional ℂ W₂]
    (h : V →L[ℝ] V →L[ℝ] ℝ) (hH : IsStrictlyPositive h♯)
    (S₁ : HermitianCliffordModule (ambientNegQuad V) W₁)
    (S₂ : HermitianCliffordModule (metricNegQuad h) W₂)
    (hbij₁ : Function.Bijective (CliffordAlgebra.liftBaseChange ℂ (ambientNegQuad V) S₁.rep))
    (hbij₂ : Function.Bijective (CliffordAlgebra.liftBaseChange ℂ (metricNegQuad h) S₂.rep)) :
    Nonempty (CliffordModuleIsometry (bgQuadraticIsometryEquiv h hH) S₁ S₂) := by
  let ρ := CliffordAlgebra.liftBaseChange ℂ (ambientNegQuad V) S₁.rep
  let e₁ := AlgEquiv.ofBijective ρ hbij₁; let e₂ := AlgEquiv.ofBijective _ hbij₂
  let Φ : Module.End ℂ W₁ ≃ₐ[ℂ] Module.End ℂ W₂ := (e₁.symm.trans
    (CliffordAlgebra.equivOfIsometry ((bgQuadraticIsometryEquiv h hH).baseChange ℂ))).trans e₂
  by_cases hW₁ : Nontrivial W₁
  · obtain ⟨T, hT⟩ := Φ.eq_linearEquivConjAlgEquiv
    have hT_mul (v : V) (ψ : W₁) :
        T (S₁.cliffordMul v ψ) = S₂.cliffordMul (bgGauge h hH v) (T ψ) := by
      have harg := congrArg (fun f : Module.End ℂ W₁ ≃ₐ[ℂ] Module.End ℂ W₂ ↦
        f (S₁.rep (ι _ v)) (T ψ)) hT
      have hlhs : Φ (S₁.rep (ι (ambientNegQuad V) v)) =
          S₂.rep (ι (metricNegQuad h) (bgGauge h hH v)) := by
        rw [show S₁.rep (ι _ v) = e₁ (ι _ (1 ⊗ₜ[ℝ] v)) by simp [e₁, ρ],
          show S₂.rep (ι _ (bgGauge h hH v)) = e₂ (ι _ (1 ⊗ₜ[ℝ] bgGauge h hH v)) by simp [e₂]]
        simp [Φ, CliffordAlgebra.equivOfIsometry_apply]
      simpa [LinearEquiv.conjAlgEquiv_apply, HermitianCliffordModule.cliffordMul_def, hlhs]
        using harg.symm
    let H : W₁ →ₗ⋆[ℂ] W₁ →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦
          { toFun := fun y ↦ ⟪T x, T y⟫_ℂ
            map_add' := fun _ _ ↦ by simp [inner_add_right]
            map_smul' := fun _ _ ↦ by simp [inner_smul_right] }
        map_add' := fun _ _ ↦ by ext y; simp [inner_add_left]
        map_smul' := fun _ _ ↦ by ext y; simp [inner_smul_left] }
    have hH_pos : H.IsNonneg := ⟨fun x ↦ by
      rw [show H x x = ⟪T x, T x⟫_ℂ from rfl, RCLike.nonneg_iff]
      exact ⟨inner_self_nonneg, inner_self_im _⟩⟩
    have hH_def : ∀ x : W₁, x ≠ 0 → H x x ≠ 0 := fun x hx h0 ↦ hx <|
      (map_eq_zero_iff T T.injective).mp (inner_self_eq_zero.mp h0)
    have hρ_adj (v : V) : LinearMap.adjoint (ρ (ι _ (1 ⊗ₜ[ℝ] v))) = -ρ (ι _ (1 ⊗ₜ[ℝ] v)) := by
      ext y; apply ext_inner_left ℂ; intro x; rw [LinearMap.adjoint_inner_right]
      simp only [ρ, CliffordAlgebra.liftBaseChange_ι_tmul, one_smul, LinearMap.neg_apply,
        inner_neg_right]; exact S₁.skewAdjoint v x y
    have hH_skew (v : V) (x y : W₁) :
        H (ρ (ι _ (1 ⊗ₜ[ℝ] v)) x) y = -H x (ρ (ι _ (1 ⊗ₜ[ℝ] v)) y) := by
      simp only [ρ, CliffordAlgebra.liftBaseChange_ι_tmul, one_smul]
      change ⟪T (S₁.cliffordMul v x), T y⟫_ℂ = -⟪T x, T (S₁.cliffordMul v y)⟫_ℂ
      rw [hT_mul, hT_mul, S₂.inner_cliffordMul_left]
    obtain ⟨r, ⟨hr_pos, hr_eq⟩, -⟩ := CliffordAlgebra.existsUnique_pos_mul_inner_of_surjective
      ρ hbij₁.surjective hρ_adj H hH_pos hH_def hH_skew
    have hrc : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr_pos).ne'
    let U : W₁ ≃ₗᵢ[ℂ] W₂ :=
      { toFun := fun ψ ↦ (Real.sqrt r : ℂ)⁻¹ • T ψ
        invFun := fun φ ↦ T.symm ((Real.sqrt r : ℂ) • φ)
        left_inv := fun ψ ↦ by
          dsimp only; rw [smul_smul, mul_inv_cancel₀ hrc, one_smul, T.symm_apply_apply]
        right_inv := fun φ ↦ by
          dsimp only; rw [T.apply_symm_apply, smul_smul, inv_mul_cancel₀ hrc, one_smul]
        map_add' := fun _ _ ↦ by rw [map_add, smul_add]
        map_smul' := fun _ _ ↦ by rw [map_smul, smul_comm]; rfl
        norm_map' := fun ψ ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          have hTsq : ‖T ψ‖ ^ 2 = r * ‖ψ‖ ^ 2 := by
            have hre := congrArg RCLike.re (hr_eq ψ ψ)
            change RCLike.re ⟪T ψ, T ψ⟫_ℂ = RCLike.re ((r : ℂ) * ⟪ψ, ψ⟫_ℂ) at hre
            rwa [inner_self_eq_norm_sq, RCLike.re_to_complex, Complex.re_ofReal_mul,
              ← RCLike.re_to_complex, inner_self_eq_norm_sq] at hre
          change ‖(Real.sqrt r : ℂ)⁻¹ • T ψ‖ ^ 2 = ‖ψ‖ ^ 2; rw [norm_smul, mul_pow, norm_inv,
            Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt hr_pos.le, hTsq,
            ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul] }
    exact ⟨⟨U, fun v ψ ↦ by
      change (Real.sqrt r : ℂ)⁻¹ • T (S₁.cliffordMul v ψ) =
        S₂.cliffordMul (bgGauge h hH v) ((Real.sqrt r : ℂ)⁻¹ • T ψ)
      rw [hT_mul, S₂.cliffordMul_smul_right]⟩⟩
  · have : Subsingleton W₁ := not_nontrivial_iff_subsingleton.mp hW₁
    have hzero2 : (1 : Module.End ℂ W₂) = 0 := by
      simpa using congrArg Φ (Subsingleton.elim (1 : Module.End ℂ W₁) 0)
    have : Subsingleton W₂ := ⟨fun x y ↦ by
      change (1 : Module.End ℂ W₂) x = (1 : Module.End ℂ W₂) y; rw [hzero2]; simp⟩
    let U0 : W₁ ≃ₗᵢ[ℂ] W₂ :=
      { toFun := 0, invFun := 0, left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _, map_add' := fun _ _ ↦ Subsingleton.elim _ _
        map_smul' := fun _ _ ↦ Subsingleton.elim _ _
        norm_map' := fun x ↦ by rw [Subsingleton.elim x 0]; simp }
    exact ⟨⟨U0, fun _ _ ↦ Subsingleton.elim _ _⟩⟩

end FiniteDimSpinor
end SpinorGauge
end HermitianClifford

/-! ## Section 4: Symmetric Energy–Momentum Tensor & First-Order Dirac Metric Variation -/

section EnergyMomentumDirac

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The symmetric energy–momentum tensor pairing
`Q_{ψ,φ}(X, Y) = (1 / 4) * Re ⟪X · dpsi Y + Y · dpsi X, φ⟫_ℂ`. -/
def energyMomentumTensor (S : HermitianCliffordModule (ambientNegQuad V) W)
    (dpsi : V →ₗ[ℝ] W) (phi : W) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ
    (fun X Y ↦ (1 / 4 : ℝ) *
      RCLike.re ⟪S.cliffordMul X (dpsi Y) + S.cliffordMul Y (dpsi X), phi⟫_ℂ)
    (fun _ _ _ ↦ by
      simp only [S.cliffordMul_add_left, map_add, S.cliffordMul_add_right, inner_add_left]; ring)
    (fun c _ _ ↦ by
      simp only [S.cliffordMul_smul_left, map_smul, ← Complex.coe_smul, S.cliffordMul_smul_right,
        inner_add_left, inner_smul_left, map_add, RCLike.re_to_complex, Complex.conj_ofReal,
        Complex.re_ofReal_mul]; ring)
    (fun _ _ _ ↦ by
      simp only [map_add, S.cliffordMul_add_right, S.cliffordMul_add_left, inner_add_left]; ring)
    (fun c _ _ ↦ by
      simp only [map_smul, S.cliffordMul_smul_left, ← Complex.coe_smul, S.cliffordMul_smul_right,
        inner_add_left, inner_smul_left, map_add, RCLike.re_to_complex, Complex.conj_ofReal,
        Complex.re_ofReal_mul]; ring)

@[simp] theorem energyMomentumTensor_apply (S : HermitianCliffordModule (ambientNegQuad V) W)
    (dpsi : V →ₗ[ℝ] W) (phi : W) (X Y : V) :
    energyMomentumTensor S dpsi phi X Y =
      (1 / 4 : ℝ) * RCLike.re ⟪S.cliffordMul X (dpsi Y) + S.cliffordMul Y (dpsi X), phi⟫_ℂ := by
  rw [energyMomentumTensor]; rfl

theorem energyMomentumTensor_symm (S : HermitianCliffordModule (ambientNegQuad V) W)
    (dpsi : V →ₗ[ℝ] W) (phi : W) (X Y : V) :
    energyMomentumTensor S dpsi phi X Y = energyMomentumTensor S dpsi phi Y X := by simp [add_comm]

theorem energyMomentumTensor_isSymm (S : HermitianCliffordModule (ambientNegQuad V) W)
    (dpsi : V →ₗ[ℝ] W) (phi : W) : (energyMomentumTensor S dpsi phi).IsSymm :=
  ⟨fun X Y ↦ energyMomentumTensor_symm S dpsi phi X Y⟩

/-- Pointwise Dirac operator applied along a `g`-orthonormal basis `b`:
`diracApply S b dpsi = ∑ i, S.cliffordMul (b i) (dpsi (b i))`. -/
def diracApply (S : HermitianCliffordModule (ambientNegQuad V) W)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (dpsi : V →ₗ[ℝ] W) : W :=
  ∑ i, S.cliffordMul (b i) (dpsi (b i))

theorem diracApply_def (S : HermitianCliffordModule (ambientNegQuad V) W)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (dpsi : V →ₗ[ℝ] W) :
    diracApply S b dpsi = ∑ i, S.cliffordMul (b i) (dpsi (b i)) := by rw [diracApply]

/-- Pointwise Dirac operator acting on spinors via `nabla : V →ₗ[ℝ] W →ₗ[ℂ] W`. -/
def diracOperator (S : HermitianCliffordModule (ambientNegQuad V) W)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (nabla : V →ₗ[ℝ] W →ₗ[ℂ] W) :
    W →ₗ[ℂ] W where
  toFun ψ := diracApply S b (nabla.flip ψ)
  map_add' _ _ := by simp [diracApply_def, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [diracApply_def, Finset.smul_sum]

@[simp] theorem diracOperator_apply (S : HermitianCliffordModule (ambientNegQuad V) W)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (nabla : V →ₗ[ℝ] W →ₗ[ℂ] W) (ψ : W) :
    diracOperator S b nabla ψ = diracApply S b (nabla.flip ψ) := by rw [diracOperator]; rfl

/-- Trace identity relating the diagonal sum of `energyMomentumTensor` to `diracApply`. -/
theorem sum_energyMomentumTensor_diag (S : HermitianCliffordModule (ambientNegQuad V) W)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (dpsi : V →ₗ[ℝ] W) (phi : W) :
    ∑ i, energyMomentumTensor S dpsi phi (b i) (b i) =
      (1 / 2 : ℝ) * RCLike.re ⟪diracApply S b dpsi, phi⟫_ℂ := by
  have hterm (i : ι) : energyMomentumTensor S dpsi phi (b i) (b i) =
      (1 / 2 : ℝ) * RCLike.re ⟪S.cliffordMul (b i) (dpsi (b i)), phi⟫_ℂ := by
    rw [energyMomentumTensor_apply, ← two_smul ℂ (S.cliffordMul (b i) (dpsi (b i))),
      inner_smul_left, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    simp only [RCLike.re_to_complex, Complex.conj_ofReal, Complex.re_ofReal_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← map_sum, ← sum_inner, diracApply_def]

/-- Basis independence of the pointwise Dirac operator across all `g`-orthonormal bases. -/
theorem diracApply_eq_of_orthonormalBasis (S : HermitianCliffordModule (ambientNegQuad V) W)
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (b : OrthonormalBasis ι ℝ V) (b' : OrthonormalBasis ι' ℝ V) (dpsi : V →ₗ[ℝ] W) :
    diracApply S b dpsi = diracApply S b' dpsi := by
  classical
  have hsum_l (f : ι' → V) (φ : W) : S.cliffordMul (∑ j, f j) φ = ∑ j, S.cliffordMul (f j) φ := by
    rw [S.cliffordMul_def, map_sum, map_sum, LinearMap.sum_apply]; rfl
  have hexp (i : ι) : S.cliffordMul (b i) (dpsi (b i)) =
      ∑ j, ∑ k, (⟪b' j, b i⟫_ℝ * ⟪b' k, b i⟫_ℝ) • S.cliffordMul (b' j) (dpsi (b' k)) := by
    conv_lhs => rw [← b'.sum_repr' (b i)]; rw [hsum_l, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [S.cliffordMul_smul_left, ← S.cliffordMulCLM_apply, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [S.cliffordMulCLM_apply, map_smul, ← Complex.coe_smul (⟪b' k, b i⟫_ℝ),
        S.cliffordMul_smul_right, Complex.coe_smul, smul_smul]
  have hinner (j k : ι') : (∑ i, ⟪b' j, b i⟫_ℝ * ⟪b' k, b i⟫_ℝ) = if j = k then 1 else 0 := by
    rw [show (∑ i, ⟪b' j, b i⟫_ℝ * ⟪b' k, b i⟫_ℝ) = ⟪b' j, ∑ i, ⟪b i, b' k⟫_ℝ • b i⟫_ℝ by
      rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_smul_right, real_inner_comm (b i) (b' k), mul_comm],
      b.sum_repr', orthonormal_iff_ite.mp b'.orthonormal]
  rw [diracApply_def]; simp_rw [hexp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hinner]; simp

section FiniteDimDirac

variable [FiniteDimensional ℝ V]

/-- The Bourguignon–Gauduchon pulled-back principal Dirac operator at a metric `h`. -/
def pulledBackDiracApply (S : HermitianCliffordModule (ambientNegQuad V) W)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (h : V →L[ℝ] V →L[ℝ] ℝ) (dpsi : V →ₗ[ℝ] W) : W :=
  ∑ i, S.cliffordMul (b i) (dpsi (h.metricChangeTransport (b i)))

theorem pulledBackDiracApply_eq_diracApply_comp (S : HermitianCliffordModule (ambientNegQuad V) W)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (h : V →L[ℝ] V →L[ℝ] ℝ) (dpsi : V →ₗ[ℝ] W) :
    pulledBackDiracApply S b h dpsi =
      diracApply S b (dpsi.comp h.metricChangeTransport.toLinearMap) :=
  by rw [pulledBackDiracApply, diracApply_def]; rfl

@[simp] theorem pulledBackDiracApply_innerSL (S : HermitianCliffordModule (ambientNegQuad V) W)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (dpsi : V →ₗ[ℝ] W) :
    pulledBackDiracApply S b (innerSL ℝ) dpsi = diracApply S b dpsi := by
  rw [pulledBackDiracApply, diracApply_def]; simp

theorem pulledBackDiracApply_eq_of_orthonormalBasis
    (S : HermitianCliffordModule (ambientNegQuad V) W) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (b : OrthonormalBasis ι ℝ V) (b' : OrthonormalBasis ι' ℝ V)
    (h : V →L[ℝ] V →L[ℝ] ℝ) (dpsi : V →ₗ[ℝ] W) :
    pulledBackDiracApply S b h dpsi = pulledBackDiracApply S b' h dpsi := by
  rw [pulledBackDiracApply_eq_diracApply_comp, pulledBackDiracApply_eq_diracApply_comp]
  exact diracApply_eq_of_orthonormalBasis S b b' _

/-- **First-Order Metric Variation Formula for Dirac Operators** (Bourguignon–Gauduchon 1992):
for `g_t = innerSL ℝ + t • k` with `k` symmetric,
`d/dt|_{t=0} Re ⟪D_t ψ, φ⟫_ℂ = -∑ i, ∑ j, k (b i) (b j) * Q_{ψ,φ}(b i, b j)`. -/
theorem hasDerivAt_re_inner_pulledBackDiracApply
    (S : HermitianCliffordModule (ambientNegQuad V) W)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (dpsi : V →ₗ[ℝ] W) (phi : W)
    {k : V →L[ℝ] V →L[ℝ] ℝ} (hk : ∀ u v, k u v = k v u) :
    HasDerivAt
      (fun t : ℝ ↦ RCLike.re ⟪pulledBackDiracApply S b
        ((innerSLSymBilin V : V →L[ℝ] V →L[ℝ] ℝ) + t • k) dpsi, phi⟫_ℂ)
      (-∑ i, ∑ j, k (b i) (b j) * energyMomentumTensor S dpsi phi (b i) (b j)) 0 := by
  let g0 : V →L[ℝ] V →L[ℝ] ℝ := innerSLSymBilin V
  have hT := hasDerivAt_metricChangeTransport_innerSL hk
  let dpsiCLM : V →L[ℝ] W := { dpsi with cont := dpsi.continuous_of_finiteDimensional }
  have hterm (i : ι) : HasDerivAt
      (fun t : ℝ ↦ RCLike.re ⟪S.cliffordMul (b i) (dpsi ((g0 + t • k).metricChangeTransport (b i))),
        phi⟫_ℂ) (-(1 / 2 : ℝ) * RCLike.re ⟪S.cliffordMul (b i) (dpsi (k♯ (b i))), phi⟫_ℂ) 0 := by
    let L : (V →L[ℝ] V) →L[ℝ] ℝ :=
      { toFun := fun A ↦ RCLike.re ⟪S.cliffordMul (b i) (dpsi (A (b i))), phi⟫_ℂ
        map_add' := fun _ _ ↦ by simp [dpsi.map_add, S.cliffordMul_add_right, inner_add_left]
        map_smul' := fun c A ↦ by
          simp only [smul_apply, dpsi.map_smul, ← Complex.coe_smul, S.cliffordMul_smul_right,
            inner_smul_left, RCLike.re_to_complex, Complex.conj_ofReal, Complex.re_ofReal_mul]; rfl
        cont := Complex.reCLM.continuous.comp ((continuous_inner.comp (Continuous.prodMk
          continuous_id continuous_const)).comp (((S.cliffordMulCLM (b i)).restrictScalars
            ℝ).continuous.comp (dpsiCLM.continuous.comp
              (ContinuousLinearMap.apply ℝ V (b i)).continuous))) }
    have hval : L (-(1 / 2 : ℝ) • k♯) =
        -(1 / 2 : ℝ) * RCLike.re ⟪S.cliffordMul (b i) (dpsi (k♯ (b i))), phi⟫_ℂ := by
      simpa [L, smul_eq_mul] using L.map_smul (-(1 / 2 : ℝ)) k♯
    have hc := L.hasFDerivAt.comp_hasDerivAt 0 hT; rw [hval] at hc; exact hc
  have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [show (∑ i : ι, fun t : ℝ ↦ RCLike.re ⟪S.cliffordMul (b i)
      (dpsi ((g0 + t • k).metricChangeTransport (b i))), phi⟫_ℂ) =
      fun t : ℝ ↦ RCLike.re ⟪pulledBackDiracApply S b (g0 + t • k) dpsi, phi⟫_ℂ from
    funext fun t ↦ by simp only [Finset.sum_apply, pulledBackDiracApply, sum_inner,
      map_sum]] at hsum
  have hinner_exp (i : ι) : RCLike.re ⟪S.cliffordMul (b i) (dpsi (k♯ (b i))), phi⟫_ℂ =
      ∑ j, k (b i) (b j) * RCLike.re ⟪S.cliffordMul (b i) (dpsi (b j)), phi⟫_ℂ := by
    have hexp : k♯ (b i) = ∑ j, k (b i) (b j) • b j := by
      conv_lhs => rw [← b.sum_repr' (k♯ (b i))]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm, continuousLinearMapOfBilin_apply]
    rw [hexp, map_sum, ← S.cliffordMulCLM_apply, map_sum, sum_inner, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [S.cliffordMulCLM_apply, map_smul, ← Complex.coe_smul, S.cliffordMul_smul_right,
        inner_smul_left]; simp only [RCLike.re_to_complex, Complex.conj_ofReal,
          Complex.re_ofReal_mul]
  have hswap : (∑ i, ∑ j, k (b i) (b j) * RCLike.re ⟪S.cliffordMul (b i) (dpsi (b j)), phi⟫_ℂ) =
      ∑ i, ∑ j, k (b i) (b j) * RCLike.re ⟪S.cliffordMul (b j) (dpsi (b i)), phi⟫_ℂ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hk (b i) (b j)]
  have hval : (∑ i, -(1 / 2 : ℝ) * RCLike.re ⟪S.cliffordMul (b i) (dpsi (k♯ (b i))), phi⟫_ℂ) =
      -∑ i, ∑ j, k (b i) (b j) * energyMomentumTensor S dpsi phi (b i) (b j) := by
    simp_rw [hinner_exp, ← Finset.mul_sum]
    rw [show -(1 / 2 : ℝ) * ∑ i, ∑ j, k (b i) (b j) *
          RCLike.re ⟪S.cliffordMul (b i) (dpsi (b j)), phi⟫_ℂ = -(1 / 4 : ℝ) * ((∑ i, ∑ j,
            k (b i) (b j) * RCLike.re ⟪S.cliffordMul (b i) (dpsi (b j)), phi⟫_ℂ) + (∑ i, ∑ j,
              k (b i) (b j) * RCLike.re ⟪S.cliffordMul (b j) (dpsi (b i)), phi⟫_ℂ)) by
      rw [← hswap]; ring]
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib,
      energyMomentumTensor_apply, inner_add_left, map_add]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hval] at hsum; exact hsum

/-- Conformal specialization of the first-order metric variation formula for `g_t = (1 + 2 u t) g`:
`d/dt|_{t=0} Re ⟪D_t ψ, φ⟫_ℂ = -u * Re ⟪D_g ψ, φ⟫_ℂ`. -/
theorem hasDerivAt_re_inner_pulledBackDiracApply_conformal
    (S : HermitianCliffordModule (ambientNegQuad V) W)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (dpsi : V →ₗ[ℝ] W) (phi : W) (u : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ RCLike.re ⟪pulledBackDiracApply S b
        ((1 + t * (2 * u)) • (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)) dpsi, phi⟫_ℂ)
      (-u * RCLike.re ⟪diracApply S b dpsi, phi⟫_ℂ) 0 := by
  let g0 : V →L[ℝ] V →L[ℝ] ℝ := innerSLSymBilin V
  have hfn : (fun t : ℝ ↦ RCLike.re ⟪pulledBackDiracApply S b
        ((1 + t * (2 * u)) • (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)) dpsi, phi⟫_ℂ) =
      fun t : ℝ ↦ RCLike.re ⟪pulledBackDiracApply S b (g0 + t • ((2 * u) • g0)) dpsi, phi⟫_ℂ := by
    funext t; rw [show (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) = g0 from rfl, add_smul, one_smul, smul_smul]
  rw [hfn]
  have hd := hasDerivAt_re_inner_pulledBackDiracApply S b dpsi phi (k := (2 * u) • g0)
    (fun x y ↦ by
      simp only [g0, coe_innerSLSymBilin, smul_apply]
      rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm])
  have hrow (i : ι) : ∑ j, ((2 * u) • g0) (b i) (b j) *
        energyMomentumTensor S dpsi phi (b i) (b j) =
      (2 * u) * energyMomentumTensor S dpsi phi (b i) (b i) := by
    rw [Finset.sum_eq_single i]
    · simp only [g0, coe_innerSLSymBilin, smul_apply, smul_eq_mul]
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    · intro j _ hji
      simp only [g0, coe_innerSLSymBilin, smul_apply, smul_eq_mul]
      rw [innerSL_apply_apply, b.orthonormal.2 hji.symm]; ring
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hval : (-∑ i, ∑ j, ((2 * u) • g0) (b i) (b j) *
      energyMomentumTensor S dpsi phi (b i) (b j)) = -u * RCLike.re ⟪diracApply S b dpsi, phi⟫_ℂ :=
    by simp_rw [hrow, ← Finset.mul_sum, sum_energyMomentumTensor_diag]; ring
  rwa [hval] at hd

end FiniteDimDirac
end EnergyMomentumDirac

/-! ## Section 5: Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- Explicit diagonal bilinear form `h(u, v) = a u₀ v₀ + b u₁ v₁` on `EuclideanSpace ℝ (Fin 2)`. -/
def diagBilin2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ a * u 0 * v 0 + b * u 1 * v 1
          map_add' := fun _ _ ↦ by simp; ring
          map_smul' := fun _ _ ↦ by simp [smul_eq_mul]; ring }
      map_add' := fun _ _ ↦ by ext v; simp; ring
      map_smul' := fun _ _ ↦ by ext v; simp [smul_eq_mul]; ring }

@[simp] theorem diagBilin2_apply (a b : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    diagBilin2 a b u v = a * u 0 * v 0 + b * u 1 * v 1 := by rw [diagBilin2]; rfl

theorem isStrictlyPositive_diagBilin2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsStrictlyPositive (diagBilin2 a b)♯ := by
  rw [isStrictlyPositive_continuousLinearMapOfBilin_iff]
  refine ⟨fun u v ↦ by simp; ring, fun v hv ↦ ?_⟩
  simp only [diagBilin2_apply]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h; exact hv (by ext i; fin_cases i <;> simp [h.1, h.2])
  rcases hne with h0 | h1 <;>
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_pos_of_ne_zero ‹_›]

/-- Concrete diagonal positive bilinear form `diag(4, 9)` on `ℝ²`. -/
def diagBilinFourNine : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  diagBilin2 4 9

theorem isStrictlyPositive_diagBilinFourNine : IsStrictlyPositive diagBilinFourNine♯ :=
  isStrictlyPositive_diagBilin2 (by norm_num) (by norm_num)

/-- The Bourguignon–Gauduchon gauge of `h = diag(4, 9)` on `ℝ²` is `b^g_h = diag(1/2, 1/3)`. -/
theorem bgGauge_diagBilinFourNine_apply (u : EuclideanSpace ℝ (Fin 2)) :
    bgGauge diagBilinFourNine isStrictlyPositive_diagBilinFourNine u 0 = (1 / 2 : ℝ) * u 0 ∧
      bgGauge diagBilinFourNine isStrictlyPositive_diagBilinFourNine u 1 = (1 / 3 : ℝ) * u 1 := by
  let S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ !₂[(1 / 2 : ℝ) * v 0, (1 / 3 : ℝ) * v 1]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring }
  have hS0 (v : EuclideanSpace ℝ (Fin 2)) : S v 0 = (1 / 2 : ℝ) * v 0 := rfl
  have hS1 (v : EuclideanSpace ℝ (Fin 2)) : S v 1 = (1 / 3 : ℝ) * v 1 := rfl
  have hEq : S = (bgGauge diagBilinFourNine isStrictlyPositive_diagBilinFourNine :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    bgGauge_eq_of_isSymmetric_nonneg_isometry diagBilinFourNine isStrictlyPositive_diagBilinFourNine
      (fun v w ↦ by simp only [ContinuousLinearMap.coe_coe, EuclideanSpace.inner_eq_star_dotProduct,
        Fin.sum_univ_two, star_trivial, dotProduct, hS0, hS1]; ring)
      (fun v ↦ by simp only [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two,
        star_trivial, dotProduct, hS0, hS1]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
      (fun v w ↦ by simp only [diagBilinFourNine, diagBilin2_apply, hS0, hS1,
        EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, star_trivial, dotProduct]; ring)
  have hu := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] _ ↦ L u) hEq.symm
  exact ⟨by simpa [hS0] using congrArg (· 0) hu, by simpa [hS1] using congrArg (· 1) hu⟩

private def spinor2VectorOp (v : EuclideanSpace ℝ (Fin 2)) : Module.End ℂ (WithLp 2 (ℂ × ℂ)) where
  toFun ψ := WithLp.toLp 2 ((Complex.I * (v 0 : ℂ) - (v 1 : ℂ)) * ψ.ofLp.2,
    (Complex.I * (v 0 : ℂ) + (v 1 : ℂ)) * ψ.ofLp.1)
  map_add' _ _ := by apply WithLp.ofLp_injective; ext <;> simp <;> ring
  map_smul' _ _ := by apply WithLp.ofLp_injective; ext <;> simp [smul_eq_mul] <;> ring

private def spinor2VectorMap :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Module.End ℂ (WithLp 2 (ℂ × ℂ)) where
  toFun := spinor2VectorOp
  map_add' _ _ := by ext ψ; apply WithLp.ofLp_injective; ext <;> (simp [spinor2VectorOp]; ring)
  map_smul' _ _ := by
    ext ψ; apply WithLp.ofLp_injective; ext <;> (simp [spinor2VectorOp, smul_eq_mul]; ring)

/-- Explicit `WithLp 2 (ℂ × ℂ)` Hermitian Clifford module over `Cl(ℝ², -‖·‖²)`. -/
def spinorModule2 :
    HermitianCliffordModule (ambientNegQuad (EuclideanSpace ℝ (Fin 2))) (WithLp 2 (ℂ × ℂ)) where
  rep := CliffordAlgebra.lift (ambientNegQuad (EuclideanSpace ℝ (Fin 2)))
    ⟨spinor2VectorMap, fun v ↦ by
      ext ψ; apply WithLp.ofLp_injective; ext <;>
        (simp only [mul_apply_eq_comp, spinor2VectorMap, LinearMap.coe_mk, AddHom.coe_mk,
          spinor2VectorOp, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
          ambientNegQuad_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, WithLp.ofLp_toLp,
          Real.norm_eq_abs, sq_abs]
         ring_nf; simp [Complex.I_sq]; ring)⟩
  skewAdjoint v ψ φ := by
    simp only [CliffordAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk, spinor2VectorMap,
      spinor2VectorOp]; simp [inner]; ring

@[simp] theorem spinorModule2_cliffordMul_apply
    (v : EuclideanSpace ℝ (Fin 2)) (ψ : WithLp 2 (ℂ × ℂ)) :
    spinorModule2.cliffordMul v ψ = WithLp.toLp 2 ((Complex.I * (v 0 : ℂ) - (v 1 : ℂ)) *
      ψ.ofLp.2, (Complex.I * (v 0 : ℂ) + (v 1 : ℂ)) * ψ.ofLp.1) := by
  simp [HermitianCliffordModule.cliffordMul_def, spinorModule2, spinor2VectorMap, spinor2VectorOp]

theorem spinorModule2_nontrivial_action :
    spinorModule2.cliffordMul (EuclideanSpace.basisFun (Fin 2) ℝ 0) (WithLp.toLp 2 (1, 0)) ≠ 0 := by
  intro h; simpa [EuclideanSpace.basisFun_apply] using
    congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ x.ofLp.2) h

/-- Concrete non-degenerate spinor derivative map on `ℝ²` with values in `WithLp 2 (ℂ × ℂ)`. -/
def spinor2TestDeriv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] WithLp 2 (ℂ × ℂ) where
  toFun v := WithLp.toLp 2 ((v 0 : ℂ), 0)
  map_add' _ _ := by apply WithLp.ofLp_injective; ext <;> simp
  map_smul' _ _ := by apply WithLp.ofLp_injective; ext <;> simp [smul_eq_mul]

/-- Concrete nonvanishing energy–momentum tensor and Dirac operator witness on `ℝ²`. -/
theorem energyMomentumTensor_witness :
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let phi : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (0, Complex.I)
    energyMomentumTensor spinorModule2 spinor2TestDeriv phi (b 0) (b 0) = (1 / 2 : ℝ) ∧
      energyMomentumTensor spinorModule2 spinor2TestDeriv phi (b 0) (b 0) ≠ 0 ∧
      diracApply spinorModule2 b spinor2TestDeriv = phi ∧
      diracApply spinorModule2 b spinor2TestDeriv ≠ 0 := by
  intro b phi
  have hcm : spinorModule2.cliffordMul (b 0) (spinor2TestDeriv (b 0)) = phi := by
    apply WithLp.ofLp_injective; ext <;> simp [b, phi, spinor2TestDeriv,
      EuclideanSpace.basisFun_apply]
  have hdir : diracApply spinorModule2 b spinor2TestDeriv = phi := by
    rw [diracApply_def, Fin.sum_univ_two]; apply WithLp.ofLp_injective; ext <;>
      simp [b, phi, spinor2TestDeriv, EuclideanSpace.basisFun_apply]
  have hQ00 : energyMomentumTensor spinorModule2 spinor2TestDeriv phi (b 0) (b 0) = 1 / 2 := by
    rw [energyMomentumTensor_apply, hcm, ← two_smul ℂ phi, inner_smul_left,
      show ⟪phi, phi⟫_ℂ = (1 : ℂ) by simp [phi, inner, Complex.I_mul_I], mul_one, map_ofNat,
      RCLike.re_to_complex, Complex.re_ofNat]; norm_num
  refine ⟨hQ00, by rw [hQ00]; norm_num, hdir, fun h0 ↦ ?_⟩
  simpa [phi] using congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ x.ofLp.2) (hdir.symm.trans h0)

end Witnesses
end Geometry.SpinWeylBourguignonGaud
end
end
