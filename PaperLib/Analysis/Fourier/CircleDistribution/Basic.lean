module

public import PaperLib.Analysis.Fourier.CircleDistribution.TestFunction
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Periodic Distributions and the Schwartz–Fourier Bijection on the Circle

This module develops the topological dual `AddCircle.Distribution T 𝕜`
($\mathcal{D}'(\mathbb{T}_T, \mathbb{K})$) of smooth periodic test functions
`AddCircle.SmoothMap T 𝕜` on `AddCircle T` (`T > 0`, `[RCLike 𝕜]`), equipped with the weak-$*$
topology of pointwise convergence on `SmoothMap T 𝕜`, under standard Lean axioms.

## Main declarations

* `AddCircle.Distribution`,
  `AddCircle.Distribution.continuous_linearMap_iff_exists_seminorm_bound`,
  `AddCircle.Distribution.exists_seminorm_bound`, `AddCircle.Distribution.ofSeminormBound`:
  periodic distributions `WeakDual 𝕜 (SmoothMap T 𝕜)` and finite-order $C^k$-seminorm bounds.
* `AddCircle.ofIntegrable`, `AddCircle.ofSmoothMap`, `AddCircle.constDistribution`,
  `AddCircle.diracDistribution`, `AddCircle.ofIntegrable_eq_zero_iff`,
  `AddCircle.ofSmoothMap_injective`: regular distributions, constant functionals, Dirac masses,
  and almost-everywhere injectivity on $L^1(\mathbb{T}_T, \mathbb{K})$.
* `AddCircle.distribDeriv`, `AddCircle.distribIteratedDeriv`, `AddCircle.distribMul`,
  `AddCircle.distribDeriv_distribMul`, `AddCircle.distribIteratedDeriv_distribMul`,
  `AddCircle.distribIteratedDeriv_ofSmoothMap`: distributional calculus and Leibniz rules.
* `AddCircle.Distribution.complexify`, `AddCircle.distribFourierCoeffℂ`,
  `AddCircle.distribFourierCoeff`: complexification and distributional Fourier coefficients.
* `AddCircle.IsPolyBoundedSeq`, `AddCircle.IsRealPolyBoundedSeq`, `AddCircle.ofPolyBoundedSeq`,
  `AddCircle.ofRealPolyBoundedSeq`, `AddCircle.complexFourierEquiv`, `AddCircle.realFourierEquiv`,
  `AddCircle.distrib_pairing_eq_tsum_fourierCoeffℂ`,
  `AddCircle.distrib_pairing_eq_tsum_re_fourierCoeff`: Schwartz–Fourier bijection and pairing.
* `AddCircle.distribIteratedDeriv_eq_zero_iff`, `AddCircle.distribDeriv_eq_zero_iff`,
  `AddCircle.distribIteratedDeriv_two_eq_zero_iff`: distributional constancy on `AddCircle T`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace AddCircle

private def smoothMapOfRealRCLike {T : ℝ} (𝕜 : Type*) [RCLike 𝕜] (φ : SmoothMap T ℝ) :
    SmoothMap T 𝕜 :=
  ⟨fun x ↦ algebraMap ℝ 𝕜 (φ x), (RCLike.ofRealCLM (K := 𝕜)).contDiff.comp φ.contDiff_lift⟩

@[simp] private theorem smoothMapOfRealRCLike_apply {T : ℝ} (𝕜 : Type*) [RCLike 𝕜]
    (φ : SmoothMap T ℝ) (x : AddCircle T) :
    smoothMapOfRealRCLike 𝕜 φ x = algebraMap ℝ 𝕜 (φ x) := by rfl

private def smoothMapReRCLike {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] (φ : SmoothMap T 𝕜) :
    SmoothMap T ℝ :=
  ⟨fun x ↦ RCLike.re (φ x), (RCLike.reCLM (K := 𝕜)).contDiff.comp φ.contDiff_lift⟩

@[simp] private theorem smoothMapReRCLike_apply {T : ℝ} {𝕜 : Type*} [RCLike 𝕜]
    (φ : SmoothMap T 𝕜) (x : AddCircle T) : smoothMapReRCLike φ x = RCLike.re (φ x) := by rfl

private def smoothMapImRCLike {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] (φ : SmoothMap T 𝕜) :
    SmoothMap T ℝ :=
  ⟨fun x ↦ RCLike.im (φ x), (RCLike.imCLM (K := 𝕜)).contDiff.comp φ.contDiff_lift⟩

@[simp] private theorem smoothMapImRCLike_apply {T : ℝ} {𝕜 : Type*} [RCLike 𝕜]
    (φ : SmoothMap T 𝕜) (x : AddCircle T) : smoothMapImRCLike φ x = RCLike.im (φ x) := by rfl

private theorem smoothMap_decomp_rclike {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] (φ : SmoothMap T 𝕜) :
    smoothMapOfRealRCLike 𝕜 (smoothMapReRCLike φ) +
      (RCLike.I : 𝕜) • smoothMapOfRealRCLike 𝕜 (smoothMapImRCLike φ) = φ := by
  ext x; simp only [add_apply, smul_apply, smoothMapOfRealRCLike_apply, smoothMapReRCLike_apply,
    smoothMapImRCLike_apply, RCLike.algebraMap_eq_ofReal, smul_eq_mul, mul_comm (RCLike.I : 𝕜)]
  exact RCLike.re_add_im (φ x)

private theorem iteratedDeriv_smoothMapOfRealRCLike {T : ℝ} (𝕜 : Type*) [RCLike 𝕜]
    (k : ℕ) (φ : SmoothMap T ℝ) :
    (smoothMapOfRealRCLike 𝕜 φ).iteratedDeriv k =
      smoothMapOfRealRCLike 𝕜 (φ.iteratedDeriv k) := by
  induction k with
  | zero => ext x; simp
  | succ k ih =>
    refine SmoothMap.ext_coe fun x ↦ ?_
    rw [SmoothMap.iteratedDeriv_succ, ih, SmoothMap.deriv_coe, smoothMapOfRealRCLike_apply,
      SmoothMap.iteratedDeriv_succ, SmoothMap.deriv_coe]
    have hd := ((φ.iteratedDeriv k).contDiff_lift.differentiable (by decide) x).hasDerivAt
    exact ((RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt x hd).deriv

private theorem smoothSeminorm_smoothMapOfRealRCLike_le {T : ℝ} {𝕜 : Type*} [RCLike 𝕜]
    [Fact (0 < T)] (k : ℕ) (φ : SmoothMap T ℝ) :
    smoothSeminorm T 𝕜 k (smoothMapOfRealRCLike 𝕜 φ) ≤ smoothSeminorm T ℝ k φ := by
  rw [show smoothSeminorm T 𝕜 k (smoothMapOfRealRCLike 𝕜 φ) =
      smoothSeminorm T 𝕜 0 ((smoothMapOfRealRCLike 𝕜 φ).iteratedDeriv k) by
        rw [smoothSeminorm_iteratedDeriv, zero_add], iteratedDeriv_smoothMapOfRealRCLike]
  refine (smoothSeminorm_le_iff (apply_nonneg _ _)).mpr fun x ↦ ?_
  rw [_root_.iteratedDeriv_zero, smoothMapOfRealRCLike_apply, RCLike.algebraMap_eq_ofReal,
    RCLike.norm_ofReal, ← Real.norm_eq_abs]
  exact (norm_apply_le_smoothSeminorm_zero (φ.iteratedDeriv k) (x : AddCircle T)).trans_eq
    (by rw [smoothSeminorm_iteratedDeriv, zero_add])

/-! ### Periodic distributions and finite-order seminorm characterization -/

/-- The space $\mathcal{D}'(\mathbb{T}_T, \mathbb{K})$ of periodic distributions on `AddCircle T`
(`T > 0`) over `𝕜`, equipped with the weak-$*$ topology of pointwise convergence on
`SmoothMap T 𝕜`. -/
abbrev Distribution (T : ℝ) (𝕜 : Type*) [RCLike 𝕜] [Fact (0 < T)] := WeakDual 𝕜 (SmoothMap T 𝕜)

namespace Distribution
section SeminormBound
variable {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]

theorem ext {u v : Distribution T 𝕜} (h : ∀ φ : SmoothMap T 𝕜, u φ = v φ) : u = v :=
  DFunLike.ext u v h

theorem zero_apply (φ : SmoothMap T 𝕜) : (0 : Distribution T 𝕜) φ = 0 := by rfl
theorem add_apply (u v : Distribution T 𝕜) (φ : SmoothMap T 𝕜) : (u + v) φ = u φ + v φ := by rfl
theorem neg_apply (u : Distribution T 𝕜) (φ : SmoothMap T 𝕜) : (-u) φ = -u φ := by rfl
theorem sub_apply (u v : Distribution T 𝕜) (φ : SmoothMap T 𝕜) : (u - v) φ = u φ - v φ := by rfl
theorem smul_apply (c : 𝕜) (u : Distribution T 𝕜) (φ : SmoothMap T 𝕜) :
    (c • u) φ = c * u φ := by rfl

attribute [local simp] zero_apply add_apply neg_apply sub_apply smul_apply

/-- Convergence in `Distribution T 𝕜` is pointwise convergence on `SmoothMap T 𝕜`. -/
theorem tendsto_iff_forall_eval {ι : Type*} {l : Filter ι} {u : ι → Distribution T 𝕜}
    {v : Distribution T 𝕜} :
    Tendsto u l (𝓝 v) ↔ ∀ φ : SmoothMap T 𝕜, Tendsto (fun i ↦ u i φ) l (𝓝 (v φ)) :=
  tendsto_iff_forall_eval_tendsto_topDualPairing

private theorem finset_sup_smoothSeminorm_eq_sup' (N : ℕ) (φ : SmoothMap T 𝕜) :
    ((Finset.range (N + 1)).sup (smoothSeminorm T 𝕜)) φ =
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ smoothSeminorm T 𝕜 k φ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hrange : Finset.range (N + 2) = insert (N + 1) (Finset.range (N + 1)) :=
      Finset.range_add_one
    simp only [hrange, Finset.sup_insert, Seminorm.sup_apply,
      Finset.sup'_insert Finset.nonempty_range_add_one, ih]

/-- Finite-order $C^k$-seminorm characterization of continuity for linear functionals on
`SmoothMap T 𝕜`. -/
theorem continuous_linearMap_iff_exists_seminorm_bound (L : SmoothMap T 𝕜 →ₗ[𝕜] 𝕜) :
    Continuous L ↔ ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ : SmoothMap T 𝕜, ‖L φ‖ ≤
      C * (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ smoothSeminorm T 𝕜 k φ) := by
  constructor
  · intro hL
    let q : Seminorm 𝕜 (SmoothMap T 𝕜) := (normSeminorm 𝕜 𝕜).comp L
    obtain ⟨s, C, _, hq⟩ :=
      Seminorm.bound_of_continuous (withSeminorms_smoothSeminorm T 𝕜) q (continuous_norm.comp hL)
    refine ⟨s.sup id, (C : ℝ), C.coe_nonneg, fun φ ↦ ?_⟩
    have hsub : s ⊆ Finset.range (s.sup id + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    have hle2 : (s.sup (smoothSeminorm T 𝕜)) φ ≤
        ((Finset.range (s.sup id + 1)).sup (smoothSeminorm T 𝕜)) φ :=
      Seminorm.le_def.mp (Finset.sup_mono hsub) φ
    rw [← finset_sup_smoothSeminorm_eq_sup']
    exact (hq φ).trans (mul_le_mul_of_nonneg_left hle2 C.coe_nonneg)
  · rintro ⟨N, C, hC, hbound⟩
    refine WithSeminorms.continuous_normedSpace_rng 𝕜 (withSeminorms_smoothSeminorm T 𝕜) L
      ⟨Finset.range (N + 1), ⟨C, hC⟩, fun φ ↦ ?_⟩
    change ‖L φ‖ ≤ C * ((Finset.range (N + 1)).sup (smoothSeminorm T 𝕜)) φ
    rw [finset_sup_smoothSeminorm_eq_sup']; exact hbound φ

/-- Every periodic distribution satisfies a global finite-order $C^k$-seminorm bound. -/
theorem exists_seminorm_bound (u : Distribution T 𝕜) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ : SmoothMap T 𝕜, ‖u φ‖ ≤
      C * (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ smoothSeminorm T 𝕜 k φ) :=
  (continuous_linearMap_iff_exists_seminorm_bound u.toStrongDual.toLinearMap).mp
    u.toStrongDual.cont

/-- Construct a periodic distribution from a finite-order seminorm-bounded `𝕜`-linear map. -/
def ofSeminormBound (L : SmoothMap T 𝕜 →ₗ[𝕜] 𝕜) (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ φ : SmoothMap T 𝕜, ‖L φ‖ ≤
      C * (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ smoothSeminorm T 𝕜 k φ)) : Distribution T 𝕜 :=
  StrongDual.toWeakDual ⟨L, (continuous_linearMap_iff_exists_seminorm_bound L).mpr ⟨N, C, hC, hL⟩⟩

theorem ofSeminormBound_def (L : SmoothMap T 𝕜 →ₗ[𝕜] 𝕜) (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ φ : SmoothMap T 𝕜, ‖L φ‖ ≤
      C * (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ smoothSeminorm T 𝕜 k φ)) :
    ofSeminormBound L N C hC hL = StrongDual.toWeakDual
      ⟨L, (continuous_linearMap_iff_exists_seminorm_bound L).mpr ⟨N, C, hC, hL⟩⟩ := by rfl

@[simp] theorem ofSeminormBound_apply (L : SmoothMap T 𝕜 →ₗ[𝕜] 𝕜) (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ φ : SmoothMap T 𝕜, ‖L φ‖ ≤
      C * (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ smoothSeminorm T 𝕜 k φ)) (φ : SmoothMap T 𝕜) :
    ofSeminormBound L N C hC hL φ = L φ := by rfl

/-- Construct an order-`0` periodic distribution bounded by `smoothSeminorm T 𝕜 0`. -/
def ofOrderZeroBound (L : SmoothMap T 𝕜 →ₗ[𝕜] 𝕜) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ φ : SmoothMap T 𝕜, ‖L φ‖ ≤ C * smoothSeminorm T 𝕜 0 φ) : Distribution T 𝕜 :=
  ofSeminormBound L 0 C hC fun φ ↦ by simpa using hL φ

@[simp] theorem ofOrderZeroBound_apply (L : SmoothMap T 𝕜 →ₗ[𝕜] 𝕜) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ φ : SmoothMap T 𝕜, ‖L φ‖ ≤ C * smoothSeminorm T 𝕜 0 φ) (φ : SmoothMap T 𝕜) :
    ofOrderZeroBound L C hC hL φ = L φ := by rfl

end SeminormBound
end Distribution

attribute [local simp] Distribution.zero_apply Distribution.add_apply Distribution.neg_apply
  Distribution.sub_apply Distribution.smul_apply

/-! ### Regular distributions, constant functionals, Dirac masses, and $L^1$ injectivity -/

section RegularAndDirac
variable {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]

private theorem integrable_mul_smoothMap {f : AddCircle T → 𝕜} (hf : Integrable f haarAddCircle)
    (φ : SmoothMap T 𝕜) : Integrable (fun x ↦ f x * φ x) haarAddCircle := by
  have hcomm : (fun x ↦ f x * φ x) = fun x ↦ φ x * f x := funext fun _ ↦ mul_comm _ _
  rw [hcomm]; exact hf.bdd_mul φ.continuous.aestronglyMeasurable
    (Eventually.of_forall (norm_apply_le_smoothSeminorm_zero φ))

private theorem norm_integral_mul_smoothMap_le {f : AddCircle T → 𝕜}
    (hf : Integrable f haarAddCircle) (φ : SmoothMap T 𝕜) :
    ‖∫ x, f x * φ x ∂haarAddCircle‖ ≤ (∫ x, ‖f x‖ ∂haarAddCircle) * smoothSeminorm T 𝕜 0 φ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hf.norm.mul_const (smoothSeminorm T 𝕜 0 φ))
    (Eventually.of_forall fun x ↦ ?_)).trans_eq (integral_mul_const _ _)
  dsimp only; rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_apply_le_smoothSeminorm_zero φ x) (norm_nonneg _)

/-- The regular periodic distribution $T_f \in \mathcal{D}'(\mathbb{T}_T, \mathbb{K})$ associated
to `f : AddCircle T → 𝕜`, acting by $\varphi \mapsto \int f(x)\varphi(x)\,d\mu_T$. -/
def ofIntegrable (f : AddCircle T → 𝕜) (hf : Integrable f haarAddCircle) : Distribution T 𝕜 :=
  Distribution.ofOrderZeroBound
    { toFun := fun φ ↦ ∫ x, f x * φ x ∂haarAddCircle
      map_add' := fun φ ψ ↦ by
        simp only [add_apply, mul_add]
        exact integral_add (integrable_mul_smoothMap hf φ) (integrable_mul_smoothMap hf ψ)
      map_smul' := fun c φ ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]; congr 1; ext x; ring }
    (∫ x, ‖f x‖ ∂haarAddCircle) (integral_nonneg fun _ ↦ norm_nonneg _)
    (norm_integral_mul_smoothMap_le hf)

@[simp] theorem ofIntegrable_apply (f : AddCircle T → 𝕜) (hf : Integrable f haarAddCircle)
    (φ : SmoothMap T 𝕜) : ofIntegrable f hf φ = ∫ x, f x * φ x ∂haarAddCircle := by rfl

theorem norm_ofIntegrable_apply_le (f : AddCircle T → 𝕜) (hf : Integrable f haarAddCircle)
    (φ : SmoothMap T 𝕜) :
    ‖ofIntegrable f hf φ‖ ≤ (∫ x, ‖f x‖ ∂haarAddCircle) * smoothSeminorm T 𝕜 0 φ :=
  norm_integral_mul_smoothMap_le hf φ
theorem ofIntegrable_congr_ae {f g : AddCircle T → 𝕜} (hf : Integrable f haarAddCircle)
    (hg : Integrable g haarAddCircle) (hfg : f =ᵐ[haarAddCircle] g) :
    ofIntegrable f hf = ofIntegrable g hg :=
  Distribution.ext fun _ ↦ integral_congr_ae (by filter_upwards [hfg] with x hx; simp [hx])
@[simp] theorem ofIntegrable_zero :
    ofIntegrable (0 : AddCircle T → 𝕜) (integrable_zero _ _ _) = 0 :=
  Distribution.ext fun _ ↦ by simp
theorem ofIntegrable_add {f g : AddCircle T → 𝕜} (hf : Integrable f haarAddCircle)
    (hg : Integrable g haarAddCircle) :
    ofIntegrable (f + g) (hf.add hg) = ofIntegrable f hf + ofIntegrable g hg :=
  Distribution.ext fun φ ↦ by
    simp only [ofIntegrable_apply, Pi.add_apply, add_mul, Distribution.add_apply]
    exact integral_add (integrable_mul_smoothMap hf φ) (integrable_mul_smoothMap hg φ)
theorem ofIntegrable_neg {f : AddCircle T → 𝕜} (hf : Integrable f haarAddCircle) :
    ofIntegrable (-f) hf.neg = -ofIntegrable f hf :=
  Distribution.ext fun _ ↦ by simp [neg_mul, integral_neg]
theorem ofIntegrable_sub {f g : AddCircle T → 𝕜} (hf : Integrable f haarAddCircle)
    (hg : Integrable g haarAddCircle) :
    ofIntegrable (f - g) (hf.sub hg) = ofIntegrable f hf - ofIntegrable g hg :=
  Distribution.ext fun φ ↦ by
    simp only [ofIntegrable_apply, Pi.sub_apply, sub_mul, Distribution.sub_apply]
    exact integral_sub (integrable_mul_smoothMap hf φ) (integrable_mul_smoothMap hg φ)
theorem ofIntegrable_smul (c : 𝕜) {f : AddCircle T → 𝕜} (hf : Integrable f haarAddCircle) :
    ofIntegrable (c • f) (hf.smul c) = c • ofIntegrable f hf :=
  Distribution.ext fun _ ↦ by
    simp only [ofIntegrable_apply, Pi.smul_apply, smul_eq_mul, Distribution.smul_apply]
    rw [← integral_const_mul]; congr 1; ext x; ring

theorem tendsto_ofIntegrable_of_l1 {ι : Type*} {l : Filter ι} {f : ι → AddCircle T → 𝕜}
    {g : AddCircle T → 𝕜} (hf : ∀ i, Integrable (f i) haarAddCircle)
    (hg : Integrable g haarAddCircle)
    (hlim : Tendsto (fun i ↦ ∫ x, ‖f i x - g x‖ ∂haarAddCircle) l (𝓝 0)) :
    Tendsto (fun i ↦ ofIntegrable (f i) (hf i)) l (𝓝 (ofIntegrable g hg)) := by
  rw [Distribution.tendsto_iff_forall_eval]; intro φ; rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (by simpa [zero_mul] using hlim.mul_const (smoothSeminorm T 𝕜 0 φ))
  have hsub : ofIntegrable (f i) (hf i) φ - ofIntegrable g hg φ =
      ofIntegrable (f i - g) ((hf i).sub hg) φ := by rw [ofIntegrable_sub]; rfl
  rw [hsub]; exact norm_ofIntegrable_apply_le (f i - g) ((hf i).sub hg) φ

/-- Embedding $L^1(\mathbb{T}_T, \mathbb{K})$ (`Lp 𝕜 1 haarAddCircle`) into `Distribution T 𝕜`. -/
def ofLpOne (f : Lp 𝕜 1 (haarAddCircle (T := T))) : Distribution T 𝕜 :=
  ofIntegrable f ((Lp.memLp f).integrable le_rfl)

@[simp] theorem ofLpOne_apply (f : Lp 𝕜 1 (haarAddCircle (T := T))) (φ : SmoothMap T 𝕜) :
    ofLpOne f φ = ∫ x, f x * φ x ∂haarAddCircle := by rfl

/-- Continuity of $L^1(\mathbb{T}_T, \mathbb{K}) \to \mathcal{D}'(\mathbb{T}_T, \mathbb{K})$. -/
theorem continuous_ofLpOne :
    Continuous (ofLpOne : Lp 𝕜 1 (haarAddCircle (T := T)) → Distribution T 𝕜) := by
  refine WeakDual.continuous_of_continuous_eval fun φ ↦ Metric.continuous_iff.mpr fun f ε hε ↦ ?_
  have hden : 0 < smoothSeminorm T 𝕜 0 φ + 1 :=
    add_pos_of_nonneg_of_pos (apply_nonneg _ _) zero_lt_one
  refine ⟨ε / (smoothSeminorm T 𝕜 0 φ + 1), div_pos hε hden, fun g hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hg_int := (Lp.memLp g).integrable le_rfl
  have hf_int := (Lp.memLp f).integrable le_rfl
  have hsub : ofLpOne g φ - ofLpOne f φ = ofIntegrable (⇑g - ⇑f) (hg_int.sub hf_int) φ := by
    change ofIntegrable g hg_int φ - ofIntegrable f hf_int φ = _; rw [ofIntegrable_sub]; rfl
  rw [hsub]
  have hl1 : ∫ x, ‖(g : AddCircle T → 𝕜) x - f x‖ ∂haarAddCircle ≤ ‖g - f‖ := by
    have hnorm : ∫ x, ‖(g : AddCircle T → 𝕜) x - f x‖ ∂haarAddCircle =
        ∫ x, ‖(↑(g - f) : AddCircle T → 𝕜) x‖ ∂haarAddCircle :=
      integral_congr_ae (by filter_upwards [Lp.coeFn_sub g f] with x hx; rw [hx, Pi.sub_apply])
    rw [hnorm, MeasureTheory.L1.norm_eq_integral_norm]
  calc
    ‖ofIntegrable (⇑g - ⇑f) (hg_int.sub hf_int) φ‖
        ≤ (∫ x, ‖(g : AddCircle T → 𝕜) x - f x‖ ∂haarAddCircle) * smoothSeminorm T 𝕜 0 φ :=
          norm_ofIntegrable_apply_le _ _ φ
    _ ≤ ‖g - f‖ * (smoothSeminorm T 𝕜 0 φ + 1) :=
          mul_le_mul hl1 (by linarith) (apply_nonneg _ _) (norm_nonneg _)
    _ < (ε / (smoothSeminorm T 𝕜 0 φ + 1)) * (smoothSeminorm T 𝕜 0 φ + 1) :=
          mul_lt_mul_of_pos_right hdist hden
    _ = ε := div_mul_cancel₀ ε hden.ne'

private theorem fourierCoeff_ofReal_eq_cos_sin_integral {f : AddCircle T → ℝ}
    (hf : Integrable f haarAddCircle) (n : ℤ) :
    fourierCoeff (fun x ↦ (f x : ℂ)) n =
      ((∫ x, f x * SmoothMap.cosChar T n x ∂haarAddCircle : ℝ) : ℂ) -
        Complex.I * ((∫ x, f x * SmoothMap.sinChar T n x ∂haarAddCircle : ℝ) : ℂ) := by
  have hpt : ∀ x : AddCircle T, fourier (-n) x • (f x : ℂ) =
      ((f x * SmoothMap.cosChar T n x : ℝ) : ℂ) -
        Complex.I * ((f x * SmoothMap.sinChar T n x : ℝ) : ℂ) := fun x ↦ by
    have hx := congr_arg (· x) (SmoothMap.ofReal_cosChar_sub_I_sinChar T n).symm
    simp only [SmoothMap.fourierChar_apply, sub_apply, smul_apply, SmoothMap.ofReal_apply,
      smul_eq_mul] at hx
    rw [smul_eq_mul, hx]; push_cast; ring
  have hfc : Integrable (fun x ↦ ((f x * SmoothMap.cosChar T n x : ℝ) : ℂ)) haarAddCircle :=
    (integrable_mul_smoothMap hf (SmoothMap.cosChar T n)).ofReal
  have hfs : Integrable
      (fun x ↦ Complex.I * ((f x * SmoothMap.sinChar T n x : ℝ) : ℂ)) haarAddCircle :=
    (integrable_mul_smoothMap hf (SmoothMap.sinChar T n)).ofReal.const_mul Complex.I
  change (∫ x, fourier (-n) x • (f x : ℂ) ∂haarAddCircle) = _
  simp_rw [hpt]; rw [integral_sub hfc hfs, integral_const_mul]
  exact congrArg₂ Sub.sub
    (Complex.ofRealCLM.integral_comp_comm (integrable_mul_smoothMap hf _))
    (congrArg _ (Complex.ofRealCLM.integral_comp_comm (integrable_mul_smoothMap hf _)))

private theorem ae_eq_zero_real_of_forall_integral_smoothMap_eq_zero {f : AddCircle T → ℝ}
    (hf : Integrable f haarAddCircle)
    (h : ∀ φ : SmoothMap T ℝ, ∫ x, f x * φ x ∂haarAddCircle = 0) :
    f =ᵐ[haarAddCircle] 0 := by
  have hfC : Integrable (fun x ↦ (f x : ℂ)) haarAddCircle := hf.ofReal
  have hfour : ∀ n : ℤ, fourierCoeff (fun x ↦ (f x : ℂ)) n = 0 := fun n ↦ by
    rw [fourierCoeff_ofReal_eq_cos_sin_integral hf n, h (SmoothMap.cosChar T n),
      h (SmoothMap.sinChar T n)]; simp
  filter_upwards [hfC.ae_eq_zero_of_forall_fourierCoeff_eq_zero hfour] with x hx
  exact Complex.ofReal_eq_zero.mp hx

/-- An integrable function defines the zero distribution iff it vanishes a.e. -/
theorem ofIntegrable_eq_zero_iff {f : AddCircle T → 𝕜} (hf : Integrable f haarAddCircle) :
    ofIntegrable f hf = 0 ↔ f =ᵐ[haarAddCircle] 0 := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦
    (ofIntegrable_congr_ae hf (integrable_zero _ _ _) hae).trans ofIntegrable_zero⟩
  have hint_smul : ∀ φ : SmoothMap T ℝ, Integrable (fun x ↦ φ x • f x) haarAddCircle := fun φ ↦ by
    have hcomm : (fun x ↦ φ x • f x) = fun x ↦ smoothMapOfRealRCLike 𝕜 φ x * f x :=
      funext fun x ↦ by simp [RCLike.algebraMap_eq_ofReal, RCLike.real_smul_eq_coe_mul]
    rw [hcomm]; exact hf.bdd_mul (smoothMapOfRealRCLike 𝕜 φ).continuous.aestronglyMeasurable
      (Eventually.of_forall (norm_apply_le_smoothSeminorm_zero _))
  have hreal : ∀ φ : SmoothMap T ℝ, ∫ x, φ x • f x ∂haarAddCircle = 0 := fun φ ↦ by
    have hφ := congr_arg (· (smoothMapOfRealRCLike 𝕜 φ)) h0
    simp only [ofIntegrable_apply, Distribution.zero_apply] at hφ
    rw [← hφ]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [smoothMapOfRealRCLike_apply, RCLike.algebraMap_eq_ofReal,
      RCLike.real_smul_eq_coe_mul, mul_comm]
  have hre0 : (fun x ↦ RCLike.re (f x)) =ᵐ[haarAddCircle] 0 :=
    ae_eq_zero_real_of_forall_integral_smoothMap_eq_zero
      ((RCLike.reCLM (K := 𝕜)).integrable_comp hf) fun φ ↦ by
        have h1 := congr_arg (RCLike.reCLM (K := 𝕜)) (hreal φ)
        rw [map_zero, ← (RCLike.reCLM (K := 𝕜)).integral_comp_comm (hint_smul φ)] at h1
        simpa [mul_comm (φ _)] using h1
  have him0 : (fun x ↦ RCLike.im (f x)) =ᵐ[haarAddCircle] 0 :=
    ae_eq_zero_real_of_forall_integral_smoothMap_eq_zero
      ((RCLike.imCLM (K := 𝕜)).integrable_comp hf) fun φ ↦ by
        have h1 := congr_arg (RCLike.imCLM (K := 𝕜)) (hreal φ)
        rw [map_zero, ← (RCLike.imCLM (K := 𝕜)).integral_comp_comm (hint_smul φ)] at h1
        simpa [mul_comm (φ _)] using h1
  filter_upwards [hre0, him0] with x hxre hxim
  exact RCLike.ext (by simpa using hxre) (by simpa using hxim)

theorem ae_eq_zero_of_ofIntegrable_eq_zero {f : AddCircle T → 𝕜}
    (hf : Integrable f haarAddCircle) (h : ofIntegrable f hf = 0) : f =ᵐ[haarAddCircle] 0 :=
  (ofIntegrable_eq_zero_iff hf).mp h

theorem ofIntegrable_eq_iff {f g : AddCircle T → 𝕜} (hf : Integrable f haarAddCircle)
    (hg : Integrable g haarAddCircle) :
    ofIntegrable f hf = ofIntegrable g hg ↔ f =ᵐ[haarAddCircle] g := by
  rw [← sub_eq_zero, ← ofIntegrable_sub, ofIntegrable_eq_zero_iff]
  exact ⟨fun h ↦ by filter_upwards [h] with x hx; exact sub_eq_zero.mp hx,
    fun h ↦ by filter_upwards [h] with x hx; exact sub_eq_zero.mpr hx⟩

/-- Embed a smooth function `ψ : SmoothMap T 𝕜` as a regular periodic distribution $T_\psi$. -/
def ofSmoothMap (ψ : SmoothMap T 𝕜) : Distribution T 𝕜 := ofIntegrable ψ ψ.integrable

theorem ofSmoothMap_def (ψ : SmoothMap T 𝕜) :
    ofSmoothMap ψ = ofIntegrable ψ ψ.integrable := by rfl
@[simp] theorem ofSmoothMap_apply (ψ φ : SmoothMap T 𝕜) :
    ofSmoothMap ψ φ = ∫ x, ψ x * φ x ∂haarAddCircle := by rfl
@[simp] theorem ofSmoothMap_zero : ofSmoothMap (0 : SmoothMap T 𝕜) = 0 := ofIntegrable_zero
theorem ofSmoothMap_add (ψ₁ ψ₂ : SmoothMap T 𝕜) :
    ofSmoothMap (ψ₁ + ψ₂) = ofSmoothMap ψ₁ + ofSmoothMap ψ₂ :=
  ofIntegrable_add ψ₁.integrable ψ₂.integrable
theorem ofSmoothMap_neg (ψ : SmoothMap T 𝕜) : ofSmoothMap (-ψ) = -ofSmoothMap ψ :=
  ofIntegrable_neg ψ.integrable
theorem ofSmoothMap_sub (ψ₁ ψ₂ : SmoothMap T 𝕜) :
    ofSmoothMap (ψ₁ - ψ₂) = ofSmoothMap ψ₁ - ofSmoothMap ψ₂ :=
  ofIntegrable_sub ψ₁.integrable ψ₂.integrable
theorem ofSmoothMap_smul (c : 𝕜) (ψ : SmoothMap T 𝕜) :
    ofSmoothMap (c • ψ) = c • ofSmoothMap ψ := ofIntegrable_smul c ψ.integrable

theorem ofSmoothMap_injective : Function.Injective (ofSmoothMap (T := T) (𝕜 := 𝕜)) := by
  intro ψ₁ ψ₂ h
  have hae := (ofIntegrable_eq_iff ψ₁.integrable ψ₂.integrable).mp h
  exact SmoothMap.ext
    (congr_fun ((ψ₁.continuous.ae_eq_iff_eq haarAddCircle ψ₂.continuous).mp hae))

variable (T) in
/-- The constant periodic distribution $T_c \in \mathcal{D}'(\mathbb{T}_T, \mathbb{K})$ acting by
$\varphi \mapsto c \int_{\mathbb{T}_T} \varphi\,d\mu_T$. -/
def constDistribution (c : 𝕜) : Distribution T 𝕜 := c • ofSmoothMap 1

@[simp] theorem constDistribution_apply (c : 𝕜) (φ : SmoothMap T 𝕜) :
    constDistribution T c φ = c * ∫ x, φ x ∂haarAddCircle := by simp [constDistribution]
theorem constDistribution_eq_ofSmoothMap_const (c : 𝕜) :
    constDistribution T c = ofSmoothMap (SmoothMap.const T c) :=
  Distribution.ext fun _ ↦ by simp [integral_const_mul]
@[simp] theorem constDistribution_zero : constDistribution T (0 : 𝕜) = 0 :=
  zero_smul _ _
theorem constDistribution_add (a b : 𝕜) :
    constDistribution T (a + b) = constDistribution T a + constDistribution T b :=
  add_smul a b _
theorem constDistribution_neg (c : 𝕜) : constDistribution T (-c) = -constDistribution T c :=
  neg_smul c _
theorem constDistribution_sub (a b : 𝕜) :
    constDistribution T (a - b) = constDistribution T a - constDistribution T b :=
  sub_smul a b _
theorem constDistribution_smul (a c : 𝕜) :
    constDistribution T (a * c) = a • constDistribution T c :=
  mul_smul a c _
theorem constDistribution_apply_one (c : 𝕜) :
    constDistribution T c (1 : SmoothMap T 𝕜) = c := by simp
theorem constDistribution_apply_const (c d : 𝕜) :
    constDistribution T c (SmoothMap.const T d) = c * d := by simp
theorem constDistribution_injective : Function.Injective (constDistribution T (𝕜 := 𝕜)) :=
  fun _ _ h ↦ by simpa using congr_arg (· (1 : SmoothMap T 𝕜)) h

variable (T) in
/-- The Dirac mass $\delta_{x_0} \in \mathcal{D}'(\mathbb{T}_T, \mathbb{K})$ at `x₀`, acting by
evaluation $\varphi \mapsto \varphi(x_0)$. -/
def diracDistribution (x₀ : AddCircle T) : Distribution T 𝕜 :=
  Distribution.ofOrderZeroBound
    { toFun := fun φ ↦ φ x₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 zero_le_one fun φ ↦ by simpa using norm_apply_le_smoothSeminorm_zero φ x₀

@[simp] theorem diracDistribution_apply (x₀ : AddCircle T) (φ : SmoothMap T 𝕜) :
    diracDistribution T x₀ φ = φ x₀ := by rfl
theorem norm_diracDistribution_apply_le (x₀ : AddCircle T) (φ : SmoothMap T 𝕜) :
    ‖diracDistribution T x₀ φ‖ ≤ smoothSeminorm T 𝕜 0 φ :=
  norm_apply_le_smoothSeminorm_zero φ x₀
theorem continuous_diracDistribution : Continuous (diracDistribution T (𝕜 := 𝕜)) :=
  WeakDual.continuous_of_continuous_eval fun φ ↦ φ.continuous

end RegularAndDirac

/-! ### Distributional calculus and smooth multipliers -/

section Calculus
variable {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]

/-- First-order distributional derivative $\partial u \in \mathcal{D}'(\mathbb{T}_T, \mathbb{K})$,
acting by $(\partial u)(\varphi) = -u(\partial \varphi)$. -/
def distribDeriv (u : Distribution T 𝕜) : Distribution T 𝕜 :=
  StrongDual.toWeakDual (-(u.toStrongDual.comp SmoothMap.derivCLM))

theorem distribDeriv_def (u : Distribution T 𝕜) :
    distribDeriv u = StrongDual.toWeakDual (-(u.toStrongDual.comp SmoothMap.derivCLM)) := by rfl
@[simp] theorem distribDeriv_apply (u : Distribution T 𝕜) (φ : SmoothMap T 𝕜) :
    distribDeriv u φ = -u φ.deriv := by simp [distribDeriv]

/-- `k`-th distributional derivative $\partial^k u \in \mathcal{D}'(\mathbb{T}_T, \mathbb{K})$,
acting by $(\partial^k u)(\varphi) = (-1)^k u(\partial^k \varphi)$. -/
def distribIteratedDeriv (k : ℕ) (u : Distribution T 𝕜) : Distribution T 𝕜 :=
  StrongDual.toWeakDual (((-1 : 𝕜) ^ k) • (u.toStrongDual.comp (SmoothMap.iteratedDerivCLM k)))

theorem distribIteratedDeriv_def (k : ℕ) (u : Distribution T 𝕜) :
    distribIteratedDeriv k u = StrongDual.toWeakDual
      (((-1 : 𝕜) ^ k) • (u.toStrongDual.comp (SmoothMap.iteratedDerivCLM k))) := by rfl
@[simp] theorem distribIteratedDeriv_apply (k : ℕ) (u : Distribution T 𝕜) (φ : SmoothMap T 𝕜) :
    distribIteratedDeriv k u φ = (-1 : 𝕜) ^ k * u (φ.iteratedDeriv k) := by
  simp [distribIteratedDeriv]

@[simp] theorem distribIteratedDeriv_zero (u : Distribution T 𝕜) : distribIteratedDeriv 0 u = u :=
  Distribution.ext fun _ ↦ by simp
theorem distribIteratedDeriv_one (u : Distribution T 𝕜) :
    distribIteratedDeriv 1 u = distribDeriv u :=
  Distribution.ext fun _ ↦ by simp [SmoothMap.iteratedDeriv_one]
theorem distribIteratedDeriv_succ (k : ℕ) (u : Distribution T 𝕜) :
    distribIteratedDeriv (k + 1) u = distribDeriv (distribIteratedDeriv k u) :=
  Distribution.ext fun _ ↦ by simp [SmoothMap.iteratedDeriv_succ', pow_succ]
theorem distribIteratedDeriv_succ' (k : ℕ) (u : Distribution T 𝕜) :
    distribIteratedDeriv (k + 1) u = distribIteratedDeriv k (distribDeriv u) :=
  Distribution.ext fun _ ↦ by simp [SmoothMap.iteratedDeriv_succ, pow_succ]
theorem distribIteratedDeriv_add (j k : ℕ) (u : Distribution T 𝕜) :
    distribIteratedDeriv (j + k) u = distribIteratedDeriv j (distribIteratedDeriv k u) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_add, distribIteratedDeriv_succ, ih, distribIteratedDeriv_succ]

@[simp] theorem distribDeriv_zero : distribDeriv (0 : Distribution T 𝕜) = 0 :=
  Distribution.ext fun _ ↦ by simp
theorem distribDeriv_add (u v : Distribution T 𝕜) :
    distribDeriv (u + v) = distribDeriv u + distribDeriv v :=
  Distribution.ext fun _ ↦ by simp; ring
theorem distribDeriv_neg (u : Distribution T 𝕜) : distribDeriv (-u) = -distribDeriv u :=
  Distribution.ext fun _ ↦ by simp
theorem distribDeriv_sub (u v : Distribution T 𝕜) :
    distribDeriv (u - v) = distribDeriv u - distribDeriv v :=
  Distribution.ext fun _ ↦ by simp; ring
theorem distribDeriv_smul (c : 𝕜) (u : Distribution T 𝕜) :
    distribDeriv (c • u) = c • distribDeriv u := Distribution.ext fun _ ↦ by simp

theorem continuous_distribDeriv :
    Continuous (distribDeriv : Distribution T 𝕜 → Distribution T 𝕜) := by
  refine WeakDual.continuous_of_continuous_eval fun φ ↦ ?_
  have h : (fun u : Distribution T 𝕜 ↦ distribDeriv u φ) = fun u ↦ -u φ.deriv :=
    funext fun u ↦ distribDeriv_apply u φ
  rw [h]; exact (WeakDual.eval_continuous φ.deriv).neg

@[simp] theorem distribIteratedDeriv_map_zero (k : ℕ) :
    distribIteratedDeriv k (0 : Distribution T 𝕜) = 0 := Distribution.ext fun _ ↦ by simp
theorem distribIteratedDeriv_map_add (k : ℕ) (u v : Distribution T 𝕜) :
    distribIteratedDeriv k (u + v) = distribIteratedDeriv k u + distribIteratedDeriv k v :=
  Distribution.ext fun _ ↦ by simp [mul_add]
theorem distribIteratedDeriv_map_neg (k : ℕ) (u : Distribution T 𝕜) :
    distribIteratedDeriv k (-u) = -distribIteratedDeriv k u := Distribution.ext fun _ ↦ by simp
theorem distribIteratedDeriv_map_sub (k : ℕ) (u v : Distribution T 𝕜) :
    distribIteratedDeriv k (u - v) = distribIteratedDeriv k u - distribIteratedDeriv k v :=
  Distribution.ext fun _ ↦ by simp [mul_sub]
theorem distribIteratedDeriv_map_smul (k : ℕ) (c : 𝕜) (u : Distribution T 𝕜) :
    distribIteratedDeriv k (c • u) = c • distribIteratedDeriv k u :=
  Distribution.ext fun _ ↦ by simp; ring
theorem distribIteratedDeriv_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → Distribution T 𝕜) :
    distribIteratedDeriv k (∑ i ∈ s, f i) = ∑ i ∈ s, distribIteratedDeriv k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, distribIteratedDeriv_map_add, ih]

theorem continuous_distribIteratedDeriv (k : ℕ) :
    Continuous (distribIteratedDeriv k : Distribution T 𝕜 → Distribution T 𝕜) := by
  refine WeakDual.continuous_of_continuous_eval fun φ ↦ ?_
  have h : (fun u : Distribution T 𝕜 ↦ distribIteratedDeriv k u φ) =
      fun u ↦ (-1 : 𝕜) ^ k * u (φ.iteratedDeriv k) :=
    funext fun u ↦ distribIteratedDeriv_apply k u φ
  rw [h]; exact continuous_const.mul (WeakDual.eval_continuous (φ.iteratedDeriv k))

/-- Multiplication of `u : Distribution T 𝕜` by `ψ : SmoothMap T 𝕜`, acting by
$(\psi u)(\varphi) = u(\psi \varphi)$. -/
def distribMul (ψ : SmoothMap T 𝕜) (u : Distribution T 𝕜) : Distribution T 𝕜 :=
  StrongDual.toWeakDual (u.toStrongDual.comp (SmoothMap.mulLeftCLM ψ))

theorem distribMul_def (ψ : SmoothMap T 𝕜) (u : Distribution T 𝕜) :
    distribMul ψ u =
      StrongDual.toWeakDual (u.toStrongDual.comp (SmoothMap.mulLeftCLM ψ)) := by rfl
@[simp] theorem distribMul_apply (ψ : SmoothMap T 𝕜) (u : Distribution T 𝕜) (φ : SmoothMap T 𝕜) :
    distribMul ψ u φ = u (ψ * φ) := by simp [distribMul]
@[simp] theorem distribMul_one (u : Distribution T 𝕜) : distribMul 1 u = u :=
  Distribution.ext fun _ ↦ by simp
@[simp] theorem distribMul_zero_left (u : Distribution T 𝕜) : distribMul 0 u = 0 :=
  Distribution.ext fun _ ↦ by simp
@[simp] theorem distribMul_zero_right (ψ : SmoothMap T 𝕜) :
    distribMul ψ (0 : Distribution T 𝕜) = 0 := Distribution.ext fun _ ↦ by simp
theorem distribMul_mul (ψ₁ ψ₂ : SmoothMap T 𝕜) (u : Distribution T 𝕜) :
    distribMul (ψ₁ * ψ₂) u = distribMul ψ₁ (distribMul ψ₂ u) :=
  Distribution.ext fun _ ↦ by simp [mul_assoc, mul_left_comm]
theorem distribMul_add_left (ψ₁ ψ₂ : SmoothMap T 𝕜) (u : Distribution T 𝕜) :
    distribMul (ψ₁ + ψ₂) u = distribMul ψ₁ u + distribMul ψ₂ u :=
  Distribution.ext fun _ ↦ by simp [add_mul]
theorem distribMul_add_right (ψ : SmoothMap T 𝕜) (u v : Distribution T 𝕜) :
    distribMul ψ (u + v) = distribMul ψ u + distribMul ψ v := Distribution.ext fun _ ↦ by simp
theorem distribMul_smul_left (c : 𝕜) (ψ : SmoothMap T 𝕜) (u : Distribution T 𝕜) :
    distribMul (c • ψ) u = c • distribMul ψ u := Distribution.ext fun _ ↦ by simp
theorem distribMul_smul_right (ψ : SmoothMap T 𝕜) (c : 𝕜) (u : Distribution T 𝕜) :
    distribMul ψ (c • u) = c • distribMul ψ u := Distribution.ext fun _ ↦ by simp

theorem continuous_distribMul (ψ : SmoothMap T 𝕜) :
    Continuous (distribMul ψ : Distribution T 𝕜 → Distribution T 𝕜) := by
  refine WeakDual.continuous_of_continuous_eval fun φ ↦ ?_
  have h : (fun u : Distribution T 𝕜 ↦ distribMul ψ u φ) = fun u ↦ u (ψ * φ) :=
    funext fun u ↦ distribMul_apply ψ u φ
  rw [h]; exact WeakDual.eval_continuous (ψ * φ)

/-- First-order distributional Leibniz rule:
$\partial(\psi u) = (\partial\psi)u + \psi(\partial u)$. -/
theorem distribDeriv_distribMul (ψ : SmoothMap T 𝕜) (u : Distribution T 𝕜) :
    distribDeriv (distribMul ψ u) = distribMul ψ.deriv u + distribMul ψ (distribDeriv u) :=
  Distribution.ext fun φ ↦ by
    have hprod : ψ * φ.deriv = (ψ * φ).deriv - ψ.deriv * φ :=
      eq_sub_of_add_eq' (SmoothMap.deriv_mul ψ φ).symm
    simp only [distribDeriv_apply, distribMul_apply, Distribution.add_apply, hprod, map_sub]; ring

/-- Iterated distributional Leibniz rule:
$\partial^k(\psi u) = \sum_{j=0}^k \binom{k}{j} (\partial^{k-j}\psi)(\partial^j u)$. -/
theorem distribIteratedDeriv_distribMul (k : ℕ) (ψ : SmoothMap T 𝕜) (u : Distribution T 𝕜) :
    distribIteratedDeriv k (distribMul ψ u) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : 𝕜) • distribMul (ψ.iteratedDeriv (k - j)) (distribIteratedDeriv j u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [distribIteratedDeriv_succ, ih, ← distribIteratedDeriv_one, distribIteratedDeriv_sum]
    simp_rw [distribIteratedDeriv_one, distribDeriv_smul, distribDeriv_distribMul,
      ← SmoothMap.iteratedDeriv_succ, ← distribIteratedDeriv_succ, smul_add,
      Finset.sum_add_distrib]
    have hleft : ∑ j ∈ Finset.range (k + 1),
          (k.choose j : 𝕜) •
            distribMul (ψ.iteratedDeriv (k - j + 1)) (distribIteratedDeriv j u) =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : 𝕜) •
            distribMul (ψ.iteratedDeriv (k + 1 - j)) (distribIteratedDeriv j u) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Nat.sub_add_comm (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [hleft, Finset.sum_range_succ' _ k, Finset.sum_range_succ _ k,
      Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ' _ k]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_zero,
      Nat.sub_self, SmoothMap.iteratedDeriv_zero]
    have hmid : ∑ i ∈ Finset.range k,
          (k.choose (i + 1) : 𝕜) •
            distribMul (ψ.iteratedDeriv (k + 1 - (i + 1))) (distribIteratedDeriv (i + 1) u) +
        ∑ i ∈ Finset.range k,
          (k.choose i : 𝕜) •
            distribMul (ψ.iteratedDeriv (k - i)) (distribIteratedDeriv (i + 1) u) =
        ∑ i ∈ Finset.range k,
          ((k + 1).choose (i + 1) : 𝕜) •
            distribMul (ψ.iteratedDeriv (k + 1 - (i + 1))) (distribIteratedDeriv (i + 1) u) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, ← add_smul, ← Nat.cast_add, add_comm (k.choose _),
        ← Nat.choose_succ_succ k j]
    rw [← hmid]; abel

theorem distribMul_ofIntegrable (ψ : SmoothMap T 𝕜) {f : AddCircle T → 𝕜}
    (hf : Integrable f haarAddCircle) :
    distribMul ψ (ofIntegrable f hf) = ofIntegrable (fun x ↦ ψ x * f x)
      (hf.bdd_mul ψ.continuous.aestronglyMeasurable
        (Eventually.of_forall (norm_apply_le_smoothSeminorm_zero ψ))) :=
  Distribution.ext fun _ ↦ by
    simp only [distribMul_apply, ofIntegrable_apply, SmoothMap.mul_apply]; congr 1; ext x; ring

theorem distribMul_ofSmoothMap (ψ η : SmoothMap T 𝕜) :
    distribMul ψ (ofSmoothMap η) = ofSmoothMap (ψ * η) := distribMul_ofIntegrable ψ η.integrable

theorem distribDeriv_ofSmoothMap (ψ : SmoothMap T 𝕜) :
    distribDeriv (ofSmoothMap ψ) = ofSmoothMap ψ.deriv :=
  Distribution.ext fun _ ↦ by simp [ofSmoothMap_apply, integral_deriv_mul_eq_neg]

theorem distribIteratedDeriv_ofSmoothMap (k : ℕ) (ψ : SmoothMap T 𝕜) :
    distribIteratedDeriv k (ofSmoothMap ψ) = ofSmoothMap (ψ.iteratedDeriv k) :=
  Distribution.ext fun _ ↦ by
    rw [distribIteratedDeriv_apply, ofSmoothMap_apply, ofSmoothMap_apply,
      integral_iteratedDeriv_mul]

@[simp] theorem distribDeriv_constDistribution (c : 𝕜) :
    distribDeriv (constDistribution T c) = 0 :=
  Distribution.ext fun _ ↦ by simp [integral_deriv_eq_zero]

theorem distribIteratedDeriv_constDistribution {k : ℕ} (hk : k ≠ 0) (c : 𝕜) :
    distribIteratedDeriv k (constDistribution T c) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [distribIteratedDeriv_succ', distribDeriv_constDistribution, distribIteratedDeriv_map_zero]

end Calculus

/-! ### Complexification and distributional Fourier coefficients -/

section FourierCoefficients
variable {T : ℝ} [hT : Fact (0 < T)]

namespace Distribution

/-- Complexification $u_{\mathbb{C}} \in \mathcal{D}'(\mathbb{T}_T, \mathbb{C})$ of a real
periodic distribution `u : Distribution T ℝ`, acting by
$u_{\mathbb{C}}(\varphi) = u(\mathrm{Re}\,\varphi) + i\,u(\mathrm{Im}\,\varphi)$. -/
def complexify (u : Distribution T ℝ) : Distribution T ℂ :=
  let hbound := exists_seminorm_bound u
  let L : SmoothMap T ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ (u φ.re : ℂ) + Complex.I * (u φ.im : ℂ)
      map_add' := fun φ ψ ↦ by
        have hre : (φ + ψ).re = φ.re + ψ.re := SmoothMap.ext fun _ ↦ by simp
        have him : (φ + ψ).im = φ.im + ψ.im := SmoothMap.ext fun _ ↦ by simp
        rw [hre, him, map_add, map_add]; push_cast; ring
      map_smul' := fun z φ ↦ by
        have hre : (z • φ).re = z.re • φ.re - z.im • φ.im :=
          SmoothMap.ext fun _ ↦ by simp [Complex.mul_re]
        have him : (z • φ).im = z.re • φ.im + z.im • φ.re :=
          SmoothMap.ext fun _ ↦ by simp [Complex.mul_im]
        simp only [RingHom.id_apply, hre, him, map_sub, map_add, map_smul, smul_eq_mul]
        apply Complex.ext <;> simp }
  StrongDual.toWeakDual ⟨L, by
    obtain ⟨N, C, hC, hu⟩ := hbound
    refine (continuous_linearMap_iff_exists_seminorm_bound L).mpr
      ⟨N, 2 * C, mul_nonneg zero_le_two hC, fun φ ↦ ?_⟩
    have hre : ‖(u φ.re : ℂ)‖ ≤ C * (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ smoothSeminorm T ℂ k φ) := by
      rw [Complex.norm_real]
      exact (hu φ.re).trans (mul_le_mul_of_nonneg_left
        (Finset.sup'_le _ _ fun k hk ↦ (smoothSeminorm_re_le k φ).trans
          (Finset.le_sup' (fun j ↦ smoothSeminorm T ℂ j φ) hk)) hC)
    have him : ‖Complex.I * (u φ.im : ℂ)‖ ≤
        C * (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ smoothSeminorm T ℂ k φ) := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact (hu φ.im).trans (mul_le_mul_of_nonneg_left
        (Finset.sup'_le _ _ fun k hk ↦ (smoothSeminorm_im_le k φ).trans
          (Finset.le_sup' (fun j ↦ smoothSeminorm T ℂ j φ) hk)) hC)
    exact (norm_add_le _ _).trans (by linarith)⟩

@[simp] theorem complexify_apply (u : Distribution T ℝ) (φ : SmoothMap T ℂ) :
    u.complexify φ = (u φ.re : ℂ) + Complex.I * (u φ.im : ℂ) := by rfl
theorem complexify_ofReal (u : Distribution T ℝ) (φ : SmoothMap T ℝ) :
    u.complexify φ.ofReal = (u φ : ℂ) := by simp
@[simp] theorem complexify_zero : (0 : Distribution T ℝ).complexify = 0 := ext fun _ ↦ by simp
theorem complexify_add (u v : Distribution T ℝ) :
    (u + v).complexify = u.complexify + v.complexify := ext fun _ ↦ by simp; ring
theorem complexify_neg (u : Distribution T ℝ) : (-u).complexify = -u.complexify :=
  ext fun _ ↦ by simp; ring
theorem complexify_sub (u v : Distribution T ℝ) :
    (u - v).complexify = u.complexify - v.complexify := ext fun _ ↦ by simp; ring
theorem complexify_smul (c : ℝ) (u : Distribution T ℝ) :
    (c • u).complexify = (c : ℂ) • u.complexify := ext fun _ ↦ by
  rw [complexify_apply, Distribution.smul_apply, Distribution.smul_apply,
    Distribution.smul_apply, complexify_apply]; push_cast; ring

theorem continuous_complexify : Continuous (complexify : Distribution T ℝ → Distribution T ℂ) :=
  WeakDual.continuous_of_continuous_eval fun φ ↦
    (Complex.continuous_ofReal.comp (WeakDual.eval_continuous φ.re)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (WeakDual.eval_continuous φ.im)))

theorem complexify_distribDeriv (u : Distribution T ℝ) :
    (distribDeriv u).complexify = distribDeriv u.complexify := ext fun φ ↦ by
  have hre : φ.deriv.re = φ.re.deriv := by
    simpa [SmoothMap.iteratedDeriv_one] using (SmoothMap.iteratedDeriv_re 1 φ).symm
  have him : φ.deriv.im = φ.im.deriv := by
    simpa [SmoothMap.iteratedDeriv_one] using (SmoothMap.iteratedDeriv_im 1 φ).symm
  simp only [complexify_apply, distribDeriv_apply, hre, him]; push_cast; ring

theorem complexify_distribIteratedDeriv (k : ℕ) (u : Distribution T ℝ) :
    (distribIteratedDeriv k u).complexify = distribIteratedDeriv k u.complexify := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [distribIteratedDeriv_succ, complexify_distribDeriv, ih, distribIteratedDeriv_succ]

end Distribution

/-- The `n`-th Fourier coefficient $\widehat{u}(n) = u(e_{-n})$ of `u : Distribution T ℂ`. -/
def distribFourierCoeffℂ (u : Distribution T ℂ) (n : ℤ) : ℂ := u (SmoothMap.fourierChar T (-n))

theorem distribFourierCoeffℂ_def (u : Distribution T ℂ) (n : ℤ) :
    distribFourierCoeffℂ u n = u (SmoothMap.fourierChar T (-n)) := by rfl

/-- The `n`-th Fourier coefficient $\widehat{u}(n) = u(c_n) - i\,u(s_n)$ of
`u : Distribution T ℝ`. -/
def distribFourierCoeff (u : Distribution T ℝ) (n : ℤ) : ℂ :=
  (u (SmoothMap.cosChar T n) : ℂ) - Complex.I * (u (SmoothMap.sinChar T n) : ℂ)

theorem distribFourierCoeff_def (u : Distribution T ℝ) (n : ℤ) :
    distribFourierCoeff u n =
      (u (SmoothMap.cosChar T n) : ℂ) - Complex.I * (u (SmoothMap.sinChar T n) : ℂ) := by rfl

theorem distribFourierCoeff_eq_complexify (u : Distribution T ℝ) (n : ℤ) :
    distribFourierCoeff u n = distribFourierCoeffℂ u.complexify n := by
  rw [distribFourierCoeffℂ_def, ← SmoothMap.ofReal_cosChar_sub_I_sinChar T n, map_sub, map_smul,
    Distribution.complexify_ofReal, Distribution.complexify_ofReal, smul_eq_mul,
    distribFourierCoeff_def]

@[simp] theorem distribFourierCoeffℂ_zero_dist (n : ℤ) :
    distribFourierCoeffℂ (0 : Distribution T ℂ) n = 0 := by rfl
theorem distribFourierCoeffℂ_add (u v : Distribution T ℂ) (n : ℤ) :
    distribFourierCoeffℂ (u + v) n = distribFourierCoeffℂ u n + distribFourierCoeffℂ v n := by rfl
theorem distribFourierCoeffℂ_neg (u : Distribution T ℂ) (n : ℤ) :
    distribFourierCoeffℂ (-u) n = -distribFourierCoeffℂ u n := by rfl
theorem distribFourierCoeffℂ_sub (u v : Distribution T ℂ) (n : ℤ) :
    distribFourierCoeffℂ (u - v) n = distribFourierCoeffℂ u n - distribFourierCoeffℂ v n := by rfl
theorem distribFourierCoeffℂ_smul (c : ℂ) (u : Distribution T ℂ) (n : ℤ) :
    distribFourierCoeffℂ (c • u) n = c * distribFourierCoeffℂ u n := by rfl

@[simp] theorem distribFourierCoeff_zero_dist (n : ℤ) :
    distribFourierCoeff (0 : Distribution T ℝ) n = 0 := by
  simp [distribFourierCoeff_eq_complexify]
theorem distribFourierCoeff_add (u v : Distribution T ℝ) (n : ℤ) :
    distribFourierCoeff (u + v) n = distribFourierCoeff u n + distribFourierCoeff v n := by
  rw [distribFourierCoeff_eq_complexify, Distribution.complexify_add, distribFourierCoeffℂ_add,
    ← distribFourierCoeff_eq_complexify, ← distribFourierCoeff_eq_complexify]
theorem distribFourierCoeff_neg_dist (u : Distribution T ℝ) (n : ℤ) :
    distribFourierCoeff (-u) n = -distribFourierCoeff u n := by
  rw [distribFourierCoeff_eq_complexify, Distribution.complexify_neg, distribFourierCoeffℂ_neg,
    ← distribFourierCoeff_eq_complexify]
theorem distribFourierCoeff_sub (u v : Distribution T ℝ) (n : ℤ) :
    distribFourierCoeff (u - v) n = distribFourierCoeff u n - distribFourierCoeff v n := by
  rw [distribFourierCoeff_eq_complexify, Distribution.complexify_sub, distribFourierCoeffℂ_sub,
    ← distribFourierCoeff_eq_complexify, ← distribFourierCoeff_eq_complexify]
theorem distribFourierCoeff_smul (c : ℝ) (u : Distribution T ℝ) (n : ℤ) :
    distribFourierCoeff (c • u) n = (c : ℂ) * distribFourierCoeff u n := by
  rw [distribFourierCoeff_eq_complexify, Distribution.complexify_smul, distribFourierCoeffℂ_smul,
    ← distribFourierCoeff_eq_complexify]

theorem distribFourierCoeffℂ_zero_mode (u : Distribution T ℂ) :
    distribFourierCoeffℂ u 0 = u 1 := by
  rw [distribFourierCoeffℂ_def, neg_zero]; congr 1; ext x; simp
theorem distribFourierCoeff_zero_mode (u : Distribution T ℝ) :
    distribFourierCoeff u 0 = (u 1 : ℂ) := by
  have hc0 : SmoothMap.cosChar T 0 = 1 := SmoothMap.ext_coe fun _ ↦ by simp
  have hs0 : SmoothMap.sinChar T 0 = 0 := SmoothMap.ext_coe fun _ ↦ by simp
  simp [distribFourierCoeff_def, hc0, hs0]
theorem distribFourierCoeff_zero_eq_const (u : Distribution T ℝ) :
    distribFourierCoeff u 0 = (u (SmoothMap.const T 1) : ℂ) := by
  rw [distribFourierCoeff_zero_mode]; congr 2; ext x; simp
@[simp] theorem re_distribFourierCoeff_zero (u : Distribution T ℝ) :
    (distribFourierCoeff u 0).re = u 1 := by rw [distribFourierCoeff_zero_mode, Complex.ofReal_re]
theorem re_distribFourierCoeff_zero_eq_const (u : Distribution T ℝ) :
    (distribFourierCoeff u 0).re = u (SmoothMap.const T 1) := by
  rw [distribFourierCoeff_zero_eq_const, Complex.ofReal_re]
@[simp] theorem im_distribFourierCoeff_zero (u : Distribution T ℝ) :
    (distribFourierCoeff u 0).im = 0 := by rw [distribFourierCoeff_zero_mode, Complex.ofReal_im]
theorem continuous_distribFourierCoeffℂ (n : ℤ) :
    Continuous (fun u : Distribution T ℂ ↦ distribFourierCoeffℂ u n) :=
  WeakDual.eval_continuous (SmoothMap.fourierChar T (-n))
theorem continuous_distribFourierCoeff (n : ℤ) :
    Continuous (fun u : Distribution T ℝ ↦ distribFourierCoeff u n) := by
  simp_rw [distribFourierCoeff_eq_complexify]
  exact (continuous_distribFourierCoeffℂ n).comp Distribution.continuous_complexify

/-- Conjugate symmetry $\widehat{u}(-n) = \overline{\widehat{u}(n)}$ on `Distribution T ℝ`. -/
theorem distribFourierCoeff_neg (u : Distribution T ℝ) (n : ℤ) :
    distribFourierCoeff u (-n) = starRingEnd ℂ (distribFourierCoeff u n) := by
  have hc : SmoothMap.cosChar T (-n) = SmoothMap.cosChar T n := SmoothMap.ext_coe fun x ↦ by
    simp only [SmoothMap.cosChar_coe, Int.cast_neg]
    rw [show 2 * Real.pi * -(n : ℝ) * x / T = -(2 * Real.pi * n * x / T) by ring, Real.cos_neg]
  have hs : SmoothMap.sinChar T (-n) = -SmoothMap.sinChar T n := SmoothMap.ext_coe fun x ↦ by
    simp only [SmoothMap.sinChar_coe, neg_apply, Int.cast_neg]
    rw [show 2 * Real.pi * -(n : ℝ) * x / T = -(2 * Real.pi * n * x / T) by ring, Real.sin_neg]
  simp only [distribFourierCoeff_def, hc, hs, map_neg, map_sub, map_mul, Complex.conj_ofReal,
    Complex.conj_I]; push_cast; ring

@[simp] theorem distribFourierCoeffℂ_distribDeriv (u : Distribution T ℂ) (n : ℤ) :
    distribFourierCoeffℂ (distribDeriv u) n =
      (2 * Real.pi * Complex.I * n / T) * distribFourierCoeffℂ u n := by
  rw [distribFourierCoeffℂ_def, distribDeriv_apply, SmoothMap.deriv_fourierChar, map_smul,
    smul_eq_mul, ← distribFourierCoeffℂ_def]; push_cast; ring
@[simp] theorem distribFourierCoeffℂ_distribIteratedDeriv (k : ℕ) (u : Distribution T ℂ) (n : ℤ) :
    distribFourierCoeffℂ (distribIteratedDeriv k u) n =
      (2 * Real.pi * Complex.I * n / T) ^ k * distribFourierCoeffℂ u n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [distribIteratedDeriv_succ, distribFourierCoeffℂ_distribDeriv, ih, pow_succ']; ring
@[simp] theorem distribFourierCoeff_distribDeriv (u : Distribution T ℝ) (n : ℤ) :
    distribFourierCoeff (distribDeriv u) n =
      (2 * Real.pi * Complex.I * n / T) * distribFourierCoeff u n := by
  rw [distribFourierCoeff_eq_complexify, Distribution.complexify_distribDeriv,
    distribFourierCoeffℂ_distribDeriv, ← distribFourierCoeff_eq_complexify]
@[simp] theorem distribFourierCoeff_distribIteratedDeriv (k : ℕ) (u : Distribution T ℝ) (n : ℤ) :
    distribFourierCoeff (distribIteratedDeriv k u) n =
      (2 * Real.pi * Complex.I * n / T) ^ k * distribFourierCoeff u n := by
  rw [distribFourierCoeff_eq_complexify, Distribution.complexify_distribIteratedDeriv,
    distribFourierCoeffℂ_distribIteratedDeriv, ← distribFourierCoeff_eq_complexify]

@[simp] theorem distribFourierCoeffℂ_ofIntegrable {f : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (n : ℤ) :
    distribFourierCoeffℂ (ofIntegrable f hf) n = fourierCoeff f n := by
  simp only [distribFourierCoeffℂ_def, ofIntegrable_apply, SmoothMap.fourierChar_apply,
    fourierCoeff, smul_eq_mul, mul_comm (f _)]
@[simp] theorem distribFourierCoeff_ofIntegrable {f : AddCircle T → ℝ}
    (hf : Integrable f haarAddCircle) (n : ℤ) :
    distribFourierCoeff (ofIntegrable f hf) n = fourierCoeff (fun x ↦ (f x : ℂ)) n := by
  rw [distribFourierCoeff_def, ofIntegrable_apply, ofIntegrable_apply,
    fourierCoeff_ofReal_eq_cos_sin_integral hf n]
@[simp] theorem distribFourierCoeffℂ_ofSmoothMap (ψ : SmoothMap T ℂ) (n : ℤ) :
    distribFourierCoeffℂ (ofSmoothMap ψ) n = fourierCoeff (⇑ψ) n :=
  distribFourierCoeffℂ_ofIntegrable ψ.integrable n
@[simp] theorem distribFourierCoeff_ofSmoothMap (ψ : SmoothMap T ℝ) (n : ℤ) :
    distribFourierCoeff (ofSmoothMap ψ) n = fourierCoeff (fun x ↦ (ψ x : ℂ)) n :=
  distribFourierCoeff_ofIntegrable ψ.integrable n

@[simp] theorem distribFourierCoeffℂ_constDistribution (c : ℂ) (n : ℤ) :
    distribFourierCoeffℂ (constDistribution T c) n = if n = 0 then c else 0 := by
  rw [constDistribution_eq_ofSmoothMap_const, distribFourierCoeffℂ_ofSmoothMap]
  by_cases hn : n = 0
  · subst hn; simp [fourierCoeff]
  · simp only [hn, ↓reduceIte, fourierCoeff, SmoothMap.const_apply]
    have h1 : (fun t : AddCircle T ↦ fourier (-n) t • c) =
        fun t : AddCircle T ↦ c * (fourier 0 t • fourier (-n) t) := by
      ext t; simp [smul_eq_mul, mul_comm]
    rw [h1, integral_const_mul]
    have h0 := congr_fun (fourierCoeff_fourier (T := T) (-n)) 0
    simp only [fourierCoeff, neg_zero] at h0
    rw [h0, Pi.single_eq_of_ne (neg_ne_zero.mpr hn).symm, mul_zero]
@[simp] theorem distribFourierCoeff_constDistribution (c : ℝ) (n : ℤ) :
    distribFourierCoeff (constDistribution T c) n = if n = 0 then (c : ℂ) else 0 := by
  rw [constDistribution_eq_ofSmoothMap_const, distribFourierCoeff_ofSmoothMap]
  have hfun : (fun x : AddCircle T ↦ ((SmoothMap.const T c) x : ℂ)) =
      ⇑(SmoothMap.const T (c : ℂ)) := funext fun _ ↦ by simp
  rw [hfun, ← distribFourierCoeffℂ_ofSmoothMap, ← constDistribution_eq_ofSmoothMap_const,
    distribFourierCoeffℂ_constDistribution]
@[simp] theorem distribFourierCoeffℂ_diracDistribution (x₀ : AddCircle T) (n : ℤ) :
    distribFourierCoeffℂ (diracDistribution T x₀) n = fourier (-n) x₀ := by
  simp [distribFourierCoeffℂ_def]
@[simp] theorem distribFourierCoeff_diracDistribution (x₀ : AddCircle T) (n : ℤ) :
    distribFourierCoeff (diracDistribution T x₀) n = fourier (-n) x₀ := by
  simpa [distribFourierCoeff_def, smul_eq_mul] using
    congr_arg (· x₀) (SmoothMap.ofReal_cosChar_sub_I_sinChar T n)

end FourierCoefficients

/-! ### Schwartz–Fourier bijection and distributional constancy -/

section SchwartzFourier

/-- A two-sided sequence `c : ℤ → ℂ` is polynomially bounded if `‖c n‖ ≤ C * (1 + |n|) ^ N`. -/
def IsPolyBoundedSeq (c : ℤ → ℂ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n : ℤ, ‖c n‖ ≤ C * (1 + |(n : ℝ)|) ^ N
theorem isPolyBoundedSeq_def (c : ℤ → ℂ) :
    IsPolyBoundedSeq c = ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n : ℤ, ‖c n‖ ≤ C * (1 + |(n : ℝ)|) ^ N := by
  rfl
@[simp] theorem isPolyBoundedSeq_iff (c : ℤ → ℂ) :
    IsPolyBoundedSeq c ↔ ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n : ℤ, ‖c n‖ ≤ C * (1 + |(n : ℝ)|) ^ N :=
  Iff.rfl

/-- A two-sided sequence `c : ℤ → ℂ` is Hermitian-symmetric and polynomially bounded if
`c (-n) = conj (c n)` for all `n : ℤ` and `IsPolyBoundedSeq c`. -/
def IsRealPolyBoundedSeq (c : ℤ → ℂ) : Prop :=
  (∀ n : ℤ, c (-n) = starRingEnd ℂ (c n)) ∧ IsPolyBoundedSeq c
theorem isRealPolyBoundedSeq_def (c : ℤ → ℂ) :
    IsRealPolyBoundedSeq c = ((∀ n : ℤ, c (-n) = starRingEnd ℂ (c n)) ∧ IsPolyBoundedSeq c) := by
  rfl
@[simp] theorem isRealPolyBoundedSeq_iff (c : ℤ → ℂ) :
    IsRealPolyBoundedSeq c ↔ (∀ n : ℤ, c (-n) = starRingEnd ℂ (c n)) ∧ IsPolyBoundedSeq c :=
  Iff.rfl

theorem IsPolyBoundedSeq.zero : IsPolyBoundedSeq 0 := ⟨0, 0, le_rfl, fun _ ↦ by simp⟩
theorem IsPolyBoundedSeq.add {a b : ℤ → ℂ} (ha : IsPolyBoundedSeq a)
    (hb : IsPolyBoundedSeq b) : IsPolyBoundedSeq (a + b) := by
  obtain ⟨C₁, N₁, hC₁, ha⟩ := ha; obtain ⟨C₂, N₂, hC₂, hb⟩ := hb
  refine ⟨C₁ + C₂, max N₁ N₂, add_nonneg hC₁ hC₂, fun n ↦ ?_⟩
  have h1 : 1 ≤ 1 + |(n : ℝ)| := le_add_of_nonneg_right (abs_nonneg _)
  calc
    ‖(a + b) n‖ ≤ C₁ * (1 + |(n : ℝ)|) ^ N₁ + C₂ * (1 + |(n : ℝ)|) ^ N₂ :=
          (norm_add_le _ _).trans (add_le_add (ha n) (hb n))
    _ ≤ C₁ * (1 + |(n : ℝ)|) ^ max N₁ N₂ + C₂ * (1 + |(n : ℝ)|) ^ max N₁ N₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hC₁)
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hC₂)
    _ = (C₁ + C₂) * (1 + |(n : ℝ)|) ^ max N₁ N₂ := (add_mul _ _ _).symm
theorem IsPolyBoundedSeq.smul (z : ℂ) {a : ℤ → ℂ} (ha : IsPolyBoundedSeq a) :
    IsPolyBoundedSeq (z • a) := by
  obtain ⟨C, N, hC, ha⟩ := ha
  refine ⟨‖z‖ * C, N, mul_nonneg (norm_nonneg z) hC, fun n ↦ ?_⟩
  rw [Pi.smul_apply, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (ha n) (norm_nonneg z)

/-- The `ℂ`-submodule of polynomially bounded two-sided complex sequences. -/
def polyBoundedSeqSubmodule : Submodule ℂ (ℤ → ℂ) where
  carrier := {c | IsPolyBoundedSeq c}
  zero_mem' := IsPolyBoundedSeq.zero
  add_mem' ha hb := ha.add hb
  smul_mem' z _ ha := ha.smul z

@[simp] theorem mem_polyBoundedSeqSubmodule {c : ℤ → ℂ} :
    c ∈ polyBoundedSeqSubmodule ↔ IsPolyBoundedSeq c := by rfl

theorem IsRealPolyBoundedSeq.zero : IsRealPolyBoundedSeq 0 := ⟨fun _ ↦ by simp, .zero⟩
theorem IsRealPolyBoundedSeq.add {a b : ℤ → ℂ} (ha : IsRealPolyBoundedSeq a)
    (hb : IsRealPolyBoundedSeq b) : IsRealPolyBoundedSeq (a + b) := by
  rw [isRealPolyBoundedSeq_iff] at ha hb ⊢
  exact ⟨fun n ↦ by simp [ha.1 n, hb.1 n], ha.2.add hb.2⟩
theorem IsRealPolyBoundedSeq.smul (r : ℝ) {a : ℤ → ℂ} (ha : IsRealPolyBoundedSeq a) :
    IsRealPolyBoundedSeq (r • a) := by
  rw [isRealPolyBoundedSeq_iff] at ha ⊢
  exact ⟨fun n ↦ by simp [Complex.real_smul, ha.1 n], ha.2.smul (r : ℂ)⟩

/-- The `ℝ`-submodule of Hermitian-symmetric polynomially bounded two-sided sequences. -/
def realPolyBoundedSeqSubmodule : Submodule ℝ (ℤ → ℂ) where
  carrier := {c | IsRealPolyBoundedSeq c}
  zero_mem' := IsRealPolyBoundedSeq.zero
  add_mem' ha hb := ha.add hb
  smul_mem' r _ ha := ha.smul r

@[simp] theorem mem_realPolyBoundedSeqSubmodule {c : ℤ → ℂ} :
    c ∈ realPolyBoundedSeqSubmodule ↔ IsRealPolyBoundedSeq c := by rfl

section WithPeriod
variable {T : ℝ} [hT : Fact (0 < T)]

private theorem char_pow_le_poly_growth (N : ℕ) {k : ℕ} (hk : k ≤ N) (n : ℤ) :
    (2 * Real.pi * |(n : ℝ)| / T) ^ k ≤ max 1 (2 * Real.pi / T) ^ N * (1 + |(n : ℝ)|) ^ N := by
  have hbase : 1 ≤ max 1 (2 * Real.pi / T) * (1 + |(n : ℝ)|) :=
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_add_of_nonneg_right (abs_nonneg _))
  have hstep : 2 * Real.pi * |(n : ℝ)| / T ≤ max 1 (2 * Real.pi / T) * (1 + |(n : ℝ)|) := by
    rw [show 2 * Real.pi * |(n : ℝ)| / T = (2 * Real.pi / T) * |(n : ℝ)| by ring]
    exact mul_le_mul (le_max_right _ _) (by linarith) (abs_nonneg _)
      (le_trans zero_le_one (le_max_left _ _))
  calc
    (2 * Real.pi * |(n : ℝ)| / T) ^ k ≤ (max 1 (2 * Real.pi / T) * (1 + |(n : ℝ)|)) ^ k :=
          pow_le_pow_left₀ (by have := hT.out; positivity) hstep k
    _ ≤ (max 1 (2 * Real.pi / T) * (1 + |(n : ℝ)|)) ^ N := pow_le_pow_right₀ hbase hk
    _ = max 1 (2 * Real.pi / T) ^ N * (1 + |(n : ℝ)|) ^ N := mul_pow _ _ N

theorem norm_distribFourierCoeffℂ_le_of_seminorm_bound (u : Distribution T ℂ) {N : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hu : ∀ φ : SmoothMap T ℂ, ‖u φ‖ ≤
      C * (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ smoothSeminorm T ℂ k φ)) (n : ℤ) :
    ‖distribFourierCoeffℂ u n‖ ≤ C * max 1 (2 * Real.pi / T) ^ N * (1 + |(n : ℝ)|) ^ N := by
  rw [distribFourierCoeffℂ_def, mul_assoc]
  refine (hu (SmoothMap.fourierChar T (-n))).trans (mul_le_mul_of_nonneg_left ?_ hC)
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  rw [smoothSeminorm_fourierChar, Int.cast_neg, abs_neg]
  exact char_pow_le_poly_growth N (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) n

theorem norm_distribFourierCoeff_le_of_seminorm_bound (u : Distribution T ℝ) {N : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hu : ∀ φ : SmoothMap T ℝ, ‖u φ‖ ≤
      C * (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ smoothSeminorm T ℝ k φ)) (n : ℤ) :
    ‖distribFourierCoeff u n‖ ≤ 2 * C * max 1 (2 * Real.pi / T) ^ N * (1 + |(n : ℝ)|) ^ N := by
  rw [distribFourierCoeff_def]
  have hc : ‖(u (SmoothMap.cosChar T n) : ℂ)‖ ≤
      C * (max 1 (2 * Real.pi / T) ^ N * (1 + |(n : ℝ)|) ^ N) := by
    rw [Complex.norm_real]
    refine (hu (SmoothMap.cosChar T n)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact Finset.sup'_le _ _ fun k hk ↦ (smoothSeminorm_cosChar_le k n).trans
      (char_pow_le_poly_growth N (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) n)
  have hs : ‖Complex.I * (u (SmoothMap.sinChar T n) : ℂ)‖ ≤
      C * (max 1 (2 * Real.pi / T) ^ N * (1 + |(n : ℝ)|) ^ N) := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    refine (hu (SmoothMap.sinChar T n)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact Finset.sup'_le _ _ fun k hk ↦ (smoothSeminorm_sinChar_le k n).trans
      (char_pow_le_poly_growth N (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) n)
  exact (norm_sub_le _ _).trans (by linarith)

theorem isPolyBoundedSeq_distribFourierCoeffℂ (u : Distribution T ℂ) :
    IsPolyBoundedSeq (distribFourierCoeffℂ u) := by
  obtain ⟨N, C, hC, hu⟩ := Distribution.exists_seminorm_bound u
  exact ⟨C * max 1 (2 * Real.pi / T) ^ N, N,
    mul_nonneg hC (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) N),
    norm_distribFourierCoeffℂ_le_of_seminorm_bound u hC hu⟩

theorem isRealPolyBoundedSeq_distribFourierCoeff (u : Distribution T ℝ) :
    IsRealPolyBoundedSeq (distribFourierCoeff u) := by
  obtain ⟨N, C, hC, hu⟩ := Distribution.exists_seminorm_bound u
  exact ⟨distribFourierCoeff_neg u, 2 * C * max 1 (2 * Real.pi / T) ^ N, N,
    mul_nonneg (mul_nonneg zero_le_two hC)
      (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) N),
    norm_distribFourierCoeff_le_of_seminorm_bound u hC hu⟩

theorem isPolyBoundedSeq_distribFourierCoeff (u : Distribution T ℝ) :
    IsPolyBoundedSeq (distribFourierCoeff u) := (isRealPolyBoundedSeq_distribFourierCoeff u).2

private theorem summable_and_tsum_le_of_poly_bound {c : ℤ → ℂ} {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (hc : ∀ n : ℤ, ‖c n‖ ≤ C * (1 + |(n : ℝ)|) ^ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ φ : SmoothMap T ℂ,
      Summable (fun n : ℤ ↦ ‖c n‖ * ‖fourierCoeff (⇑φ) (-n)‖) ∧
        (∑' n : ℤ, ‖c n‖ * ‖fourierCoeff (⇑φ) (-n)‖) ≤
          K * (Finset.range (N + 3)).sup' Finset.nonempty_range_add_one
            (fun k ↦ smoothSeminorm T ℂ k φ) := by
  have hsum2 : Summable (fun n : ℤ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr one_lt_two
  let A : ℝ := C * (2 : ℝ) ^ N * (T / (2 * Real.pi)) ^ (N + 2)
  have hA : 0 ≤ A := by have := hT.out; positivity
  refine ⟨C + A * ∑' n : ℤ, 1 / (n : ℝ) ^ 2,
    add_nonneg hC (mul_nonneg hA (tsum_nonneg fun _ ↦ by positivity)), fun φ ↦ ?_⟩
  let S : ℝ := (Finset.range (N + 3)).sup' Finset.nonempty_range_add_one
    (fun k ↦ smoothSeminorm T ℂ k φ)
  have hp0 : smoothSeminorm T ℂ 0 φ ≤ S :=
    Finset.le_sup' (fun k ↦ smoothSeminorm T ℂ k φ) (Finset.mem_range.mpr (by omega))
  have hpN2 : smoothSeminorm T ℂ (N + 2) φ ≤ S :=
    Finset.le_sup' (fun k ↦ smoothSeminorm T ℂ k φ) (Finset.mem_range.mpr (by omega))
  let g : ℤ → ℝ := fun n ↦ (if n = 0 then C * S else 0) + A * S * (1 / (n : ℝ) ^ 2)
  have hg0 : Summable (fun n : ℤ ↦ if n = 0 then C * S else 0) :=
    summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn; simp [hn]
  have hg_sum : Summable g := hg0.add (hsum2.mul_left (A * S))
  have hle : ∀ n : ℤ, ‖c n‖ * ‖fourierCoeff (⇑φ) (-n)‖ ≤ g n := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; rw [show g 0 = C * S by simp [g], neg_zero]
      have hc0 : ‖c 0‖ ≤ C := by simpa using hc 0
      have hf0 : ‖fourierCoeff (⇑φ) 0‖ ≤ smoothSeminorm T ℂ 0 φ := by
        simpa using SmoothMap.pow_mul_norm_fourierCoeff_le 0 φ 0
      exact mul_le_mul hc0 (hf0.trans hp0) (norm_nonneg _) hC
    · rw [show g n = A * S * (1 / (n : ℝ) ^ 2) by simp [g, hn]]
      have h1le : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hnpos : (0 : ℝ) < |(n : ℝ)| := lt_of_lt_of_le zero_lt_one h1le
      have hcn : ‖c n‖ ≤ C * (2 : ℝ) ^ N * |(n : ℝ)| ^ N := calc
        ‖c n‖ ≤ C * (1 + |(n : ℝ)|) ^ N := hc n
        _ ≤ C * (2 * |(n : ℝ)|) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) N) hC
        _ = C * (2 : ℝ) ^ N * |(n : ℝ)| ^ N := by ring
      have hfac : (0 : ℝ) < (2 * Real.pi * |(n : ℝ)| / T) ^ (N + 2) := by
        have := hT.out; positivity
      have hfn : ‖fourierCoeff (⇑φ) (-n)‖ ≤
          (T / (2 * Real.pi)) ^ (N + 2) * S / |(n : ℝ)| ^ (N + 2) := by
        have hdecay := SmoothMap.pow_mul_norm_fourierCoeff_le (N + 2) φ (-n)
        rw [Int.cast_neg, abs_neg] at hdecay
        refine ((le_div_iff₀' hfac).mpr (hdecay.trans hpN2)).trans (le_of_eq ?_)
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have hTne : T ≠ 0 := hT.out.ne'
        rw [div_pow, mul_pow, div_pow]; field_simp [hpi, hTne, hnpos.ne']
      refine (mul_le_mul hcn hfn (norm_nonneg _) (by positivity)).trans_eq ?_
      have hne : |(n : ℝ)| ≠ 0 := hnpos.ne'
      dsimp only [A]; rw [pow_add |(n : ℝ)| N 2, sq_abs]; field_simp [hne]
  have hterm_sum : Summable (fun n : ℤ ↦ ‖c n‖ * ‖fourierCoeff (⇑φ) (-n)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hg_sum
  refine ⟨hterm_sum, (Summable.tsum_le_tsum hle hterm_sum hg_sum).trans (le_of_eq ?_)⟩
  rw [hg0.tsum_add (hsum2.mul_left (A * S)), tsum_ite_eq, tsum_mul_left]; ring

private theorem tendsto_finset_Icc_neg_atTop_local :
    Tendsto (fun K : ℕ ↦ Finset.Icc (-(K : ℤ)) K) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro s
  by_cases hs : s.Nonempty
  · refine ⟨s.sup' hs Int.natAbs, fun K hK k hk ↦ Finset.mem_Icc.mpr ?_⟩
    have hle : (k.natAbs : ℤ) ≤ (K : ℤ) :=
      Int.ofNat_le.mpr ((Finset.le_sup' Int.natAbs hk).trans hK)
    omega
  · exact ⟨0, fun K _ k hk ↦ (hs ⟨k, hk⟩).elim⟩

theorem summable_distribFourierCoeffℂ_mul (u : Distribution T ℂ) (φ : SmoothMap T ℂ) :
    Summable (fun n : ℤ ↦ distribFourierCoeffℂ u n * fourierCoeff (⇑φ) (-n)) := by
  obtain ⟨C, N, hC, hc⟩ := isPolyBoundedSeq_distribFourierCoeffℂ u
  obtain ⟨_, _, hφ⟩ := summable_and_tsum_le_of_poly_bound (T := T) hC hc
  exact .of_norm (by simpa only [norm_mul] using (hφ φ).1)

/-- Convergent Fourier pairing formula on `Distribution T ℂ`:
$u(\varphi) = \sum_{n \in \mathbb{Z}} \widehat{u}(n)\,\widehat{\varphi}(-n)$. -/
theorem distrib_pairing_eq_tsum_fourierCoeffℂ (u : Distribution T ℂ) (φ : SmoothMap T ℂ) :
    u φ = ∑' n : ℤ, distribFourierCoeffℂ u n * fourierCoeff (⇑φ) (-n) := by
  have hu_lim : Tendsto (fun K : ℕ ↦ u (φ.partialSum K)) atTop (𝓝 (u φ)) :=
    ((map_continuous u).tendsto φ).comp (SmoothMap.tendsto_partialSum φ)
  have hsum_lim : Tendsto
      (fun K : ℕ ↦ ∑ n ∈ Finset.Icc (-(K : ℤ)) K,
        distribFourierCoeffℂ u n * fourierCoeff (⇑φ) (-n))
      atTop (𝓝 (∑' n : ℤ, distribFourierCoeffℂ u n * fourierCoeff (⇑φ) (-n))) :=
    (summable_distribFourierCoeffℂ_mul u φ).hasSum.comp tendsto_finset_Icc_neg_atTop_local
  refine tendsto_nhds_unique hu_lim (hsum_lim.congr fun K ↦ ?_)
  rw [SmoothMap.partialSum_def, map_sum]; symm
  refine (Finset.sum_equiv (Equiv.neg ℤ)
    (fun m ↦ by simp only [Finset.mem_Icc, Equiv.neg_apply]; omega) fun m _ ↦ ?_).symm
  simp only [Equiv.neg_apply, map_smul, smul_eq_mul, distribFourierCoeffℂ_def]; ring

theorem summable_distribFourierCoeff_mul_conj (u : Distribution T ℝ) (φ : SmoothMap T ℝ) :
    Summable (fun n : ℤ ↦
      distribFourierCoeff u n * starRingEnd ℂ (fourierCoeff (fun x ↦ (φ x : ℂ)) n)) := by
  have heq : (fun n : ℤ ↦
      distribFourierCoeff u n * starRingEnd ℂ (fourierCoeff (fun x ↦ (φ x : ℂ)) n)) =
      fun n : ℤ ↦ distribFourierCoeffℂ u.complexify n * fourierCoeff (⇑φ.ofReal) (-n) := by
    ext n; rw [distribFourierCoeff_eq_complexify, ← SmoothMap.coe_ofReal φ,
      ← RCLike.star_def, SmoothMap.star_fourierCoeff_ofReal]
  rw [heq]; exact summable_distribFourierCoeffℂ_mul u.complexify φ.ofReal

theorem ofReal_distrib_pairing_eq_tsum_fourierCoeff (u : Distribution T ℝ) (φ : SmoothMap T ℝ) :
    (u φ : ℂ) =
      ∑' n : ℤ, distribFourierCoeff u n * starRingEnd ℂ (fourierCoeff (fun x ↦ (φ x : ℂ)) n) := by
  rw [← u.complexify_ofReal φ, distrib_pairing_eq_tsum_fourierCoeffℂ]; congr 1; ext n
  rw [distribFourierCoeff_eq_complexify, ← SmoothMap.coe_ofReal φ,
    ← RCLike.star_def, SmoothMap.star_fourierCoeff_ofReal]

theorem summable_re_distribFourierCoeff_mul (u : Distribution T ℝ) (φ : SmoothMap T ℝ) :
    Summable (fun n : ℤ ↦
      (distribFourierCoeff u n * starRingEnd ℂ (fourierCoeff (fun x ↦ (φ x : ℂ)) n)).re) :=
  Complex.reCLM.summable (summable_distribFourierCoeff_mul_conj u φ)

/-- Convergent Fourier pairing formula on `Distribution T ℝ`:
$u(\varphi) = \sum_n \mathrm{Re}(\widehat{u}(n)\,\overline{\widehat{\varphi}(n)})$. -/
theorem distrib_pairing_eq_tsum_re_fourierCoeff (u : Distribution T ℝ) (φ : SmoothMap T ℝ) :
    u φ = ∑' n : ℤ,
      (distribFourierCoeff u n * starRingEnd ℂ (fourierCoeff (fun x ↦ (φ x : ℂ)) n)).re := by
  have h := congr_arg Complex.re (ofReal_distrib_pairing_eq_tsum_fourierCoeff u φ)
  rw [Complex.ofReal_re] at h
  have hmap := Complex.reCLM.map_tsum (summable_distribFourierCoeff_mul_conj u φ)
  simp only [Complex.reCLM_apply] at hmap; exact h.trans hmap

theorem distribFourierCoeffℂ_injective : Function.Injective (distribFourierCoeffℂ (T := T)) :=
  fun u v h ↦ Distribution.ext fun φ ↦ by
    rw [distrib_pairing_eq_tsum_fourierCoeffℂ u φ, distrib_pairing_eq_tsum_fourierCoeffℂ v φ, h]

theorem eq_of_forall_distribFourierCoeffℂ_eq {u v : Distribution T ℂ}
    (h : ∀ n : ℤ, distribFourierCoeffℂ u n = distribFourierCoeffℂ v n) : u = v :=
  distribFourierCoeffℂ_injective (funext h)

theorem distribFourierCoeff_injective : Function.Injective (distribFourierCoeff (T := T)) :=
  fun u v h ↦ Distribution.ext fun φ ↦ by
    rw [distrib_pairing_eq_tsum_re_fourierCoeff u φ,
      distrib_pairing_eq_tsum_re_fourierCoeff v φ, h]

theorem eq_of_forall_distribFourierCoeff_eq {u v : Distribution T ℝ}
    (h : ∀ n : ℤ, distribFourierCoeff u n = distribFourierCoeff v n) : u = v :=
  distribFourierCoeff_injective (funext h)

/-- Reconstruct `Distribution T ℂ` from a polynomially bounded sequence `c : ℤ → ℂ`. -/
def ofPolyBoundedSeq (c : ℤ → ℂ) (hc : IsPolyBoundedSeq c) : Distribution T ℂ :=
  let hsum : ∀ φ : SmoothMap T ℂ,
      Summable (fun n : ℤ ↦ c n * fourierCoeff (⇑φ) (-n)) := fun φ ↦ by
    obtain ⟨C, N, hC, hb⟩ := hc
    obtain ⟨_, _, hφ⟩ := summable_and_tsum_le_of_poly_bound (T := T) hC hb
    exact .of_norm (by simpa only [norm_mul] using (hφ φ).1)
  let L : SmoothMap T ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ ∑' n : ℤ, c n * fourierCoeff (⇑φ) (-n)
      map_add' := fun φ ψ ↦ by
        have hadd : ∀ n : ℤ, fourierCoeff (⇑(φ + ψ)) (-n) =
            fourierCoeff (⇑φ) (-n) + fourierCoeff (⇑ψ) (-n) := fun n ↦
          congr_fun (fourierCoeff.add φ.integrable ψ.integrable) (-n)
        simp_rw [hadd, mul_add]; exact (hsum φ).tsum_add (hsum ψ)
      map_smul' := fun z φ ↦ by
        have hsmul : ∀ n : ℤ, fourierCoeff (⇑(z • φ)) (-n) = z * fourierCoeff (⇑φ) (-n) := fun n ↦
          fourierCoeff.const_smul (⇑φ) z (-n)
        simp only [RingHom.id_apply]; simp_rw [hsmul, mul_left_comm (c _) z]
        exact tsum_mul_left }
  StrongDual.toWeakDual ⟨L, by
    obtain ⟨C, N, hC, hb⟩ := hc
    obtain ⟨K, hK, hφ⟩ := summable_and_tsum_le_of_poly_bound (T := T) hC hb
    refine (Distribution.continuous_linearMap_iff_exists_seminorm_bound L).mpr
      ⟨N + 2, K, hK, fun φ ↦ ?_⟩
    refine (norm_tsum_le_tsum_norm (by simpa only [norm_mul] using (hφ φ).1)).trans ?_
    simpa only [norm_mul] using (hφ φ).2⟩

@[simp] theorem ofPolyBoundedSeq_apply (c : ℤ → ℂ) (hc : IsPolyBoundedSeq c)
    (φ : SmoothMap T ℂ) :
    ofPolyBoundedSeq c hc φ = ∑' n : ℤ, c n * fourierCoeff (⇑φ) (-n) := by rfl

@[simp] theorem distribFourierCoeffℂ_ofPolyBoundedSeq (c : ℤ → ℂ) (hc : IsPolyBoundedSeq c)
    (m : ℤ) : distribFourierCoeffℂ (ofPolyBoundedSeq (T := T) c hc) m = c m := by
  rw [distribFourierCoeffℂ_def, ofPolyBoundedSeq_apply]
  have hterm : ∀ n : ℤ, c n * fourierCoeff (⇑(SmoothMap.fourierChar T (-m))) (-n) =
      if n = m then c m else 0 := fun n ↦ by
    rw [SmoothMap.coe_fourierChar, fourierCoeff_fourier]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [hnm]
  simp_rw [hterm, tsum_ite_eq]

@[simp] theorem ofPolyBoundedSeq_distribFourierCoeffℂ (u : Distribution T ℂ) :
    ofPolyBoundedSeq (distribFourierCoeffℂ u) (isPolyBoundedSeq_distribFourierCoeffℂ u) = u :=
  eq_of_forall_distribFourierCoeffℂ_eq fun m ↦
    distribFourierCoeffℂ_ofPolyBoundedSeq (T := T) _ _ m

private def projReDistribution {𝕜 : Type*} [RCLike 𝕜] (u : Distribution T 𝕜) :
    Distribution T ℝ :=
  let hbound := Distribution.exists_seminorm_bound u
  let L : SmoothMap T ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ RCLike.re (u (smoothMapOfRealRCLike 𝕜 φ))
      map_add' := fun φ ψ ↦ by
        have hadd : smoothMapOfRealRCLike 𝕜 (φ + ψ) =
            smoothMapOfRealRCLike 𝕜 φ + smoothMapOfRealRCLike 𝕜 ψ := SmoothMap.ext fun _ ↦ by simp
        rw [hadd, map_add, map_add]
      map_smul' := fun r φ ↦ by
        have hsmul : smoothMapOfRealRCLike 𝕜 (r • φ) = r • smoothMapOfRealRCLike 𝕜 φ :=
          SmoothMap.ext fun _ ↦ by simp [RCLike.algebraMap_eq_ofReal, RCLike.real_smul_ofReal]
        simp only [RingHom.id_apply, hsmul, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul,
          smul_eq_mul, RCLike.re_ofReal_mul] }
  StrongDual.toWeakDual ⟨L, by
    obtain ⟨N, C, hC, hu⟩ := hbound
    refine (Distribution.continuous_linearMap_iff_exists_seminorm_bound L).mpr
      ⟨N, C, hC, fun φ ↦ ?_⟩
    refine (RCLike.norm_re_le_norm _).trans ((hu _).trans (mul_le_mul_of_nonneg_left ?_ hC))
    exact Finset.sup'_le _ _ fun j hj ↦
      (smoothSeminorm_smoothMapOfRealRCLike_le j φ).trans
        (Finset.le_sup' (fun m ↦ smoothSeminorm T ℝ m φ) hj)⟩

@[simp] private theorem projReDistribution_apply {𝕜 : Type*} [RCLike 𝕜]
    (u : Distribution T 𝕜) (φ : SmoothMap T ℝ) :
    projReDistribution u φ = RCLike.re (u (smoothMapOfRealRCLike 𝕜 φ)) := by rfl

/-- Reconstruct `Distribution T ℝ` from a Hermitian-symmetric polynomially bounded sequence. -/
def ofRealPolyBoundedSeq (c : ℤ → ℂ) (hc : IsRealPolyBoundedSeq c) : Distribution T ℝ :=
  projReDistribution (ofPolyBoundedSeq c (isRealPolyBoundedSeq_iff c |>.mp hc).2)

@[simp] theorem ofRealPolyBoundedSeq_apply (c : ℤ → ℂ) (hc : IsRealPolyBoundedSeq c)
    (φ : SmoothMap T ℝ) :
    ofRealPolyBoundedSeq c hc φ =
      ∑' n : ℤ, (c n * starRingEnd ℂ (fourierCoeff (fun x ↦ (φ x : ℂ)) n)).re := by
  obtain ⟨_, C, N, hC, hb⟩ := isRealPolyBoundedSeq_iff c |>.mp hc
  obtain ⟨_, _, hφ⟩ := summable_and_tsum_le_of_poly_bound (T := T) hC hb
  have hofR : smoothMapOfRealRCLike ℂ φ = φ.ofReal := SmoothMap.ext fun _ ↦ by simp
  have hsum : Summable (fun n : ℤ ↦ c n * fourierCoeff (⇑φ.ofReal) (-n)) :=
    .of_norm (by simpa only [norm_mul] using (hφ φ.ofReal).1)
  change Complex.reCLM (ofPolyBoundedSeq c _ (smoothMapOfRealRCLike ℂ φ)) = _
  rw [hofR, ofPolyBoundedSeq_apply, Complex.reCLM.map_tsum hsum]
  congr 1; ext n
  simp only [Complex.reCLM_apply, ← SmoothMap.coe_ofReal φ, ← RCLike.star_def,
    SmoothMap.star_fourierCoeff_ofReal]

theorem complexify_ofRealPolyBoundedSeq (c : ℤ → ℂ) (hc : IsRealPolyBoundedSeq c) :
    (ofRealPolyBoundedSeq (T := T) c hc).complexify =
      ofPolyBoundedSeq (T := T) c (isRealPolyBoundedSeq_iff c |>.mp hc).2 := by
  obtain ⟨hconj, hpoly⟩ := isRealPolyBoundedSeq_iff c |>.mp hc
  have hreal : ∀ φ : SmoothMap T ℝ,
      (ofRealPolyBoundedSeq (T := T) c hc φ : ℂ) =
        ofPolyBoundedSeq (T := T) c hpoly φ.ofReal := fun φ ↦ by
    let a : ℤ → ℂ := fun n ↦ c n * fourierCoeff (⇑φ.ofReal) (-n)
    have ha_conj : ∀ n : ℤ, starRingEnd ℂ (a n) = a (-n) := fun n ↦ by
      dsimp only [a]
      rw [map_mul, ← hconj n, ← RCLike.star_def, SmoothMap.star_fourierCoeff_ofReal, neg_neg]
    have hconj_tsum : starRingEnd ℂ (∑' n : ℤ, a n) = ∑' n : ℤ, a n := by
      change Complex.conjCLE (∑' n : ℤ, a n) = ∑' n : ℤ, a n
      rw [Complex.conjCLE.map_tsum, show (fun n : ℤ ↦ Complex.conjCLE (a n)) = fun n ↦ a (-n) from
        funext ha_conj]; exact (Equiv.neg ℤ).tsum_eq a
    have him0 : (∑' n : ℤ, a n).im = 0 := Complex.conj_eq_iff_im.mp hconj_tsum
    have hofR : smoothMapOfRealRCLike ℂ φ = φ.ofReal := SmoothMap.ext fun _ ↦ by simp
    have hre_eq : ofRealPolyBoundedSeq (T := T) c hc φ = (∑' n : ℤ, a n).re := by
      change RCLike.re (ofPolyBoundedSeq c _ (smoothMapOfRealRCLike ℂ φ)) = _
      rw [hofR, ofPolyBoundedSeq_apply]; rfl
    rw [ofPolyBoundedSeq_apply, hre_eq]
    exact Complex.ext rfl ((Complex.ofReal_im _).trans him0.symm)
  refine Distribution.ext fun ψ ↦ ?_
  conv_rhs => rw [← SmoothMap.ofReal_re_add_I_im ψ]
  rw [map_add, map_smul, smul_eq_mul, ← hreal ψ.re, ← hreal ψ.im, Distribution.complexify_apply]

@[simp] theorem distribFourierCoeff_ofRealPolyBoundedSeq (c : ℤ → ℂ) (hc : IsRealPolyBoundedSeq c)
    (m : ℤ) : distribFourierCoeff (ofRealPolyBoundedSeq (T := T) c hc) m = c m := by
  rw [distribFourierCoeff_eq_complexify, complexify_ofRealPolyBoundedSeq,
    distribFourierCoeffℂ_ofPolyBoundedSeq]

@[simp] theorem ofRealPolyBoundedSeq_distribFourierCoeff (u : Distribution T ℝ) :
    ofRealPolyBoundedSeq (distribFourierCoeff u) (isRealPolyBoundedSeq_distribFourierCoeff u) =
      u :=
  eq_of_forall_distribFourierCoeff_eq fun m ↦
    distribFourierCoeff_ofRealPolyBoundedSeq (T := T) _ _ m

variable (T) in
/-- **Schwartz–Fourier Bijection over `ℂ`**: `distribFourierCoeffℂ` is a `ℂ`-linear isomorphism
from `Distribution T ℂ` onto `polyBoundedSeqSubmodule`. -/
def complexFourierEquiv : Distribution T ℂ ≃ₗ[ℂ] polyBoundedSeqSubmodule where
  toFun u := ⟨distribFourierCoeffℂ u, isPolyBoundedSeq_distribFourierCoeffℂ u⟩
  map_add' u v := Subtype.ext (funext (distribFourierCoeffℂ_add u v))
  map_smul' z u := Subtype.ext (funext (distribFourierCoeffℂ_smul z u))
  invFun c := ofPolyBoundedSeq c.1 (mem_polyBoundedSeqSubmodule.mp c.2)
  left_inv := ofPolyBoundedSeq_distribFourierCoeffℂ
  right_inv c := Subtype.ext (funext
    (distribFourierCoeffℂ_ofPolyBoundedSeq (T := T) c.1 (mem_polyBoundedSeqSubmodule.mp c.2)))

@[simp] theorem complexFourierEquiv_apply_coe (u : Distribution T ℂ) :
    (complexFourierEquiv T u : ℤ → ℂ) = distribFourierCoeffℂ u := by rfl
@[simp] theorem complexFourierEquiv_symm_apply (c : polyBoundedSeqSubmodule) :
    (complexFourierEquiv T).symm c =
      ofPolyBoundedSeq c.1 (mem_polyBoundedSeqSubmodule.mp c.2) := by rfl

variable (T) in
/-- **Schwartz–Fourier Bijection over `ℝ`**: `distribFourierCoeff` is an `ℝ`-linear isomorphism
from `Distribution T ℝ` onto `realPolyBoundedSeqSubmodule`. -/
def realFourierEquiv : Distribution T ℝ ≃ₗ[ℝ] realPolyBoundedSeqSubmodule where
  toFun u := ⟨distribFourierCoeff u, isRealPolyBoundedSeq_distribFourierCoeff u⟩
  map_add' u v := Subtype.ext (funext (distribFourierCoeff_add u v))
  map_smul' r u := Subtype.ext (funext fun n ↦ by
    simpa [Complex.real_smul] using distribFourierCoeff_smul r u n)
  invFun c := ofRealPolyBoundedSeq c.1 (mem_realPolyBoundedSeqSubmodule.mp c.2)
  left_inv := ofRealPolyBoundedSeq_distribFourierCoeff
  right_inv c := Subtype.ext (funext
    (distribFourierCoeff_ofRealPolyBoundedSeq (T := T) c.1
      (mem_realPolyBoundedSeqSubmodule.mp c.2)))

@[simp] theorem realFourierEquiv_apply_coe (u : Distribution T ℝ) :
    (realFourierEquiv T u : ℤ → ℂ) = distribFourierCoeff u := by rfl
@[simp] theorem realFourierEquiv_symm_apply (c : realPolyBoundedSeqSubmodule) :
    (realFourierEquiv T).symm c =
      ofRealPolyBoundedSeq c.1 (mem_realPolyBoundedSeqSubmodule.mp c.2) := by rfl

/-! ### Distributional constancy on the circle -/

private theorem distribIteratedDeriv_eq_zero_iff_real {k : ℕ} (hk : k ≠ 0)
    (u : Distribution T ℝ) :
    distribIteratedDeriv k u = 0 ↔ u = constDistribution T (u 1) := by
  refine ⟨fun h0 ↦ eq_of_forall_distribFourierCoeff_eq fun n ↦ ?_,
    fun hu ↦ hu ▸ distribIteratedDeriv_constDistribution hk (u 1)⟩
  by_cases hn : n = 0
  · subst hn; simp [distribFourierCoeff_zero_mode]
  · simp only [distribFourierCoeff_constDistribution, hn, ↓reduceIte]
    have hcoeff := congr_arg (fun v ↦ distribFourierCoeff v n) h0
    rw [distribFourierCoeff_distribIteratedDeriv, distribFourierCoeff_zero_dist] at hcoeff
    have hfac : (2 * Real.pi * Complex.I * n / T : ℂ) ^ k ≠ 0 :=
      pow_ne_zero k <| div_ne_zero
        (mul_ne_zero
          (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
            Complex.I_ne_zero)
          (Int.cast_ne_zero.mpr hn))
        (Complex.ofReal_ne_zero.mpr hT.out.ne')
    exact (mul_eq_zero.mp hcoeff).resolve_left hfac

/-- **Distributional Constancy on `AddCircle T`**: for `k ≠ 0` and `u : Distribution T 𝕜`,
$\partial^k u = 0 \iff u = T_{u(1)}$. -/
theorem distribIteratedDeriv_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : k ≠ 0)
    (u : Distribution T 𝕜) :
    distribIteratedDeriv k u = 0 ↔ u = constDistribution T (u 1) := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ hu ▸ distribIteratedDeriv_constDistribution hk (u 1)⟩
  have hreal_part : ∀ v : Distribution T 𝕜, distribIteratedDeriv k v = 0 → ∀ φ : SmoothMap T ℝ,
      RCLike.re (v (smoothMapOfRealRCLike 𝕜 φ)) = RCLike.re (v 1) * ∫ x, φ x ∂haarAddCircle :=
    fun v hv φ ↦ by
      have hdk : distribIteratedDeriv k (projReDistribution v) = 0 := Distribution.ext fun η ↦ by
        simp only [distribIteratedDeriv_apply, Distribution.zero_apply, projReDistribution_apply,
          ← iteratedDeriv_smoothMapOfRealRCLike]
        have hvη := congr_arg (· (smoothMapOfRealRCLike 𝕜 η)) hv
        simp only [distribIteratedDeriv_apply, Distribution.zero_apply] at hvη
        have hre0 := congr_arg RCLike.re hvη
        have hpow : ((-1 : 𝕜) ^ k) = (((-1 : ℝ) ^ k : ℝ) : 𝕜) := by push_cast; rfl
        rw [hpow, RCLike.re_ofReal_mul, RCLike.zero_re] at hre0; exact hre0
      have hconst :=
        (distribIteratedDeriv_eq_zero_iff_real (T := T) hk (projReDistribution v)).mp hdk
      have h1 : smoothMapOfRealRCLike 𝕜 (1 : SmoothMap T ℝ) = (1 : SmoothMap T 𝕜) :=
        SmoothMap.ext fun _ ↦ by simp
      simpa [h1] using congr_arg (· φ) hconst
  have hreal : ∀ φ : SmoothMap T ℝ,
      u (smoothMapOfRealRCLike 𝕜 φ) = u 1 * algebraMap ℝ 𝕜 (∫ x, φ x ∂haarAddCircle) := fun φ ↦ by
    have hre := hreal_part u h0 φ
    have him : RCLike.im (u (smoothMapOfRealRCLike 𝕜 φ)) =
        RCLike.im (u 1) * ∫ x, φ x ∂haarAddCircle := by
      let v : Distribution T 𝕜 := (-RCLike.I : 𝕜) • u
      have hI : distribIteratedDeriv k v = 0 := by
        rw [distribIteratedDeriv_map_smul, h0, smul_zero]
      have hreI := hreal_part v hI φ
      have hnegI : ∀ z : 𝕜, RCLike.re ((-RCLike.I : 𝕜) * z) = RCLike.im z := fun z ↦ by
        rw [neg_mul, map_neg, RCLike.I_mul_re, neg_neg]
      dsimp only [v] at hreI
      rwa [Distribution.smul_apply, Distribution.smul_apply, hnegI, hnegI] at hreI
    refine RCLike.ext ?_ ?_
    · rw [hre, RCLike.algebraMap_eq_ofReal, RCLike.re_mul_ofReal]
    · rw [him, RCLike.algebraMap_eq_ofReal, RCLike.im_mul_ofReal]
  refine Distribution.ext fun ψ ↦ ?_
  rw [constDistribution_apply]; conv_lhs => rw [← smoothMap_decomp_rclike ψ]
  rw [map_add, map_smul, smul_eq_mul, hreal (smoothMapReRCLike ψ), hreal (smoothMapImRCLike ψ)]
  have hre_eq :
      (∫ x, smoothMapReRCLike ψ x ∂haarAddCircle) = RCLike.re (∫ x, ψ x ∂haarAddCircle) := by
    simpa using (RCLike.reCLM (K := 𝕜)).integral_comp_comm ψ.integrable
  have him_eq :
      (∫ x, smoothMapImRCLike ψ x ∂haarAddCircle) = RCLike.im (∫ x, ψ x ∂haarAddCircle) := by
    simpa using (RCLike.imCLM (K := 𝕜)).integral_comp_comm ψ.integrable
  have hint : ∫ x, ψ x ∂haarAddCircle =
      algebraMap ℝ 𝕜 (∫ x, smoothMapReRCLike ψ x ∂haarAddCircle) +
        (RCLike.I : 𝕜) * algebraMap ℝ 𝕜 (∫ x, smoothMapImRCLike ψ x ∂haarAddCircle) := by
    rw [hre_eq, him_eq, RCLike.algebraMap_eq_ofReal, mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]
  rw [hint]; ring

/-- First-order distributional constancy on `AddCircle T`: $\partial u = 0 \iff u = T_{u(1)}$. -/
theorem distribDeriv_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] (u : Distribution T 𝕜) :
    distribDeriv u = 0 ↔ u = constDistribution T (u 1) := by
  rw [← distribIteratedDeriv_one, distribIteratedDeriv_eq_zero_iff one_ne_zero]

/-- Second-order distributional constancy on `AddCircle T`:
$\partial^2 u = 0 \iff u = T_{u(1)}$. -/
theorem distribIteratedDeriv_two_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] (u : Distribution T 𝕜) :
    distribIteratedDeriv 2 u = 0 ↔ u = constDistribution T (u 1) :=
  distribIteratedDeriv_eq_zero_iff two_ne_zero u

end WithPeriod
end SchwartzFourier
end AddCircle
