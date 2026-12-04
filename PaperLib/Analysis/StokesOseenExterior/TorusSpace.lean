module

public import PaperLib.Analysis.StokesOseenExterior.SpatialOperators
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Torus-Space Function Spaces, Weak Derivatives, and Time-Periodic Oseen Systems

Time-periodic Bochner–Lebesgue spaces on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$, smooth
$\mathcal{T}$-periodic spatially compactly supported test functions, space-time weak spatial and
material derivatives, and distributional modified and rotating time-periodic Oseen PDEs with
positive and negative non-degeneracy witnesses.

## Main declarations

* `TauCeti.PDE.torusSpaceMeasure`, `TauCeti.PDE.MemMixedTorusSpaceLp`,
  `TauCeti.PDE.mixedTorusSpaceLpNorm`, `TauCeti.PDE.memMixedTorusSpaceLp_of_stationary`,
  `TauCeti.PDE.mixedTorusSpaceLpNorm_of_stationary`: product measure and mixed $L^q;L^r$ spaces.
* `TauCeti.PDE.IsPeriodicSpaceTimeTest`, `TauCeti.PDE.liftPeriodicSpaceTime`,
  `TauCeti.PDE.timePartialSpaceTime`, `TauCeti.PDE.spaceMultiPartialSpaceTime`,
  `TauCeti.PDE.continuous_liftPeriodicSpaceTime`,
  `TauCeti.PDE.integral_haarAddCircle_timePartialSpaceTime_eq_zero`: periodic test functions.
* `TauCeti.PDE.HasSpaceTimeSpatialWeakDeriv`, `TauCeti.PDE.HasSpaceTimeSpatialGradScalar`,
  `TauCeti.PDE.HasSpaceTimeSpatialHessVec`, `TauCeti.PDE.HasWeakShiftedTimeDerivVec`,
  `TauCeti.PDE.HasWeakRotatingTimeDerivVec`: weak spatial/time derivatives and stationary lifts.
* `TauCeti.PDE.IsDistributionalModifiedTimePeriodicOseen`,
  `TauCeti.PDE.IsDistributionalRotatingTimePeriodicOseen`, and positive/negative witnesses.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

/-! ### Product Measure and Mixed $L^q(\mathbb{T}_{\mathcal{T}}; L^r(\mathbb{R}^3))$ Spaces -/

section TorusSpaceMeasureAndMixedLp

/-- Normalized product Haar–Lebesgue measure on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$. -/
noncomputable def torusSpaceMeasure (T : ℝ) [Fact (0 < T)] : Measure (AddCircle T × Euclid3) :=
  (@AddCircle.haarAddCircle T _).prod volume
/-- Definitional unfolding of `torusSpaceMeasure`. -/
lemma torusSpaceMeasure_def (T : ℝ) [Fact (0 < T)] :
    torusSpaceMeasure T = (@AddCircle.haarAddCircle T _).prod volume := rfl
/-- Product-set evaluation of `torusSpaceMeasure` as Haar measure times Lebesgue volume. -/
@[simp] lemma torusSpaceMeasure_prod (T : ℝ) [Fact (0 < T)] (s : Set (AddCircle T))
    (t : Set Euclid3) :
    torusSpaceMeasure T (s ×ˢ t) = (@AddCircle.haarAddCircle T _) s * volume t :=
  Measure.prod_prod s t
/-- The product Haar–Lebesgue measure `torusSpaceMeasure T` is locally finite. -/
instance instIsLocallyFiniteMeasureTorusSpaceMeasure (T : ℝ) [Fact (0 < T)] :
    IsLocallyFiniteMeasure (torusSpaceMeasure T) := by rw [torusSpaceMeasure_def]; infer_instance

/-- Mixed Bochner–Lebesgue membership $w \in L^q(\mathbb{T}_{\mathcal{T}}; L^r(\mathbb{R}^3))$. -/
def MemMixedTorusSpaceLp {E : Type*} [NormedAddCommGroup E] (T : ℝ) [Fact (0 < T)]
    (q r : ℝ) (w : AddCircle T × Euclid3 → E) : Prop :=
  AEStronglyMeasurable w (torusSpaceMeasure T) ∧
    (∀ᵐ t ∂(@AddCircle.haarAddCircle T _), MemLp (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume) ∧
    MemLp (fun t ↦ lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume)
      (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _)
/-- Unfolding characterization of `MemMixedTorusSpaceLp`. -/
@[simp, grind =] lemma memMixedTorusSpaceLp_iff {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    [Fact (0 < T)] {q r : ℝ} {w : AddCircle T × Euclid3 → E} :
    MemMixedTorusSpaceLp T q r w ↔
      AEStronglyMeasurable w (torusSpaceMeasure T) ∧
        (∀ᵐ t ∂(@AddCircle.haarAddCircle T _),
          MemLp (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume) ∧
        MemLp (fun t ↦ lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume)
          (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _) := Iff.rfl
/-- The zero field belongs to $L^q(\mathbb{T}_{\mathcal{T}}; L^r(\mathbb{R}^3))$ for all $q, r$. -/
theorem memMixedTorusSpaceLp_zero {E : Type*} [NormedAddCommGroup E] (T : ℝ) [Fact (0 < T)]
    (q r : ℝ) : MemMixedTorusSpaceLp T q r (0 : AddCircle T × Euclid3 → E) :=
  ⟨aestronglyMeasurable_zero, Eventually.of_forall fun _ ↦ MemLp.zero, by simp⟩
/-- Invariance of `MemMixedTorusSpaceLp` under almost-everywhere equality. -/
theorem MemMixedTorusSpaceLp.congr_ae {E : Type*} [NormedAddCommGroup E] {T : ℝ} [Fact (0 < T)]
    {q r : ℝ} {w₁ w₂ : AddCircle T × Euclid3 → E} (h : MemMixedTorusSpaceLp T q r w₁)
    (heq : w₁ =ᵐ[torusSpaceMeasure T] w₂) : MemMixedTorusSpaceLp T q r w₂ := by
  have hs := Measure.ae_ae_of_ae_prod heq
  exact ⟨h.1.congr heq, by filter_upwards [h.2.1, hs] with _ ht hteq; exact ht.ae_eq hteq,
    h.2.2.ae_eq (hs.mono fun _ hteq ↦ congrArg ENNReal.toReal (eLpNorm_congr_ae hteq))⟩
/-- Stationary embedding of $f \in L^r(\mathbb{R}^3)$ into $L^q(\mathbb{T}_{\mathcal{T}}; L^r)$. -/
theorem memMixedTorusSpaceLp_of_stationary {E : Type*} [NormedAddCommGroup E] (T : ℝ)
    [Fact (0 < T)] (q : ℝ) {r : ℝ} {f : Euclid3 → E} (hf : MemLp f (ENNReal.ofReal r) volume) :
    MemMixedTorusSpaceLp T q r (fun p : AddCircle T × Euclid3 ↦ f p.2) :=
  ⟨hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd,
    Eventually.of_forall fun _ ↦ hf, memLp_const (lpNorm f (ENNReal.ofReal r) volume)⟩

/-- Mixed Bochner–Lebesgue norm $\|w\|_{L^q(\mathbb{T}_{\mathcal{T}}; L^r(\mathbb{R}^3))}$. -/
noncomputable def mixedTorusSpaceLpNorm {E : Type*} [NormedAddCommGroup E] (T : ℝ) [Fact (0 < T)]
    (q r : ℝ) (w : AddCircle T × Euclid3 → E) : ℝ :=
  lpNorm (fun t ↦ lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume)
    (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _)
/-- Definitional unfolding of `mixedTorusSpaceLpNorm`. -/
lemma mixedTorusSpaceLpNorm_def {E : Type*} [NormedAddCommGroup E] (T : ℝ) [Fact (0 < T)]
    (q r : ℝ) (w : AddCircle T × Euclid3 → E) :
    mixedTorusSpaceLpNorm T q r w =
      lpNorm (fun t ↦ lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume)
        (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _) := rfl
/-- Nonnegativity of `mixedTorusSpaceLpNorm`. -/
theorem mixedTorusSpaceLpNorm_nonneg {E : Type*} [NormedAddCommGroup E] (T : ℝ) [Fact (0 < T)]
    (q r : ℝ) (w : AddCircle T × Euclid3 → E) : 0 ≤ mixedTorusSpaceLpNorm T q r w := lpNorm_nonneg
/-- The mixed $L^q(\mathbb{T}_{\mathcal{T}}; L^r(\mathbb{R}^3))$ norm of the zero field vanishes. -/
@[simp] lemma mixedTorusSpaceLpNorm_zero {E : Type*} [NormedAddCommGroup E] (T : ℝ) [Fact (0 < T)]
    (q r : ℝ) : mixedTorusSpaceLpNorm T q r (0 : AddCircle T × Euclid3 → E) = 0 := by
  simp [mixedTorusSpaceLpNorm]
/-- Almost-everywhere congruence of `mixedTorusSpaceLpNorm`. -/
theorem mixedTorusSpaceLpNorm_congr_ae {E : Type*} [NormedAddCommGroup E] {T : ℝ} [Fact (0 < T)]
    {q r : ℝ} {w₁ w₂ : AddCircle T × Euclid3 → E} (heq : w₁ =ᵐ[torusSpaceMeasure T] w₂) :
    mixedTorusSpaceLpNorm T q r w₁ = mixedTorusSpaceLpNorm T q r w₂ :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae ((Measure.ae_ae_of_ae_prod heq).mono fun _ hteq ↦
    congrArg ENNReal.toReal (eLpNorm_congr_ae hteq)))
/-- The mixed $L^q;L^r$ norm of a stationary lift equals the spatial $L^r$ norm for $q > 0$. -/
theorem mixedTorusSpaceLpNorm_of_stationary {E : Type*} [NormedAddCommGroup E] (T : ℝ)
    [Fact (0 < T)] {q : ℝ} (hq : 0 < q) (r : ℝ) (f : Euclid3 → E) :
    mixedTorusSpaceLpNorm T q r (fun p : AddCircle T × Euclid3 ↦ f p.2) =
      lpNorm f (ENNReal.ofReal r) volume := by
  rw [mixedTorusSpaceLpNorm_def]; dsimp only
  rw [lpNorm_const' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
    Real.norm_of_nonneg lpNorm_nonneg]; simp [Measure.real]

end TorusSpaceMeasureAndMixedLp

/-! ### Periodic Space-Time Test Functions and Differential Operators -/

section PeriodicSpaceTimeTests

/-- Smooth $\mathcal{T}$-periodic spatially compactly supported test function on $\mathbb{R}^4$. -/
def IsPeriodicSpaceTimeTest (T : ℝ) (φ : ℝ × Euclid3 → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ (∀ t : ℝ, ∀ x : Euclid3, φ (t + T, x) = φ (t, x)) ∧
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, ∀ x : Euclid3, R ≤ ‖x‖ → φ (t, x) = 0
/-- Unfolding characterization of `IsPeriodicSpaceTimeTest`. -/
@[simp, grind =] lemma isPeriodicSpaceTimeTest_iff {T : ℝ} {φ : ℝ × Euclid3 → ℝ} :
    IsPeriodicSpaceTimeTest T φ ↔
      ContDiff ℝ ∞ φ ∧ (∀ t : ℝ, ∀ x : Euclid3, φ (t + T, x) = φ (t, x)) ∧
        ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, ∀ x : Euclid3, R ≤ ‖x‖ → φ (t, x) = 0 := Iff.rfl
/-- Extract the $\mathcal{T}$-periodicity property from `IsPeriodicSpaceTimeTest`. -/
lemma IsPeriodicSpaceTimeTest.periodic {T : ℝ} {φ : ℝ × Euclid3 → ℝ}
    (hφ : IsPeriodicSpaceTimeTest T φ) : ∀ t : ℝ, ∀ x : Euclid3, φ (t + T, x) = φ (t, x) := hφ.2.1
/-- The zero function is a $\mathcal{T}$-periodic space-time test function. -/
theorem isPeriodicSpaceTimeTest_zero (T : ℝ) :
    IsPeriodicSpaceTimeTest T (0 : ℝ × Euclid3 → ℝ) :=
  ⟨contDiff_const, fun _ _ ↦ rfl, 1, zero_lt_one, fun _ _ _ ↦ rfl⟩

/-- Quotient descent of a $\mathcal{T}$-periodic profile to torus-space. -/
def liftPeriodicSpaceTime (T : ℝ) (φ : ℝ × Euclid3 → ℝ)
    (hper : ∀ t : ℝ, ∀ x : Euclid3, φ (t + T, x) = φ (t, x)) : AddCircle T × Euclid3 → ℝ :=
  fun p ↦ (show Function.Periodic (fun t ↦ φ (t, p.2)) T from fun t ↦ hper t p.2).lift p.1
/-- Evaluation of `liftPeriodicSpaceTime` on quotient representatives. -/
@[simp] lemma liftPeriodicSpaceTime_coe (T : ℝ) (φ : ℝ × Euclid3 → ℝ)
    (hper : ∀ t : ℝ, ∀ x : Euclid3, φ (t + T, x) = φ (t, x)) (t : ℝ) (x : Euclid3) :
    liftPeriodicSpaceTime T φ hper ((t : AddCircle T), x) = φ (t, x) :=
  (show Function.Periodic (fun τ ↦ φ (τ, x)) T from fun τ ↦ hper τ x).lift_coe t
/-- The quotient descent of the zero profile vanishes identically. -/
@[simp] lemma liftPeriodicSpaceTime_zero (T : ℝ) :
    liftPeriodicSpaceTime T (0 : ℝ × Euclid3 → ℝ) (fun _ _ ↦ rfl) = 0 := by
  ext ⟨t, x⟩; obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t; simp
/-- Continuity of `liftPeriodicSpaceTime` for any continuous $\mathcal{T}$-periodic profile. -/
theorem continuous_liftPeriodicSpaceTime (T : ℝ) {ψ : ℝ × Euclid3 → ℝ} (hψ : Continuous ψ)
    (hper : ∀ t : ℝ, ∀ x : Euclid3, ψ (t + T, x) = ψ (t, x)) :
    Continuous (liftPeriodicSpaceTime T ψ hper) :=
  ((IsOpenMap.prodMap QuotientAddGroup.isOpenMap_coe (IsOpenMap.id (X := Euclid3))).isQuotientMap
    (continuous_quotient_mk'.prodMap continuous_id)
    (QuotientAddGroup.mk_surjective.prodMap
      (Function.surjective_id (α := Euclid3)))).continuous_iff.mpr hψ
/-- Compactness of the support of `liftPeriodicSpaceTime` for spatially supported profiles. -/
lemma hasCompactSupport_liftPeriodicSpaceTime {T : ℝ} [Fact (0 < T)] {ψ : ℝ × Euclid3 → ℝ}
    (hper : ∀ t : ℝ, ∀ x : Euclid3, ψ (t + T, x) = ψ (t, x))
    {R : ℝ} (hsupp : ∀ t : ℝ, ∀ x : Euclid3, R ≤ ‖x‖ → ψ (t, x) = 0) :
    HasCompactSupport (liftPeriodicSpaceTime T ψ hper) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ.prod (isCompact_closedBall (0 : Euclid3) R)) fun ⟨t, x⟩ hx ↦
      ⟨Set.mem_univ t, Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]; by_contra hgt; push Not at hgt
        obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
        exact hx (by rw [liftPeriodicSpaceTime_coe]; exact hsupp τ x hgt.le))⟩
/-- Every fixed-time slice of `IsPeriodicSpaceTimeTest` is in `IsSmoothCompactSupportedOn univ`. -/
lemma isSmoothCompactSupportedOn_univ_slice {T : ℝ} {φ : ℝ × Euclid3 → ℝ}
    (hφ : IsPeriodicSpaceTimeTest T φ) (t : ℝ) :
    IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun x ↦ φ (t, x)) := by
  obtain ⟨R, _, hR⟩ := hφ.2.2
  exact ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euclid3) R)
    fun x hx ↦ Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; by_contra hgt; push Not at hgt; exact hx (hR t x hgt.le)),
    hφ.1.comp (contDiff_const.prodMk contDiff_id), Set.subset_univ _⟩

/-- Classical time partial derivative $\partial_t \varphi(t, x)$ on space-time. -/
noncomputable def timePartialSpaceTime (φ : ℝ × Euclid3 → ℝ) (p : ℝ × Euclid3) : ℝ :=
  deriv (fun t : ℝ ↦ φ (t, p.2)) p.1
/-- Pointwise formula for `timePartialSpaceTime`. -/
@[simp, grind =] lemma timePartialSpaceTime_apply (φ : ℝ × Euclid3 → ℝ) (p : ℝ × Euclid3) :
    timePartialSpaceTime φ p = deriv (fun t : ℝ ↦ φ (t, p.2)) p.1 := rfl
/-- The time partial derivative of the zero profile vanishes identically. -/
@[simp] lemma timePartialSpaceTime_zero : timePartialSpaceTime (0 : ℝ × Euclid3 → ℝ) = 0 := by
  ext p; simp [Pi.zero_def]
/-- Time periodicity of `timePartialSpaceTime` for a $\mathcal{T}$-periodic profile. -/
lemma timePartialSpaceTime_periodic {T : ℝ} {φ : ℝ × Euclid3 → ℝ}
    (hper : ∀ t : ℝ, ∀ x : Euclid3, φ (t + T, x) = φ (t, x)) :
    ∀ t : ℝ, ∀ x : Euclid3, timePartialSpaceTime φ (t + T, x) = timePartialSpaceTime φ (t, x) := by
  intro t x; rw [timePartialSpaceTime_apply, timePartialSpaceTime_apply]
  have h1 := congrArg (fun g : ℝ → ℝ ↦ deriv g t) (funext fun τ ↦ hper τ x)
  rwa [deriv_comp_add_const (fun τ : ℝ ↦ φ (τ, x)) T t] at h1
/-- Smoothness of `timePartialSpaceTime` for a smooth space-time profile. -/
lemma contDiff_timePartialSpaceTime {φ : ℝ × Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (timePartialSpaceTime φ) := by
  have heq : timePartialSpaceTime φ = fun p ↦ fderiv ℝ φ p (1, 0) := by
    ext ⟨t, x⟩
    have hg : HasDerivAt (fun τ : ℝ ↦ (τ, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact ((hφ.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hg).deriv
  rw [heq]; exact (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
/-- The time partial derivative vanishes outside the spatial support radius. -/
lemma timePartialSpaceTime_eq_zero_of_ge {R : ℝ} {φ : ℝ × Euclid3 → ℝ}
    (hR : ∀ t : ℝ, ∀ x : Euclid3, R ≤ ‖x‖ → φ (t, x) = 0)
    (t : ℝ) {x : Euclid3} (hx : R ≤ ‖x‖) : timePartialSpaceTime φ (t, x) = 0 := by
  simp [timePartialSpaceTime_apply, show (fun τ : ℝ ↦ φ (τ, x)) = 0 from funext fun τ ↦ hR τ x hx]
/-- Closure of `IsPeriodicSpaceTimeTest` under `timePartialSpaceTime`. -/
lemma IsPeriodicSpaceTimeTest.timePartial {T : ℝ} {φ : ℝ × Euclid3 → ℝ}
    (hφ : IsPeriodicSpaceTimeTest T φ) : IsPeriodicSpaceTimeTest T (timePartialSpaceTime φ) := by
  obtain ⟨R, hRpos, hR⟩ := hφ.2.2
  exact ⟨contDiff_timePartialSpaceTime hφ.1, timePartialSpaceTime_periodic hφ.2.1,
    R, hRpos, fun t _ hx ↦ timePartialSpaceTime_eq_zero_of_ge hR t hx⟩
/-- Vanishing of the Haar integral of $\partial_t \varphi$ over $\mathbb{T}_{\mathcal{T}}$. -/
theorem integral_haarAddCircle_timePartialSpaceTime_eq_zero (T : ℝ) [Fact (0 < T)]
    {φ : ℝ × Euclid3 → ℝ} (hφ : IsPeriodicSpaceTimeTest T φ) (x : Euclid3) :
    ∫ t : AddCircle T,
      liftPeriodicSpaceTime T (timePartialSpaceTime φ) (timePartialSpaceTime_periodic hφ.periodic)
        (t, x) ∂(@AddCircle.haarAddCircle T _) = 0 := by
  let g : AddCircle T → ℝ := fun t ↦
    liftPeriodicSpaceTime T (timePartialSpaceTime φ) (timePartialSpaceTime_periodic hφ.2.1) (t, x)
  change ∫ t : AddCircle T, g t ∂(@AddCircle.haarAddCircle T _) = (0 : ℝ)
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage T 0 g]
  simp_rw [show ∀ t : ℝ, g (t : AddCircle T) = deriv (fun τ ↦ φ (τ, x)) t from
    fun t ↦ liftPeriodicSpaceTime_coe T _ _ t x]
  have hd : ContDiff ℝ ∞ (fun τ : ℝ ↦ φ (τ, x)) := hφ.1.comp (contDiff_id.prodMk contDiff_const)
  rw [intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hd.differentiable (by simp) t)
    ((contDiff_succ_iff_deriv (n := (1 : ℕ∞)).mp (hd.of_le (by simp))).2.2.continuous
      |>.intervalIntegrable _ _), hφ.periodic 0 x, sub_self, smul_zero]

private lemma iterate_partialDerivReal_zero (i : Fin 3) :
    ∀ m : ℕ, (partialDerivReal i)^[m] (0 : Euclid3 → ℝ) = 0
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', iterate_partialDerivReal_zero i m]; simp [Pi.zero_def]

/-- Classical $\alpha$-th spatial partial derivative $\partial_x^\alpha \varphi(t, x)$. -/
noncomputable def spaceMultiPartialSpaceTime (α : Fin 3 → ℕ) (φ : ℝ × Euclid3 → ℝ)
    (p : ℝ × Euclid3) : ℝ :=
  multiIndexPartialDeriv α (fun x ↦ φ (p.1, x)) p.2
/-- Pointwise formula for `spaceMultiPartialSpaceTime`. -/
@[simp, grind =] lemma spaceMultiPartialSpaceTime_apply (α : Fin 3 → ℕ) (φ : ℝ × Euclid3 → ℝ)
    (p : ℝ × Euclid3) :
    spaceMultiPartialSpaceTime α φ p = multiIndexPartialDeriv α (fun x ↦ φ (p.1, x)) p.2 := rfl
/-- Any spatial multi-index partial derivative of the zero profile vanishes identically. -/
@[simp] lemma spaceMultiPartialSpaceTime_zero (α : Fin 3 → ℕ) :
    spaceMultiPartialSpaceTime α (0 : ℝ × Euclid3 → ℝ) = 0 := by
  ext p
  change (partialDerivReal 0)^[α 0] ((partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2] 0))
    p.2 = 0
  simp [iterate_partialDerivReal_zero]
/-- Time periodicity of `spaceMultiPartialSpaceTime` for a $\mathcal{T}$-periodic profile. -/
lemma spaceMultiPartialSpaceTime_periodic {T : ℝ} (α : Fin 3 → ℕ) {φ : ℝ × Euclid3 → ℝ}
    (hper : ∀ t : ℝ, ∀ x : Euclid3, φ (t + T, x) = φ (t, x)) :
    ∀ t : ℝ, ∀ x : Euclid3,
      spaceMultiPartialSpaceTime α φ (t + T, x) = spaceMultiPartialSpaceTime α φ (t, x) := by
  intro t x; rw [spaceMultiPartialSpaceTime_apply, spaceMultiPartialSpaceTime_apply]
  exact congrFun (congrArg (multiIndexPartialDeriv α) (funext fun y ↦ hper t y)) x
/-- Smoothness of `spaceMultiPartialSpaceTime` for a smooth space-time profile. -/
lemma contDiff_spaceMultiPartialSpaceTime (α : Fin 3 → ℕ) {φ : ℝ × Euclid3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (spaceMultiPartialSpaceTime α φ) := by
  have hstep (i : Fin 3) (ψ : ℝ × Euclid3 → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
      ContDiff ℝ ∞ (fun p : ℝ × Euclid3 ↦ partialDerivReal i (fun y ↦ ψ (p.1, y)) p.2) := by
    rw [show (fun p : ℝ × Euclid3 ↦ partialDerivReal i (fun y ↦ ψ (p.1, y)) p.2) =
        fun p ↦ fderiv ℝ ψ p (0, EuclideanSpace.single i (1 : ℝ)) from by
      ext ⟨t, x⟩; rw [partialDerivReal_apply]
      have hfd : HasFDerivAt (fun y : Euclid3 ↦ ψ (t, y)) ((fderiv ℝ ψ (t, x)).comp
          ((0 : Euclid3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Euclid3))) x :=
        (hψ.differentiable (by simp) (t, x)).hasFDerivAt.comp x
          ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      rw [hfd.fderiv]; rfl]
    exact (hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hiter (i : Fin 3) (n : ℕ) : ∀ (ψ : ℝ × Euclid3 → ℝ), ContDiff ℝ ∞ ψ →
      ContDiff ℝ ∞ (fun p : ℝ × Euclid3 ↦ (partialDerivReal i)^[n] (fun y ↦ ψ (p.1, y)) p.2) := by
    induction n with
    | zero => intro ψ hψ; simpa using hψ
    | succ n ih => intro ψ hψ; simpa only [Function.iterate_succ_apply'] using hstep i _ (ih ψ hψ)
  exact hiter 0 (α 0) _ (hiter 1 (α 1) _ (hiter 2 (α 2) φ hφ))
/-- Spatial multi-index derivatives vanish strictly outside the spatial support radius. -/
lemma spaceMultiPartialSpaceTime_eq_zero_of_ge {R : ℝ} (α : Fin 3 → ℕ) {φ : ℝ × Euclid3 → ℝ}
    (hR : ∀ t : ℝ, ∀ x : Euclid3, R ≤ ‖x‖ → φ (t, x) = 0)
    (t : ℝ) {x : Euclid3} (hx : R + 1 ≤ ‖x‖) : spaceMultiPartialSpaceTime α φ (t, x) = 0 := by
  rw [spaceMultiPartialSpaceTime_apply]
  refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
  have hsub : tsupport (fun y ↦ φ (t, y)) ⊆ Metric.closedBall (0 : Euclid3) R :=
    closure_minimal (fun y hy ↦ Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; by_contra hlt; push Not at hlt; exact hy (hR t y hlt.le)))
      Metric.isClosed_closedBall
  linarith [show ‖x‖ ≤ R by
    simpa [dist_zero_right] using hsub (tsupport_multiIndexPartialDeriv_subset α _ hm)]
/-- Closure of `IsPeriodicSpaceTimeTest` under `spaceMultiPartialSpaceTime`. -/
lemma IsPeriodicSpaceTimeTest.spaceMultiPartial {T : ℝ} (α : Fin 3 → ℕ) {φ : ℝ × Euclid3 → ℝ}
    (hφ : IsPeriodicSpaceTimeTest T φ) :
    IsPeriodicSpaceTimeTest T (spaceMultiPartialSpaceTime α φ) := by
  obtain ⟨R, hRpos, hR⟩ := hφ.2.2
  exact ⟨contDiff_spaceMultiPartialSpaceTime α hφ.1, spaceMultiPartialSpaceTime_periodic α hφ.2.1,
    R + 1, by linarith, fun t _ hx ↦ spaceMultiPartialSpaceTime_eq_zero_of_ge α hR t hx⟩

/-- Time periodicity of $e_1 \times \Phi(t, x)$ for a vector test function $\Phi$. -/
lemma crossE1Euclid3_periodic {T : ℝ} {Φ : ℝ × Euclid3 → Fin 3 → ℝ}
    (hΦ : ∀ j : Fin 3, IsPeriodicSpaceTimeTest T (fun p ↦ Φ p j)) (j : Fin 3) :
    ∀ t : ℝ, ∀ x : Euclid3,
      crossE1Euclid3 (WithLp.toLp 2 (Φ (t + T, x))) j =
      crossE1Euclid3 (WithLp.toLp 2 (Φ (t, x))) j := by
  intro t x; rw [show Φ (t + T, x) = Φ (t, x) from funext fun k ↦ (hΦ k).periodic t x]
/-- Common spatial support radius and cross-product continuity/support for a vector test field. -/
lemma exists_uniform_radius_periodic_vec {T : ℝ} {Φ : ℝ × Euclid3 → Fin 3 → ℝ}
    (hΦ : ∀ j : Fin 3, IsPeriodicSpaceTimeTest T (fun p ↦ Φ p j)) :
    ∃ R : ℝ, (∀ j : Fin 3, ∀ t : ℝ, ∀ x : Euclid3, R ≤ ‖x‖ → Φ (t, x) j = 0) ∧
      (∀ j : Fin 3, Continuous (fun q : ℝ × Euclid3 ↦
        crossE1Euclid3 (WithLp.toLp 2 (Φ q)) j)) ∧
      (∀ j : Fin 3, ∀ t : ℝ, ∀ x : Euclid3, R ≤ ‖x‖ →
        crossE1Euclid3 (WithLp.toLp 2 (Φ (t, x))) j = 0) := by
  choose R _ hR using fun j : Fin 3 ↦ (hΦ j).2.2
  have hle (j : Fin 3) : R j ≤ max (R 0) (max (R 1) (R 2)) := by
    fin_cases j
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  exact ⟨max (R 0) (max (R 1) (R 2)), fun j t x hx ↦ hR j t x ((hle j).trans hx),
    fun j ↦ (PiLp.continuous_apply 2 _ j).comp (continuous_crossE1Euclid3.comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ (hΦ k).1.continuous))),
    fun j t x hx ↦ by
      rw [show Φ (t, x) = 0 from funext fun k ↦ hR k t x ((hle k).trans hx)]; simp⟩
/-- Continuity of each coordinate of $x \mapsto e_1 \times x$ cast to $\mathbb{C}$. -/
lemma continuous_crossE1Euclid3_coord (k : Fin 3) :
    Continuous (fun x : Euclid3 ↦ (crossE1Euclid3 x k : ℂ)) :=
  Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ k).comp continuous_crossE1Euclid3)

end PeriodicSpaceTimeTests

/-! ### Space-Time Weak Spatial and Shifted/Rotating Time Derivatives -/

section SpaceTimeWeakDerivatives

private abbrev lTest (T : ℝ) (φ : ℝ × Euclid3 → ℝ) (hφ : IsPeriodicSpaceTimeTest T φ)
    (p : AddCircle T × Euclid3) : ℂ := (liftPeriodicSpaceTime T φ hφ.2.1 p : ℂ)
private noncomputable abbrev lTime (T : ℝ) (φ : ℝ × Euclid3 → ℝ)
    (hφ : IsPeriodicSpaceTimeTest T φ) (p : AddCircle T × Euclid3) : ℂ :=
  (liftPeriodicSpaceTime T (timePartialSpaceTime φ) (timePartialSpaceTime_periodic hφ.2.1) p : ℂ)
private noncomputable abbrev lSpace (T : ℝ) (α : Fin 3 → ℕ) (φ : ℝ × Euclid3 → ℝ)
    (hφ : IsPeriodicSpaceTimeTest T φ) (p : AddCircle T × Euclid3) : ℂ :=
  (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime α φ)
    (spaceMultiPartialSpaceTime_periodic α hφ.2.1) p : ℂ)
private noncomputable abbrev lCross (T : ℝ) (Φ : ℝ × Euclid3 → Fin 3 → ℝ)
    (hΦ : ∀ j : Fin 3, IsPeriodicSpaceTimeTest T (fun q ↦ Φ q j)) (j : Fin 3)
    (p : AddCircle T × Euclid3) : ℂ :=
  (liftPeriodicSpaceTime T (fun q ↦ crossE1Euclid3 (WithLp.toLp 2 (Φ q)) j)
    (crossE1Euclid3_periodic hΦ j) p : ℂ)
private lemma locallyIntegrable_coord {T : ℝ} [Fact (0 < T)] {u : AddCircle T × Euclid3 → Vec3C}
    (hu : LocallyIntegrable u (torusSpaceMeasure T)) (j : Fin 3) :
    LocallyIntegrable (fun p : AddCircle T × Euclid3 ↦ u p j) (torusSpaceMeasure T) :=
  hu.mono ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ PiLp.norm_apply_le (u p) j)
private lemma integrable_piLp_coord {ι : Type*} [Fintype ι] {f : Euclid3 → PiLp 2 fun _ : ι ↦ ℂ}
    (hf : Integrable f volume) (i : ι) : Integrable (fun x ↦ f x i) volume :=
  hf.norm.mono' ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (f x) i)
private lemma integrable_loc_mul_lift {T R : ℝ} [Fact (0 < T)] {u : AddCircle T × Euclid3 → ℂ}
    (hu : LocallyIntegrable u (torusSpaceMeasure T)) {ψ : ℝ × Euclid3 → ℝ} (hψ : Continuous ψ)
    (hper : ∀ t x, ψ (t + T, x) = ψ (t, x)) (hsupp : ∀ t x, R ≤ ‖x‖ → ψ (t, x) = 0) :
    Integrable (fun p ↦ u p * (liftPeriodicSpaceTime T ψ hper p : ℂ)) (torusSpaceMeasure T) := by
  simpa only [smul_eq_mul, Function.comp_def] using hu.integrable_smul_right_of_hasCompactSupport
    (Complex.continuous_ofReal.comp (continuous_liftPeriodicSpaceTime T hψ hper))
    ((hasCompactSupport_liftPeriodicSpaceTime hper hsupp).comp_left Complex.ofReal_zero)
private lemma integrable_loc_mul_test {T : ℝ} [Fact (0 < T)] {u : AddCircle T × Euclid3 → ℂ}
    (hu : LocallyIntegrable u (torusSpaceMeasure T)) {φ : ℝ × Euclid3 → ℝ}
    (hφ : IsPeriodicSpaceTimeTest T φ) :
    Integrable (fun p ↦ u p * lTest T φ hφ p) (torusSpaceMeasure T) := by
  obtain ⟨_, _, hR⟩ := hφ.2.2; exact integrable_loc_mul_lift hu hφ.1.continuous hφ.2.1 hR
private lemma integrable_loc_mul_timePartial {T : ℝ} [Fact (0 < T)] {u : AddCircle T × Euclid3 → ℂ}
    (hu : LocallyIntegrable u (torusSpaceMeasure T)) {φ : ℝ × Euclid3 → ℝ}
    (hφ : IsPeriodicSpaceTimeTest T φ) :
    Integrable (fun p ↦ u p * lTime T φ hφ p) (torusSpaceMeasure T) :=
  integrable_loc_mul_test hu hφ.timePartial
private lemma integrable_loc_mul_spacePartial {T : ℝ} [Fact (0 < T)] (α : Fin 3 → ℕ)
    {u : AddCircle T × Euclid3 → ℂ} (hu : LocallyIntegrable u (torusSpaceMeasure T))
    {φ : ℝ × Euclid3 → ℝ} (hφ : IsPeriodicSpaceTimeTest T φ) :
    Integrable (fun p ↦ u p * lSpace T α φ hφ p) (torusSpaceMeasure T) :=
  integrable_loc_mul_test hu (hφ.spaceMultiPartial α)
private lemma integral_sum_smul_left {T : ℝ} [Fact (0 < T)] (c : ℂ)
    (f : AddCircle T × Euclid3 → Vec3C) (g : AddCircle T × Euclid3 → Fin 3 → ℂ) :
    ∫ q, ∑ j : Fin 3, (c • f) q j * g q j ∂(torusSpaceMeasure T) =
      c * ∫ q, ∑ j : Fin 3, f q j * g q j ∂(torusSpaceMeasure T) := by
  rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring)
private lemma integral_sum_add_left {T : ℝ} [Fact (0 < T)]
    (f₁ f₂ : AddCircle T × Euclid3 → Vec3C) (g : AddCircle T × Euclid3 → Fin 3 → ℂ)
    (h₁ : Integrable (fun q ↦ ∑ j : Fin 3, f₁ q j * g q j) (torusSpaceMeasure T))
    (h₂ : Integrable (fun q ↦ ∑ j : Fin 3, f₂ q j * g q j) (torusSpaceMeasure T)) :
    ∫ q, ∑ j : Fin 3, (f₁ + f₂) q j * g q j ∂(torusSpaceMeasure T) =
      (∫ q, ∑ j : Fin 3, f₁ q j * g q j ∂(torusSpaceMeasure T)) +
      (∫ q, ∑ j : Fin 3, f₂ q j * g q j ∂(torusSpaceMeasure T)) := by
  rw [← integral_add h₁ h₂]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [Pi.add_apply, PiLp.add_apply, Fin.sum_univ_three]; ring)

/-- Stationary lift of an $L^1(\mathbb{R}^3)$ field is integrable for `torusSpaceMeasure`. -/
lemma integrable_stationary {E : Type*} [NormedAddCommGroup E] (T : ℝ) [Fact (0 < T)]
    {u₀ : Euclid3 → E} (hu₀ : Integrable u₀ volume) :
    Integrable (fun p : AddCircle T × Euclid3 ↦ u₀ p.2) (torusSpaceMeasure T) :=
  ((integrable_const (1 : ℝ) (μ := @AddCircle.haarAddCircle T _)).mul_prod hu₀.norm).mono'
    (hu₀.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    (Eventually.of_forall fun _ ↦ by simp)
/-- Integrability of an $L^1(\mathbb{R}^3)$ field times a compactly supported periodic lift. -/
lemma integrable_stationary_mul_lift {T : ℝ} [Fact (0 < T)] {u₀ : Euclid3 → ℂ}
    (hu₀ : Integrable u₀ volume) {ψ : ℝ × Euclid3 → ℝ} (hψ_cont : Continuous ψ)
    (hper : ∀ t x, ψ (t + T, x) = ψ (t, x)) {R : ℝ} (hsupp : ∀ t x, R ≤ ‖x‖ → ψ (t, x) = 0) :
    Integrable (fun p ↦ u₀ p.2 * (liftPeriodicSpaceTime T ψ hper p : ℂ)) (torusSpaceMeasure T) :=
  integrable_loc_mul_lift (integrable_stationary T hu₀).locallyIntegrable hψ_cont hper hsupp
/-- Integrability of a continuous stationary profile times a compactly supported periodic lift. -/
lemma integrable_cont_mul_lift {T : ℝ} [Fact (0 < T)] (f : Euclid3 → ℂ) (hf : Continuous f)
    {ψ : ℝ × Euclid3 → ℝ} (hψ_cont : Continuous ψ) (hper : ∀ t x, ψ (t + T, x) = ψ (t, x))
    {R : ℝ} (hsupp : ∀ t x, R ≤ ‖x‖ → ψ (t, x) = 0) :
    Integrable (fun p ↦ f p.2 * (liftPeriodicSpaceTime T ψ hper p : ℂ)) (torusSpaceMeasure T) :=
  integrable_loc_mul_lift (hf.comp continuous_snd).locallyIntegrable hψ_cont hper hsupp

/-- Space-time $\alpha$-th spatial weak derivative on torus-space. -/
def HasSpaceTimeSpatialWeakDeriv (T : ℝ) [Fact (0 < T)] (α : Fin 3 → ℕ)
    (u w : AddCircle T × Euclid3 → ℂ) : Prop :=
  LocallyIntegrable u (torusSpaceMeasure T) ∧ LocallyIntegrable w (torusSpaceMeasure T) ∧
    ∀ φ : ℝ × Euclid3 → ℝ, ∀ hφ : IsPeriodicSpaceTimeTest T φ,
      ∫ p, u p * (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime α φ)
          (spaceMultiPartialSpaceTime_periodic α hφ.2.1) p : ℂ) ∂(torusSpaceMeasure T) =
        (-1 : ℂ) ^ multiIndexAbs α *
          ∫ p, w p * (liftPeriodicSpaceTime T φ hφ.2.1 p : ℂ) ∂(torusSpaceMeasure T)
/-- Unfolding characterization of `HasSpaceTimeSpatialWeakDeriv`. -/
@[simp, grind =] lemma hasSpaceTimeSpatialWeakDeriv_iff {T : ℝ} [Fact (0 < T)] {α : Fin 3 → ℕ}
    {u w : AddCircle T × Euclid3 → ℂ} :
    HasSpaceTimeSpatialWeakDeriv T α u w ↔
      LocallyIntegrable u (torusSpaceMeasure T) ∧ LocallyIntegrable w (torusSpaceMeasure T) ∧
        ∀ φ : ℝ × Euclid3 → ℝ, ∀ hφ : IsPeriodicSpaceTimeTest T φ,
          ∫ p, u p * (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime α φ)
              (spaceMultiPartialSpaceTime_periodic α hφ.2.1) p : ℂ) ∂(torusSpaceMeasure T) =
            (-1 : ℂ) ^ multiIndexAbs α *
              ∫ p, w p * (liftPeriodicSpaceTime T φ hφ.2.1 p : ℂ) ∂(torusSpaceMeasure T) :=
  Iff.rfl
/-- The zero field has zero space-time $\alpha$-th spatial weak derivative. -/
theorem hasSpaceTimeSpatialWeakDeriv_zero (T : ℝ) [Fact (0 < T)] (α : Fin 3 → ℕ) :
    HasSpaceTimeSpatialWeakDeriv T α 0 0 :=
  ⟨locallyIntegrable_zero, locallyIntegrable_zero, fun _ _ ↦ by simp⟩
/-- Invariance of `HasSpaceTimeSpatialWeakDeriv` under almost-everywhere equality. -/
theorem HasSpaceTimeSpatialWeakDeriv.congr_ae {T : ℝ} [Fact (0 < T)] {α : Fin 3 → ℕ}
    {u₁ w₁ u₂ w₂ : AddCircle T × Euclid3 → ℂ} (h : HasSpaceTimeSpatialWeakDeriv T α u₁ w₁)
    (hu : u₁ =ᵐ[torusSpaceMeasure T] u₂) (hw : w₁ =ᵐ[torusSpaceMeasure T] w₂) :
    HasSpaceTimeSpatialWeakDeriv T α u₂ w₂ :=
  ⟨h.1.congr hu, h.2.1.congr hw, fun φ hφ ↦
    (integral_congr_ae (hu.symm.mono fun _ hx ↦ congrArg (· * _) hx)).trans
      ((h.2.2 φ hφ).trans (congrArg _ (integral_congr_ae
        (hw.mono fun _ hx ↦ congrArg (· * _) hx))))⟩
/-- Closure of `HasSpaceTimeSpatialWeakDeriv` under addition. -/
theorem HasSpaceTimeSpatialWeakDeriv.add {T : ℝ} [Fact (0 < T)] {α : Fin 3 → ℕ}
    {u₁ w₁ u₂ w₂ : AddCircle T × Euclid3 → ℂ} (h₁ : HasSpaceTimeSpatialWeakDeriv T α u₁ w₁)
    (h₂ : HasSpaceTimeSpatialWeakDeriv T α u₂ w₂) :
    HasSpaceTimeSpatialWeakDeriv T α (u₁ + u₂) (w₁ + w₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ ↦ by
    simp only [Pi.add_apply, add_mul]
    rw [integral_add (integrable_loc_mul_spacePartial α h₁.1 hφ)
        (integrable_loc_mul_spacePartial α h₂.1 hφ),
      integral_add (integrable_loc_mul_test h₁.2.1 hφ) (integrable_loc_mul_test h₂.2.1 hφ),
      h₁.2.2 φ hφ, h₂.2.2 φ hφ, mul_add]⟩
/-- Closure of `HasSpaceTimeSpatialWeakDeriv` under complex scalar multiplication. -/
theorem HasSpaceTimeSpatialWeakDeriv.smul {T : ℝ} [Fact (0 < T)] {α : Fin 3 → ℕ} (c : ℂ)
    {u w : AddCircle T × Euclid3 → ℂ} (h : HasSpaceTimeSpatialWeakDeriv T α u w) :
    HasSpaceTimeSpatialWeakDeriv T α (c • u) (c • w) :=
  ⟨h.1.smul c, h.2.1.smul c, fun φ hφ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, h.2.2 φ hφ]; ring⟩
/-- Stationary lift of a spatial weak derivative on $\mathbb{R}^3$ to torus-space. -/
theorem hasSpaceTimeSpatialWeakDeriv_of_stationary (T : ℝ) [Fact (0 < T)] (α : Fin 3 → ℕ)
    {u₀ w₀ : Euclid3 → ℂ} (hu₀ : Integrable u₀ volume) (hw₀ : Integrable w₀ volume)
    (hw : HasComplexMultiIndexWeakDeriv Set.univ α u₀ w₀) :
    HasSpaceTimeSpatialWeakDeriv T α (fun p ↦ u₀ p.2) (fun p ↦ w₀ p.2) := by
  refine ⟨(integrable_stationary T hu₀).locallyIntegrable,
    (integrable_stationary T hw₀).locallyIntegrable, fun φ hφ ↦ ?_⟩
  change ∫ p, u₀ p.2 * _ ∂((@AddCircle.haarAddCircle T _).prod volume) =
    (-1 : ℂ) ^ multiIndexAbs α * ∫ p, w₀ p.2 * _ ∂((@AddCircle.haarAddCircle T _).prod volume)
  rw [integral_prod _ (integrable_loc_mul_spacePartial α
        (integrable_stationary T hu₀).locallyIntegrable hφ),
    integral_prod _ (integrable_loc_mul_test (integrable_stationary T hw₀).locallyIntegrable hφ),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
  simp_rw [lSpace, lTest, liftPeriodicSpaceTime_coe, spaceMultiPartialSpaceTime_apply]
  simpa [Measure.restrict_univ] using
    hw.setIntegral_mul_eq (isSmoothCompactSupportedOn_univ_slice hφ τ)

/-- Space-time weak spatial gradient $Dp$ of a scalar pressure $\mathfrak{p}$. -/
def HasSpaceTimeSpatialGradScalar (T : ℝ) [Fact (0 < T)]
    (p : AddCircle T × Euclid3 → ℂ) (Dp : AddCircle T × Euclid3 → Vec3C) : Prop :=
  ∀ k : Fin 3, HasSpaceTimeSpatialWeakDeriv T (unitMultiIndex k) p (fun q ↦ Dp q k)
/-- Unfolding characterization of `HasSpaceTimeSpatialGradScalar`. -/
@[simp, grind =] lemma hasSpaceTimeSpatialGradScalar_iff {T : ℝ} [Fact (0 < T)]
    {p : AddCircle T × Euclid3 → ℂ} {Dp : AddCircle T × Euclid3 → Vec3C} :
    HasSpaceTimeSpatialGradScalar T p Dp ↔
      ∀ k : Fin 3, HasSpaceTimeSpatialWeakDeriv T (unitMultiIndex k) p (fun q ↦ Dp q k) := Iff.rfl
/-- The zero scalar field has zero space-time weak spatial gradient. -/
theorem hasSpaceTimeSpatialGradScalar_zero (T : ℝ) [Fact (0 < T)] :
    HasSpaceTimeSpatialGradScalar T 0 0 := fun _ ↦ hasSpaceTimeSpatialWeakDeriv_zero T _
/-- Invariance of `HasSpaceTimeSpatialGradScalar` under almost-everywhere equality. -/
theorem HasSpaceTimeSpatialGradScalar.congr_ae {T : ℝ} [Fact (0 < T)]
    {p₁ p₂ : AddCircle T × Euclid3 → ℂ} {Dp₁ Dp₂ : AddCircle T × Euclid3 → Vec3C}
    (h : HasSpaceTimeSpatialGradScalar T p₁ Dp₁) (hp : p₁ =ᵐ[torusSpaceMeasure T] p₂)
    (hDp : Dp₁ =ᵐ[torusSpaceMeasure T] Dp₂) : HasSpaceTimeSpatialGradScalar T p₂ Dp₂ :=
  fun k ↦ (h k).congr_ae hp (hDp.mono fun _ hx ↦ congrArg (fun v : Vec3C ↦ v k) hx)
/-- Closure of `HasSpaceTimeSpatialGradScalar` under addition. -/
theorem HasSpaceTimeSpatialGradScalar.add {T : ℝ} [Fact (0 < T)]
    {p₁ p₂ : AddCircle T × Euclid3 → ℂ} {Dp₁ Dp₂ : AddCircle T × Euclid3 → Vec3C}
    (h₁ : HasSpaceTimeSpatialGradScalar T p₁ Dp₁) (h₂ : HasSpaceTimeSpatialGradScalar T p₂ Dp₂) :
    HasSpaceTimeSpatialGradScalar T (p₁ + p₂) (Dp₁ + Dp₂) := fun k ↦ (h₁ k).add (h₂ k)
/-- Closure of `HasSpaceTimeSpatialGradScalar` under complex scalar multiplication. -/
theorem HasSpaceTimeSpatialGradScalar.smul {T : ℝ} [Fact (0 < T)] (c : ℂ)
    {p : AddCircle T × Euclid3 → ℂ} {Dp : AddCircle T × Euclid3 → Vec3C}
    (h : HasSpaceTimeSpatialGradScalar T p Dp) :
    HasSpaceTimeSpatialGradScalar T (c • p) (c • Dp) := fun k ↦ (h k).smul c
/-- Stationary lift of a weak spatial scalar gradient on $\mathbb{R}^3$ to torus-space. -/
theorem hasSpaceTimeSpatialGradScalar_of_stationary (T : ℝ) [Fact (0 < T)]
    {p₀ : Euclid3 → ℂ} {Dp₀ : Euclid3 → Vec3C} (hp₀ : Integrable p₀ volume)
    (hDp₀ : Integrable Dp₀ volume) (hg : HasWeakGradScalarOn Set.univ p₀ Dp₀) :
    HasSpaceTimeSpatialGradScalar T (fun q ↦ p₀ q.2) (fun q ↦ Dp₀ q.2) := fun k ↦
  hasSpaceTimeSpatialWeakDeriv_of_stationary T (unitMultiIndex k) hp₀
    (integrable_piLp_coord hDp₀ k) (hg k)

/-- Space-time weak spatial velocity gradient and Hessian $(Du, D^2 u)$. -/
def HasSpaceTimeSpatialHessVec (T : ℝ) [Fact (0 < T)]
    (u : AddCircle T × Euclid3 → Vec3C) (Du : AddCircle T × Euclid3 → Mat3C)
    (D2u : AddCircle T × Euclid3 → Hess3C) : Prop :=
  (∀ j k : Fin 3, HasSpaceTimeSpatialWeakDeriv T (unitMultiIndex k)
      (fun q ↦ u q j) (fun q ↦ Du q (j, k))) ∧
    ∀ j k l : Fin 3,
      HasSpaceTimeSpatialWeakDeriv T (unitMultiIndex k + unitMultiIndex l)
        (fun q ↦ u q j) (fun q ↦ D2u q (j, k, l)) ∧
      HasSpaceTimeSpatialWeakDeriv T (unitMultiIndex l)
        (fun q ↦ Du q (j, k)) (fun q ↦ D2u q (j, k, l))
/-- Unfolding characterization of `HasSpaceTimeSpatialHessVec`. -/
@[simp, grind =] lemma hasSpaceTimeSpatialHessVec_iff {T : ℝ} [Fact (0 < T)]
    {u : AddCircle T × Euclid3 → Vec3C} {Du : AddCircle T × Euclid3 → Mat3C}
    {D2u : AddCircle T × Euclid3 → Hess3C} :
    HasSpaceTimeSpatialHessVec T u Du D2u ↔
      (∀ j k : Fin 3, HasSpaceTimeSpatialWeakDeriv T (unitMultiIndex k)
          (fun q ↦ u q j) (fun q ↦ Du q (j, k))) ∧
        ∀ j k l : Fin 3,
          HasSpaceTimeSpatialWeakDeriv T (unitMultiIndex k + unitMultiIndex l)
            (fun q ↦ u q j) (fun q ↦ D2u q (j, k, l)) ∧
          HasSpaceTimeSpatialWeakDeriv T (unitMultiIndex l)
            (fun q ↦ Du q (j, k)) (fun q ↦ D2u q (j, k, l)) := Iff.rfl
/-- The zero velocity field has zero space-time weak spatial gradient and Hessian. -/
theorem hasSpaceTimeSpatialHessVec_zero (T : ℝ) [Fact (0 < T)] :
    HasSpaceTimeSpatialHessVec T 0 0 0 :=
  ⟨fun _ _ ↦ hasSpaceTimeSpatialWeakDeriv_zero T _,
    fun _ _ _ ↦ ⟨hasSpaceTimeSpatialWeakDeriv_zero T _, hasSpaceTimeSpatialWeakDeriv_zero T _⟩⟩
/-- Invariance of `HasSpaceTimeSpatialHessVec` under almost-everywhere equality. -/
theorem HasSpaceTimeSpatialHessVec.congr_ae {T : ℝ} [Fact (0 < T)]
    {u₁ u₂ : AddCircle T × Euclid3 → Vec3C} {Du₁ Du₂ : AddCircle T × Euclid3 → Mat3C}
    {D2u₁ D2u₂ : AddCircle T × Euclid3 → Hess3C} (h : HasSpaceTimeSpatialHessVec T u₁ Du₁ D2u₁)
    (hu : u₁ =ᵐ[torusSpaceMeasure T] u₂) (hDu : Du₁ =ᵐ[torusSpaceMeasure T] Du₂)
    (hD2u : D2u₁ =ᵐ[torusSpaceMeasure T] D2u₂) : HasSpaceTimeSpatialHessVec T u₂ Du₂ D2u₂ :=
  ⟨fun j k ↦ (h.1 j k).congr_ae (hu.mono fun _ hx ↦ congrArg (fun v : Vec3C ↦ v j) hx)
      (hDu.mono fun _ hx ↦ congrArg (fun M : Mat3C ↦ M (j, k)) hx),
    fun j k l ↦ ⟨(h.2 j k l).1.congr_ae (hu.mono fun _ hx ↦ congrArg (fun v : Vec3C ↦ v j) hx)
        (hD2u.mono fun _ hx ↦ congrArg (fun H : Hess3C ↦ H (j, k, l)) hx),
      (h.2 j k l).2.congr_ae (hDu.mono fun _ hx ↦ congrArg (fun M : Mat3C ↦ M (j, k)) hx)
        (hD2u.mono fun _ hx ↦ congrArg (fun H : Hess3C ↦ H (j, k, l)) hx)⟩⟩
/-- Closure of `HasSpaceTimeSpatialHessVec` under addition. -/
theorem HasSpaceTimeSpatialHessVec.add {T : ℝ} [Fact (0 < T)]
    {u₁ u₂ : AddCircle T × Euclid3 → Vec3C} {Du₁ Du₂ : AddCircle T × Euclid3 → Mat3C}
    {D2u₁ D2u₂ : AddCircle T × Euclid3 → Hess3C} (h₁ : HasSpaceTimeSpatialHessVec T u₁ Du₁ D2u₁)
    (h₂ : HasSpaceTimeSpatialHessVec T u₂ Du₂ D2u₂) :
    HasSpaceTimeSpatialHessVec T (u₁ + u₂) (Du₁ + Du₂) (D2u₁ + D2u₂) :=
  ⟨fun j k ↦ (h₁.1 j k).add (h₂.1 j k),
    fun j k l ↦ ⟨(h₁.2 j k l).1.add (h₂.2 j k l).1, (h₁.2 j k l).2.add (h₂.2 j k l).2⟩⟩
/-- Closure of `HasSpaceTimeSpatialHessVec` under complex scalar multiplication. -/
theorem HasSpaceTimeSpatialHessVec.smul {T : ℝ} [Fact (0 < T)] (c : ℂ)
    {u : AddCircle T × Euclid3 → Vec3C} {Du : AddCircle T × Euclid3 → Mat3C}
    {D2u : AddCircle T × Euclid3 → Hess3C} (h : HasSpaceTimeSpatialHessVec T u Du D2u) :
    HasSpaceTimeSpatialHessVec T (c • u) (c • Du) (c • D2u) :=
  ⟨fun j k ↦ (h.1 j k).smul c, fun j k l ↦ ⟨(h.2 j k l).1.smul c, (h.2 j k l).2.smul c⟩⟩
/-- Stationary lift of a weak spatial velocity Hessian on $\mathbb{R}^3$ to torus-space. -/
theorem hasSpaceTimeSpatialHessVec_of_stationary (T : ℝ) [Fact (0 < T)]
    {u₀ : Euclid3 → Vec3C} {Du₀ : Euclid3 → Mat3C} {D2u₀ : Euclid3 → Hess3C}
    (hu₀ : Integrable u₀ volume) (hDu₀ : Integrable Du₀ volume) (hD2u₀ : Integrable D2u₀ volume)
    (hh : HasWeakSpatialHessVec Set.univ u₀ Du₀ D2u₀) :
    HasSpaceTimeSpatialHessVec T (fun q ↦ u₀ q.2) (fun q ↦ Du₀ q.2) (fun q ↦ D2u₀ q.2) :=
  ⟨fun j k ↦ hasSpaceTimeSpatialWeakDeriv_of_stationary T _
      (integrable_piLp_coord hu₀ j) (integrable_piLp_coord hDu₀ (j, k)) (hh.1 j k),
    fun j k l ↦ ⟨hasSpaceTimeSpatialWeakDeriv_of_stationary T _ (integrable_piLp_coord hu₀ j)
        (integrable_piLp_coord hD2u₀ (j, k, l)) (hh.2 j k l).1,
      hasSpaceTimeSpatialWeakDeriv_of_stationary T _ (integrable_piLp_coord hDu₀ (j, k))
        (integrable_piLp_coord hD2u₀ (j, k, l)) (hh.2 j k l).2⟩⟩

/-- Weak shifted time derivative $W = i s u + \partial_t u$ on torus-space. -/
def HasWeakShiftedTimeDerivVec (T s : ℝ) [Fact (0 < T)]
    (u W : AddCircle T × Euclid3 → Vec3C) : Prop :=
  LocallyIntegrable u (torusSpaceMeasure T) ∧ LocallyIntegrable W (torusSpaceMeasure T) ∧
    ∀ j : Fin 3, ∀ φ : ℝ × Euclid3 → ℝ, ∀ hφ : IsPeriodicSpaceTimeTest T φ,
      ∫ p, u p j * ((Complex.I * (s : ℂ)) * (liftPeriodicSpaceTime T φ hφ.2.1 p : ℂ) -
          (liftPeriodicSpaceTime T (timePartialSpaceTime φ)
            (timePartialSpaceTime_periodic hφ.2.1) p : ℂ)) ∂(torusSpaceMeasure T) =
        ∫ p, W p j * (liftPeriodicSpaceTime T φ hφ.2.1 p : ℂ) ∂(torusSpaceMeasure T)
/-- Unfolding characterization of `HasWeakShiftedTimeDerivVec`. -/
@[simp, grind =] lemma hasWeakShiftedTimeDerivVec_iff {T s : ℝ} [Fact (0 < T)]
    {u W : AddCircle T × Euclid3 → Vec3C} :
    HasWeakShiftedTimeDerivVec T s u W ↔
      LocallyIntegrable u (torusSpaceMeasure T) ∧ LocallyIntegrable W (torusSpaceMeasure T) ∧
        ∀ j : Fin 3, ∀ φ : ℝ × Euclid3 → ℝ, ∀ hφ : IsPeriodicSpaceTimeTest T φ,
          ∫ p, u p j * ((Complex.I * (s : ℂ)) * (liftPeriodicSpaceTime T φ hφ.2.1 p : ℂ) -
              (liftPeriodicSpaceTime T (timePartialSpaceTime φ)
                (timePartialSpaceTime_periodic hφ.2.1) p : ℂ)) ∂(torusSpaceMeasure T) =
            ∫ p, W p j * (liftPeriodicSpaceTime T φ hφ.2.1 p : ℂ) ∂(torusSpaceMeasure T) :=
  Iff.rfl
/-- The zero velocity field has zero weak shifted time derivative. -/
theorem hasWeakShiftedTimeDerivVec_zero (T s : ℝ) [Fact (0 < T)] :
    HasWeakShiftedTimeDerivVec T s 0 0 :=
  ⟨locallyIntegrable_zero, locallyIntegrable_zero, fun _ _ _ ↦ by simp⟩
/-- Invariance of `HasWeakShiftedTimeDerivVec` under almost-everywhere equality. -/
theorem HasWeakShiftedTimeDerivVec.congr_ae {T s : ℝ} [Fact (0 < T)]
    {u₁ W₁ u₂ W₂ : AddCircle T × Euclid3 → Vec3C} (h : HasWeakShiftedTimeDerivVec T s u₁ W₁)
    (hu : u₁ =ᵐ[torusSpaceMeasure T] u₂) (hW : W₁ =ᵐ[torusSpaceMeasure T] W₂) :
    HasWeakShiftedTimeDerivVec T s u₂ W₂ :=
  ⟨h.1.congr hu, h.2.1.congr hW, fun j φ hφ ↦
    (integral_congr_ae (hu.symm.mono fun _ hx ↦ congrArg (fun v : Vec3C ↦ v j * _) hx)).trans
      ((h.2.2 j φ hφ).trans (integral_congr_ae
        (hW.mono fun _ hx ↦ congrArg (fun v : Vec3C ↦ v j * _) hx)))⟩
/-- Closure of `HasWeakShiftedTimeDerivVec` under addition. -/
theorem HasWeakShiftedTimeDerivVec.add {T s : ℝ} [Fact (0 < T)]
    {u₁ W₁ u₂ W₂ : AddCircle T × Euclid3 → Vec3C} (h₁ : HasWeakShiftedTimeDerivVec T s u₁ W₁)
    (h₂ : HasWeakShiftedTimeDerivVec T s u₂ W₂) :
    HasWeakShiftedTimeDerivVec T s (u₁ + u₂) (W₁ + W₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun j φ hφ ↦ ?_⟩
  have hi (u : AddCircle T × Euclid3 → Vec3C) (hu : LocallyIntegrable u (torusSpaceMeasure T)) :=
    (((integrable_loc_mul_test (locallyIntegrable_coord hu j) hφ).const_mul (Complex.I * (s : ℂ)))
      |>.sub (integrable_loc_mul_timePartial (locallyIntegrable_coord hu j) hφ)).congr
      (g := fun p ↦ u p j * ((Complex.I * (s : ℂ)) * lTest T φ hφ p - lTime T φ hφ p))
      (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
  simp only [Pi.add_apply, PiLp.add_apply, add_mul]
  rw [integral_add (hi u₁ h₁.1) (hi u₂ h₂.1),
    integral_add (integrable_loc_mul_test (locallyIntegrable_coord h₁.2.1 j) hφ)
      (integrable_loc_mul_test (locallyIntegrable_coord h₂.2.1 j) hφ),
    h₁.2.2 j φ hφ, h₂.2.2 j φ hφ]
/-- Closure of `HasWeakShiftedTimeDerivVec` under complex scalar multiplication. -/
theorem HasWeakShiftedTimeDerivVec.smul {T s : ℝ} [Fact (0 < T)] (c : ℂ)
    {u W : AddCircle T × Euclid3 → Vec3C} (h : HasWeakShiftedTimeDerivVec T s u W) :
    HasWeakShiftedTimeDerivVec T s (c • u) (c • W) :=
  ⟨h.1.smul c, h.2.1.smul c, fun j φ hφ ↦ by
    rw [show (fun p ↦ (c • u) p j * ((Complex.I * (s : ℂ)) * lTest T φ hφ p - lTime T φ hφ p)) =
        fun p ↦ c * (u p j * ((Complex.I * (s : ℂ)) * lTest T φ hφ p - lTime T φ hφ p)) from
        funext fun _ ↦ by simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring,
      show (fun p ↦ (c • W) p j * lTest T φ hφ p) = fun p ↦ c * (W p j * lTest T φ hφ p) from
        funext fun _ ↦ by simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring,
      integral_const_mul, integral_const_mul, h.2.2 j φ hφ]⟩

private lemma integral_stationary_mul_timePartial_eq_zero {T : ℝ} [Fact (0 < T)]
    {g : Euclid3 → ℂ} {φ : ℝ × Euclid3 → ℝ} (hφ : IsPeriodicSpaceTimeTest T φ)
    (hi : Integrable (fun p ↦ g p.2 * lTime T φ hφ p) (torusSpaceMeasure T)) :
    ∫ p, g p.2 * lTime T φ hφ p ∂(torusSpaceMeasure T) = 0 := by
  rw [torusSpaceMeasure_def, ← integral_prod_swap]
  refine (integral_prod _ hi.swap).trans (integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_))
  dsimp only [Function.comp_def, Prod.swap]
  rw [integral_const_mul, show ∫ t, lTime T φ hφ (t, x) ∂(@AddCircle.haarAddCircle T _) =
      Complex.ofReal (∫ t, liftPeriodicSpaceTime T (timePartialSpaceTime φ)
        (timePartialSpaceTime_periodic hφ.2.1) (t, x) ∂(@AddCircle.haarAddCircle T _)) from
      integral_ofReal,
    integral_haarAddCircle_timePartialSpaceTime_eq_zero T hφ x, Complex.ofReal_zero, mul_zero]; rfl

/-- Stationary lift of $v \in L^1(\mathbb{R}^3)^3$ to `HasWeakShiftedTimeDerivVec` ($W = i s v$). -/
theorem hasWeakShiftedTimeDerivVec_of_stationary (T s : ℝ) [Fact (0 < T)]
    {v : Euclid3 → Vec3C} (hv : Integrable v volume) :
    HasWeakShiftedTimeDerivVec T s (fun p ↦ v p.2) (fun p ↦ (Complex.I * (s : ℂ)) • v p.2) := by
  have hu_i := integrable_stationary T hv
  refine ⟨hu_i.locallyIntegrable, (hu_i.smul (Complex.I * (s : ℂ))).locallyIntegrable,
    fun j φ hφ ↦ ?_⟩
  have hvj := (integrable_stationary T (integrable_piLp_coord hv j)).locallyIntegrable
  have hi2 := integrable_loc_mul_timePartial hvj hφ
  simp_rw [show ∀ p, v p.2 j * ((Complex.I * (s : ℂ)) * lTest T φ hφ p - lTime T φ hφ p) =
    (Complex.I * (s : ℂ)) * (v p.2 j * lTest T φ hφ p) - v p.2 j * lTime T φ hφ p from
      fun _ ↦ by ring]
  rw [integral_sub ((integrable_loc_mul_test hvj hφ).const_mul _) hi2,
    integral_stationary_mul_timePartial_eq_zero (g := fun x ↦ v x j) hφ hi2, sub_zero]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul]; ring)

/-- Weak rotating material time derivative
$W = i s u + \partial_t u + \frac{2\pi}{\mathcal{T}} \mathrm{T}^{\mathrm{rot}} u$. -/
def HasWeakRotatingTimeDerivVec (T s : ℝ) [Fact (0 < T)]
    (u W : AddCircle T × Euclid3 → Vec3C) : Prop :=
  LocallyIntegrable u (torusSpaceMeasure T) ∧ LocallyIntegrable W (torusSpaceMeasure T) ∧
  ∀ Φ : ℝ × Euclid3 → Fin 3 → ℝ, ∀ hΦ : ∀ j : Fin 3, IsPeriodicSpaceTimeTest T (fun p ↦ Φ p j),
    ∫ p, (∑ j : Fin 3, u p j *
      ((Complex.I * (s : ℂ)) * (liftPeriodicSpaceTime T (fun q ↦ Φ q j) (hΦ j).2.1 p : ℂ) -
        (liftPeriodicSpaceTime T (timePartialSpaceTime (fun q ↦ Φ q j))
          (timePartialSpaceTime_periodic (hΦ j).2.1) p : ℂ) -
        ((2 * Real.pi / T : ℝ) : ℂ) * (liftPeriodicSpaceTime T
          (fun q ↦ crossE1Euclid3 (WithLp.toLp 2 (Φ q)) j) (crossE1Euclid3_periodic hΦ j) p : ℂ) +
        ((2 * Real.pi / T : ℝ) : ℂ) * ∑ k : Fin 3, ((crossE1Euclid3 p.2 k : ℝ) : ℂ) *
          (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex k) (fun q ↦ Φ q j))
            (spaceMultiPartialSpaceTime_periodic (unitMultiIndex k) (hΦ j).2.1) p : ℂ)))
      ∂(torusSpaceMeasure T) =
    ∫ p, ∑ j : Fin 3, W p j * (liftPeriodicSpaceTime T (fun q ↦ Φ q j) (hΦ j).2.1 p : ℂ)
      ∂(torusSpaceMeasure T)
/-- Unfolding characterization of `HasWeakRotatingTimeDerivVec`. -/
@[simp, grind =] lemma hasWeakRotatingTimeDerivVec_iff {T s : ℝ} [Fact (0 < T)]
    {u W : AddCircle T × Euclid3 → Vec3C} :
    HasWeakRotatingTimeDerivVec T s u W ↔
    LocallyIntegrable u (torusSpaceMeasure T) ∧ LocallyIntegrable W (torusSpaceMeasure T) ∧
    ∀ Φ : ℝ × Euclid3 → Fin 3 → ℝ, ∀ hΦ : ∀ j : Fin 3, IsPeriodicSpaceTimeTest T (fun p ↦ Φ p j),
      ∫ p, (∑ j : Fin 3, u p j *
        ((Complex.I * (s : ℂ)) * (liftPeriodicSpaceTime T (fun q ↦ Φ q j) (hΦ j).2.1 p : ℂ) -
          (liftPeriodicSpaceTime T (timePartialSpaceTime (fun q ↦ Φ q j))
            (timePartialSpaceTime_periodic (hΦ j).2.1) p : ℂ) -
          ((2 * Real.pi / T : ℝ) : ℂ) * (liftPeriodicSpaceTime T
            (fun q ↦ crossE1Euclid3 (WithLp.toLp 2 (Φ q)) j) (crossE1Euclid3_periodic hΦ j) p : ℂ) +
          ((2 * Real.pi / T : ℝ) : ℂ) * ∑ k : Fin 3, ((crossE1Euclid3 p.2 k : ℝ) : ℂ) *
            (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex k)
                (fun q ↦ Φ q j))
              (spaceMultiPartialSpaceTime_periodic (unitMultiIndex k) (hΦ j).2.1) p : ℂ)))
        ∂(torusSpaceMeasure T) =
      ∫ p, ∑ j : Fin 3, W p j * (liftPeriodicSpaceTime T (fun q ↦ Φ q j) (hΦ j).2.1 p : ℂ)
        ∂(torusSpaceMeasure T) := Iff.rfl
/-- The zero velocity field has zero weak rotating material time derivative. -/
theorem hasWeakRotatingTimeDerivVec_zero (T s : ℝ) [Fact (0 < T)] :
    HasWeakRotatingTimeDerivVec T s 0 0 :=
  ⟨locallyIntegrable_zero, locallyIntegrable_zero, fun _ _ ↦ by simp⟩
/-- Invariance of `HasWeakRotatingTimeDerivVec` under almost-everywhere equality. -/
theorem HasWeakRotatingTimeDerivVec.congr_ae {T s : ℝ} [Fact (0 < T)]
    {u₁ W₁ u₂ W₂ : AddCircle T × Euclid3 → Vec3C} (h : HasWeakRotatingTimeDerivVec T s u₁ W₁)
    (hu : u₁ =ᵐ[torusSpaceMeasure T] u₂) (hW : W₁ =ᵐ[torusSpaceMeasure T] W₂) :
    HasWeakRotatingTimeDerivVec T s u₂ W₂ :=
  ⟨h.1.congr hu, h.2.1.congr hW, fun Φ hΦ ↦
    (integral_congr_ae (hu.symm.mono fun _ hx ↦
      Finset.sum_congr rfl fun j _ ↦ congrArg (fun v : Vec3C ↦ v j * _) hx)).trans
      ((h.2.2 Φ hΦ).trans (integral_congr_ae (hW.mono fun _ hx ↦
        Finset.sum_congr rfl fun j _ ↦ congrArg (fun v : Vec3C ↦ v j * _) hx)))⟩
private lemma integrable_rotatingTime_test_pairing {T : ℝ} [Fact (0 < T)] (s om : ℝ)
    {u : AddCircle T × Euclid3 → Vec3C} (hu : LocallyIntegrable u (torusSpaceMeasure T))
    {Φ : ℝ × Euclid3 → Fin 3 → ℝ} (hΦ : ∀ j : Fin 3, IsPeriodicSpaceTimeTest T (fun p ↦ Φ p j)) :
    Integrable (fun p ↦ ∑ j : Fin 3, u p j *
      ((Complex.I * (s : ℂ)) * lTest T _ (hΦ j) p - lTime T _ (hΦ j) p -
        (om : ℂ) * lCross T Φ hΦ j p + (om : ℂ) * ∑ k : Fin 3, ((crossE1Euclid3 p.2 k : ℝ) : ℂ) *
          lSpace T (unitMultiIndex k) _ (hΦ j) p)) (torusSpaceMeasure T) := by
  obtain ⟨_, _, hcross_cont, hcross_supp⟩ := exists_uniform_radius_periodic_vec hΦ
  refine integrable_finsetSum _ fun j _ ↦ ?_
  have hj := locallyIntegrable_coord hu j
  exact (((((integrable_loc_mul_test hj (hΦ j)).const_mul (Complex.I * (s : ℂ))).sub
    (integrable_loc_mul_timePartial hj (hΦ j))).sub
    ((integrable_loc_mul_lift hj (hcross_cont j) (crossE1Euclid3_periodic hΦ j)
      (hcross_supp j)).const_mul (om : ℂ))).add ((integrable_finsetSum Finset.univ fun k _ ↦
        integrable_loc_mul_spacePartial (unitMultiIndex k)
          (hj.mul_continuous ((continuous_crossE1Euclid3_coord k).comp continuous_snd))
          (hΦ j)).const_mul (om : ℂ))).congr (Eventually.of_forall fun _ ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_def, Fin.sum_univ_three]; ring)
private lemma integrable_vec_test_pairing {T : ℝ} [Fact (0 < T)]
    {f : AddCircle T × Euclid3 → Vec3C} (hf : LocallyIntegrable f (torusSpaceMeasure T))
    {Φ : ℝ × Euclid3 → Fin 3 → ℝ} (hΦ : ∀ j : Fin 3, IsPeriodicSpaceTimeTest T (fun p ↦ Φ p j)) :
    Integrable (fun p ↦ ∑ j : Fin 3, f p j * lTest T _ (hΦ j) p) (torusSpaceMeasure T) :=
  integrable_finsetSum _ fun j _ ↦ integrable_loc_mul_test (locallyIntegrable_coord hf j) (hΦ j)
/-- Closure of `HasWeakRotatingTimeDerivVec` under addition. -/
theorem HasWeakRotatingTimeDerivVec.add {T s : ℝ} [Fact (0 < T)]
    {u₁ W₁ u₂ W₂ : AddCircle T × Euclid3 → Vec3C} (h₁ : HasWeakRotatingTimeDerivVec T s u₁ W₁)
    (h₂ : HasWeakRotatingTimeDerivVec T s u₂ W₂) :
    HasWeakRotatingTimeDerivVec T s (u₁ + u₂) (W₁ + W₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun Φ hΦ ↦ by
    rw [integral_sum_add_left _ _ _
        (integrable_rotatingTime_test_pairing s (2 * Real.pi / T) h₁.1 hΦ)
        (integrable_rotatingTime_test_pairing s (2 * Real.pi / T) h₂.1 hΦ),
      integral_sum_add_left _ _ _ (integrable_vec_test_pairing h₁.2.1 hΦ)
        (integrable_vec_test_pairing h₂.2.1 hΦ), h₁.2.2 Φ hΦ, h₂.2.2 Φ hΦ]⟩
/-- Closure of `HasWeakRotatingTimeDerivVec` under complex scalar multiplication. -/
theorem HasWeakRotatingTimeDerivVec.smul {T s : ℝ} [Fact (0 < T)] (c : ℂ)
    {u W : AddCircle T × Euclid3 → Vec3C} (h : HasWeakRotatingTimeDerivVec T s u W) :
    HasWeakRotatingTimeDerivVec T s (c • u) (c • W) :=
  ⟨h.1.smul c, h.2.1.smul c, fun Φ hΦ ↦ by
    rw [integral_sum_smul_left, integral_sum_smul_left, h.2.2 Φ hΦ]⟩

end SpaceTimeWeakDerivatives

/-! ### Distributional Modified and Rotating Time-Periodic Oseen Systems -/

section DistributionalTimePeriodicOseen

/-- Distributional solution $(u, \mathfrak{p})$ of the modified time-periodic Oseen system
$i s u + \partial_t u - \Delta u - \lambda \partial_1 u + \nabla \mathfrak{p} = f$,
$\mathrm{div}\,u = 0$ on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$. -/
def IsDistributionalModifiedTimePeriodicOseen (T lam s : ℝ) [Fact (0 < T)]
    (f u : AddCircle T × Euclid3 → Vec3C) (p : AddCircle T × Euclid3 → ℂ) : Prop :=
  LocallyIntegrable u (torusSpaceMeasure T) ∧ LocallyIntegrable p (torusSpaceMeasure T) ∧
  LocallyIntegrable f (torusSpaceMeasure T) ∧
  (∀ φ : ℝ × Euclid3 → ℝ, ∀ hφ : IsPeriodicSpaceTimeTest T φ,
    ∫ q, ∑ k : Fin 3, u q k * (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime
      (unitMultiIndex k) φ) (spaceMultiPartialSpaceTime_periodic (unitMultiIndex k) hφ.2.1) q : ℂ)
      ∂(torusSpaceMeasure T) = 0) ∧
  ∀ Φ : ℝ × Euclid3 → Fin 3 → ℝ, ∀ hΦ : ∀ j : Fin 3, IsPeriodicSpaceTimeTest T (fun q ↦ Φ q j),
    ∫ q, ((∑ j : Fin 3, u q j *
      ((Complex.I * (s : ℂ)) * (liftPeriodicSpaceTime T (fun r ↦ Φ r j) (hΦ j).2.1 q : ℂ) -
        (liftPeriodicSpaceTime T (timePartialSpaceTime (fun r ↦ Φ r j))
          (timePartialSpaceTime_periodic (hΦ j).2.1) q : ℂ) -
        (∑ k : Fin 3, (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime
          (unitMultiIndex k + unitMultiIndex k) (fun r ↦ Φ r j))
          (spaceMultiPartialSpaceTime_periodic _ (hΦ j).2.1) q : ℂ)) +
        (lam : ℂ) * (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex 0)
          (fun r ↦ Φ r j)) (spaceMultiPartialSpaceTime_periodic _ (hΦ j).2.1) q : ℂ))) -
      p q * ∑ k : Fin 3, (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex k)
        (fun r ↦ Φ r k)) (spaceMultiPartialSpaceTime_periodic _ (hΦ k).2.1) q : ℂ))
      ∂(torusSpaceMeasure T) =
    ∫ q, ∑ j : Fin 3, f q j * (liftPeriodicSpaceTime T (fun r ↦ Φ r j) (hΦ j).2.1 q : ℂ)
      ∂(torusSpaceMeasure T)
/-- Unfolding characterization of `IsDistributionalModifiedTimePeriodicOseen`. -/
@[simp, grind =] lemma isDistributionalModifiedTimePeriodicOseen_iff {T lam s : ℝ} [Fact (0 < T)]
    {f u : AddCircle T × Euclid3 → Vec3C} {p : AddCircle T × Euclid3 → ℂ} :
    IsDistributionalModifiedTimePeriodicOseen T lam s f u p ↔
    LocallyIntegrable u (torusSpaceMeasure T) ∧ LocallyIntegrable p (torusSpaceMeasure T) ∧
    LocallyIntegrable f (torusSpaceMeasure T) ∧
    (∀ φ : ℝ × Euclid3 → ℝ, ∀ hφ : IsPeriodicSpaceTimeTest T φ,
      ∫ q, ∑ k : Fin 3, u q k * (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime
        (unitMultiIndex k) φ) (spaceMultiPartialSpaceTime_periodic (unitMultiIndex k) hφ.2.1) q : ℂ)
        ∂(torusSpaceMeasure T) = 0) ∧
    ∀ Φ : ℝ × Euclid3 → Fin 3 → ℝ, ∀ hΦ : ∀ j : Fin 3, IsPeriodicSpaceTimeTest T (fun q ↦ Φ q j),
      ∫ q, ((∑ j : Fin 3, u q j *
        ((Complex.I * (s : ℂ)) * (liftPeriodicSpaceTime T (fun r ↦ Φ r j) (hΦ j).2.1 q : ℂ) -
          (liftPeriodicSpaceTime T (timePartialSpaceTime (fun r ↦ Φ r j))
            (timePartialSpaceTime_periodic (hΦ j).2.1) q : ℂ) -
          (∑ k : Fin 3, (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime
            (unitMultiIndex k + unitMultiIndex k) (fun r ↦ Φ r j))
            (spaceMultiPartialSpaceTime_periodic _ (hΦ j).2.1) q : ℂ)) +
          (lam : ℂ) * (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex 0)
            (fun r ↦ Φ r j)) (spaceMultiPartialSpaceTime_periodic _ (hΦ j).2.1) q : ℂ))) -
        p q * ∑ k : Fin 3, (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex k)
          (fun r ↦ Φ r k)) (spaceMultiPartialSpaceTime_periodic _ (hΦ k).2.1) q : ℂ))
        ∂(torusSpaceMeasure T) =
      ∫ q, ∑ j : Fin 3, f q j * (liftPeriodicSpaceTime T (fun r ↦ Φ r j) (hΦ j).2.1 q : ℂ)
        ∂(torusSpaceMeasure T) := Iff.rfl
/-- Zero velocity and pressure solve the modified time-periodic Oseen system with zero forcing. -/
theorem isDistributionalModifiedTimePeriodicOseen_zero (T lam s : ℝ) [Fact (0 < T)] :
    IsDistributionalModifiedTimePeriodicOseen T lam s 0 0 0 :=
  ⟨locallyIntegrable_zero, locallyIntegrable_zero, locallyIntegrable_zero,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Distributional solution $(u, \mathfrak{p})$ of the rotating modified time-periodic Oseen system
$i s u + \partial_t u + \frac{2\pi}{\mathcal{T}} \mathrm{T}^{\mathrm{rot}} u - \Delta u -
\lambda \partial_1 u + \nabla \mathfrak{p} = f$, $\mathrm{div}\,u = 0$. -/
def IsDistributionalRotatingTimePeriodicOseen (T lam s : ℝ) [Fact (0 < T)]
    (f u : AddCircle T × Euclid3 → Vec3C) (p : AddCircle T × Euclid3 → ℂ) : Prop :=
  LocallyIntegrable u (torusSpaceMeasure T) ∧ LocallyIntegrable p (torusSpaceMeasure T) ∧
  LocallyIntegrable f (torusSpaceMeasure T) ∧
  (∀ φ : ℝ × Euclid3 → ℝ, ∀ hφ : IsPeriodicSpaceTimeTest T φ,
    ∫ q, ∑ k : Fin 3, u q k * (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime
      (unitMultiIndex k) φ) (spaceMultiPartialSpaceTime_periodic (unitMultiIndex k) hφ.2.1) q : ℂ)
      ∂(torusSpaceMeasure T) = 0) ∧
  ∀ Φ : ℝ × Euclid3 → Fin 3 → ℝ, ∀ hΦ : ∀ j : Fin 3, IsPeriodicSpaceTimeTest T (fun q ↦ Φ q j),
    ∫ q, ((∑ j : Fin 3, u q j *
      ((Complex.I * (s : ℂ)) * (liftPeriodicSpaceTime T (fun r ↦ Φ r j) (hΦ j).2.1 q : ℂ) -
        (liftPeriodicSpaceTime T (timePartialSpaceTime (fun r ↦ Φ r j))
          (timePartialSpaceTime_periodic (hΦ j).2.1) q : ℂ) -
        ((2 * Real.pi / T : ℝ) : ℂ) * (liftPeriodicSpaceTime T (fun r ↦
          crossE1Euclid3 (WithLp.toLp 2 (Φ r)) j) (crossE1Euclid3_periodic hΦ j) q : ℂ) +
        ((2 * Real.pi / T : ℝ) : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 q.2 k : ℝ) : ℂ) *
          (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex k) (fun r ↦ Φ r j))
            (spaceMultiPartialSpaceTime_periodic _ (hΦ j).2.1) q : ℂ)) -
        (∑ k : Fin 3, (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime
          (unitMultiIndex k + unitMultiIndex k) (fun r ↦ Φ r j))
          (spaceMultiPartialSpaceTime_periodic _ (hΦ j).2.1) q : ℂ)) +
        (lam : ℂ) * (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex 0)
          (fun r ↦ Φ r j)) (spaceMultiPartialSpaceTime_periodic _ (hΦ j).2.1) q : ℂ))) -
      p q * ∑ k : Fin 3, (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex k)
        (fun r ↦ Φ r k)) (spaceMultiPartialSpaceTime_periodic _ (hΦ k).2.1) q : ℂ))
      ∂(torusSpaceMeasure T) =
    ∫ q, ∑ j : Fin 3, f q j * (liftPeriodicSpaceTime T (fun r ↦ Φ r j) (hΦ j).2.1 q : ℂ)
      ∂(torusSpaceMeasure T)
/-- Unfolding characterization of `IsDistributionalRotatingTimePeriodicOseen`. -/
@[simp, grind =] lemma isDistributionalRotatingTimePeriodicOseen_iff {T lam s : ℝ} [Fact (0 < T)]
    {f u : AddCircle T × Euclid3 → Vec3C} {p : AddCircle T × Euclid3 → ℂ} :
    IsDistributionalRotatingTimePeriodicOseen T lam s f u p ↔
    LocallyIntegrable u (torusSpaceMeasure T) ∧ LocallyIntegrable p (torusSpaceMeasure T) ∧
    LocallyIntegrable f (torusSpaceMeasure T) ∧
    (∀ φ : ℝ × Euclid3 → ℝ, ∀ hφ : IsPeriodicSpaceTimeTest T φ,
      ∫ q, ∑ k : Fin 3, u q k * (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime
        (unitMultiIndex k) φ) (spaceMultiPartialSpaceTime_periodic (unitMultiIndex k) hφ.2.1) q : ℂ)
        ∂(torusSpaceMeasure T) = 0) ∧
    ∀ Φ : ℝ × Euclid3 → Fin 3 → ℝ, ∀ hΦ : ∀ j : Fin 3, IsPeriodicSpaceTimeTest T (fun q ↦ Φ q j),
      ∫ q, ((∑ j : Fin 3, u q j *
        ((Complex.I * (s : ℂ)) * (liftPeriodicSpaceTime T (fun r ↦ Φ r j) (hΦ j).2.1 q : ℂ) -
          (liftPeriodicSpaceTime T (timePartialSpaceTime (fun r ↦ Φ r j))
            (timePartialSpaceTime_periodic (hΦ j).2.1) q : ℂ) -
          ((2 * Real.pi / T : ℝ) : ℂ) * (liftPeriodicSpaceTime T (fun r ↦
            crossE1Euclid3 (WithLp.toLp 2 (Φ r)) j) (crossE1Euclid3_periodic hΦ j) q : ℂ) +
          ((2 * Real.pi / T : ℝ) : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 q.2 k : ℝ) : ℂ) *
            (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex k)
              (fun r ↦ Φ r j)) (spaceMultiPartialSpaceTime_periodic _ (hΦ j).2.1) q : ℂ)) -
          (∑ k : Fin 3, (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime
            (unitMultiIndex k + unitMultiIndex k) (fun r ↦ Φ r j))
            (spaceMultiPartialSpaceTime_periodic _ (hΦ j).2.1) q : ℂ)) +
          (lam : ℂ) * (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex 0)
            (fun r ↦ Φ r j)) (spaceMultiPartialSpaceTime_periodic _ (hΦ j).2.1) q : ℂ))) -
        p q * ∑ k : Fin 3, (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex k)
          (fun r ↦ Φ r k)) (spaceMultiPartialSpaceTime_periodic _ (hΦ k).2.1) q : ℂ))
        ∂(torusSpaceMeasure T) =
      ∫ q, ∑ j : Fin 3, f q j * (liftPeriodicSpaceTime T (fun r ↦ Φ r j) (hΦ j).2.1 q : ℂ)
        ∂(torusSpaceMeasure T) := Iff.rfl
/-- Zero velocity and pressure solve the rotating time-periodic Oseen system with zero forcing. -/
theorem isDistributionalRotatingTimePeriodicOseen_zero (T lam s : ℝ) [Fact (0 < T)] :
    IsDistributionalRotatingTimePeriodicOseen T lam s 0 0 0 :=
  ⟨locallyIntegrable_zero, locallyIntegrable_zero, locallyIntegrable_zero,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private noncomputable abbrev oseenLhs (T lam om s : ℝ)
    (u : AddCircle T × Euclid3 → Vec3C) (p : AddCircle T × Euclid3 → ℂ)
    (Φ : ℝ × Euclid3 → Fin 3 → ℝ) (hΦ : ∀ j : Fin 3, IsPeriodicSpaceTimeTest T (fun q ↦ Φ q j))
    (q : AddCircle T × Euclid3) : ℂ :=
  (∑ j : Fin 3, u q j * ((Complex.I * (s : ℂ)) * lTest T _ (hΦ j) q - lTime T _ (hΦ j) q -
    (om : ℂ) * lCross T Φ hΦ j q + (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 q.2 k : ℝ) : ℂ) *
      lSpace T (unitMultiIndex k) _ (hΦ j) q) -
    (∑ k : Fin 3, lSpace T (unitMultiIndex k + unitMultiIndex k) _ (hΦ j) q) +
    (lam : ℂ) * lSpace T (unitMultiIndex 0) _ (hΦ j) q)) -
  p q * ∑ k : Fin 3, lSpace T (unitMultiIndex k) _ (hΦ k) q
private def IsDistOseenAux (T lam om s : ℝ) [Fact (0 < T)]
    (f u : AddCircle T × Euclid3 → Vec3C) (p : AddCircle T × Euclid3 → ℂ) : Prop :=
  LocallyIntegrable u (torusSpaceMeasure T) ∧ LocallyIntegrable p (torusSpaceMeasure T) ∧
  LocallyIntegrable f (torusSpaceMeasure T) ∧
  (∀ φ hφ, ∫ q, ∑ k : Fin 3, u q k * lSpace T (unitMultiIndex k) φ hφ q ∂(torusSpaceMeasure T) =
    0) ∧
  ∀ Φ hΦ, ∫ q, oseenLhs T lam om s u p Φ hΦ q ∂(torusSpaceMeasure T) =
    ∫ q, ∑ j : Fin 3, f q j * lTest T _ (hΦ j) q ∂(torusSpaceMeasure T)
private lemma modified_iff_aux {T lam s : ℝ} [Fact (0 < T)] {f u : AddCircle T × Euclid3 → Vec3C}
    {p : AddCircle T × Euclid3 → ℂ} :
    IsDistributionalModifiedTimePeriodicOseen T lam s f u p ↔ IsDistOseenAux T lam 0 s f u p := by
  simp [IsDistOseenAux, oseenLhs]

end DistributionalTimePeriodicOseen

/-! ### Positive and Negative Non-Degeneracy Witnesses -/

section Witnesses

/-- A non-a.e.-zero stationary profile on $\mathbb{R}^3$ is non-a.e.-zero on torus-space. -/
lemma stationary_not_ae_zero_of_univ {E : Type*} [NormedAddCommGroup E] (T : ℝ) [Fact (0 < T)]
    {u₀ : Euclid3 → E} (hne : ¬ (u₀ =ᵐ[volume.restrict (Set.univ : Set Euclid3)] 0)) :
    ¬ ((fun p : AddCircle T × Euclid3 ↦ u₀ p.2) =ᵐ[torusSpaceMeasure T] 0) := by
  intro hae
  have hprod0 : torusSpaceMeasure T
      ((Set.univ : Set (AddCircle T)) ×ˢ {x : Euclid3 | u₀ x ≠ 0}) = 0 :=
    measure_mono_null (fun _ hp ↦ hp.2) (ae_iff.mp hae)
  rw [torusSpaceMeasure_prod, measure_univ, one_mul] at hprod0
  exact hne (by rw [Measure.restrict_univ]; exact ae_iff.mpr hprod0)
/-- Non-degenerate positive witness for `MemMixedTorusSpaceLp`. -/
theorem exists_not_ae_zero_memMixedTorusSpaceLp (T q r : ℝ) [Fact (0 < T)] :
    ∃ w : AddCircle T × Euclid3 → ℂ,
      ¬ (w =ᵐ[torusSpaceMeasure T] 0) ∧ MemMixedTorusSpaceLp T q r w := by
  obtain ⟨χ, hχ, hχ_ne, _⟩ :=
    exists_smoothBump_partialDeriv_not_ae_zero (Ω := Set.univ) isOpen_univ ⟨0, Set.mem_univ 0⟩
  exact ⟨fun p ↦ (χ p.2 : ℂ),
    stationary_not_ae_zero_of_univ T (fun hae ↦ hχ_ne (hae.mono fun _ hx ↦
      Complex.ofReal_eq_zero.mp hx)),
    memMixedTorusSpaceLp_of_stationary T q ((Complex.continuous_ofReal.comp
      hχ.2.1.continuous).memLp_of_hasCompactSupport (hχ.1.comp_left Complex.ofReal_zero))⟩
/-- Non-degenerate negative witness for `MemMixedTorusSpaceLp` ($0 < r$). -/
theorem not_memMixedTorusSpaceLp_const_one (T q : ℝ) [Fact (0 < T)] {r : ℝ} (hr : 0 < r) :
    ¬ MemMixedTorusSpaceLp T q r (fun _ : AddCircle T × Euclid3 ↦ (1 : ℂ)) := by
  intro hmem
  have : NeBot (ae (@AddCircle.haarAddCircle T _)) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  obtain ⟨_, ht₀⟩ := hmem.2.1.exists
  have hvol : (volume : Measure Euclid3) Set.univ = ⊤ := measure_univ_of_isAddLeftInvariant volume
  have heq := eLpNorm_const (μ := (volume : Measure Euclid3)) (1 : ℂ)
    (ENNReal.ofReal_pos.mpr hr).ne' (fun h0 ↦ by
      have htop := congrArg (fun ν : Measure Euclid3 ↦ ν Set.univ) h0; simp [hvol] at htop)
  rw [hvol, ENNReal.top_rpow_of_pos (one_div_pos.mpr
      (ENNReal.toReal_pos (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top)),
    ENNReal.mul_top (eNorm_ne_zero.mpr one_ne_zero)] at heq
  exact ht₀.eLpNorm_ne_top heq
/-- Non-degenerate positive witness for `IsPeriodicSpaceTimeTest`. -/
theorem exists_nonzero_isPeriodicSpaceTimeTest (T : ℝ) :
    ∃ φ : ℝ × Euclid3 → ℝ, φ ≠ 0 ∧ IsPeriodicSpaceTimeTest T φ := by
  obtain ⟨χ, hχ_d, -, hχ_one, -, hχ_sub⟩ :=
    isCompact_singleton.exists_contDiff_cutoff (Metric.isOpen_ball (x := (0 : Euclid3)) (ε := 1))
      (Set.singleton_subset_iff.mpr (Metric.mem_ball_self zero_lt_one))
  exact ⟨fun p ↦ χ p.2, fun h0 ↦ by
      have h1 : χ 0 = 1 := interior_subset (hχ_one rfl)
      linarith [show χ 0 = 0 from congrFun h0 (0, 0)],
    hχ_d.comp contDiff_snd, fun _ _ ↦ rfl, 1, zero_lt_one, fun _ x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [show ‖x‖ < 1 by simpa using hχ_sub hm]⟩
/-- Non-degenerate negative witness for `IsPeriodicSpaceTimeTest` ($\mathcal{T} > 0$). -/
theorem not_isPeriodicSpaceTimeTest_fst {T : ℝ} (hT : 0 < T) :
    ¬ IsPeriodicSpaceTimeTest T (fun p : ℝ × Euclid3 ↦ p.1) := fun h ↦ by linarith [h.2.1 0 0]

/-- Time-independent bump test with nonzero integral and vanishing first-derivative integrals. -/
lemma exists_pos_spatial_bump_test (T : ℝ) [Fact (0 < T)] :
    ∃ (χ : Euclid3 → ℝ) (hφ : IsPeriodicSpaceTimeTest T (fun p ↦ χ p.2)),
      ∫ p, (liftPeriodicSpaceTime T (fun q ↦ χ q.2) hφ.periodic p : ℂ)
        ∂(torusSpaceMeasure T) ≠ 0 ∧
      ∀ k : Fin 3, ∫ p, (liftPeriodicSpaceTime T
        (spaceMultiPartialSpaceTime (unitMultiIndex k) (fun q ↦ χ q.2))
        (spaceMultiPartialSpaceTime_periodic (unitMultiIndex k) hφ.periodic) p : ℂ)
        ∂(torusSpaceMeasure T) = 0 := by
  obtain ⟨χ, hχ_d, hχ_range, hχ_one, hχ_s, hχ_sub⟩ :=
    isCompact_singleton.exists_contDiff_cutoff (Metric.isOpen_ball (x := (0 : Euclid3)) (ε := 1))
      (Set.singleton_subset_iff.mpr (Metric.mem_ball_self zero_lt_one))
  have hφ : IsPeriodicSpaceTimeTest T (fun p : ℝ × Euclid3 ↦ χ p.2) :=
    ⟨hχ_d.comp contDiff_snd, fun _ _ ↦ rfl, 1, zero_lt_one, fun _ x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [show ‖x‖ < 1 by simpa using hχ_sub hm]⟩
  have hint_χ : Integrable χ volume := hχ_d.continuous.integrable_of_hasCompactSupport hχ_s
  obtain ⟨r, hr, hb⟩ := Metric.continuousAt_iff.mp (hχ_d.continuous.continuousAt (x := 0))
    (1 / 2) (by norm_num)
  have hpos_χ : 0 < ∫ x, χ x := by
    have hge : (1 / 2 : ℝ) * (volume (Metric.ball (0 : Euclid3) r)).toReal ≤ ∫ x, χ x :=
      (show (1 / 2 : ℝ) * (volume (Metric.ball (0 : Euclid3) r)).toReal =
          ∫ _ in Metric.ball (0 : Euclid3) r, (1 / 2 : ℝ) by simp [Measure.real, mul_comm]).trans_le
        ((setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
            hint_χ.integrableOn Metric.isOpen_ball.measurableSet fun x hx ↦ by
              have hd := hb hx; rw [Real.dist_eq, interior_subset (hχ_one rfl)] at hd
              linarith [abs_lt.mp hd]).trans
          ((setIntegral_mono_set hint_χ.integrableOn (Eventually.of_forall fun x ↦
            (hχ_range ⟨x, rfl⟩).1) (Set.subset_univ _).eventuallySubset).trans_eq
            (Measure.restrict_univ ▸ rfl)))
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (ENNReal.toReal_pos (Metric.measure_ball_pos (volume : Measure Euclid3) (0 : Euclid3) hr).ne'
        (measure_ball_lt_top (μ := (volume : Measure Euclid3)) (x := (0 : Euclid3)) (r := r)).ne)]
  refine ⟨χ, hφ, fun heq ↦ ?_, fun k ↦ ?_⟩
  · rw [show ∫ p, lTest T (fun q ↦ χ q.2) hφ p ∂(torusSpaceMeasure T) = Complex.ofReal
        (∫ p, liftPeriodicSpaceTime T (fun q ↦ χ q.2) hφ.periodic p ∂(torusSpaceMeasure T)) from
      integral_ofReal, Complex.ofReal_eq_zero,
      show liftPeriodicSpaceTime T (fun q : ℝ × Euclid3 ↦ χ q.2) hφ.periodic =
        fun p : AddCircle T × Euclid3 ↦ (1 : ℝ) * χ p.2 from by
        ext ⟨t, x⟩; obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t; simp,
      torusSpaceMeasure_def, integral_prod_mul (f := fun _ : AddCircle T ↦ (1 : ℝ)) (g := χ)] at heq
    simp at heq; linarith
  · have h0 : ∫ x : Euclid3, partialDerivReal k χ x = 0 := by
      simpa [Measure.restrict_univ] using
        setIntegral_partialDeriv_eq_zero_of_isSmoothCompactSupportedOn
          (U := Set.univ) (φ := χ) ⟨hχ_s, hχ_d, Set.subset_univ _⟩ k
    rw [show (fun p ↦ lSpace T (unitMultiIndex k) (fun q ↦ χ q.2) hφ p) =
        fun p ↦ (1 : ℂ) * (partialDerivReal k χ p.2 : ℂ) from by
        ext ⟨t, x⟩; obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
        simp [spaceMultiPartialSpaceTime_apply],
      torusSpaceMeasure_def, integral_prod_mul (f := fun _ : AddCircle T ↦ (1 : ℂ))
        (g := fun x ↦ (partialDerivReal k χ x : ℂ)),
      show ∫ x : Euclid3, (partialDerivReal k χ x : ℂ) =
        Complex.ofReal (∫ x, partialDerivReal k χ x) from integral_ofReal, h0,
      Complex.ofReal_zero, mul_zero]
/-- Existence of an $e_1$-directed periodic vector test field with nonzero pairing against $e_1$. -/
lemma exists_e1_bump_periodic_test (T : ℝ) [Fact (0 < T)] :
    ∃ (Φ : ℝ × Euclid3 → Fin 3 → ℝ)
      (hΦ : ∀ j : Fin 3, IsPeriodicSpaceTimeTest T (fun p ↦ Φ p j)),
      ∫ q, ∑ j : Fin 3, (EuclideanSpace.single (0 : Fin 3) (1 : ℂ) : Vec3C) j *
          (liftPeriodicSpaceTime T (fun r ↦ Φ r j) (hΦ j).periodic q : ℂ)
        ∂(torusSpaceMeasure T) ≠ 0 := by
  obtain ⟨χ, hφ, hne, _⟩ := exists_pos_spatial_bump_test T
  let Φ : ℝ × Euclid3 → Fin 3 → ℝ := fun p j ↦ if j = 0 then χ p.2 else 0
  have hΦ (j : Fin 3) : IsPeriodicSpaceTimeTest T (fun p ↦ Φ p j) := by
    fin_cases j
    · simpa [Φ] using hφ
    · simpa [Φ, Pi.zero_def] using isPeriodicSpaceTimeTest_zero T
    · simpa [Φ, Pi.zero_def] using isPeriodicSpaceTimeTest_zero T
  refine ⟨Φ, hΦ, fun heq ↦ hne ?_⟩
  have h1' : ∀ q : AddCircle T × Euclid3, ∑ j : Fin 3,
      (EuclideanSpace.single (0 : Fin 3) (1 : ℂ) : Vec3C) j * lTest T _ (hΦ j) q =
      lTest T (fun r ↦ χ r.2) hφ q := fun ⟨q1, _⟩ ↦ by
    obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective q1; rw [Fin.sum_univ_three]; simp [Φ]
  rwa [← integral_congr_ae (Eventually.of_forall h1')]

private lemma hasComplexMultiIndexWeakDeriv_ofReal_contDiff (α : Fin 3 → ℕ) {χ : Euclid3 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) :
    HasComplexMultiIndexWeakDeriv Set.univ α (fun x ↦ (χ x : ℂ))
      (fun x ↦ (multiIndexPartialDeriv α χ x : ℂ)) :=
  ⟨(hasMultiIndexWeakDeriv_of_contDiff (Ω := Set.univ) α hχ).congr_ae
      (EventuallyEq.of_eq (funext fun _ ↦ by simp)) (EventuallyEq.of_eq (funext fun _ ↦ by simp)),
    (hasMultiIndexWeakDeriv_zero_fun Set.univ α).congr_ae
      (EventuallyEq.of_eq (funext fun _ ↦ by simp)) (EventuallyEq.of_eq (funext fun _ ↦ by simp))⟩
private lemma smoothBump_gradScalar_data (T : ℝ) [Fact (0 < T)] {χ : Euclid3 → ℝ}
    (hχ : IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) χ) :
    let Dp₀ : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (partialDerivReal k χ x : ℂ)
    Continuous (fun x ↦ (χ x : ℂ)) ∧ Continuous Dp₀ ∧
      HasSpaceTimeSpatialGradScalar T (fun q ↦ (χ q.2 : ℂ)) (fun q ↦ Dp₀ q.2) := by
  intro Dp₀
  have hp_c : Continuous (fun x ↦ (χ x : ℂ)) := Complex.continuous_ofReal.comp hχ.2.1.continuous
  have hDp_c : Continuous Dp₀ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
    Complex.continuous_ofReal.comp (contDiff_partialDerivReal k hχ.2.1).continuous)
  exact ⟨hp_c, hDp_c, hasSpaceTimeSpatialGradScalar_of_stationary T
    (hp_c.integrable_of_hasCompactSupport (hχ.1.comp_left Complex.ofReal_zero))
    (hDp_c.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      hχ.1.isCompact fun x hx ↦ by
        rw [Function.mem_support] at hx; by_contra hnot; apply hx; ext k
        exact Complex.ofReal_eq_zero.mpr (image_eq_zero_of_notMem_tsupport fun hm ↦
          hnot (tsupport_partialDerivReal_subset k χ hm)))) fun k ↦ by
      simpa [Dp₀] using hasComplexMultiIndexWeakDeriv_ofReal_contDiff (unitMultiIndex k) hχ.2.1⟩

/-- Non-degenerate positive witness for `HasSpaceTimeSpatialWeakDeriv`. -/
theorem exists_not_ae_zero_hasSpaceTimeSpatialWeakDeriv (T : ℝ) [Fact (0 < T)] (α : Fin 3 → ℕ) :
    ∃ u w : AddCircle T × Euclid3 → ℂ,
      ¬ (u =ᵐ[torusSpaceMeasure T] 0) ∧ HasSpaceTimeSpatialWeakDeriv T α u w := by
  obtain ⟨χ, hχ, hχ_ne, _⟩ :=
    exists_smoothBump_partialDeriv_not_ae_zero (Ω := Set.univ) isOpen_univ ⟨0, Set.mem_univ 0⟩
  exact ⟨fun p ↦ (χ p.2 : ℂ), fun p ↦ (multiIndexPartialDeriv α χ p.2 : ℂ),
    stationary_not_ae_zero_of_univ T (fun hae ↦ hχ_ne (hae.mono fun _ hx ↦
      Complex.ofReal_eq_zero.mp hx)),
    hasSpaceTimeSpatialWeakDeriv_of_stationary T α
      ((Complex.continuous_ofReal.comp hχ.2.1.continuous).integrable_of_hasCompactSupport
        (hχ.1.comp_left Complex.ofReal_zero))
      ((Complex.continuous_ofReal.comp (hχ.multiIndexPartialDeriv α).2.1.continuous)
        |>.integrable_of_hasCompactSupport ((hχ.multiIndexPartialDeriv α).1.comp_left
          Complex.ofReal_zero)) (hasComplexMultiIndexWeakDeriv_ofReal_contDiff α hχ.2.1)⟩
/-- Non-degenerate negative witness for `HasSpaceTimeSpatialWeakDeriv`. -/
theorem not_hasSpaceTimeSpatialWeakDeriv_const_one (T : ℝ) [Fact (0 < T)] :
    ¬ HasSpaceTimeSpatialWeakDeriv T (unitMultiIndex 0) (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro hw; obtain ⟨χ, hφ, hne, hzero⟩ := exists_pos_spatial_bump_test T
  have heq := hw.2.2 (fun p ↦ χ p.2) hφ
  simp only [one_mul, hzero 0, multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul] at heq
  exact hne (neg_eq_zero.mp heq.symm)
/-- Non-degenerate positive witness for `HasSpaceTimeSpatialGradScalar`. -/
theorem exists_not_ae_zero_hasSpaceTimeSpatialGradScalar (T : ℝ) [Fact (0 < T)] :
    ∃ (p : AddCircle T × Euclid3 → ℂ) (Dp : AddCircle T × Euclid3 → Vec3C),
      ¬ (p =ᵐ[torusSpaceMeasure T] 0) ∧ ¬ (Dp =ᵐ[torusSpaceMeasure T] 0) ∧
      HasSpaceTimeSpatialGradScalar T p Dp := by
  obtain ⟨χ, hχ, hχ_ne, hd_ne⟩ :=
    exists_smoothBump_partialDeriv_not_ae_zero (Ω := Set.univ) isOpen_univ ⟨0, Set.mem_univ 0⟩
  let Dp₀ : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (partialDerivReal k χ x : ℂ)
  exact ⟨fun q ↦ (χ q.2 : ℂ), fun q ↦ Dp₀ q.2,
    stationary_not_ae_zero_of_univ T (fun hae ↦ hχ_ne (hae.mono fun _ hx ↦
      Complex.ofReal_eq_zero.mp hx)),
    stationary_not_ae_zero_of_univ T (fun hae ↦ hd_ne 0 (hae.mono fun _ hx ↦
      Complex.ofReal_eq_zero.mp (by simpa [Dp₀] using congrArg (fun v : Vec3C ↦ v 0) hx))),
    (smoothBump_gradScalar_data T hχ).2.2⟩
/-- Non-degenerate negative witness for `HasSpaceTimeSpatialGradScalar`. -/
theorem not_hasSpaceTimeSpatialGradScalar_const_one (T : ℝ) [Fact (0 < T)] :
    ¬ HasSpaceTimeSpatialGradScalar T (fun _ ↦ 1) (fun _ ↦ EuclideanSpace.single 0 1) :=
  fun h ↦ not_hasSpaceTimeSpatialWeakDeriv_const_one T (by simpa using h 0)
/-- Non-degenerate positive witness for `HasSpaceTimeSpatialHessVec`. -/
theorem exists_not_ae_zero_hasSpaceTimeSpatialHessVec (T : ℝ) [Fact (0 < T)] :
    ∃ (u : AddCircle T × Euclid3 → Vec3C) (Du : AddCircle T × Euclid3 → Mat3C)
      (D2u : AddCircle T × Euclid3 → Hess3C),
      ¬ (u =ᵐ[torusSpaceMeasure T] 0) ∧ HasSpaceTimeSpatialHessVec T u Du D2u := by
  obtain ⟨v, hv_ne, hv⟩ :=
    exists_not_ae_zero_isSmoothCompactVec3TestOn (Ω := Set.univ) isOpen_univ ⟨0, Set.mem_univ 0⟩
  obtain ⟨hv_1, hdv_1, hd2v_1⟩ := memLp_of_isSmoothCompactVec3TestOn_lp (U := Set.univ) hv 1
  rw [Measure.restrict_univ] at hv_1 hdv_1 hd2v_1
  exact ⟨fun q ↦ v q.2, fun q ↦ classicalGradVec3C v q.2, fun q ↦ classicalHessVec3C v q.2,
    stationary_not_ae_zero_of_univ T hv_ne,
    hasSpaceTimeSpatialHessVec_of_stationary T (memLp_one_iff_integrable.mp hv_1)
      (memLp_one_iff_integrable.mp hdv_1) (memLp_one_iff_integrable.mp hd2v_1)
      (hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn hv)⟩
/-- Non-degenerate negative witness for `HasSpaceTimeSpatialHessVec`. -/
theorem not_hasSpaceTimeSpatialHessVec_zero_const (T : ℝ) [Fact (0 < T)] :
    ¬ HasSpaceTimeSpatialHessVec T 0 0 (fun _ ↦ EuclideanSpace.single (0, 0, 0) 1) := by
  intro h; obtain ⟨χ, hφ, hne, _⟩ := exists_pos_spatial_bump_test T
  have heq := (h.2 0 0 0).2.2.2 (fun p ↦ χ p.2) hφ
  simp only [Pi.zero_apply, WithLp.ofLp_zero, zero_mul, integral_zero, PiLp.single_apply,
    ite_true, one_mul, multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul] at heq
  exact hne (neg_eq_zero.mp heq.symm)
/-- Non-degenerate positive witness for `HasWeakShiftedTimeDerivVec`. -/
theorem exists_not_ae_zero_hasWeakShiftedTimeDerivVec (T s : ℝ) [Fact (0 < T)] :
    ∃ u W : AddCircle T × Euclid3 → Vec3C,
      ¬ (u =ᵐ[torusSpaceMeasure T] 0) ∧ HasWeakShiftedTimeDerivVec T s u W := by
  obtain ⟨v, hv_ne, hv⟩ :=
    exists_not_ae_zero_isSmoothCompactVec3TestOn (Ω := Set.univ) isOpen_univ ⟨0, Set.mem_univ 0⟩
  obtain ⟨hv_1, _, _⟩ := memLp_of_isSmoothCompactVec3TestOn_lp (U := Set.univ) hv 1
  rw [Measure.restrict_univ] at hv_1
  exact ⟨fun p ↦ v p.2, fun p ↦ (Complex.I * (s : ℂ)) • v p.2,
    stationary_not_ae_zero_of_univ T hv_ne,
    hasWeakShiftedTimeDerivVec_of_stationary T s (memLp_one_iff_integrable.mp hv_1)⟩
/-- Non-degenerate negative witness for `HasWeakShiftedTimeDerivVec`. -/
theorem not_hasWeakShiftedTimeDerivVec_zero_const (T s : ℝ) [Fact (0 < T)] :
    ¬ HasWeakShiftedTimeDerivVec T s 0 (fun _ ↦ EuclideanSpace.single 0 1) := by
  intro h; obtain ⟨χ, hφ, hne, _⟩ := exists_pos_spatial_bump_test T
  have heq := h.2.2 0 (fun p ↦ χ p.2) hφ
  simp only [Pi.zero_apply, WithLp.ofLp_zero, zero_mul, integral_zero, PiLp.single_apply,
    ite_true, one_mul] at heq; exact hne heq.symm

/-- Vanishing space-time integral of a continuous stationary field against $\partial_t \Phi$. -/
lemma integral_sum_cont_mul_timePartial_eq_zero {T : ℝ} [Fact (0 < T)] {v : Euclid3 → Vec3C}
    (hv_cont : Continuous v) {Φ : ℝ × Euclid3 → Fin 3 → ℝ}
    (hΦ : ∀ j : Fin 3, IsPeriodicSpaceTimeTest T (fun p ↦ Φ p j)) :
    ∫ p, (∑ j : Fin 3, v p.2 j *
      (liftPeriodicSpaceTime T (timePartialSpaceTime (fun q ↦ Φ q j))
        (timePartialSpaceTime_periodic (hΦ j).periodic) p : ℂ)) ∂(torusSpaceMeasure T) = 0 := by
  have hi (j : Fin 3) : Integrable (fun p ↦ v p.2 j * lTime T _ (hΦ j) p) (torusSpaceMeasure T) :=
    integrable_loc_mul_timePartial
      (((PiLp.continuous_apply 2 _ j).comp hv_cont).comp continuous_snd).locallyIntegrable (hΦ j)
  rw [integral_finsetSum _ fun j _ ↦ hi j]
  exact Finset.sum_eq_zero fun j _ ↦
    integral_stationary_mul_timePartial_eq_zero (g := fun x ↦ v x j) (hΦ j) (hi j)

private lemma continuous_of_isSmoothCompactVec3TestOn {Ω : Set Euclid3} {v : Euclid3 → Vec3C}
    (hv : IsSmoothCompactVec3TestOn Ω v) :
    Continuous v ∧ Continuous (classicalGradVec3C v) ∧ Continuous (classicalHessVec3C v) := by
  have mkC {a b : Euclid3 → ℝ} (ha : Continuous a) (hb : Continuous b) :
      Continuous (fun x ↦ (a x : ℂ) + Complex.I * (b x : ℂ)) :=
    (Complex.continuous_ofReal.comp ha).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hb))
  refine ⟨(show v = fun x ↦ WithLp.toLp 2 fun j ↦ ((v x j).re : ℂ) + Complex.I * ((v x j).im : ℂ)
      from by ext x j; apply Complex.ext <;> simp) ▸ (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ mkC (hv j).1.2.1.continuous (hv j).2.2.1.continuous),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun jk ↦
      mkC ((hv jk.1).1.partialDerivReal jk.2).2.1.continuous
        ((hv jk.1).2.partialDerivReal jk.2).2.1.continuous),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun jkl ↦
      mkC ((hv jkl.1).1.multiIndexPartialDeriv _).2.1.continuous
        ((hv jkl.1).2.multiIndexPartialDeriv _).2.1.continuous)⟩
private lemma integrable_sign_mul_test {T : ℝ} [Fact (0 < T)] {w : AddCircle T × Euclid3 → ℂ}
    (hw : LocallyIntegrable w (torusSpaceMeasure T)) (c : ℂ) {φ : ℝ × Euclid3 → ℝ}
    (hφ : IsPeriodicSpaceTimeTest T φ) :
    Integrable (fun q ↦ (c * w q) * lTest T φ hφ q) (torusSpaceMeasure T) := by
  simpa only [mul_assoc] using (integrable_loc_mul_test hw hφ).const_mul c
private lemma integral_finsetSum_spaceDeriv_eq {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]
    {u w : ι → AddCircle T × Euclid3 → ℂ} {α : ι → Fin 3 → ℕ} {φ : ι → ℝ × Euclid3 → ℝ}
    (hφ : ∀ i, IsPeriodicSpaceTimeTest T (φ i))
    (hd : ∀ i, HasSpaceTimeSpatialWeakDeriv T (α i) (u i) (w i)) :
    ∫ q, ∑ i, u i q * lSpace T (α i) (φ i) (hφ i) q ∂(torusSpaceMeasure T) =
      ∫ q, ∑ i, ((-1 : ℂ) ^ multiIndexAbs (α i) * w i q) * lTest T (φ i) (hφ i) q
        ∂(torusSpaceMeasure T) := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_loc_mul_spacePartial (α i) (hd i).1 (hφ i),
    integral_finsetSum _ fun i _ ↦ integrable_sign_mul_test (hd i).2.1 _ (hφ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hd i).2.2 (φ i) (hφ i), ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private lemma hasSpaceTimeSpatialWeakDeriv_mul_crossE1 (T : ℝ) [Fact (0 < T)]
    {v : Euclid3 → Vec3C} (hv : IsSmoothCompactVec3TestOn (Set.univ : Set Euclid3) v)
    (j k : Fin 3) :
    HasSpaceTimeSpatialWeakDeriv T (unitMultiIndex k)
      (fun p ↦ v p.2 j * (crossE1Euclid3 p.2 k : ℂ))
      (fun p ↦ classicalGradVec3C v p.2 (j, k) * (crossE1Euclid3 p.2 k : ℂ)) := by
  obtain ⟨hv_c, hdv_c, _⟩ := continuous_of_isSmoothCompactVec3TestOn hv
  have hcx_diff : ContDiff ℝ ∞ (fun x : Euclid3 ↦ crossE1Euclid3 x k) := by
    fin_cases k
    · exact contDiff_const
    · exact ((EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff).neg
    · exact (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff
  have hcx_dk (x : Euclid3) : partialDerivReal k (fun y ↦ crossE1Euclid3 y k) x = 0 := by
    fin_cases k
    · exact congrFun (partialDerivReal_const 0 0) x
    · have h := (-(EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)).hasFDerivAt (x := x)
      change (fderiv ℝ (fun y : Euclid3 ↦ (-(EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)) y)
        x) (EuclideanSpace.single 1 1) = 0; rw [h.fderiv]; simp
    · have h := (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ).hasFDerivAt (x := x)
      change (fderiv ℝ (fun y : Euclid3 ↦ (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ) y) x)
        (EuclideanSpace.single 2 1) = 0; rw [h.fderiv]; simp
  have hd_prod (f : Euclid3 → ℝ) (hf : ContDiff ℝ ∞ f) (x : Euclid3) :
      multiIndexPartialDeriv (unitMultiIndex k) (fun y ↦ f y * crossE1Euclid3 y k) x =
      partialDerivReal k f x * crossE1Euclid3 x k := by
    rw [multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_apply,
      fderiv_fun_mul (hf.differentiable (by simp) x) (hcx_diff.differentiable (by simp) x)]
    have h0k := hcx_dk x; rw [partialDerivReal_apply] at h0k
    simp [partialDerivReal_apply, h0k, mul_comm]
  have hcs {f : Euclid3 → ℂ} (hr : HasCompactSupport fun x ↦ (f x).re)
      (hi : HasCompactSupport fun x ↦ (f x).im) : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (hr.isCompact.union hi.isCompact) fun x hx ↦ by
      by_contra hnot; rw [Set.mem_union, not_or] at hnot
      exact hx (Complex.ext (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (f y).re) hnot.1)
        (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (f y).im) hnot.2))
  have hre : (fun x ↦ (classicalGradVec3C v x (j, k)).re) =
      partialDerivReal k (fun x ↦ (v x j).re) := by ext x; simp [classicalGradVec3C_apply]
  have him : (fun x ↦ (classicalGradVec3C v x (j, k)).im) =
      partialDerivReal k (fun x ↦ (v x j).im) := by ext x; simp [classicalGradVec3C_apply]
  refine hasSpaceTimeSpatialWeakDeriv_of_stationary T (unitMultiIndex k)
    ((((PiLp.continuous_apply 2 _ j).comp hv_c).mul (continuous_crossE1Euclid3_coord k))
      |>.integrable_of_hasCompactSupport (hcs (hv j).1.1 (hv j).2.1).mul_right)
    ((((PiLp.continuous_apply 2 _ (j, k)).comp hdv_c).mul (continuous_crossE1Euclid3_coord k))
      |>.integrable_of_hasCompactSupport (hcs (hre ▸ ((hv j).1.partialDerivReal k).1)
        (him ▸ ((hv j).2.partialDerivReal k).1)).mul_right)
    ⟨(hasMultiIndexWeakDeriv_of_contDiff (Ω := Set.univ) (unitMultiIndex k)
        ((hv j).1.2.1.mul hcx_diff)).congr_ae (EventuallyEq.of_eq (funext fun _ ↦ by simp))
        (EventuallyEq.of_eq (funext fun x ↦ by
          rw [hd_prod _ (hv j).1.2.1 x]; simp [classicalGradVec3C_apply])),
      (hasMultiIndexWeakDeriv_of_contDiff (Ω := Set.univ) (unitMultiIndex k)
        ((hv j).2.2.1.mul hcx_diff)).congr_ae (EventuallyEq.of_eq (funext fun _ ↦ by simp))
        (EventuallyEq.of_eq (funext fun x ↦ by
          rw [hd_prod _ (hv j).2.2.1 x]; simp [classicalGradVec3C_apply]))⟩

private lemma stationary_rotational_time_pairing (T om s : ℝ) [Fact (0 < T)] {v : Euclid3 → Vec3C}
    (hv : IsSmoothCompactVec3TestOn (Set.univ : Set Euclid3) v)
    (Φ : ℝ × Euclid3 → Fin 3 → ℝ) (hΦ : ∀ j : Fin 3, IsPeriodicSpaceTimeTest T (fun p ↦ Φ p j)) :
    ∫ p, (∑ j : Fin 3, v p.2 j *
        ((Complex.I * (s : ℂ)) * lTest T _ (hΦ j) p - lTime T _ (hΦ j) p -
          (om : ℂ) * lCross T Φ hΦ j p +
          (om : ℂ) * ∑ k : Fin 3, ((crossE1Euclid3 p.2 k : ℝ) : ℂ) *
            lSpace T (unitMultiIndex k) _ (hΦ j) p)) ∂(torusSpaceMeasure T) =
      ∫ p, ∑ j : Fin 3, ((Complex.I * (s : ℂ)) • v p.2 +
          (om : ℂ) • rotationalDriftVal p.2 (v p.2) (classicalGradVec3C v p.2)) j *
        lTest T _ (hΦ j) p ∂(torusSpaceMeasure T) := by
  obtain ⟨hv_c, _, _⟩ := continuous_of_isSmoothCompactVec3TestOn hv
  have hd_jk (jk : Fin 3 × Fin 3) :=
    (hasSpaceTimeSpatialWeakDeriv_mul_crossE1 T hv jk.1 jk.2).smul (om : ℂ)
  let T₁ : AddCircle T × Euclid3 → ℂ := fun p ↦ ∑ j : Fin 3,
    ((Complex.I * (s : ℂ)) * v p.2 j + (om : ℂ) * crossE1Vec3C (v p.2) j) * lTest T _ (hΦ j) p
  let T₂ : AddCircle T × Euclid3 → ℂ := fun p ↦ ∑ j : Fin 3, v p.2 j * lTime T _ (hΦ j) p
  let T₃ : AddCircle T × Euclid3 → ℂ := fun p ↦ ∑ jk : Fin 3 × Fin 3,
    ((om : ℂ) • fun q : AddCircle T × Euclid3 ↦ v q.2 jk.1 * (crossE1Euclid3 q.2 jk.2 : ℂ)) p *
      lSpace T (unitMultiIndex jk.2) _ (hΦ jk.1) p
  have hT₁_i : Integrable T₁ (torusSpaceMeasure T) := integrable_finsetSum _ fun j _ ↦
    integrable_loc_mul_test ((((continuous_const.mul ((PiLp.continuous_apply 2 _ j).comp hv_c)).add
      (continuous_const.mul ((PiLp.continuous_apply 2 _ j).comp (continuous_crossE1Vec3C.comp
        hv_c)))).comp continuous_snd).locallyIntegrable) (hΦ j)
  have hT₂_i : Integrable T₂ (torusSpaceMeasure T) := integrable_finsetSum _ fun j _ ↦
    integrable_loc_mul_timePartial
      (locallyIntegrable_coord (hv_c.comp continuous_snd).locallyIntegrable j) (hΦ j)
  have hT₃_i : Integrable T₃ (torusSpaceMeasure T) := integrable_finsetSum _ fun jk _ ↦
    integrable_loc_mul_spacePartial (unitMultiIndex jk.2) (hd_jk jk).1 (hΦ jk.1)
  refine (integral_congr_ae (g := fun p ↦ T₁ p - T₂ p + T₃ p) (Eventually.of_forall fun ⟨t, _⟩ ↦ by
    obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
    simp only [T₁, T₂, T₃, lCross, lTest, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Fin.sum_univ_three, liftPeriodicSpaceTime_coe, crossE1Euclid3_zero, crossE1Euclid3_one,
      crossE1Euclid3_two, crossE1Vec3C_zero, crossE1Vec3C_one, crossE1Vec3C_two,
      Complex.ofReal_zero, Complex.ofReal_neg]; ring)).trans ?_
  rw [integral_add (f := fun p ↦ T₁ p - T₂ p) (hT₁_i.sub hT₂_i) hT₃_i, integral_sub hT₁_i hT₂_i,
    show ∫ p, T₂ p ∂(torusSpaceMeasure T) = 0 from
      integral_sum_cont_mul_timePartial_eq_zero hv_c hΦ,
    sub_zero, integral_finsetSum_spaceDeriv_eq (fun jk : Fin 3 × Fin 3 ↦ hΦ jk.1) hd_jk,
    ← integral_add hT₁_i (integrable_finsetSum Finset.univ fun jk : Fin 3 × Fin 3 ↦ fun _ ↦
      integrable_sign_mul_test (hd_jk jk).2.1 ((-1 : ℂ) ^ multiIndexAbs (unitMultiIndex jk.2))
        (hΦ jk.1))]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [T₁, Fintype.sum_prod_type, Fin.sum_univ_three, multiIndexAbs_unitMultiIndex,
      pow_one, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rotationalDriftVal_apply, directionalConvect_apply]; ring)

/-- Non-degenerate positive witness for `HasWeakRotatingTimeDerivVec`. -/
theorem exists_not_ae_zero_hasWeakRotatingTimeDerivVec (T s : ℝ) [Fact (0 < T)] :
    ∃ u W : AddCircle T × Euclid3 → Vec3C,
      ¬ (u =ᵐ[torusSpaceMeasure T] 0) ∧ HasWeakRotatingTimeDerivVec T s u W := by
  obtain ⟨v, hv_ne, hv⟩ :=
    exists_not_ae_zero_isSmoothCompactVec3TestOn (Ω := Set.univ) isOpen_univ ⟨0, Set.mem_univ 0⟩
  obtain ⟨hv_c, hdv_c, _⟩ := continuous_of_isSmoothCompactVec3TestOn hv
  let om : ℝ := 2 * Real.pi / T
  exact ⟨fun p ↦ v p.2, fun p ↦ (Complex.I * (s : ℂ)) • v p.2 +
      (om : ℂ) • rotationalDriftVal p.2 (v p.2) (classicalGradVec3C v p.2),
    stationary_not_ae_zero_of_univ T hv_ne, (hv_c.comp continuous_snd).locallyIntegrable,
    (((hv_c.const_smul (Complex.I * (s : ℂ))).add ((continuous_rotationalDriftVal.comp
      (continuous_id.prodMk (hv_c.prodMk hdv_c))).const_smul (om : ℂ))).comp
        continuous_snd).locallyIntegrable, stationary_rotational_time_pairing T om s hv⟩
/-- Non-degenerate negative witness for `HasWeakRotatingTimeDerivVec`. -/
theorem not_hasWeakRotatingTimeDerivVec_zero_const (T s : ℝ) [Fact (0 < T)] :
    ¬ HasWeakRotatingTimeDerivVec T s 0 (fun _ ↦ EuclideanSpace.single 0 1) := by
  intro h; obtain ⟨Φ, hΦ, hne⟩ := exists_e1_bump_periodic_test T; have heq := h.2.2 Φ hΦ
  simp only [Pi.zero_apply, WithLp.ofLp_zero, zero_mul, Finset.sum_const_zero, integral_zero] at heq
  exact hne heq.symm

private lemma integral_sub_add_sub {T : ℝ} [Fact (0 < T)] {a b c d : AddCircle T × Euclid3 → ℂ}
    (ha : Integrable a (torusSpaceMeasure T)) (hb : Integrable b (torusSpaceMeasure T))
    (hc : Integrable c (torusSpaceMeasure T)) (hd : Integrable d (torusSpaceMeasure T)) :
    ∫ q, (a q - b q + c q - d q) ∂(torusSpaceMeasure T) =
      (∫ q, a q ∂(torusSpaceMeasure T)) - (∫ q, b q ∂(torusSpaceMeasure T)) +
      (∫ q, c q ∂(torusSpaceMeasure T)) - (∫ q, d q ∂(torusSpaceMeasure T)) := by
  rw [integral_sub (f := fun q ↦ a q - b q + c q) ((ha.sub hb).add hc) hd,
    integral_add (f := fun q ↦ a q - b q) (ha.sub hb) hc, integral_sub ha hb]
private lemma stationary_smooth_solenoidal_oseen_pairing (T lam om s : ℝ) [Fact (0 < T)] :
    ∃ (g₀ v : Euclid3 → Vec3C) (p₀ : Euclid3 → ℂ),
      ¬ (v =ᵐ[volume.restrict (Set.univ : Set Euclid3)] 0) ∧
      ¬ (p₀ =ᵐ[volume.restrict (Set.univ : Set Euclid3)] 0) ∧
      IsDistOseenAux T lam om s (fun q ↦ g₀ q.2) (fun q ↦ v q.2) (fun q ↦ p₀ q.2) := by
  obtain ⟨χ, hχ, hχ_ne, hd_ne⟩ :=
    exists_smoothBump_partialDeriv_not_ae_zero (Ω := Set.univ) isOpen_univ ⟨0, Set.mem_univ 0⟩
  let v := curlBumpVec3 χ; have hv := isSmoothCompactVec3TestOn_curlBumpVec3 hχ
  let Dv := classicalGradVec3C v; let D2v := classicalHessVec3C v
  let p₀ : Euclid3 → ℂ := fun x ↦ (χ x : ℂ)
  let Dp₀ : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (partialDerivReal k χ x : ℂ)
  let w_rot : Euclid3 → Vec3C := fun x ↦
    (Complex.I * (s : ℂ)) • v x + (om : ℂ) • rotationalDriftVal x (v x) (Dv x)
  let g₀ : Euclid3 → Vec3C := fun x ↦
    w_rot x - laplacianOfHess (D2v x) - (lam : ℂ) • gradCol (Dv x) 0 + Dp₀ x
  obtain ⟨hv_1, hdv_1, hd2v_1⟩ := memLp_of_isSmoothCompactVec3TestOn_lp (U := Set.univ) hv 1
  rw [Measure.restrict_univ] at hv_1 hdv_1 hd2v_1
  have hhess := hasSpaceTimeSpatialHessVec_of_stationary T (memLp_one_iff_integrable.mp hv_1)
    (memLp_one_iff_integrable.mp hdv_1) (memLp_one_iff_integrable.mp hd2v_1)
    (hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn hv)
  obtain ⟨hv_c, hdv_c, hd2v_c⟩ := continuous_of_isSmoothCompactVec3TestOn hv
  obtain ⟨hp_c, hDp_c, hgrad⟩ := smoothBump_gradScalar_data T hχ
  have hw_c : Continuous w_rot := (hv_c.const_smul (Complex.I * (s : ℂ))).add
    ((continuous_rotationalDriftVal.comp (continuous_id.prodMk (hv_c.prodMk
      hdv_c))).const_smul (om : ℂ))
  have hg_c : Continuous g₀ := ((hw_c.sub (continuous_laplacianOfHess.comp hd2v_c)).sub
    ((continuous_gradCol 0).comp hdv_c |>.const_smul (lam : ℂ))).add hDp_c
  refine ⟨g₀, v, p₀,
    fun hae ↦ hd_ne 2 (hae.mono fun _ hx ↦ Complex.ofReal_eq_zero.mp
      (by simpa [v] using congrArg (fun u : Vec3C ↦ u 1) hx)),
    fun hae ↦ hχ_ne (hae.mono fun _ hx ↦ Complex.ofReal_eq_zero.mp hx),
    (hv_c.comp continuous_snd).locallyIntegrable, (hp_c.comp continuous_snd).locallyIntegrable,
    (hg_c.comp continuous_snd).locallyIntegrable, fun φ hφ ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · rw [integral_finsetSum_spaceDeriv_eq (fun _ : Fin 3 ↦ hφ) (fun k ↦ hhess.1 k k)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun q ↦ ?_)
    have h0 : ∑ k : Fin 3, Dv q.2 (k, k) = 0 := divOfGrad_classicalGrad_curlBumpVec3 hχ.2.1 q.2
    simp only [multiIndexAbs_unitMultiIndex, pow_one, neg_mul, one_mul, Finset.sum_neg_distrib,
      ← Finset.sum_mul]
    change -((∑ k : Fin 3, Dv q.2 (k, k)) * _) = 0; rw [h0, zero_mul, neg_zero]
  · let L₁ : AddCircle T × Euclid3 → ℂ := fun q ↦ ∑ j : Fin 3, v q.2 j *
      ((Complex.I * (s : ℂ)) * lTest T _ (hΦ j) q - lTime T _ (hΦ j) q -
        (om : ℂ) * lCross T Φ hΦ j q + (om : ℂ) * ∑ k : Fin 3, ((crossE1Euclid3 q.2 k : ℝ) : ℂ) *
          lSpace T (unitMultiIndex k) _ (hΦ j) q)
    let L₃ : AddCircle T × Euclid3 → ℂ := fun q ↦ ∑ jk : Fin 3 × Fin 3,
      v q.2 jk.1 * lSpace T (unitMultiIndex jk.2 + unitMultiIndex jk.2) _ (hΦ jk.1) q
    let L₄ : AddCircle T × Euclid3 → ℂ := fun q ↦ ∑ j : Fin 3,
      ((lam : ℂ) • fun r : AddCircle T × Euclid3 ↦ v r.2 j) q *
        lSpace T (unitMultiIndex (0 : Fin 3)) _ (hΦ j) q
    let L₅ : AddCircle T × Euclid3 → ℂ := fun q ↦ ∑ k : Fin 3,
      p₀ q.2 * lSpace T (unitMultiIndex k) _ (hΦ k) q
    have hL₁_i : Integrable L₁ (torusSpaceMeasure T) :=
      integrable_rotatingTime_test_pairing s om (hv_c.comp continuous_snd).locallyIntegrable hΦ
    have hL₃_i : Integrable L₃ (torusSpaceMeasure T) := integrable_finsetSum _ fun jk _ ↦
      integrable_loc_mul_spacePartial _ (hhess.2 jk.1 jk.2 jk.2).1.1 (hΦ jk.1)
    have hL₄_i : Integrable L₄ (torusSpaceMeasure T) := integrable_finsetSum _ fun j _ ↦
      integrable_loc_mul_spacePartial _ ((hhess.1 j 0).smul (lam : ℂ)).1 (hΦ j)
    have hL₅_i : Integrable L₅ (torusSpaceMeasure T) := integrable_finsetSum _ fun k _ ↦
      integrable_loc_mul_spacePartial _ (hgrad k).1 (hΦ k)
    have hR₁_i : Integrable (fun q ↦ ∑ j : Fin 3, w_rot q.2 j * lTest T _ (hΦ j) q)
        (torusSpaceMeasure T) :=
      integrable_vec_test_pairing (hw_c.comp continuous_snd).locallyIntegrable hΦ
    have hR₃_i := integrable_finsetSum Finset.univ fun jk : Fin 3 × Fin 3 ↦ fun _ ↦
      integrable_sign_mul_test (hhess.2 jk.1 jk.2 jk.2).1.2.1
        ((-1 : ℂ) ^ multiIndexAbs (unitMultiIndex jk.2 + unitMultiIndex jk.2)) (hΦ jk.1)
    have hR₄_i := integrable_finsetSum Finset.univ fun j : Fin 3 ↦ fun _ ↦
      integrable_sign_mul_test ((hhess.1 j 0).smul (lam : ℂ)).2.1
        ((-1 : ℂ) ^ multiIndexAbs (unitMultiIndex (0 : Fin 3))) (hΦ j)
    have hR₅_i := integrable_finsetSum Finset.univ fun k : Fin 3 ↦ fun _ ↦
      integrable_sign_mul_test (hgrad k).2.1 ((-1 : ℂ) ^ multiIndexAbs (unitMultiIndex k)) (hΦ k)
    have h2 (k : Fin 3) : multiIndexAbs (unitMultiIndex k + unitMultiIndex k) = 2 := by
      fin_cases k <;> decide
    rw [integral_congr_ae (g := fun q ↦ L₁ q - L₃ q + L₄ q - L₅ q) (Eventually.of_forall fun _ ↦ by
        simp only [oseenLhs, L₁, L₃, L₄, L₅, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
          Fin.sum_univ_three]; ring),
      integral_sub_add_sub hL₁_i hL₃_i hL₄_i hL₅_i,
      stationary_rotational_time_pairing T om s hv Φ hΦ,
      integral_finsetSum_spaceDeriv_eq (fun jk : Fin 3 × Fin 3 ↦ hΦ jk.1)
        (fun jk ↦ (hhess.2 jk.1 jk.2 jk.2).1),
      integral_finsetSum_spaceDeriv_eq hΦ (fun j ↦ (hhess.1 j 0).smul (lam : ℂ)),
      integral_finsetSum_spaceDeriv_eq hΦ hgrad, ← integral_sub_add_sub hR₁_i hR₃_i hR₄_i hR₅_i]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp only [g₀, h2, multiIndexAbs_unitMultiIndex, Fintype.sum_prod_type, Fin.sum_univ_three,
        Pi.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        laplacianOfHess_apply, gradCol_apply]; ring)

/-- Non-degenerate positive witness for `IsDistributionalModifiedTimePeriodicOseen`. -/
theorem exists_not_ae_zero_isDistributionalModifiedTimePeriodicOseen (T lam s : ℝ) [Fact (0 < T)] :
    ∃ (f u : AddCircle T × Euclid3 → Vec3C) (p : AddCircle T × Euclid3 → ℂ),
      ¬ (u =ᵐ[torusSpaceMeasure T] 0) ∧ ¬ (p =ᵐ[torusSpaceMeasure T] 0) ∧
      IsDistributionalModifiedTimePeriodicOseen T lam s f u p := by
  obtain ⟨g₀, v, p₀, hv_ne, hp_ne, hsol⟩ := stationary_smooth_solenoidal_oseen_pairing T lam 0 s
  exact ⟨fun q ↦ g₀ q.2, fun q ↦ v q.2, fun q ↦ p₀ q.2, stationary_not_ae_zero_of_univ T hv_ne,
    stationary_not_ae_zero_of_univ T hp_ne, modified_iff_aux.mpr hsol⟩
/-- Non-degenerate negative witness for `IsDistributionalModifiedTimePeriodicOseen`. -/
theorem not_isDistributionalModifiedTimePeriodicOseen_const_rhs_zero (T lam s : ℝ) [Fact (0 < T)] :
    ¬ IsDistributionalModifiedTimePeriodicOseen T lam s
      (fun _ ↦ EuclideanSpace.single 0 1) 0 0 := by
  intro h; obtain ⟨Φ, hΦ, hne⟩ := exists_e1_bump_periodic_test T; have heq := h.2.2.2.2 Φ hΦ
  simp only [Pi.zero_apply, WithLp.ofLp_zero, zero_mul, Finset.sum_const_zero, sub_self,
    integral_zero] at heq; exact hne heq.symm
/-- Non-degenerate positive witness for `IsDistributionalRotatingTimePeriodicOseen`. -/
theorem exists_not_ae_zero_isDistributionalRotatingTimePeriodicOseen (T lam s : ℝ) [Fact (0 < T)] :
    ∃ (f u : AddCircle T × Euclid3 → Vec3C) (p : AddCircle T × Euclid3 → ℂ),
      ¬ (u =ᵐ[torusSpaceMeasure T] 0) ∧ ¬ (p =ᵐ[torusSpaceMeasure T] 0) ∧
      IsDistributionalRotatingTimePeriodicOseen T lam s f u p := by
  obtain ⟨g₀, v, p₀, hv_ne, hp_ne, hsol⟩ :=
    stationary_smooth_solenoidal_oseen_pairing T lam (2 * Real.pi / T) s
  exact ⟨fun q ↦ g₀ q.2, fun q ↦ v q.2, fun q ↦ p₀ q.2,
    stationary_not_ae_zero_of_univ T hv_ne, stationary_not_ae_zero_of_univ T hp_ne, hsol⟩
/-- Non-degenerate negative witness for `IsDistributionalRotatingTimePeriodicOseen`. -/
theorem not_isDistributionalRotatingTimePeriodicOseen_const_rhs_zero (T lam s : ℝ) [Fact (0 < T)] :
    ¬ IsDistributionalRotatingTimePeriodicOseen T lam s
      (fun _ ↦ EuclideanSpace.single 0 1) 0 0 := by
  intro h; obtain ⟨Φ, hΦ, hne⟩ := exists_e1_bump_periodic_test T; have heq := h.2.2.2.2 Φ hΦ
  simp only [Pi.zero_apply, WithLp.ofLp_zero, zero_mul, Finset.sum_const_zero, sub_self,
    integral_zero] at heq; exact hne heq.symm

end Witnesses

end TauCeti.PDE
