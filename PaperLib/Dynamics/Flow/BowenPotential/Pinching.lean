module

public import PaperLib.Dynamics.Flow.BowenPotential.Pressure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hyperbolic Orbit Pinching and Continuous-Time Bowen Potentials

This module develops two-sided hyperbolic Bowen-ball orbit pinching, quantitative and existential
continuous-time Bowen bounded-distortion potentials, real-exponent Hölder continuity on subsets of
pseudometric spaces, algebraic and bounded-cohomology closure of Bowen potentials, and Bowen's
Hölder-to-Bowen bounded-distortion theorem.

## Main declarations

* `Dynamics.HasHyperbolicOrbitPinchingOn`, `Dynamics.HasFlowBowenPropOn`,
  `Dynamics.IsFlowBowenPotentialOn`, `Dynamics.IsRealHolderOn`: two-sided hyperbolic orbit
  pinching, continuous-time Bowen potentials, and real-exponent Hölder continuity.
* `Dynamics.IsRealHolderOn.continuousOn`, `Dynamics.hasFlowBowenPropOn_const`,
  `Dynamics.isFlowBowenPotentialOn_const`, `Dynamics.HasFlowBowenPropOn.mono`,
  `Dynamics.HasFlowBowenPropOn.smul`, `Dynamics.IsFlowBowenPotentialOn.smul`,
  `Dynamics.HasFlowBowenPropOn.neg`, `Dynamics.IsFlowBowenPotentialOn.neg`,
  `Dynamics.HasFlowBowenPropOn.add`, `Dynamics.IsFlowBowenPotentialOn.add`,
  `Dynamics.HasFlowBowenPropOn.sub`, `Dynamics.IsFlowBowenPotentialOn.sub`,
  `Dynamics.HasFlowBowenPropOn.of_coboundary`,
  `Dynamics.HasFlowBowenPropOn.of_isFlowCohomologousOn`,
  `Dynamics.IsFlowBowenPotentialOn.of_isFlowCohomologousOn`,
  `Dynamics.isFlowBowenPotentialOn_iff_of_isFlowCohomologousOn`: stability and cohomology
  invariance of continuous-time Bowen potentials.
* `Dynamics.hasFlowBowenPropOn_of_hasHyperbolicOrbitPinchingOn`,
  `Dynamics.isFlowBowenPotentialOn_of_hasHyperbolicOrbitPinchingOn`: Bowen's hyperbolic
  Hölder-to-Bowen bounded-distortion theorem.
-/

@[expose] public section

open MeasureTheory Set

namespace Dynamics

section HyperbolicPinchingAndBowenPotentials

variable {X : Type*} [PseudoMetricSpace X]

/-- Two-sided hyperbolic Bowen-ball orbit pinching (`HasHyperbolicOrbitPinchingOn`) on
$\Lambda \subseteq X$ with scale $\varepsilon > 0$, prefactor $L \ge 0$, and exponential rate
$\lambda > 0$: whenever $T \ge 0$ and $v, w \in \Lambda$ satisfy $d_T(v, w) < \varepsilon$, one has
$d(g^t(v), g^t(w)) \le L \max(e^{-\lambda t}, e^{-\lambda (T - t)})$ for all $t \in [0, T]$. -/
def HasHyperbolicOrbitPinchingOn (g : ℝ → X → X) (Λ : Set X) (ε L lam : ℝ) : Prop :=
  0 < ε ∧ 0 ≤ L ∧ 0 < lam ∧
    ∀ T : ℝ, 0 ≤ T → ∀ v ∈ Λ, ∀ w ∈ Λ, flowBowenDist g T v w < ε →
      ∀ t ∈ Icc 0 T, dist (g t v) (g t w) ≤
        L * max (Real.exp (-lam * t)) (Real.exp (-lam * (T - t)))

/-- Definitional equality for `Dynamics.HasHyperbolicOrbitPinchingOn`. -/
lemma hasHyperbolicOrbitPinchingOn_def (g : ℝ → X → X) (Λ : Set X) (ε L lam : ℝ) :
    HasHyperbolicOrbitPinchingOn g Λ ε L lam =
      (0 < ε ∧ 0 ≤ L ∧ 0 < lam ∧
        ∀ T : ℝ, 0 ≤ T → ∀ v ∈ Λ, ∀ w ∈ Λ, flowBowenDist g T v w < ε →
          ∀ t ∈ Icc 0 T, dist (g t v) (g t w) ≤
            L * max (Real.exp (-lam * t)) (Real.exp (-lam * (T - t)))) := rfl

/-- Characterization of `Dynamics.HasHyperbolicOrbitPinchingOn`. -/
@[simp, grind =]
lemma hasHyperbolicOrbitPinchingOn_iff {g : ℝ → X → X} {Λ : Set X} {ε L lam : ℝ} :
    HasHyperbolicOrbitPinchingOn g Λ ε L lam ↔
      0 < ε ∧ 0 ≤ L ∧ 0 < lam ∧
        ∀ T : ℝ, 0 ≤ T → ∀ v ∈ Λ, ∀ w ∈ Λ, flowBowenDist g T v w < ε →
          ∀ t ∈ Icc 0 T, dist (g t v) (g t w) ≤
            L * max (Real.exp (-lam * t)) (Real.exp (-lam * (T - t))) := Iff.rfl

/-- Quantitative continuous-time Bowen bounded-distortion property (`HasFlowBowenPropOn`) on
$\Lambda \subseteq X$ at scale $\varepsilon > 0$ with bound $K \ge 0$: whenever $T \ge 0$,
$v, w \in \Lambda$, and $d_T(v, w) < \varepsilon$, one has
$|\varphi^T(v) - \varphi^T(w)| \le K$. -/
def HasFlowBowenPropOn (g : ℝ → X → X) (Λ : Set X) (ε K : ℝ) (φ : X → ℝ) : Prop :=
  0 < ε ∧ 0 ≤ K ∧ ∀ T : ℝ, 0 ≤ T → ∀ v ∈ Λ, ∀ w ∈ Λ,
    flowBowenDist g T v w < ε →
      |flowBirkhoffIntegral g φ T v - flowBirkhoffIntegral g φ T w| ≤ K

/-- Definitional equality for `Dynamics.HasFlowBowenPropOn`. -/
lemma hasFlowBowenPropOn_def (g : ℝ → X → X) (Λ : Set X) (ε K : ℝ) (φ : X → ℝ) :
    HasFlowBowenPropOn g Λ ε K φ =
      (0 < ε ∧ 0 ≤ K ∧ ∀ T : ℝ, 0 ≤ T → ∀ v ∈ Λ, ∀ w ∈ Λ,
        flowBowenDist g T v w < ε →
          |flowBirkhoffIntegral g φ T v - flowBirkhoffIntegral g φ T w| ≤ K) := rfl

/-- Characterization of `Dynamics.HasFlowBowenPropOn`. -/
@[simp, grind =]
lemma hasFlowBowenPropOn_iff {g : ℝ → X → X} {Λ : Set X} {ε K : ℝ} {φ : X → ℝ} :
    HasFlowBowenPropOn g Λ ε K φ ↔
      0 < ε ∧ 0 ≤ K ∧ ∀ T : ℝ, 0 ≤ T → ∀ v ∈ Λ, ∀ w ∈ Λ,
        flowBowenDist g T v w < ε →
          |flowBirkhoffIntegral g φ T v - flowBirkhoffIntegral g φ T w| ≤ K := Iff.rfl

/-- An observable $\varphi : X \to \mathbb{R}$ is a continuous-time Bowen potential on
$\Lambda \subseteq X$ (`IsFlowBowenPotentialOn`) if `Dynamics.HasFlowBowenPropOn` holds for some
scale $\varepsilon > 0$ and bound $K \ge 0$. -/
def IsFlowBowenPotentialOn (g : ℝ → X → X) (Λ : Set X) (φ : X → ℝ) : Prop :=
  ∃ ε K : ℝ, HasFlowBowenPropOn g Λ ε K φ

/-- Definitional equality for `Dynamics.IsFlowBowenPotentialOn`. -/
lemma isFlowBowenPotentialOn_def (g : ℝ → X → X) (Λ : Set X) (φ : X → ℝ) :
    IsFlowBowenPotentialOn g Λ φ = ∃ ε K : ℝ, HasFlowBowenPropOn g Λ ε K φ := rfl

/-- Characterization of `Dynamics.IsFlowBowenPotentialOn`. -/
@[simp, grind =]
lemma isFlowBowenPotentialOn_iff {g : ℝ → X → X} {Λ : Set X} {φ : X → ℝ} :
    IsFlowBowenPotentialOn g Λ φ ↔ ∃ ε K : ℝ, HasFlowBowenPropOn g Λ ε K φ := Iff.rfl

/-- Real-exponent $\alpha$-Hölder continuity (`IsRealHolderOn`) of $\varphi : X \to \mathbb{R}$ on
$\Lambda \subseteq X$ with exponent $\alpha > 0$ and constant $C \ge 0$:
$|\varphi(x) - \varphi(y)| \le C\, d(x, y)^\alpha$ for all $x, y \in \Lambda$. -/
def IsRealHolderOn (Λ : Set X) (α C : ℝ) (φ : X → ℝ) : Prop :=
  0 < α ∧ 0 ≤ C ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, |φ x - φ y| ≤ C * dist x y ^ α

/-- Definitional equality for `Dynamics.IsRealHolderOn`. -/
lemma isRealHolderOn_def (Λ : Set X) (α C : ℝ) (φ : X → ℝ) :
    IsRealHolderOn Λ α C φ =
      (0 < α ∧ 0 ≤ C ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, |φ x - φ y| ≤ C * dist x y ^ α) := rfl

/-- Characterization of `Dynamics.IsRealHolderOn`. -/
@[simp, grind =]
lemma isRealHolderOn_iff {Λ : Set X} {α C : ℝ} {φ : X → ℝ} :
    IsRealHolderOn Λ α C φ ↔
      0 < α ∧ 0 ≤ C ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, |φ x - φ y| ≤ C * dist x y ^ α := Iff.rfl

/-- Every observable satisfying `Dynamics.IsRealHolderOn` on $\Lambda$ is continuous on
$\Lambda$. -/
theorem IsRealHolderOn.continuousOn {Λ : Set X} {α C : ℝ} {φ : X → ℝ}
    (hH : IsRealHolderOn Λ α C φ) : ContinuousOn φ Λ := by
  rcases hH with ⟨hα, hC, hhold⟩
  refine Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ?_
  have hC1 : 0 < C + 1 := by linarith
  set δ := (ε / (C + 1)) ^ α⁻¹
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hC1) _
  refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq]
  by_cases hd0 : dist y x = 0
  · have h0 := hhold y hy x hx
    rw [hd0, Real.zero_rpow hα.ne', mul_zero] at h0
    exact h0.trans_lt hε
  · have hrpow : dist y x ^ α < ε / (C + 1) := by
      calc dist y x ^ α < δ ^ α := Real.rpow_lt_rpow dist_nonneg hdist hα
        _ = ε / (C + 1) := by
            rw [← Real.rpow_mul (div_nonneg hε.le hC1.le), inv_mul_cancel₀ hα.ne', Real.rpow_one]
    calc |φ y - φ x| ≤ C * dist y x ^ α := hhold y hy x hx
      _ ≤ (C + 1) * dist y x ^ α :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hrpow hC1
      _ = ε := mul_div_cancel₀ ε hC1.ne'

/-- Every constant observable $x \mapsto c$ satisfies `Dynamics.HasFlowBowenPropOn` at any scale
$\varepsilon > 0$ with bound $0$. -/
theorem hasFlowBowenPropOn_const (g : ℝ → X → X) (Λ : Set X) {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    HasFlowBowenPropOn g Λ ε 0 (fun _ ↦ c) :=
  ⟨hε, le_rfl, fun _ _ _ _ _ _ _ ↦ by simp⟩

/-- Every constant observable $x \mapsto c$ satisfies `Dynamics.IsFlowBowenPotentialOn`. -/
theorem isFlowBowenPotentialOn_const (g : ℝ → X → X) (Λ : Set X) (c : ℝ) :
    IsFlowBowenPotentialOn g Λ (fun _ ↦ c) :=
  ⟨1, 0, hasFlowBowenPropOn_const g Λ zero_lt_one c⟩

/-- Monotonicity of `Dynamics.HasFlowBowenPropOn` under shrinking $\Lambda' \subseteq \Lambda$ and
$\varepsilon' \le \varepsilon$ and enlarging $K \le K'$. -/
lemma HasFlowBowenPropOn.mono {g : ℝ → X → X} {Λ Λ' : Set X} {ε ε' K K' : ℝ} {φ : X → ℝ}
    (h : HasFlowBowenPropOn g Λ ε K φ) (hΛ : Λ' ⊆ Λ) (hε' : 0 < ε') (hε : ε' ≤ ε) (hK : K ≤ K') :
    HasFlowBowenPropOn g Λ' ε' K' φ :=
  ⟨hε', h.2.1.trans hK, fun T hT v hv w hw hd ↦
    (h.2.2 T hT v (hΛ hv) w (hΛ hw) (hd.trans_le hε)).trans hK⟩

/-- Scalar multiplication preserves `Dynamics.HasFlowBowenPropOn` with bound $|a| K$. -/
theorem HasFlowBowenPropOn.smul {g : ℝ → X → X} {Λ : Set X} {ε K : ℝ} {φ : X → ℝ}
    (h : HasFlowBowenPropOn g Λ ε K φ) (a : ℝ) :
    HasFlowBowenPropOn g Λ ε (|a| * K) (a • φ) := by
  refine ⟨h.1, mul_nonneg (abs_nonneg a) h.2.1, fun T hT v hv w hw hd ↦ ?_⟩
  rw [flowBirkhoffIntegral_smul, flowBirkhoffIntegral_smul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h.2.2 T hT v hv w hw hd) (abs_nonneg a)

/-- Scalar multiplication preserves `Dynamics.IsFlowBowenPotentialOn`. -/
theorem IsFlowBowenPotentialOn.smul {g : ℝ → X → X} {Λ : Set X} {φ : X → ℝ}
    (h : IsFlowBowenPotentialOn g Λ φ) (a : ℝ) :
    IsFlowBowenPotentialOn g Λ (a • φ) :=
  let ⟨ε, K, hφ⟩ := h; ⟨ε, |a| * K, hφ.smul a⟩

/-- Negation preserves `Dynamics.HasFlowBowenPropOn` with the same scale and bound. -/
theorem HasFlowBowenPropOn.neg {g : ℝ → X → X} {Λ : Set X} {ε K : ℝ} {φ : X → ℝ}
    (h : HasFlowBowenPropOn g Λ ε K φ) :
    HasFlowBowenPropOn g Λ ε K (-φ) := by
  have h1 := h.smul (-1 : ℝ)
  have hneg : (-1 : ℝ) • φ = -φ := by ext x; simp
  simpa [hneg] using h1

/-- Negation preserves `Dynamics.IsFlowBowenPotentialOn`. -/
theorem IsFlowBowenPotentialOn.neg {g : ℝ → X → X} {Λ : Set X} {φ : X → ℝ}
    (h : IsFlowBowenPotentialOn g Λ φ) :
    IsFlowBowenPotentialOn g Λ (-φ) :=
  let ⟨ε, K, hφ⟩ := h; ⟨ε, K, hφ.neg⟩

/-- Addition of orbit-continuous potentials preserves `Dynamics.HasFlowBowenPropOn` at scale
$\min(\varepsilon_1, \varepsilon_2)$ with bound $K_1 + K_2$. -/
theorem HasFlowBowenPropOn.add {g : ℝ → X → X} {Λ : Set X} {ε₁ ε₂ K₁ K₂ : ℝ} {φ ψ : X → ℝ}
    (hφo : IsOrbitContinuous g φ) (hψo : IsOrbitContinuous g ψ)
    (hφ : HasFlowBowenPropOn g Λ ε₁ K₁ φ) (hψ : HasFlowBowenPropOn g Λ ε₂ K₂ ψ) :
    HasFlowBowenPropOn g Λ (min ε₁ ε₂) (K₁ + K₂) (φ + ψ) := by
  refine ⟨lt_min hφ.1 hψ.1, add_nonneg hφ.2.1 hψ.2.1, fun T hT v hv w hw hd ↦ ?_⟩
  rw [flowBirkhoffIntegral_add_potential hφo hψo, flowBirkhoffIntegral_add_potential hφo hψo]
  have hrew : flowBirkhoffIntegral g φ T v + flowBirkhoffIntegral g ψ T v -
      (flowBirkhoffIntegral g φ T w + flowBirkhoffIntegral g ψ T w) =
      (flowBirkhoffIntegral g φ T v - flowBirkhoffIntegral g φ T w) +
        (flowBirkhoffIntegral g ψ T v - flowBirkhoffIntegral g ψ T w) := by ring
  rw [hrew]
  exact (abs_add_le _ _).trans (add_le_add
    (hφ.2.2 T hT v hv w hw (hd.trans_le (min_le_left _ _)))
    (hψ.2.2 T hT v hv w hw (hd.trans_le (min_le_right _ _))))

/-- Addition of orbit-continuous potentials preserves `Dynamics.IsFlowBowenPotentialOn`. -/
theorem IsFlowBowenPotentialOn.add {g : ℝ → X → X} {Λ : Set X} {φ ψ : X → ℝ}
    (hφo : IsOrbitContinuous g φ) (hψo : IsOrbitContinuous g ψ)
    (hφ : IsFlowBowenPotentialOn g Λ φ) (hψ : IsFlowBowenPotentialOn g Λ ψ) :
    IsFlowBowenPotentialOn g Λ (φ + ψ) := by
  rcases hφ with ⟨ε₁, K₁, h₁⟩; rcases hψ with ⟨ε₂, K₂, h₂⟩
  exact ⟨min ε₁ ε₂, K₁ + K₂, h₁.add hφo hψo h₂⟩

/-- Subtraction of orbit-continuous potentials preserves `Dynamics.HasFlowBowenPropOn` at scale
$\min(\varepsilon_1, \varepsilon_2)$ with bound $K_1 + K_2$. -/
theorem HasFlowBowenPropOn.sub {g : ℝ → X → X} {Λ : Set X} {ε₁ ε₂ K₁ K₂ : ℝ} {φ ψ : X → ℝ}
    (hφo : IsOrbitContinuous g φ) (hψo : IsOrbitContinuous g ψ)
    (hφ : HasFlowBowenPropOn g Λ ε₁ K₁ φ) (hψ : HasFlowBowenPropOn g Λ ε₂ K₂ ψ) :
    HasFlowBowenPropOn g Λ (min ε₁ ε₂) (K₁ + K₂) (φ - ψ) := by
  rw [sub_eq_add_neg]; exact hφ.add hφo hψo.neg hψ.neg

/-- Subtraction of orbit-continuous potentials preserves `Dynamics.IsFlowBowenPotentialOn`. -/
theorem IsFlowBowenPotentialOn.sub {g : ℝ → X → X} {Λ : Set X} {φ ψ : X → ℝ}
    (hφo : IsOrbitContinuous g φ) (hψo : IsOrbitContinuous g ψ)
    (hφ : IsFlowBowenPotentialOn g Λ φ) (hψ : IsFlowBowenPotentialOn g Λ ψ) :
    IsFlowBowenPotentialOn g Λ (φ - ψ) := by
  rcases hφ with ⟨ε₁, K₁, h₁⟩; rcases hψ with ⟨ε₂, K₂, h₂⟩
  exact ⟨min ε₁ ε₂, K₁ + K₂, h₁.sub hφo hψo h₂⟩

/-- Quantitative transfer of `Dynamics.HasFlowBowenPropOn` along an explicit bounded coboundary
$\eta$ with $|\eta| \le B$ on a forward-invariant set $\Lambda$, yielding distortion bound
$K + 4 \max(B, 0)$ at the same scale $\varepsilon$. -/
theorem HasFlowBowenPropOn.of_coboundary {g : ℝ → X → X} {Λ : Set X}
    (hinv : IsForwardInvariant g Λ) {ψ φ η : X → ℝ} {B ε K : ℝ}
    (hB : ∀ u ∈ Λ, |η u| ≤ B)
    (hcob : ∀ T : ℝ, ∀ v ∈ Λ,
      flowBirkhoffIntegral g ψ T v - flowBirkhoffIntegral g φ T v = η (g T v) - η v)
    (hφ : HasFlowBowenPropOn g Λ ε K φ) :
    HasFlowBowenPropOn g Λ ε (K + 4 * max B 0) ψ := by
  rcases hφ with ⟨hε, hK, hbnd⟩
  refine ⟨hε, by positivity, fun T hT v hv w hw hd ↦ ?_⟩
  have hv_eq := hcob T v hv
  have hw_eq := hcob T w hw
  have hb_u : ∀ u ∈ Λ, |η u| ≤ max B 0 := fun u hu ↦ (hB u hu).trans (le_max_left B 0)
  have h1 := hbnd T hT v hv w hw hd
  have h2 := hb_u (g T v) (hinv hT hv)
  have h3 := hb_u v hv
  have h4 := hb_u (g T w) (hinv hT hw)
  have h5 := hb_u w hw
  rw [abs_le] at h1 h2 h3 h4 h5 ⊢
  exact ⟨by linarith, by linarith⟩

/-- Scale-preserving transfer of `Dynamics.HasFlowBowenPropOn` under bounded flow cohomology
`Dynamics.IsFlowCohomologousOn` on a forward-invariant subset $\Lambda$. -/
theorem HasFlowBowenPropOn.of_isFlowCohomologousOn {g : ℝ → X → X} {Λ : Set X}
    (hinv : IsForwardInvariant g Λ) {ψ φ : X → ℝ} {ε K : ℝ}
    (hcoh : IsFlowCohomologousOn g Λ ψ φ) (hφ : HasFlowBowenPropOn g Λ ε K φ) :
    ∃ K' : ℝ, HasFlowBowenPropOn g Λ ε K' ψ := by
  rcases isFlowCohomologousOn_iff.mp hcoh with ⟨η, B, hB, hcob⟩
  exact ⟨K + 4 * max B 0, hφ.of_coboundary hinv hB hcob⟩

/-- Bounded flow cohomology `Dynamics.IsFlowCohomologousOn` on a forward-invariant subset $\Lambda$
preserves `Dynamics.IsFlowBowenPotentialOn`. -/
theorem IsFlowBowenPotentialOn.of_isFlowCohomologousOn {g : ℝ → X → X} {Λ : Set X}
    (hinv : IsForwardInvariant g Λ) {ψ φ : X → ℝ}
    (hcoh : IsFlowCohomologousOn g Λ ψ φ) (hφ : IsFlowBowenPotentialOn g Λ φ) :
    IsFlowBowenPotentialOn g Λ ψ := by
  rcases hφ with ⟨ε, K, hφ'⟩
  obtain ⟨K', hψ'⟩ := hφ'.of_isFlowCohomologousOn hinv hcoh
  exact ⟨ε, K', hψ'⟩

/-- Two-sided invariance of `Dynamics.IsFlowBowenPotentialOn` under `Dynamics.IsFlowCohomologousOn`
on a forward-invariant subset $\Lambda$. -/
theorem isFlowBowenPotentialOn_iff_of_isFlowCohomologousOn {g : ℝ → X → X} {Λ : Set X}
    (hinv : IsForwardInvariant g Λ) {ψ φ : X → ℝ} (hcoh : IsFlowCohomologousOn g Λ ψ φ) :
    IsFlowBowenPotentialOn g Λ ψ ↔ IsFlowBowenPotentialOn g Λ φ :=
  ⟨fun hψ ↦ hψ.of_isFlowCohomologousOn hinv hcoh.symm,
    fun hφ ↦ hφ.of_isFlowCohomologousOn hinv hcoh⟩

private lemma integral_exp_neg_mul_le {β : ℝ} (hβ : 0 < β) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.exp (-β * t) ≤ β⁻¹ := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ -β⁻¹ * Real.exp (-β * s)) (Real.exp (-β * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -β * s) (-β) t := by
      simpa using (hasDerivAt_id t).const_mul (-β)
    have h2 : HasDerivAt (fun s : ℝ ↦ -β⁻¹ * Real.exp (-β * s))
        (-β⁻¹ * (Real.exp (-β * t) * -β)) t :=
      (Real.hasDerivAt_exp (-β * t) |>.comp t h1).const_mul (-β⁻¹)
    have hsimp : -β⁻¹ * (Real.exp (-β * t) * -β) = Real.exp (-β * t) := by
      field_simp [hβ.ne']
    rwa [hsimp] at h2
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-β * t)) volume 0 T :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpos : 0 ≤ β⁻¹ * Real.exp (-β * T) := mul_nonneg (inv_nonneg.mpr hβ.le) (Real.exp_nonneg _)
  simp only [mul_zero, Real.exp_zero, mul_one]
  linarith

/-- **Bowen's Hyperbolic Hölder-to-Bowen Theorem**: on a forward-invariant subset
$\Lambda \subseteq X$ satisfying `Dynamics.HasHyperbolicOrbitPinchingOn` with parameters
$(\varepsilon, L, \lambda)$, every orbit-continuous observable satisfying `Dynamics.IsRealHolderOn`
with exponent $\alpha$ and constant $C$ on $\Lambda$ satisfies `Dynamics.HasFlowBowenPropOn` at
scale $\varepsilon$ with distortion bound $2 C L^\alpha / (\alpha \lambda)$. -/
theorem hasFlowBowenPropOn_of_hasHyperbolicOrbitPinchingOn {g : ℝ → X → X} {Λ : Set X}
    {ε L lam α C : ℝ} {φ : X → ℝ} (hinv : IsForwardInvariant g Λ)
    (hpinch : HasHyperbolicOrbitPinchingOn g Λ ε L lam)
    (hφo : IsOrbitContinuous g φ) (hH : IsRealHolderOn Λ α C φ) :
    HasFlowBowenPropOn g Λ ε (2 * C * L ^ α / (α * lam)) φ := by
  rcases hpinch with ⟨hε, hL, hlam, hp⟩
  rcases hH with ⟨hα, hC, hhold⟩
  have hβ : 0 < α * lam := mul_pos hα hlam
  refine ⟨hε, by positivity, fun T hT v hv w hw hd ↦ ?_⟩
  rw [flowBirkhoffIntegral_def, flowBirkhoffIntegral_def,
    ← intervalIntegral.integral_sub (hφo.intervalIntegrable v 0 T) (hφo.intervalIntegrable w 0 T)]
  have hint_e1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-(α * lam) * t)) volume 0 T :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  have hint_e2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-(α * lam) * (T - t))) volume 0 T :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).intervalIntegrable 0 T
  have hpt : ∀ t ∈ Icc 0 T, |φ (g t v) - φ (g t w)| ≤
      C * L ^ α * (Real.exp (-(α * lam) * t) + Real.exp (-(α * lam) * (T - t))) := by
    intro t ht
    have hgv := hinv ht.1 hv; have hgw := hinv ht.1 hw
    have hdist := hp T hT v hv w hw hd t ht
    have hmax_nn : 0 ≤ max (Real.exp (-lam * t)) (Real.exp (-lam * (T - t))) :=
      (Real.exp_nonneg _).trans (le_max_left _ _)
    have hrpow : dist (g t v) (g t w) ^ α ≤
        L ^ α * (Real.exp (-(α * lam) * t) + Real.exp (-(α * lam) * (T - t))) := by
      calc dist (g t v) (g t w) ^ α
          ≤ (L * max (Real.exp (-lam * t)) (Real.exp (-lam * (T - t)))) ^ α :=
            Real.rpow_le_rpow dist_nonneg hdist hα.le
        _ = L ^ α * max (Real.exp (-lam * t)) (Real.exp (-lam * (T - t))) ^ α :=
            Real.mul_rpow hL hmax_nn
        _ ≤ L ^ α * (Real.exp (-lam * t) ^ α + Real.exp (-lam * (T - t)) ^ α) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hL α)
            rcases le_total (Real.exp (-lam * t)) (Real.exp (-lam * (T - t))) with hle | hle
            · rw [max_eq_right hle]
              exact le_add_of_nonneg_left (Real.rpow_nonneg (Real.exp_nonneg _) α)
            · rw [max_eq_left hle]
              exact le_add_of_nonneg_right (Real.rpow_nonneg (Real.exp_nonneg _) α)
        _ = L ^ α * (Real.exp (-(α * lam) * t) + Real.exp (-(α * lam) * (T - t))) := by
            rw [← Real.exp_mul, ← Real.exp_mul]; ring_nf
    calc |φ (g t v) - φ (g t w)| ≤ C * dist (g t v) (g t w) ^ α := hhold _ hgv _ hgw
      _ ≤ C * (L ^ α * (Real.exp (-(α * lam) * t) + Real.exp (-(α * lam) * (T - t)))) :=
          mul_le_mul_of_nonneg_left hrpow hC
      _ = C * L ^ α * (Real.exp (-(α * lam) * t) + Real.exp (-(α * lam) * (T - t))) := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t : ℝ ↦ φ (g t v) - φ (g t w)) hT
    (Filter.Eventually.of_forall fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact hpt t ⟨ht.1.le, ht.2⟩)
    ((hint_e1.add hint_e2).const_mul (C * L ^ α))
  rw [Real.norm_eq_abs] at hnorm
  have he2_eq : (∫ t in (0 : ℝ)..T, Real.exp (-(α * lam) * (T - t))) =
      ∫ u in (0 : ℝ)..T, Real.exp (-(α * lam) * u) := by
    simpa [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ Real.exp (-(α * lam) * u)) T
        (a := 0) (b := T)
  have hint_sum : (∫ t in (0 : ℝ)..T,
      C * L ^ α * (Real.exp (-(α * lam) * t) + Real.exp (-(α * lam) * (T - t)))) ≤
      2 * C * L ^ α / (α * lam) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_e1 hint_e2, he2_eq]
    have hCL : 0 ≤ C * L ^ α := mul_nonneg hC (Real.rpow_nonneg hL α)
    calc C * L ^ α * ((∫ u in (0 : ℝ)..T, Real.exp (-(α * lam) * u)) +
          ∫ u in (0 : ℝ)..T, Real.exp (-(α * lam) * u))
        ≤ C * L ^ α * ((α * lam)⁻¹ + (α * lam)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (integral_exp_neg_mul_le hβ T) (integral_exp_neg_mul_le hβ T)) hCL
      _ = 2 * C * L ^ α / (α * lam) := by ring
  exact hnorm.trans hint_sum

/-- Existential corollary of `Dynamics.hasFlowBowenPropOn_of_hasHyperbolicOrbitPinchingOn`: every
orbit-continuous Hölder observable on a forward-invariant subset with two-sided hyperbolic
Bowen-ball orbit pinching is a continuous-time Bowen potential. -/
theorem isFlowBowenPotentialOn_of_hasHyperbolicOrbitPinchingOn {g : ℝ → X → X} {Λ : Set X}
    {ε L lam α C : ℝ} {φ : X → ℝ} (hinv : IsForwardInvariant g Λ)
    (hpinch : HasHyperbolicOrbitPinchingOn g Λ ε L lam)
    (hφo : IsOrbitContinuous g φ) (hH : IsRealHolderOn Λ α C φ) :
    IsFlowBowenPotentialOn g Λ φ :=
  ⟨ε, 2 * C * L ^ α / (α * lam),
    hasFlowBowenPropOn_of_hasHyperbolicOrbitPinchingOn hinv hpinch hφo hH⟩

end HyperbolicPinchingAndBowenPotentials

end Dynamics
