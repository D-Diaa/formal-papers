module

public import PaperLib.Dynamics.NonautonomousDichotomy.Continuous
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Global Lipschitz Stable Manifolds for Semilinear Evolution Equations

This module develops mild solutions and invariant stable manifolds for semilinear integral
evolution equations on real Banach spaces, and proves the global Lipschitz invariant stable
manifold theorem under a uniform exponential dichotomy via the Lyapunov–Perron contraction method
without requiring joint strong continuity of the evolution family.

## Main declarations

- `Dynamics.IsBoundedOnIci`, `Dynamics.IsSemilinearMildSolOn`: uniform boundedness and mild
  solutions on $[t_0, \infty)$ of $u(t) = T(t, s) u(s) + \int_s^t T(t, r) f(r, u(r))\, \mathrm{d}r$.
- `Dynamics.IsInvariantStableManifoldWith`, `Dynamics.IsInvariantStableManifold`: invariant stable
  manifolds with uniform positive-angle splittings, uniformly Lipschitz graph maps, fiber
  homeomorphisms, unique bounded mild solutions on fibers, and positive invariance.
- `Dynamics.exists_isInvariantStableManifoldWith_of_uniformExpDichotomy`,
  `Dynamics.exists_isInvariantStableManifold_of_uniformExpDichotomy`: global Lipschitz invariant
  stable manifold theorem under a uniform exponential dichotomy with threshold
  $2 c N \alpha / (\alpha^2 - \nu^2) < 1$ and quantitative exponential contraction along fibers.
- `Dynamics.isSemilinearMildSolOn_rescaledHalfLine_iff`,
  `Dynamics.isInvariantStableManifoldWith_rescaledHalfLine`: transport of mild solutions and
  invariant stable manifolds under $C^1$ half-line growth-rate time rescaling.
-/

@[expose] public section

open Filter Function MeasureTheory Set BoundedContinuousFunction
open scoped NNReal Topology

namespace Dynamics

/-! ### 1. Mild solutions and invariant stable manifolds -/

section Boundedness

variable {X : Type*} [NormedAddCommGroup X]

/-- A function $u : \mathbb{R} \to X$ is bounded on $[t_0, \infty)$ if
$\sup_{t \ge t_0} \|u(t)\| < \infty$. -/
def IsBoundedOnIci (t₀ : ℝ) (u : ℝ → X) : Prop :=
  ∃ M : ℝ, ∀ t ≥ t₀, ‖u t‖ ≤ M

lemma isBoundedOnIci_def (t₀ : ℝ) (u : ℝ → X) :
    IsBoundedOnIci t₀ u = ∃ M : ℝ, ∀ t ≥ t₀, ‖u t‖ ≤ M := rfl

lemma isBoundedOnIci_iff {t₀ : ℝ} {u : ℝ → X} :
    IsBoundedOnIci t₀ u ↔ ∃ M : ℝ, ∀ t ≥ t₀, ‖u t‖ ≤ M := Iff.rfl

/-- Restriction of boundedness on $[t_0, \infty)$ to $[t_1, \infty)$ for $t_0 \le t_1$. -/
lemma IsBoundedOnIci.mono {t₀ t₁ : ℝ} {u : ℝ → X}
    (hu : IsBoundedOnIci t₀ u) (h : t₀ ≤ t₁) : IsBoundedOnIci t₁ u :=
  let ⟨M, hM⟩ := hu; ⟨M, fun t ht ↦ hM t (h.trans ht)⟩

/-- Boundedness on $[t_0, \infty)$ is equivalent to boundedness on $[\ln \mu(t_0), \infty)$ under
the half-line exponential time change $\varphi(z) = \mu^{-1}(e^z)$. -/
lemma isBoundedOnIci_rescaledHalfLine_iff {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {u : ℝ → X} :
    IsBoundedOnIci t₀ u ↔
      IsBoundedOnIci (Real.log (μ t₀)) (fun z ↦ u (halfLineTimeChangeFromExp μ z)) := by
  have hτ₀ : 0 ≤ Real.log (μ t₀) := Real.log_nonneg (hμ.one_le ht₀)
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun z hz ↦ hM _ ?_⟩,
    fun ⟨M, hM⟩ ↦ ⟨M, fun t ht ↦ ?_⟩⟩
  · rw [← halfLineTimeChangeFromExp_log_apply hμ ht₀]
    exact (strictMonoOn_halfLineTimeChangeFromExp hμ).monotoneOn hτ₀ (hτ₀.trans hz) hz
  · rw [← halfLineTimeChangeFromExp_log_apply hμ (ht₀.trans ht)]
    exact hM _ (Real.log_le_log (hμ.pos ht₀)
      (hμ.strictMonoOn.monotoneOn ht₀ (ht₀.trans ht) ht))

private lemma comp_nonlin_cont {f : ℝ → X → X}
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {u : ℝ → X} (hu : ContinuousOn u (Ici t₀)) :
    ContinuousOn (fun r ↦ f r (u r)) (Ici t₀) :=
  hf_cont.comp (continuousOn_id.prodMk hu) fun _ hr ↦ ⟨ht₀.trans hr, mem_univ _⟩

private lemma comp_nonlin_bdd {f : ℝ → X → X} {c : ℝ}
    (hf0 : ∀ t ≥ 0, f t 0 = 0)
    (hf_lip : ∀ t ≥ 0, ∀ x y : X, ‖f t x - f t y‖ ≤ c * ‖x - y‖)
    {t₀ M : ℝ} (ht₀ : 0 ≤ t₀) {u : ℝ → X} (hu : ∀ r ≥ t₀, ‖u r‖ ≤ M) :
    ∀ r ≥ t₀, ‖f r (u r)‖ ≤ max c 0 * max M 0 := fun r hr ↦ by
  have h := hf_lip r (ht₀.trans hr) (u r) 0; rw [hf0 r (ht₀.trans hr), sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul (le_max_left c 0) ((hu r hr).trans (le_max_left M 0))
    (norm_nonneg _) (le_max_right c 0))

private lemma aestronglyMeasurable_of_continuousWithinAt_Ici_ae {μ : Measure ℝ} {F : ℝ → X}
    (hF : ∀ᵐ r ∂μ, ContinuousWithinAt F (Ici r) r) : AEStronglyMeasurable F μ := by
  let q : ℕ → ℝ → ℝ := fun n r ↦ ((⌊(2 : ℝ) ^ n * r⌋ : ℝ) + 1) / (2 : ℝ) ^ n
  refine aestronglyMeasurable_of_tendsto_ae (f := fun n r ↦ F (q n r)) atTop (fun n ↦
    (StronglyMeasurable.of_discrete (f := fun k : ℤ ↦ F (((k : ℝ) + 1) / (2 : ℝ) ^ n))
      |>.comp_measurable (Int.measurable_floor.comp
        (measurable_const.mul measurable_id))).aestronglyMeasurable) ?_
  filter_upwards [hF] with r hr
  have hge : ∀ n : ℕ, r ≤ q n r := fun n ↦ by
    change r ≤ ((⌊(2 : ℝ) ^ n * r⌋ : ℝ) + 1) / (2 : ℝ) ^ n
    rw [le_div_iff₀ (by positivity), mul_comm]; exact (Int.lt_floor_add_one _).le
  refine hr.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hge⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)).const_add r) hge fun n ↦ ?_
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  exact (div_le_div_of_nonneg_right (add_le_add_left (Int.floor_le _) 1) h2.le).trans_eq <| by
    rw [add_div, mul_div_cancel_left₀ r h2.ne', one_div]

end Boundedness

section Definitions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A function $u : \mathbb{R} \to X$ is a mild solution on $[t_0, \infty)$ of the semilinear
integral equation $u(t) = T(t, s) u(s) + \int_s^t T(t, r) f(r, u(r))\, \mathrm{d}r$ if it is
continuous on $[t_0, \infty)$ and satisfies the integral equation for all $t_0 \le s \le t$. -/
def IsSemilinearMildSolOn (T : ℝ → ℝ → X →L[ℝ] X) (f : ℝ → X → X)
    (t₀ : ℝ) (u : ℝ → X) : Prop :=
  ContinuousOn u (Ici t₀) ∧
    ∀ t ≥ t₀, ∀ s ≥ t₀, s ≤ t → u t = T t s (u s) + ∫ r in s..t, T t r (f r (u r))

lemma isSemilinearMildSolOn_def (T : ℝ → ℝ → X →L[ℝ] X) (f : ℝ → X → X)
    (t₀ : ℝ) (u : ℝ → X) :
    IsSemilinearMildSolOn T f t₀ u = (ContinuousOn u (Ici t₀) ∧
      ∀ t ≥ t₀, ∀ s ≥ t₀, s ≤ t →
        u t = T t s (u s) + ∫ r in s..t, T t r (f r (u r))) := rfl

lemma isSemilinearMildSolOn_iff {T : ℝ → ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {t₀ : ℝ} {u : ℝ → X} :
    IsSemilinearMildSolOn T f t₀ u ↔ ContinuousOn u (Ici t₀) ∧
      ∀ t ≥ t₀, ∀ s ≥ t₀, s ≤ t →
        u t = T t s (u s) + ∫ r in s..t, T t r (f r (u r)) := Iff.rfl

lemma IsSemilinearMildSolOn.continuousOn {T : ℝ → ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {t₀ : ℝ} {u : ℝ → X} (hu : IsSemilinearMildSolOn T f t₀ u) :
    ContinuousOn u (Ici t₀) := hu.1

lemma IsSemilinearMildSolOn.eq_integral {T : ℝ → ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {t₀ : ℝ} {u : ℝ → X} (hu : IsSemilinearMildSolOn T f t₀ u) {t s : ℝ}
    (ht : t₀ ≤ t) (hs : t₀ ≤ s) (hst : s ≤ t) :
    u t = T t s (u s) + ∫ r in s..t, T t r (f r (u r)) := hu.2 t ht s hs hst

/-- Restriction of a mild solution on $[t_0, \infty)$ to $[t_1, \infty)$ for $t_0 \le t_1$. -/
lemma IsSemilinearMildSolOn.mono {T : ℝ → ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {t₀ t₁ : ℝ} {u : ℝ → X} (hu : IsSemilinearMildSolOn T f t₀ u) (h : t₀ ≤ t₁) :
    IsSemilinearMildSolOn T f t₁ u :=
  ⟨hu.1.mono (Ici_subset_Ici.mpr h),
    fun t ht s hs hst ↦ hu.2 t (h.trans ht) s (h.trans hs) hst⟩

/-- A subset $S \subset [0, \infty) \times X$ is an invariant stable manifold for the semilinear
integral equation associated with $(T, f)$ with splitting $X = X_0(t) \oplus X_1(t)$ and graph maps
$g_t : X_0(t) \to X_1(t)$ if:
1. $X_0(t), X_1(t)$ are complementary closed subspaces for each $t \ge 0$ with uniform positive
   angle $\inf_{t \ge 0} \inf \{\|v_0 + v_1\| : v_i \in X_i(t),\, \|v_i\| = 1\} > 0$;
2. $g_t : X_0(t) \to X_1(t)$ ($t \ge 0$) are uniformly Lipschitz and
   $S = \{(t, v + g_t(v)) : t \ge 0,\, v \in X_0(t)\}$;
3. each fiber $S_t = \{w \in X : (t, w) \in S\}$ is homeomorphic to $X_0(t)$;
4. for each $t_0 \ge 0$ and $w \in S_{t_0}$, there is a unique bounded mild solution on
   $[t_0, \infty)$ with $u(t_0) = w$;
5. every bounded mild solution on $[t_0, \infty)$ starting in $S_{t_0}$ remains in $S_t$ for all
   $t \ge t_0$. -/
def IsInvariantStableManifoldWith (T : ℝ → ℝ → X →L[ℝ] X) (f : ℝ → X → X)
    (S : Set (ℝ × X)) (X₀ X₁ : ℝ → Submodule ℝ X)
    (g : ∀ t, X₀ t → X₁ t) : Prop :=
  (∀ t ≥ 0,
      IsClosed (X₀ t : Set X) ∧ IsClosed (X₁ t : Set X) ∧ IsCompl (X₀ t) (X₁ t)) ∧
    (∃ δ > 0, ∀ t ≥ 0, ∀ v₀ ∈ X₀ t, ∀ v₁ ∈ X₁ t,
      ‖v₀‖ = 1 → ‖v₁‖ = 1 → δ ≤ ‖v₀ + v₁‖) ∧
    (∃ L : ℝ≥0, ∀ t ≥ 0, LipschitzWith L (g t)) ∧
    S = {p : ℝ × X | 0 ≤ p.1 ∧ ∃ v : X₀ p.1, p.2 = (v : X) + (g p.1 v : X)} ∧
    (∀ t ≥ 0, Nonempty ({w : X | (t, w) ∈ S} ≃ₜ X₀ t)) ∧
    (∀ t₀ ≥ 0, ∀ w ∈ {w : X | (t₀, w) ∈ S},
      ∃ u : ℝ → X, IsSemilinearMildSolOn T f t₀ u ∧ u t₀ = w ∧
        IsBoundedOnIci t₀ u ∧
        ∀ u' : ℝ → X, IsSemilinearMildSolOn T f t₀ u' → u' t₀ = w →
          IsBoundedOnIci t₀ u' → ∀ t ≥ t₀, u' t = u t) ∧
    (∀ t₀ ≥ 0, ∀ u : ℝ → X, IsSemilinearMildSolOn T f t₀ u →
      (t₀, u t₀) ∈ S → IsBoundedOnIci t₀ u → ∀ t ≥ t₀, (t, u t) ∈ S)

lemma isInvariantStableManifoldWith_def (T : ℝ → ℝ → X →L[ℝ] X) (f : ℝ → X → X)
    (S : Set (ℝ × X)) (X₀ X₁ : ℝ → Submodule ℝ X) (g : ∀ t, X₀ t → X₁ t) :
    IsInvariantStableManifoldWith T f S X₀ X₁ g =
      ((∀ t ≥ 0,
          IsClosed (X₀ t : Set X) ∧ IsClosed (X₁ t : Set X) ∧ IsCompl (X₀ t) (X₁ t)) ∧
        (∃ δ > 0, ∀ t ≥ 0, ∀ v₀ ∈ X₀ t, ∀ v₁ ∈ X₁ t,
          ‖v₀‖ = 1 → ‖v₁‖ = 1 → δ ≤ ‖v₀ + v₁‖) ∧
        (∃ L : ℝ≥0, ∀ t ≥ 0, LipschitzWith L (g t)) ∧
        S = {p : ℝ × X | 0 ≤ p.1 ∧ ∃ v : X₀ p.1, p.2 = (v : X) + (g p.1 v : X)} ∧
        (∀ t ≥ 0, Nonempty ({w : X | (t, w) ∈ S} ≃ₜ X₀ t)) ∧
        (∀ t₀ ≥ 0, ∀ w ∈ {w : X | (t₀, w) ∈ S},
          ∃ u : ℝ → X, IsSemilinearMildSolOn T f t₀ u ∧ u t₀ = w ∧
            IsBoundedOnIci t₀ u ∧
            ∀ u' : ℝ → X, IsSemilinearMildSolOn T f t₀ u' → u' t₀ = w →
              IsBoundedOnIci t₀ u' → ∀ t ≥ t₀, u' t = u t) ∧
        (∀ t₀ ≥ 0, ∀ u : ℝ → X, IsSemilinearMildSolOn T f t₀ u →
          (t₀, u t₀) ∈ S → IsBoundedOnIci t₀ u → ∀ t ≥ t₀, (t, u t) ∈ S)) := rfl

lemma isInvariantStableManifoldWith_iff {T : ℝ → ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {S : Set (ℝ × X)} {X₀ X₁ : ℝ → Submodule ℝ X} {g : ∀ t, X₀ t → X₁ t} :
    IsInvariantStableManifoldWith T f S X₀ X₁ g ↔
      (∀ t ≥ 0,
          IsClosed (X₀ t : Set X) ∧ IsClosed (X₁ t : Set X) ∧ IsCompl (X₀ t) (X₁ t)) ∧
        (∃ δ > 0, ∀ t ≥ 0, ∀ v₀ ∈ X₀ t, ∀ v₁ ∈ X₁ t,
          ‖v₀‖ = 1 → ‖v₁‖ = 1 → δ ≤ ‖v₀ + v₁‖) ∧
        (∃ L : ℝ≥0, ∀ t ≥ 0, LipschitzWith L (g t)) ∧
        S = {p : ℝ × X | 0 ≤ p.1 ∧ ∃ v : X₀ p.1, p.2 = (v : X) + (g p.1 v : X)} ∧
        (∀ t ≥ 0, Nonempty ({w : X | (t, w) ∈ S} ≃ₜ X₀ t)) ∧
        (∀ t₀ ≥ 0, ∀ w ∈ {w : X | (t₀, w) ∈ S},
          ∃ u : ℝ → X, IsSemilinearMildSolOn T f t₀ u ∧ u t₀ = w ∧
            IsBoundedOnIci t₀ u ∧
            ∀ u' : ℝ → X, IsSemilinearMildSolOn T f t₀ u' → u' t₀ = w →
              IsBoundedOnIci t₀ u' → ∀ t ≥ t₀, u' t = u t) ∧
        (∀ t₀ ≥ 0, ∀ u : ℝ → X, IsSemilinearMildSolOn T f t₀ u →
          (t₀, u t₀) ∈ S → IsBoundedOnIci t₀ u → ∀ t ≥ t₀, (t, u t) ∈ S) :=
  Iff.rfl

/-- A subset $S \subset [0, \infty) \times X$ is an invariant stable manifold for $(T, f)$ if there
exist a splitting $X = X_0(t) \oplus X_1(t)$ and graph maps $g_t : X_0(t) \to X_1(t)$ witnessing
`IsInvariantStableManifoldWith T f S X₀ X₁ g`. -/
def IsInvariantStableManifold (T : ℝ → ℝ → X →L[ℝ] X) (f : ℝ → X → X)
    (S : Set (ℝ × X)) : Prop :=
  ∃ X₀ X₁ g, IsInvariantStableManifoldWith T f S X₀ X₁ g

lemma isInvariantStableManifold_def (T : ℝ → ℝ → X →L[ℝ] X) (f : ℝ → X → X)
    (S : Set (ℝ × X)) :
    IsInvariantStableManifold T f S =
      ∃ X₀ X₁ g, IsInvariantStableManifoldWith T f S X₀ X₁ g := rfl

lemma isInvariantStableManifold_iff {T : ℝ → ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {S : Set (ℝ × X)} :
    IsInvariantStableManifold T f S ↔
      ∃ X₀ X₁ g, IsInvariantStableManifoldWith T f S X₀ X₁ g := Iff.rfl

/-- Forgetting the splitting and graph data yields `IsInvariantStableManifold`. -/
lemma IsInvariantStableManifoldWith.isInvariantStableManifold {T : ℝ → ℝ → X →L[ℝ] X}
    {f : ℝ → X → X} {S : Set (ℝ × X)} {X₀ X₁ : ℝ → Submodule ℝ X}
    {g : ∀ t, X₀ t → X₁ t} (h : IsInvariantStableManifoldWith T f S X₀ X₁ g) :
    IsInvariantStableManifold T f S := ⟨X₀, X₁, g, h⟩

end Definitions

/-! ### 2. Exponential integrals, dichotomy algebra, and Lyapunov–Perron estimates -/

private structure LPSetup (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  T : ℝ → ℝ → X →L[ℝ] X
  P : ℝ → X →L[ℝ] X
  f : ℝ → X → X
  α : ℝ
  N : ℝ
  c : ℝ
  ν : ℝ
  hT : IsHalfLineEvolutionFamily T
  hdich : HasContMuDichotomyOnWith (Ici 0) T P Real.exp α 0 N
  hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ)
  hf0 : ∀ t ≥ 0, f t 0 = 0
  hc : 0 ≤ c
  hf_lip : ∀ t ≥ 0, ∀ x y : X, ‖f t x - f t y‖ ≤ c * ‖x - y‖
  hν_pos : 0 < ν
  hν_lt : ν < α
  hsmall : 2 * c * N * α / (α ^ 2 - ν ^ 2) < 1

section Helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma integral_exp_neg_mul_sub_le {a t₀ t : ℝ} (ha : 0 < a) :
    ∫ r in t₀..t, Real.exp (-a * (t - r)) ≤ 1 / a := by
  have hderiv : ∀ r ∈ uIcc t₀ t,
      HasDerivAt (fun x ↦ Real.exp (-a * (t - x)) / a) (Real.exp (-a * (t - r))) r :=
    fun r _ ↦ by simpa [ha.ne'] using
      (((hasDerivAt_const r t).sub (hasDerivAt_id r)).const_mul (-a)).exp.div_const a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
  have hpos : 0 ≤ Real.exp (-a * (t - t₀)) / a := by positivity
  simp only [sub_self, mul_zero, Real.exp_zero]; linarith

private lemma exp_neg_mul_sub_eq (a t : ℝ) :
    (fun r ↦ Real.exp (-a * (r - t))) = fun r ↦ Real.exp (a * t) * Real.exp (-a * r) := by
  ext r; rw [← Real.exp_add]; congr 1; ring

private lemma integrableOn_exp_neg_mul_sub_Ioi {a : ℝ} (ha : 0 < a) (t : ℝ) :
    IntegrableOn (fun r ↦ Real.exp (-a * (r - t))) (Ioi t) :=
  exp_neg_mul_sub_eq a t ▸ (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) t).const_mul _

private lemma integral_exp_neg_mul_sub_Ioi {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∫ r in Ioi t, Real.exp (-a * (r - t)) = 1 / a := by
  rw [exp_neg_mul_sub_eq, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha) t]
  have hmul : Real.exp (a * t) * Real.exp (-a * t) = 1 := by rw [← Real.exp_add]; simp
  have ha0 : a ≠ 0 := ha.ne'
  calc Real.exp (a * t) * (-Real.exp (-a * t) / -a)
      = (Real.exp (a * t) * Real.exp (-a * t)) / a := by field_simp
    _ = 1 / a := by rw [hmul]

private lemma idempotent_apply {P : X →L[ℝ] X} (hP : IsIdempotentElem P) (x : X) :
    P (P x) = P x := by
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun hP.eq x

private def projToRange (P : ℝ → X →L[ℝ] X) (t : ℝ) (x : X) :
    LinearMap.range (P t : X →ₗ[ℝ] X) :=
  ⟨P t x, LinearMap.mem_range_self (P t : X →ₗ[ℝ] X) x⟩

private lemma intervalIntegrable_clm_comp {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {f : ℝ → X} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun r ↦ L (f r)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma continuousWithinAt_sub_evol {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsHalfLineEvolutionFamily T) {t₀ r₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hr₀ : t₀ ≤ r₀) {g : ℝ → X} (hg : ContinuousOn g (Ici t₀))
    {C : ℝ} (hC : 0 < C) :
    ∃ δ > 0, ∀ r ≥ r₀, dist r r₀ < δ → ‖g r - T r r₀ (g r₀)‖ < C := by
  have hr₀0 : 0 ≤ r₀ := ht₀.trans hr₀
  have hdc : ContinuousWithinAt (fun r ↦ g r - T r r₀ (g r₀)) (Ici r₀) r₀ :=
    ((hg r₀ hr₀).mono (Ici_subset_Ici.mpr hr₀)).sub
      ((hT.continuousOn hr₀0 (g r₀) r₀ ⟨hr₀0, le_rfl⟩).mono
        fun r hr ↦ ⟨hr₀0.trans hr, hr⟩)
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp hdc C hC
  exact ⟨δ, hδ, fun r hr hd ↦ by simpa [dist_eq_norm, hT.diag hr₀0] using hc hr hd⟩

section Dichotomy

variable {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {α N : ℝ}
  (hdich : HasContMuDichotomyOnWith (Ici 0) T P Real.exp α 0 N)

include hdich

private lemma expDich_fwd_norm {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖(T t s).comp (P s)‖ ≤ N * Real.exp (-α * (t - s)) := by
  simpa only [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul,
    mul_comm (t - s) (-α)] using hdich.2.2.2.2.2.2.1 t (hs.trans hst) s hs hst

private lemma expDich_bwd_norm {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    ‖contEvolBack T P t s‖ ≤ N * Real.exp (-α * (s - t)) := by
  have h := hdich.2.2.2.2.2.2.2 t ht s (ht.trans hts) hts
  rw [contEvolBack_comp_id_sub_proj] at h
  simpa only [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul,
    mul_comm (s - t) (-α)] using h

private lemma proj_apply_range_val {t : ℝ} (ht : 0 ≤ t)
    (v : LinearMap.range (P t : X →ₗ[ℝ] X)) : P t (v : X) = (v : X) := by
  obtain ⟨y, hy⟩ := v.2; change P t y = v.1 at hy
  rw [← hy, idempotent_apply (hdich.2.2.2.1 t ht)]

private lemma expDich_weighted_evol_range_le {ν : ℝ} (hν_lt : ν < α) {t₀ t : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) {x : X} (hx : P t₀ x = x) :
    Real.exp (ν * (t - t₀)) * ‖T t t₀ x‖ ≤ N * ‖x‖ := by
  have hN : 0 ≤ N := by linarith [hdich.2.2.1]
  have h1 : ‖T t t₀ x‖ ≤ N * Real.exp (-α * (t - t₀)) * ‖x‖ := by
    rw [show T t t₀ x = ((T t t₀).comp (P t₀)) x by rw [ContinuousLinearMap.comp_apply, hx]]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (expDich_fwd_norm hdich ht₀ ht) (norm_nonneg _))
  have hexp : Real.exp (ν * (t - t₀)) * Real.exp (-α * (t - t₀)) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [sub_nonneg.mpr ht]
  exact (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans <|
    (by ring : _ = (Real.exp (ν * (t - t₀)) * Real.exp (-α * (t - t₀))) *
      (N * ‖x‖)).le.trans (mul_le_of_le_one_left (by positivity) hexp)

variable (hT : IsHalfLineEvolutionFamily T)

include hT

private lemma expDich_proj_norm {t : ℝ} (ht : 0 ≤ t) : ‖P t‖ ≤ N := by
  have h := expDich_fwd_norm hdich ht le_rfl
  rwa [hT.diag ht, ContinuousLinearMap.id_comp, sub_self, mul_zero, Real.exp_zero, mul_one] at h

private lemma expDich_contEvolBack_apply_evol {t r₀ r : ℝ}
    (ht : 0 ≤ t) (htr₀ : t ≤ r₀) (hr₀r : r₀ ≤ r) (x : X) :
    contEvolBack T P t r (T r r₀ x) = contEvolBack T P t r₀ x := by
  have hr₀ : 0 ≤ r₀ := ht.trans htr₀; have hr : 0 ≤ r := hr₀.trans hr₀r
  have h1 : T r r₀ (P r₀ x) = P r (T r r₀ x) :=
    DFunLike.congr_fun (hdich.2.2.2.2.1 r hr r₀ hr₀ hr₀r) x
  have h2 : contEvolBack T P t r (P r (T r r₀ x)) = 0 := by
    simpa only [ContinuousLinearMap.comp_apply, zero_apply] using
      DFunLike.congr_fun (contEvolBack_comp_proj (T := T) (P := P) (t := t) (s := r)) (T r r₀ x)
  have h3 := (apply_contEvolBack (hdich.2.2.2.1 r₀ hr₀)
    (hdich.2.2.2.2.2.1 r₀ hr₀ t ht htr₀) x).symm
  conv_lhs => rw [show x = P r₀ x + (ContinuousLinearMap.id ℝ X - P r₀) x by simp]
  rw [map_add, h1, h3, hT.comp_apply hr hr₀ ht htr₀ hr₀r, map_add, h2, zero_add,
    contEvolBack_apply_evol_of_mem_ker (hdich.2.2.2.1 r hr)
      (hdich.2.2.2.2.2.1 r hr t ht (htr₀.trans hr₀r)) (contEvolBack_apply_mem_ker T P t r₀ x)]

private lemma expDich_evol_apply_contEvolBack {s t r : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htr : t ≤ r) (x : X) :
    T t s (contEvolBack T P s r x) = contEvolBack T P t r x := by
  have ht : 0 ≤ t := hs.trans hst; have hr : 0 ≤ r := ht.trans htr
  have hback : contEvolBack T P s r x = contEvolBack T P s t (contEvolBack T P t r x) :=
    (DFunLike.congr_fun (contEvolBack_comp (T := T) (P := P) (hT.comp hr ht hs hst htr)
      (hdich.2.2.2.1 t ht) (hdich.2.2.2.1 r hr)
      (hdich.2.2.2.2.2.1 t ht s hs hst) (hdich.2.2.2.2.2.1 r hr t ht htr)) x).symm
  rw [hback, apply_contEvolBack (hdich.2.2.2.1 t ht) (hdich.2.2.2.2.2.1 t ht s hs hst)]
  simp [proj_apply_contEvolBack T P t r x]

private lemma expDich_evol_sub_proj {s r t : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (x : X) :
    T t r ((ContinuousLinearMap.id ℝ X - P r) x) = T t s (contEvolBack T P s r x) := by
  have hr : 0 ≤ r := hs.trans hsr
  rw [← apply_contEvolBack (hdich.2.2.2.1 r hr) (hdich.2.2.2.2.2.1 r hr s hs hsr) x,
    hT.comp_apply (hr.trans hrt) hr hs hsr hrt]

private lemma expDich_splitting :
    (∀ t ≥ 0, IsClosed (LinearMap.range (P t : X →ₗ[ℝ] X) : Set X) ∧
      IsClosed (LinearMap.ker (P t : X →ₗ[ℝ] X) : Set X) ∧
      IsCompl (LinearMap.range (P t : X →ₗ[ℝ] X)) (LinearMap.ker (P t : X →ₗ[ℝ] X))) ∧
    (∃ δ > 0, ∀ t ≥ 0, ∀ v₀ ∈ LinearMap.range (P t : X →ₗ[ℝ] X),
      ∀ v₁ ∈ LinearMap.ker (P t : X →ₗ[ℝ] X),
        ‖v₀‖ = 1 → ‖v₁‖ = 1 → δ ≤ ‖v₀ + v₁‖) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hdich.2.2.1
  refine ⟨fun t ht ↦ ?_,
    ⟨1 / N, by positivity, fun t ht v₀ ⟨y, hy⟩ v₁ hv₁ hv₀n _ ↦ ?_⟩⟩
  · have hidem : IsIdempotentElem (P t) := hdich.2.2.2.1 t ht
    have hrange_eq : (LinearMap.range (P t : X →ₗ[ℝ] X) : Set X) =
        (ContinuousLinearMap.id ℝ X - P t) ⁻¹' {0} := by
      ext x; simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        mem_preimage, mem_singleton_iff, sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
      exact ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, idempotent_apply hidem y],
        fun hx ↦ ⟨x, hx.symm⟩⟩
    refine ⟨hrange_eq ▸
        isClosed_singleton.preimage (ContinuousLinearMap.id ℝ X - P t).continuous,
      isClosed_singleton.preimage (P t).continuous, ?_⟩
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
    refine ⟨fun x ⟨⟨y, hy⟩, hx⟩ ↦ ?_, fun x _ ↦ Submodule.mem_sup.mpr ⟨P t x,
        LinearMap.mem_range_self (P t : X →ₗ[ℝ] X) x, x - P t x, ?_, add_sub_cancel _ _⟩⟩
    · change P t y = x at hy; subst hy; change P t (P t y) = 0 at hx
      rwa [idempotent_apply hidem y] at hx
    · change P t (x - P t x) = 0; rw [map_sub, idempotent_apply hidem x, sub_self]
  · change P t y = v₀ at hy; subst hy; have hv₁0 : P t v₁ = 0 := hv₁
    refine (div_le_iff₀' hNpos).mpr ?_
    calc (1 : ℝ) = ‖P t (P t y + v₁)‖ := by
          rw [map_add, idempotent_apply (hdich.2.2.2.1 t ht) y, hv₁0, add_zero, hv₀n]
      _ ≤ N * ‖P t y + v₁‖ := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (expDich_proj_norm hdich hT ht) (norm_nonneg _))

private lemma aestronglyMeasurable_fwd {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t)
    {g : ℝ → X} (hg : ContinuousOn g (Ici t₀)) :
    AEStronglyMeasurable (fun r ↦ T t r (P r (g r))) (volume.restrict (Ioc t₀ t)) := by
  have hα : 0 < α := hdich.1; have hN : 0 ≤ N := by linarith [hdich.2.2.1]
  refine aestronglyMeasurable_of_continuousWithinAt_Ici_ae ?_
  have hae : ∀ᵐ r ∂volume.restrict (Ioc t₀ t), r ∈ Ioo t₀ t := by
    rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
    refine measure_mono_null (fun r hr ↦ ?_) (measure_singleton t)
    simp only [Set.mem_ofPred_eq, not_imp, mem_Ioc, mem_Ioo, not_and_or, not_lt] at hr
    exact le_antisymm hr.1.2 (hr.2.resolve_left (not_le.mpr hr.1.1))
  filter_upwards [hae] with r₀ hr₀
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hclose⟩ :=
    continuousWithinAt_sub_evol hT ht₀ hr₀.1.le hg (by positivity : 0 < ε / (N + 1))
  refine ⟨min δ₁ (t - r₀), lt_min hδ₁ (sub_pos.mpr hr₀.2), fun r hr hdist ↦ ?_⟩
  have hrt : r ≤ t := by
    linarith [(Real.dist_eq r r₀ ▸ hdist).trans_le (min_le_right _ _), le_abs_self (r - r₀)]
  have hr₀0 : 0 ≤ r₀ := ht₀.trans hr₀.1.le; have hr0 : 0 ≤ r := hr₀0.trans hr
  have hcomm : T r r₀ (P r₀ (g r₀)) = P r (T r r₀ (g r₀)) :=
    DFunLike.congr_fun (hdich.2.2.2.2.1 r hr0 r₀ hr₀0 hr) (g r₀)
  rw [dist_eq_norm, ← hT.comp_apply (ht₀.trans ht) hr0 hr₀0 hr hrt, hcomm, ← map_sub,
    ← map_sub]
  exact (ContinuousLinearMap.le_opNorm ((T t r).comp (P r)) _).trans_lt <|
    (mul_le_mul ((expDich_fwd_norm hdich hr0 hrt).trans
      (mul_le_of_le_one_right hN (Real.exp_le_one_iff.mpr (by nlinarith))))
      (hclose r hr (hdist.trans_le (min_le_left _ _))).le (norm_nonneg _) hN).trans_lt <|
      (mul_lt_mul_of_pos_right (lt_add_one N) (by positivity)).trans_eq (by field_simp)

private lemma aestronglyMeasurable_bwd {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t)
    {g : ℝ → X} (hg : ContinuousOn g (Ici t₀)) :
    AEStronglyMeasurable (fun r ↦ contEvolBack T P t r (g r)) (volume.restrict (Ioi t)) := by
  have hα : 0 < α := hdich.1; have hN : 0 ≤ N := by linarith [hdich.2.2.1]
  refine aestronglyMeasurable_of_continuousWithinAt_Ici_ae ?_
  rw [ae_restrict_iff' measurableSet_Ioi]; refine Eventually.of_forall fun r₀ hr₀ ↦ ?_
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hclose⟩ :=
    continuousWithinAt_sub_evol hT ht₀ (ht.trans hr₀.le) hg (by positivity : 0 < ε / (N + 1))
  refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
  have htr : t ≤ r := le_trans hr₀.le hr
  rw [dist_eq_norm,
    ← expDich_contEvolBack_apply_evol hdich hT (ht₀.trans ht) hr₀.le hr (g r₀), ← map_sub]
  exact (ContinuousLinearMap.le_opNorm _ _).trans_lt <|
    (mul_le_mul ((expDich_bwd_norm hdich (ht₀.trans ht) htr).trans
      (mul_le_of_le_one_right hN (Real.exp_le_one_iff.mpr (by nlinarith))))
      (hclose r hr hdist).le (norm_nonneg _) hN).trans_lt <|
      (mul_lt_mul_of_pos_right (lt_add_one N) (by positivity)).trans_eq (by field_simp)

private lemma intervalIntegrable_fwd {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t)
    {g : ℝ → X} (hg : ContinuousOn g (Ici t₀))
    {M : ℝ} (hM : ∀ r ≥ t₀, ‖g r‖ ≤ M) :
    IntervalIntegrable (fun r ↦ T t r (P r (g r))) volume t₀ t := by
  have hα : 0 < α := hdich.1; have hN : 0 ≤ N := by linarith [hdich.2.2.1]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  refine (integrableOn_const (C := N * max M 0) (hs := measure_Ioc_lt_top.ne)).mono'
    (aestronglyMeasurable_fwd hdich hT ht₀ ht hg) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]; refine Eventually.of_forall fun r hr ↦
    (ContinuousLinearMap.le_opNorm ((T t r).comp (P r)) _).trans <|
      mul_le_mul ((expDich_fwd_norm hdich (ht₀.trans hr.1.le) hr.2).trans
        (mul_le_of_le_one_right hN (Real.exp_le_one_iff.mpr (by nlinarith [hr.2]))))
        ((hM r hr.1.le).trans (le_max_left M 0)) (norm_nonneg _) hN

private lemma integrableOn_bwd {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) {g : ℝ → X}
    (hg : ContinuousOn g (Ici t₀)) {M : ℝ} (hM : ∀ r ≥ t₀, ‖g r‖ ≤ M) :
    IntegrableOn (fun r ↦ contEvolBack T P t r (g r)) (Ioi t) := by
  have hα : 0 < α := hdich.1; have hN : 0 ≤ N := by linarith [hdich.2.2.1]
  refine ((integrableOn_exp_neg_mul_sub_Ioi hα t).const_mul (N * max M 0)).mono'
    (aestronglyMeasurable_bwd hdich hT ht₀ ht hg) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]; refine Eventually.of_forall fun r hr ↦
    (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul (expDich_bwd_norm hdich (ht₀.trans ht) hr.le)
        ((hM r (ht.trans hr.le)).trans (le_max_left M 0)) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)

private lemma intervalIntegrable_evol {t₀ s t : ℝ} (ht₀ : 0 ≤ t₀) (hs : t₀ ≤ s)
    (hst : s ≤ t) {g : ℝ → X} (hg : ContinuousOn g (Ici t₀))
    {M : ℝ} (hM : ∀ r ≥ t₀, ‖g r‖ ≤ M) :
    IntervalIntegrable (fun r ↦ T t r (g r)) volume s t := by
  have hs0 : 0 ≤ s := ht₀.trans hs; have hg_s := hg.mono (Ici_subset_Ici.mpr hs)
  have hM_s : ∀ r ≥ s, ‖g r‖ ≤ M := fun r hr ↦ hM r (hs.trans hr)
  have hsum := (intervalIntegrable_fwd hdich hT hs0 hst hg_s hM_s).add <|
    intervalIntegrable_clm_comp (T t s) <| (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
      ((integrableOn_bwd hdich hT hs0 le_rfl hg_s hM_s).mono_set Ioc_subset_Ioi_self)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at hsum ⊢
  exact hsum.congr_fun (fun r hr ↦ by
    dsimp only; rw [← expDich_evol_sub_proj hdich hT hs0 hr.1.le hr.2 (g r), ← map_add]; simp)
    measurableSet_Ioc

private lemma continuousOn_fwd_integral {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {g : ℝ → X} (hg : ContinuousOn g (Ici t₀))
    {M : ℝ} (hM : ∀ r ≥ t₀, ‖g r‖ ≤ M) :
    ContinuousOn (fun t ↦ ∫ r in t₀..t, T t r (P r (g r))) (Ici t₀) := by
  have hα : 0 < α := hdich.1; have hN : 0 ≤ N := by linarith [hdich.2.2.1]
  intro t₁ ht₁; set b := t₁ + 1; have htb : t₁ < b := lt_add_one t₁
  let F : ℝ → ℝ → X := fun t r ↦ (Ioc t₀ t).indicator (fun r ↦ T t r (P r (g r))) r
  have heq : ∀ t ∈ Icc t₀ b,
      (∫ r in t₀..t, T t r (P r (g r))) = ∫ r in Ioc t₀ b, F t r := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht.1, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext r; by_cases hr : r ∈ Ioc t₀ t
    · simp [F, hr, Ioc_subset_Ioc_right ht.2 hr]
    · by_cases hrb : r ∈ Ioc t₀ b <;> simp [F, hr, hrb]
  have hcont_Icc : ContinuousWithinAt (fun t ↦ ∫ r in Ioc t₀ b, F t r) (Icc t₀ b) t₁ := by
    refine continuousWithinAt_of_dominated (bound := fun _ ↦ N * max M 0) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · refine Eventually.of_forall fun t ↦ ?_
      by_cases ht : t₀ < t
      · exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
          (aestronglyMeasurable_fwd hdich hT ht₀ ht.le hg)).restrict
      · rw [show F t = 0 by ext r; simp [F, Ioc_eq_empty ht]]; exact aestronglyMeasurable_zero
    · refine eventually_nhdsWithin_of_forall fun t _ ↦ ?_
      rw [ae_restrict_iff' measurableSet_Ioc]; refine Eventually.of_forall fun r _ ↦ ?_
      by_cases hrt : r ∈ Ioc t₀ t
      · simp only [F, indicator_of_mem hrt]
        exact (ContinuousLinearMap.le_opNorm ((T t r).comp (P r)) _).trans <|
          mul_le_mul ((expDich_fwd_norm hdich (ht₀.trans hrt.1.le) hrt.2).trans
            (mul_le_of_le_one_right hN (Real.exp_le_one_iff.mpr (by nlinarith [hrt.2]))))
            ((hM r hrt.1.le).trans (le_max_left M 0)) (norm_nonneg _) hN
      · simp only [F, indicator_of_notMem hrt, norm_zero]; positivity
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [show ∀ᵐ r ∂volume, r ≠ t₁ by rw [ae_iff]; simp] with r hr_ne hr_mem
      rcases lt_or_gt_of_ne hr_ne with hlt | hgt
      · have hr0 : 0 ≤ r := ht₀.trans hr_mem.1.le
        have hTc := (hT.continuousOn hr0 (P r (g r)) t₁ ⟨hr0.trans hlt.le, hlt.le⟩).mono
          fun t (ht : t ∈ Icc t₀ b ∩ Ioi r) ↦ ⟨hr0.trans ht.2.le, ht.2.le⟩
        refine (hTc.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin (Icc t₀ b)
          (isOpen_Ioi.mem_nhds hlt))).congr_of_eventuallyEq ?_ (by simp [F, hr_mem.1, hlt.le])
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hlt)] with t ht
        simp [F, hr_mem.1, ht.le]
      · refine (continuousWithinAt_const :
            ContinuousWithinAt (fun _ : ℝ ↦ (0 : X)) (Icc t₀ b) t₁).congr_of_eventuallyEq ?_
          (by simp [F, not_le.mpr hgt])
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hgt)] with t ht
        simp [F, not_le.mpr ht]
  exact (hcont_Icc.congr (fun t ht ↦ heq t ht)
    (heq t₁ ⟨ht₁, htb.le⟩)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, htb, fun t ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩)

end Dichotomy

private noncomputable def lpUnweight (t₀ ν : ℝ) (w : Ici t₀ →ᵇ X) (r : ℝ) : X :=
  Real.exp (-ν * (max r t₀ - t₀)) • w ⟨max r t₀, le_max_right r t₀⟩

private lemma lpUnweight_eq_of_ge {t₀ : ℝ} (ν : ℝ) (w : Ici t₀ →ᵇ X) {r : ℝ}
    (hr : t₀ ≤ r) : lpUnweight t₀ ν w r = Real.exp (-ν * (r - t₀)) • w ⟨r, hr⟩ := by
  simp only [lpUnweight, max_eq_left hr]

private lemma continuousOn_lpUnweight {t₀ : ℝ} (ν : ℝ) (w : Ici t₀ →ᵇ X) :
    ContinuousOn (lpUnweight t₀ ν w) (Ici t₀) :=
  ((Real.continuous_exp.comp
    (continuous_const.mul ((continuous_id.max continuous_const).sub continuous_const))).smul
    (w.continuous.comp ((continuous_id.max continuous_const).subtype_mk _))).continuousOn

private lemma norm_lpUnweight_le_norm {t₀ ν : ℝ} (hν : 0 ≤ ν) (w : Ici t₀ →ᵇ X)
    {r : ℝ} (hr : t₀ ≤ r) : ‖lpUnweight t₀ ν w r‖ ≤ ‖w‖ := by
  rw [lpUnweight_eq_of_ge ν w hr, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (Real.exp_nonneg _)).trans
    (mul_le_of_le_one_left (norm_nonneg w) (Real.exp_le_one_iff.mpr (by nlinarith)))

private noncomputable def lpInt (d : LPSetup X) (t₀ : ℝ) (u : ℝ → X) (t : ℝ) : X :=
  (∫ r in t₀..t, d.T t r (d.P r (d.f r (u r)))) -
    ∫ r in Ioi t, contEvolBack d.T d.P t r (d.f r (u r))

private lemma lp_exp_diff_bound (d : LPSetup X) {ν' : ℝ} (hν'_nonneg : 0 ≤ ν')
    (hν'_lt : ν' < d.α) {t₀ K : ℝ} (ht₀ : 0 ≤ t₀) (hK : 0 ≤ K)
    {u₁ u₂ : ℝ → X} (hu₁_cont : ContinuousOn u₁ (Ici t₀))
    (hu₁_bdd : IsBoundedOnIci t₀ u₁) (hu₂_cont : ContinuousOn u₂ (Ici t₀))
    (hu₂_bdd : IsBoundedOnIci t₀ u₂)
    (hdiff_u : ∀ r ≥ t₀, ‖u₁ r - u₂ r‖ ≤ Real.exp (-ν' * (r - t₀)) * K)
    {t : ℝ} (ht : t₀ ≤ t) :
    Real.exp (ν' * (t - t₀)) * ‖lpInt d t₀ u₁ t - lpInt d t₀ u₂ t‖ ≤
      (2 * d.c * d.N * d.α / (d.α ^ 2 - ν' ^ 2)) * K := by
  have hα : 0 < d.α := d.hdich.1; have hN : 0 ≤ d.N := by linarith [d.hdich.2.2.1]
  have hc := d.hc; have hαsub : 0 < d.α - ν' := sub_pos.mpr hν'_lt
  have hαadd : 0 < d.α + ν' := by linarith
  obtain ⟨M₁, hM₁⟩ := hu₁_bdd; obtain ⟨M₂, hM₂⟩ := hu₂_bdd
  have hi1 := intervalIntegrable_fwd d.hdich d.hT ht₀ ht
    (comp_nonlin_cont d.hf_cont ht₀ hu₁_cont) (comp_nonlin_bdd d.hf0 d.hf_lip ht₀ hM₁)
  have hi2 := intervalIntegrable_fwd d.hdich d.hT ht₀ ht
    (comp_nonlin_cont d.hf_cont ht₀ hu₂_cont) (comp_nonlin_bdd d.hf0 d.hf_lip ht₀ hM₂)
  have hb1 := integrableOn_bwd d.hdich d.hT ht₀ ht
    (comp_nonlin_cont d.hf_cont ht₀ hu₁_cont) (comp_nonlin_bdd d.hf0 d.hf_lip ht₀ hM₁)
  have hb2 := integrableOn_bwd d.hdich d.hT ht₀ ht
    (comp_nonlin_cont d.hf_cont ht₀ hu₂_cont) (comp_nonlin_bdd d.hf0 d.hf_lip ht₀ hM₂)
  have hrearr : lpInt d t₀ u₁ t - lpInt d t₀ u₂ t =
      (∫ r in t₀..t, d.T t r (d.P r (d.f r (u₁ r) - d.f r (u₂ r)))) -
        ∫ r in Ioi t, contEvolBack d.T d.P t r (d.f r (u₁ r) - d.f r (u₂ r)) := by
    dsimp only [lpInt]; rw [sub_sub_sub_comm, ← intervalIntegral.integral_sub hi1 hi2,
      ← integral_sub hb1 hb2]
    congr 1
    · exact intervalIntegral.integral_congr fun r _ ↦ by rw [map_sub, map_sub]
    · exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [map_sub]
  have hexp_cancel : Real.exp (ν' * (t - t₀)) * Real.exp (-ν' * (t - t₀)) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have hfwd : Real.exp (ν' * (t - t₀)) *
      ‖∫ r in t₀..t, d.T t r (d.P r (d.f r (u₁ r) - d.f r (u₂ r)))‖ ≤
      (d.c * d.N / (d.α - ν')) * K := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun r ↦ d.T t r (d.P r (d.f r (u₁ r) - d.f r (u₂ r))))
      (g := fun r ↦
        d.c * d.N * K * Real.exp (-ν' * (t - t₀)) * Real.exp (-(d.α - ν') * (t - r)))
      ht (Eventually.of_forall fun r hr ↦ by
        have hr0 : 0 ≤ r := ht₀.trans hr.1.le
        have hexp : Real.exp (-d.α * (t - r)) * Real.exp (-ν' * (r - t₀)) =
            Real.exp (-ν' * (t - t₀)) * Real.exp (-(d.α - ν') * (t - r)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        exact (ContinuousLinearMap.le_opNorm ((d.T t r).comp (d.P r)) _).trans <|
          (mul_le_mul (expDich_fwd_norm d.hdich hr0 hr.2)
            ((d.hf_lip r hr0 _ _).trans (mul_le_mul_of_nonneg_left (hdiff_u r hr.1.le) d.hc))
            (norm_nonneg _) (by positivity)).trans_eq
            (by linear_combination d.c * d.N * K * hexp))
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable _ _)
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (ν' * (t - t₀)))
    rw [intervalIntegral.integral_const_mul] at hmul
    set I := ∫ r in t₀..t, Real.exp (-(d.α - ν') * (t - r))
    refine hmul.trans ?_
    rw [show Real.exp (ν' * (t - t₀)) * (d.c * d.N * K * Real.exp (-ν' * (t - t₀)) * I) =
      d.c * d.N * K * I by linear_combination (d.c * d.N * K * I) * hexp_cancel]
    exact (mul_le_mul_of_nonneg_left (integral_exp_neg_mul_sub_le hαsub)
      (by positivity)).trans_eq (by ring)
  have hbwd : Real.exp (ν' * (t - t₀)) *
      ‖∫ r in Ioi t, contEvolBack d.T d.P t r (d.f r (u₁ r) - d.f r (u₂ r))‖ ≤
      (d.c * d.N / (d.α + ν')) * K := by
    have hle : ‖∫ r in Ioi t, contEvolBack d.T d.P t r (d.f r (u₁ r) - d.f r (u₂ r))‖ ≤
        ∫ r in Ioi t,
          d.c * d.N * K * Real.exp (-ν' * (t - t₀)) * Real.exp (-(d.α + ν') * (r - t)) :=
      (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on
        (IntegrableOn.congr_fun (hb1.sub hb2).norm
          (fun _ _ ↦ by simp [map_sub]) measurableSet_Ioi)
        ((integrableOn_exp_neg_mul_sub_Ioi hαadd t).const_mul
          (d.c * d.N * K * Real.exp (-ν' * (t - t₀))))
        measurableSet_Ioi fun r hr ↦ by
          have hexp : Real.exp (-d.α * (r - t)) * Real.exp (-ν' * (r - t₀)) =
              Real.exp (-ν' * (t - t₀)) * Real.exp (-(d.α + ν') * (r - t)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          exact (ContinuousLinearMap.le_opNorm _ _).trans <|
            (mul_le_mul (expDich_bwd_norm d.hdich (ht₀.trans ht) hr.le)
              ((d.hf_lip r ((ht₀.trans ht).trans hr.le) _ _).trans
                (mul_le_mul_of_nonneg_left (hdiff_u r (ht.trans hr.le)) d.hc))
              (norm_nonneg _) (by positivity)).trans_eq
              (by linear_combination d.c * d.N * K * hexp)
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (ν' * (t - t₀)))
    rw [integral_const_mul, integral_exp_neg_mul_sub_Ioi hαadd t] at hmul
    exact hmul.trans_eq <| by
      linear_combination (d.c * d.N * K * (1 / (d.α + ν'))) * hexp_cancel
  have hq_id : d.c * d.N / (d.α - ν') + d.c * d.N / (d.α + ν') =
      2 * d.c * d.N * d.α / (d.α ^ 2 - ν' ^ 2) := by
    have h3 : d.α ^ 2 - ν' ^ 2 ≠ 0 := by nlinarith
    field_simp; ring
  rw [hrearr]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_nonneg _)).trans <|
    (mul_add _ _ _).le.trans <| (add_le_add hfwd hbwd).trans_eq <| by rw [← add_mul, hq_id]

private lemma lp_weighted_diff_bound (d : LPSetup X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (w₁ w₂ : Ici t₀ →ᵇ X) {t : ℝ} (ht : t₀ ≤ t) :
    Real.exp (d.ν * (t - t₀)) *
      ‖lpInt d t₀ (lpUnweight t₀ d.ν w₁) t -
        lpInt d t₀ (lpUnweight t₀ d.ν w₂) t‖ ≤
      (2 * d.c * d.N * d.α / (d.α ^ 2 - d.ν ^ 2)) * ‖w₁ - w₂‖ :=
  lp_exp_diff_bound d d.hν_pos.le d.hν_lt ht₀ (norm_nonneg _)
    (continuousOn_lpUnweight d.ν w₁)
    ⟨‖w₁‖, fun _ ↦ norm_lpUnweight_le_norm d.hν_pos.le w₁⟩
    (continuousOn_lpUnweight d.ν w₂)
    ⟨‖w₂‖, fun _ ↦ norm_lpUnweight_le_norm d.hν_pos.le w₂⟩
    (fun r hr ↦ by
      rw [lpUnweight_eq_of_ge d.ν w₁ hr, lpUnweight_eq_of_ge d.ν w₂ hr, ← smul_sub,
        norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        ((w₁ - w₂).norm_coe_le_norm ⟨r, hr⟩) (Real.exp_nonneg _)) ht

private lemma lp_fixedPt_unique (d : LPSetup X) (hq : 2 * d.c * d.N / d.α < 1)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {v : X} {u₁ u₂ : ℝ → X}
    (hu₁_cont : ContinuousOn u₁ (Ici t₀)) (hu₁_bdd : IsBoundedOnIci t₀ u₁)
    (hu₂_cont : ContinuousOn u₂ (Ici t₀)) (hu₂_bdd : IsBoundedOnIci t₀ u₂)
    (hfp₁ : ∀ t ≥ t₀, u₁ t = d.T t t₀ v + lpInt d t₀ u₁ t)
    (hfp₂ : ∀ t ≥ t₀, u₂ t = d.T t t₀ v + lpInt d t₀ u₂ t) :
    ∀ t ≥ t₀, u₁ t = u₂ t := by
  have hα : 0 < d.α := d.hdich.1
  obtain ⟨M₁, hM₁⟩ := hu₁_bdd; obtain ⟨M₂, hM₂⟩ := hu₂_bdd
  set D := sSup ((fun t ↦ ‖u₁ t - u₂ t‖) '' Ici t₀)
  have hD_bdd : BddAbove ((fun t ↦ ‖u₁ t - u₂ t‖) '' Ici t₀) := ⟨M₁ + M₂, by
    rintro _ ⟨t, ht, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hM₁ t ht) (hM₂ t ht))⟩
  have hD_nonneg : 0 ≤ D := (norm_nonneg _).trans (le_csSup hD_bdd ⟨t₀, le_rfl, rfl⟩)
  have hle_D : ∀ r ≥ t₀, ‖u₁ r - u₂ r‖ ≤ D :=
    fun r hr ↦ le_csSup hD_bdd ⟨r, hr, rfl⟩
  have hD_le : D ≤ (2 * d.c * d.N / d.α) * D :=
    csSup_le ⟨‖u₁ t₀ - u₂ t₀‖, ⟨t₀, le_rfl, rfl⟩⟩ <| by
      rintro _ ⟨t, ht, rfl⟩; dsimp only
      have h0 := lp_exp_diff_bound d le_rfl hα ht₀ hD_nonneg
        hu₁_cont ⟨M₁, hM₁⟩ hu₂_cont ⟨M₂, hM₂⟩ (by simpa using hle_D) ht
      have hq0 : 2 * d.c * d.N * d.α / (d.α ^ 2 - 0 ^ 2) = 2 * d.c * d.N / d.α := by
        field_simp; ring
      rw [zero_mul, Real.exp_zero, one_mul, hq0] at h0
      rwa [show u₁ t - u₂ t = lpInt d t₀ u₁ t - lpInt d t₀ u₂ t by
        rw [hfp₁ t ht, hfp₂ t ht]; abel]
  have hD0 : D = 0 := by nlinarith
  exact fun t ht ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (hD0 ▸ hle_D t ht))

end Helpers

/-! ### 3. Banach-space Lyapunov–Perron contraction and global stable manifold theorem -/

section MainTheorem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma continuousOn_bwd_integral [CompleteSpace X] (d : LPSetup X) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) {g : ℝ → X} (hg : ContinuousOn g (Ici t₀))
    {M : ℝ} (hM : ∀ r ≥ t₀, ‖g r‖ ≤ M) :
    ContinuousOn (fun t ↦ ∫ r in Ioi t, contEvolBack d.T d.P t r (g r)) (Ici t₀) := by
  have hint0 := integrableOn_bwd d.hdich d.hT ht₀ le_rfl hg hM
  let w : ℝ → X := fun t ↦ (∫ r in Ioi t₀, contEvolBack d.T d.P t₀ r (g r)) -
    ∫ r in t₀..t, contEvolBack d.T d.P t₀ r (g r)
  have hw_eq : ∀ t ≥ t₀,
      (∫ r in Ioi t, contEvolBack d.T d.P t r (g r)) = d.T t t₀ (w t) := fun t ht ↦ by
    have hint_Ioi := hint0.mono_set (Ioi_subset_Ioi ht)
    rw [show w t = ∫ r in Ioi t, contEvolBack d.T d.P t₀ r (g r) by
      dsimp only [w]
      rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint0.mono_set Ioc_subset_Ioi_self) hint_Ioi, intervalIntegral.integral_of_le ht,
        add_sub_cancel_left], ← (d.T t t₀).integral_comp_comm hint_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦
      (expDich_evol_apply_contEvolBack d.hdich d.hT ht₀ ht hr.le (g r)).symm
  have hw_cont : ContinuousOn w (Ici t₀) := by
    refine continuousOn_const.sub fun t₁ ht₁ ↦ ?_
    have ht₁b : t₀ ≤ t₁ + 1 := by linarith [show t₀ ≤ t₁ from ht₁]
    have hc := intervalIntegral.continuousOn_primitive_interval'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁b).mpr
        (hint0.mono_set Ioc_subset_Ioi_self)) left_mem_uIcc
    rw [uIcc_of_le ht₁b] at hc
    exact (hc t₁ ⟨ht₁, (lt_add_one t₁).le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Iio (t₁ + 1), isOpen_Iio, lt_add_one t₁, fun t ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩)
  refine ContinuousOn.congr (f := fun t ↦ d.T t t₀ (w t)) ?_ fun t ht ↦ hw_eq t ht
  intro t₁ ht₁; set b := t₁ + 1; have htb : t₁ < b := lt_add_one t₁
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ t : Icc t₀ b, ‖d.T t.1 t₀‖ ≤ K :=
    banach_steinhaus fun x ↦ by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((d.hT.continuousOn ht₀ x).mono fun t ht ↦ ⟨ht₀.trans ht.1, ht.1⟩)
      exact ⟨C, fun t ↦ hC t.1 t.2⟩
  have hcont_Icc : ContinuousWithinAt (fun t ↦ d.T t t₀ (w t)) (Icc t₀ b) t₁ := by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hw_close⟩ := Metric.continuousWithinAt_iff.mp
      ((hw_cont t₁ ht₁).mono fun t (ht : t ∈ Icc t₀ b) ↦ ht.1)
      (ε / (2 * (max K 0 + 1))) (by positivity)
    obtain ⟨δ₂, hδ₂, hT_close⟩ := Metric.continuousWithinAt_iff.mp
      ((d.hT.continuousOn ht₀ (w t₁) t₁ ⟨ht₀.trans ht₁, ht₁⟩).mono
        fun t (ht : t ∈ Icc t₀ b) ↦ ⟨ht₀.trans ht.1, ht.1⟩) (ε / 2) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
    have hws : ‖w t - w t₁‖ < ε / (2 * (max K 0 + 1)) := by
      simpa [dist_eq_norm] using hw_close ht (hdist.trans_le (min_le_left _ _))
    have h1 : ‖d.T t t₀ (w t - w t₁)‖ < ε / 2 :=
      (ContinuousLinearMap.le_opNorm _ _).trans_lt <|
        (mul_le_mul ((hK ⟨t, ht⟩).trans (le_max_left K 0)) hws.le (norm_nonneg _)
          (le_max_right K 0)).trans_lt <|
          (mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)).trans_eq (by field_simp)
    have h2 : ‖d.T t t₀ (w t₁) - d.T t₁ t₀ (w t₁)‖ < ε / 2 := by
      simpa [dist_eq_norm] using hT_close ht (hdist.trans_le (min_le_right _ _))
    change dist ((d.T t t₀) (w t)) ((d.T t₁ t₀) (w t₁)) < ε
    rw [dist_eq_norm, show (d.T t t₀) (w t) - (d.T t₁ t₀) (w t₁) =
        (d.T t t₀) (w t - w t₁) + ((d.T t t₀) (w t₁) - (d.T t₁ t₀) (w t₁)) by
      rw [(d.T t t₀).map_sub (w t) (w t₁), sub_add_sub_cancel]]
    exact (norm_add_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))
  exact hcont_Icc.mono_of_mem_nhdsWithin <|
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, htb, fun t ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩

private lemma mildSol_of_lp_fixedPt [CompleteSpace X] (d : LPSetup X) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) {v : X} {u : ℝ → X} (hu_cont : ContinuousOn u (Ici t₀))
    (hu_bdd : IsBoundedOnIci t₀ u)
    (hfp : ∀ t ≥ t₀, u t = d.T t t₀ v + lpInt d t₀ u t) :
    IsSemilinearMildSolOn d.T d.f t₀ u := by
  obtain ⟨M, hM⟩ := hu_bdd
  have hg_cont := comp_nonlin_cont d.hf_cont ht₀ hu_cont
  have hg_bdd := comp_nonlin_bdd d.hf0 d.hf_lip ht₀ hM
  refine ⟨hu_cont, fun t ht s hs hst ↦ ?_⟩
  have hs0 : 0 ≤ s := ht₀.trans hs; have ht0 : 0 ≤ t := hs0.trans hst
  have hg_s := hg_cont.mono (Ici_subset_Ici.mpr hs)
  have hM_s : ∀ r ≥ s, ‖d.f r (u r)‖ ≤ max d.c 0 * max M 0 :=
    fun r hr ↦ hg_bdd r (hs.trans hr)
  have hfwd_t₀s : IntervalIntegrable (fun r ↦ d.T t r (d.P r (d.f r (u r)))) volume t₀ s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr <|
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp (intervalIntegrable_clm_comp
        (d.T t s) (intervalIntegrable_fwd d.hdich d.hT ht₀ hs hg_cont hg_bdd))).congr_fun
        (fun r hr ↦ d.hT.comp_apply ht0 hs0 (ht₀.trans hr.1.le) hr.2 hst _) measurableSet_Ioc
  have hfwd_st := intervalIntegrable_fwd d.hdich d.hT hs0 hst hg_s hM_s
  have hI1 : (∫ r in t₀..t, d.T t r (d.P r (d.f r (u r)))) =
      d.T t s (∫ r in t₀..s, d.T s r (d.P r (d.f r (u r)))) +
        ∫ r in s..t, d.T t r (d.P r (d.f r (u r))) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hfwd_t₀s hfwd_st]; congr 1
    rw [← (d.T t s).intervalIntegral_comp_comm
      (intervalIntegrable_fwd d.hdich d.hT ht₀ hs hg_cont hg_bdd)]
    exact intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hs] at hr
      exact (d.hT.comp_apply ht0 hs0 (ht₀.trans hr.1) hr.2 hst _).symm
  have hint_s := integrableOn_bwd d.hdich d.hT hs0 le_rfl hg_s hM_s
  have hint_st := hint_s.mono_set (Ioc_subset_Ioi_self : Ioc s t ⊆ Ioi s)
  have hint_t := hint_s.mono_set (Ioi_subset_Ioi hst)
  have hI2 : d.T t s (∫ r in Ioi s, contEvolBack d.T d.P s r (d.f r (u r))) =
      (∫ r in s..t, d.T t r ((ContinuousLinearMap.id ℝ X - d.P r) (d.f r (u r)))) +
        ∫ r in Ioi t, contEvolBack d.T d.P t r (d.f r (u r)) := by
    rw [← Ioc_union_Ioi_eq_Ioi hst, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint_st hint_t, ← intervalIntegral.integral_of_le hst, map_add]; congr 1
    · rw [← (d.T t s).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hint_st)]
      exact intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hst] at hr; exact (expDich_evol_sub_proj d.hdich d.hT hs0 hr.1 hr.2 _).symm
    · rw [← (d.T t s).integral_comp_comm hint_t]
      exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦
        expDich_evol_apply_contEvolBack d.hdich d.hT hs0 hst hr.le _
  have hint_sub : IntervalIntegrable
      (fun r ↦ d.T t r ((ContinuousLinearMap.id ℝ X - d.P r) (d.f r (u r)))) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr <|
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp (intervalIntegrable_clm_comp
        (d.T t s) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hint_st))).congr_fun
        (fun r hr ↦ (expDich_evol_sub_proj d.hdich d.hT hs0 hr.1.le hr.2 _).symm)
        measurableSet_Ioc
  have hsum_int : (∫ r in s..t, d.T t r (d.P r (d.f r (u r)))) +
      (∫ r in s..t, d.T t r ((ContinuousLinearMap.id ℝ X - d.P r) (d.f r (u r)))) =
      ∫ r in s..t, d.T t r (d.f r (u r)) := by
    rw [← intervalIntegral.integral_add hfwd_st hint_sub]
    exact intervalIntegral.integral_congr fun r _ ↦ by rw [← map_add]; simp
  have ht_eq := hfp t ht; have hs_eq := hfp s hs; dsimp only [lpInt] at ht_eq hs_eq
  rw [ht_eq, hs_eq, map_add, map_sub, d.hT.comp_apply ht0 hs0 ht₀ hs hst, hI1, hI2, ← hsum_int]
  abel

private lemma lp_fixedPt_of_mildSol [CompleteSpace X] (d : LPSetup X) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) {u : ℝ → X} (hu_sol : IsSemilinearMildSolOn d.T d.f t₀ u)
    (hu_bdd : IsBoundedOnIci t₀ u) :
    ∀ t ≥ t₀, u t = d.T t t₀ (d.P t₀ (u t₀)) + lpInt d t₀ u t := by
  have hα : 0 < d.α := d.hdich.1; have hN : 0 ≤ d.N := by linarith [d.hdich.2.2.1]
  obtain ⟨M, hM⟩ := hu_bdd
  have hg_cont := comp_nonlin_cont d.hf_cont ht₀ hu_sol.continuousOn
  have hg_bdd := comp_nonlin_bdd d.hf0 d.hf_lip ht₀ hM
  intro t ht; have ht0 : 0 ≤ t := ht₀.trans ht
  have hP : d.P t (u t) = d.T t t₀ (d.P t₀ (u t₀)) +
      ∫ r in t₀..t, d.T t r (d.P r (d.f r (u r))) := by
    have heq := congrArg (d.P t) (hu_sol.eq_integral ht le_rfl ht)
    have hcomm : d.P t (d.T t t₀ (u t₀)) = d.T t t₀ (d.P t₀ (u t₀)) :=
      (DFunLike.congr_fun (d.hdich.2.2.2.2.1 t ht0 t₀ ht₀ ht) (u t₀)).symm
    rw [map_add, ← (d.P t).intervalIntegral_comp_comm
      (intervalIntegrable_evol d.hdich d.hT ht₀ le_rfl ht hg_cont hg_bdd), hcomm] at heq
    rw [heq]; congr 1; exact intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le ht] at hr
      exact DFunLike.congr_fun (d.hdich.2.2.2.2.1 t ht0 r (ht₀.trans hr.1) hr.2).symm _
  have hQ : (ContinuousLinearMap.id ℝ X - d.P t) (u t) =
      -∫ r in Ioi t, contEvolBack d.T d.P t r (d.f r (u r)) := by
    have hR_eq : ∀ R ≥ t, (ContinuousLinearMap.id ℝ X - d.P t) (u t) =
        contEvolBack d.T d.P t R (u R) - ∫ r in t..R, contEvolBack d.T d.P t r (d.f r (u r)) :=
      fun R hR ↦ by
        have heq := congrArg (contEvolBack d.T d.P t R) (hu_sol.eq_integral (ht.trans hR) ht hR)
        rw [map_add, ← (contEvolBack d.T d.P t R).intervalIntegral_comp_comm
          (intervalIntegrable_evol d.hdich d.hT ht₀ ht hR hg_cont hg_bdd),
          expDich_contEvolBack_apply_evol d.hdich d.hT ht0 le_rfl hR (u t),
          contEvolBack_self (d.hT.diag ht0) (d.hdich.2.2.2.1 t ht0)] at heq
        have hint_eq : (∫ r in t..R, contEvolBack d.T d.P t R (d.T R r (d.f r (u r)))) =
            ∫ r in t..R, contEvolBack d.T d.P t r (d.f r (u r)) :=
          intervalIntegral.integral_congr fun r hr ↦ by
            rw [uIcc_of_le hR] at hr
            exact expDich_contEvolBack_apply_evol d.hdich d.hT ht0 hr.1 hr.2 _
        rw [hint_eq] at heq; exact eq_sub_of_add_eq heq.symm
    have hlim1 : Tendsto (fun R ↦ contEvolBack d.T d.P t R (u R)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun R ↦ d.N * max M 0 * Real.exp (-d.α * (R - t)))
        ((eventually_ge_atTop t).mono fun R hR ↦ (ContinuousLinearMap.le_opNorm _ _).trans <|
          (mul_le_mul (expDich_bwd_norm d.hdich ht0 hR)
            ((hM R (ht.trans hR)).trans (le_max_left M 0)) (norm_nonneg _)
            (by positivity)).trans_eq (by ring)) ?_
      simpa [sub_eq_add_neg] using
        (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
          (tendsto_atTop_add_const_right _ (-t) tendsto_id))).const_mul (d.N * max M 0)
    have hlim : Tendsto (fun R ↦ contEvolBack d.T d.P t R (u R) -
        ∫ r in t..R, contEvolBack d.T d.P t r (d.f r (u r))) atTop
        (𝓝 (-∫ r in Ioi t, contEvolBack d.T d.P t r (d.f r (u r)))) := by
      simpa using hlim1.sub (intervalIntegral_tendsto_integral_Ioi t
        (integrableOn_bwd d.hdich d.hT ht₀ ht hg_cont hg_bdd) tendsto_id)
    exact tendsto_nhds_unique tendsto_const_nhds
      (hlim.congr' ((eventually_ge_atTop t).mono fun R hR ↦ (hR_eq R hR).symm))
  calc u t = d.P t (u t) + (ContinuousLinearMap.id ℝ X - d.P t) (u t) := by simp
    _ = d.T t t₀ (d.P t₀ (u t₀)) + lpInt d t₀ u t := by
      dsimp only [lpInt]; rw [hP, hQ, sub_eq_add_neg]; abel

private noncomputable def lpWeightedOp [CompleteSpace X] (d : LPSetup X) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (v : LinearMap.range (d.P t₀ : X →ₗ[ℝ] X))
    (w : Ici t₀ →ᵇ X) : Ici t₀ →ᵇ X :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Ici t₀ ↦ Real.exp (d.ν * (t.1 - t₀)) •
      (d.T t.1 t₀ v + lpInt d t₀ (lpUnweight t₀ d.ν w) t.1))
    (by
      have hg_cont := comp_nonlin_cont d.hf_cont ht₀ (continuousOn_lpUnweight d.ν w)
      have hg_bdd := comp_nonlin_bdd d.hf0 d.hf_lip ht₀
        fun r hr ↦ norm_lpUnweight_le_norm d.hν_pos.le w hr
      have hc1 : ContinuousOn (fun t ↦ d.T t t₀ (v : X)) (Ici t₀) :=
        (d.hT.continuousOn ht₀ v).mono fun t ht ↦ ⟨ht₀.trans ht, ht⟩
      have hc_lp : ContinuousOn (fun t ↦ lpInt d t₀ (lpUnweight t₀ d.ν w) t) (Ici t₀) :=
        (continuousOn_fwd_integral d.hdich d.hT ht₀ hg_cont hg_bdd).sub
          (continuousOn_bwd_integral d ht₀ hg_cont hg_bdd)
      exact (Real.continuous_exp.comp
        (continuous_const.mul (continuous_subtype_val.sub continuous_const))).smul
        (hc1.add hc_lp).domRestrict)
    (d.N * ‖(v : X)‖ + (2 * d.c * d.N * d.α / (d.α ^ 2 - d.ν ^ 2)) * ‖w‖)
    (fun t ↦ by
      have hTv := expDich_weighted_evol_range_le d.hdich d.hν_lt ht₀ t.2
        (proj_apply_range_val d.hdich ht₀ v)
      have hzf : ∀ r ≥ t₀, d.f r (lpUnweight t₀ d.ν 0 r) = 0 := fun r hr ↦ by
        simp [lpUnweight, d.hf0 r (ht₀.trans hr)]
      have hz : lpInt d t₀ (lpUnweight t₀ d.ν 0) t.1 = 0 := by
        dsimp only [lpInt]
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : X)) fun r hr ↦ by
            rw [uIcc_of_le t.2] at hr; rw [hzf r hr.1, map_zero, map_zero],
          setIntegral_congr_fun (g := fun _ ↦ (0 : X)) measurableSet_Ioi fun r hr ↦ by
            rw [hzf r (t.2.trans hr.le), map_zero],
          intervalIntegral.integral_zero, integral_zero, sub_zero]
      have hint := lp_weighted_diff_bound d ht₀ w 0 t.2
      rw [hz, sub_zero, sub_zero] at hint
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)).trans
        ((mul_add _ _ _).le.trans (add_le_add hTv hint)))

private lemma lpWeightedOp_apply [CompleteSpace X] (d : LPSetup X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (v : LinearMap.range (d.P t₀ : X →ₗ[ℝ] X)) (w : Ici t₀ →ᵇ X) (t : Ici t₀) :
    lpWeightedOp d ht₀ v w t = Real.exp (d.ν * (t.1 - t₀)) •
      (d.T t.1 t₀ v + lpInt d t₀ (lpUnweight t₀ d.ν w) t.1) := rfl

private lemma contractingWith_lpWeightedOp [CompleteSpace X] (d : LPSetup X) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (v : LinearMap.range (d.P t₀ : X →ₗ[ℝ] X)) :
    ContractingWith
      ⟨2 * d.c * d.N * d.α / (d.α ^ 2 - d.ν ^ 2), by
        have hα : 0 < d.α := d.hdich.1; have hN : 0 ≤ d.N := by linarith [d.hdich.2.2.1]
        have hc := d.hc; have hden : 0 < d.α ^ 2 - d.ν ^ 2 := by nlinarith [d.hν_pos, d.hν_lt]
        positivity⟩
      (lpWeightedOp d ht₀ v) := by
  have hα : 0 < d.α := d.hdich.1; have hN : 0 ≤ d.N := by linarith [d.hdich.2.2.1]
  have hc := d.hc; have hden : 0 < d.α ^ 2 - d.ν ^ 2 := by nlinarith [d.hν_pos, d.hν_lt]
  have hq0 : 0 ≤ 2 * d.c * d.N * d.α / (d.α ^ 2 - d.ν ^ 2) := by positivity
  refine ⟨by exact_mod_cast d.hsmall, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖lpWeightedOp d ht₀ v w₁ - lpWeightedOp d ht₀ v w₂‖ ≤
    (2 * d.c * d.N * d.α / (d.α ^ 2 - d.ν ^ 2)) * ‖w₁ - w₂‖
  rw [BoundedContinuousFunction.norm_le (mul_nonneg hq0 (norm_nonneg _))]; intro t
  have hsub : lpWeightedOp d ht₀ v w₁ t - lpWeightedOp d ht₀ v w₂ t =
      Real.exp (d.ν * (t.1 - t₀)) •
        (lpInt d t₀ (lpUnweight t₀ d.ν w₁) t.1 -
          lpInt d t₀ (lpUnweight t₀ d.ν w₂) t.1) := by
    simp only [lpWeightedOp_apply, ← smul_sub]; congr 1; abel
  rw [sub_apply, hsub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact lp_weighted_diff_bound d ht₀ w₁ w₂ t.2

private noncomputable def lpFixedTrajectory [CompleteSpace X] (d : LPSetup X) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (v : LinearMap.range (d.P t₀ : X →ₗ[ℝ] X)) : ℝ → X :=
  lpUnweight t₀ d.ν ((contractingWith_lpWeightedOp d ht₀ v).fixedPoint _)

private lemma lpFixedTrajectory_spec [CompleteSpace X] (d : LPSetup X) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (v : LinearMap.range (d.P t₀ : X →ₗ[ℝ] X)) :
    ContinuousOn (lpFixedTrajectory d ht₀ v) (Ici t₀) ∧
      IsBoundedOnIci t₀ (lpFixedTrajectory d ht₀ v) ∧
      IsSemilinearMildSolOn d.T d.f t₀ (lpFixedTrajectory d ht₀ v) ∧
      ∀ t ≥ t₀, lpFixedTrajectory d ht₀ v t =
        d.T t t₀ (v : X) + lpInt d t₀ (lpFixedTrajectory d ht₀ v) t := by
  let hcontr := contractingWith_lpWeightedOp d ht₀ v; let w := hcontr.fixedPoint _
  have hcont : ContinuousOn (lpUnweight t₀ d.ν w) (Ici t₀) := continuousOn_lpUnweight d.ν w
  have hbdd : IsBoundedOnIci t₀ (lpUnweight t₀ d.ν w) :=
    ⟨‖w‖, fun _ ↦ norm_lpUnweight_le_norm d.hν_pos.le w⟩
  have hfp : ∀ t ≥ t₀,
      lpUnweight t₀ d.ν w t = d.T t t₀ (v : X) + lpInt d t₀ (lpUnweight t₀ d.ν w) t :=
    fun t ht ↦ by
      have hpt := DFunLike.congr_fun hcontr.fixedPoint_isFixedPt ⟨t, ht⟩
      change lpWeightedOp d ht₀ v w ⟨t, ht⟩ = w ⟨t, ht⟩ at hpt
      rw [lpWeightedOp_apply] at hpt
      rw [lpUnweight_eq_of_ge d.ν w ht, ← hpt, smul_smul, ← Real.exp_add]; simp
  exact ⟨hcont, hbdd, mildSol_of_lp_fixedPt d ht₀ hcont hbdd hfp, hfp⟩

private lemma lpFixedTrajectory_sub_le [CompleteSpace X] (d : LPSetup X) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (v₁ v₂ : LinearMap.range (d.P t₀ : X →ₗ[ℝ] X))
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖lpFixedTrajectory d ht₀ v₁ t - lpFixedTrajectory d ht₀ v₂ t‖ ≤
      (d.N / (1 - 2 * d.c * d.N * d.α / (d.α ^ 2 - d.ν ^ 2))) *
        Real.exp (-d.ν * (t - t₀)) * ‖(v₁ : X) - (v₂ : X)‖ := by
  have hN : 0 ≤ d.N := by linarith [d.hdich.2.2.1]
  let hc₁ := contractingWith_lpWeightedOp d ht₀ v₁
  let hc₂ := contractingWith_lpWeightedOp d ht₀ v₂
  have hdist := hc₁.fixedPoint_lipschitz_in_map hc₂
      (C := d.N * ‖(v₁ : X) - (v₂ : X)‖) fun w ↦ by
    rw [dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]; intro s
    have hsub : lpWeightedOp d ht₀ v₁ w s - lpWeightedOp d ht₀ v₂ w s =
        Real.exp (d.ν * (s.1 - t₀)) • d.T s.1 t₀ ((v₁ : X) - (v₂ : X)) := by
      simp only [lpWeightedOp_apply, ← smul_sub, map_sub]; congr 1; abel
    have hPv : d.P t₀ ((v₁ : X) - (v₂ : X)) = (v₁ : X) - (v₂ : X) := by
      rw [map_sub, proj_apply_range_val d.hdich ht₀ v₁, proj_apply_range_val d.hdich ht₀ v₂]
    rw [sub_apply, hsub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact expDich_weighted_evol_range_le d.hdich d.hν_lt ht₀ s.2 hPv
  have hdist' : ‖hc₁.fixedPoint _ - hc₂.fixedPoint _‖ ≤
      d.N * ‖(v₁ : X) - (v₂ : X)‖ / (1 - 2 * d.c * d.N * d.α / (d.α ^ 2 - d.ν ^ 2)) := by
    rwa [dist_eq_norm] at hdist
  dsimp only [lpFixedTrajectory]
  rw [lpUnweight_eq_of_ge d.ν _ ht, lpUnweight_eq_of_ge d.ν _ ht, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (mul_le_mul_of_nonneg_left ((hc₁.fixedPoint _ - hc₂.fixedPoint _).norm_coe_le_norm _)
    (Real.exp_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left hdist' (Real.exp_nonneg _)).trans_eq (by ring))

/-- Global Lipschitz invariant stable manifold theorem for semilinear integral evolution equations
under a uniform exponential dichotomy: given a half-line evolution family $T$ on a real Banach
space $X$ admitting a uniform exponential dichotomy with projections $P$, exponent $\alpha > 0$,
and constant $N \ge 1$, a continuous nonlinearity $f$ with $f(t, 0) = 0$ and uniform Lipschitz
constant $c \ge 0$, and $\nu \in (0, \alpha)$ satisfying
$q_\nu = 2 c N \alpha / (\alpha^2 - \nu^2) < 1$, there exists an invariant stable manifold $S$
modeled on $X_0(t) = \mathrm{Ran}\, P(t)$ and $X_1(t) = \mathrm{Ker}\, P(t)$ along which bounded
mild solutions contract exponentially at rate $\nu$ with constant $N / (1 - q_\nu)$. -/
theorem exists_isInvariantStableManifoldWith_of_uniformExpDichotomy [CompleteSpace X]
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {f : ℝ → X → X} {α N c ν : ℝ}
    (hT : IsHalfLineEvolutionFamily T)
    (hdich : HasContMuDichotomyOnWith (Ici 0) T P Real.exp α 0 N)
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hf0 : ∀ t ≥ 0, f t 0 = 0) (hc : 0 ≤ c)
    (hf_lip : ∀ t ≥ 0, ∀ x y : X, ‖f t x - f t y‖ ≤ c * ‖x - y‖)
    (hν_pos : 0 < ν) (hν_lt : ν < α) (hsmall : 2 * c * N * α / (α ^ 2 - ν ^ 2) < 1) :
    ∃ (S : Set (ℝ × X))
      (g : ∀ t, LinearMap.range (P t : X →ₗ[ℝ] X) →
        LinearMap.ker (P t : X →ₗ[ℝ] X)),
      IsInvariantStableManifoldWith T f S (fun t ↦ LinearMap.range (P t : X →ₗ[ℝ] X))
        (fun t ↦ LinearMap.ker (P t : X →ₗ[ℝ] X)) g ∧
      ∀ t₀ ≥ 0, ∀ u₁ u₂ : ℝ → X,
        ∀ v₁ v₂ : LinearMap.range (P t₀ : X →ₗ[ℝ] X),
        IsSemilinearMildSolOn T f t₀ u₁ → IsBoundedOnIci t₀ u₁ →
        u₁ t₀ = (v₁ : X) + (g t₀ v₁ : X) →
        IsSemilinearMildSolOn T f t₀ u₂ → IsBoundedOnIci t₀ u₂ →
        u₂ t₀ = (v₂ : X) + (g t₀ v₂ : X) →
        ∀ t ≥ t₀, ‖u₁ t - u₂ t‖ ≤ (N / (1 - 2 * c * N * α / (α ^ 2 - ν ^ 2))) *
          Real.exp (-ν * (t - t₀)) * ‖(v₁ : X) - (v₂ : X)‖ := by
  classical
  let d : LPSetup X :=
    ⟨T, P, f, α, N, c, ν, hT, hdich, hf_cont, hf0, hc, hf_lip, hν_pos, hν_lt, hsmall⟩
  have hα : 0 < α := hdich.1; have hN : 0 ≤ N := by linarith [hdich.2.2.1]
  have hden : 0 < α ^ 2 - ν ^ 2 := by nlinarith
  set q : ℝ := 2 * c * N * α / (α ^ 2 - ν ^ 2); set Cν : ℝ := N / (1 - q)
  have h1q : 0 < 1 - q := sub_pos.mpr hsmall; have hCν_nonneg : 0 ≤ Cν := by positivity
  have hq_unw : 2 * c * N / α < 1 := by
    have hmul := mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le hden (by nlinarith : α ^ 2 - ν ^ 2 ≤ α ^ 2))
      (by positivity : 0 ≤ 2 * c * N * α)
    linarith [show 2 * c * N * α * (1 / α ^ 2) = 2 * c * N / α by field_simp,
      show 2 * c * N * α * (1 / (α ^ 2 - ν ^ 2)) = q by ring]
  let uFix {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (v : LinearMap.range (P t₀ : X →ₗ[ℝ] X)) :=
    lpFixedTrajectory d ht₀ v
  have hspec {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (v : LinearMap.range (P t₀ : X →ₗ[ℝ] X)) :=
    lpFixedTrajectory_spec d ht₀ v
  have hbwd_int {t : ℝ} (ht : 0 ≤ t) (v : LinearMap.range (P t : X →ₗ[ℝ] X)) :
      IntegrableOn (fun r ↦ contEvolBack T P t r (f r (uFix ht v r))) (Ioi t) := by
    obtain ⟨huc, ⟨M, hM⟩, -, -⟩ := hspec ht v
    exact integrableOn_bwd hdich hT ht le_rfl
      (comp_nonlin_cont hf_cont ht huc) (comp_nonlin_bdd hf0 hf_lip ht hM)
  have hg_mem {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (v : LinearMap.range (P t₀ : X →ₗ[ℝ] X)) :
      -∫ r in Ioi t₀, contEvolBack T P t₀ r (f r (uFix ht₀ v r)) ∈
        LinearMap.ker (P t₀ : X →ₗ[ℝ] X) := by
    change P t₀ (-∫ r in Ioi t₀, contEvolBack T P t₀ r (f r (uFix ht₀ v r))) = 0
    rw [map_neg, ← (P t₀).integral_comp_comm (hbwd_int ht₀ v)]; simp [proj_apply_contEvolBack]
  let g : ∀ t, LinearMap.range (P t : X →ₗ[ℝ] X) →
      LinearMap.ker (P t : X →ₗ[ℝ] X) := fun t v ↦
    if ht : 0 ≤ t then
      ⟨-∫ r in Ioi t, contEvolBack T P t r (f r (uFix ht v r)), hg_mem ht v⟩ else 0
  have hg_val {t : ℝ} (ht : 0 ≤ t) (v : LinearMap.range (P t : X →ₗ[ℝ] X)) :
      (g t v : X) = -∫ r in Ioi t, contEvolBack T P t r (f r (uFix ht v r)) := by simp [g, ht]
  have huFix_t₀ {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
      (v : LinearMap.range (P t₀ : X →ₗ[ℝ] X)) :
      uFix ht₀ v t₀ = (v : X) + (g t₀ v : X) := by
    dsimp only [uFix]
    rw [(hspec ht₀ v).2.2.2 t₀ le_rfl, d.hT.diag ht₀, ContinuousLinearMap.id_apply]
    dsimp only [lpInt]; rw [intervalIntegral.integral_same, zero_sub, hg_val ht₀ v]
  have hαadd : 0 < α + ν := by linarith
  let Lg : ℝ≥0 := ⟨c * N * Cν / (α + ν), by positivity⟩
  have hg_lip : ∀ t ≥ 0, LipschitzWith Lg (g t) := fun t ht ↦
    LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      change ‖(g t v₁ : X) - (g t v₂ : X)‖ ≤
        (c * N * Cν / (α + ν)) * ‖(v₁ : X) - (v₂ : X)‖
      rw [hg_val ht v₁, hg_val ht v₂, neg_sub_neg,
        ← integral_sub (hbwd_int ht v₂) (hbwd_int ht v₁),
        setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [← map_sub]]
      calc ‖∫ r in Ioi t, contEvolBack T P t r (f r (uFix ht v₂ r) - f r (uFix ht v₁ r))‖
          ≤ ∫ r in Ioi t,
              c * N * Cν * ‖(v₁ : X) - (v₂ : X)‖ * Real.exp (-(α + ν) * (r - t)) :=
            (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on
              (IntegrableOn.congr_fun ((hbwd_int ht v₂).sub (hbwd_int ht v₁)).norm
                (fun _ _ ↦ by simp only [Pi.sub_apply, ← map_sub]) measurableSet_Ioi)
              ((integrableOn_exp_neg_mul_sub_Ioi hαadd t).const_mul _)
              measurableSet_Ioi fun r hr ↦
                have hnorm_u : ‖uFix ht v₂ r - uFix ht v₁ r‖ ≤
                    Cν * Real.exp (-ν * (r - t)) * ‖(v₁ : X) - (v₂ : X)‖ := by
                  rw [norm_sub_rev]; exact lpFixedTrajectory_sub_le d ht v₁ v₂ hr.le
                have hexp : Real.exp (-α * (r - t)) * Real.exp (-ν * (r - t)) =
                    Real.exp (-(α + ν) * (r - t)) := by rw [← Real.exp_add]; congr 1; ring
                (ContinuousLinearMap.le_opNorm _ _).trans <|
                  (mul_le_mul (expDich_bwd_norm hdich ht hr.le)
                    ((hf_lip r (ht.trans hr.le) _ _).trans (mul_le_mul_of_nonneg_left hnorm_u hc))
                    (norm_nonneg _) (by positivity)).trans_eq
                    (by linear_combination c * N * Cν * ‖(v₁ : X) - (v₂ : X)‖ * hexp)
        _ = (c * N * Cν / (α + ν)) * ‖(v₁ : X) - (v₂ : X)‖ := by
          rw [integral_const_mul, integral_exp_neg_mul_sub_Ioi hαadd t]; ring
  have hmild_eq_uFix {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u : ℝ → X)
      (hus : IsSemilinearMildSolOn T f t₀ u) (hub : IsBoundedOnIci t₀ u) :
      ∀ t ≥ t₀, u t = uFix ht₀ (projToRange P t₀ (u t₀)) t :=
    lp_fixedPt_unique d hq_unw ht₀ hus.continuousOn hub (hspec ht₀ _).1 (hspec ht₀ _).2.1
      (lp_fixedPt_of_mildSol d ht₀ hus hub) (hspec ht₀ _).2.2.2
  let S : Set (ℝ × X) := {p : ℝ × X | 0 ≤ p.1 ∧
    ∃ v : LinearMap.range (P p.1 : X →ₗ[ℝ] X), p.2 = (v : X) + (g p.1 v : X)}
  have hproj_eq {t : ℝ} (ht : 0 ≤ t) {x : X} {v : LinearMap.range (P t : X →ₗ[ℝ] X)}
      (hx : x = (v : X) + (g t v : X)) : projToRange P t x = v := Subtype.ext <| by
    have hgv : P t (g t v : X) = 0 := (g t v).2
    change P t x = (v : X); rw [hx, map_add, proj_apply_range_val hdich ht v, hgv, add_zero]
  refine ⟨S, g, ?_, ?_⟩
  · obtain ⟨hsplit, hangle⟩ := expDich_splitting hdich hT
    refine ⟨hsplit, hangle, ⟨Lg, hg_lip⟩, rfl, fun t ht ↦ ?_, fun t₀ ht₀ w hw ↦ ?_,
      fun t₀ ht₀ u hus _ hub t ht ↦ ?_⟩
    · refine ⟨{
        toFun := fun w ↦ projToRange P t w.1
        invFun := fun v ↦ ⟨(v : X) + (g t v : X), ⟨ht, v, rfl⟩⟩
        left_inv := fun w ↦ by
          obtain ⟨-, v, hv⟩ := w.2; dsimp only at v hv; ext
          change (projToRange P t w.1 : X) + (g t (projToRange P t w.1) : X) = w.1
          rw [hproj_eq ht hv, hv]
        right_inv := fun v ↦ hproj_eq ht rfl
        continuous_toFun := ((P t).continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.add
          (continuous_subtype_val.comp (hg_lip t ht).continuous)).subtype_mk _ }⟩
    · obtain ⟨-, v, hv⟩ := hw; dsimp only at v hv
      refine ⟨uFix ht₀ v, (hspec ht₀ v).2.2.1, (huFix_t₀ ht₀ v).trans hv.symm,
        (hspec ht₀ v).2.1, fun u' hu's hu'0 hu'b t ht ↦ ?_⟩
      rw [hmild_eq_uFix ht₀ u' hu's hu'b t ht, hproj_eq ht₀ (hu'0.trans hv)]
    · have ht0 : 0 ≤ t := ht₀.trans ht
      exact ⟨ht0, projToRange P t (u t),
        (hmild_eq_uFix ht0 u (hus.mono ht) (hub.mono ht) t le_rfl).trans (huFix_t₀ ht0 _)⟩
  · intro t₀ ht₀ u₁ u₂ v₁ v₂ hu₁s hu₁b hu₁0 hu₂s hu₂b hu₂0 t ht
    rw [hmild_eq_uFix ht₀ u₁ hu₁s hu₁b t ht, hproj_eq ht₀ hu₁0,
      hmild_eq_uFix ht₀ u₂ hu₂s hu₂b t ht, hproj_eq ht₀ hu₂0]
    exact lpFixedTrajectory_sub_le d ht₀ v₁ v₂ ht

/-- Existential small-Lipschitz global stable manifold theorem: if a half-line evolution family $T$
on a real Banach space $X$ admits a uniform exponential dichotomy on $[0, \infty)$, then there
exists $c_0 > 0$ such that for every continuous nonlinearity $f$ with $f(t, 0) = 0$ and uniform
Lipschitz constant $c \in [0, c_0)$, the semilinear integral equation admits an invariant stable
manifold with exponential contraction along its fibers. -/
theorem exists_isInvariantStableManifold_of_uniformExpDichotomy [CompleteSpace X]
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : IsHalfLineEvolutionFamily T)
    (hdich : HasUniformContMuDichotomyOn (Ici 0) T Real.exp) :
    ∃ c₀ > 0, ∀ c : ℝ, 0 ≤ c → c < c₀ → ∀ f : ℝ → X → X,
      ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) → (∀ t ≥ 0, f t 0 = 0) →
      (∀ t ≥ 0, ∀ x y : X, ‖f t x - f t y‖ ≤ c * ‖x - y‖) →
      ∃ (S : Set (ℝ × X)) (X₀ X₁ : ℝ → Submodule ℝ X) (g : ∀ t, X₀ t → X₁ t)
        (ν C : ℝ), 0 < ν ∧ 0 < C ∧ IsInvariantStableManifoldWith T f S X₀ X₁ g ∧
        ∀ t₀ ≥ 0, ∀ u₁ u₂ : ℝ → X, ∀ v₁ v₂ : X₀ t₀,
          IsSemilinearMildSolOn T f t₀ u₁ → IsBoundedOnIci t₀ u₁ →
          u₁ t₀ = (v₁ : X) + (g t₀ v₁ : X) →
          IsSemilinearMildSolOn T f t₀ u₂ → IsBoundedOnIci t₀ u₂ →
          u₂ t₀ = (v₂ : X) + (g t₀ v₂ : X) → ∀ t ≥ t₀,
            ‖u₁ t - u₂ t‖ ≤
              C * Real.exp (-ν * (t - t₀)) * ‖(v₁ : X) - (v₂ : X)‖ := by
  obtain ⟨α, N, P, hd⟩ := hdich
  have hα : 0 < α := hd.1; have hNpos : 0 < N := zero_lt_one.trans_le hd.2.2.1
  refine ⟨3 * α / (8 * N), by positivity, fun c hc hlt f hf_cont hf0 hf_lip ↦ ?_⟩
  have hν_pos : 0 < α / 2 := by linarith
  have hν_lt : α / 2 < α := by linarith
  have hsmall : 2 * c * N * α / (α ^ 2 - (α / 2) ^ 2) < 1 := by
    have h1 : c * (8 * N) < 3 * α := (lt_div_iff₀ (by positivity)).mp hlt
    have h2 : 2 * c * N * α / (α ^ 2 - (α / 2) ^ 2) = 8 * c * N / (3 * α) := by field_simp; ring
    rw [h2, div_lt_one (by positivity)]; linarith
  obtain ⟨S, g, hman, hcontract⟩ := exists_isInvariantStableManifoldWith_of_uniformExpDichotomy
    hT hd hf_cont hf0 hc hf_lip hν_pos hν_lt hsmall
  exact ⟨S, fun t ↦ LinearMap.range (P t : X →ₗ[ℝ] X),
    fun t ↦ LinearMap.ker (P t : X →ₗ[ℝ] X), g,
    α / 2, N / (1 - 2 * c * N * α / (α ^ 2 - (α / 2) ^ 2)), hν_pos,
    div_pos hNpos (sub_pos.mpr hsmall), hman, hcontract⟩

end MainTheorem

/-! ### 4. Time-rescaling transport for mild solutions and invariant stable manifolds -/

section TimeRescaling

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If $\mu$ has strictly positive derivative at $t \ge 0$, then its right-hand derivative
`derivWithin μ (Ici 0) t` agrees with `deriv μ t`. -/
lemma derivWithin_Ici_eq_deriv_of_deriv_pos {μ : ℝ → ℝ} (hpos : ∀ t ≥ 0, 0 < deriv μ t)
    {t : ℝ} (ht : 0 ≤ t) : derivWithin μ (Ici 0) t = deriv μ t :=
  (DifferentiableAt.hasDerivAt <| by_contra fun h ↦ by
    have h0 := hpos t ht; rw [deriv_zero_of_not_differentiableAt h] at h0; exact lt_irrefl 0 h0
  ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Continuity on $[0, \infty) \times X$ of the time-rescaled nonlinearity
$(z, x) \mapsto \frac{e^z}{\mu'(\varphi(z))} f(\varphi(z), x)$ for a $C^1$ half-line growth rate
$\mu$ with positive within-derivative. -/
lemma continuousOn_rescaledNonlin {f : ℝ → X → X} {μ : ℝ → ℝ}
    (hμ : IsHalfLineGrowthRate μ) (hc1 : ContDiffOn ℝ 1 μ (Ici 0))
    (hpos : ∀ t ≥ 0, 0 < derivWithin μ (Ici 0) t)
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ)) :
    ContinuousOn (Function.uncurry fun z (x : X) ↦
      (Real.exp z / derivWithin μ (Ici 0) (halfLineTimeChangeFromExp μ z)) •
        f (halfLineTimeChangeFromExp μ z) x) (Ici 0 ×ˢ univ) := by
  obtain ⟨-, hcont_deriv⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hc1
  have hφ := continuousOn_halfLineTimeChangeFromExp hμ
  have hjac : ContinuousOn
      (fun z ↦ Real.exp z / derivWithin μ (Ici 0) (halfLineTimeChangeFromExp μ z)) (Ici 0) :=
    Real.continuous_exp.continuousOn.div
      (hcont_deriv.comp hφ fun _ hz ↦ nonneg_halfLineTimeChangeFromExp hμ hz)
      fun z hz ↦ (hpos _ (nonneg_halfLineTimeChangeFromExp hμ hz)).ne'
  have hfst : ContinuousOn (Prod.fst : ℝ × X → ℝ) (Ici 0 ×ˢ univ) := continuousOn_fst
  have hsnd : ContinuousOn (Prod.snd : ℝ × X → X) (Ici 0 ×ˢ univ) := continuousOn_snd
  exact (hjac.comp hfst fun _ hp ↦ hp.1).smul
    (hf_cont.comp ((hφ.comp hfst fun _ hp ↦ hp.1).prodMk hsnd)
      fun _ hp ↦ ⟨nonneg_halfLineTimeChangeFromExp hμ hp.1, mem_univ _⟩)

private lemma isSemilinearMildSolOn_congr {T : ℝ → ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {t₀ : ℝ} {u₁ u₂ : ℝ → X} (h : EqOn u₁ u₂ (Ici t₀))
    (hu₁ : IsSemilinearMildSolOn T f t₀ u₁) : IsSemilinearMildSolOn T f t₀ u₂ := by
  refine ⟨hu₁.1.congr fun t ht ↦ (h ht).symm, fun t ht s hs hst ↦ ?_⟩
  rw [← h ht, ← h hs, hu₁.2 t ht s hs hst]
  congr 1; exact intervalIntegral.integral_congr fun r hr ↦ by
    rw [uIcc_of_le hst] at hr; rw [h (hs.trans hr.1)]

/-- Transport equivalence for `IsSemilinearMildSolOn` under the exponential time change
$\varphi(z) = \mu^{-1}(e^z)$ of a differentiable half-line growth rate $\mu$ with positive
within-derivative on $[0, \infty)$. -/
theorem isSemilinearMildSolOn_rescaledHalfLine_iff
    {T : ℝ → ℝ → X →L[ℝ] X} {f : ℝ → X → X} {μ : ℝ → ℝ}
    (hμ : IsHalfLineGrowthRate μ) (hdiff : DifferentiableOn ℝ μ (Ici 0))
    (hpos : ∀ t ≥ 0, 0 < derivWithin μ (Ici 0) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {u : ℝ → X} :
    IsSemilinearMildSolOn T f t₀ u ↔
      IsSemilinearMildSolOn (rescaledHalfLineEvol T μ Real.exp)
        (fun z x ↦ (Real.exp z / derivWithin μ (Ici 0) (halfLineTimeChangeFromExp μ z)) •
          f (halfLineTimeChangeFromExp μ z) x)
        (Real.log (μ t₀)) (fun z ↦ u (halfLineTimeChangeFromExp μ z)) := by
  let ψ : ℝ → ℝ := fun t ↦ Real.log (μ t)
  have hτ₀ : 0 ≤ ψ t₀ := Real.log_nonneg (hμ.one_le ht₀)
  have hφψ {t : ℝ} (ht : 0 ≤ t) : halfLineTimeChangeFromExp μ (ψ t) = t :=
    halfLineTimeChangeFromExp_log_apply hμ ht
  have hφ_maps : MapsTo (halfLineTimeChangeFromExp μ) (Ici (ψ t₀)) (Ici t₀) :=
    fun z hz ↦ by
      change t₀ ≤ halfLineTimeChangeFromExp μ z; rw [← hφψ ht₀]
      exact (strictMonoOn_halfLineTimeChangeFromExp hμ).monotoneOn hτ₀ (hτ₀.trans hz) hz
  have hψ_cont : ContinuousOn ψ (Ici t₀) :=
    (hμ.continuousOn.mono (Ici_subset_Ici.mpr ht₀)).log
      fun t ht ↦ (hμ.pos (ht₀.trans ht)).ne'
  have hψ_maps : MapsTo ψ (Ici t₀) (Ici (ψ t₀)) := fun t ht ↦
    Real.log_le_log (hμ.pos ht₀) (hμ.strictMonoOn.monotoneOn ht₀ (ht₀.trans ht) ht)
  have hint_eq {σ τ : ℝ} (hσ : 0 ≤ σ) (hστ : σ ≤ τ) :
      ∫ z in σ..τ, rescaledHalfLineEvol T μ Real.exp τ z
        ((Real.exp z / derivWithin μ (Ici 0) (halfLineTimeChangeFromExp μ z)) •
          f (halfLineTimeChangeFromExp μ z) (u (halfLineTimeChangeFromExp μ z))) =
      ∫ r in halfLineTimeChangeFromExp μ σ..halfLineTimeChangeFromExp μ τ,
        T (halfLineTimeChangeFromExp μ τ) r (f r (u r)) := by
    have hsub : uIcc σ τ ⊆ Ici 0 := by rw [uIcc_of_le hστ]; exact fun z hz ↦ hσ.trans hz.1
    have heq := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (f := halfLineTimeChangeFromExp μ)
      (f' := fun z ↦ Real.exp z / derivWithin μ (Ici 0) (halfLineTimeChangeFromExp μ z))
      (g := fun r ↦ T (halfLineTimeChangeFromExp μ τ) r (f r (u r)))
      ((continuousOn_halfLineTimeChangeFromExp hμ).mono hsub)
      (fun z hz ↦ by
        rw [min_eq_left hστ, max_eq_right hστ] at hz
        exact hasDerivAt_halfLineTimeChangeFromExp hμ hdiff hpos (hσ.trans_lt hz.1))
      (fun z hz ↦ by
        rw [min_eq_left hστ, max_eq_right hστ] at hz
        exact div_nonneg (Real.exp_nonneg z) (hpos (halfLineTimeChangeFromExp μ z)
          (nonneg_halfLineTimeChangeFromExp hμ (hσ.trans hz.1.le))).le)
    refine (intervalIntegral.integral_congr fun z _ ↦ ?_).trans heq
    simp only [rescaledHalfLineEvol_apply, Function.comp_apply, map_smul]; rfl
  refine ⟨fun ⟨huc, hu_int⟩ ↦ ⟨huc.comp ((continuousOn_halfLineTimeChangeFromExp hμ).mono
      (Ici_subset_Ici.mpr hτ₀)) hφ_maps, fun τ hτ σ hσ hστ ↦ ?_⟩,
      fun ⟨hvc, hv_int⟩ ↦ ⟨(hvc.comp hψ_cont hψ_maps).congr fun t ht ↦ ?_,
        fun t ht s hs hst ↦ ?_⟩⟩
  · dsimp only
    rw [hu_int _ (hφ_maps hτ) _ (hφ_maps hσ)
      ((strictMonoOn_halfLineTimeChangeFromExp hμ).monotoneOn
        (hτ₀.trans hσ) (hτ₀.trans hτ) hστ), hint_eq (hτ₀.trans hσ) hστ]; rfl
  · simp only [Function.comp_apply]; rw [hφψ (ht₀.trans ht)]
  · have hψst : ψ s ≤ ψ t := Real.log_le_log (hμ.pos (ht₀.trans hs))
      (hμ.strictMonoOn.monotoneOn (ht₀.trans hs) (ht₀.trans ht) hst)
    have h := hv_int (ψ t) (hψ_maps ht) (ψ s) (hψ_maps hs) hψst
    rw [hint_eq (hτ₀.trans (hψ_maps hs)) hψst, rescaledHalfLineEvol_apply] at h
    change u (halfLineTimeChangeFromExp μ (ψ t)) =
      T (halfLineTimeChangeFromExp μ (ψ t)) (halfLineTimeChangeFromExp μ (ψ s))
        (u (halfLineTimeChangeFromExp μ (ψ s))) +
      ∫ r in halfLineTimeChangeFromExp μ (ψ s)..halfLineTimeChangeFromExp μ (ψ t),
        T (halfLineTimeChangeFromExp μ (ψ t)) r (f r (u r)) at h
    rwa [hφψ (ht₀.trans ht), hφψ (ht₀.trans hs)] at h

/-- Transport of an invariant stable manifold from the exponential time-rescaled equation
`(rescaledHalfLineEvol T μ Real.exp, h)` back to the original semilinear equation `(T, f)`. -/
theorem isInvariantStableManifoldWith_rescaledHalfLine
    {T : ℝ → ℝ → X →L[ℝ] X} {f : ℝ → X → X} {μ : ℝ → ℝ}
    (hμ : IsHalfLineGrowthRate μ) (hdiff : DifferentiableOn ℝ μ (Ici 0))
    (hpos : ∀ t ≥ 0, 0 < derivWithin μ (Ici 0) t)
    {S_exp : Set (ℝ × X)} {X₀_exp X₁_exp : ℝ → Submodule ℝ X}
    {g_exp : ∀ τ, X₀_exp τ → X₁_exp τ}
    (hman : IsInvariantStableManifoldWith (rescaledHalfLineEvol T μ Real.exp)
      (fun z x ↦ (Real.exp z / derivWithin μ (Ici 0) (halfLineTimeChangeFromExp μ z)) •
        f (halfLineTimeChangeFromExp μ z) x)
      S_exp X₀_exp X₁_exp g_exp) :
    IsInvariantStableManifoldWith T f
      {p : ℝ × X | 0 ≤ p.1 ∧ (Real.log (μ p.1), p.2) ∈ S_exp}
      (fun t ↦ X₀_exp (Real.log (μ t))) (fun t ↦ X₁_exp (Real.log (μ t)))
      (fun t ↦ g_exp (Real.log (μ t))) := by
  rcases hman with ⟨hsplit, ⟨δ, hδ, hangle⟩, ⟨L, hlip⟩, hS_eq, hhomeo, hex_uniq, hinv⟩
  let ψ : ℝ → ℝ := fun t ↦ Real.log (μ t); let φ := halfLineTimeChangeFromExp μ
  have hψ0 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ψ t := Real.log_nonneg (hμ.one_le ht)
  have hφψ {t : ℝ} (ht : 0 ≤ t) : φ (ψ t) = t := halfLineTimeChangeFromExp_log_apply hμ ht
  have hψφ {z : ℝ} (hz : 0 ≤ z) : ψ (φ z) = z := by
    dsimp only [ψ, φ]; rw [apply_halfLineTimeChangeFromExp hμ hz, Real.log_exp]
  have hψ_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : ψ s ≤ ψ t :=
    Real.log_le_log (hμ.pos hs) (hμ.strictMonoOn.monotoneOn hs (hs.trans hst) hst)
  refine ⟨fun t ht ↦ hsplit (ψ t) (hψ0 ht),
    ⟨δ, hδ, fun t ht ↦ hangle (ψ t) (hψ0 ht)⟩,
    ⟨L, fun t ht ↦ hlip (ψ t) (hψ0 ht)⟩, ?_, fun t ht ↦ ?_,
    fun t₀ ht₀ w hw ↦ ?_, fun t₀ ht₀ u hu_sol hu_0 hu_bdd t ht ↦ ?_⟩
  · ext ⟨t, w⟩
    exact ⟨fun ⟨ht, hw⟩ ↦ ⟨ht, (hS_eq ▸ hw).2⟩,
      fun ⟨ht, v, hv⟩ ↦ ⟨ht, hS_eq.symm ▸ ⟨hψ0 ht, v, hv⟩⟩⟩
  · rw [show {w : X | (t, w) ∈ {p : ℝ × X | 0 ≤ p.1 ∧ (ψ p.1, p.2) ∈ S_exp}} =
        {w : X | (ψ t, w) ∈ S_exp} from by ext w; simp [ht]]
    exact hhomeo (ψ t) (hψ0 ht)
  · obtain ⟨v, hv_sol, hv_0, ⟨M, hM⟩, hv_uniq⟩ := hex_uniq (ψ t₀) (hψ0 ht₀) w hw.2
    have hcomp_eq : EqOn (fun z ↦ v (ψ (φ z))) v (Ici (ψ t₀)) := fun z hz ↦ by
      dsimp only; rw [hψφ ((hψ0 ht₀).trans hz)]
    refine ⟨fun t ↦ v (ψ t),
      (isSemilinearMildSolOn_rescaledHalfLine_iff hμ hdiff hpos ht₀).mpr
        (isSemilinearMildSolOn_congr hcomp_eq.symm hv_sol), hv_0,
      (isBoundedOnIci_rescaledHalfLine_iff hμ ht₀).mpr
        ⟨M, fun z hz ↦ (hcomp_eq hz).symm ▸ hM z hz⟩,
      fun u' hu'_sol hu'_0 hu'_bdd t ht ↦ ?_⟩
    have heq := hv_uniq (fun z ↦ u' (φ z))
      ((isSemilinearMildSolOn_rescaledHalfLine_iff hμ hdiff hpos ht₀).mp hu'_sol)
      (by rwa [hφψ ht₀]) ((isBoundedOnIci_rescaledHalfLine_iff hμ ht₀).mp hu'_bdd)
      (ψ t) (hψ_mono ht₀ ht)
    rwa [hφψ (ht₀.trans ht)] at heq
  · have hmem := hinv (ψ t₀) (hψ0 ht₀) (fun z ↦ u (φ z))
      ((isSemilinearMildSolOn_rescaledHalfLine_iff hμ hdiff hpos ht₀).mp hu_sol)
      (by rw [hφψ ht₀]; exact hu_0.2)
      ((isBoundedOnIci_rescaledHalfLine_iff hμ ht₀).mp hu_bdd) (ψ t) (hψ_mono ht₀ ht)
    rw [hφψ (ht₀.trans ht)] at hmem; exact ⟨ht₀.trans ht, hmem⟩

end TimeRescaling

/-! ### 5. Non-vacuity and negative witnesses on `[Nontrivial]` carriers -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `IsSemilinearMildSolOn`: on any nontrivial real normed
space, any nonzero constant trajectory solves the identity evolution equation with zero
nonlinearity. -/
theorem exists_isSemilinearMildSolOn_nontrivial {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] :
    ∃ v : X, v ≠ 0 ∧ IsSemilinearMildSolOn (fun _ _ ↦ ContinuousLinearMap.id ℝ X)
      (fun _ _ ↦ (0 : X)) 0 (fun _ ↦ v) :=
  let ⟨v, hv⟩ := exists_ne (0 : X); ⟨v, hv, continuousOn_const, fun _ _ _ _ _ ↦ by simp⟩

/-- Negative `[Nontrivial]` witness for `IsSemilinearMildSolOn`: on any nontrivial real normed
space, a nonzero constant function is not a mild solution of the exponential contraction evolution
family with zero nonlinearity. -/
theorem not_isSemilinearMildSolOn_const_expContraction {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] :
    ∃ v : X, v ≠ 0 ∧ ¬ IsSemilinearMildSolOn (expContractionEvol (X := X))
      (fun _ _ ↦ (0 : X)) 0 (fun _ ↦ v) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X); refine ⟨v, hv, fun h ↦ ?_⟩
  have h1 := h.eq_integral zero_le_one le_rfl zero_le_one
  simp only [map_zero, intervalIntegral.integral_zero, add_zero, expContractionEvol_apply,
    sub_zero] at h1
  have hnorm : ‖v‖ = Real.exp (-1) * ‖v‖ := by
    conv_lhs => rw [h1, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  nlinarith [norm_pos_iff.mpr hv]

/-- Positive `[Nontrivial]` witness for `IsInvariantStableManifold`: on any nontrivial real Banach
space, the exponential contraction evolution family with $f(t, x) = \frac{1}{4} x$ admits a global
invariant stable manifold containing nonzero points. -/
theorem exists_nontrivial_isInvariantStableManifold {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] :
    ∃ S : Set (ℝ × X), IsInvariantStableManifold (expContractionEvol (X := X))
      (fun _ x ↦ (1 / 4 : ℝ) • x) S ∧ ∃ v : X, v ≠ 0 ∧ (0, v) ∈ S := by
  have hw := isWholeLineEvolutionFamily_expContractionEvol (X := X)
  have hT : IsHalfLineEvolutionFamily (expContractionEvol (X := X)) :=
    ⟨fun t _ ↦ hw.diag (mem_univ t),
      fun t _ s _ r _ hrs hst ↦ hw.comp (mem_univ t) (mem_univ s) (mem_univ r) hrs hst,
      fun s _ v ↦ (hw.continuousOn (mem_univ s) v).mono fun t ht ↦ ⟨mem_univ t, ht.2⟩⟩
  have hd := hasContMuDichotomyOnWith_expContractionEvol (X := X)
  have hdich : HasContMuDichotomyOnWith (Ici 0) (expContractionEvol (X := X))
      (fun _ ↦ ContinuousLinearMap.id ℝ X) Real.exp 1 0 1 :=
    ⟨hd.1, hd.2.1, hd.2.2.1, fun t _ ↦ hd.2.2.2.1 t (mem_univ t),
      fun t _ s _ hst ↦ hd.2.2.2.2.1 t (mem_univ t) s (mem_univ s) hst,
      fun t _ s _ hst ↦ hd.2.2.2.2.2.1 t (mem_univ t) s (mem_univ s) hst,
      fun t _ s _ hst ↦ hd.2.2.2.2.2.2.1 t (mem_univ t) s (mem_univ s) hst,
      fun t _ s _ hts ↦ hd.2.2.2.2.2.2.2 t (mem_univ t) s (mem_univ s) hts⟩
  obtain ⟨S, g, hman, -⟩ := exists_isInvariantStableManifoldWith_of_uniformExpDichotomy
    (X := X) (f := fun _ x ↦ (1 / 4 : ℝ) • x) (c := (1 / 4 : ℝ)) (ν := (1 / 2 : ℝ))
    hT hdich (continuous_const.smul continuous_snd).continuousOn (fun _ _ ↦ by simp)
    (by norm_num) (fun _ _ x y ↦ by simp only [← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), le_rfl])
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let w : LinearMap.range (ContinuousLinearMap.id ℝ X : X →ₗ[ℝ] X) := ⟨v, ⟨v, rfl⟩⟩
  have hgw : (g 0 w : X) = 0 := by simpa using (g 0 w).2
  exact ⟨S, hman.isInvariantStableManifold, v, hv,
    hman.2.2.2.1 ▸ ⟨le_rfl, w, by rw [hgw, add_zero]⟩⟩

/-- Negative `[Nontrivial]` witness for `IsInvariantStableManifold`: on any nontrivial real normed
space, for the expanding evolution family $T(t, s) = e^{t - s} \mathrm{Id}$ and $f = 0$, the
half-space $[0, \infty) \times X$ is not an invariant stable manifold because the mild solution
starting at $(0, v)$ ($v \ne 0$) is unbounded. -/
theorem not_isInvariantStableManifold_expExpansion {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] :
    ¬ IsInvariantStableManifold
      (fun t s : ℝ ↦ Real.exp (t - s) • ContinuousLinearMap.id ℝ X)
      (fun _ _ ↦ (0 : X)) (Ici (0 : ℝ) ×ˢ univ) := by
  rintro ⟨X₀, X₁, g, -, -, -, -, -, hex, -⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : X); have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨u, hus, hu0, ⟨M, hM⟩, -⟩ := hex 0 le_rfl v ⟨le_rfl, mem_univ v⟩
  have hu_eq : ∀ t ≥ 0, u t = Real.exp t • v := fun t ht ↦ by
    simpa only [map_zero, intervalIntegral.integral_zero, add_zero, smul_apply,
      ContinuousLinearMap.id_apply, hu0, sub_zero] using hus.eq_integral ht le_rfl ht
  set t := max (Real.log ((max M 0 + 1) / ‖v‖)) 0
  have h1 : Real.exp t * ‖v‖ ≤ M := by
    have hle := hM t (le_max_right _ _)
    rwa [hu_eq t (le_max_right _ _), norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)] at hle
  have h2 : max M 0 + 1 ≤ Real.exp t * ‖v‖ :=
    (by field_simp : max M 0 + 1 = ((max M 0 + 1) / ‖v‖) * ‖v‖).trans_le <|
      mul_le_mul_of_nonneg_right
        ((Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr (le_max_left _ _)))
        hvp.le
  linarith [le_max_left M 0]

end Witnesses

end Dynamics
