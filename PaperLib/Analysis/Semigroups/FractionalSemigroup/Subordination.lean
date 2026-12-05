module

public import PaperLib.Analysis.Semigroups.FractionalSemigroup.MainardiWright
public import PaperLib.Analysis.Semigroups.CommutingPerturbation
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fractional Subordination of $C_0$-Semigroups and Riemann–Liouville Propagator Identities

Constructs the Mainardi–Wright subordinated resolvent family $\mathcal{S}_\alpha(t)$, the regular
kernel $\mathcal{K}_\alpha(t)$, and the singular Riemann–Liouville propagator
$\mathcal{P}_\alpha(t) = t^{\alpha - 1} \mathcal{K}_\alpha(t)$ associated with a uniformly bounded
$C_0$-semigroup $S$ on a real Banach space $X$ (without separability hypotheses on $X$), and
establishes their operator-theoretic, spectral, adjoint, and fractional-calculus identities:

1. **Uniform boundedness and subordinated operator families**: defines
   `PaperLib.Semigroups.StronglyContinuousSemigroup.IsUniformlyBounded`, constructs
   `subordinatedResolvent`, `subordinatedKernel`, and `rlPropagator` for all
   $\alpha, t \in \mathbb{R}$ (recovering $S(t)$ at $\alpha = 1$), and proves boundary,
   out-of-range, and Mainardi–Wright integral evaluation laws.
2. **Analytical, intertwining, Hilbert-adjoint, and spectral properties**: proves initial values at
   $t = 0$, the one-sided $\alpha$-stable subordinator representations of $\mathcal{P}_\alpha(t)$
   and $\mathcal{S}_\alpha(t)$, sharp operator-norm bounds, strong continuity on $[0, \infty)$ (and
   $(0, \infty)$ for $\mathcal{P}_\alpha$) with weighted initial trace
   $\lim_{t \to 0^+} \Gamma(\alpha) t^{1 - \alpha} \mathcal{P}_\alpha(t) x = x$, commutation with
   bounded semigroup intertwiners, Hilbert-space adjoint compatibility with `hilbertAdjoint`, and
   exact Mittag-Leffler evaluation on exponential eigenvectors.
3. **Riemann–Liouville integral and retrograde fractional derivative identities**: proves
   $(I_{0^+}^{1 - \alpha} (\mathcal{P}_\alpha(\cdot) x))(t) = \mathcal{S}_\alpha(t) x$,
   $(I_{0^+}^\alpha (\mathcal{S}_\alpha(\cdot) x))(t) =
   \int_0^t \mathcal{P}_\alpha(s) x\,\mathrm{d}s$,
   $(D_{0^+}^{1, 1 - \alpha} (\mathcal{S}_\alpha(\cdot) x))(t) = \mathcal{P}_\alpha(t) x$, and
   $(D_{T^-}^{1, 1 - \alpha} (\tau \mapsto \mathcal{S}_\alpha(T - \tau) x))(t)
   = \mathcal{P}_\alpha(T - t) x$.

## Main definitions

* `PaperLib.Semigroups.StronglyContinuousSemigroup.IsUniformlyBounded`: uniform operator-norm
  boundedness $\sup_{t \ge 0} \|S(t)\| < \infty$ of a $C_0$-semigroup.
* `PaperLib.Semigroups.StronglyContinuousSemigroup.subordinatedResolvent`: Mainardi–Wright
  subordinated resolvent family $\mathcal{S}_\alpha(t) \in \mathcal{L}(X)$.
* `PaperLib.Semigroups.StronglyContinuousSemigroup.subordinatedKernel`: Mainardi–Wright
  normalized Duhamel kernel $\mathcal{K}_\alpha(t) \in \mathcal{L}(X)$.
* `PaperLib.Semigroups.StronglyContinuousSemigroup.rlPropagator`: singular Riemann–Liouville
  fractional propagator $\mathcal{P}_\alpha(t) \in \mathcal{L}(X)$.

## Main results

(All declarations below lie in `PaperLib.Semigroups`.)

* `PaperLib.Semigroups.ContractionSemigroup.isUniformlyBounded`,
  `PaperLib.Semigroups.StronglyContinuousSemigroup.IsUniformlyBounded.hilbertAdjoint`: uniform
  boundedness for contraction and Hilbert-adjoint semigroups.
* `PaperLib.Semigroups.StronglyContinuousSemigroup.rlPropagator_apply_eq_integral_stableSubDensity`,
  `StronglyContinuousSemigroup.subordinatedResolvent_apply_eq_integral_stableSubDensity`,
  `PaperLib.Semigroups.StronglyContinuousSemigroup.norm_subordinatedResolvent_le`,
  `PaperLib.Semigroups.StronglyContinuousSemigroup.norm_subordinatedKernel_le`,
  `PaperLib.Semigroups.StronglyContinuousSemigroup.norm_rlPropagator_le`: stable subordinator
  representations and uniform operator-norm bounds.
* `PaperLib.Semigroups.StronglyContinuousSemigroup.continuousOn_subordinatedResolvent_apply`,
  `PaperLib.Semigroups.StronglyContinuousSemigroup.continuousOn_subordinatedKernel_apply`,
  `PaperLib.Semigroups.StronglyContinuousSemigroup.continuousOn_rlPropagator_apply`,
  `PaperLib.Semigroups.StronglyContinuousSemigroup.tendsto_gamma_mul_rpow_smul_rlPropagator_zero`:
  strong continuity and weighted initial trace.
* `PaperLib.Semigroups.StronglyContinuousSemigroup.intertwine_subordinatedResolvent`,
  `PaperLib.Semigroups.StronglyContinuousSemigroup.adjoint_subordinatedResolvent`,
  `PaperLib.Semigroups.StronglyContinuousSemigroup.subordinatedResolvent_eigenvector`: intertwiner
  commutation, Hilbert-space adjoints, and Mittag-Leffler eigenvector formulas.
* `PaperLib.Semigroups.StronglyContinuousSemigroup.riemannLiouvilleIntegral_rlPropagator_apply`,
  `StronglyContinuousSemigroup.riemannLiouvilleIntegral_subordinatedResolvent_apply`,
  `StronglyContinuousSemigroup.riemannLiouvilleDerivOrder_subordinatedResolvent_apply`,
  `StronglyContinuousSemigroup.riemannLiouvilleDerivRightOrder_subordinatedResolvent_sub_apply`:
  Riemann–Liouville fractional integral and left/right fractional derivative identities.

## References

* W. Arendt, C. J. K. Batty, M. Hieber, and F. Neubrander, *Vector-valued Laplace Transforms and
  Cauchy Problems*, Birkhäuser, 2011, `doi:10.1007/978-3-0348-0087-7`.
* R. L. Schilling, R. Song, and Z. Vondraček, *Bernstein Functions*, De Gruyter, 2012,
  `doi:10.1515/9783110269338`.
* Y. Zhou and F. Jiao, *Nonlocal Cauchy problem for fractional evolution equations*,
  Nonlinear Anal. Real World Appl. 11 (2010), 4465–4475, `doi:10.1016/j.nonrwa.2010.05.029`.
* F. Mainardi and R. Gorenflo, *On Mittag-Leffler-type functions in fractional evolution
  processes*, J. Comput. Appl. Math. 118 (2000), 283–299, `doi:10.1016/s0377-0427(00)00294-6`.
* A. Balakrishnan, *Fractional powers of closed operators and the semigroups generated by them*,
  Pacific J. Math. 10 (1960), `doi:10.2140/pjm.1960.10.419`.
* W. Arendt, *Vector-valued Laplace transforms and Cauchy problems*, Israel J. Math. (1987),
  `doi:10.1007/bf02774144`.

## Tags

C0-semigroups, subordination, Mainardi-Wright density, Riemann-Liouville propagator, fractional
calculus
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Semigroups PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace PaperLib.Semigroups

/-! ### 1. Uniform Boundedness and Subordinated Operator Families -/

namespace StronglyContinuousSemigroup
section Normed
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniform operator-norm boundedness $\sup_{t \ge 0} \|S(t)\| < \infty$ of a $C_0$-semigroup. -/
def IsUniformlyBounded (S : StronglyContinuousSemigroup X) : Prop :=
  ∃ M : ℝ, ∀ t : ℝ≥0, ‖S t‖ ≤ M

/-- Unfolding equivalence for `StronglyContinuousSemigroup.IsUniformlyBounded`. -/
@[grind =] theorem isUniformlyBounded_iff {S : StronglyContinuousSemigroup X} :
    IsUniformlyBounded S ↔ ∃ M : ℝ, ∀ t : ℝ≥0, ‖S t‖ ≤ M := Iff.rfl

/-- Constructs `IsUniformlyBounded` from an explicit global operator-norm bound `M`. -/
theorem IsUniformlyBounded.of_norm_le {S : StronglyContinuousSemigroup X} {M : ℝ}
    (hM : ∀ t : ℝ≥0, ‖S t‖ ≤ M) : IsUniformlyBounded S := ⟨M, hM⟩
end Normed

section HilbertBounded
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniform boundedness transfers to the Hilbert-space adjoint semigroup `S.hilbertAdjoint`. -/
theorem IsUniformlyBounded.hilbertAdjoint {S : StronglyContinuousSemigroup H}
    (hS : IsUniformlyBounded S) : IsUniformlyBounded S.hilbertAdjoint := by
  obtain ⟨M, hM⟩ := hS
  exact ⟨M, fun t ↦ by rw [S.norm_hilbertAdjoint_apply]; exact hM t⟩

/-- `S.hilbertAdjoint` is uniformly bounded if and only if `S` is uniformly bounded. -/
theorem isUniformlyBounded_hilbertAdjoint_iff {S : StronglyContinuousSemigroup H} :
    IsUniformlyBounded S.hilbertAdjoint ↔ IsUniformlyBounded S :=
  ⟨fun h ↦ by simpa using h.hilbertAdjoint, IsUniformlyBounded.hilbertAdjoint⟩
end HilbertBounded
end StronglyContinuousSemigroup

/-- Every contraction semigroup is uniformly bounded with constant `M = 1`. -/
theorem ContractionSemigroup.isUniformlyBounded {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : ContractionSemigroup X) :
    StronglyContinuousSemigroup.IsUniformlyBounded S.toStronglyContinuousSemigroup :=
  ⟨1, S.contracting⟩

namespace StronglyContinuousSemigroup

section BanachDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma stronglyMeasurable_rescaled_orbit (S : StronglyContinuousSemigroup X)
    (c : ℝ) (x : X) : StronglyMeasurable (fun θ : ℝ ↦ S (Real.toNNReal (c * θ)) x) := by
  have hc : Continuous (fun θ : ℝ ↦ S.realOperator (c * θ) x) :=
    (S.continuous_realOperator_apply x).comp (continuous_const.mul continuous_id)
  simpa only [Function.comp_def, S.realOperator_def] using hc.stronglyMeasurable

omit [CompleteSpace X] in
private lemma norm_nonneg_smul_orbit_le {S : StronglyContinuousSemigroup X} {M w : ℝ}
    (hM : ∀ s : ℝ≥0, ‖S s‖ ≤ M) (hw : 0 ≤ w) (u : ℝ) (x : X) :
    ‖w • S (Real.toNNReal u) x‖ ≤ (M * ‖x‖) * w := by
  rw [norm_smul, Real.norm_of_nonneg hw, mul_comm (M * ‖x‖)]
  exact mul_le_mul_of_nonneg_left
    (((S _).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg x))) hw

/-- Bochner integrability on $(0, \infty)$ of $\theta \mapsto \phi_\alpha(\theta) S(t^\alpha
\theta) x$ for $\alpha \in (0, 1)$ under `IsUniformlyBounded S`, without separability assumptions on
`X`. -/
theorem integrableOn_mainardiWrightDensity_smul_orbit {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) (x : X) :
    IntegrableOn (fun θ : ℝ ↦
      mainardiWrightDensity α θ • S (Real.toNNReal (t ^ α * θ)) x) (Ioi 0) := by
  obtain ⟨M, hM⟩ := hS
  exact ((integrableOn_mainardiWrightDensity hα0 hα1).const_mul (M * ‖x‖)).mono'
    ((measurable_mainardiWrightDensity hα0 hα1).aestronglyMeasurable.smul
      (stronglyMeasurable_rescaled_orbit S (t ^ α) x).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun θ _ ↦
      norm_nonneg_smul_orbit_le hM (mainardiWrightDensity_nonneg α θ) _ x)

/-- Bochner integrability on $(0, \infty)$ of $\theta \mapsto (\theta \phi_\alpha(\theta))
S(t^\alpha \theta) x$ for $\alpha \in (0, 1)$ under `IsUniformlyBounded S`, without separability
assumptions on `X`. -/
theorem integrableOn_id_mul_mainardiWrightDensity_smul_orbit {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) (x : X) :
    IntegrableOn (fun θ : ℝ ↦
      (θ * mainardiWrightDensity α θ) • S (Real.toNNReal (t ^ α * θ)) x) (Ioi 0) := by
  obtain ⟨M, hM⟩ := hS
  exact ((integrableOn_id_mul_mainardiWrightDensity hα0 hα1).const_mul (M * ‖x‖)).mono'
    ((measurable_id.mul (measurable_mainardiWrightDensity hα0 hα1)).aestronglyMeasurable.smul
      (stronglyMeasurable_rescaled_orbit S (t ^ α) x).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun θ hθ ↦
      norm_nonneg_smul_orbit_le hM
        (mul_nonneg (mem_Ioi.mp hθ).le (mainardiWrightDensity_nonneg α θ)) _ x)

omit [CompleteSpace X] in
private lemma norm_integral_mw_smul_orbit_le {S : StronglyContinuousSemigroup X} {M α : ℝ}
    (hM : ∀ s : ℝ≥0, ‖S s‖ ≤ M) (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) (x : X) :
    ‖∫ θ in Ioi (0 : ℝ), mainardiWrightDensity α θ • S (Real.toNNReal (t ^ α * θ)) x‖ ≤
      M * ‖x‖ := by
  calc ‖∫ θ in Ioi (0 : ℝ), mainardiWrightDensity α θ • S (Real.toNNReal (t ^ α * θ)) x‖
      ≤ ∫ θ in Ioi (0 : ℝ), (M * ‖x‖) * mainardiWrightDensity α θ :=
        norm_integral_le_of_norm_le
          ((integrableOn_mainardiWrightDensity hα0 hα1).const_mul (M * ‖x‖))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun θ _ ↦
            norm_nonneg_smul_orbit_le hM (mainardiWrightDensity_nonneg α θ) _ x)
    _ = M * ‖x‖ := by rw [integral_const_mul, integral_mainardiWrightDensity_Ioi hα0 hα1, mul_one]

omit [CompleteSpace X] in
private lemma norm_alpha_smul_integral_id_mw_smul_orbit_le {S : StronglyContinuousSemigroup X}
    {M α : ℝ} (hM : ∀ s : ℝ≥0, ‖S s‖ ≤ M) (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) (x : X) :
    ‖α • ∫ θ in Ioi (0 : ℝ),
        (θ * mainardiWrightDensity α θ) • S (Real.toNNReal (t ^ α * θ)) x‖ ≤
      (M / Real.Gamma α) * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg hα0.le]
  calc α * ‖∫ θ in Ioi (0 : ℝ),
          (θ * mainardiWrightDensity α θ) • S (Real.toNNReal (t ^ α * θ)) x‖
      ≤ α * ∫ θ in Ioi (0 : ℝ), (M * ‖x‖) * (θ * mainardiWrightDensity α θ) := by
        gcongr
        exact norm_integral_le_of_norm_le
          ((integrableOn_id_mul_mainardiWrightDensity hα0 hα1).const_mul (M * ‖x‖))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun θ hθ ↦
            norm_nonneg_smul_orbit_le hM
              (mul_nonneg (mem_Ioi.mp hθ).le (mainardiWrightDensity_nonneg α θ)) _ x)
    _ = (M / Real.Gamma α) * ‖x‖ := by
        rw [integral_const_mul, mul_left_comm α (M * ‖x‖),
          alpha_mul_integral_id_mul_mainardiWrightDensity hα0 hα1]; ring

/-- Subordinated resolvent family $\mathcal{S}_\alpha(t) \in \mathcal{L}(X)$ associated with a
$C_0$-semigroup `S`: given for $\alpha \in (0, 1)$ and $t \ge 0$ (when `IsUniformlyBounded S`) by
$\int_0^\infty \phi_\alpha(\theta) S(t^\alpha \theta)\,\mathrm{d}\theta$, equal to $S(t)$ when
$\alpha = 1$ and $t \ge 0$, and $0$ otherwise. -/
noncomputable def subordinatedResolvent (S : StronglyContinuousSemigroup X) (α t : ℝ) :
    X →L[ℝ] X := by
  classical
  exact if h : 0 < α ∧ α < 1 ∧ 0 ≤ t then
    if hS : IsUniformlyBounded S then
      LinearMap.mkContinuous
        { toFun := fun x ↦ ∫ θ in Ioi (0 : ℝ),
            mainardiWrightDensity α θ • S (Real.toNNReal (t ^ α * θ)) x
          map_add' := fun x y ↦ by
            have hadd : (fun θ : ℝ ↦ mainardiWrightDensity α θ •
                S (Real.toNNReal (t ^ α * θ)) (x + y)) =
              (fun θ ↦ mainardiWrightDensity α θ • S (Real.toNNReal (t ^ α * θ)) x) +
                (fun θ ↦ mainardiWrightDensity α θ • S (Real.toNNReal (t ^ α * θ)) y) :=
              funext fun _ ↦ by rw [ContinuousLinearMap.map_add, smul_add]; rfl
            rw [hadd]
            exact integral_add
              (integrableOn_mainardiWrightDensity_smul_orbit hS h.1 h.2.1 t x)
              (integrableOn_mainardiWrightDensity_smul_orbit hS h.1 h.2.1 t y)
          map_smul' := fun c x ↦ by
            dsimp only [RingHom.id_apply]; rw [← integral_smul]
            exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
              rw [ContinuousLinearMap.map_smul, smul_comm] }
        hS.choose
        (norm_integral_mw_smul_orbit_le hS.choose_spec h.1 h.2.1 t)
    else 0
  else if α = 1 ∧ 0 ≤ t then S (Real.toNNReal t) else 0

/-- Subordinated regular kernel $\mathcal{K}_\alpha(t) \in \mathcal{L}(X)$ associated with a
$C_0$-semigroup `S`: given for $\alpha \in (0, 1)$ and $t \ge 0$ (when `IsUniformlyBounded S`) by
$\alpha \int_0^\infty \theta \phi_\alpha(\theta) S(t^\alpha \theta)\,\mathrm{d}\theta$, equal to
$S(t)$ when $\alpha = 1$ and $t \ge 0$, and $0$ otherwise. -/
noncomputable def subordinatedKernel (S : StronglyContinuousSemigroup X) (α t : ℝ) :
    X →L[ℝ] X := by
  classical
  exact if h : 0 < α ∧ α < 1 ∧ 0 ≤ t then
    if hS : IsUniformlyBounded S then
      LinearMap.mkContinuous
        { toFun := fun x ↦ α • ∫ θ in Ioi (0 : ℝ),
            (θ * mainardiWrightDensity α θ) • S (Real.toNNReal (t ^ α * θ)) x
          map_add' := fun x y ↦ by
            have hadd : (fun θ : ℝ ↦ (θ * mainardiWrightDensity α θ) •
                S (Real.toNNReal (t ^ α * θ)) (x + y)) =
              fun θ ↦ (θ * mainardiWrightDensity α θ) • S (Real.toNNReal (t ^ α * θ)) x +
                (θ * mainardiWrightDensity α θ) • S (Real.toNNReal (t ^ α * θ)) y :=
              funext fun _ ↦ by rw [ContinuousLinearMap.map_add, smul_add]
            rw [hadd, integral_add
              (integrableOn_id_mul_mainardiWrightDensity_smul_orbit hS h.1 h.2.1 t x)
              (integrableOn_id_mul_mainardiWrightDensity_smul_orbit hS h.1 h.2.1 t y), smul_add]
          map_smul' := fun c x ↦ by
            dsimp only [RingHom.id_apply]; rw [smul_comm c α]
            congr 1; rw [← integral_smul]
            exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
              rw [ContinuousLinearMap.map_smul, smul_comm] }
        (hS.choose / Real.Gamma α)
        (norm_alpha_smul_integral_id_mw_smul_orbit_le hS.choose_spec h.1 h.2.1 t)
    else 0
  else if α = 1 ∧ 0 ≤ t then S (Real.toNNReal t) else 0

/-- Singular Riemann–Liouville propagator $\mathcal{P}_\alpha(t) \in \mathcal{L}(X)$: equal to
$t^{\alpha - 1} \mathcal{K}_\alpha(t)$ for $\alpha \in (0, 1]$ and $t > 0$, to
`ContinuousLinearMap.id ℝ X` at $(\alpha, t) = (1, 0)$, and $0$ otherwise. -/
noncomputable def rlPropagator (S : StronglyContinuousSemigroup X) (α t : ℝ) : X →L[ℝ] X := by
  classical
  exact if 0 < α ∧ α ≤ 1 ∧ 0 < t then (t ^ (α - 1)) • subordinatedKernel S α t
  else if α = 1 ∧ t = 0 then ContinuousLinearMap.id ℝ X else 0

/-- Pointwise definitional formula for `StronglyContinuousSemigroup.subordinatedResolvent`. -/
lemma subordinatedResolvent_def (S : StronglyContinuousSemigroup X) (α t : ℝ) (x : X) :
    subordinatedResolvent S α t x = by
      classical
      exact if 0 < α ∧ α < 1 ∧ 0 ≤ t then
        if IsUniformlyBounded S then
          ∫ θ in Ioi (0 : ℝ), mainardiWrightDensity α θ • S (Real.toNNReal (t ^ α * θ)) x
        else 0
      else if α = 1 ∧ 0 ≤ t then S (Real.toNNReal t) x else 0 := by
  classical
  dsimp only [subordinatedResolvent]; split_ifs <;> rfl

/-- Pointwise definitional formula for `StronglyContinuousSemigroup.subordinatedKernel`. -/
lemma subordinatedKernel_def (S : StronglyContinuousSemigroup X) (α t : ℝ) (x : X) :
    subordinatedKernel S α t x = by
      classical
      exact if 0 < α ∧ α < 1 ∧ 0 ≤ t then
        if IsUniformlyBounded S then
          α • ∫ θ in Ioi (0 : ℝ),
            (θ * mainardiWrightDensity α θ) • S (Real.toNNReal (t ^ α * θ)) x
        else 0
      else if α = 1 ∧ 0 ≤ t then S (Real.toNNReal t) x else 0 := by
  classical
  dsimp only [subordinatedKernel]; split_ifs <;> rfl

/-- Operator-level definitional formula for `StronglyContinuousSemigroup.rlPropagator`. -/
lemma rlPropagator_def (S : StronglyContinuousSemigroup X) (α t : ℝ) :
    rlPropagator S α t = by
      classical
      exact if 0 < α ∧ α ≤ 1 ∧ 0 < t then (t ^ (α - 1)) • subordinatedKernel S α t
      else if α = 1 ∧ t = 0 then ContinuousLinearMap.id ℝ X else 0 := by
  rw [rlPropagator]

/-- `subordinatedResolvent S α t` vanishes for $t < 0$. -/
@[simp] theorem subordinatedResolvent_of_lt_zero (S : StronglyContinuousSemigroup X) (α : ℝ)
    {t : ℝ} (ht : t < 0) : subordinatedResolvent S α t = 0 := by
  classical
  ext x; rw [subordinatedResolvent_def S]; simp [not_le.mpr ht]

/-- `subordinatedKernel S α t` vanishes for $t < 0$. -/
@[simp] theorem subordinatedKernel_of_lt_zero (S : StronglyContinuousSemigroup X) (α : ℝ) {t : ℝ}
    (ht : t < 0) : subordinatedKernel S α t = 0 := by
  classical
  ext x; rw [subordinatedKernel_def S]; simp [not_le.mpr ht]

/-- `rlPropagator S α t` vanishes for $t < 0$. -/
@[simp] theorem rlPropagator_of_lt_zero (S : StronglyContinuousSemigroup X) (α : ℝ) {t : ℝ}
    (ht : t < 0) : rlPropagator S α t = 0 := by
  classical
  rw [rlPropagator_def S]; simp [ht.not_gt, ht.ne]

/-- At $\alpha = 1$ and $t \ge 0$, `subordinatedResolvent S 1 t` recovers `S (Real.toNNReal t)`. -/
@[simp] theorem subordinatedResolvent_one_eq (S : StronglyContinuousSemigroup X) {t : ℝ}
    (ht : 0 ≤ t) : subordinatedResolvent S 1 t = S (Real.toNNReal t) := by
  classical
  ext x; rw [subordinatedResolvent_def S]; simp [ht]

/-- At $\alpha = 1$ and $t \ge 0$, `subordinatedKernel S 1 t` recovers `S (Real.toNNReal t)`. -/
@[simp] theorem subordinatedKernel_one_eq (S : StronglyContinuousSemigroup X) {t : ℝ}
    (ht : 0 ≤ t) : subordinatedKernel S 1 t = S (Real.toNNReal t) := by
  classical
  ext x; rw [subordinatedKernel_def S]; simp [ht]

/-- At $(\alpha, t) = (1, 0)$, `rlPropagator S 1 0 = ContinuousLinearMap.id ℝ X`. -/
@[simp, grind =] theorem rlPropagator_one_zero (S : StronglyContinuousSemigroup X) :
    rlPropagator S 1 0 = ContinuousLinearMap.id ℝ X := by
  classical
  rw [rlPropagator_def S]; simp

/-- For $\alpha \in (0, 1]$ and $t > 0$, `rlPropagator S α t = (t ^ (α - 1)) •
subordinatedKernel S α t`. -/
@[simp] theorem rlPropagator_of_pos (S : StronglyContinuousSemigroup X) {α t : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (ht : 0 < t) :
    rlPropagator S α t = (t ^ (α - 1)) • subordinatedKernel S α t := by
  classical
  rw [rlPropagator_def S, ite_eq_left ⟨hα0, hα1, ht⟩]

/-- At $\alpha = 1$ and $t \ge 0$, `rlPropagator S 1 t` recovers `S (Real.toNNReal t)`. -/
theorem rlPropagator_one_eq (S : StronglyContinuousSemigroup X) {t : ℝ} (ht : 0 ≤ t) :
    rlPropagator S 1 t = S (Real.toNNReal t) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · rw [rlPropagator_of_pos S zero_lt_one le_rfl ht_pos, sub_self, Real.rpow_zero, one_smul,
      subordinatedKernel_one_eq S ht]

/-- Rescaling `rlPropagator S α t` by $t^{1 - \alpha}$ recovers `subordinatedKernel S α t` for
$\alpha \in (0, 1]$ and $t > 0$. -/
theorem rpow_one_sub_smul_rlPropagator (S : StronglyContinuousSemigroup X) {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    (t ^ (1 - α)) • rlPropagator S α t = subordinatedKernel S α t := by
  rw [rlPropagator_of_pos S hα0 hα1 ht, smul_smul, ← Real.rpow_add ht, sub_add_sub_cancel,
    sub_self, Real.rpow_zero, one_smul]

/-- Mainardi–Wright integral evaluation of `subordinatedResolvent S α t x` for $\alpha \in (0, 1)$
and $t \ge 0$ when `IsUniformlyBounded S`. -/
theorem subordinatedResolvent_apply_of_lt_one {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) (x : X) :
    subordinatedResolvent S α t x =
      ∫ θ in Ioi (0 : ℝ), mainardiWrightDensity α θ • S (Real.toNNReal (t ^ α * θ)) x := by
  classical
  rw [subordinatedResolvent_def S, ite_eq_left ⟨hα0, hα1, ht⟩, ite_eq_left hS]

/-- Mainardi–Wright integral evaluation of `subordinatedKernel S α t x` for $\alpha \in (0, 1)$ and
$t \ge 0$ when `IsUniformlyBounded S`. -/
theorem subordinatedKernel_apply_of_lt_one {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) (x : X) :
    subordinatedKernel S α t x = α • ∫ θ in Ioi (0 : ℝ),
      (θ * mainardiWrightDensity α θ) • S (Real.toNNReal (t ^ α * θ)) x := by
  classical
  rw [subordinatedKernel_def S, ite_eq_left ⟨hα0, hα1, ht⟩, ite_eq_left hS]

/-! ### 2. Analytical, Intertwining, Adjoint, and Spectral Properties -/

/-- Initial value $\mathcal{S}_\alpha(0) = \mathrm{id}_X$ for $\alpha \in (0, 1]$ under
`IsUniformlyBounded S`. -/
theorem subordinatedResolvent_zero {S : StronglyContinuousSemigroup X} (hS : IsUniformlyBounded S)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    subordinatedResolvent S α 0 = ContinuousLinearMap.id ℝ X := by
  rcases hα1.eq_or_lt with rfl | hlt
  · simp
  · ext x
    rw [subordinatedResolvent_apply_of_lt_one hS hα0 hlt le_rfl x, Real.zero_rpow hα0.ne']
    simp only [zero_mul, Real.toNNReal_zero, S.map_zero, ContinuousLinearMap.id_apply]
    rw [integral_smul_const, integral_mainardiWrightDensity_Ioi hα0 hlt, one_smul]

/-- Initial value $\mathcal{K}_\alpha(0) = \Gamma(\alpha)^{-1}\,\mathrm{id}_X$ for
$\alpha \in (0, 1]$ under `IsUniformlyBounded S`. -/
theorem subordinatedKernel_zero {S : StronglyContinuousSemigroup X} (hS : IsUniformlyBounded S)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    subordinatedKernel S α 0 = (Real.Gamma α)⁻¹ • ContinuousLinearMap.id ℝ X := by
  rcases hα1.eq_or_lt with rfl | hlt
  · simp [Real.Gamma_one]
  · ext x
    rw [subordinatedKernel_apply_of_lt_one hS hα0 hlt le_rfl x, Real.zero_rpow hα0.ne']
    simp only [zero_mul, Real.toNNReal_zero, S.map_zero, ContinuousLinearMap.id_apply]
    rw [integral_smul_const, smul_smul, alpha_mul_integral_id_mul_mainardiWrightDensity hα0 hlt]
    rfl

/-- One-sided $\alpha$-stable subordinator representation
$\mathcal{P}_\alpha(t) x = \int_0^\infty \eta_{2\alpha}(u, t) S(u) x\,\mathrm{d}u$ for
$\alpha \in (0, 1)$ and $t > 0$. -/
theorem rlPropagator_apply_eq_integral_stableSubDensity {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (x : X) :
    rlPropagator S α t x =
      ∫ u in Ioi (0 : ℝ), stableSubDensity (2 * α) u t • S (Real.toNNReal u) x := by
  have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  rw [rlPropagator_of_pos S hα0 hα1.le ht, smul_apply,
    subordinatedKernel_apply_of_lt_one hS hα0 hα1 ht.le x, smul_smul, ← integral_smul]
  have hcongr : (∫ θ in Ioi (0 : ℝ), (t ^ (α - 1) * α) •
        ((θ * mainardiWrightDensity α θ) • S (Real.toNNReal (t ^ α * θ)) x)) =
      t ^ α • ∫ θ in Ioi (0 : ℝ),
        stableSubDensity (2 * α) (t ^ α * θ) t • S (Real.toNNReal (t ^ α * θ)) x := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
    rw [smul_smul, smul_smul,
      rpow_mul_stableSubDensity_eq_mainardiWrightDensity hα0 hα1 (mem_Ioi.mp hθ) ht]
    congr 1; ring
  have hchg := integral_comp_mul_left_Ioi'
    (fun u ↦ stableSubDensity (2 * α) u t • S (Real.toNNReal u) x) 0 htα
  rw [mul_zero] at hchg
  exact hcongr.trans hchg

/-- One-sided $\alpha$-stable subordinator representation
$\mathcal{S}_\alpha(t) x = \int_0^\infty \frac{t}{\alpha u} \eta_{2\alpha}(u, t) S(u) x\,
\mathrm{d}u$ for $\alpha \in (0, 1)$ and $t > 0$. -/
theorem subordinatedResolvent_apply_eq_integral_stableSubDensity
    {S : StronglyContinuousSemigroup X} (hS : IsUniformlyBounded S) {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (x : X) :
    subordinatedResolvent S α t x =
      ∫ u in Ioi (0 : ℝ),
        (t / (α * u) * stableSubDensity (2 * α) u t) • S (Real.toNNReal u) x := by
  have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  rw [subordinatedResolvent_apply_of_lt_one hS hα0 hα1 ht.le x]
  have hcongr : (∫ θ in Ioi (0 : ℝ), mainardiWrightDensity α θ • S (Real.toNNReal (t ^ α * θ)) x) =
      t ^ α • ∫ θ in Ioi (0 : ℝ),
        (t / (α * (t ^ α * θ)) * stableSubDensity (2 * α) (t ^ α * θ) t) •
          S (Real.toNNReal (t ^ α * θ)) x := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
    have hθ_pos : 0 < θ := mem_Ioi.mp hθ
    have hsc := rpow_mul_stableSubDensity_eq_mainardiWrightDensity hα0 hα1 hθ_pos ht
    have ht_pow : t * t ^ (α - 1) = t ^ α := by
      calc t * t ^ (α - 1) = t ^ (1 : ℝ) * t ^ (α - 1) := by rw [Real.rpow_one]
        _ = t ^ α := by rw [← Real.rpow_add ht]; congr 1; ring
    rw [smul_smul]; congr 1; symm
    calc t ^ α * (t / (α * (t ^ α * θ)) * stableSubDensity (2 * α) (t ^ α * θ) t)
        = t / (α * (t ^ α * θ)) * (t ^ α * stableSubDensity (2 * α) (t ^ α * θ) t) := by ring
      _ = ((t * t ^ (α - 1)) / t ^ α) * ((α * θ) / (α * θ)) * mainardiWrightDensity α θ := by
          rw [hsc]; field_simp [hα0.ne', htα.ne', hθ_pos.ne']
      _ = mainardiWrightDensity α θ := by
          rw [ht_pow, div_self htα.ne', div_self (mul_pos hα0 hθ_pos).ne']; ring
  have hchg := integral_comp_mul_left_Ioi'
    (fun u ↦ (t / (α * u) * stableSubDensity (2 * α) u t) • S (Real.toNNReal u) x) 0 htα
  rw [mul_zero] at hchg
  exact hcongr.trans hchg

/-- Uniform operator-norm bound $\|\mathcal{S}_\alpha(t)\| \le M$ for $\alpha \in (0, 1]$ and
$t \ge 0$ whenever $\sup_{s \ge 0} \|S(s)\| \le M$. -/
theorem norm_subordinatedResolvent_le {S : StronglyContinuousSemigroup X} {M α t : ℝ}
    (hM : ∀ s : ℝ≥0, ‖S s‖ ≤ M) (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    ‖subordinatedResolvent S α t‖ ≤ M := by
  have hM_nn : 0 ≤ M := (norm_nonneg (S 0)).trans (hM 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun x ↦ ?_
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [subordinatedResolvent_one_eq S ht]
    exact ((S _).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg x))
  · rw [subordinatedResolvent_apply_of_lt_one ⟨M, hM⟩ hα0 hlt ht x]
    exact norm_integral_mw_smul_orbit_le hM hα0 hlt t x

/-- Uniform operator-norm bound $\|\mathcal{K}_\alpha(t)\| \le M / \Gamma(\alpha)$ for
$\alpha \in (0, 1]$ and $t \ge 0$ whenever $\sup_{s \ge 0} \|S(s)\| \le M$. -/
theorem norm_subordinatedKernel_le {S : StronglyContinuousSemigroup X} {M α t : ℝ}
    (hM : ∀ s : ℝ≥0, ‖S s‖ ≤ M) (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    ‖subordinatedKernel S α t‖ ≤ M / Real.Gamma α := by
  have hM_nn : 0 ≤ M := (norm_nonneg (S 0)).trans (hM 0)
  refine ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg hM_nn (Real.Gamma_pos_of_pos hα0).le) fun x ↦ ?_
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [subordinatedKernel_one_eq S ht, Real.Gamma_one, div_one]
    exact ((S _).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg x))
  · rw [subordinatedKernel_apply_of_lt_one ⟨M, hM⟩ hα0 hlt ht x]
    exact norm_alpha_smul_integral_id_mw_smul_orbit_le hM hα0 hlt t x

/-- Singular operator-norm bound $\|\mathcal{P}_\alpha(t)\| \le (M / \Gamma(\alpha)) t^{\alpha - 1}$
for $\alpha \in (0, 1]$ and $t > 0$ whenever $\sup_{s \ge 0} \|S(s)\| \le M$. -/
theorem norm_rlPropagator_le {S : StronglyContinuousSemigroup X} {M α t : ℝ}
    (hM : ∀ s : ℝ≥0, ‖S s‖ ≤ M) (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    ‖rlPropagator S α t‖ ≤ M / Real.Gamma α * t ^ (α - 1) := by
  rw [rlPropagator_of_pos S hα0 hα1 ht, norm_smul,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_subordinatedKernel_le hM hα0 hα1 ht.le)
    (Real.rpow_pos_of_pos ht _).le

/-- Strong continuity of $t \mapsto \mathcal{S}_\alpha(t) x$ on $[0, \infty)$ for
$\alpha \in (0, 1]$ under `IsUniformlyBounded S`. -/
theorem continuousOn_subordinatedResolvent_apply {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : X) :
    ContinuousOn (fun t : ℝ ↦ subordinatedResolvent S α t x) (Ici 0) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · exact (S.continuous_realOperator_apply x).continuousOn.congr fun t ht ↦ by
      dsimp only; rw [subordinatedResolvent_one_eq S ht, S.realOperator_def]
  · obtain ⟨M, hM⟩ := hS
    refine (continuousOn_of_dominated
      (F := fun t θ ↦ mainardiWrightDensity α θ • S (Real.toNNReal (t ^ α * θ)) x)
      (fun t _ ↦ (measurable_mainardiWrightDensity hα0 hlt).aestronglyMeasurable.smul
        (stronglyMeasurable_rescaled_orbit S (t ^ α) x).aestronglyMeasurable)
      (fun _ _ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun θ _ ↦
        norm_nonneg_smul_orbit_le hM (mainardiWrightDensity_nonneg α θ) _ x)
      ((integrableOn_mainardiWrightDensity hα0 hlt).const_mul (M * ‖x‖))
      (ae_of_all _ fun θ ↦ by
        have hc : Continuous
            (fun t : ℝ ↦ mainardiWrightDensity α θ • S.realOperator (t ^ α * θ) x) :=
          continuous_const.smul ((S.continuous_realOperator_apply x).comp
            ((Real.continuous_rpow_const hα0.le).mul continuous_const))
        exact hc.continuousOn.congr fun _ _ ↦ by dsimp only; rw [S.realOperator_def])).congr
      fun t ht ↦ subordinatedResolvent_apply_of_lt_one ⟨M, hM⟩ hα0 hlt ht x

/-- Strong continuity of $t \mapsto \mathcal{K}_\alpha(t) x$ on $[0, \infty)$ for
$\alpha \in (0, 1]$ under `IsUniformlyBounded S`. -/
theorem continuousOn_subordinatedKernel_apply {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : X) :
    ContinuousOn (fun t : ℝ ↦ subordinatedKernel S α t x) (Ici 0) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · exact (S.continuous_realOperator_apply x).continuousOn.congr fun t ht ↦ by
      dsimp only; rw [subordinatedKernel_one_eq S ht, S.realOperator_def]
  · obtain ⟨M, hM⟩ := hS
    have hcont_int : ContinuousOn (fun t : ℝ ↦ ∫ θ in Ioi (0 : ℝ),
        (θ * mainardiWrightDensity α θ) • S (Real.toNNReal (t ^ α * θ)) x) (Ici 0) :=
      continuousOn_of_dominated
        (fun t _ ↦ (measurable_id.mul
          (measurable_mainardiWrightDensity hα0 hlt)).aestronglyMeasurable.smul
          (stronglyMeasurable_rescaled_orbit S (t ^ α) x).aestronglyMeasurable)
        (fun _ _ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun θ hθ ↦
          norm_nonneg_smul_orbit_le hM
            (mul_nonneg (mem_Ioi.mp hθ).le (mainardiWrightDensity_nonneg α θ)) _ x)
        ((integrableOn_id_mul_mainardiWrightDensity hα0 hlt).const_mul (M * ‖x‖))
        (ae_of_all _ fun θ ↦ by
          have hc : Continuous (fun t : ℝ ↦
              (θ * mainardiWrightDensity α θ) • S.realOperator (t ^ α * θ) x) :=
            continuous_const.smul ((S.continuous_realOperator_apply x).comp
              ((Real.continuous_rpow_const hα0.le).mul continuous_const))
          exact hc.continuousOn.congr fun _ _ ↦ by dsimp only; rw [S.realOperator_def])
    exact (continuousOn_const.smul hcont_int).congr
      fun t ht ↦ subordinatedKernel_apply_of_lt_one ⟨M, hM⟩ hα0 hlt ht x

/-- Strong continuity of $t \mapsto \mathcal{P}_\alpha(t) x$ on $(0, \infty)$ for
$\alpha \in (0, 1]$ under `IsUniformlyBounded S`. -/
theorem continuousOn_rlPropagator_apply {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : X) :
    ContinuousOn (fun t : ℝ ↦ rlPropagator S α t x) (Ioi 0) := by
  have hc : ContinuousOn (fun t : ℝ ↦ t ^ (α - 1) • subordinatedKernel S α t x) (Ioi 0) :=
    (ContinuousOn.rpow_const (p := α - 1) continuousOn_id
      fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').smul
      ((continuousOn_subordinatedKernel_apply hS hα0 hα1 x).mono Ioi_subset_Ici_self)
  exact hc.congr fun t ht ↦ by rw [rlPropagator_of_pos S hα0 hα1 (mem_Ioi.mp ht), smul_apply]

/-- Weighted initial trace $\lim_{t \to 0^+} \Gamma(\alpha) t^{1 - \alpha} \mathcal{P}_\alpha(t) x
= x$ for $\alpha \in (0, 1]$ under `IsUniformlyBounded S`. -/
theorem tendsto_gamma_mul_rpow_smul_rlPropagator_zero {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : X) :
    Tendsto (fun t : ℝ ↦ (Real.Gamma α * t ^ (1 - α)) • rlPropagator S α t x)
      (𝓝[>] 0) (𝓝 x) := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hcont := (continuousOn_subordinatedKernel_apply hS hα0 hα1 x 0 (mem_Ici.mpr le_rfl)
    ).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have htend : Tendsto (fun t : ℝ ↦ Real.Gamma α • subordinatedKernel S α t x)
      (𝓝[>] 0) (𝓝 x) := by
    have h := hcont.const_smul (Real.Gamma α)
    dsimp only at h
    rwa [subordinatedKernel_zero hS hα0 hα1, smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, mul_inv_cancel₀ hG.ne', one_smul] at h
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← smul_apply, ← rpow_one_sub_smul_rlPropagator S hα0 hα1 (mem_Ioi.mp ht),
    smul_apply, smul_apply, smul_smul]

/-- Bounded intertwiner commutation for `subordinatedResolvent`: if `L ∘ S(s) = T(s) ∘ L` for all
$s \ge 0$ between uniformly bounded $C_0$-semigroups, then `L ∘ subordinatedResolvent S α t =
subordinatedResolvent T α t ∘ L` for all $\alpha, t \in \mathbb{R}$. -/
theorem intertwine_subordinatedResolvent {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {S : StronglyContinuousSemigroup X} {T : StronglyContinuousSemigroup Y}
    (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T) (L : X →L[ℝ] Y)
    (hL : ∀ s : ℝ≥0, L.comp (S s) = (T s).comp L) (α t : ℝ) :
    L.comp (subordinatedResolvent S α t) = (subordinatedResolvent T α t).comp L := by
  ext x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  by_cases h1 : 0 < α ∧ α < 1 ∧ 0 ≤ t
  · rw [subordinatedResolvent_apply_of_lt_one hS h1.1 h1.2.1 h1.2.2 x,
      subordinatedResolvent_apply_of_lt_one hT h1.1 h1.2.1 h1.2.2 (L x),
      ← L.integral_comp_comm (integrableOn_mainardiWrightDensity_smul_orbit hS h1.1 h1.2.1 t x)]
    refine setIntegral_congr_fun measurableSet_Ioi fun θ _ ↦ ?_
    rw [map_smul, ← ContinuousLinearMap.comp_apply, hL, ContinuousLinearMap.comp_apply]
  · by_cases h2 : α = 1 ∧ 0 ≤ t
    · rcases h2 with ⟨rfl, ht⟩
      rw [subordinatedResolvent_one_eq S ht, subordinatedResolvent_one_eq T ht]
      exact DFunLike.congr_fun (hL _) x
    · classical
      rw [subordinatedResolvent_def S, subordinatedResolvent_def T]; simp [h1, h2]

/-- Bounded intertwiner commutation for `subordinatedKernel`. -/
theorem intertwine_subordinatedKernel {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {S : StronglyContinuousSemigroup X} {T : StronglyContinuousSemigroup Y}
    (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T) (L : X →L[ℝ] Y)
    (hL : ∀ s : ℝ≥0, L.comp (S s) = (T s).comp L) (α t : ℝ) :
    L.comp (subordinatedKernel S α t) = (subordinatedKernel T α t).comp L := by
  ext x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  by_cases h1 : 0 < α ∧ α < 1 ∧ 0 ≤ t
  · rw [subordinatedKernel_apply_of_lt_one hS h1.1 h1.2.1 h1.2.2 x,
      subordinatedKernel_apply_of_lt_one hT h1.1 h1.2.1 h1.2.2 (L x), map_smul,
      ← L.integral_comp_comm
        (integrableOn_id_mul_mainardiWrightDensity_smul_orbit hS h1.1 h1.2.1 t x)]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun θ _ ↦ ?_
    rw [map_smul, ← ContinuousLinearMap.comp_apply, hL, ContinuousLinearMap.comp_apply]
  · by_cases h2 : α = 1 ∧ 0 ≤ t
    · rcases h2 with ⟨rfl, ht⟩
      rw [subordinatedKernel_one_eq S ht, subordinatedKernel_one_eq T ht]
      exact DFunLike.congr_fun (hL _) x
    · classical
      rw [subordinatedKernel_def S, subordinatedKernel_def T]; simp [h1, h2]

/-- Bounded intertwiner commutation for `rlPropagator`. -/
theorem intertwine_rlPropagator {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {S : StronglyContinuousSemigroup X} {T : StronglyContinuousSemigroup Y}
    (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T) (L : X →L[ℝ] Y)
    (hL : ∀ s : ℝ≥0, L.comp (S s) = (T s).comp L) (α t : ℝ) :
    L.comp (rlPropagator S α t) = (rlPropagator T α t).comp L := by
  classical
  rw [rlPropagator_def S, rlPropagator_def T]
  split_ifs
  · rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      intertwine_subordinatedKernel hS hT L hL α t]
  · ext x; simp
  · ext x; simp

/-- Mittag-Leffler eigenvector formula $\mathcal{S}_\alpha(t) e = E_{\alpha, 1}(-\lambda t^\alpha)
e$ for $\alpha \in (0, 1]$, $\lambda \ge 0$, and $t \ge 0$. -/
theorem subordinatedResolvent_eigenvector {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α lam t : ℝ} {e : X} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (he : ∀ s : ℝ≥0, S s e = Real.exp (-lam * (s : ℝ)) • e) (ht : 0 ≤ t) :
    subordinatedResolvent S α t e = Real.mittagLeffler α 1 (-lam * t ^ α) • e := by
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [subordinatedResolvent_one_eq S ht, he (Real.toNNReal t), Real.coe_toNNReal t ht,
      Real.rpow_one, Real.mittagLeffler_one_one]
  · rw [subordinatedResolvent_apply_of_lt_one hS hα0 hlt ht e]
    have hcongr : (∫ θ in Ioi (0 : ℝ),
          mainardiWrightDensity α θ • S (Real.toNNReal (t ^ α * θ)) e) =
        ∫ θ in Ioi (0 : ℝ),
          (Real.exp (-(lam * t ^ α) * θ) * mainardiWrightDensity α θ) • e := by
      refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
      have hs_nn : 0 ≤ t ^ α * θ := mul_nonneg (Real.rpow_nonneg ht α) (mem_Ioi.mp hθ).le
      rw [he _, Real.coe_toNNReal _ hs_nn, smul_smul,
        show -lam * (t ^ α * θ) = -(lam * t ^ α) * θ by ring, mul_comm]
    rw [hcongr, integral_smul_const,
      integral_exp_neg_mul_mainardiWrightDensity hα0 hlt
        (mul_nonneg hlam (Real.rpow_nonneg ht α)), neg_mul]

/-- Mittag-Leffler eigenvector formula $\mathcal{K}_\alpha(t) e = E_{\alpha, \alpha}(-\lambda
t^\alpha) e$ for $\alpha \in (0, 1]$, $\lambda \ge 0$, and $t \ge 0$. -/
theorem subordinatedKernel_eigenvector {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α lam t : ℝ} {e : X} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (he : ∀ s : ℝ≥0, S s e = Real.exp (-lam * (s : ℝ)) • e) (ht : 0 ≤ t) :
    subordinatedKernel S α t e = Real.mittagLeffler α α (-lam * t ^ α) • e := by
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [subordinatedKernel_one_eq S ht, he (Real.toNNReal t), Real.coe_toNNReal t ht,
      Real.rpow_one, Real.mittagLeffler_one_one]
  · rw [subordinatedKernel_apply_of_lt_one hS hα0 hlt ht e]
    have hcongr : (∫ θ in Ioi (0 : ℝ),
          (θ * mainardiWrightDensity α θ) • S (Real.toNNReal (t ^ α * θ)) e) =
        ∫ θ in Ioi (0 : ℝ),
          (θ * Real.exp (-(lam * t ^ α) * θ) * mainardiWrightDensity α θ) • e := by
      refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
      have hs_nn : 0 ≤ t ^ α * θ := mul_nonneg (Real.rpow_nonneg ht α) (mem_Ioi.mp hθ).le
      rw [he _, Real.coe_toNNReal _ hs_nn, smul_smul,
        show -lam * (t ^ α * θ) = -(lam * t ^ α) * θ by ring]
      congr 1; ring
    rw [hcongr, integral_smul_const, smul_smul,
      alpha_mul_integral_id_mul_exp_neg_mul_mainardiWrightDensity hα0 hlt
        (mul_nonneg hlam (Real.rpow_nonneg ht α)), neg_mul]

/-- Mittag-Leffler eigenvector formula $\mathcal{P}_\alpha(t) e = t^{\alpha - 1}
E_{\alpha, \alpha}(-\lambda t^\alpha) e$ for $\alpha \in (0, 1]$, $\lambda \ge 0$, and $t > 0$. -/
theorem rlPropagator_eigenvector {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α lam t : ℝ} {e : X} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (he : ∀ s : ℝ≥0, S s e = Real.exp (-lam * (s : ℝ)) • e) (ht : 0 < t) :
    rlPropagator S α t e = (t ^ (α - 1) * Real.mittagLeffler α α (-lam * t ^ α)) • e := by
  rw [rlPropagator_of_pos S hα0 hα1 ht, smul_apply,
    subordinatedKernel_eigenvector hS hα0 hα1 hlam he ht.le, smul_smul]
end BanachDefs

section HilbertAdjointProps
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma inner_integral_smul_eq {w : ℝ → ℝ} {f : ℝ → H}
    (hf : IntegrableOn (fun θ ↦ w θ • f θ) (Ioi 0)) (x : H) :
    ⟪x, ∫ θ in Ioi (0 : ℝ), w θ • f θ⟫ = ∫ θ in Ioi (0 : ℝ), w θ * ⟪x, f θ⟫ := by
  have hx := (InnerProductSpace.toDual ℝ H x).integral_comp_comm hf
  rw [← InnerProductSpace.toDual_apply_apply]
  exact hx.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    simp [InnerProductSpace.toDual_apply_apply])

/-- Hilbert-space adjoint compatibility $(\mathcal{S}_\alpha^S(t))^* =
\mathcal{S}_\alpha^{S^\dagger}(t)$ for all $\alpha, t \in \mathbb{R}$. -/
@[simp] theorem adjoint_subordinatedResolvent (S : StronglyContinuousSemigroup H) (α t : ℝ) :
    ContinuousLinearMap.adjoint (subordinatedResolvent S α t) =
      subordinatedResolvent S.hilbertAdjoint α t := by
  classical
  ext x; refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, subordinatedResolvent_def S,
    subordinatedResolvent_def S.hilbertAdjoint, isUniformlyBounded_hilbertAdjoint_iff]
  split_ifs with h1 hS h2
  · rw [inner_integral_smul_eq
        (integrableOn_mainardiWrightDensity_smul_orbit hS h1.1 h1.2.1 t y) x,
      real_inner_comm y _, inner_integral_smul_eq
        (integrableOn_mainardiWrightDensity_smul_orbit hS.hilbertAdjoint h1.1 h1.2.1 t x) y]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [real_inner_comm _ y, S.inner_hilbertAdjoint_left]
  · simp
  · rw [S.hilbertAdjoint_apply, ContinuousLinearMap.adjoint_inner_left]
  · simp

/-- Hilbert-space adjoint compatibility $(\mathcal{K}_\alpha^S(t))^* =
\mathcal{K}_\alpha^{S^\dagger}(t)$ for all $\alpha, t \in \mathbb{R}$. -/
@[simp] theorem adjoint_subordinatedKernel (S : StronglyContinuousSemigroup H) (α t : ℝ) :
    ContinuousLinearMap.adjoint (subordinatedKernel S α t) =
      subordinatedKernel S.hilbertAdjoint α t := by
  classical
  ext x; refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, subordinatedKernel_def S,
    subordinatedKernel_def S.hilbertAdjoint, isUniformlyBounded_hilbertAdjoint_iff]
  split_ifs with h1 hS h2
  · rw [inner_smul_right, inner_smul_left, RCLike.conj_to_real,
      inner_integral_smul_eq
        (integrableOn_id_mul_mainardiWrightDensity_smul_orbit hS h1.1 h1.2.1 t y) x,
      real_inner_comm y _, inner_integral_smul_eq
        (integrableOn_id_mul_mainardiWrightDensity_smul_orbit hS.hilbertAdjoint h1.1 h1.2.1 t x) y]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [real_inner_comm _ y, S.inner_hilbertAdjoint_left]
  · simp
  · rw [S.hilbertAdjoint_apply, ContinuousLinearMap.adjoint_inner_left]
  · simp

/-- Hilbert-space adjoint compatibility $(\mathcal{P}_\alpha^S(t))^* =
\mathcal{P}_\alpha^{S^\dagger}(t)$ for all $\alpha, t \in \mathbb{R}$. -/
@[simp] theorem adjoint_rlPropagator (S : StronglyContinuousSemigroup H) (α t : ℝ) :
    ContinuousLinearMap.adjoint (rlPropagator S α t) =
      rlPropagator S.hilbertAdjoint α t := by
  classical
  rw [rlPropagator_def S, rlPropagator_def S.hilbertAdjoint]
  split_ifs
  · rw [map_smulₛₗ, RCLike.conj_to_real, adjoint_subordinatedKernel S]
  · exact ContinuousLinearMap.adjoint_id
  · exact ContinuousLinearMap.adjoint.map_zero
end HilbertAdjointProps

/-! ### 3. Riemann–Liouville Integral and Retrograde Fractional Derivative Identities -/

section RiemannLiouvilleIdentities
private lemma integrableOn_rpow_Ioo_zero {α t : ℝ} (hα0 : 0 < α) (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Ioo 0 t) := by
  have h0 : IntervalIntegrable (fun s : ℝ ↦ s ^ (α - 1)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp h0
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma integrableOn_rlPropagator_Ioo {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 ≤ t) (x : X) :
    IntegrableOn (fun s : ℝ ↦ rlPropagator S α s x) (Ioo 0 t) := by
  obtain ⟨M, hM⟩ := hS
  have hm : AEStronglyMeasurable (fun s : ℝ ↦ rlPropagator S α s x) (volume.restrict (Ioo 0 t)) :=
    ((continuousOn_rlPropagator_apply ⟨M, hM⟩ hα0 hα1 x).mono
      Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo
  refine ((integrableOn_rpow_Ioo_zero hα0 ht).const_mul (M / Real.Gamma α * ‖x‖)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  calc ‖rlPropagator S α s x‖
      ≤ ‖rlPropagator S α s‖ * ‖x‖ := (rlPropagator S α s).le_opNorm x
    _ ≤ (M / Real.Gamma α * s ^ (α - 1)) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (norm_rlPropagator_le hM hα0 hα1 hs.1) (norm_nonneg x)
    _ = M / Real.Gamma α * ‖x‖ * s ^ (α - 1) := by ring

/-- Left-sided Riemann–Liouville integrability of order $1 - \alpha$ for $s \mapsto
\mathcal{P}_\alpha(s) x$ anchored at $0$ when $\alpha \in (0, 1)$ and `IsUniformlyBounded S`. -/
theorem riemannLiouvilleIntegrable_rlPropagator_apply {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) (x : X) :
    MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 (fun s ↦ rlPropagator S α s x) t := by
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
  obtain ⟨M, hM⟩ := hS
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hm : AEStronglyMeasurable
      (fun s : ℝ ↦ ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • rlPropagator S α s x)
      (volume.restrict (Ioo 0 t)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact ((ContinuousOn.rpow_const ((continuousOn_const (s := Ioo 0 t)).sub continuousOn_id)
      fun s hs ↦ Or.inl (sub_ne_zero.mpr hs.2.ne')).div_const _).smul
      ((continuousOn_rlPropagator_apply ⟨M, hM⟩ hα0 hα1.le x).mono Ioo_subset_Ioi_self)
  have hbeta : IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) * s ^ (α - 1)) (Ioo 0 t) := by
    simpa only [MeasureTheory.riemannLiouvilleIntegrable_iff, sub_zero, smul_eq_mul] using
      MeasureTheory.riemannLiouvilleIntegrable_sub_rpow h1α (by linarith : -1 < α - 1) 0 t
  refine (hbeta.const_mul (M / Real.Gamma α * ‖x‖)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hts : 0 < t - s := sub_pos.mpr hs.2
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_pos_of_pos hts _).le hG1α.le)]
  calc (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * ‖rlPropagator S α s x‖
      ≤ (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * ((M / Real.Gamma α * s ^ (α - 1)) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (((rlPropagator S α s).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (norm_rlPropagator_le hM hα0 hα1.le hs.1) (norm_nonneg x)))
          (div_nonneg (Real.rpow_pos_of_pos hts _).le hG1α.le)
    _ = M / Real.Gamma α * ‖x‖ *
          (((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) * s ^ (α - 1)) := by ring

private lemma integrableOn_div_mul_stableSubDensity {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) :
    IntegrableOn (fun u : ℝ ↦ t / (α * u) * stableSubDensity (2 * α) u t) (Ioi 0) := by
  have ht_neg : 0 < t ^ (-α) := Real.rpow_pos_of_pos ht (-α)
  have h1 := (integrableOn_Ioi_comp_mul_left_iff (mainardiWrightDensity α) 0 ht_neg).mpr
    (by simpa only [mul_zero] using integrableOn_mainardiWrightDensity hα0 hα1)
  refine IntegrableOn.congr_fun (h1.const_mul (t ^ (-α))) (fun u hu ↦ ?_) measurableSet_Ioi
  have hu_pos : 0 < u := mem_Ioi.mp hu
  rw [stableSubDensity_eq_mainardiWrightDensity hα0 hα1 hu_pos ht]
  have ht_pow : t * t ^ (-1 - α) = t ^ (-α) := by
    calc t * t ^ (-1 - α) = t ^ (1 : ℝ) * t ^ (-1 - α) := by rw [Real.rpow_one]
      _ = t ^ (-α) := by rw [← Real.rpow_add ht]; congr 1; ring
  calc t ^ (-α) * mainardiWrightDensity α (t ^ (-α) * u)
      = ((t * t ^ (-1 - α)) * ((α * u) / (α * u))) * mainardiWrightDensity α (t ^ (-α) * u) := by
        rw [ht_pow, div_self (mul_pos hα0 hu_pos).ne', mul_one]
    _ = t / (α * u) * (t ^ (-1 - α) * α * u * mainardiWrightDensity α (t ^ (-α) * u)) := by
        field_simp [hα0.ne', hu_pos.ne']

/-- Fractional integral identity $(I_{0^+}^{1 - \alpha} (\mathcal{P}_\alpha(\cdot) x))(t) =
\mathcal{S}_\alpha(t) x$ for $\alpha \in (0, 1)$ and $t > 0$ when `IsUniformlyBounded S`. -/
theorem riemannLiouvilleIntegral_rlPropagator_apply {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (x : X) :
    MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ rlPropagator S α s x) t =
      subordinatedResolvent S α t x := by
  obtain ⟨M, hM⟩ := hS
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  let μ₁ : Measure ℝ := volume.restrict (Ioo 0 t)
  let μ₂ : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℝ × ℝ → X := fun p ↦
    (((t - p.1) ^ (1 - α - 1) / Real.Gamma (1 - α)) * stableSubDensity (2 * α) p.2 p.1) •
      S (Real.toNNReal p.2) x
  have hK_meas : AEStronglyMeasurable K (μ₁.prod μ₂) := by
    have hm_sc : Measurable fun p : ℝ × ℝ ↦
        ((t - p.1) ^ (1 - α - 1) / Real.Gamma (1 - α)) * stableSubDensity (2 * α) p.2 p.1 :=
      (((measurable_const.sub measurable_fst).pow_const _).div_const _).mul
        ((measurable_uncurry_stableSubDensity (by linarith) (by linarith)).comp measurable_swap)
    have hm_vec : StronglyMeasurable fun p : ℝ × ℝ ↦ S (Real.toNNReal p.2) x := by
      simpa only [Function.comp_def, S.realOperator_def] using
        ((S.continuous_realOperator_apply x).comp continuous_snd).stronglyMeasurable
    exact hm_sc.aestronglyMeasurable.smul hm_vec.aestronglyMeasurable
  have hK_int : Integrable K (μ₁.prod μ₂) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hrl : IntegrableOn
          (fun s : ℝ ↦ ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) *
            stableSubDensity (2 * α) u s) (Ioo 0 t) := by
        simpa only [MeasureTheory.riemannLiouvilleIntegrable_iff, smul_eq_mul] using
          (riemannLiouvilleIntegrable_stableSubDensity (u := u) (t := t) hα1)
      exact hrl.smul_const (S (Real.toNNReal u) x)
    · refine ((integrableOn_div_mul_stableSubDensity hα0 hα1 ht).const_mul (M * ‖x‖)).mono'
        hK_meas.prod_swap.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := mem_Ioi.mp hu
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq : (∫ s, ‖K (s, u)‖ ∂μ₁) =
          MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
            (fun s ↦ stableSubDensity (2 * α) u s) t * ‖S (Real.toNNReal u) x‖ := by
        rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hts : 0 < t - s := sub_pos.mpr hs.2
        dsimp only [K]
        rw [norm_smul, smul_eq_mul, Real.norm_of_nonneg
          (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hts _).le hG1α.le)
            (stableSubDensity_nonneg _ _ _))]
      rw [heq, riemannLiouvilleIntegral_stableSubDensity hα0 hα1 hu_pos ht]
      calc t / (α * u) * stableSubDensity (2 * α) u t * ‖S (Real.toNNReal u) x‖
          ≤ t / (α * u) * stableSubDensity (2 * α) u t * (M * ‖x‖) :=
            mul_le_mul_of_nonneg_left
              (((S _).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg x)))
              (mul_nonneg (div_nonneg ht.le (mul_pos hα0 hu_pos).le)
                (stableSubDensity_nonneg _ _ _))
        _ = M * ‖x‖ * (t / (α * u) * stableSubDensity (2 * α) u t) := mul_comm _ _
  have hlhs :
      MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ rlPropagator S α s x) t =
        ∫ s, ∫ u, K (s, u) ∂μ₂ ∂μ₁ := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [rlPropagator_apply_eq_integral_stableSubDensity ⟨M, hM⟩ hα0 hα1 hs.1 x, ← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp only [K]; rw [smul_smul]
  have hrhs : (∫ u, ∫ s, K (s, u) ∂μ₁ ∂μ₂) = subordinatedResolvent S α t x := by
    rw [subordinatedResolvent_apply_eq_integral_stableSubDensity ⟨M, hM⟩ hα0 hα1 ht x]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hpull : (∫ s, K (s, u) ∂μ₁) =
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ stableSubDensity (2 * α) u s) t •
          S (Real.toNNReal u) x := by
      rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_smul_const]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ rfl
    rw [hpull, riemannLiouvilleIntegral_stableSubDensity hα0 hα1 (mem_Ioi.mp hu) ht]
  rw [hlhs, integral_integral_swap (f := fun s u ↦ K (s, u)) hK_int, hrhs]

/-- Initial trace $\lim_{t \to 0^+} (I_{0^+}^{1 - \alpha} (\mathcal{P}_\alpha(\cdot) x))(t) = x$
for $\alpha \in (0, 1)$ under `IsUniformlyBounded S`. -/
theorem tendsto_riemannLiouvilleIntegral_rlPropagator_zero {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : X) :
    Tendsto (fun t : ℝ ↦
      MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ rlPropagator S α s x) t)
      (𝓝[>] 0) (𝓝 x) := by
  have hcont := (continuousOn_subordinatedResolvent_apply hS hα0 hα1.le x 0 (mem_Ici.mpr le_rfl)
    ).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  dsimp only at hcont
  rw [subordinatedResolvent_zero hS hα0 hα1.le, ContinuousLinearMap.id_apply] at hcont
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (riemannLiouvilleIntegral_rlPropagator_apply hS hα0 hα1 (mem_Ioi.mp ht) x).symm

/-- Complementary fractional integral identity
$(I_{0^+}^\alpha (\mathcal{S}_\alpha(\cdot) x))(t) = \int_{(0, t)} \mathcal{P}_\alpha(s) x\,
\mathrm{d}s$ for $\alpha \in (0, 1)$ and $t > 0$ under `IsUniformlyBounded S`. -/
theorem riemannLiouvilleIntegral_subordinatedResolvent_apply {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (x : X) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ subordinatedResolvent S α s x) t =
      ∫ s in Ioo 0 t, rlPropagator S α s x := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let Tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hTri : MeasurableSet Tri := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K : ℝ × ℝ → X := Tri.indicator fun p ↦
    (((t - p.1) ^ (α - 1) / Real.Gamma α) * ((p.1 - p.2) ^ (1 - α - 1) / Real.Gamma (1 - α))) •
      rlPropagator S α p.2 x
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ hTri
    have hm_sc : Measurable fun p : ℝ × ℝ ↦
        ((t - p.1) ^ (α - 1) / Real.Gamma α) * ((p.1 - p.2) ^ (1 - α - 1) / Real.Gamma (1 - α)) :=
      (((measurable_const.sub measurable_fst).pow_const _).div_const _).mul
        (((measurable_fst.sub measurable_snd).pow_const _).div_const _)
    have hm_vec : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ rlPropagator S α p.2 x) (μ.prod μ) := by
      have hc : ContinuousOn (fun p : ℝ × ℝ ↦ rlPropagator S α p.2 x) (Ioo 0 t ×ˢ Ioo 0 t) :=
        (continuousOn_rlPropagator_apply hS hα0 hα1.le x).comp continuousOn_snd
          fun _ hp ↦ hp.2.1
      simpa only [μ, Measure.prod_restrict] using
        hc.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    exact hm_sc.aestronglyMeasurable.smul hm_vec
  have hbeta_one : ∀ s ∈ Ioo 0 t,
      (∫ r in Ioo s t,
        ((t - r) ^ (α - 1) / Real.Gamma α) * ((r - s) ^ (1 - α - 1) / Real.Gamma (1 - α))) = 1 := by
    intro s hs
    have hpull : (∫ r in Ioo s t,
          ((t - r) ^ (α - 1) / Real.Gamma α) * ((r - s) ^ (1 - α - 1) / Real.Gamma (1 - α))) =
        (Real.Gamma (1 - α))⁻¹ *
          MeasureTheory.riemannLiouvilleIntegral α s (fun r ↦ (r - s) ^ (1 - α - 1)) t := by
      rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul]; ring
    rw [hpull, MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα0 (by linarith) hs.2,
      show 1 - α - 1 + 1 = 1 - α by ring, show α + (1 - α - 1) + 1 = 1 by ring,
      show α + (1 - α - 1) = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
      inv_mul_cancel₀ hG1α.ne']
  have hbeta_int : ∀ s ∈ Ioo 0 t, IntegrableOn
      (fun r : ℝ ↦ ((t - r) ^ (α - 1) / Real.Gamma α) *
        ((r - s) ^ (1 - α - 1) / Real.Gamma (1 - α))) (Ioo s t) := fun s _ ↦ by
    have h0 : IntegrableOn (fun r : ℝ ↦ ((t - r) ^ (α - 1) / Real.Gamma α) * (r - s) ^ (1 - α - 1))
        (Ioo s t) := by
      simpa only [MeasureTheory.riemannLiouvilleIntegrable_iff, smul_eq_mul] using
        MeasureTheory.riemannLiouvilleIntegrable_sub_rpow hα0 (by linarith : -1 < 1 - α - 1) s t
    exact IntegrableOn.congr_fun (h0.mul_const (Real.Gamma (1 - α))⁻¹)
      (fun _ _ ↦ by ring) measurableSet_Ioo
  have hK_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hind : Integrable ((Ioo s t).indicator fun r ↦
          (((t - r) ^ (α - 1) / Real.Gamma α) * ((r - s) ^ (1 - α - 1) / Real.Gamma (1 - α))) •
            rlPropagator S α s x) μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)]
        exact (hbeta_int s hs).smul_const _
      refine hind.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      by_cases hsr : s < r
      · simp [K, Tri, hsr, indicator_of_mem (show r ∈ Ioo s t from ⟨hsr, hr.2⟩)]
      · simp [K, Tri, hsr, show r ∉ Ioo s t from fun h ↦ hsr h.1]
    · refine (integrableOn_rlPropagator_Ioo hS hα0 hα1.le ht.le x).norm.mono'
        hK_meas.prod_swap.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq : (∫ r, ‖K (r, s)‖ ∂μ) = ‖rlPropagator S α s x‖ := by
        have hcongr : (∫ r, ‖K (r, s)‖ ∂μ) = ∫ r, (Ioo s t).indicator
            (fun r ↦ (((t - r) ^ (α - 1) / Real.Gamma α) *
              ((r - s) ^ (1 - α - 1) / Real.Gamma (1 - α))) * ‖rlPropagator S α s x‖) r ∂μ := by
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
          by_cases hsr : s < r
          · have htr : 0 < t - r := sub_pos.mpr hr.2
            have hrs : 0 < r - s := sub_pos.mpr hsr
            simp [K, Tri, hsr, indicator_of_mem (show r ∈ Ioo s t from ⟨hsr, hr.2⟩), norm_smul,
              abs_of_pos (Real.rpow_pos_of_pos htr _), abs_of_pos (Real.rpow_pos_of_pos hrs _),
              abs_of_pos hGα, abs_of_pos hG1α]
          · simp [K, Tri, hsr, show r ∉ Ioo s t from fun h ↦ hsr h.1]
        rw [hcongr, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le),
          integral_mul_const, hbeta_one s hs, one_mul]
      exact heq.le
  have hlhs :
      MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ subordinatedResolvent S α s x) t =
        ∫ r, ∫ s, K (r, s) ∂μ ∂μ := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [← riemannLiouvilleIntegral_rlPropagator_apply hS hα0 hα1 hr.1 x,
      MeasureTheory.riemannLiouvilleIntegral_def]
    have hslice : (∫ s, K (r, s) ∂μ) = ∫ s, (Ioo 0 r).indicator
        (fun s ↦ ((t - r) ^ (α - 1) / Real.Gamma α) •
          (((r - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • rlPropagator S α s x)) s ∂μ :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        by_cases hsr : s < r
        · simp [K, Tri, hsr, indicator_of_mem (show s ∈ Ioo 0 r from ⟨hs.1, hsr⟩), smul_smul]
        · simp [K, Tri, hsr, show s ∉ Ioo 0 r from fun h ↦ hsr h.2]
    rw [hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hr.2.le), integral_smul]
  have hrhs : (∫ s, ∫ r, K (r, s) ∂μ ∂μ) = ∫ s in Ioo 0 t, rlPropagator S α s x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hslice : (∫ r, K (r, s) ∂μ) = ∫ r, (Ioo s t).indicator
        (fun r ↦ (((t - r) ^ (α - 1) / Real.Gamma α) *
          ((r - s) ^ (1 - α - 1) / Real.Gamma (1 - α))) • rlPropagator S α s x) r ∂μ :=
      setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
        by_cases hsr : s < r
        · simp [K, Tri, hsr, indicator_of_mem (show r ∈ Ioo s t from ⟨hsr, hr.2⟩)]
        · simp [K, Tri, hsr, show r ∉ Ioo s t from fun h ↦ hsr h.1]
    rw [hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le),
      integral_smul_const, hbeta_one s hs, one_smul]
  rw [hlhs, integral_integral_swap (f := fun r s ↦ K (r, s)) hK_int, hrhs]

/-- Left-sided Riemann–Liouville fractional derivative identity
$(D_{0^+}^{1 - \alpha} (\mathcal{S}_\alpha(\cdot) x))(t) = \mathcal{P}_\alpha(t) x$ for
$\alpha \in (0, 1]$ and $t > 0$ under `IsUniformlyBounded S`. -/
theorem riemannLiouvilleDeriv_subordinatedResolvent_apply {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) (x : X) :
    MeasureTheory.riemannLiouvilleDeriv (1 - α) 0 (fun s ↦ subordinatedResolvent S α s x) t =
      rlPropagator S α t x := by
  rw [MeasureTheory.riemannLiouvilleDeriv_def, show 1 - (1 - α) = α by ring]
  have hev : MeasureTheory.riemannLiouvilleIntegral α 0
        (fun s ↦ subordinatedResolvent S α s x) =ᶠ[𝓝 t]
      fun y ↦ ∫ s in (0 : ℝ)..y, rlPropagator S α s x := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    have hy_pos : 0 < y := mem_Ioi.mp hy
    rw [intervalIntegral.integral_of_le hy_pos.le, integral_Ioc_eq_integral_Ioo]
    rcases hα1.eq_or_lt with rfl | hlt
    · rw [MeasureTheory.riemannLiouvilleIntegral_one]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [subordinatedResolvent_one_eq S hs.1.le, rlPropagator_one_eq S hs.1.le]
    · exact riemannLiouvilleIntegral_subordinatedResolvent_apply hS hα0 hlt hy_pos x
  have hint : IntervalIntegrable (fun s : ℝ ↦ rlPropagator S α s x) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume) ht.le).mpr
      (integrableOn_rlPropagator_Ioo hS hα0 hα1 ht.le x)
  have hmeas_at : StronglyMeasurableAtFilter (fun s : ℝ ↦ rlPropagator S α s x) (𝓝 t) :=
    ⟨Ioi 0, Ioi_mem_nhds ht,
      (continuousOn_rlPropagator_apply hS hα0 hα1 x).aestronglyMeasurable measurableSet_Ioi⟩
  have hcont_at : ContinuousAt (fun s : ℝ ↦ rlPropagator S α s x) t :=
    (continuousOn_rlPropagator_apply hS hα0 hα1 x).continuousAt (Ioi_mem_nhds ht)
  exact ((intervalIntegral.integral_hasDerivAt_right hint hmeas_at hcont_at
    ).congr_of_eventuallyEq hev).deriv

/-- Order-$(1, 1 - \alpha)$ left-sided Riemann–Liouville fractional derivative identity
$(D_{0^+}^{1, 1 - \alpha} (\mathcal{S}_\alpha(\cdot) x))(t) = \mathcal{P}_\alpha(t) x$ for
$\alpha \in (0, 1]$ and $t > 0$ under `IsUniformlyBounded S`. -/
theorem riemannLiouvilleDerivOrder_subordinatedResolvent_apply {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) (x : X) :
    MeasureTheory.riemannLiouvilleDerivOrder 1 (1 - α) 0
        (fun s ↦ subordinatedResolvent S α s x) t =
      rlPropagator S α t x := by
  rw [MeasureTheory.riemannLiouvilleDerivOrder_one,
    riemannLiouvilleDeriv_subordinatedResolvent_apply hS hα0 hα1 ht x]

/-- Retrograde right-sided Riemann–Liouville fractional derivative identity
$(D_{T^-}^{1, 1 - \alpha} (\tau \mapsto \mathcal{S}_\alpha(T - \tau) x))(t) =
\mathcal{P}_\alpha(T - t) x$ for $\alpha \in (0, 1]$ and $t \in (0, T)$ under
`IsUniformlyBounded S`. -/
theorem riemannLiouvilleDerivRightOrder_subordinatedResolvent_sub_apply
    {S : StronglyContinuousSemigroup X} (hS : IsUniformlyBounded S) {α T t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : t ∈ Ioo 0 T) (x : X) :
    MeasureTheory.riemannLiouvilleDerivRightOrder 1 (1 - α) T
        (fun τ ↦ subordinatedResolvent S α (T - τ) x) t =
      rlPropagator S α (T - t) x := by
  rw [MeasureTheory.riemannLiouvilleDerivRightOrder_eq_left_comp_sub 1 (1 - α) 0 T _ t, zero_add]
  have hfun : (fun s : ℝ ↦ subordinatedResolvent S α (T - (T - s)) x) =
      fun s ↦ subordinatedResolvent S α s x := funext fun s ↦ by rw [sub_sub_cancel]
  rw [hfun, riemannLiouvilleDerivOrder_subordinatedResolvent_apply hS hα0 hα1
    (sub_pos.mpr ht.2) x]

end RiemannLiouvilleIdentities
end StronglyContinuousSemigroup
end PaperLib.Semigroups
