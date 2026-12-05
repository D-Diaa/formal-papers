module

public import PaperLib.Dynamics.NonautonomousDichotomy.TwoSidedNonuniform

/-!
# Nonuniform Lyapunov Transformations and Kinematic Similarity

This module develops nonuniform $(\mu, \varepsilon)$-Lyapunov transformations and kinematic
similarity for linear evolution families and nonautonomous linear differential equations
$y' = A(t) y$ on real normed and Banach spaces. We prove the three-way equivalence between ODE
solution conjugation, propagator intertwining, and the operator Lyapunov differential equation
$S'(t) = A(t) S(t) - S(t) B(t)$ without continuity assumptions on the generators, establish
shift invariance and quantitative transfer of $(\mathrm{N}\mu, \varepsilon)$-bounded growth and
two-sided nonuniform $\mu$-dichotomies under $3\varepsilon < \min\{-(\alpha + \theta),
\beta - \nu\}$ (including $P \equiv \mathrm{Id}$ and $P \equiv 0$), deduce spectral invariance
under uniform kinematic similarity, and provide `[Nontrivial]` witnesses.

## Main declarations

- `Dynamics.IsLyapunovTransformWith`, `Dynamics.IsLyapunovTransform`,
  `Dynamics.IsUniformLyapunovTransform`, `Dynamics.IsKinematicallySimilarWith`,
  `Dynamics.IsKinematicallySimilar`, `Dynamics.IsUniformlyKinematicallySimilar`:
  nonuniform $(\mu, \varepsilon)$-Lyapunov transformations and kinematic similarity APIs.
- `Dynamics.IsEvolTrajectory`, `Dynamics.intertwines_iff_maps_trajectories`,
  `Dynamics.IsLinearODEEvol.hasDerivAt_snd_of_invertible`,
  `Dynamics.IsLinearODEEvol.isEvolTrajectory_iff_hasDerivAt`,
  `Dynamics.kinematicSimilarity_ode_tfae`: trajectory characterization, second-variable propagator
  differentiation without generator continuity, and the three-way ODE / propagator / Lyapunov
  equation equivalence.
- `Dynamics.IsKinematicallySimilarWith.shifted`, `Dynamics.isKinematicallySimilar_shifted_iff`,
  `Dynamics.HasNonuniformMuGrowthWith.of_isKinematicallySimilarWith`,
  `Dynamics.HasNonuniformMuGrowth.of_isKinematicallySimilar`,
  `Dynamics.hasUniformMuGrowth_iff_of_isUniformlyKinematicallySimilar`: spectral-shift invariance
  and quantitative bounded-growth transfer.
- `Dynamics.conjProj`, `Dynamics.HasTwoSidedMuDichotomyWith.of_isKinematicallySimilarWith`,
  `Dynamics.HasTwoSidedMuDichotomyWith.of_three_mul_lt`,
  `Dynamics.hasTwoSidedMuDichotomyWith_id_of_isKinematicallySimilarWith`,
  `Dynamics.hasTwoSidedMuDichotomyWith_zero_of_isKinematicallySimilarWith`: conjugated projections
  and quantitative two-sided dichotomy transfer.
- `Dynamics.HasTwoSidedMuDichotomy.iff_of_isUniformlyKinematicallySimilar`,
  `Dynamics.HasUniformTwoSidedMuDichotomy.iff_of_isUniformlyKinematicallySimilar`,
  `Dynamics.HasSlowTwoSidedMuDichotomy.iff_of_isUniformlyKinematicallySimilar`,
  `Dynamics.twoSidedNonuniformResolvent_eq_of_isUniformlyKinematicallySimilar`,
  `Dynamics.twoSidedNonuniformSpectrum_eq_of_isUniformlyKinematicallySimilar`,
  `Dynamics.twoSidedUniformResolvent_eq_of_isUniformlyKinematicallySimilar`,
  `Dynamics.twoSidedUniformSpectrum_eq_of_isUniformlyKinematicallySimilar`,
  `Dynamics.slowNonuniformSpectrum_eq_of_isUniformlyKinematicallySimilar`: dichotomy and spectrum
  invariances under uniform kinematic similarity.
- `Dynamics.expScaleEquiv`, `Dynamics.isKinematicallySimilarWith_expContractionEvol_shifted`,
  `Dynamics.not_isUniformlyKinematicallySimilar_expContractionEvol_id`: positive and `[Nontrivial]`
  negative witnesses.
-/

@[expose] public section
open Filter Function Set
open scoped Topology
namespace Dynamics

/-! ### 1. Nonuniform Lyapunov transformations and kinematic similarity -/

section LyapunovAndKinematicSimilarity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family $S : \mathbb{R} \to E \simeq_L E$ is a $(\mu, \varepsilon)$-Lyapunov transformation
with constant $M$ if $0 \le \varepsilon$, $0 < M$, and both $\|S(t)\|$ and $\|S(t)^{-1}\|$ are
bounded by $M \mu(t)^{\mathrm{sign}(t)\,\varepsilon}$ for all $t \in \mathbb{R}$. -/
def IsLyapunovTransformWith (S : ℝ → E ≃L[ℝ] E) (μ : ℝ → ℝ) (ε M : ℝ) : Prop :=
  0 ≤ ε ∧ 0 < M ∧ (∀ t : ℝ, ‖(S t : E →L[ℝ] E)‖ ≤ M * growthWeight μ ε t) ∧
    (∀ t : ℝ, ‖((S t).symm : E →L[ℝ] E)‖ ≤ M * growthWeight μ ε t)

lemma isLyapunovTransformWith_def (S : ℝ → E ≃L[ℝ] E) (μ : ℝ → ℝ) (ε M : ℝ) :
    IsLyapunovTransformWith S μ ε M = (0 ≤ ε ∧ 0 < M ∧
      (∀ t : ℝ, ‖(S t : E →L[ℝ] E)‖ ≤ M * growthWeight μ ε t) ∧
      (∀ t : ℝ, ‖((S t).symm : E →L[ℝ] E)‖ ≤ M * growthWeight μ ε t)) := rfl

lemma isLyapunovTransformWith_iff {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ} {ε M : ℝ} :
    IsLyapunovTransformWith S μ ε M ↔ 0 ≤ ε ∧ 0 < M ∧
      (∀ t : ℝ, ‖(S t : E →L[ℝ] E)‖ ≤ M * growthWeight μ ε t) ∧
      (∀ t : ℝ, ‖((S t).symm : E →L[ℝ] E)‖ ≤ M * growthWeight μ ε t) := Iff.rfl

lemma IsLyapunovTransformWith.eps_nonneg {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ} {ε M : ℝ}
    (h : IsLyapunovTransformWith S μ ε M) : 0 ≤ ε := h.1

lemma IsLyapunovTransformWith.pos {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ} {ε M : ℝ}
    (h : IsLyapunovTransformWith S μ ε M) : 0 < M := h.2.1

lemma IsLyapunovTransformWith.norm_le {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ} {ε M : ℝ}
    (h : IsLyapunovTransformWith S μ ε M) (t : ℝ) :
    ‖(S t : E →L[ℝ] E)‖ ≤ M * growthWeight μ ε t := h.2.2.1 t

lemma IsLyapunovTransformWith.norm_symm_le {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ} {ε M : ℝ}
    (h : IsLyapunovTransformWith S μ ε M) (t : ℝ) :
    ‖((S t).symm : E →L[ℝ] E)‖ ≤ M * growthWeight μ ε t := h.2.2.2 t

/-- The identity family is a $(\mu, \varepsilon)$-Lyapunov transformation with constant $M = 1$
for any two-sided growth rate $\mu$ and $\varepsilon \ge 0$. -/
theorem isLyapunovTransformWith_refl {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {ε : ℝ}
    (hε : 0 ≤ ε) : IsLyapunovTransformWith (fun _ ↦ ContinuousLinearEquiv.refl ℝ E) μ ε 1 := by
  have hid : ∀ t : ℝ, ‖(ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E)‖ ≤
      1 * growthWeight μ ε t := fun t ↦
    (one_mul (growthWeight μ ε t)).symm ▸
      ContinuousLinearMap.norm_id_le.trans (one_le_growthWeight hμ hε t)
  exact ⟨hε, zero_lt_one, hid, hid⟩

/-- Pointwise inversion preserves `IsLyapunovTransformWith` with the same $(\varepsilon, M)$. -/
theorem IsLyapunovTransformWith.symm {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ} {ε M : ℝ}
    (h : IsLyapunovTransformWith S μ ε M) : IsLyapunovTransformWith (fun t ↦ (S t).symm) μ ε M :=
  ⟨h.eps_nonneg, h.pos, h.norm_symm_le, h.norm_le⟩

/-- Pointwise composition `(S₂ t).trans (S₁ t)` adds exponents $\varepsilon_1 + \varepsilon_2$
and multiplies constants $M_1 M_2$. -/
theorem IsLyapunovTransformWith.trans {S₁ S₂ : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {ε₁ M₁ ε₂ M₂ : ℝ}
    (h₁ : IsLyapunovTransformWith S₁ μ ε₁ M₁) (h₂ : IsLyapunovTransformWith S₂ μ ε₂ M₂) :
    IsLyapunovTransformWith (fun t ↦ (S₂ t).trans (S₁ t)) μ (ε₁ + ε₂) (M₁ * M₂) := by
  refine ⟨add_nonneg h₁.eps_nonneg h₂.eps_nonneg, mul_pos h₁.pos h₂.pos, fun t ↦ ?_, fun t ↦ ?_⟩
  · calc ‖((S₂ t).trans (S₁ t) : E →L[ℝ] E)‖
        = ‖(S₁ t : E →L[ℝ] E).comp (S₂ t : E →L[ℝ] E)‖ := rfl
      _ ≤ ‖(S₁ t : E →L[ℝ] E)‖ * ‖(S₂ t : E →L[ℝ] E)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (M₁ * growthWeight μ ε₁ t) * (M₂ * growthWeight μ ε₂ t) := mul_le_mul (h₁.norm_le t)
          (h₂.norm_le t) (norm_nonneg _) (mul_nonneg h₁.pos.le (growthWeight_pos hμ ε₁ t).le)
      _ = (M₁ * M₂) * growthWeight μ (ε₁ + ε₂) t := by rw [growthWeight_add hμ]; ring
  · calc ‖(((S₂ t).trans (S₁ t)).symm : E →L[ℝ] E)‖
        = ‖((S₂ t).symm : E →L[ℝ] E).comp ((S₁ t).symm : E →L[ℝ] E)‖ := rfl
      _ ≤ ‖((S₂ t).symm : E →L[ℝ] E)‖ * ‖((S₁ t).symm : E →L[ℝ] E)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (M₂ * growthWeight μ ε₂ t) * (M₁ * growthWeight μ ε₁ t) := mul_le_mul (h₂.norm_symm_le t)
          (h₁.norm_symm_le t) (norm_nonneg _) (mul_nonneg h₂.pos.le (growthWeight_pos hμ ε₂ t).le)
      _ = (M₁ * M₂) * growthWeight μ (ε₁ + ε₂) t := by rw [growthWeight_add hμ]; ring

/-- Monotonicity of `IsLyapunovTransformWith` in $(\varepsilon, M)$ for any two-sided growth rate
$\mu$. -/
theorem IsLyapunovTransformWith.mono {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {ε ε' M M' : ℝ}
    (h : IsLyapunovTransformWith S μ ε M) (hε : ε ≤ ε') (hM : M ≤ M') :
    IsLyapunovTransformWith S μ ε' M' := by
  have hsc : ∀ t : ℝ, M * growthWeight μ ε t ≤ M' * growthWeight μ ε' t := fun t ↦
    mul_le_mul hM (growthWeight_mono hμ hε t) (growthWeight_pos hμ ε t).le (h.pos.le.trans hM)
  exact ⟨h.eps_nonneg.trans hε, h.pos.trans_le hM,
    fun t ↦ (h.norm_le t).trans (hsc t), fun t ↦ (h.norm_symm_le t).trans (hsc t)⟩

/-- A family $S : \mathbb{R} \to E \simeq_L E$ is a $(\mu, \varepsilon)$-Lyapunov transformation
if `IsLyapunovTransformWith S μ ε M` holds for some $M > 0$. -/
def IsLyapunovTransform (S : ℝ → E ≃L[ℝ] E) (μ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ M : ℝ, IsLyapunovTransformWith S μ ε M

lemma isLyapunovTransform_def (S : ℝ → E ≃L[ℝ] E) (μ : ℝ → ℝ) (ε : ℝ) :
    IsLyapunovTransform S μ ε = ∃ M : ℝ, IsLyapunovTransformWith S μ ε M := rfl

lemma isLyapunovTransform_iff {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ} {ε : ℝ} :
    IsLyapunovTransform S μ ε ↔ ∃ M : ℝ, IsLyapunovTransformWith S μ ε M := Iff.rfl

/-- A family $S : \mathbb{R} \to E \simeq_L E$ is a uniform Lyapunov transformation
($\varepsilon = 0$) with respect to $\mu$. -/
def IsUniformLyapunovTransform (S : ℝ → E ≃L[ℝ] E) (μ : ℝ → ℝ) : Prop :=
  IsLyapunovTransform S μ 0

lemma isUniformLyapunovTransform_def (S : ℝ → E ≃L[ℝ] E) (μ : ℝ → ℝ) :
    IsUniformLyapunovTransform S μ = IsLyapunovTransform S μ 0 := rfl

lemma isUniformLyapunovTransform_iff {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ} :
    IsUniformLyapunovTransform S μ ↔ ∃ M : ℝ, IsLyapunovTransformWith S μ 0 M := Iff.rfl

/-- `IsUniformLyapunovTransform S μ` characterizes uniform boundedness of $\|S(t)\|$ and
$\|S(t)^{-1}\|$ on $\mathbb{R}$, independent of $\mu$. -/
theorem isUniformLyapunovTransform_iff_bounded {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ} :
    IsUniformLyapunovTransform S μ ↔ ∃ M > 0, (∀ t : ℝ, ‖(S t : E →L[ℝ] E)‖ ≤ M) ∧
      (∀ t : ℝ, ‖((S t).symm : E →L[ℝ] E)‖ ≤ M) := by
  simp [isUniformLyapunovTransform_iff, isLyapunovTransformWith_iff, growthWeight_zero_exp]

/-- Quantitative $(\mu, \varepsilon)$-kinematic similarity of $\Phi$ and $\Psi$ via $S$ with
constant $M$. -/
def IsKinematicallySimilarWith (Φ Ψ : ℝ → ℝ → E →L[ℝ] E) (S : ℝ → E ≃L[ℝ] E)
    (μ : ℝ → ℝ) (ε M : ℝ) : Prop :=
  IsLyapunovTransformWith S μ ε M ∧
    ∀ t s : ℝ, (Φ t s).comp (S s : E →L[ℝ] E) = (S t : E →L[ℝ] E).comp (Ψ t s)

lemma isKinematicallySimilarWith_def (Φ Ψ : ℝ → ℝ → E →L[ℝ] E) (S : ℝ → E ≃L[ℝ] E)
    (μ : ℝ → ℝ) (ε M : ℝ) : IsKinematicallySimilarWith Φ Ψ S μ ε M =
      (IsLyapunovTransformWith S μ ε M ∧
        ∀ t s : ℝ, (Φ t s).comp (S s : E →L[ℝ] E) = (S t : E →L[ℝ] E).comp (Ψ t s)) := rfl

lemma isKinematicallySimilarWith_iff {Φ Ψ : ℝ → ℝ → E →L[ℝ] E}
    {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ} {ε M : ℝ} :
    IsKinematicallySimilarWith Φ Ψ S μ ε M ↔ IsLyapunovTransformWith S μ ε M ∧
      ∀ t s : ℝ, (Φ t s).comp (S s : E →L[ℝ] E) = (S t : E →L[ℝ] E).comp (Ψ t s) := Iff.rfl

lemma IsKinematicallySimilarWith.lyapunov {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {S : ℝ → E ≃L[ℝ] E}
    {μ : ℝ → ℝ} {ε M : ℝ} (h : IsKinematicallySimilarWith Φ Ψ S μ ε M) :
    IsLyapunovTransformWith S μ ε M := h.1

lemma IsKinematicallySimilarWith.intertwine {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {S : ℝ → E ≃L[ℝ] E}
    {μ : ℝ → ℝ} {ε M : ℝ} (h : IsKinematicallySimilarWith Φ Ψ S μ ε M) (t s : ℝ) :
    (Φ t s).comp (S s : E →L[ℝ] E) = (S t : E →L[ℝ] E).comp (Ψ t s) := h.2 t s

lemma IsKinematicallySimilarWith.intertwine_apply {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {S : ℝ → E ≃L[ℝ] E}
    {μ : ℝ → ℝ} {ε M : ℝ} (h : IsKinematicallySimilarWith Φ Ψ S μ ε M) (t s : ℝ) (x : E) :
    Φ t s (S s x) = S t (Ψ t s x) := DFunLike.congr_fun (h.intertwine t s) x

/-- Conjugation formula $\Psi(t, s) = S(t)^{-1} \circ \Phi(t, s) \circ S(s)$. -/
theorem IsKinematicallySimilarWith.psi_eq {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {S : ℝ → E ≃L[ℝ] E}
    {μ : ℝ → ℝ} {ε M : ℝ} (h : IsKinematicallySimilarWith Φ Ψ S μ ε M) (t s : ℝ) :
    Ψ t s = ((S t).symm : E →L[ℝ] E).comp ((Φ t s).comp (S s : E →L[ℝ] E)) := by
  ext x; simp [h.intertwine_apply t s x]

/-- Dual conjugation formula $\Phi(t, s) = S(t) \circ \Psi(t, s) \circ S(s)^{-1}$. -/
theorem IsKinematicallySimilarWith.phi_eq {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {S : ℝ → E ≃L[ℝ] E}
    {μ : ℝ → ℝ} {ε M : ℝ} (h : IsKinematicallySimilarWith Φ Ψ S μ ε M) (t s : ℝ) :
    Φ t s = (S t : E →L[ℝ] E).comp ((Ψ t s).comp ((S s).symm : E →L[ℝ] E)) := by
  ext x; simp [← h.intertwine_apply t s ((S s).symm x)]

/-- Reflexivity of `IsKinematicallySimilarWith` via the identity equivalence family. -/
theorem isKinematicallySimilarWith_refl (Φ : ℝ → ℝ → E →L[ℝ] E) {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsKinematicallySimilarWith Φ Φ (fun _ ↦ ContinuousLinearEquiv.refl ℝ E) μ ε 1 :=
  ⟨isLyapunovTransformWith_refl hμ hε, fun _ _ ↦ by ext x; simp⟩

/-- Symmetry of `IsKinematicallySimilarWith` via pointwise inversion `t ↦ (S t).symm`. -/
theorem IsKinematicallySimilarWith.symm {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {S : ℝ → E ≃L[ℝ] E}
    {μ : ℝ → ℝ} {ε M : ℝ} (h : IsKinematicallySimilarWith Φ Ψ S μ ε M) :
    IsKinematicallySimilarWith Ψ Φ (fun t ↦ (S t).symm) μ ε M :=
  ⟨h.lyapunov.symm, fun t s ↦ by ext x; simp [h.phi_eq t s]⟩

/-- Transitivity of `IsKinematicallySimilarWith` along `t ↦ (S₂ t).trans (S₁ t)`. -/
theorem IsKinematicallySimilarWith.trans {Φ Ψ Θ : ℝ → ℝ → E →L[ℝ] E} {S₁ S₂ : ℝ → E ≃L[ℝ] E}
    {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {ε₁ M₁ ε₂ M₂ : ℝ}
    (h₁ : IsKinematicallySimilarWith Φ Ψ S₁ μ ε₁ M₁)
    (h₂ : IsKinematicallySimilarWith Ψ Θ S₂ μ ε₂ M₂) :
    IsKinematicallySimilarWith Φ Θ (fun t ↦ (S₂ t).trans (S₁ t)) μ (ε₁ + ε₂) (M₁ * M₂) :=
  ⟨h₁.lyapunov.trans hμ h₂.lyapunov, fun t s ↦ by
    ext x; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply, h₁.intertwine_apply, h₂.intertwine_apply]⟩

/-- Monotonicity of `IsKinematicallySimilarWith` in $(\varepsilon, M)$ for any two-sided growth
rate $\mu$. -/
theorem IsKinematicallySimilarWith.mono {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {S : ℝ → E ≃L[ℝ] E}
    {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {ε ε' M M' : ℝ}
    (h : IsKinematicallySimilarWith Φ Ψ S μ ε M) (hε : ε ≤ ε') (hM : M ≤ M') :
    IsKinematicallySimilarWith Φ Ψ S μ ε' M' := ⟨h.lyapunov.mono hμ hε hM, h.2⟩

/-- Nonuniform $(\mu, \varepsilon)$-kinematic similarity of operator families $\Phi$ and $\Psi$. -/
def IsKinematicallySimilar (Φ Ψ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ (S : ℝ → E ≃L[ℝ] E) (M : ℝ), IsKinematicallySimilarWith Φ Ψ S μ ε M

lemma isKinematicallySimilar_def (Φ Ψ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (ε : ℝ) :
    IsKinematicallySimilar Φ Ψ μ ε =
      ∃ (S : ℝ → E ≃L[ℝ] E) (M : ℝ), IsKinematicallySimilarWith Φ Ψ S μ ε M := rfl

lemma isKinematicallySimilar_iff {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {ε : ℝ} :
    IsKinematicallySimilar Φ Ψ μ ε ↔
      ∃ (S : ℝ → E ≃L[ℝ] E) (M : ℝ), IsKinematicallySimilarWith Φ Ψ S μ ε M := Iff.rfl

/-- Uniform kinematic similarity ($\varepsilon = 0$) of operator families $\Phi$ and $\Psi$. -/
def IsUniformlyKinematicallySimilar (Φ Ψ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Prop :=
  IsKinematicallySimilar Φ Ψ μ 0

lemma isUniformlyKinematicallySimilar_def (Φ Ψ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    IsUniformlyKinematicallySimilar Φ Ψ μ = IsKinematicallySimilar Φ Ψ μ 0 := rfl

lemma isUniformlyKinematicallySimilar_iff {Φ Ψ : ℝ → ℝ → E →L[ℝ] E}
    {μ : ℝ → ℝ} : IsUniformlyKinematicallySimilar Φ Ψ μ ↔
      ∃ (S : ℝ → E ≃L[ℝ] E) (M : ℝ), IsKinematicallySimilarWith Φ Ψ S μ 0 M := Iff.rfl

/-- Reflexivity of `IsKinematicallySimilar`. -/
theorem isKinematicallySimilar_refl (Φ : ℝ → ℝ → E →L[ℝ] E) {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {ε : ℝ} (hε : 0 ≤ ε) : IsKinematicallySimilar Φ Φ μ ε :=
  ⟨_, 1, isKinematicallySimilarWith_refl Φ hμ hε⟩

/-- Symmetry of `IsKinematicallySimilar`. -/
theorem IsKinematicallySimilar.symm {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {ε : ℝ}
    (h : IsKinematicallySimilar Φ Ψ μ ε) : IsKinematicallySimilar Ψ Φ μ ε :=
  let ⟨_, M, hSM⟩ := h; ⟨_, M, hSM.symm⟩

/-- Transitivity of `IsKinematicallySimilar` with additive exponent $\varepsilon_1 +
\varepsilon_2$. -/
theorem IsKinematicallySimilar.trans {Φ Ψ Θ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {ε₁ ε₂ : ℝ} (h₁ : IsKinematicallySimilar Φ Ψ μ ε₁)
    (h₂ : IsKinematicallySimilar Ψ Θ μ ε₂) : IsKinematicallySimilar Φ Θ μ (ε₁ + ε₂) :=
  let ⟨_, _, h₁⟩ := h₁; let ⟨_, _, h₂⟩ := h₂; ⟨_, _, h₁.trans hμ h₂⟩

/-- Monotonicity of `IsKinematicallySimilar` in $\varepsilon$. -/
theorem IsKinematicallySimilar.mono {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {ε ε' : ℝ} (h : IsKinematicallySimilar Φ Ψ μ ε)
    (hε : ε ≤ ε') : IsKinematicallySimilar Φ Ψ μ ε' :=
  let ⟨S, M, hSM⟩ := h; ⟨S, M, hSM.mono hμ hε le_rfl⟩

/-- Characterization of `IsUniformlyKinematicallySimilar` via uniform norm bounds independent of
$\mu$. -/
theorem isUniformlyKinematicallySimilar_iff_bounded {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} :
    IsUniformlyKinematicallySimilar Φ Ψ μ ↔
      ∃ (S : ℝ → E ≃L[ℝ] E) (M : ℝ), 0 < M ∧
        (∀ t : ℝ, ‖(S t : E →L[ℝ] E)‖ ≤ M) ∧ (∀ t : ℝ, ‖((S t).symm : E →L[ℝ] E)‖ ≤ M) ∧
        (∀ t s : ℝ, (Φ t s).comp (S s : E →L[ℝ] E) = (S t : E →L[ℝ] E).comp (Ψ t s)) := by
  simp only [isUniformlyKinematicallySimilar_iff, isKinematicallySimilarWith_iff,
    isLyapunovTransformWith_iff, growthWeight_zero_exp, mul_one, le_refl, true_and]
  exact ⟨fun ⟨S, M, ⟨hM, hb, hs⟩, hi⟩ ↦ ⟨S, M, hM, hb, hs, hi⟩,
    fun ⟨S, M, hM, hb, hs, hi⟩ ↦ ⟨S, M, ⟨hM, hb, hs⟩, hi⟩⟩

/-- Reflexivity of `IsUniformlyKinematicallySimilar`. -/
theorem isUniformlyKinematicallySimilar_refl (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    IsUniformlyKinematicallySimilar Φ Φ μ :=
  isUniformlyKinematicallySimilar_iff_bounded.mpr ⟨fun _ ↦ ContinuousLinearEquiv.refl ℝ E, 1,
    zero_lt_one, fun _ ↦ ContinuousLinearMap.norm_id_le, fun _ ↦ ContinuousLinearMap.norm_id_le,
    fun _ _ ↦ by ext x; simp⟩

/-- Symmetry of `IsUniformlyKinematicallySimilar`. -/
theorem IsUniformlyKinematicallySimilar.symm {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (h : IsUniformlyKinematicallySimilar Φ Ψ μ) : IsUniformlyKinematicallySimilar Ψ Φ μ :=
  IsKinematicallySimilar.symm h

/-- Transitivity of `IsUniformlyKinematicallySimilar`. -/
theorem IsUniformlyKinematicallySimilar.trans {Φ Ψ Θ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (h₁ : IsUniformlyKinematicallySimilar Φ Ψ μ) (h₂ : IsUniformlyKinematicallySimilar Ψ Θ μ) :
    IsUniformlyKinematicallySimilar Φ Θ μ := by
  obtain ⟨S₁, M₁, hM₁, hb₁, hs₁, hi₁⟩ := isUniformlyKinematicallySimilar_iff_bounded.mp h₁
  obtain ⟨S₂, M₂, hM₂, hb₂, hs₂, hi₂⟩ := isUniformlyKinematicallySimilar_iff_bounded.mp h₂
  refine isUniformlyKinematicallySimilar_iff_bounded.mpr
    ⟨fun t ↦ (S₂ t).trans (S₁ t), M₁ * M₂, mul_pos hM₁ hM₂, fun t ↦ ?_, fun t ↦ ?_, fun t s ↦ ?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le (S₁ t : E →L[ℝ] E) (S₂ t : E →L[ℝ] E)).trans
      (mul_le_mul (hb₁ t) (hb₂ t) (norm_nonneg _) hM₁.le)
  · exact (ContinuousLinearMap.opNorm_comp_le ((S₂ t).symm : E →L[ℝ] E)
      ((S₁ t).symm : E →L[ℝ] E)).trans
      ((mul_le_mul (hs₂ t) (hs₁ t) (norm_nonneg _) hM₂.le).trans_eq (mul_comm _ _))
  · ext x
    have h1 := DFunLike.congr_fun (hi₁ t s) (S₂ s x)
    have h2 := DFunLike.congr_fun (hi₂ t s) x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply] at h1 h2 ⊢; rw [h1, h2]

/-- Every uniformly kinematically similar pair is $(\mu, \varepsilon)$-kinematically similar for
any two-sided growth rate $\mu$ and $\varepsilon \ge 0$. -/
theorem IsUniformlyKinematicallySimilar.isKinematicallySimilar {Φ Ψ : ℝ → ℝ → E →L[ℝ] E}
    {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (h : IsUniformlyKinematicallySimilar Φ Ψ μ)
    {ε : ℝ} (hε : 0 ≤ ε) : IsKinematicallySimilar Φ Ψ μ ε :=
  IsKinematicallySimilar.mono hμ h hε
end LyapunovAndKinematicSimilarity

/-! ### 2. Three-way ODE / propagator / Lyapunov equation characterization -/

section ODECharacterization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `IsEvolTrajectory Φ y` states that $y : \mathbb{R} \to E$ is a whole-line trajectory of the
evolution family $\Phi$, i.e., $y(t) = \Phi(t, s) y(s)$ for all $t, s \in \mathbb{R}$. -/
def IsEvolTrajectory (Φ : ℝ → ℝ → E →L[ℝ] E) (y : ℝ → E) : Prop := ∀ t s : ℝ, y t = Φ t s (y s)

lemma isEvolTrajectory_def (Φ : ℝ → ℝ → E →L[ℝ] E) (y : ℝ → E) :
    IsEvolTrajectory Φ y = ∀ t s : ℝ, y t = Φ t s (y s) := rfl

@[simp, grind =] lemma isEvolTrajectory_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {y : ℝ → E} :
    IsEvolTrajectory Φ y ↔ ∀ t s : ℝ, y t = Φ t s (y s) := Iff.rfl

/-- Intertwining of invertible whole-line evolution families is equivalent to bidirectional
conjugation of evolution trajectories. -/
theorem intertwines_iff_maps_trajectories {Φ Ψ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) (hΨ : IsInvertibleWholeLineEvol Ψ) (S : ℝ → E ≃L[ℝ] E) :
    (∀ t s : ℝ, (Φ t s).comp (S s : E →L[ℝ] E) = (S t : E →L[ℝ] E).comp (Ψ t s)) ↔
      (∀ y, IsEvolTrajectory Φ y → IsEvolTrajectory Ψ (fun t ↦ (S t).symm (y t))) ∧
        (∀ z, IsEvolTrajectory Ψ z → IsEvolTrajectory Φ (fun t ↦ S t (z t))) := by
  refine ⟨fun h ↦ ⟨fun y hy t s ↦ ?_, fun z hz t s ↦ ?_⟩, fun ⟨h₁, h₂⟩ t s ↦ ?_⟩
  · dsimp only; have hi := DFunLike.congr_fun (h t s) ((S s).symm (y s))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hi
    rw [hy t s, hi, ContinuousLinearEquiv.symm_apply_apply]
  · dsimp only; have hi := DFunLike.congr_fun (h t s) (z s)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hi
    rw [hz t s, ← hi]
  · ext v; rcases le_total s t with - | -
    · have htra : IsEvolTrajectory Φ (fun τ ↦ Φ τ s (S s v)) := fun t r ↦
        (hΦ.comp_apply t r s (S s v)).symm
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hΦ.diag s,
        ContinuousLinearMap.id_apply, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.apply_symm_apply] using congrArg (S t) (h₁ _ htra t s)
    · have htra : IsEvolTrajectory Ψ (fun τ ↦ Ψ τ s v) := fun t r ↦ (hΨ.comp_apply t r s v).symm
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hΨ.diag s,
        ContinuousLinearMap.id_apply] using (h₂ _ htra t s).symm

private lemma hasDerivAt_comp_clm {U V : ℝ → E →L[ℝ] E} {U' V' : E →L[ℝ] E} {t : ℝ}
    (hU : HasDerivAt U U' t) (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s ↦ (U s).comp (V s)) (U'.comp (V t) + (U t).comp V') t :=
  ((ContinuousLinearMap.compL ℝ E E E).hasDerivAt_of_bilinear
    (fun _ ↦ hU) (fun _ ↦ hV)).congr_deriv (add_comm _ _)

section Complete
variable [CompleteSpace E]

private lemma hasDerivAt_symm_of_hasDerivAt {L : ℝ → E ≃L[ℝ] E} {L' : E →L[ℝ] E} {t : ℝ}
    (hL : HasDerivAt (fun τ ↦ (L τ : E →L[ℝ] E)) L' t) :
    HasDerivAt (fun τ ↦ ((L τ).symm : E →L[ℝ] E))
      (-(((L t).symm : E →L[ℝ] E).comp (L'.comp ((L t).symm : E →L[ℝ] E)))) t := by
  let u : ℝ → (E →L[ℝ] E)ˣ := fun τ ↦
    ⟨(L τ : E →L[ℝ] E), ((L τ).symm : E →L[ℝ] E),
      by rw [ContinuousLinearMap.mul_def, (L τ).coe_comp_coe_symm, ContinuousLinearMap.one_def],
      by rw [ContinuousLinearMap.mul_def, (L τ).coe_symm_comp_coe, ContinuousLinearMap.one_def]⟩
  rw [show (fun τ ↦ ((L τ).symm : E →L[ℝ] E)) = Ring.inverse ∘ fun τ ↦ (L τ : E →L[ℝ] E) from
    funext fun τ ↦ (Ring.inverse_unit (u τ)).symm]
  refine ((hasFDerivAt_ringInverse (𝕜 := ℝ) (u t)).comp_hasDerivAt t hL).congr_deriv ?_
  change -(((L t).symm : E →L[ℝ] E) * L' * ((L t).symm : E →L[ℝ] E)) = _
  rw [mul_assoc, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]

/-- Second-variable derivative $\partial_s \Phi(t, s) = -(\Phi(t, s) \circ A(s))$ for any
invertible whole-line evolution family $\Phi$ satisfying `IsLinearODEEvol A Φ` on a Banach space
$E$, without assuming continuity of $A$. -/
theorem IsLinearODEEvol.hasDerivAt_snd_of_invertible {A : ℝ → E →L[ℝ] E} {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ_ode : IsLinearODEEvol A Φ) (hΦ_inv : IsInvertibleWholeLineEvol Φ) (t s : ℝ) :
    HasDerivAt (fun σ ↦ Φ t σ) (-((Φ t s).comp (A s))) s := by
  let u : ℝ → (E →L[ℝ] E)ˣ := fun σ ↦
    ⟨Φ σ 0, Φ 0 σ,
      by rw [ContinuousLinearMap.mul_def, hΦ_inv.comp_symm σ 0, ContinuousLinearMap.one_def],
      by rw [ContinuousLinearMap.mul_def, hΦ_inv.comp_symm 0 σ, ContinuousLinearMap.one_def]⟩
  have hd0 : HasDerivAt (fun σ ↦ Φ 0 σ) (-((Φ 0 s).comp (A s))) s := by
    rw [show (fun σ ↦ Φ 0 σ) = Ring.inverse ∘ fun σ ↦ Φ σ 0 from
      funext fun σ ↦ (Ring.inverse_unit (u σ)).symm]
    refine ((hasFDerivAt_ringInverse (𝕜 := ℝ) (u s)).comp_hasDerivAt s
      (hΦ_ode.hasDerivAt_fst s 0)).congr_deriv ?_
    change -(Φ 0 s * ((A s).comp (Φ s 0)) * Φ 0 s) = _
    rw [mul_assoc, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc, hΦ_inv.comp_symm s 0, ContinuousLinearMap.comp_id]
  rw [show (fun σ ↦ Φ t σ) = fun σ ↦ (Φ t 0).comp (Φ 0 σ) from
    funext fun σ ↦ (hΦ_inv.comp t 0 σ).symm]
  refine ((ContinuousLinearMap.compL ℝ E E E (Φ t 0)).hasFDerivAt.comp_hasDerivAt s
    hd0).congr_deriv ?_
  change (Φ t 0).comp (-((Φ 0 s).comp (A s))) = -((Φ t s).comp (A s))
  rw [ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc, hΦ_inv.comp t 0 s]

/-- Equivalence between evolution trajectories $y(t) = \Phi(t, s) y(s)$ and differentiable
solutions of $y'(t) = A(t) y(t)$ on a Banach space $E$, without continuity of $A$. -/
theorem IsLinearODEEvol.isEvolTrajectory_iff_hasDerivAt {A : ℝ → E →L[ℝ] E}
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ_ode : IsLinearODEEvol A Φ)
    (hΦ_inv : IsInvertibleWholeLineEvol Φ) (y : ℝ → E) :
    IsEvolTrajectory Φ y ↔ ∀ t : ℝ, HasDerivAt y (A t (y t)) t := by
  refine ⟨fun hy t ↦ ?_, fun hy t s ↦ ?_⟩
  · have hd : HasDerivAt (fun τ ↦ Φ τ 0 (y 0)) (A t (Φ t 0 (y 0))) t := by
      simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
        (hΦ_ode.hasDerivAt_fst t 0).clm_apply (hasDerivAt_const t (y 0))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ hy τ 0)).congr_deriv ?_
    rw [← hy t 0]
  · set g : ℝ → E := fun σ ↦ Φ t σ (y σ)
    have hg : ∀ σ : ℝ, HasDerivAt g 0 σ := fun σ ↦
      ((hΦ_ode.hasDerivAt_snd_of_invertible hΦ_inv t σ).clm_apply (hy σ)).congr_deriv (by simp)
    simpa [g, hΦ_inv.diag t] using
      is_const_of_deriv_eq_zero (fun σ ↦ (hg σ).differentiableAt) (fun σ ↦ (hg σ).deriv) t s

/-- Three-way `List.TFAE` characterization of kinematic similarity on a Banach space $E$ without
continuity assumptions on $A$ or $B$: (1) ODE solution conjugation, (2) propagator intertwining,
and (3) the operator Lyapunov differential equation $S'(t) = A(t) \circ S(t) - S(t) \circ B(t)$. -/
theorem kinematicSimilarity_ode_tfae {A B : ℝ → E →L[ℝ] E} {Φ Ψ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ_inv : IsInvertibleWholeLineEvol Φ) (hΦ_ode : IsLinearODEEvol A Φ)
    (hΨ_inv : IsInvertibleWholeLineEvol Ψ) (hΨ_ode : IsLinearODEEvol B Ψ) (S : ℝ → E ≃L[ℝ] E) :
    List.TFAE
      [(∀ y : ℝ → E, (∀ t, HasDerivAt y (A t (y t)) t) →
          ∀ t, HasDerivAt (fun τ ↦ (S τ).symm (y τ)) (B t ((S t).symm (y t))) t) ∧
        (∀ z : ℝ → E, (∀ t, HasDerivAt z (B t (z t)) t) →
          ∀ t, HasDerivAt (fun τ ↦ S τ (z τ)) (A t (S t (z t))) t),
       ∀ t s : ℝ, (Φ t s).comp (S s : E →L[ℝ] E) = (S t : E →L[ℝ] E).comp (Ψ t s),
       ∀ t : ℝ, HasDerivAt (fun τ ↦ (S τ : E →L[ℝ] E))
         ((A t).comp (S t : E →L[ℝ] E) - (S t : E →L[ℝ] E).comp (B t)) t] := by
  tfae_have 1 ↔ 2 := by
    simp only [← hΦ_ode.isEvolTrajectory_iff_hasDerivAt hΦ_inv,
      ← hΨ_ode.isEvolTrajectory_iff_hasDerivAt hΨ_inv]
    exact (intertwines_iff_maps_trajectories hΦ_inv hΨ_inv S).symm
  tfae_have 2 → 3 := fun hb t ↦ by
    have hS_eq : ∀ τ : ℝ, (S τ : E →L[ℝ] E) = ((Φ τ 0).comp (S 0 : E →L[ℝ] E)).comp (Ψ 0 τ) :=
      fun τ ↦ by
        calc (S τ : E →L[ℝ] E) = (S τ : E →L[ℝ] E).comp ((Ψ τ 0).comp (Ψ 0 τ)) := by
                rw [hΨ_inv.comp_symm τ 0, ContinuousLinearMap.comp_id]
          _ = ((S τ : E →L[ℝ] E).comp (Ψ τ 0)).comp (Ψ 0 τ) :=
                (ContinuousLinearMap.comp_assoc _ _ _).symm
          _ = ((Φ τ 0).comp (S 0 : E →L[ℝ] E)).comp (Ψ 0 τ) := by rw [← hb τ 0]
    rw [funext hS_eq]
    have hd₁ : HasDerivAt (fun τ ↦ (Φ τ 0).comp (S 0 : E →L[ℝ] E))
        (((A t).comp (Φ t 0)).comp (S 0 : E →L[ℝ] E)) t := by
      simpa only [ContinuousLinearMap.comp_zero, add_zero] using
        hasDerivAt_comp_clm (hΦ_ode.hasDerivAt_fst t 0) (hasDerivAt_const t (S 0 : E →L[ℝ] E))
    refine (hasDerivAt_comp_clm hd₁ (hΨ_ode.hasDerivAt_snd_of_invertible hΨ_inv 0 t)).congr_deriv ?_
    rw [ContinuousLinearMap.comp_neg, ← sub_eq_add_neg, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc (A t), ← ContinuousLinearMap.comp_assoc (Φ t 0), ← hS_eq t,
      ← ContinuousLinearMap.comp_assoc ((Φ t 0).comp (S 0 : E →L[ℝ] E)), ← hS_eq t]
  tfae_have 3 → 1 := fun hc ↦ ⟨fun y hy t ↦
    ((hasDerivAt_symm_of_hasDerivAt (hc t)).clm_apply (hy t)).congr_deriv
      (by simp [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]),
    fun z hz t ↦ ((hc t).clm_apply (hz t)).congr_deriv (by simp)⟩
  tfae_finish

/-- Equivalence between ODE solution conjugation and propagator intertwining on a Banach space
$E$. -/
theorem kinematicSimilarity_ode_sol_iff_intertwine {A B : ℝ → E →L[ℝ] E}
    {Φ Ψ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ_inv : IsInvertibleWholeLineEvol Φ) (hΦ_ode : IsLinearODEEvol A Φ)
    (hΨ_inv : IsInvertibleWholeLineEvol Ψ) (hΨ_ode : IsLinearODEEvol B Ψ) (S : ℝ → E ≃L[ℝ] E) :
    ((∀ y : ℝ → E, (∀ t, HasDerivAt y (A t (y t)) t) →
        ∀ t, HasDerivAt (fun τ ↦ (S τ).symm (y τ)) (B t ((S t).symm (y t))) t) ∧
      (∀ z : ℝ → E, (∀ t, HasDerivAt z (B t (z t)) t) →
        ∀ t, HasDerivAt (fun τ ↦ S τ (z τ)) (A t (S t (z t))) t)) ↔
      ∀ t s : ℝ, (Φ t s).comp (S s : E →L[ℝ] E) = (S t : E →L[ℝ] E).comp (Ψ t s) :=
  (kinematicSimilarity_ode_tfae hΦ_inv hΦ_ode hΨ_inv hΨ_ode S).out 1 2

/-- Equivalence between propagator intertwining and the operator Lyapunov differential equation
$S'(t) = A(t) \circ S(t) - S(t) \circ B(t)$ on a Banach space $E$. -/
theorem kinematicSimilarity_ode_intertwine_iff_hasDerivAt {A B : ℝ → E →L[ℝ] E}
    {Φ Ψ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ_inv : IsInvertibleWholeLineEvol Φ) (hΦ_ode : IsLinearODEEvol A Φ)
    (hΨ_inv : IsInvertibleWholeLineEvol Ψ) (hΨ_ode : IsLinearODEEvol B Ψ) (S : ℝ → E ≃L[ℝ] E) :
    (∀ t s : ℝ, (Φ t s).comp (S s : E →L[ℝ] E) = (S t : E →L[ℝ] E).comp (Ψ t s)) ↔
      ∀ t : ℝ, HasDerivAt (fun τ ↦ (S τ : E →L[ℝ] E))
        ((A t).comp (S t : E →L[ℝ] E) - (S t : E →L[ℝ] E).comp (B t)) t :=
  (kinematicSimilarity_ode_tfae hΦ_inv hΦ_ode hΨ_inv hΨ_ode S).out 2 3

/-- Equivalence between ODE solution conjugation and the operator Lyapunov differential equation
$S'(t) = A(t) \circ S(t) - S(t) \circ B(t)$ on a Banach space $E$. -/
theorem kinematicSimilarity_ode_sol_iff_hasDerivAt {A B : ℝ → E →L[ℝ] E}
    {Φ Ψ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ_inv : IsInvertibleWholeLineEvol Φ) (hΦ_ode : IsLinearODEEvol A Φ)
    (hΨ_inv : IsInvertibleWholeLineEvol Ψ) (hΨ_ode : IsLinearODEEvol B Ψ) (S : ℝ → E ≃L[ℝ] E) :
    ((∀ y : ℝ → E, (∀ t, HasDerivAt y (A t (y t)) t) →
        ∀ t, HasDerivAt (fun τ ↦ (S τ).symm (y τ)) (B t ((S t).symm (y t))) t) ∧
      (∀ z : ℝ → E, (∀ t, HasDerivAt z (B t (z t)) t) →
        ∀ t, HasDerivAt (fun τ ↦ S τ (z τ)) (A t (S t (z t))) t)) ↔
      ∀ t : ℝ, HasDerivAt (fun τ ↦ (S τ : E →L[ℝ] E))
        ((A t).comp (S t : E →L[ℝ] E) - (S t : E →L[ℝ] E).comp (B t)) t :=
  (kinematicSimilarity_ode_tfae hΦ_inv hΦ_ode hΨ_inv hΨ_ode S).out 1 3
end Complete

end ODECharacterization

/-! ### 3. Shift invariance, bounded-growth transfer, dichotomy transfer, and spectra -/

section ShiftAndDichotomyTransfer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quantitative $(\mu, \varepsilon)$-kinematic similarity is preserved under $\mu$-weighted
spectral shifts $\gamma$ with the same transformation $S$ and parameters $(\varepsilon, M)$. -/
theorem IsKinematicallySimilarWith.shifted {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {S : ℝ → E ≃L[ℝ] E}
    {μ : ℝ → ℝ} {ε M : ℝ} (h : IsKinematicallySimilarWith Φ Ψ S μ ε M) (γ : ℝ) :
    IsKinematicallySimilarWith (shiftedEvol Φ μ γ) (shiftedEvol Ψ μ γ) S μ ε M :=
  ⟨h.lyapunov, fun t s ↦ by ext x; simp [shiftedEvol_apply, h.intertwine_apply t s x]⟩

/-- Nonuniform $(\mu, \varepsilon)$-kinematic similarity is preserved under $\mu$-weighted spectral
shifts $\gamma$ with the same exponent $\varepsilon$. -/
theorem IsKinematicallySimilar.shifted {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {ε : ℝ}
    (h : IsKinematicallySimilar Φ Ψ μ ε) (γ : ℝ) :
    IsKinematicallySimilar (shiftedEvol Φ μ γ) (shiftedEvol Ψ μ γ) μ ε :=
  let ⟨S, M, hSM⟩ := h; ⟨S, M, hSM.shifted γ⟩

private lemma shiftedEvol_shiftedEvol_neg {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (γ : ℝ) : shiftedEvol (shiftedEvol Φ μ γ) μ (-γ) = Φ := by
  ext t s v
  simp only [shiftedEvol_apply, smul_smul, ← Real.rpow_add (div_pos (hμ.pos t) (hμ.pos s)),
    neg_neg, add_neg_cancel, Real.rpow_zero, one_smul]

/-- Equivalence of `IsKinematicallySimilar` under $\mu$-weighted spectral shifts for any two-sided
growth rate $\mu$. -/
theorem isKinematicallySimilar_shifted_iff {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (γ : ℝ) {ε : ℝ} :
    IsKinematicallySimilar (shiftedEvol Φ μ γ) (shiftedEvol Ψ μ γ) μ ε ↔
      IsKinematicallySimilar Φ Ψ μ ε :=
  ⟨fun h ↦ by simpa only [shiftedEvol_shiftedEvol_neg hμ γ] using h.shifted (-γ),
   fun h ↦ h.shifted γ⟩

/-- Equivalence of `IsUniformlyKinematicallySimilar` under $\mu$-weighted spectral shifts for any
two-sided growth rate $\mu$. -/
theorem isUniformlyKinematicallySimilar_shifted_iff {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (γ : ℝ) :
    IsUniformlyKinematicallySimilar (shiftedEvol Φ μ γ) (shiftedEvol Ψ μ γ) μ ↔
      IsUniformlyKinematicallySimilar Φ Ψ μ :=
  isKinematicallySimilar_shifted_iff hμ γ

private lemma norm_conj_le_of_ratio {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {K ε M δ r s t : ℝ} (hS : IsLyapunovTransformWith S μ ε M)
    {A : E →L[ℝ] E} {b : ℝ} (hb : 0 ≤ b) (hA : ‖A‖ ≤ K * b * growthWeight μ δ s)
    (hK : 1 ≤ K) (hratio : growthWeight μ ε t ≤ r * growthWeight μ ε s) :
    ‖((S t).symm : E →L[ℝ] E).comp (A.comp (S s : E →L[ℝ] E))‖ ≤
      max 1 (K * M ^ 2) * (b * r) * growthWeight μ (δ + 2 * ε) s := by
  have hM := hS.pos; have hgw_s := (growthWeight_pos hμ ε s).le
  have hgw_δ := (growthWeight_pos hμ δ s).le
  have hmid : 0 ≤ K * b * growthWeight μ δ s :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hK) hb) hgw_δ
  have hgw_add : growthWeight μ (δ + 2 * ε) s =
      growthWeight μ δ s * (growthWeight μ ε s * growthWeight μ ε s) := by
    rw [show δ + 2 * ε = δ + (ε + ε) by ring, growthWeight_add hμ, growthWeight_add hμ]
  calc ‖((S t).symm : E →L[ℝ] E).comp (A.comp (S s : E →L[ℝ] E))‖
      ≤ (M * growthWeight μ ε t) * ((K * b * growthWeight μ δ s) * (M * growthWeight μ ε s)) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans <| mul_le_mul (hS.norm_symm_le t)
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans <|
            mul_le_mul hA (hS.norm_le s) (norm_nonneg _) hmid)
          (norm_nonneg _) (mul_nonneg hM.le (growthWeight_pos hμ ε t).le)
    _ ≤ (M * (r * growthWeight μ ε s)) *
          ((K * b * growthWeight μ δ s) * (M * growthWeight μ ε s)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hM.le)
          (mul_nonneg hmid (mul_nonneg hM.le hgw_s))
    _ = (K * M ^ 2) * (b * r) * growthWeight μ (δ + 2 * ε) s := by rw [hgw_add]; ring
    _ ≤ max 1 (K * M ^ 2) * (b * r) * growthWeight μ (δ + 2 * ε) s := by
        have hbr : 0 ≤ b * r := by
          have := (growthWeight_pos hμ ε t).le.trans hratio
          exact mul_nonneg hb (nonneg_of_mul_nonneg_left this (growthWeight_pos hμ ε s))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 _) hbr)
          (growthWeight_pos hμ _ s).le

/-- Quantitative transfer of two-sided $(\mathrm{N}\mu, \varepsilon_0)$-bounded growth across a
$(\mu, \varepsilon)$-kinematic similarity with constant $M$, yielding parameters
$(\max(1, K M^2), a + \varepsilon, \varepsilon_0 + 2\varepsilon)$. -/
theorem HasNonuniformMuGrowthWith.of_isKinematicallySimilarWith {Φ Ψ : ℝ → ℝ → E →L[ℝ] E}
    {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {K a ε₀ ε M : ℝ}
    (hΦ : HasNonuniformMuGrowthWith Φ μ K a ε₀) (hKS : IsKinematicallySimilarWith Φ Ψ S μ ε M) :
    HasNonuniformMuGrowthWith Ψ μ (max 1 (K * M ^ 2)) (a + ε) (ε₀ + 2 * ε) := by
  rcases hasNonuniformMuGrowthWith_iff.mp hΦ with ⟨hK, ha, hε₀, hbΦ⟩
  have hε := hKS.lyapunov.eps_nonneg
  refine hasNonuniformMuGrowthWith_iff.mpr
    ⟨le_max_left _ _, add_nonneg ha hε, by linarith, fun t s ↦ ?_⟩
  rw [hKS.psi_eq t s, growthRatioPower_add hμ a ε t s]
  exact norm_conj_le_of_ratio hμ hKS.lyapunov (growthRatioPower_pos hμ a t s).le (hbΦ t s) hK
    (growthWeight_le_mul_ratio hμ hε t s)

/-- Transfer of `HasNonuniformMuGrowth` across a $(\mu, \varepsilon)$-kinematic similarity, shifting
the nonuniformity exponent from $\varepsilon_0$ to $\varepsilon_0 + 2\varepsilon$. -/
theorem HasNonuniformMuGrowth.of_isKinematicallySimilar {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {ε₀ ε : ℝ} (hΦ : HasNonuniformMuGrowth Φ μ ε₀)
    (hKS : IsKinematicallySimilar Φ Ψ μ ε) : HasNonuniformMuGrowth Ψ μ (ε₀ + 2 * ε) :=
  let ⟨_, _, hΦ'⟩ := hΦ; let ⟨_, _, hKS'⟩ := hKS
  ⟨_, _, hΦ'.of_isKinematicallySimilarWith hμ hKS'⟩

/-- Transfer of `HasUniformMuGrowth` across a uniform kinematic similarity. -/
theorem HasUniformMuGrowth.of_isUniformlyKinematicallySimilar {Φ Ψ : ℝ → ℝ → E →L[ℝ] E}
    {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (hΦ : HasUniformMuGrowth Φ μ)
    (hKS : IsUniformlyKinematicallySimilar Φ Ψ μ) : HasUniformMuGrowth Ψ μ := by
  simpa [hasUniformMuGrowth_def] using hΦ.of_isKinematicallySimilar hμ hKS

/-- Equivalence of `HasUniformMuGrowth` under uniform kinematic similarity. -/
theorem hasUniformMuGrowth_iff_of_isUniformlyKinematicallySimilar {Φ Ψ : ℝ → ℝ → E →L[ℝ] E}
    {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (hKS : IsUniformlyKinematicallySimilar Φ Ψ μ) :
    HasUniformMuGrowth Φ μ ↔ HasUniformMuGrowth Ψ μ :=
  ⟨fun h ↦ h.of_isUniformlyKinematicallySimilar hμ hKS,
   fun h ↦ h.of_isUniformlyKinematicallySimilar hμ hKS.symm⟩

/-- Conjugated operator family $Q(s) = S(s)^{-1} \circ P(s) \circ S(s)$ along
$S : \mathbb{R} \to E \simeq_L E$. -/
def conjProj (S : ℝ → E ≃L[ℝ] E) (P : ℝ → E →L[ℝ] E) (s : ℝ) : E →L[ℝ] E :=
  ((S s).symm : E →L[ℝ] E).comp ((P s).comp (S s : E →L[ℝ] E))

lemma conjProj_def (S : ℝ → E ≃L[ℝ] E) (P : ℝ → E →L[ℝ] E) (s : ℝ) :
    conjProj S P s = ((S s).symm : E →L[ℝ] E).comp ((P s).comp (S s : E →L[ℝ] E)) := rfl

@[simp, grind =] lemma conjProj_apply (S : ℝ → E ≃L[ℝ] E) (P : ℝ → E →L[ℝ] E) (s : ℝ) (x : E) :
    conjProj S P s x = (S s).symm (P s (S s x)) := rfl

@[simp, grind =] lemma conjProj_zero (S : ℝ → E ≃L[ℝ] E) : conjProj S 0 = 0 := by ext s x; simp

@[simp, grind =] lemma conjProj_id (S : ℝ → E ≃L[ℝ] E) :
    conjProj S (fun _ ↦ ContinuousLinearMap.id ℝ E) = fun _ ↦ ContinuousLinearMap.id ℝ E := by
  ext s x; simp

/-- Conjugation by $S(s)$ preserves idempotency of $P(s)$. -/
theorem isIdempotentElem_conjProj (S : ℝ → E ≃L[ℝ] E) {P : ℝ → E →L[ℝ] E} {s : ℝ}
    (hP : IsIdempotentElem (P s)) : IsIdempotentElem (conjProj S P s) := by
  ext x; have hPP : P s (P s (S s x)) = P s (S s x) := DFunLike.congr_fun hP.eq (S s x)
  simp [mul_apply_eq_comp, hPP]

/-- Complementary projection identity $\mathrm{Id} - Q(s) = S(s)^{-1} (\mathrm{Id} - P(s))
S(s)$. -/
theorem id_sub_conjProj (S : ℝ → E ≃L[ℝ] E) (P : ℝ → E →L[ℝ] E) (s : ℝ) :
    ContinuousLinearMap.id ℝ E - conjProj S P s =
      conjProj S (fun t ↦ ContinuousLinearMap.id ℝ E - P t) s := by ext x; simp [map_sub]

/-- Conjugation preserves vanishing at time $s$: `conjProj S P s = 0 ↔ P s = 0`. -/
theorem conjProj_eq_zero_iff (S : ℝ → E ≃L[ℝ] E) (P : ℝ → E →L[ℝ] E) (s : ℝ) :
    conjProj S P s = 0 ↔ P s = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext x; simp [h]⟩
  ext y; have hy := DFunLike.congr_fun h ((S s).symm y)
  simpa only [conjProj_apply, ContinuousLinearEquiv.apply_symm_apply, zero_apply,
    EmbeddingLike.map_eq_zero_iff] using hy

/-- Conjugation preserves being the identity at time $s$: `conjProj S P s = Id ↔ P s = Id`. -/
theorem conjProj_eq_id_iff (S : ℝ → E ≃L[ℝ] E) (P : ℝ → E →L[ℝ] E) (s : ℝ) :
    conjProj S P s = ContinuousLinearMap.id ℝ E ↔ P s = ContinuousLinearMap.id ℝ E := by
  rw [← sub_eq_zero (a := conjProj S P s), ← sub_eq_zero (a := P s), ← neg_eq_zero,
    ← neg_eq_zero (a := P s - _), neg_sub, neg_sub, id_sub_conjProj]
  exact conjProj_eq_zero_iff S (fun t ↦ ContinuousLinearMap.id ℝ E - P t) s

private lemma intertwine_conjProj {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {S : ℝ → E ≃L[ℝ] E}
    {μ : ℝ → ℝ} {ε M : ℝ} (hKS : IsKinematicallySimilarWith Φ Ψ S μ ε M)
    {P : ℝ → E →L[ℝ] E} (hcomm : ∀ t s : ℝ, (P t).comp (Φ t s) = (Φ t s).comp (P s))
    (t s : ℝ) : (conjProj S P t).comp (Ψ t s) = (Ψ t s).comp (conjProj S P s) := by
  ext x; have hc := DFunLike.congr_fun (hcomm t s) (S s x)
  simp only [ContinuousLinearMap.comp_apply] at hc; simp [hKS.psi_eq t s, hc]

private lemma norm_comp_conjProj_le_of_ratio {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {S : ℝ → E ≃L[ℝ] E}
    {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {K ε M γ δ c t s : ℝ} (hK : 1 ≤ K)
    (hKS : IsKinematicallySimilarWith Φ Ψ S μ ε M) (R : ℝ → E →L[ℝ] E)
    (hR : ‖(Φ t s).comp (R s)‖ ≤ K * (μ t / μ s) ^ γ * growthWeight μ δ s)
    (hratio : growthWeight μ ε t ≤ (μ t / μ s) ^ c * growthWeight μ ε s) :
    ‖(Ψ t s).comp (conjProj S R s)‖ ≤
      max 1 (K * M ^ 2) * (μ t / μ s) ^ (γ + c) * growthWeight μ (δ + 2 * ε) s := by
  have hcomp : (Ψ t s).comp (conjProj S R s) =
      ((S t).symm : E →L[ℝ] E).comp (((Φ t s).comp (R s)).comp (S s : E →L[ℝ] E)) := by
    ext x; simp [hKS.psi_eq t s]
  have hdiv_pos := div_pos (hμ.pos t) (hμ.pos s)
  rw [hcomp, Real.rpow_add hdiv_pos γ c]
  exact norm_conj_le_of_ratio hμ hKS.lyapunov (Real.rpow_nonneg hdiv_pos.le γ) hR hK hratio

/-- Quantitative transfer of a two-sided nonuniform $\mu$-dichotomy across a $(\mu,
\varepsilon)$-kinematic similarity whenever
$3\varepsilon < \min\{-(\alpha + \theta), \beta - \nu\}$, yielding projection `conjProj S P` and
parameters
$(\max(1, K M^2), \alpha + \varepsilon, \beta - \varepsilon, \theta + 2\varepsilon,
\nu + 2\varepsilon)$. -/
theorem HasTwoSidedMuDichotomyWith.of_three_mul_lt {Φ Ψ : ℝ → ℝ → E →L[ℝ] E}
    {P : ℝ → E →L[ℝ] E} {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {K α β θ ν ε M : ℝ} (hdich : HasTwoSidedMuDichotomyWith Φ P μ K α β θ ν)
    (hKS : IsKinematicallySimilarWith Φ Ψ S μ ε M) (hε_lt : 3 * ε < min (-(α + θ)) (β - ν)) :
    HasTwoSidedMuDichotomyWith Ψ (conjProj S P) μ
      (max 1 (K * M ^ 2)) (α + ε) (β - ε) (θ + 2 * ε) (ν + 2 * ε) := by
  rcases hasTwoSidedMuDichotomyWith_iff.mp hdich with
    ⟨hK, -, -, hθ, hν, -, -, hidem, hcomm, hfwd, hbwd⟩
  obtain ⟨hε₁, hε₂⟩ := lt_min_iff.mp hε_lt; have hε := hKS.lyapunov.eps_nonneg
  refine hasTwoSidedMuDichotomyWith_iff.mpr
    ⟨le_max_left _ _, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t ↦ isIdempotentElem_conjProj S (hidem t), intertwine_conjProj hKS hcomm,
      fun t s hst ↦ norm_comp_conjProj_le_of_ratio hμ hK hKS P (hfwd t s hst)
        (growthWeight_le_mul_ratio_of_le hμ hε hst),
      fun t s hts ↦ ?_⟩
  rw [id_sub_conjProj, sub_eq_add_neg β ε]
  exact norm_comp_conjProj_le_of_ratio hμ hK hKS (fun r ↦ ContinuousLinearMap.id ℝ E - P r)
    (hbwd t s hts) (growthWeight_le_mul_ratio_of_ge hμ hε hts)

/-- Quantitative transfer of a two-sided nonuniform $\mu$-dichotomy across a $(\mu,
\varepsilon)$-kinematic similarity under $\varepsilon < \frac{1}{3} \min\{-(\alpha + \theta),
\beta - \nu\}$. -/
theorem HasTwoSidedMuDichotomyWith.of_isKinematicallySimilarWith {Φ Ψ : ℝ → ℝ → E →L[ℝ] E}
    {P : ℝ → E →L[ℝ] E} {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {K α β θ ν ε M : ℝ} (hdich : HasTwoSidedMuDichotomyWith Φ P μ K α β θ ν)
    (hKS : IsKinematicallySimilarWith Φ Ψ S μ ε M)
    (hε_lt : ε < (1 / 3 : ℝ) * min (-(α + θ)) (β - ν)) :
    HasTwoSidedMuDichotomyWith Ψ (conjProj S P) μ
      (max 1 (K * M ^ 2)) (α + ε) (β - ε) (θ + 2 * ε) (ν + 2 * ε) :=
  hdich.of_three_mul_lt hμ hKS (by linarith)

/-- One-sided dichotomy transfer when $P \equiv \mathrm{Id}$: only $3\varepsilon < -(\alpha +
\theta)$ is needed, yielding projection $Q \equiv \mathrm{Id}$ and parameters
$(\max(1, K M^2), \alpha + \varepsilon, 1, \theta + 2\varepsilon, 0)$. -/
theorem hasTwoSidedMuDichotomyWith_id_of_isKinematicallySimilarWith {Φ Ψ : ℝ → ℝ → E →L[ℝ] E}
    {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {K α β θ ν ε M : ℝ}
    (hdich : HasTwoSidedMuDichotomyWith Φ (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α β θ ν)
    (hKS : IsKinematicallySimilarWith Φ Ψ S μ ε M) (hε_lt : 3 * ε < -(α + θ)) :
    HasTwoSidedMuDichotomyWith Ψ (fun _ ↦ ContinuousLinearMap.id ℝ E) μ
      (max 1 (K * M ^ 2)) (α + ε) 1 (θ + 2 * ε) 0 := by
  rcases hasTwoSidedMuDichotomyWith_iff.mp hdich with ⟨hK, -, -, hθ, -, -, -, -, -, hfwd, -⟩
  have hε := hKS.lyapunov.eps_nonneg
  refine hasTwoSidedMuDichotomyWith_iff.mpr
    ⟨le_max_left _ _, by linarith, zero_lt_one, by linarith, le_rfl, by linarith, by norm_num,
      fun _ ↦ ContinuousLinearMap.id_comp _,
      fun _ _ ↦ by rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id],
      fun t s hst ↦ ?_, fun t s _ ↦ ?_⟩
  · have hb := norm_comp_conjProj_le_of_ratio hμ hK hKS (fun _ ↦ ContinuousLinearMap.id ℝ E)
      (hfwd t s hst) (growthWeight_le_mul_ratio_of_le hμ hε hst)
    rwa [conjProj_id] at hb
  · rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero, growthWeight_zero_exp]
    have hdiv := div_pos (hμ.pos t) (hμ.pos s); positivity

/-- One-sided dichotomy transfer when $P \equiv 0$: only $3\varepsilon < \beta - \nu$ is needed,
yielding projection $Q \equiv 0$ and parameters
$(\max(1, K M^2), -1, \beta - \varepsilon, 0, \nu + 2\varepsilon)$. -/
theorem hasTwoSidedMuDichotomyWith_zero_of_isKinematicallySimilarWith {Φ Ψ : ℝ → ℝ → E →L[ℝ] E}
    {S : ℝ → E ≃L[ℝ] E} {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {K α β θ ν ε M : ℝ}
    (hdich : HasTwoSidedMuDichotomyWith Φ 0 μ K α β θ ν)
    (hKS : IsKinematicallySimilarWith Φ Ψ S μ ε M) (hε_lt : 3 * ε < β - ν) :
    HasTwoSidedMuDichotomyWith Ψ 0 μ (max 1 (K * M ^ 2)) (-1) (β - ε) 0 (ν + 2 * ε) := by
  rcases hasTwoSidedMuDichotomyWith_iff.mp hdich with ⟨hK, -, -, -, hν, -, -, -, -, -, hbwd⟩
  have hε := hKS.lyapunov.eps_nonneg
  refine hasTwoSidedMuDichotomyWith_iff.mpr
    ⟨le_max_left _ _, by norm_num, by linarith, le_rfl, by linarith, by norm_num, by linarith,
      fun _ ↦ ContinuousLinearMap.zero_comp _, fun _ _ ↦ by simp,
      fun t s _ ↦ ?_, fun t s hts ↦ ?_⟩
  · rw [Pi.zero_apply, ContinuousLinearMap.comp_zero, norm_zero, growthWeight_zero_exp]
    have hdiv := div_pos (hμ.pos t) (hμ.pos s); positivity
  · have hb := norm_comp_conjProj_le_of_ratio hμ hK hKS
      (fun r ↦ ContinuousLinearMap.id ℝ E - (0 : ℝ → E →L[ℝ] E) r) (hbwd t s hts)
      (growthWeight_le_mul_ratio_of_ge hμ hε hts)
    rw [← id_sub_conjProj, conjProj_zero, Pi.zero_apply] at hb
    simpa only [Pi.zero_apply, sub_eq_add_neg β ε] using hb

private lemma hasTwoSidedMuDichotomy_of_uniform {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hdich : HasTwoSidedMuDichotomy Φ μ)
    (hKS : IsUniformlyKinematicallySimilar Φ Ψ μ) : HasTwoSidedMuDichotomy Ψ μ := by
  obtain ⟨P, K, α, β, θ, ν, hd⟩ := hdich; obtain ⟨S, M, hSM⟩ := hKS
  have hdom := (hasTwoSidedMuDichotomyWith_iff.mp hd).2.2.2.2.2
  exact ⟨conjProj S P, _, _, _, _, _, hd.of_three_mul_lt hμ hSM
    (lt_min_iff.mpr ⟨by linarith [hdom.1], by linarith [hdom.2.1]⟩)⟩

/-- Equivalence of `HasTwoSidedMuDichotomy` under uniform kinematic similarity. -/
theorem HasTwoSidedMuDichotomy.iff_of_isUniformlyKinematicallySimilar {Φ Ψ : ℝ → ℝ → E →L[ℝ] E}
    {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (hKS : IsUniformlyKinematicallySimilar Φ Ψ μ) :
    HasTwoSidedMuDichotomy Φ μ ↔ HasTwoSidedMuDichotomy Ψ μ :=
  ⟨fun h ↦ hasTwoSidedMuDichotomy_of_uniform hμ h hKS,
   fun h ↦ hasTwoSidedMuDichotomy_of_uniform hμ h hKS.symm⟩

private lemma hasUniformTwoSidedMuDichotomy_of_uniform {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hdich : HasUniformTwoSidedMuDichotomy Φ μ)
    (hKS : IsUniformlyKinematicallySimilar Φ Ψ μ) : HasUniformTwoSidedMuDichotomy Ψ μ := by
  obtain ⟨P, K, α, β, hd⟩ := hdich; obtain ⟨S, M, hSM⟩ := hKS
  have hdom := (hasTwoSidedMuDichotomyWith_iff.mp hd).2.2.2.2.2
  exact ⟨conjProj S P, max 1 (K * M ^ 2), α, β, by
    simpa using hd.of_three_mul_lt hμ hSM
      (lt_min_iff.mpr ⟨by linarith [hdom.1], by linarith [hdom.2.1]⟩)⟩

/-- Equivalence of `HasUniformTwoSidedMuDichotomy` under uniform kinematic similarity. -/
theorem HasUniformTwoSidedMuDichotomy.iff_of_isUniformlyKinematicallySimilar
    {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    (hKS : IsUniformlyKinematicallySimilar Φ Ψ μ) :
    HasUniformTwoSidedMuDichotomy Φ μ ↔ HasUniformTwoSidedMuDichotomy Ψ μ :=
  ⟨fun h ↦ hasUniformTwoSidedMuDichotomy_of_uniform hμ h hKS,
   fun h ↦ hasUniformTwoSidedMuDichotomy_of_uniform hμ h hKS.symm⟩

private lemma hasSlowTwoSidedMuDichotomy_of_uniform {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hdich : HasSlowTwoSidedMuDichotomy Φ μ)
    (hKS : IsUniformlyKinematicallySimilar Φ Ψ μ) : HasSlowTwoSidedMuDichotomy Ψ μ := by
  obtain ⟨P, K, α, β, θ, ν, hd⟩ := hdich; obtain ⟨S, M, hSM⟩ := hKS
  rcases hasSlowTwoSidedMuDichotomyWith_iff.mp hd with
    ⟨hK, hα, hβ, hθ, hν, hidem, hcomm, hfwd, hbwd⟩
  refine ⟨conjProj S P, max 1 (K * M ^ 2), α, β, θ, ν, hasSlowTwoSidedMuDichotomyWith_iff.mpr
    ⟨le_max_left _ _, hα, hβ, hθ, hν, fun t ↦ isIdempotentElem_conjProj S (hidem t),
      intertwine_conjProj hSM hcomm, fun t s hst ↦ ?_, fun t s hts ↦ ?_⟩⟩
  · simpa only [add_zero, mul_zero] using
      norm_comp_conjProj_le_of_ratio (c := 0) hμ hK hSM P (hfwd t s hst) (by simp)
  · have hb := norm_comp_conjProj_le_of_ratio (c := 0) hμ hK hSM
      (fun r ↦ ContinuousLinearMap.id ℝ E - P r) (hbwd t s hts) (by simp)
    rw [← id_sub_conjProj] at hb; simpa only [add_zero, mul_zero] using hb

/-- Equivalence of `HasSlowTwoSidedMuDichotomy` under uniform kinematic similarity. -/
theorem HasSlowTwoSidedMuDichotomy.iff_of_isUniformlyKinematicallySimilar
    {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    (hKS : IsUniformlyKinematicallySimilar Φ Ψ μ) :
    HasSlowTwoSidedMuDichotomy Φ μ ↔ HasSlowTwoSidedMuDichotomy Ψ μ :=
  ⟨fun h ↦ hasSlowTwoSidedMuDichotomy_of_uniform hμ h hKS,
   fun h ↦ hasSlowTwoSidedMuDichotomy_of_uniform hμ h hKS.symm⟩

/-- Invariance of `twoSidedNonuniformResolvent` under uniform kinematic similarity. -/
theorem twoSidedNonuniformResolvent_eq_of_isUniformlyKinematicallySimilar
    {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    (hKS : IsUniformlyKinematicallySimilar Φ Ψ μ) :
    twoSidedNonuniformResolvent Φ μ = twoSidedNonuniformResolvent Ψ μ :=
  Set.ext fun γ ↦ by simp only [mem_twoSidedNonuniformResolvent_iff,
    HasTwoSidedMuDichotomy.iff_of_isUniformlyKinematicallySimilar hμ (hKS.shifted γ)]

/-- Invariance of `twoSidedNonuniformSpectrum` under uniform kinematic similarity. -/
theorem twoSidedNonuniformSpectrum_eq_of_isUniformlyKinematicallySimilar
    {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    (hKS : IsUniformlyKinematicallySimilar Φ Ψ μ) :
    twoSidedNonuniformSpectrum Φ μ = twoSidedNonuniformSpectrum Ψ μ := by
  rw [twoSidedNonuniformSpectrum_eq_compl, twoSidedNonuniformSpectrum_eq_compl,
    twoSidedNonuniformResolvent_eq_of_isUniformlyKinematicallySimilar hμ hKS]

/-- Invariance of `twoSidedUniformResolvent` under uniform kinematic similarity. -/
theorem twoSidedUniformResolvent_eq_of_isUniformlyKinematicallySimilar
    {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    (hKS : IsUniformlyKinematicallySimilar Φ Ψ μ) :
    twoSidedUniformResolvent Φ μ = twoSidedUniformResolvent Ψ μ :=
  Set.ext fun γ ↦ by simp only [mem_twoSidedUniformResolvent_iff,
    HasUniformTwoSidedMuDichotomy.iff_of_isUniformlyKinematicallySimilar hμ (hKS.shifted γ)]

/-- Invariance of `twoSidedUniformSpectrum` under uniform kinematic similarity. -/
theorem twoSidedUniformSpectrum_eq_of_isUniformlyKinematicallySimilar
    {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    (hKS : IsUniformlyKinematicallySimilar Φ Ψ μ) :
    twoSidedUniformSpectrum Φ μ = twoSidedUniformSpectrum Ψ μ := by
  rw [twoSidedUniformSpectrum_eq_compl, twoSidedUniformSpectrum_eq_compl,
    twoSidedUniformResolvent_eq_of_isUniformlyKinematicallySimilar hμ hKS]

/-- Invariance of `slowNonuniformSpectrum` under uniform kinematic similarity. -/
theorem slowNonuniformSpectrum_eq_of_isUniformlyKinematicallySimilar
    {Φ Ψ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    (hKS : IsUniformlyKinematicallySimilar Φ Ψ μ) :
    slowNonuniformSpectrum Φ μ = slowNonuniformSpectrum Ψ μ :=
  Set.ext fun γ ↦ by simp only [mem_slowNonuniformSpectrum_iff,
    HasSlowTwoSidedMuDichotomy.iff_of_isUniformlyKinematicallySimilar hμ (hKS.shifted γ)]
end ShiftAndDichotomyTransfer

/-! ### 4. Positive and `[Nontrivial]` negative witnesses -/

section Witnesses
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponential scalar-multiplication equivalence $x \mapsto e^{c t} x$ on $E$, with inverse
$x \mapsto e^{-c t} x$. -/
noncomputable def expScaleEquiv (c t : ℝ) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse
    (Real.exp (c * t) • ContinuousLinearMap.id ℝ E)
    (Real.exp (-(c * t)) • ContinuousLinearMap.id ℝ E)
    (fun x ↦ by simp [smul_smul, ← Real.exp_add]) (fun x ↦ by simp [smul_smul, ← Real.exp_add])

lemma expScaleEquiv_def (c t : ℝ) :
    expScaleEquiv (E := E) c t = ContinuousLinearEquiv.equivOfInverse
      (Real.exp (c * t) • ContinuousLinearMap.id ℝ E)
      (Real.exp (-(c * t)) • ContinuousLinearMap.id ℝ E)
      (fun x ↦ by simp [smul_smul, ← Real.exp_add])
      (fun x ↦ by simp [smul_smul, ← Real.exp_add]) := rfl

@[simp, grind =] lemma expScaleEquiv_apply (c t : ℝ) (x : E) :
    expScaleEquiv c t x = Real.exp (c * t) • x := rfl

@[simp, grind =] lemma expScaleEquiv_symm_apply (c t : ℝ) (x : E) :
    (expScaleEquiv c t).symm x = Real.exp (-(c * t)) • x := rfl

@[simp, grind =] lemma coe_expScaleEquiv (c t : ℝ) :
    (expScaleEquiv (E := E) c t : E →L[ℝ] E) = Real.exp (c * t) • ContinuousLinearMap.id ℝ E := rfl

@[simp, grind =] lemma coe_expScaleEquiv_symm (c t : ℝ) :
    ((expScaleEquiv (E := E) c t).symm : E →L[ℝ] E) =
      Real.exp (-(c * t)) • ContinuousLinearMap.id ℝ E := rfl

/-- Positive witness: on any real normed space $E$, `expScaleEquiv 1` ($S(t) = e^t \mathrm{Id}$)
witnesses `IsKinematicallySimilarWith` between `expContractionEvol` and
`shiftedEvol expContractionEvol Real.exp 1` with $(\varepsilon, M) = (1, 1)$. -/
theorem isKinematicallySimilarWith_expContractionEvol_shifted :
    IsKinematicallySimilarWith (expContractionEvol (X := E))
      (shiftedEvol (expContractionEvol (X := E)) Real.exp 1) (expScaleEquiv 1) Real.exp 1 1 := by
  refine ⟨⟨zero_le_one, zero_lt_one, fun t ↦ ?_, fun t ↦ ?_⟩, fun t s ↦ ?_⟩
  · rw [coe_expScaleEquiv, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), one_mul,
      growthWeight_exp, one_mul, one_mul]
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (Real.exp_le_exp.mpr (le_abs_self t))
  · rw [coe_expScaleEquiv_symm, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), one_mul,
      growthWeight_exp, one_mul, one_mul]
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (Real.exp_le_exp.mpr (neg_le_abs t))
  · ext x; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      expScaleEquiv_apply, one_mul, expContractionEvol_apply, shiftedEvol_apply,
      ← Real.exp_sub, ← Real.exp_mul, mul_neg_one, smul_smul, ← Real.exp_add]; congr 2; ring

/-- Negative witness: on any nontrivial real normed space $E$, `expContractionEvol` and the
constant identity family `fun _ _ ↦ Id` are not uniformly kinematically similar with respect to
`Real.exp`. -/
theorem not_isUniformlyKinematicallySimilar_expContractionEvol_id [Nontrivial E] :
    ¬ IsUniformlyKinematicallySimilar (expContractionEvol (X := E))
      (fun _ _ ↦ ContinuousLinearMap.id ℝ E) Real.exp := by
  intro hKS
  have hspec := twoSidedNonuniformSpectrum_eq_of_isUniformlyKinematicallySimilar
    isTwoSidedGrowthRate_exp hKS
  have h0 : (0 : ℝ) ∈ twoSidedNonuniformSpectrum (expContractionEvol (X := E)) Real.exp := by
    rw [hspec]; exact zero_mem_twoSidedNonuniformSpectrum_id isTwoSidedGrowthRate_exp
  have hsh0 : shiftedEvol (expContractionEvol (X := E)) Real.exp 0 =
      expContractionEvol (X := E) := by
    ext t s x; simp [shiftedEvol_apply]
  rw [mem_twoSidedNonuniformSpectrum_iff, hsh0] at h0
  exact h0 ⟨fun _ ↦ ContinuousLinearMap.id ℝ E, 1, -1, 1, 0, 0,
    hasTwoSidedMuDichotomyWith_expContractionEvol⟩
end Witnesses

end Dynamics
