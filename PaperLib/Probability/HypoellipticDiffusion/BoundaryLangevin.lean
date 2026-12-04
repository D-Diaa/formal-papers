module

public import PaperLib.Probability.HypoellipticDiffusion.GaussianSteinFisher
public import PaperLib.Probability.HypoellipticDiffusion.HormanderCondition

/-!
# Boundary-Driven Langevin–Hamiltonian Diffusions and Coupled Harmonic Chains

This module formalizes boundary-driven Langevin–Hamiltonian diffusions on $\iota \to \mathbb{R}$
coupled to Ornstein–Uhlenbeck baths at distinct coordinates $i_- \ne i_+$ ($T_-, T_+ > 0$) with
conservative bulk fields and boundary forcing. We prove generator smoothness and polynomial growth,
Stratonovich generator agreement, dissipation nonnegativity and Fisher bounds, stationary and NESS
specifications, and hypoellipticity/obstruction theorems on two-bath and three-site chains.

## Main declarations

- `ProbabilityTheory.BoundaryLangevinDiffusion`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.IsHypoelliptic`: boundary-driven
  Langevin–Hamiltonian diffusion structure and parabolic hypoellipticity mixin class.
- `ProbabilityTheory.IsGeneratorStationaryMeasure`, `ProbabilityTheory.IsStationaryLangevinNESS`:
  generator-stationary probability measures and smooth stationary non-equilibrium states.
- `ProbabilityTheory.BoundaryLangevinDiffusion.contDiff_generatorAt`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.hasPolynomialGrowth_generatorAt`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.stratonovichDiffusionOp_eq_generatorAt`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.totalDissipation_nonneg`: generator regularity,
  polynomial growth, Stratonovich equivalence, and dissipation bounds.
- `ProbabilityTheory.twoBathLangevin`, `ProbabilityTheory.threeSiteHarmonicDrift`,
  `ProbabilityTheory.threeSiteHarmonicLangevin`, `ProbabilityTheory.decoupledThreeSiteLangevin`:
  step-$0$ two-bath diffusion, step-$1$ hypoelliptic three-site coupled harmonic chain, and
  non-hypoelliptic decoupled three-site chain.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace ProbabilityTheory

section Helpers

/-- Identification $\mathcal{I}_{i, \nu}(f) = \mathcal{D}_{e_i, \nu}(f)$ of coordinate Fisher
information with directional Dirichlet dissipation along the constant basis field `Pi.single i 1`.
-/
theorem coordFisherInfo_eq_dirichletDissipation {ι : Type*} [DecidableEq ι] (i : ι)
    (ν : Measure (ι → ℝ)) (f : (ι → ℝ) → ℝ) :
    coordFisherInfo i ν f = dirichletDissipation (fun _ ↦ Pi.single i 1) ν f := by
  simp_rw [coordFisherInfo_apply, dirichletDissipation_apply, coordPartial_apply, vecFieldAct_apply]

private lemma hasPolynomialGrowth_vecFieldAct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {F : E → ℝ} (hV : HasPolynomialGrowth V)
    (hF : IsAdmissibleObservable F) : HasPolynomialGrowth (vecFieldAct V F) := by
  rw [← hasPolynomialGrowth_norm_iff] at hV
  rw [isAdmissibleObservable_iff] at hF; rcases hF with ⟨hcF, _, hd1F, _⟩
  refine HasPolynomialGrowth.of_le (hd1F.mul hV) fun x ↦ ?_
  rw [vecFieldAct_eq_fderiv V ((hcF.differentiable (by simp)) x)]
  exact (fderiv ℝ F x).le_opNorm (V x)

private lemma hasPolynomialGrowth_vecFieldAct_self {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → E} {F : E → ℝ} (hcV : ContDiff ℝ ∞ V)
    (hV : HasPolynomialGrowth V) (hdV : HasPolynomialGrowth (fderiv ℝ V))
    (hF : IsAdmissibleObservable F) : HasPolynomialGrowth (vecFieldAct V (vecFieldAct V F)) := by
  rw [← hasPolynomialGrowth_norm_iff] at hV hdV
  rw [isAdmissibleObservable_iff] at hF; rcases hF with ⟨hcF, _, hd1F, hd2F⟩
  have hdfF : Differentiable ℝ (fderiv ℝ F) :=
    (hcF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hdfV : Differentiable ℝ V := hcV.differentiable (by simp)
  have hVF_eq : vecFieldAct V F = fun y ↦ fderiv ℝ F y (V y) :=
    funext fun y ↦ vecFieldAct_eq_fderiv V ((hcF.differentiable (by simp)) y)
  refine HasPolynomialGrowth.of_le ((hd1F.mul (hdV.mul hV)).add (hd2F.mul (hV.mul hV))) fun x ↦ ?_
  rw [hVF_eq, vecFieldAct_eq_fderiv V ((hdfF x).clm_apply (hdfV x)),
    fderiv_clm_apply (hdfF x) (hdfV x)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  have hb1 : |fderiv ℝ (fderiv ℝ F) x (V x) (V x)| ≤
      ‖fderiv ℝ (fderiv ℝ F) x‖ * (‖V x‖ * ‖V x‖) :=
    ((fderiv ℝ (fderiv ℝ F) x (V x)).le_opNorm (V x)).trans <|
      (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ F) x).le_opNorm (V x))
        (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hb2 : |fderiv ℝ F x (fderiv ℝ V x (V x))| ≤
      ‖fderiv ℝ F x‖ * (‖fderiv ℝ V x‖ * ‖V x‖) :=
    ((fderiv ℝ F x).le_opNorm (fderiv ℝ V x (V x))).trans
      (mul_le_mul_of_nonneg_left ((fderiv ℝ V x).le_opNorm (V x)) (norm_nonneg _))
  exact (abs_add_le _ _).trans (add_le_add hb2 hb1)

private lemma coordPartial_const_mul {ι : Type*} [DecidableEq ι] (i : ι) (c : ℝ)
    (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    coordPartial i (fun y ↦ c * ψ y) x = c * coordPartial i ψ x := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]; exact deriv_const_mul_field c

private lemma vecFieldAct_eq_mul_coordPartial {ι : Type*} [Finite ι] [DecidableEq ι]
    {V : (ι → ℝ) → (ι → ℝ)} {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ} {c : ℝ} {i : ι}
    (hV : V x = c • Pi.single i 1) (hψ : DifferentiableAt ℝ ψ x) :
    vecFieldAct V ψ x = c * coordPartial i ψ x := by
  cases nonempty_fintype ι
  rw [vecFieldAct_eq_fderiv _ hψ, hV, map_smul, smul_eq_mul, coordPartial_apply,
    hψ.lineDeriv_eq_fderiv]

private lemma vecFieldAct_self_eq_sq_mul_coordPartial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : (ι → ℝ) → (ι → ℝ)} {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ} {c : ℝ} {i : ι}
    (hV : ∀ y, V y = c • Pi.single i 1) (hψ : ContDiff ℝ ∞ ψ) :
    vecFieldAct V (vecFieldAct V ψ) x = c ^ 2 * coordPartial i (coordPartial i ψ) x := by
  have h1 : vecFieldAct V ψ = fun y ↦ c * coordPartial i ψ y :=
    funext fun y ↦ vecFieldAct_eq_mul_coordPartial (hV y) ((hψ.differentiable (by simp)) y)
  have hd1 : DifferentiableAt ℝ (coordPartial i ψ) x :=
    ((contDiff_coordPartial i hψ).differentiable (by simp)) x
  rw [h1, vecFieldAct_eq_mul_coordPartial (hV x) (hd1.const_mul c),
    coordPartial_const_mul i c (coordPartial i ψ) x]; ring

end Helpers

section BoundaryLangevinStructure

/-- Boundary-driven Langevin–Hamiltonian diffusion on $\iota \to \mathbb{R}$ coupled to two
boundary Ornstein–Uhlenbeck thermostats at distinct coordinates $i_- \ne i_+$ with positive
temperatures $T_-, T_+ > 0$, conservative bulk vector fields $(X_k)_{k \in \kappa}$ with intensity
$\gamma \ge 0$, boundary thermostat intensity $\tilde{\gamma} > 0$, time-scale factor
$\alpha_{\mathrm{scale}} > 0$, $C^1$ boundary forcing $\tau_{\mathrm{ext}}(t)$ at $i_+$, and
polynomial-growth smooth conservative drift $A_0$ and bulk fields $X_k$. -/
@[ext]
structure BoundaryLangevinDiffusion (ι κ : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Time-scale factor $\alpha_{\mathrm{scale}} > 0$. -/ scale : ℝ
  /-- Bulk conservative-noise intensity $\gamma \ge 0$. -/ γ : ℝ
  /-- Boundary thermostat intensity $\tilde{\gamma} > 0$. -/ γTilde : ℝ
  /-- Left bath temperature $T_- \in \mathbb{R}_{\ge 0}$. -/ TMinus : ℝ≥0
  /-- Right bath / reference temperature $T_+ \in \mathbb{R}_{\ge 0}$. -/ TPlus : ℝ≥0
  /-- Left thermostat coordinate $i_- \in \iota$. -/ iMinus : ι
  /-- Right thermostat / forced coordinate $i_+ \in \iota$. -/ iPlus : ι
  /-- External forcing $\tau_{\mathrm{ext}} : \mathbb{R} \to \mathbb{R}$ at $i_+$. -/ τExt : ℝ → ℝ
  /-- Unforced antisymmetric drift $A_0$. -/ A₀ : (ι → ℝ) → (ι → ℝ)
  /-- Bulk conservative noise fields $X_k$. -/ X : κ → (ι → ℝ) → (ι → ℝ)
  /-- Positivity $\alpha_{\mathrm{scale}} > 0$. -/ scale_pos : 0 < scale
  /-- Nonnegativity $\gamma \ge 0$. -/ γ_nonneg : 0 ≤ γ
  /-- Positivity $\tilde{\gamma} > 0$. -/ γTilde_pos : 0 < γTilde
  /-- Non-vanishing $T_- \ne 0$. -/ TMinus_ne_zero : TMinus ≠ 0
  /-- Non-vanishing $T_+ \ne 0$. -/ TPlus_ne_zero : TPlus ≠ 0
  /-- Distinctness $i_- \ne i_+$. -/ iMinus_ne_iPlus : iMinus ≠ iPlus
  /-- $C^1$ forcing regularity. -/ contDiff_τExt : ContDiff ℝ 1 τExt
  /-- $C^\infty$ drift smoothness. -/ contDiff_A₀ : ContDiff ℝ ∞ A₀
  /-- $C^\infty$ bulk smoothness. -/ contDiff_X : ∀ k : κ, ContDiff ℝ ∞ (X k)
  /-- Energy conservation $\sum_i x_i A_0(x)_i = 0$. -/
  sum_mul_A₀_eq_zero : ∀ x : ι → ℝ, ∑ i : ι, x i * A₀ x i = 0
  /-- Divergence-free drift $\sum_i \partial_i (A_0)_i(x) = 0$. -/
  sum_coordPartial_A₀_eq_zero : ∀ x : ι → ℝ, ∑ i : ι, coordPartial i (fun y ↦ A₀ y i) x = 0
  /-- Energy conservation $\sum_i x_i X_k(x)_i = 0$. -/
  sum_mul_X_eq_zero : ∀ (k : κ) (x : ι → ℝ), ∑ i : ι, x i * X k x i = 0
  /-- Divergence-free bulk fields $\sum_i \partial_i (X_k)_i(x) = 0$. -/
  sum_coordPartial_X_eq_zero :
    ∀ (k : κ) (x : ι → ℝ), ∑ i : ι, coordPartial i (fun y ↦ X k y i) x = 0
  /-- Polynomial growth of the unforced drift $A_0$. -/
  polyGrowth_A₀ : HasPolynomialGrowth A₀
  /-- Polynomial growth of each bulk vector field $X_k$. -/
  polyGrowth_X : ∀ k : κ, HasPolynomialGrowth (X k)
  /-- Polynomial growth of each bulk differential $D X_k$. -/
  polyGrowth_fderiv_X : ∀ k : κ, HasPolynomialGrowth (fderiv ℝ (X k))

end BoundaryLangevinStructure

section BoundaryLangevinCore

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Time-dependent drift $A_t(x) = A_0(x) + \tau_{\mathrm{ext}}(t) e_{i_+}$ at time $t$. -/
noncomputable def BoundaryLangevinDiffusion.driftAt (B : BoundaryLangevinDiffusion ι κ) (t : ℝ)
    (x : ι → ℝ) : ι → ℝ := B.A₀ x + B.τExt t • Pi.single B.iPlus 1

/-- Pointwise evaluation of `BoundaryLangevinDiffusion.driftAt`. -/
@[simp, grind =] lemma BoundaryLangevinDiffusion.driftAt_apply (B : BoundaryLangevinDiffusion ι κ)
    (t : ℝ) (x : ι → ℝ) : B.driftAt t x = B.A₀ x + B.τExt t • Pi.single B.iPlus 1 := rfl

/-- Function-level definitional equation for `BoundaryLangevinDiffusion.driftAt`. -/
lemma BoundaryLangevinDiffusion.driftAt_def (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) :
    B.driftAt t = fun x ↦ B.A₀ x + B.τExt t • Pi.single B.iPlus 1 := rfl

/-- Associated Stratonovich drift vector field $V_0^{(t)}$ at time $t \in \mathbb{R}$. -/
noncomputable def BoundaryLangevinDiffusion.stratonovichDriftAt
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) (x : ι → ℝ) : ι → ℝ :=
  B.scale • (B.driftAt t x -
    (B.γTilde / 2) • (x B.iMinus • Pi.single B.iMinus 1 + x B.iPlus • Pi.single B.iPlus 1))

/-- Pointwise evaluation of `BoundaryLangevinDiffusion.stratonovichDriftAt`. -/
@[simp, grind =] lemma BoundaryLangevinDiffusion.stratonovichDriftAt_apply
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) (x : ι → ℝ) :
    B.stratonovichDriftAt t x = B.scale • (B.driftAt t x -
      (B.γTilde / 2) • (x B.iMinus • Pi.single B.iMinus 1 + x B.iPlus • Pi.single B.iPlus 1)) := rfl

/-- Function-level definitional equation for `BoundaryLangevinDiffusion.stratonovichDriftAt`. -/
lemma BoundaryLangevinDiffusion.stratonovichDriftAt_def (B : BoundaryLangevinDiffusion ι κ)
    (t : ℝ) : B.stratonovichDriftAt t = fun x ↦ B.scale • (B.driftAt t x -
      (B.γTilde / 2) • (x B.iMinus • Pi.single B.iMinus 1 + x B.iPlus • Pi.single B.iPlus 1)) := rfl

/-- Associated Stratonovich diffusion vector fields indexed by $\kappa \oplus \mathrm{Bool}$. -/
noncomputable def BoundaryLangevinDiffusion.stratonovichDiffusion
    (B : BoundaryLangevinDiffusion ι κ) : κ ⊕ Bool → (ι → ℝ) → (ι → ℝ)
  | Sum.inl k => fun x ↦ Real.sqrt (B.scale * B.γ) • B.X k x
  | Sum.inr false => fun _ ↦ Real.sqrt (B.scale * B.γTilde * B.TMinus) • Pi.single B.iMinus 1
  | Sum.inr true => fun _ ↦ Real.sqrt (B.scale * B.γTilde * B.TPlus) • Pi.single B.iPlus 1

/-- Evaluation of `BoundaryLangevinDiffusion.stratonovichDiffusion` on a bulk noise index
`Sum.inl k`. -/
@[simp, grind =] lemma BoundaryLangevinDiffusion.stratonovichDiffusion_inl
    (B : BoundaryLangevinDiffusion ι κ) (k : κ) (x : ι → ℝ) :
    B.stratonovichDiffusion (Sum.inl k) x = Real.sqrt (B.scale * B.γ) • B.X k x := rfl

/-- Evaluation of `BoundaryLangevinDiffusion.stratonovichDiffusion` on the left-bath index
`Sum.inr false`. -/
@[simp, grind =] lemma BoundaryLangevinDiffusion.stratonovichDiffusion_inr_false
    (B : BoundaryLangevinDiffusion ι κ) (x : ι → ℝ) :
    B.stratonovichDiffusion (Sum.inr false) x =
      Real.sqrt (B.scale * B.γTilde * B.TMinus) • Pi.single B.iMinus 1 := rfl

/-- Evaluation of `BoundaryLangevinDiffusion.stratonovichDiffusion` on the right-bath index
`Sum.inr true`. -/
@[simp, grind =] lemma BoundaryLangevinDiffusion.stratonovichDiffusion_inr_true
    (B : BoundaryLangevinDiffusion ι κ) (x : ι → ℝ) :
    B.stratonovichDiffusion (Sum.inr true) x =
      Real.sqrt (B.scale * B.γTilde * B.TPlus) • Pi.single B.iPlus 1 := rfl

/-- Eliminator-form definitional equation for `BoundaryLangevinDiffusion.stratonovichDiffusion`. -/
lemma BoundaryLangevinDiffusion.stratonovichDiffusion_def (B : BoundaryLangevinDiffusion ι κ)
    (s : κ ⊕ Bool) : B.stratonovichDiffusion s =
      Sum.elim (fun k x ↦ Real.sqrt (B.scale * B.γ) • B.X k x)
        (fun b _ ↦ _root_.cond b
          (Real.sqrt (B.scale * B.γTilde * B.TPlus) • Pi.single B.iPlus 1)
          (Real.sqrt (B.scale * B.γTilde * B.TMinus) • Pi.single B.iMinus 1)) s := by
  cases s with
  | inl _ => rfl
  | inr b => cases b <;> rfl

/-- Mixin class asserting parabolic Hörmander bracket generation at every $t \in \mathbb{R}$. -/
class BoundaryLangevinDiffusion.IsHypoelliptic (B : BoundaryLangevinDiffusion ι κ) : Prop where
  /-- Parabolic Hörmander bracket generation at every time $t \in \mathbb{R}$. -/
  hormander_stratonovich :
    ∀ t : ℝ, SatisfiesHormanderCondition (B.stratonovichDriftAt t) B.stratonovichDiffusion

/-- Characterization of `BoundaryLangevinDiffusion.IsHypoelliptic` via Hörmander's condition at
every time $t \in \mathbb{R}$. -/
@[grind =] lemma BoundaryLangevinDiffusion.isHypoelliptic_iff (B : BoundaryLangevinDiffusion ι κ) :
    B.IsHypoelliptic ↔
      ∀ t : ℝ, SatisfiesHormanderCondition (B.stratonovichDriftAt t) B.stratonovichDiffusion :=
  ⟨fun h ↦ h.hormander_stratonovich, fun h ↦ ⟨h⟩⟩

/-- Nonemptiness of the coordinate index type $\iota$ of `B : BoundaryLangevinDiffusion ι κ`. -/
lemma BoundaryLangevinDiffusion.nonempty_index (B : BoundaryLangevinDiffusion ι κ) : Nonempty ι :=
  ⟨B.iMinus⟩

/-- Every `BoundaryLangevinDiffusion` lives on a nontrivial state space $\iota \to \mathbb{R}$. -/
theorem BoundaryLangevinDiffusion.nontrivial_space (B : BoundaryLangevinDiffusion ι κ) :
    Nontrivial (ι → ℝ) := ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ zero_ne_one (congr_fun h B.iMinus)⟩⟩

/-- Smoothness ($C^\infty$) of `B.driftAt t` at every time $t \in \mathbb{R}$. -/
lemma BoundaryLangevinDiffusion.contDiff_driftAt (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) :
    ContDiff ℝ ∞ (B.driftAt t) := B.contDiff_A₀.add contDiff_const

/-- Smoothness ($C^\infty$) of `B.stratonovichDriftAt t` at every time $t \in \mathbb{R}$. -/
lemma BoundaryLangevinDiffusion.contDiff_stratonovichDriftAt (B : BoundaryLangevinDiffusion ι κ)
    (t : ℝ) : ContDiff ℝ ∞ (B.stratonovichDriftAt t) := by
  rw [BoundaryLangevinDiffusion.stratonovichDriftAt_def]
  let pm : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj B.iMinus
  let pp : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj B.iPlus
  exact (contDiff_const (c := B.scale)).smul ((B.contDiff_driftAt t).sub
    ((contDiff_const (c := B.γTilde / 2)).smul
      ((pm.contDiff.smul contDiff_const).add (pp.contDiff.smul contDiff_const))))

/-- Smoothness ($C^\infty$) of each Stratonovich diffusion field `B.stratonovichDiffusion s`. -/
lemma BoundaryLangevinDiffusion.contDiff_stratonovichDiffusion (B : BoundaryLangevinDiffusion ι κ)
    (s : κ ⊕ Bool) : ContDiff ℝ ∞ (B.stratonovichDiffusion s) := by
  cases s with
  | inl k => exact (contDiff_const (c := Real.sqrt (B.scale * B.γ))).smul (B.contDiff_X k)
  | inr b => cases b <;> exact contDiff_const

namespace BoundaryLangevinDiffusion

/-- For every hypoelliptic `B : BoundaryLangevinDiffusion ι κ` and time $t \in \mathbb{R}$,
`(B.stratonovichDriftAt t, B.stratonovichDiffusion)` satisfies `IsHormanderDiffusion`. -/
instance instIsHormanderDiffusionStratonovich
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic] (t : ℝ) :
    IsHormanderDiffusion (B.stratonovichDriftAt t) B.stratonovichDiffusion where
  contDiff_drift := B.contDiff_stratonovichDriftAt t
  contDiff_diffusion := B.contDiff_stratonovichDiffusion
  hormander := BoundaryLangevinDiffusion.IsHypoelliptic.hormander_stratonovich t

end BoundaryLangevinDiffusion

end BoundaryLangevinCore

section BoundaryLangevinFintypeNoise

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Unscaled Markov generator $L_0^{(t)}$ at time $t \in \mathbb{R}$. -/
noncomputable def BoundaryLangevinDiffusion.unscaledGeneratorAt (B : BoundaryLangevinDiffusion ι κ)
    (t : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  vecFieldAct (B.driftAt t) F x +
    (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) x +
    (B.γTilde / 2) * (coordOrnsteinUhlenbeck B.iMinus B.TMinus F x +
      coordOrnsteinUhlenbeck B.iPlus B.TPlus F x)

/-- Pointwise evaluation of `BoundaryLangevinDiffusion.unscaledGeneratorAt`. -/
@[simp, grind =] lemma BoundaryLangevinDiffusion.unscaledGeneratorAt_apply
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    B.unscaledGeneratorAt t F x = vecFieldAct (B.driftAt t) F x +
      (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) x +
      (B.γTilde / 2) * (coordOrnsteinUhlenbeck B.iMinus B.TMinus F x +
        coordOrnsteinUhlenbeck B.iPlus B.TPlus F x) := rfl

/-- Function-level definitional equation for `BoundaryLangevinDiffusion.unscaledGeneratorAt`. -/
lemma BoundaryLangevinDiffusion.unscaledGeneratorAt_def (B : BoundaryLangevinDiffusion ι κ)
    (t : ℝ) : B.unscaledGeneratorAt t = fun F x ↦ vecFieldAct (B.driftAt t) F x +
      (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) x +
      (B.γTilde / 2) * (coordOrnsteinUhlenbeck B.iMinus B.TMinus F x +
        coordOrnsteinUhlenbeck B.iPlus B.TPlus F x) := rfl

/-- Rescaled Markov generator $(L^{(t)} F)(x) = \alpha_{\mathrm{scale}} (L_0^{(t)} F)(x)$. -/
noncomputable def BoundaryLangevinDiffusion.generatorAt (B : BoundaryLangevinDiffusion ι κ) (t : ℝ)
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := B.scale * B.unscaledGeneratorAt t F x

/-- Pointwise evaluation of `BoundaryLangevinDiffusion.generatorAt`. -/
@[simp, grind =] lemma BoundaryLangevinDiffusion.generatorAt_apply
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    B.generatorAt t F x = B.scale * B.unscaledGeneratorAt t F x := rfl

/-- Function-level definitional equation for `BoundaryLangevinDiffusion.generatorAt`. -/
lemma BoundaryLangevinDiffusion.generatorAt_def (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) :
    B.generatorAt t = fun F x ↦ B.scale * B.unscaledGeneratorAt t F x := rfl

/-- Total entropy-dissipation functional $\mathcal{E}_{\mathrm{diss}}(f)$ under $\nu_{T_+}$. -/
noncomputable def BoundaryLangevinDiffusion.totalDissipation (B : BoundaryLangevinDiffusion ι κ)
    (f : (ι → ℝ) → ℝ) : ℝ :=
  B.γ * ∑ k : κ, dirichletDissipation (B.X k) (gaussianRefMeasure ι B.TPlus) f +
    B.γTilde * (B.TMinus : ℝ) * tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus f +
    B.γTilde * (B.TPlus : ℝ) * coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) f

/-- Evaluation of `BoundaryLangevinDiffusion.totalDissipation` at a density `f`. -/
@[simp, grind =] lemma BoundaryLangevinDiffusion.totalDissipation_apply
    (B : BoundaryLangevinDiffusion ι κ) (f : (ι → ℝ) → ℝ) : B.totalDissipation f =
      B.γ * ∑ k : κ, dirichletDissipation (B.X k) (gaussianRefMeasure ι B.TPlus) f +
        B.γTilde * (B.TMinus : ℝ) * tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus f +
        B.γTilde * (B.TPlus : ℝ) * coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) f := rfl

/-- Function-level definitional equation for `BoundaryLangevinDiffusion.totalDissipation`. -/
lemma BoundaryLangevinDiffusion.totalDissipation_def (B : BoundaryLangevinDiffusion ι κ) :
    B.totalDissipation = fun f ↦
      B.γ * ∑ k : κ, dirichletDissipation (B.X k) (gaussianRefMeasure ι B.TPlus) f +
        B.γTilde * (B.TMinus : ℝ) * tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus f +
        B.γTilde * (B.TPlus : ℝ) * coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) f := rfl

/-- Generator-stationary probability measure for `B` at time $0$ on admissible observables. -/
def IsGeneratorStationaryMeasure (B : BoundaryLangevinDiffusion ι κ) (ν : Measure (ι → ℝ)) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ {F : (ι → ℝ) → ℝ}, IsAdmissibleObservable F →
    Integrable (B.generatorAt 0 F) ν ∧ ∫ x, B.generatorAt 0 F x ∂ν = 0

/-- Definitional characterization of `ProbabilityTheory.IsGeneratorStationaryMeasure`. -/
@[simp, grind =] lemma isGeneratorStationaryMeasure_iff (B : BoundaryLangevinDiffusion ι κ)
    (ν : Measure (ι → ℝ)) : IsGeneratorStationaryMeasure B ν ↔ IsProbabilityMeasure ν ∧
      ∀ {F : (ι → ℝ) → ℝ}, IsAdmissibleObservable F →
        Integrable (B.generatorAt 0 F) ν ∧ ∫ x, B.generatorAt 0 F x ∂ν = 0 := Iff.rfl

/-- Smooth stationary non-equilibrium state (NESS) specification for `B` at time $0$ relative to
`gaussianRefMeasure ι B.TPlus` with smooth positive density, finite dissipation, and generator
stationarity. -/
def IsStationaryLangevinNESS (B : BoundaryLangevinDiffusion ι κ) (μ_ss : Measure (ι → ℝ))
    (f_ss : (ι → ℝ) → ℝ) : Prop :=
  IsProbabilityMeasure μ_ss ∧ ContDiff ℝ ∞ f_ss ∧ (∀ x, 0 < f_ss x) ∧
    ∫ x, f_ss x ∂(gaussianRefMeasure ι B.TPlus) = 1 ∧
    μ_ss = (gaussianRefMeasure ι B.TPlus).withDensity (fun x ↦ ENNReal.ofReal (f_ss x)) ∧
    (∀ {F : (ι → ℝ) → ℝ}, Continuous F → HasPolynomialGrowth F → Integrable F μ_ss ∧
      Integrable (fun x ↦ F x * f_ss x) (gaussianRefMeasure ι B.TPlus) ∧
      ∫ x, F x ∂μ_ss = ∫ x, F x * f_ss x ∂(gaussianRefMeasure ι B.TPlus)) ∧
    Integrable (fun x ↦ (coordPartial B.iPlus f_ss x) ^ 2 / f_ss x)
      (gaussianRefMeasure ι B.TPlus) ∧
    (∀ (k : κ), Integrable (fun x ↦ (vecFieldAct (B.X k) f_ss x) ^ 2 / f_ss x)
      (gaussianRefMeasure ι B.TPlus)) ∧
    Integrable (fun x ↦
      (coordPartial B.iMinus (fun y ↦ f_ss y / gaussianRefRatio ι B.TMinus B.TPlus y) x) ^ 2 /
        (f_ss x / gaussianRefRatio ι B.TMinus B.TPlus x)) (gaussianRefMeasure ι B.TMinus) ∧
    (∀ {F : (ι → ℝ) → ℝ}, IsAdmissibleObservable F → ∫ x, B.generatorAt 0 F x ∂μ_ss = 0)

/-- Definitional characterization of `ProbabilityTheory.IsStationaryLangevinNESS`. -/
@[simp, grind =] lemma isStationaryLangevinNESS_iff (B : BoundaryLangevinDiffusion ι κ)
    (μ_ss : Measure (ι → ℝ)) (f_ss : (ι → ℝ) → ℝ) : IsStationaryLangevinNESS B μ_ss f_ss ↔
      IsProbabilityMeasure μ_ss ∧ ContDiff ℝ ∞ f_ss ∧ (∀ x, 0 < f_ss x) ∧
        ∫ x, f_ss x ∂(gaussianRefMeasure ι B.TPlus) = 1 ∧
        μ_ss = (gaussianRefMeasure ι B.TPlus).withDensity (fun x ↦ ENNReal.ofReal (f_ss x)) ∧
        (∀ {F : (ι → ℝ) → ℝ}, Continuous F → HasPolynomialGrowth F → Integrable F μ_ss ∧
          Integrable (fun x ↦ F x * f_ss x) (gaussianRefMeasure ι B.TPlus) ∧
          ∫ x, F x ∂μ_ss = ∫ x, F x * f_ss x ∂(gaussianRefMeasure ι B.TPlus)) ∧
        Integrable (fun x ↦ (coordPartial B.iPlus f_ss x) ^ 2 / f_ss x)
          (gaussianRefMeasure ι B.TPlus) ∧
        (∀ (k : κ), Integrable (fun x ↦ (vecFieldAct (B.X k) f_ss x) ^ 2 / f_ss x)
          (gaussianRefMeasure ι B.TPlus)) ∧
        Integrable (fun x ↦
          (coordPartial B.iMinus (fun y ↦ f_ss y / gaussianRefRatio ι B.TMinus B.TPlus y) x) ^ 2 /
            (f_ss x / gaussianRefRatio ι B.TMinus B.TPlus x)) (gaussianRefMeasure ι B.TMinus) ∧
        (∀ {F : (ι → ℝ) → ℝ}, IsAdmissibleObservable F → ∫ x, B.generatorAt 0 F x ∂μ_ss = 0) :=
  Iff.rfl

/-- Smoothness ($C^\infty$) of `B.unscaledGeneratorAt t F` for smooth $F$. -/
theorem BoundaryLangevinDiffusion.contDiff_unscaledGeneratorAt (B : BoundaryLangevinDiffusion ι κ)
    (t : ℝ) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (B.unscaledGeneratorAt t F) := by
  have hdr := contDiff_vecFieldAct (B.contDiff_driftAt t) hF
  have hbulk : ContDiff ℝ ∞ (fun x ↦ ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) x) :=
    ContDiff.sum fun k _ ↦ contDiff_vecFieldAct (B.contDiff_X k)
      (contDiff_vecFieldAct (B.contDiff_X k) hF)
  have hou : ∀ (i : ι) (T : ℝ), ContDiff ℝ ∞ (coordOrnsteinUhlenbeck i T F) := fun i T ↦ by
    let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    rw [coordOrnsteinUhlenbeck_def]
    exact (contDiff_const.mul (contDiff_coordPartial i (contDiff_coordPartial i hF))).sub
      (pr.contDiff.mul (contDiff_coordPartial i hF))
  exact (hdr.add (contDiff_const.mul hbulk)).add
    (contDiff_const.mul ((hou B.iMinus B.TMinus).add (hou B.iPlus B.TPlus)))

/-- Smoothness ($C^\infty$) of `B.generatorAt t F` for smooth $F$. -/
theorem BoundaryLangevinDiffusion.contDiff_generatorAt (B : BoundaryLangevinDiffusion ι κ) (t : ℝ)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (B.generatorAt t F) :=
  contDiff_const.mul (B.contDiff_unscaledGeneratorAt t hF)

/-- Continuity of `B.generatorAt t F` for every $F \in C^\infty(\iota \to \mathbb{R})$. -/
theorem BoundaryLangevinDiffusion.continuous_generatorAt (B : BoundaryLangevinDiffusion ι κ) (t : ℝ)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) : Continuous (B.generatorAt t F) :=
  (B.contDiff_generatorAt t hF).continuous

/-- Polynomial growth of `B.unscaledGeneratorAt t F` for every admissible observable $F$. -/
theorem BoundaryLangevinDiffusion.hasPolynomialGrowth_unscaledGeneratorAt
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    HasPolynomialGrowth (B.unscaledGeneratorAt t F) := by
  have hp_drift : HasPolynomialGrowth (B.driftAt t) :=
    B.polyGrowth_A₀.add (hasPolynomialGrowth_const _)
  have hdr := hasPolynomialGrowth_vecFieldAct hp_drift hF
  have hbulk := HasPolynomialGrowth.finsetSum Finset.univ fun k _ ↦
    hasPolynomialGrowth_vecFieldAct_self (B.contDiff_X k) (B.polyGrowth_X k)
      (B.polyGrowth_fderiv_X k) hF
  have hou : ∀ (i : ι) (T : ℝ), HasPolynomialGrowth (coordOrnsteinUhlenbeck i T F) := fun i T ↦ by
    obtain ⟨_, hp1, _, hp2⟩ := hF.coordPartial_contDiff_and_poly i
    rw [coordOrnsteinUhlenbeck_def]; exact (hp2.const_mul T).sub (hp1.eval_mul i)
  exact (hdr.add (hbulk.const_mul (B.γ / 2))).add
    (((hou B.iMinus B.TMinus).add (hou B.iPlus B.TPlus)).const_mul (B.γTilde / 2))

/-- Polynomial growth of `B.generatorAt t F` for every admissible observable $F$. -/
theorem BoundaryLangevinDiffusion.hasPolynomialGrowth_generatorAt
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    HasPolynomialGrowth (B.generatorAt t F) :=
  (B.hasPolynomialGrowth_unscaledGeneratorAt t hF).const_mul B.scale

/-- Exact pointwise agreement between
`stratonovichDiffusionOp (B.stratonovichDriftAt t) B.stratonovichDiffusion` and `B.generatorAt t`
on every smooth observable $F \in C^\infty(\iota \to \mathbb{R})$. -/
theorem BoundaryLangevinDiffusion.stratonovichDiffusionOp_eq_generatorAt
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (x : ι → ℝ) :
    stratonovichDiffusionOp (B.stratonovichDriftAt t) B.stratonovichDiffusion F x =
      B.generatorAt t F x := by
  have hdF : Differentiable ℝ F := hF.differentiable (by simp)
  have hdr : vecFieldAct (B.stratonovichDriftAt t) F x =
      B.scale * (vecFieldAct (B.driftAt t) F x -
        (B.γTilde / 2) * (x B.iMinus * coordPartial B.iMinus F x +
          x B.iPlus * coordPartial B.iPlus F x)) := by
    rw [vecFieldAct_eq_fderiv _ (hdF x), vecFieldAct_eq_fderiv _ (hdF x),
      BoundaryLangevinDiffusion.stratonovichDriftAt_apply, coordPartial_apply, coordPartial_apply,
      (hdF x).lineDeriv_eq_fderiv, (hdF x).lineDeriv_eq_fderiv]
    simp only [map_smul, map_sub, map_add, smul_eq_mul]
  have hbulk_k : ∀ k : κ,
      vecFieldAct (B.stratonovichDiffusion (Sum.inl k))
        (vecFieldAct (B.stratonovichDiffusion (Sum.inl k)) F) x =
        (B.scale * B.γ) * vecFieldAct (B.X k) (vecFieldAct (B.X k) F) x := fun k ↦ by
    set c : ℝ := Real.sqrt (B.scale * B.γ)
    have hc_sq : c ^ 2 = B.scale * B.γ := Real.sq_sqrt (mul_nonneg B.scale_pos.le B.γ_nonneg)
    have hV_eq : B.stratonovichDiffusion (Sum.inl k) = c • B.X k := rfl
    have hin : vecFieldAct (B.stratonovichDiffusion (Sum.inl k)) F =
        fun y ↦ c * vecFieldAct (B.X k) F y :=
      funext fun y ↦ by rw [hV_eq, vecFieldAct_smul_left c (B.X k) (hdF y)]
    have hd_XkF : DifferentiableAt ℝ (vecFieldAct (B.X k) F) x :=
      ((contDiff_vecFieldAct (B.contDiff_X k) hF).differentiable (by simp)) x
    rw [hin, vecFieldAct_const_mul, hV_eq, vecFieldAct_smul_left c (B.X k) hd_XkF, ← mul_assoc,
      ← sq, hc_sq]
  have hbath_m : vecFieldAct (B.stratonovichDiffusion (Sum.inr false))
      (vecFieldAct (B.stratonovichDiffusion (Sum.inr false)) F) x =
      (B.scale * B.γTilde * B.TMinus) * coordPartial B.iMinus (coordPartial B.iMinus F) x := by
    rw [vecFieldAct_self_eq_sq_mul_coordPartial (fun y ↦ B.stratonovichDiffusion_inr_false y) hF,
      Real.sq_sqrt (mul_nonneg (mul_nonneg B.scale_pos.le B.γTilde_pos.le) B.TMinus.coe_nonneg)]
  have hbath_p : vecFieldAct (B.stratonovichDiffusion (Sum.inr true))
      (vecFieldAct (B.stratonovichDiffusion (Sum.inr true)) F) x =
      (B.scale * B.γTilde * B.TPlus) * coordPartial B.iPlus (coordPartial B.iPlus F) x := by
    rw [vecFieldAct_self_eq_sq_mul_coordPartial (fun y ↦ B.stratonovichDiffusion_inr_true y) hF,
      Real.sq_sqrt (mul_nonneg (mul_nonneg B.scale_pos.le B.γTilde_pos.le) B.TPlus.coe_nonneg)]
  rw [stratonovichDiffusionOp_apply, Fintype.sum_sum_type, Fintype.sum_bool, hdr, hbath_p, hbath_m]
  simp_rw [hbulk_k]
  rw [← Finset.mul_sum, BoundaryLangevinDiffusion.generatorAt_apply,
    BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, coordOrnsteinUhlenbeck_apply,
    coordOrnsteinUhlenbeck_apply]; ring

private lemma bulkDissipation_nonneg (B : BoundaryLangevinDiffusion ι κ) {f : (ι → ℝ) → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    0 ≤ B.γ * ∑ k : κ, dirichletDissipation (B.X k) (gaussianRefMeasure ι B.TPlus) f :=
  mul_nonneg B.γ_nonneg (Finset.sum_nonneg fun k _ ↦
    dirichletDissipation_nonneg (B.X k) (gaussianRefMeasure ι B.TPlus) hf)

/-- Nonnegativity $0 \le \mathcal{E}_{\mathrm{diss}}(f)$ of `B.totalDissipation` for $f \ge 0$. -/
theorem BoundaryLangevinDiffusion.totalDissipation_nonneg (B : BoundaryLangevinDiffusion ι κ)
    {f : (ι → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ B.totalDissipation f := by
  rw [BoundaryLangevinDiffusion.totalDissipation_apply]
  have h1 := bulkDissipation_nonneg B hf
  have h2 := mul_nonneg (mul_nonneg B.γTilde_pos.le B.TMinus.coe_nonneg)
    (tiltedCoordFisherInfo_nonneg B.iMinus B.TMinus B.TPlus hf)
  have h3 := mul_nonneg (mul_nonneg B.γTilde_pos.le B.TPlus.coe_nonneg)
    (coordFisherInfo_nonneg B.iPlus (gaussianRefMeasure ι B.TPlus) hf)
  linarith

/-- Right-bath Fisher bound against `B.totalDissipation` for $f \ge 0$. -/
theorem BoundaryLangevinDiffusion.coordFisherInfo_iPlus_le_totalDissipation
    (B : BoundaryLangevinDiffusion ι κ) {f : (ι → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    B.γTilde * (B.TPlus : ℝ) * coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) f ≤
      B.totalDissipation f := by
  rw [BoundaryLangevinDiffusion.totalDissipation_apply]
  have h1 := bulkDissipation_nonneg B hf
  have h2 := mul_nonneg (mul_nonneg B.γTilde_pos.le B.TMinus.coe_nonneg)
    (tiltedCoordFisherInfo_nonneg B.iMinus B.TMinus B.TPlus hf)
  linarith

/-- Left-bath tilted Fisher bound against `B.totalDissipation` for $f \ge 0$. -/
theorem BoundaryLangevinDiffusion.tiltedCoordFisherInfo_iMinus_le_totalDissipation
    (B : BoundaryLangevinDiffusion ι κ) {f : (ι → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    B.γTilde * (B.TMinus : ℝ) * tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus f ≤
      B.totalDissipation f := by
  rw [BoundaryLangevinDiffusion.totalDissipation_apply]
  have h1 := bulkDissipation_nonneg B hf
  have h3 := mul_nonneg (mul_nonneg B.γTilde_pos.le B.TPlus.coe_nonneg)
    (coordFisherInfo_nonneg B.iPlus (gaussianRefMeasure ι B.TPlus) hf)
  linarith

end BoundaryLangevinFintypeNoise

section ThreeSiteHarmonicChain

private lemma mem_span_of_smul_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} {v : E}
    {c : ℝ} (hc : c ≠ 0) (hmem : c • v ∈ Submodule.span ℝ S) : v ∈ Submodule.span ℝ S := by
  simpa [inv_smul_smul₀ hc] using Submodule.smul_mem _ c⁻¹ hmem

/-- Two-bath Ornstein–Uhlenbeck diffusion on $\mathrm{Fin}\,2 \to \mathbb{R}$. -/
def twoBathLangevin (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) : BoundaryLangevinDiffusion (Fin 2) Empty where
  scale := 1; γ := 0; γTilde := 2; TMinus := TMinus; TPlus := TPlus; iMinus := 0; iPlus := 1
  τExt := τExt; A₀ := fun _ ↦ 0; X k := k.elim
  scale_pos := zero_lt_one; γ_nonneg := le_rfl; γTilde_pos := zero_lt_two
  TMinus_ne_zero := NeZero.ne TMinus; TPlus_ne_zero := NeZero.ne TPlus; iMinus_ne_iPlus := by decide
  contDiff_τExt := hτ; contDiff_A₀ := contDiff_const; contDiff_X k := k.elim
  sum_mul_A₀_eq_zero _ := by simp
  sum_coordPartial_A₀_eq_zero _ := by simp
  sum_mul_X_eq_zero k := k.elim; sum_coordPartial_X_eq_zero k := k.elim
  polyGrowth_A₀ := hasPolynomialGrowth_const 0
  polyGrowth_X k := k.elim; polyGrowth_fderiv_X k := k.elim

/-- Time-scale factor `scale` of `ProbabilityTheory.twoBathLangevin`. -/
@[simp] lemma twoBathLangevin_scale (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (twoBathLangevin TMinus TPlus τExt hτ).scale = 1 := rfl

/-- Bulk noise intensity `γ` of `ProbabilityTheory.twoBathLangevin`. -/
@[simp] lemma twoBathLangevin_γ (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (twoBathLangevin TMinus TPlus τExt hτ).γ = 0 := rfl

/-- Boundary thermostat intensity `γTilde` of `ProbabilityTheory.twoBathLangevin`. -/
@[simp] lemma twoBathLangevin_γTilde (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (twoBathLangevin TMinus TPlus τExt hτ).γTilde = 2 := rfl

/-- Left bath temperature `TMinus` of `ProbabilityTheory.twoBathLangevin`. -/
@[simp] lemma twoBathLangevin_TMinus (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (twoBathLangevin TMinus TPlus τExt hτ).TMinus = TMinus := rfl

/-- Right bath temperature `TPlus` of `ProbabilityTheory.twoBathLangevin`. -/
@[simp] lemma twoBathLangevin_TPlus (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (twoBathLangevin TMinus TPlus τExt hτ).TPlus = TPlus := rfl

/-- Left thermostat coordinate `iMinus` of `ProbabilityTheory.twoBathLangevin`. -/
@[simp] lemma twoBathLangevin_iMinus (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (twoBathLangevin TMinus TPlus τExt hτ).iMinus = 0 := rfl

/-- Right thermostat coordinate `iPlus` of `ProbabilityTheory.twoBathLangevin`. -/
@[simp] lemma twoBathLangevin_iPlus (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (twoBathLangevin TMinus TPlus τExt hτ).iPlus = 1 := rfl

/-- External forcing `τExt` of `ProbabilityTheory.twoBathLangevin`. -/
@[simp] lemma twoBathLangevin_τExt (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (t : ℝ) :
    (twoBathLangevin TMinus TPlus τExt hτ).τExt t = τExt t := rfl

/-- Unforced drift `A₀` of `ProbabilityTheory.twoBathLangevin`. -/
@[simp] lemma twoBathLangevin_A₀ (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (x : Fin 2 → ℝ) (i : Fin 2) :
    (twoBathLangevin TMinus TPlus τExt hτ).A₀ x i = 0 := rfl

/-- Bulk noise family `X` of `ProbabilityTheory.twoBathLangevin`. -/
@[simp] lemma twoBathLangevin_X (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (k : Empty) :
    (twoBathLangevin TMinus TPlus τExt hτ).X k = k.elim := rfl

/-- Step-$0$ elliptic spanning $\mathrm{Lie}_0(V_0^{(t)}; V)(x) = \top$ for `twoBathLangevin`. -/
theorem iteratedBracketSpanAt_twoBathLangevin_zero (TMinus TPlus : ℝ≥0) [NeZero TMinus]
    [NeZero TPlus] (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (t : ℝ) (x : Fin 2 → ℝ) :
    iteratedBracketSpanAt ((twoBathLangevin TMinus TPlus τExt hτ).stratonovichDriftAt t)
      (twoBathLangevin TMinus TPlus τExt hτ).stratonovichDiffusion 0 x = ⊤ := by
  let B := twoBathLangevin TMinus TPlus τExt hτ
  refine top_unique fun v _ ↦ ?_
  rw [iteratedBracketSpanAt_apply, iteratedBracketSet_zero, ← range_comp]
  have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : ℝ) + v 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [hv]; refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · exact mem_span_of_smul_mem (Real.sqrt_pos.mpr (mul_pos (mul_pos B.scale_pos B.γTilde_pos)
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne TMinus))))).ne'
      (Submodule.subset_span ⟨Sum.inr false, rfl⟩)
  · exact mem_span_of_smul_mem (Real.sqrt_pos.mpr (mul_pos (mul_pos B.scale_pos B.γTilde_pos)
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne TPlus))))).ne'
      (Submodule.subset_span ⟨Sum.inr true, rfl⟩)

/-- Scoped hypoellipticity instance for `twoBathLangevin TMinus TPlus τExt hτ`. -/
scoped instance instIsHypoellipticTwoBathLangevin (TMinus TPlus : ℝ≥0) [NeZero TMinus]
    [NeZero TPlus] (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (twoBathLangevin TMinus TPlus τExt hτ).IsHypoelliptic where
  hormander_stratonovich t x :=
    ⟨0, iteratedBracketSpanAt_twoBathLangevin_zero TMinus TPlus τExt hτ t x⟩

/-- Antisymmetric harmonic chain drift $A_0(x_0, x_1, x_2) = (x_1, x_2 - x_0, -x_1)$. -/
def threeSiteHarmonicDrift (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 1, x 2 - x 0, -x 1]

/-- Pointwise evaluation of `ProbabilityTheory.threeSiteHarmonicDrift`. -/
@[simp, grind =] lemma threeSiteHarmonicDrift_apply (x : Fin 3 → ℝ) :
    threeSiteHarmonicDrift x = ![x 1, x 2 - x 0, -x 1] := rfl

/-- Function-level definitional equation for `ProbabilityTheory.threeSiteHarmonicDrift`. -/
lemma threeSiteHarmonicDrift_def :
    threeSiteHarmonicDrift = fun x : Fin 3 → ℝ ↦ ![x 1, x 2 - x 0, -x 1] := rfl

/-- Three-site coupled harmonic chain on $\mathrm{Fin}\,3 \to \mathbb{R}$ with baths at $0, 2$. -/
def threeSiteHarmonicLangevin (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) : BoundaryLangevinDiffusion (Fin 3) Empty where
  scale := 1; γ := 0; γTilde := 2; TMinus := TMinus; TPlus := TPlus; iMinus := 0; iPlus := 2
  τExt := τExt; A₀ := threeSiteHarmonicDrift; X k := k.elim
  scale_pos := zero_lt_one; γ_nonneg := le_rfl; γTilde_pos := zero_lt_two
  TMinus_ne_zero := NeZero.ne TMinus; TPlus_ne_zero := NeZero.ne TPlus; iMinus_ne_iPlus := by decide
  contDiff_τExt := hτ
  contDiff_A₀ := by
    let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (p 1).contDiff
    · exact (p 2).contDiff.sub (p 0).contDiff
    · exact (p 1).contDiff.neg
  contDiff_X k := k.elim
  sum_mul_A₀_eq_zero x := by
    rw [Fin.sum_univ_three]
    simp only [threeSiteHarmonicDrift_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  sum_coordPartial_A₀_eq_zero x := by
    simp_rw [Fin.sum_univ_three, coordPartial_eq_deriv_update, threeSiteHarmonicDrift_apply]; simp
  sum_mul_X_eq_zero k := k.elim; sum_coordPartial_X_eq_zero k := k.elim
  polyGrowth_A₀ := by
    let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
    let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      (p 1).smulRight ![1, 0, 0] + (p 2 - p 0).smulRight ![0, 1, 0] + (-p 1).smulRight ![0, 0, 1]
    have heq : threeSiteHarmonicDrift = ⇑L := by
      ext x i; fin_cases i <;> simp [threeSiteHarmonicDrift_apply, L, p]
    rw [hasPolynomialGrowth_iff, heq]; refine ⟨‖L‖, 1, norm_nonneg _, fun x ↦ ?_⟩
    rw [pow_one]
    exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  polyGrowth_X k := k.elim; polyGrowth_fderiv_X k := k.elim

/-- Time-scale factor `scale` of `ProbabilityTheory.threeSiteHarmonicLangevin`. -/
@[simp] lemma threeSiteHarmonicLangevin_scale (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (threeSiteHarmonicLangevin TMinus TPlus τExt hτ).scale = 1 := rfl

/-- Bulk noise intensity `γ` of `ProbabilityTheory.threeSiteHarmonicLangevin`. -/
@[simp] lemma threeSiteHarmonicLangevin_γ (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (threeSiteHarmonicLangevin TMinus TPlus τExt hτ).γ = 0 := rfl

/-- Boundary thermostat intensity `γTilde` of `ProbabilityTheory.threeSiteHarmonicLangevin`. -/
@[simp] lemma threeSiteHarmonicLangevin_γTilde (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (threeSiteHarmonicLangevin TMinus TPlus τExt hτ).γTilde = 2 := rfl

/-- Left bath temperature `TMinus` of `ProbabilityTheory.threeSiteHarmonicLangevin`. -/
@[simp] lemma threeSiteHarmonicLangevin_TMinus (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (threeSiteHarmonicLangevin TMinus TPlus τExt hτ).TMinus = TMinus := rfl

/-- Right bath temperature `TPlus` of `ProbabilityTheory.threeSiteHarmonicLangevin`. -/
@[simp] lemma threeSiteHarmonicLangevin_TPlus (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (threeSiteHarmonicLangevin TMinus TPlus τExt hτ).TPlus = TPlus := rfl

/-- Left thermostat coordinate `iMinus` of `ProbabilityTheory.threeSiteHarmonicLangevin`. -/
@[simp] lemma threeSiteHarmonicLangevin_iMinus (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (threeSiteHarmonicLangevin TMinus TPlus τExt hτ).iMinus = 0 := rfl

/-- Right thermostat coordinate `iPlus` of `ProbabilityTheory.threeSiteHarmonicLangevin`. -/
@[simp] lemma threeSiteHarmonicLangevin_iPlus (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (threeSiteHarmonicLangevin TMinus TPlus τExt hτ).iPlus = 2 := rfl

/-- External forcing `τExt` of `ProbabilityTheory.threeSiteHarmonicLangevin`. -/
@[simp] lemma threeSiteHarmonicLangevin_τExt (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (t : ℝ) :
    (threeSiteHarmonicLangevin TMinus TPlus τExt hτ).τExt t = τExt t := rfl

/-- Unforced drift `A₀` of `ProbabilityTheory.threeSiteHarmonicLangevin`. -/
@[simp] lemma threeSiteHarmonicLangevin_A₀ (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (x : Fin 3 → ℝ) (i : Fin 3) :
    (threeSiteHarmonicLangevin TMinus TPlus τExt hτ).A₀ x i = threeSiteHarmonicDrift x i := rfl

/-- Bulk noise family `X` of `ProbabilityTheory.threeSiteHarmonicLangevin`. -/
@[simp] lemma threeSiteHarmonicLangevin_X (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (k : Empty) :
    (threeSiteHarmonicLangevin TMinus TPlus τExt hτ).X k = k.elim := rfl

/-- Depth-$0$ diffusion span of `threeSiteHarmonicLangevin` lies inside $\{v \mid v_1 = 0\}$. -/
theorem iteratedBracketSpanAt_threeSiteHarmonicLangevin_zero_le (TMinus TPlus : ℝ≥0) [NeZero TMinus]
    [NeZero TPlus] (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (t : ℝ) (x : Fin 3 → ℝ) :
    iteratedBracketSpanAt
      ((threeSiteHarmonicLangevin TMinus TPlus τExt hτ).stratonovichDriftAt t)
      (threeSiteHarmonicLangevin TMinus TPlus τExt hτ).stratonovichDiffusion 0 x ≤
      LinearMap.ker (LinearMap.proj (1 : Fin 3)) := by
  rw [iteratedBracketSpanAt_apply, iteratedBracketSet_zero, Submodule.span_le]
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  change (threeSiteHarmonicLangevin TMinus TPlus τExt hτ).stratonovichDiffusion s x 1 = 0
  cases s with | inl k => exact k.elim | inr b => cases b <;> simp

/-- Step-$0$ non-ellipticity of `threeSiteHarmonicLangevin` at every $t$ and $x$. -/
theorem iteratedBracketSpanAt_threeSiteHarmonicLangevin_zero_ne_top (TMinus TPlus : ℝ≥0)
    [NeZero TMinus] [NeZero TPlus] (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (t : ℝ)
    (x : Fin 3 → ℝ) : iteratedBracketSpanAt
      ((threeSiteHarmonicLangevin TMinus TPlus τExt hτ).stratonovichDriftAt t)
      (threeSiteHarmonicLangevin TMinus TPlus τExt hτ).stratonovichDiffusion 0 x ≠ ⊤ := by
  intro htop
  have hmem : (![0, 1, 0] : Fin 3 → ℝ) ∈ LinearMap.ker (LinearMap.proj (1 : Fin 3)) :=
    iteratedBracketSpanAt_threeSiteHarmonicLangevin_zero_le TMinus TPlus τExt hτ t x
      (by rw [htop]; trivial)
  have h10 : (![0, 1, 0] : Fin 3 → ℝ) 1 = 0 := LinearMap.mem_ker.mp hmem
  simp at h10

/-- First Lie bracket $[V_0^{(t)}, V_-](x) = \sqrt{2 T_-}\,(e_0 + e_1)$ on the harmonic chain. -/
theorem lieBracket_threeSiteHarmonicLangevin_leftBath (TMinus TPlus : ℝ≥0) [NeZero TMinus]
    [NeZero TPlus] (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (t : ℝ) (x : Fin 3 → ℝ) :
    VectorField.lieBracket ℝ
      ((threeSiteHarmonicLangevin TMinus TPlus τExt hτ).stratonovichDriftAt t)
      ((threeSiteHarmonicLangevin TMinus TPlus τExt hτ).stratonovichDiffusion (Sum.inr false))
      x = Real.sqrt (2 * (TMinus : ℝ)) • (Pi.single 0 1 + Pi.single 1 1) := by
  let B := threeSiteHarmonicLangevin TMinus TPlus τExt hτ
  let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  let L₀ : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (p 1 - p 0).smulRight ![1, 0, 0] + (p 2 - p 0).smulRight ![0, 1, 0] +
      (-p 1 - p 2).smulRight ![0, 0, 1]
  have hV₀_eq : B.stratonovichDriftAt t = fun y : Fin 3 → ℝ ↦ L₀ y + ![0, 0, τExt t] := by
    ext y i
    (fin_cases i <;>
      simp [B, L₀, p, BoundaryLangevinDiffusion.stratonovichDriftAt_apply,
        BoundaryLangevinDiffusion.driftAt_apply, threeSiteHarmonicDrift_apply]); ring
  have hdV₀ : HasFDerivAt (B.stratonovichDriftAt t) L₀ x := by
    rw [hV₀_eq]; simpa using L₀.hasFDerivAt.add_const (![0, 0, τExt t] : Fin 3 → ℝ)
  have hdVm : HasFDerivAt (B.stratonovichDiffusion (Sum.inr false))
      (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) x := hasFDerivAt_const _ _
  rw [VectorField.lieBracket, hdVm.fderiv, hdV₀.fderiv]; ext i; fin_cases i <;> simp [L₀, p]

/-- Step-$1$ bracket spanning $\mathrm{Lie}_1(V_0^{(t)}; V)(x) = \top$ on the harmonic chain. -/
theorem iteratedBracketSpanAt_threeSiteHarmonicLangevin_one (TMinus TPlus : ℝ≥0) [NeZero TMinus]
    [NeZero TPlus] (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (t : ℝ) (x : Fin 3 → ℝ) :
    iteratedBracketSpanAt
      ((threeSiteHarmonicLangevin TMinus TPlus τExt hτ).stratonovichDriftAt t)
      (threeSiteHarmonicLangevin TMinus TPlus τExt hτ).stratonovichDiffusion 1 x = ⊤ := by
  let B := threeSiteHarmonicLangevin TMinus TPlus τExt hτ
  let V₀ := B.stratonovichDriftAt t; let V := B.stratonovichDiffusion
  refine eq_top_iff.mpr fun u _ ↦ ?_
  have hcm : Real.sqrt (2 * (TMinus : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos zero_lt_two
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne TMinus))))).ne'
  have hcp : Real.sqrt (2 * (TPlus : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos zero_lt_two
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne TPlus))))).ne'
  have hbath : ∀ {s : Empty ⊕ Bool} {i : Fin 3} {c : ℝ}, c ≠ 0 → V s x = c • Pi.single i 1 →
      (Pi.single i 1 : Fin 3 → ℝ) ∈ iteratedBracketSpanAt V₀ V 1 x := fun {s _ _} hc hs ↦ by
    rw [iteratedBracketSpanAt_apply]; refine mem_span_of_smul_mem hc (hs ▸ Submodule.subset_span ?_)
    exact ⟨V s, by rw [iteratedBracketSet_succ, iteratedBracketSet_zero]; exact Or.inl ⟨s, rfl⟩,
      rfl⟩
  have he0 := hbath (s := Sum.inr false) (i := 0) hcm (by simp [V, B])
  have he2 := hbath (s := Sum.inr true) (i := 2) hcp (by simp [V, B])
  have he01 : (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℝ) ∈ iteratedBracketSpanAt V₀ V 1 x := by
    rw [iteratedBracketSpanAt_apply]; refine mem_span_of_smul_mem hcm ?_
    rw [← lieBracket_threeSiteHarmonicLangevin_leftBath TMinus TPlus τExt hτ t x]
    exact Submodule.subset_span ⟨VectorField.lieBracket ℝ V₀ (V (Sum.inr false)),
      by rw [iteratedBracketSet_succ, iteratedBracketSet_zero]
         exact Or.inr ⟨V (Sum.inr false), ⟨Sum.inr false, rfl⟩, Or.inr rfl⟩, rfl⟩
  have he1 : (Pi.single 1 1 : Fin 3 → ℝ) ∈ iteratedBracketSpanAt V₀ V 1 x := by
    simpa using Submodule.sub_mem _ he01 he0
  have hu : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 + u 2 • Pi.single 2 1 := by
    ext i; fin_cases i <;> simp
  rw [hu]; exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)) (Submodule.smul_mem _ _ he2)

/-- Scoped step-$1$ hypoellipticity instance for `threeSiteHarmonicLangevin`. -/
scoped instance instIsHypoellipticThreeSiteHarmonicLangevin (TMinus TPlus : ℝ≥0) [NeZero TMinus]
    [NeZero TPlus] (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (threeSiteHarmonicLangevin TMinus TPlus τExt hτ).IsHypoelliptic where
  hormander_stratonovich t x :=
    ⟨1, iteratedBracketSpanAt_threeSiteHarmonicLangevin_one TMinus TPlus τExt hτ t x⟩

/-- Joint nontrivial witness of a step-$0$ non-elliptic hypoelliptic `BoundaryLangevinDiffusion`. -/
theorem exists_isHypoelliptic_step_zero_ne_top :
    ∃ (B : BoundaryLangevinDiffusion (Fin 3) Empty), Nontrivial (Fin 3 → ℝ) ∧ B.IsHypoelliptic ∧
      iteratedBracketSpanAt (B.stratonovichDriftAt 0) B.stratonovichDiffusion 0 0 ≠ ⊤ :=
  ⟨threeSiteHarmonicLangevin 1 1 (fun _ ↦ 0) contDiff_const, inferInstance, inferInstance,
    iteratedBracketSpanAt_threeSiteHarmonicLangevin_zero_ne_top 1 1 (fun _ ↦ 0) contDiff_const 0 0⟩

/-- Decoupled three-site diffusion with thermostats at $0, 2$ and $A_0 \equiv 0$. -/
def decoupledThreeSiteLangevin (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) : BoundaryLangevinDiffusion (Fin 3) Empty where
  scale := 1; γ := 0; γTilde := 2; TMinus := TMinus; TPlus := TPlus; iMinus := 0; iPlus := 2
  τExt := τExt; A₀ := fun _ ↦ 0; X k := k.elim
  scale_pos := zero_lt_one; γ_nonneg := le_rfl; γTilde_pos := zero_lt_two
  TMinus_ne_zero := NeZero.ne TMinus; TPlus_ne_zero := NeZero.ne TPlus; iMinus_ne_iPlus := by decide
  contDiff_τExt := hτ; contDiff_A₀ := contDiff_const; contDiff_X k := k.elim
  sum_mul_A₀_eq_zero _ := by simp
  sum_coordPartial_A₀_eq_zero _ := by simp
  sum_mul_X_eq_zero k := k.elim; sum_coordPartial_X_eq_zero k := k.elim
  polyGrowth_A₀ := hasPolynomialGrowth_const 0
  polyGrowth_X k := k.elim; polyGrowth_fderiv_X k := k.elim

/-- Time-scale factor `scale` of `ProbabilityTheory.decoupledThreeSiteLangevin`. -/
@[simp] lemma decoupledThreeSiteLangevin_scale (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (decoupledThreeSiteLangevin TMinus TPlus τExt hτ).scale = 1 := rfl

/-- Bulk noise intensity `γ` of `ProbabilityTheory.decoupledThreeSiteLangevin`. -/
@[simp] lemma decoupledThreeSiteLangevin_γ (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (decoupledThreeSiteLangevin TMinus TPlus τExt hτ).γ = 0 := rfl

/-- Boundary thermostat intensity `γTilde` of `ProbabilityTheory.decoupledThreeSiteLangevin`. -/
@[simp] lemma decoupledThreeSiteLangevin_γTilde (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (decoupledThreeSiteLangevin TMinus TPlus τExt hτ).γTilde = 2 := rfl

/-- Left bath temperature `TMinus` of `ProbabilityTheory.decoupledThreeSiteLangevin`. -/
@[simp] lemma decoupledThreeSiteLangevin_TMinus (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (decoupledThreeSiteLangevin TMinus TPlus τExt hτ).TMinus = TMinus := rfl

/-- Right bath temperature `TPlus` of `ProbabilityTheory.decoupledThreeSiteLangevin`. -/
@[simp] lemma decoupledThreeSiteLangevin_TPlus (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (decoupledThreeSiteLangevin TMinus TPlus τExt hτ).TPlus = TPlus := rfl

/-- Left thermostat coordinate `iMinus` of `ProbabilityTheory.decoupledThreeSiteLangevin`. -/
@[simp] lemma decoupledThreeSiteLangevin_iMinus (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (decoupledThreeSiteLangevin TMinus TPlus τExt hτ).iMinus = 0 := rfl

/-- Right thermostat coordinate `iPlus` of `ProbabilityTheory.decoupledThreeSiteLangevin`. -/
@[simp] lemma decoupledThreeSiteLangevin_iPlus (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    (decoupledThreeSiteLangevin TMinus TPlus τExt hτ).iPlus = 2 := rfl

/-- External forcing `τExt` of `ProbabilityTheory.decoupledThreeSiteLangevin`. -/
@[simp] lemma decoupledThreeSiteLangevin_τExt (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (t : ℝ) :
    (decoupledThreeSiteLangevin TMinus TPlus τExt hτ).τExt t = τExt t := rfl

/-- Unforced drift `A₀` of `ProbabilityTheory.decoupledThreeSiteLangevin`. -/
@[simp] lemma decoupledThreeSiteLangevin_A₀ (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (x : Fin 3 → ℝ) (i : Fin 3) :
    (decoupledThreeSiteLangevin TMinus TPlus τExt hτ).A₀ x i = 0 := rfl

/-- Bulk noise family `X` of `ProbabilityTheory.decoupledThreeSiteLangevin`. -/
@[simp] lemma decoupledThreeSiteLangevin_X (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (k : Empty) :
    (decoupledThreeSiteLangevin TMinus TPlus τExt hτ).X k = k.elim := rfl

private lemma lieBracket_coord_eq_zero_of_eq_zero {ι : Type*} [Fintype ι] (i : ι)
    {U W : (ι → ℝ) → (ι → ℝ)} (hU : ∀ x, U x i = 0) (hW : ∀ x, W x i = 0) (x : ι → ℝ) :
    VectorField.lieBracket ℝ U W x i = 0 := by
  let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hfderiv_zero : ∀ {Z : (ι → ℝ) → (ι → ℝ)}, (∀ y, Z y i = 0) →
      ∀ v : ι → ℝ, (fderiv ℝ Z x v) i = 0 := fun {Z} hZ v ↦ by
    by_cases hd : DifferentiableAt ℝ Z x
    · have hp : HasFDerivAt (pr ∘ Z) (pr.comp (fderiv ℝ Z x)) x :=
        pr.hasFDerivAt.comp x hd.hasFDerivAt
      have hc : HasFDerivAt (pr ∘ Z) (0 : (ι → ℝ) →L[ℝ] ℝ) x := by
        rw [show pr ∘ Z = fun _ ↦ 0 from funext hZ]; exact hasFDerivAt_const 0 x
      exact DFunLike.congr_fun (hp.unique hc) v
    · rw [fderiv_zero_of_not_differentiableAt hd]; rfl
  rw [VectorField.lieBracket, Pi.sub_apply, hfderiv_zero hW (U x), hfderiv_zero hU (W x), sub_self]

/-- Every iterated Lie bracket of `decoupledThreeSiteLangevin` vanishes in coordinate $1$. -/
theorem iteratedBracketSet_decoupledThreeSiteLangevin_coord_one_eq_zero (TMinus TPlus : ℝ≥0)
    [NeZero TMinus] [NeZero TPlus] (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (t : ℝ) (r : ℕ)
    {W : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hW : W ∈ iteratedBracketSet
      ((decoupledThreeSiteLangevin TMinus TPlus τExt hτ).stratonovichDriftAt t)
      (decoupledThreeSiteLangevin TMinus TPlus τExt hτ).stratonovichDiffusion r)
    (x : Fin 3 → ℝ) : W x 1 = 0 := by
  let B := decoupledThreeSiteLangevin TMinus TPlus τExt hτ
  have hV₀_1 : ∀ y : Fin 3 → ℝ, B.stratonovichDriftAt t y 1 = 0 := fun y ↦ by
    simp [BoundaryLangevinDiffusion.stratonovichDriftAt_apply,
      BoundaryLangevinDiffusion.driftAt_apply, B]
  have hV_1 : ∀ (s : Empty ⊕ Bool) (y : Fin 3 → ℝ), B.stratonovichDiffusion s y 1 = 0 := fun s y ↦
    match s with | Sum.inl k => k.elim | Sum.inr false => by simp [B] | Sum.inr true => by simp [B]
  induction r generalizing W x with
  | zero => rw [iteratedBracketSet_zero] at hW; obtain ⟨s, rfl⟩ := hW; exact hV_1 s x
  | succ r ih =>
    rw [iteratedBracketSet_succ] at hW
    rcases hW with hW | ⟨Y, hY, ⟨s, rfl⟩ | rfl⟩
    · exact ih hW x
    · exact lieBracket_coord_eq_zero_of_eq_zero 1 (hV_1 s) (ih hY) x
    · exact lieBracket_coord_eq_zero_of_eq_zero 1 hV₀_1 (ih hY) x

/-- At every depth $r$, time $t$, and state $x$, the bracket span of `decoupledThreeSiteLangevin`
lies inside $\{v \in \mathrm{Fin}\,3 \to \mathbb{R} \mid v_1 = 0\}$. -/
theorem iteratedBracketSpanAt_decoupledThreeSiteLangevin_le (TMinus TPlus : ℝ≥0)
    [NeZero TMinus] [NeZero TPlus] (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt)
    (t : ℝ) (r : ℕ) (x : Fin 3 → ℝ) : iteratedBracketSpanAt
      ((decoupledThreeSiteLangevin TMinus TPlus τExt hτ).stratonovichDriftAt t)
      (decoupledThreeSiteLangevin TMinus TPlus τExt hτ).stratonovichDiffusion r x ≤
      LinearMap.ker (LinearMap.proj (1 : Fin 3)) := by
  rw [iteratedBracketSpanAt_apply, Submodule.span_le]; rintro _ ⟨W, hW, rfl⟩
  exact iteratedBracketSet_decoupledThreeSiteLangevin_coord_one_eq_zero TMinus TPlus τExt hτ t r
    hW x

/-- At every depth $r$, time $t$, and state $x$, `decoupledThreeSiteLangevin` fails full span. -/
theorem iteratedBracketSpanAt_decoupledThreeSiteLangevin_ne_top (TMinus TPlus : ℝ≥0)
    [NeZero TMinus] [NeZero TPlus] (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt)
    (t : ℝ) (r : ℕ) (x : Fin 3 → ℝ) : iteratedBracketSpanAt
      ((decoupledThreeSiteLangevin TMinus TPlus τExt hτ).stratonovichDriftAt t)
      (decoupledThreeSiteLangevin TMinus TPlus τExt hτ).stratonovichDiffusion r x ≠ ⊤ := by
  intro htop
  have hmem : (![0, 1, 0] : Fin 3 → ℝ) ∈ LinearMap.ker (LinearMap.proj (1 : Fin 3)) :=
    iteratedBracketSpanAt_decoupledThreeSiteLangevin_le TMinus TPlus τExt hτ t r x
      (by rw [htop]; trivial)
  have h10 : (![0, 1, 0] : Fin 3 → ℝ) 1 = 0 := LinearMap.mem_ker.mp hmem
  simp at h10

/-- Dynamical obstruction witness: `decoupledThreeSiteLangevin` fails `IsHypoelliptic`. -/
theorem not_isHypoelliptic_decoupledThreeSiteLangevin (TMinus TPlus : ℝ≥0) [NeZero TMinus]
    [NeZero TPlus] (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    ¬ (decoupledThreeSiteLangevin TMinus TPlus τExt hτ).IsHypoelliptic := by
  intro hHyp; obtain ⟨r, hr⟩ := hHyp.hormander_stratonovich 0 0
  exact iteratedBracketSpanAt_decoupledThreeSiteLangevin_ne_top TMinus TPlus τExt hτ 0 r 0 hr

end ThreeSiteHarmonicChain

end ProbabilityTheory
