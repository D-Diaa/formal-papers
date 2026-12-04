module

public import PaperLib.Dynamics.Flow.FirstOrderAveraging.PoincareNonintegrability.Criterion

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Transverse Angular-Reduction Monodromy Factorization and Planar Witnesses

This module develops transverse $2\pi$-periodic angular reduction for autonomous ODEs on
`EuclideanSpace ℝ (Fin (m + 1))`, proving that $2\pi$-periodic solutions of the reduced
nonautonomous equation lift to minimal-period autonomous periodic orbits whose monodromy
characteristic polynomial factors as $(X - 1)$ times the reduced $2\pi$-propagator characteristic
polynomial, together with canonical planar harmonic-oscillator and limit-cycle witnesses.

## Main declarations

- `PaperLib.Dynamics.IsTransverseAngularReduction`,
  `PaperLib.Dynamics.IsTransverseAngularReduction.reducedField`,
  `PaperLib.Dynamics.IsTransverseAngularReduction.elapsedTime`,
  `PaperLib.Dynamics.IsTransverseAngularReduction.liftedPeriod`,
  `PaperLib.Dynamics.IsTransverseAngularReduction.invAngle`,
  `PaperLib.Dynamics.IsTransverseAngularReduction.liftedOrbit`: transverse $C^1$ angular-reduction
  structure and orbit-lifting API.
- `PaperLib.Dynamics.IsTransverseAngularReduction.isAutonomousPeriodicOrbit_liftedOrbit`,
  `PaperLib.Dynamics.IsTransverseAngularReduction.charpoly_periodicMonodromyMatrix_liftedOrbit`:
  lifting and monodromy characteristic-polynomial factorization theorems.
- `PaperLib.Dynamics.planarHarmonicField`, `PaperLib.Dynamics.planarUnitCircleOrbit`,
  `PaperLib.Dynamics.planarHarmonicEnergy`, `PaperLib.Dynamics.planarLimitCycleField`,
  `PaperLib.Dynamics.planarHarmonic_monodromy_and_firstIntegral`,
  `PaperLib.Dynamics.periodicMonodromyMatrix_planarLimitCycle`,
  `PaperLib.Dynamics.planarLimitCycle_monodromy_and_nonintegrability`: planar witnesses contrasting
  the integrable harmonic oscillator against a hyperbolic limit cycle.
-/

public section

noncomputable section

open Set Filter Polynomial Matrix intervalIntegral
open scoped Topology ContDiff Matrix RealInnerProductSpace NNReal Matrix.Norms.L2Operator

namespace PaperLib.Dynamics

/-! ### Transverse Angular-Reduction Lift and Monodromy Factorization -/

/-- Smooth compactly supported time-dependent vector-field cutoff on `ℝ × E` for finite-dimensional
`E`: given a compact `K ⊆ W` inside open `W ⊆ E` and a $C^1$ map `F : ℝ → E → G` on `univ ×ˢ W`,
there exist an open `V` (`K ⊆ V ⊆ W`), a globally $C^1$ map `F_cut`, and a global Lipschitz
constant `L` for `F_cut` agreeing with `F` on `Icc a b ×ˢ V`. -/
private theorem exists_timeDependent_map_cutoff_on_Icc_prod_compact
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K W : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    {a b : ℝ}
    {F : ℝ → E → G} (hF : ContDiffOn ℝ 1 (Function.uncurry F) (Set.univ ×ˢ W)) :
    ∃ (V : Set E) (F_cut : ℝ → E → G) (L : ℝ≥0),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧
      ContDiff ℝ 1 (fun p : ℝ × E ↦ F_cut p.1 p.2) ∧
      LipschitzWith L (fun p : ℝ × E ↦ F_cut p.1 p.2) ∧
      ∀ θ ∈ Set.Icc a b, ∀ y ∈ V, F_cut θ y = F θ y := by
  obtain ⟨U_prod, g, Lg, hU_open, hIK_U, _, hg_smooth, hg_lip, hg_eq⟩ :=
    exists_lipschitz_contDiff_cutoff_on_compact (isCompact_Icc.prod hK) (isOpen_univ.prod hW)
      (Set.prod_mono (subset_univ _) hKW) hF
  have htube : ∀ y ∈ K, ∃ r > 0, Metric.ball y r ⊆ W ∧
      Set.Icc a b ×ˢ Metric.ball y r ⊆ U_prod := by
    intro y hy
    have h1 : ∀ᶠ z : E in 𝓝 y, ∀ θ ∈ Set.Icc a b, (θ, z) ∈ U_prod :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ ↦
        (continuous_snd.prodMk continuous_fst).continuousAt.eventually
          (hU_open.mem_nhds (hIK_U ⟨hθ, hy⟩))
    obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.1 hW y (hKW hy)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂,
      (Metric.ball_subset_ball (min_le_right _ _)).trans hsub₂, ?_⟩
    rintro ⟨θ, z⟩ ⟨hθ, hz⟩
    exact hsub₁ (Metric.ball_subset_ball (min_le_left _ _) hz) θ hθ
  classical
  choose rad hrad_pos hrad_W hrad_U using htube
  refine ⟨⋃ y : K, Metric.ball (y : E) (rad y.1 y.2), fun θ y ↦ g (θ, y), Lg,
    isOpen_iUnion fun _ ↦ Metric.isOpen_ball,
    fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hrad_pos y hy)⟩,
    iUnion_subset fun y ↦ hrad_W y.1 y.2, hg_smooth, hg_lip, fun θ hθ y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := mem_iUnion.1 hy
  exact hg_eq (θ, y) (hrad_U z.1 z.2 ⟨hθ, hz⟩)

/-- Characteristic polynomial factorization for an endomorphism on `E` whose action in a direct-sum
splitting `ℝ × EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] E` fixes `(1, 0)` and preserves `range L₀` modulo
`ℝ • u`: `L.charpoly = (X - 1) * M_red.charpoly`. -/
private theorem charpoly_eq_X_sub_one_mul_of_transverse_split {m : ℕ}
    {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Free ℝ E] [Module.Finite ℝ E]
    (hdim : Module.finrank ℝ E = m + 1) {L : E →ₗ[ℝ] E} {u : E}
    {L₀ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E}
    {M_red : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)}
    {ℓ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ}
    (hL₀_inj : Function.Injective L₀) (hu_not_mem : u ∉ LinearMap.range L₀)
    (hLu : L u = u)
    (hL_apply : ∀ h : EuclideanSpace ℝ (Fin m), L (L₀ h) = ℓ h • u + L₀ (M_red h)) :
    L.charpoly =
      (Polynomial.X - 1) *
        (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis M_red).charpoly := by
  let ιu : ℝ →ₗ[ℝ] E := LinearMap.toSpanSingleton ℝ E u
  let P : ℝ × EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E := ιu.coprod L₀
  have hP_inj : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨c, h⟩ hker
    have hsum : c • u + L₀ h = 0 := by simpa [P, ιu, LinearMap.coprod_apply] using hker
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, zero_add] at hsum
      have hh : h = 0 := hL₀_inj (hsum.trans (map_zero L₀).symm)
      subst hh; rfl
    · exfalso; apply hu_not_mem
      refine ⟨(-c⁻¹) • h, ?_⟩
      have h1 : L₀ h = (-c) • u := (eq_neg_of_add_eq_zero_right hsum).trans (neg_smul c u).symm
      rw [map_smul, h1, smul_smul, neg_mul_neg, inv_mul_cancel₀ hc, one_smul]
  have hfin_prod : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin m)) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin,
      add_comm, hdim]
  let e : (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] E := LinearEquiv.ofBijective P
    ⟨hP_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_prod).1 hP_inj⟩
  let B : (ℝ × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) :=
    LinearMap.prod (LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m)) +
        ℓ.comp (LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m))))
      (M_red.comp (LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m))))
  have he_conj : e.conj B = L := by
    apply LinearMap.ext; intro x
    obtain ⟨⟨c, h⟩, rfl⟩ := e.surjective x
    change e (B (e.symm (e (c, h)))) = L (e (c, h))
    rw [e.symm_apply_apply]
    change P (c + ℓ h, M_red h) = L (P (c, h))
    simp only [P, ιu, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply]
    rw [map_add, map_smul, hLu, hL_apply, add_smul, add_assoc]
  rw [← he_conj, LinearEquiv.charpoly_conj]
  let b₁ : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  let b₂ : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  rw [← LinearMap.charpoly_toMatrix B (b₁.prod b₂)]
  have hmat : LinearMap.toMatrix (b₁.prod b₂) (b₁.prod b₂) B =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (LinearMap.toMatrix b₂ b₁ ℓ) 0
        (LinearMap.toMatrix b₂ b₂ M_red) := by
    ext (i | i) (j | j)
    · cases i; cases j; simp [b₁, B, LinearMap.toMatrix_apply]
    · cases i; simp [b₁, b₂, B, LinearMap.toMatrix_apply]
    · cases j; simp [b₁, b₂, B, LinearMap.toMatrix_apply]
    · simp [b₁, b₂, B, LinearMap.toMatrix_apply]
  rw [hmat, Matrix.charpoly_fromBlocks_zero₂₁]
  simp [Matrix.charpoly_one]

/-- Transverse $2\pi$-periodic angular reduction data for an autonomous vector field `v` on
`EuclideanSpace ℝ (Fin (m + 1))` parameterized via `(θ, y) ↦ Ψ θ y` on `ℝ × W`. -/
structure IsTransverseAngularReduction {m : ℕ}
    (v : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (W : Set (EuclideanSpace ℝ (Fin m)))
    (Ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)))
    (Θ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (Y : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y₀ : EuclideanSpace ℝ (Fin m)) : Prop where
  /-- The ambient phase-space domain `Ω` is open. -/
  isOpen_Ω : IsOpen Ω
  /-- The transverse slice domain `W` is open. -/
  isOpen_W : IsOpen W
  /-- The autonomous vector field `v` is $C^1$ on `Ω`. -/
  contDiffOn_v : ContDiffOn ℝ 1 v Ω
  /-- The angular parametrization `(θ, y) ↦ Ψ θ y` is $C^1$ on `univ ×ˢ W`. -/
  contDiffOn_Ψ : ContDiffOn ℝ 1 (Function.uncurry Ψ) (Set.univ ×ˢ W)
  /-- The parametrization `Ψ` is $2\pi$-periodic in the angle `θ`. -/
  periodic_Ψ : ∀ θ y, Ψ (θ + 2 * Real.pi) y = Ψ θ y
  /-- The parametrization `Ψ` maps `ℝ × W` into `Ω`. -/
  mapsTo_Ψ : ∀ θ, ∀ y ∈ W, Ψ θ y ∈ Ω
  /-- Distinct angles separated by strictly less than `2π` have disjoint slice images in `Ω`. -/
  injective_mod_two_pi : ∀ θ₁ θ₂ y₁ y₂, y₁ ∈ W → y₂ ∈ W →
    0 < θ₂ - θ₁ → θ₂ - θ₁ < 2 * Real.pi → Ψ θ₁ y₁ ≠ Ψ θ₂ y₂
  /-- The base slice point `y₀` lies in `W`. -/
  mem_W_y₀ : y₀ ∈ W
  /-- The slice derivative `fderiv ℝ (Ψ 0) y₀` at `(0, y₀)` is injective. -/
  injective_fderiv_Ψ_zero : Function.Injective (fderiv ℝ (Ψ 0) y₀)
  /-- The angular velocity `∂_θ Ψ(0, y₀)` is transverse to the slice tangent space at `y₀`. -/
  transverse_at_y₀ :
    deriv (fun θ ↦ Ψ θ y₀) 0 ∉ LinearMap.range (fderiv ℝ (Ψ 0) y₀).toLinearMap
  /-- The angular rate `(θ, y) ↦ Θ θ y` is $C^1$ on `univ ×ˢ W`. -/
  contDiffOn_Θ : ContDiffOn ℝ 1 (Function.uncurry Θ) (Set.univ ×ˢ W)
  /-- The angular rate `Θ` is $2\pi$-periodic in `θ`. -/
  periodic_Θ : ∀ θ y, Θ (θ + 2 * Real.pi) y = Θ θ y
  /-- The angular rate `Θ θ y` is strictly positive on `ℝ × W`. -/
  pos_Θ : ∀ θ, ∀ y ∈ W, 0 < Θ θ y
  /-- The transverse drift `(θ, y) ↦ Y θ y` is $C^1$ on `univ ×ˢ W`. -/
  contDiffOn_Y : ContDiffOn ℝ 1 (Function.uncurry Y) (Set.univ ×ˢ W)
  /-- The transverse drift `Y` is $2\pi$-periodic in `θ`. -/
  periodic_Y : ∀ θ y, Y (θ + 2 * Real.pi) y = Y θ y
  /-- Pushforward conjugacy relating `(Θ θ y, Y θ y)` under `fderiv ℝ (uncurry Ψ)` to `v`. -/
  conjugacy : ∀ θ, ∀ y ∈ W,
    fderiv ℝ (Function.uncurry Ψ) (θ, y) (Θ θ y, Y θ y) = v (Ψ θ y)

namespace IsTransverseAngularReduction

variable {m : ℕ}
  {v : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
  {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
  {W : Set (EuclideanSpace ℝ (Fin m))}
  {Ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))}
  {Θ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
  {Y : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {y₀ : EuclideanSpace ℝ (Fin m)}

/-- The angularly reduced vector field `F_red θ y = (Θ θ y)⁻¹ • Y θ y`. -/
def reducedField (Θ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (Y : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (Θ θ y)⁻¹ • Y θ y

theorem reducedField_def (Θ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (Y : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    reducedField Θ Y θ y = (Θ θ y)⁻¹ • Y θ y := by rfl

@[simp, grind =]
theorem reducedField_apply (Θ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (Y : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    reducedField Θ Y θ y = (Θ θ y)⁻¹ • Y θ y := by rfl

/-- The reduced vector field `reducedField Θ Y` is $C^1$ on `univ ×ˢ W`. -/
theorem contDiffOn_reducedField (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀) :
    ContDiffOn ℝ 1 (Function.uncurry (reducedField Θ Y)) (Set.univ ×ˢ W) :=
  (h.contDiffOn_Θ.inv fun p hp ↦ (h.pos_Θ p.1 p.2 hp.2).ne').smul h.contDiffOn_Y

/-- Reparametrized physical time `t(θ) = ∫ s in 0..θ, (Θ s (η s))⁻¹` along a reduced curve `η`. -/
def elapsedTime (Θ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin m)) (θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..θ, (Θ s (η s))⁻¹

theorem elapsedTime_def (Θ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin m)) (θ : ℝ) :
    elapsedTime Θ η θ = ∫ s in (0 : ℝ)..θ, (Θ s (η s))⁻¹ := by rfl

/-- Minimal physical period `T = ∫ s in 0..(2π), (Θ s (η s))⁻¹` of the lifted periodic orbit. -/
def liftedPeriod (Θ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  elapsedTime Θ η (2 * Real.pi)

theorem liftedPeriod_def (Θ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin m)) :
    liftedPeriod Θ η = elapsedTime Θ η (2 * Real.pi) := by rfl

/-- Elapsed physical time vanishes at the initial angle `θ = 0`. -/
theorem elapsedTime_zero (Θ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin m)) : elapsedTime Θ η 0 = 0 := by simp [elapsedTime]

/-- The reciprocal angular speed `s ↦ (Θ s (η s))⁻¹` is continuous along any continuous curve `η`
in `W`. -/
theorem continuous_inv_Θ_along (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W) :
    Continuous fun s ↦ (Θ s (η s))⁻¹ :=
  (h.contDiffOn_Θ.continuousOn.comp_continuous (continuous_id.prodMk hη_cont)
    fun s ↦ ⟨trivial, hη_mem s⟩).inv₀ fun s ↦ (h.pos_Θ s (η s) (hη_mem s)).ne'

/-- Derivative of `elapsedTime Θ η` with respect to the angle `θ`. -/
theorem hasDerivAt_elapsedTime (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W) (θ : ℝ) :
    HasDerivAt (elapsedTime Θ η) (Θ θ (η θ))⁻¹ θ :=
  ((h.continuous_inv_Θ_along hη_cont hη_mem).integral_hasStrictDerivAt 0 θ).hasDerivAt

/-- Because `Θ > 0` on `ℝ × W`, `elapsedTime Θ η` is strictly increasing on `ℝ`. -/
theorem strictMono_elapsedTime (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W) :
    StrictMono (elapsedTime Θ η) :=
  strictMono_of_deriv_pos fun θ ↦ by
    rw [(h.hasDerivAt_elapsedTime hη_cont hη_mem θ).deriv]
    exact inv_pos.2 (h.pos_Θ θ (η θ) (hη_mem θ))

/-- The lifted physical period `liftedPeriod Θ η` is strictly positive. -/
theorem liftedPeriod_pos (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W) :
    0 < liftedPeriod Θ η := by
  rw [liftedPeriod, ← elapsedTime_zero Θ η]
  exact h.strictMono_elapsedTime hη_cont hη_mem Real.two_pi_pos

/-- Shifting the angle by `2π` along a $2\pi$-periodic curve `η` increments `elapsedTime` by
`liftedPeriod Θ η`. -/
theorem elapsedTime_add_two_pi (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W)
    (hη_per : Function.Periodic η (2 * Real.pi)) (θ : ℝ) :
    elapsedTime Θ η (θ + 2 * Real.pi) = elapsedTime Θ η θ + liftedPeriod Θ η := by
  have hc := h.continuous_inv_Θ_along hη_cont hη_mem
  have hper : ∀ s, (Θ (s + 2 * Real.pi) (η (s + 2 * Real.pi)))⁻¹ = (Θ s (η s))⁻¹ := fun s ↦ by
    rw [hη_per s, h.periodic_Θ]
  rw [elapsedTime, elapsedTime, liftedPeriod, elapsedTime,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (2 * Real.pi))
      (hc.intervalIntegrable (2 * Real.pi) (θ + 2 * Real.pi))]
  have hshift := intervalIntegral.integral_comp_add_right (fun s ↦ (Θ s (η s))⁻¹) (2 * Real.pi)
    (a := 0) (b := θ)
  simp_rw [zero_add, hper] at hshift
  rw [← hshift, add_comm]

/-- Along any continuous $2\pi$-periodic curve `η` in `W`, `elapsedTime Θ η : ℝ → ℝ` is
surjective. -/
theorem surjective_elapsedTime (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W)
    (hη_per : Function.Periodic η (2 * Real.pi)) :
    Function.Surjective (elapsedTime Θ η) := by
  set T := liftedPeriod Θ η
  have hT_pos : 0 < T := h.liftedPeriod_pos hη_cont hη_mem
  have h_nat : ∀ n : ℕ, elapsedTime Θ η (n * (2 * Real.pi)) = n * T := fun n ↦ by
    induction n with
    | zero => simp [elapsedTime_zero]
    | succ k ih =>
      push_cast; rw [add_one_mul, h.elapsedTime_add_two_pi hη_cont hη_mem hη_per, ih, add_one_mul]
  have h_iter : ∀ n : ℤ, elapsedTime Θ η (n * (2 * Real.pi)) = n * T := fun n ↦ by
    cases n with
    | ofNat k => simpa using h_nat k
    | negSucc k =>
      have h_neg : ∀ m : ℕ, elapsedTime Θ η (-(m : ℝ) * (2 * Real.pi)) = -(m : ℝ) * T := fun m ↦ by
        induction m with
        | zero => simp [elapsedTime_zero]
        | succ j ih =>
          push_cast
          have hstep := h.elapsedTime_add_two_pi hη_cont hη_mem hη_per
            ((-(j : ℝ) - 1) * (2 * Real.pi))
          rw [show (-(j : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = -(j : ℝ) * (2 * Real.pi) by ring,
            ih, show (-(j : ℝ) - 1) = -((j : ℝ) + 1) by ring] at hstep
          linarith
      simpa [Int.cast_negSucc] using h_neg (k + 1)
  intro t
  let k : ℤ := ⌊t / T⌋
  have hk_le : (k : ℝ) * T ≤ t := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (t / T)) hT_pos.le
    rwa [div_mul_cancel₀ _ hT_pos.ne'] at this
  have ht_le : t ≤ ((k + 1 : ℤ) : ℝ) * T := by
    push_cast
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T)) hT_pos
    rw [div_mul_cancel₀ _ hT_pos.ne'] at this; linarith
  have hab : (k : ℝ) * (2 * Real.pi) ≤ ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; linarith [Real.two_pi_pos]
  have hcont_et : Continuous (elapsedTime Θ η) :=
    continuous_iff_continuousAt.2 fun θ ↦ (h.hasDerivAt_elapsedTime hη_cont hη_mem θ).continuousAt
  exact image_subset_range _ _ (intermediate_value_Icc hab hcont_et.continuousOn
    ⟨(h_iter k).trans_le hk_le, ht_le.trans_eq (h_iter (k + 1)).symm⟩)

/-- Order isomorphism `(ℝ, ≤) ≃o (ℝ, ≤)` given by `elapsedTime Θ η`. -/
def elapsedTimeOrderIso (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W)
    (hη_per : Function.Periodic η (2 * Real.pi)) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (elapsedTime Θ η)
    (h.strictMono_elapsedTime hη_cont hη_mem)
    (h.surjective_elapsedTime hη_cont hη_mem hη_per)

theorem elapsedTimeOrderIso_def (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W)
    (hη_per : Function.Periodic η (2 * Real.pi)) :
    h.elapsedTimeOrderIso hη_cont hη_mem hη_per =
      StrictMono.orderIsoOfSurjective (elapsedTime Θ η)
        (h.strictMono_elapsedTime hη_cont hη_mem)
        (h.surjective_elapsedTime hη_cont hη_mem hη_per) := by rfl

/-- Inverse angle `θ_inv : ℝ → ℝ` inverting `elapsedTime Θ η`. -/
def invAngle (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W)
    (hη_per : Function.Periodic η (2 * Real.pi)) : ℝ → ℝ :=
  (h.elapsedTimeOrderIso hη_cont hη_mem hη_per).symm

theorem invAngle_def (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W)
    (hη_per : Function.Periodic η (2 * Real.pi)) :
    h.invAngle hη_cont hη_mem hη_per =
      ⇑(h.elapsedTimeOrderIso hη_cont hη_mem hη_per).symm := by rfl

@[simp]
theorem elapsedTime_invAngle (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W)
    (hη_per : Function.Periodic η (2 * Real.pi)) (t : ℝ) :
    elapsedTime Θ η (h.invAngle hη_cont hη_mem hη_per t) = t :=
  (h.elapsedTimeOrderIso hη_cont hη_mem hη_per).apply_symm_apply t

@[simp]
theorem invAngle_elapsedTime (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W)
    (hη_per : Function.Periodic η (2 * Real.pi)) (θ : ℝ) :
    h.invAngle hη_cont hη_mem hη_per (elapsedTime Θ η θ) = θ :=
  (h.elapsedTimeOrderIso hη_cont hη_mem hη_per).symm_apply_apply θ

@[simp]
theorem invAngle_zero (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W)
    (hη_per : Function.Periodic η (2 * Real.pi)) :
    h.invAngle hη_cont hη_mem hη_per 0 = 0 := by
  simpa [elapsedTime_zero] using h.invAngle_elapsedTime hη_cont hη_mem hη_per 0

/-- The inverse angle `invAngle` is strictly increasing on `ℝ`. -/
theorem strictMono_invAngle (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W)
    (hη_per : Function.Periodic η (2 * Real.pi)) :
    StrictMono (h.invAngle hη_cont hη_mem hη_per) :=
  (h.elapsedTimeOrderIso hη_cont hη_mem hη_per).symm.strictMono

/-- The inverse angle `invAngle` is continuous on `ℝ`. -/
theorem continuous_invAngle (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W)
    (hη_per : Function.Periodic η (2 * Real.pi)) :
    Continuous (h.invAngle hη_cont hη_mem hη_per) :=
  (h.elapsedTimeOrderIso hη_cont hη_mem hη_per).symm.toHomeomorph.continuous

/-- Advancing physical time by `liftedPeriod Θ η` advances `invAngle` by `2π`. -/
theorem invAngle_add_liftedPeriod (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W)
    (hη_per : Function.Periodic η (2 * Real.pi)) (t : ℝ) :
    h.invAngle hη_cont hη_mem hη_per (t + liftedPeriod Θ η) =
      h.invAngle hη_cont hη_mem hη_per t + 2 * Real.pi :=
  (h.strictMono_elapsedTime hη_cont hη_mem).injective (by
    rw [h.elapsedTime_invAngle, h.elapsedTime_add_two_pi hη_cont hη_mem hη_per,
      h.elapsedTime_invAngle])

/-- Time derivative of `invAngle`: `θ_inv' t = Θ (θ_inv t) (η (θ_inv t))`. -/
theorem hasDerivAt_invAngle (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W)
    (hη_per : Function.Periodic η (2 * Real.pi)) (t : ℝ) :
    HasDerivAt (h.invAngle hη_cont hη_mem hη_per)
      (Θ (h.invAngle hη_cont hη_mem hη_per t)
        (η (h.invAngle hη_cont hη_mem hη_per t))) t := by
  set θ₀ := h.invAngle hη_cont hη_mem hη_per t
  have hd := HasDerivAt.of_local_left_inverse
    (h.continuous_invAngle hη_cont hη_mem hη_per).continuousAt
    (h.hasDerivAt_elapsedTime hη_cont hη_mem θ₀)
    (inv_ne_zero (h.pos_Θ θ₀ (η θ₀) (hη_mem θ₀)).ne')
    (Eventually.of_forall (h.elapsedTime_invAngle hη_cont hη_mem hη_per))
  rwa [inv_inv] at hd

/-- The lifted autonomous trajectory `φ(t) = Ψ (θ_inv t) (η (θ_inv t))` in
`EuclideanSpace ℝ (Fin (m + 1))`. -/
def liftedOrbit (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W)
    (hη_per : Function.Periodic η (2 * Real.pi)) (t : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  Ψ (h.invAngle hη_cont hη_mem hη_per t) (η (h.invAngle hη_cont hη_mem hη_per t))

theorem liftedOrbit_def (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W)
    (hη_per : Function.Periodic η (2 * Real.pi)) (t : ℝ) :
    h.liftedOrbit hη_cont hη_mem hη_per t =
      Ψ (h.invAngle hη_cont hη_mem hη_per t) (η (h.invAngle hη_cont hη_mem hη_per t)) := by rfl

@[simp]
theorem liftedOrbit_zero (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_cont : Continuous η) (hη_mem : ∀ θ, η θ ∈ W)
    (hη_per : Function.Periodic η (2 * Real.pi)) :
    h.liftedOrbit hη_cont hη_mem hη_per 0 = Ψ 0 (η 0) := by simp [liftedOrbit]

/-- Any $2\pi$-periodic solution `η` in `W` of `η' = reducedField Θ Y θ (η θ)` lifts to an
autonomous periodic orbit of `v` of minimal period `liftedPeriod Θ η`. -/
theorem isAutonomousPeriodicOrbit_liftedOrbit (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_mem : ∀ θ, η θ ∈ W) (hη_deriv : ∀ θ, HasDerivAt η (reducedField Θ Y θ (η θ)) θ)
    (hη_cont : Continuous η := continuous_iff_continuousAt.2 fun θ ↦ (hη_deriv θ).continuousAt) :
    IsAutonomousPeriodicOrbit v Ω (h.liftedOrbit hη_cont hη_mem hη_per) (liftedPeriod Θ η) := by
  set θ_inv := h.invAngle hη_cont hη_mem hη_per
  set T := liftedPeriod Θ η
  refine (isAutonomousPeriodicOrbit_iff _ _ _ _).2
    ⟨h.isOpen_Ω, h.contDiffOn_v, h.liftedPeriod_pos hη_cont hη_mem, fun t ↦ ?_,
      fun t ↦ h.mapsTo_Ψ (θ_inv t) (η (θ_inv t)) (hη_mem (θ_inv t)), fun t ↦ ?_, fun t ht ↦ ?_⟩
  · change Ψ (θ_inv (t + T)) (η (θ_inv (t + T))) = Ψ (θ_inv t) (η (θ_inv t))
    have hadd : θ_inv (t + T) = θ_inv t + 2 * Real.pi :=
      h.invAngle_add_liftedPeriod hη_cont hη_mem hη_per t
    rw [hadd, hη_per (θ_inv t), h.periodic_Ψ]
  · have hθ_deriv := h.hasDerivAt_invAngle hη_cont hη_mem hη_per t
    have hη_comp : HasDerivAt (η ∘ θ_inv) (Y (θ_inv t) (η (θ_inv t))) t :=
      (HasDerivAt.scomp t (hη_deriv (θ_inv t)) hθ_deriv).congr_deriv (by
        rw [reducedField_apply, smul_smul,
          mul_inv_cancel₀ (h.pos_Θ (θ_inv t) (η (θ_inv t)) (hη_mem (θ_inv t))).ne', one_smul])
    have hΨ_diff : DifferentiableAt ℝ (Function.uncurry Ψ) (θ_inv t, η (θ_inv t)) :=
      (h.contDiffOn_Ψ.contDiffAt ((isOpen_univ.prod h.isOpen_W).mem_nhds
        ⟨trivial, hη_mem (θ_inv t)⟩)).differentiableAt one_ne_zero
    exact (hΨ_diff.hasFDerivAt.comp_hasDerivAt t (hθ_deriv.prodMk hη_comp)).congr_deriv
      (h.conjugacy (θ_inv t) (η (θ_inv t)) (hη_mem (θ_inv t)))
  · rw [h.liftedOrbit_zero hη_cont hη_mem hη_per]
    have hθ_pos : 0 < θ_inv t := by
      rw [← h.invAngle_zero hη_cont hη_mem hη_per]
      exact h.strictMono_invAngle hη_cont hη_mem hη_per ht.1
    have hθ_lt : θ_inv t < 2 * Real.pi := by
      have hT_eq : θ_inv T = 2 * Real.pi := by
        simpa [θ_inv, T] using h.invAngle_add_liftedPeriod hη_cont hη_mem hη_per 0
      rw [← hT_eq]; exact h.strictMono_invAngle hη_cont hη_mem hη_per ht.2
    exact fun heq ↦ h.injective_mod_two_pi 0 (θ_inv t) (η 0) (η (θ_inv t))
      (hη_mem 0) (hη_mem (θ_inv t)) (by linarith) (by linarith) heq.symm

/-- **Angular-Reduction Monodromy Factorization**: along the lifted periodic orbit `φ` of a
$2\pi$-periodic solution `η` (`η 0 = y₀`) of the reduced system `η' = reducedField Θ Y θ (η θ)`,
the characteristic polynomial of `periodicMonodromyMatrix v φ T` factors as `(X - 1)` times the
characteristic polynomial of the $2\pi$-propagator of the linearized reduced equation. -/
theorem charpoly_periodicMonodromyMatrix_liftedOrbit
    (h : IsTransverseAngularReduction v Ω W Ψ Θ Y y₀)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_mem : ∀ θ, η θ ∈ W) (hη_zero : η 0 = y₀)
    (hη_deriv : ∀ θ, HasDerivAt η (reducedField Θ Y θ (η θ)) θ)
    (hη_cont : Continuous η := continuous_iff_continuousAt.2 fun θ ↦ (hη_deriv θ).continuousAt) :
    (periodicMonodromyMatrix v (h.liftedOrbit hη_cont hη_mem hη_per) (liftedPeriod Θ η)).charpoly =
      (Polynomial.X - 1) * (TauCeti.dysonSeriesLeft
        (fun θ ↦ euclideanJacobian (reducedField Θ Y θ) (η θ)) (2 * Real.pi)).charpoly := by
  set φ := h.liftedOrbit hη_cont hη_mem hη_per
  set T := liftedPeriod Θ η
  have hφ_orb := h.isAutonomousPeriodicOrbit_liftedOrbit hη_per hη_mem hη_deriv hη_cont
  set x₀ := φ 0
  have hx₀_eq : x₀ = Ψ 0 y₀ := by simp [x₀, φ, hη_zero]
  have hK_red_compact : IsCompact (η '' Set.Icc 0 (2 * Real.pi)) := isCompact_Icc.image hη_cont
  have hK_red_sub : η '' Set.Icc 0 (2 * Real.pi) ⊆ W := by rintro _ ⟨θ, _, rfl⟩; exact hη_mem θ
  obtain ⟨V_red, F_cut, L_red, hV_red_open, hKV_red, hVW_red, hF_cut_smooth, hF_cut_lip_map,
      hF_cut_eq⟩ := exists_timeDependent_map_cutoff_on_Icc_prod_compact hK_red_compact h.isOpen_W
    hK_red_sub h.contDiffOn_reducedField (a := 0) (b := 2 * Real.pi)
  have hF_cut_lip : LipschitzWith L_red (TauCeti.timeDependentSuspension F_cut) :=
    LipschitzWith.of_dist_le_mul fun p q ↦ by
      rw [Prod.dist_eq, TauCeti.timeDependentSuspension_apply,
        TauCeti.timeDependentSuspension_apply, dist_self]
      exact max_le (by positivity) (hF_cut_lip_map.dist_le_mul p q)
  let Ξ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun θ y ↦ TauCeti.timeDependentFlow F_cut hF_cut_lip 0 θ y
  have hΞ_smooth : ContDiff ℝ 1 (Function.uncurry Ξ) :=
    (TauCeti.contDiff_timeDependentFlow hF_cut_lip 0 (by simpa using hF_cut_smooth)).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hη_eq_Ξ : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), η θ = Ξ θ y₀ := fun θ hθ ↦
    ODE_solution_unique_of_mem_Icc_right (v := F_cut) (s := fun _ ↦ Set.univ) (K := L_red)
      (a := 0) (b := 2 * Real.pi) (f := η) (g := fun s ↦ Ξ s y₀)
      (fun s _ ↦ (LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
        simpa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using
          hF_cut_lip_map.dist_le_mul (s, y₁) (s, y₂)).lipschitzOnWith)
      hη_cont.continuousOn
      (fun s hs ↦ by
        rw [hF_cut_eq s ⟨hs.1, hs.2.le⟩ (η s) (hKV_red ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩)]
        exact (hη_deriv s).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _)
      (hΞ_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun s _ ↦ (TauCeti.hasDerivAt_timeDependentFlow F_cut hF_cut_lip 0 s y₀).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _) (by simp [Ξ, hη_zero]) hθ
  have hΞ_mem_open : ∀ (V : Set (EuclideanSpace ℝ (Fin m))), IsOpen V →
      η '' Set.Icc 0 (2 * Real.pi) ⊆ V →
      ∀ᶠ y in 𝓝 y₀, ∀ θ ∈ Set.Icc 0 (2 * Real.pi), Ξ θ y ∈ V := fun V hVo hKV ↦
    isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ ↦
      (hΞ_smooth.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousAt.eventually
        (hVo.mem_nhds (show Ξ θ y₀ ∈ V by rw [← hη_eq_Ξ θ hθ]; exact hKV ⟨θ, hθ, rfl⟩))
  obtain ⟨V_v, v_cut, L_v, hV_v_open, hKV_v, _, hv_cut_smooth, hv_cut_lip, hv_cut_eq⟩ :=
    exists_lipschitz_contDiff_cutoff_on_compact (isCompact_Icc.image hφ_orb.continuous)
      h.isOpen_Ω (by rintro _ ⟨t, _, rfl⟩; exact hφ_orb.mem_domain t) h.contDiffOn_v
  obtain ⟨hφ_eq_Φ_v, hΦ_monodromy⟩ := fderiv_flowOfLipschitz_cutoff_eq_monodromy hφ_orb
    hV_v_open hKV_v hv_cut_smooth hv_cut_lip hv_cut_eq
  let Φ_v := TauCeti.flowOfLipschitz v_cut hv_cut_lip
  obtain ⟨V_Θ, gΘ_cut, _, hV_Θ_open, hKV_Θ, _, hgΘ_cut_smooth, _, hgΘ_cut_eq⟩ :=
    exists_timeDependent_map_cutoff_on_Icc_prod_compact hK_red_compact h.isOpen_W hK_red_sub
      (F := fun θ y ↦ (Θ θ y)⁻¹) (h.contDiffOn_Θ.inv fun p hp ↦ (h.pos_Θ p.1 p.2 hp.2).ne')
      (a := 0) (b := 2 * Real.pi)
  let τ : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), gΘ_cut s (Ξ s y)
  have hτ_y₀ : τ y₀ = T := intervalIntegral.integral_congr fun s hs ↦ by
    rw [Set.uIcc_of_le Real.two_pi_pos.le] at hs
    rw [← hη_eq_Ξ s hs]; exact hgΘ_cut_eq s hs (η s) (hKV_Θ ⟨s, hs, rfl⟩)
  have hτ_diff : DifferentiableAt ℝ τ y₀ := by
    let G : EuclideanSpace ℝ (Fin m) → ℝ → ℝ := fun y s ↦ gΘ_cut s (Ξ s y)
    have hG_c1 : ContDiff ℝ 1 (Function.uncurry G) :=
      hgΘ_cut_smooth.comp (contDiff_snd.prodMk (hΞ_smooth.comp (contDiff_snd.prodMk contDiff_fst)))
    have hG_hasFDeriv : ∀ y s, HasFDerivAt (fun z ↦ G z s)
        ((fderiv ℝ (Function.uncurry G) (y, s)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)) y := fun y s ↦
      (((hG_c1.differentiable one_ne_zero (y, s)).hasFDerivAt).comp y
        ((hasFDerivAt_id y).prodMk (hasFDerivAt_const s y))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hF'_cont : Continuous fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
        fderiv ℝ (fun z ↦ G z p.2) p.1 := by
      simp_rw [fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ (hG_hasFDeriv p.1 p.2).fderiv]
      exact (hG_c1.continuous_fderiv one_ne_zero).clm_comp continuous_const
    obtain ⟨C_G, hC_G⟩ := ((isCompact_closedBall y₀ 1).prod
      (isCompact_Icc (a := 0) (b := 2 * Real.pi))).exists_bound_of_continuousOn
      hF'_cont.continuousOn
    exact (hasFDerivAt_integral_of_dominated_of_fderiv_le''
      (F := G) (F' := fun y s ↦ fderiv ℝ (fun z ↦ G z s) y)
      (s := Metric.ball y₀ 1) (bound := fun _ ↦ C_G) (Metric.ball_mem_nhds y₀ zero_lt_one)
      (Eventually.of_forall fun _ ↦
        (hG_c1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hG_c1.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun s hs y hy ↦ by
        rw [Set.uIoc_of_le Real.two_pi_pos.le] at hs
        exact hC_G (y, s) ⟨Metric.ball_subset_closedBall hy, hs.1.le, hs.2⟩)
      intervalIntegrable_const
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun s _ y _ ↦
        (hG_hasFDeriv y s).differentiableAt.hasFDerivAt)).differentiableAt
  have hev_Ψ_V : ∀ᶠ y in 𝓝 y₀, ∀ θ ∈ Set.Icc 0 (2 * Real.pi), Ψ θ (Ξ θ y) ∈ V_v := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ ↦ ?_
    have h0_W : (θ, Ξ θ y₀) ∈ Set.univ ×ˢ W := by rw [← hη_eq_Ξ θ hθ]; exact ⟨trivial, hη_mem θ⟩
    have hc : ContinuousAt
        ((Function.uncurry Ψ) ∘ fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦ (z.2, Ξ z.2 z.1)) (y₀, θ) :=
      ContinuousAt.comp
        (h.contDiffOn_Ψ.continuousOn.continuousAt ((isOpen_univ.prod h.isOpen_W).mem_nhds h0_W))
        (continuous_snd.prodMk (hΞ_smooth.continuous.comp
          (continuous_snd.prodMk continuous_fst))).continuousAt
    refine hc.eventually (hV_v_open.mem_nhds ?_)
    change Ψ θ (Ξ θ y₀) ∈ V_v
    rw [← hη_eq_Ξ θ hθ, show Ψ θ (η θ) = φ (elapsedTime Θ η θ) by
      simp [φ, liftedOrbit, h.invAngle_elapsedTime hη_cont hη_mem hη_per θ]]
    exact hKV_v ⟨elapsedTime Θ η θ, ⟨elapsedTime_zero Θ η ▸
      (h.strictMono_elapsedTime hη_cont hη_mem).monotone hθ.1,
      (h.strictMono_elapsedTime hη_cont hη_mem).monotone hθ.2⟩, rfl⟩
  have hΦ_smooth : ContDiff ℝ 1 (Function.uncurry Φ_v) := by
    simpa using TauCeti.contDiff_flowOfLipschitz 0 v_cut hv_cut_lip hv_cut_smooth
  have hev_return :
      (fun y ↦ Φ_v (τ y) (Ψ 0 y)) =ᶠ[𝓝 y₀] (fun y ↦ Ψ 0 (Ξ (2 * Real.pi) y)) := by
    filter_upwards [hΞ_mem_open V_red hV_red_open hKV_red,
      hΞ_mem_open V_Θ hV_Θ_open hKV_Θ, hev_Ψ_V] with y hy_red hy_Θ hy_Ψ
    let η_y : ℝ → EuclideanSpace ℝ (Fin m) := fun θ ↦ Ξ θ y
    let t_y : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, gΘ_cut s (η_y s)
    let Q : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun θ ↦ Φ_v (τ y - t_y θ) (Ψ θ (η_y θ))
    have hQ_deriv : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt Q 0 θ := fun θ hθ_Icc ↦ by
      have hy_W : η_y θ ∈ W := hVW_red (hy_red θ hθ_Icc)
      have hη_y_d : HasDerivAt η_y (reducedField Θ Y θ (η_y θ)) θ := by
        have hd := TauCeti.hasDerivAt_timeDependentFlow F_cut hF_cut_lip 0 θ y
        rwa [hF_cut_eq θ hθ_Icc (η_y θ) (hy_red θ hθ_Icc)] at hd
      have hΨ_d : HasDerivAt (fun s ↦ Ψ s (η_y s)) ((Θ θ (η_y θ))⁻¹ • v (Ψ θ (η_y θ))) θ := by
        have hΨ_diff : DifferentiableAt ℝ (Function.uncurry Ψ) (θ, η_y θ) :=
          (h.contDiffOn_Ψ.contDiffAt ((isOpen_univ.prod h.isOpen_W).mem_nhds
            ⟨trivial, hy_W⟩)).differentiableAt one_ne_zero
        refine (hΨ_diff.hasFDerivAt.comp_hasDerivAt θ
          ((hasDerivAt_id θ).prodMk hη_y_d)).congr_deriv ?_
        have hscale : ((1 : ℝ), reducedField Θ Y θ (η_y θ)) =
            (Θ θ (η_y θ))⁻¹ • (Θ θ (η_y θ), Y θ (η_y θ)) := by
          ext <;> simp [reducedField_apply, inv_mul_cancel₀ (h.pos_Θ θ (η_y θ) hy_W).ne']
        rw [hscale, map_smul, h.conjugacy θ (η_y θ) hy_W]
      have ht_d : HasDerivAt (fun s ↦ τ y - t_y s) (-(Θ θ (η_y θ))⁻¹) θ := by
        have ht_y_d : HasDerivAt t_y (gΘ_cut θ (η_y θ)) θ :=
          ((hgΘ_cut_smooth.continuous.comp (continuous_id.prodMk (hΞ_smooth.continuous.comp
            (continuous_id.prodMk (continuous_const (y := y)))))).integral_hasStrictDerivAt 0
            θ).hasDerivAt
        have hd := (hasDerivAt_const θ (τ y)).sub ht_y_d
        rwa [zero_sub, hgΘ_cut_eq θ hθ_Icc (η_y θ) (hy_Θ θ hθ_Icc)] at hd
      set s₀ := τ y - t_y θ; set z₀ := Ψ θ (η_y θ)
      have hΦ_diff : DifferentiableAt ℝ (Function.uncurry Φ_v) (s₀, z₀) :=
        hΦ_smooth.differentiable one_ne_zero (s₀, z₀)
      refine (hΦ_diff.hasFDerivAt.comp_hasDerivAt θ (ht_d.prodMk hΨ_d)).congr_deriv ?_
      have hsplit : (-(Θ θ (η_y θ))⁻¹, (Θ θ (η_y θ))⁻¹ • v z₀) =
          (-(Θ θ (η_y θ))⁻¹) • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))) +
          (Θ θ (η_y θ))⁻¹ • ((0 : ℝ), v z₀) := by ext <;> simp
      rw [hsplit, map_add, map_smul, map_smul]
      have h_fst : fderiv ℝ (Function.uncurry Φ_v) (s₀, z₀) (1, 0) = v_cut (Φ_v s₀ z₀) :=
        ((hΦ_diff.hasFDerivAt.comp_hasDerivAt s₀
          ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ z₀))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) : HasDerivAt (fun r ↦ Φ_v r z₀) _ s₀).unique
          (TauCeti.hasDerivAt_flowOfLipschitz hv_cut_lip z₀ s₀)
      have h_snd : fderiv ℝ (Function.uncurry Φ_v) (s₀, z₀) (0, v z₀) = v_cut (Φ_v s₀ z₀) := by
        have h1 : HasFDerivAt (Φ_v s₀) ((fderiv ℝ (Function.uncurry Φ_v) (s₀, z₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ _)) z₀ :=
          (hΦ_diff.hasFDerivAt.comp z₀ ((hasFDerivAt_const s₀ z₀).prodMk
            (hasFDerivAt_id z₀))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        rw [show fderiv ℝ (Function.uncurry Φ_v) (s₀, z₀) (0, v z₀) =
            fderiv ℝ (Φ_v s₀) z₀ (v_cut z₀) by rw [← hv_cut_eq _ (hy_Ψ θ hθ_Icc), h1.fderiv]; rfl]
        exact Flow.fderiv_apply_of_hasDerivAt
          (by simpa only [Flow.map_zero_apply] using
            TauCeti.hasDerivAt_flowOfLipschitz hv_cut_lip z₀ 0)
          (by simpa only [Flow.map_zero_apply] using
            TauCeti.hasDerivAt_flowOfLipschitz hv_cut_lip (Φ_v s₀ z₀) 0)
          (TauCeti.differentiable_flowOfLipschitz_apply hv_cut_lip hv_cut_smooth s₀ z₀)
      rw [h_fst, h_snd, neg_smul, neg_add_cancel]
    have hQ_eq := (convex_Icc (0 : ℝ) (2 * Real.pi)).is_const_of_fderivWithin_eq_zero
      (fun θ hθ ↦ (hQ_deriv θ hθ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ by
        rw [(hQ_deriv θ hθ).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc Real.two_pi_pos θ hθ)]; ext; simp)
      (left_mem_Icc.2 Real.two_pi_pos.le) (right_mem_Icc.2 Real.two_pi_pos.le)
    have hperΨ : Ψ (2 * Real.pi) (η_y (2 * Real.pi)) = Ψ 0 (η_y (2 * Real.pi)) := by
      simpa using h.periodic_Ψ 0 (η_y (2 * Real.pi))
    have ht2 : t_y (2 * Real.pi) = τ y := rfl
    rwa [show Q 0 = Φ_v (τ y) (Ψ 0 y) by simp [Q, t_y, η_y, Ξ],
      show Q (2 * Real.pi) = Ψ 0 (Ξ (2 * Real.pi) y) by
        simp [Q, ht2, hperΨ, η_y, Flow.map_zero_apply]] at hQ_eq
  have hΨ_diff_0 : DifferentiableAt ℝ (Function.uncurry Ψ) ((0 : ℝ), y₀) :=
    (h.contDiffOn_Ψ.contDiffAt ((isOpen_univ.prod h.isOpen_W).mem_nhds
      ⟨trivial, h.mem_W_y₀⟩)).differentiableAt one_ne_zero
  have hΨ0_diff : DifferentiableAt ℝ (Ψ 0) y₀ :=
    ((hΨ_diff_0.hasFDerivAt.comp y₀ ((hasFDerivAt_const (0 : ℝ) y₀).prodMk
      (hasFDerivAt_id y₀))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).differentiableAt
  have hΦ_diff_Tx₀ : DifferentiableAt ℝ (Function.uncurry Φ_v) (T, x₀) :=
    hΦ_smooth.differentiable one_ne_zero (T, x₀)
  have hlhs_fderiv : HasFDerivAt (fun y ↦ Φ_v (τ y) (Ψ 0 y))
      ((fderiv ℝ (Function.uncurry Φ_v) (T, x₀)).comp
        ((fderiv ℝ τ y₀).prod (fderiv ℝ (Ψ 0) y₀))) y₀ := by
    have h1 : HasFDerivAt (Function.uncurry Φ_v)
        (fderiv ℝ (Function.uncurry Φ_v) (T, x₀)) (τ y₀, Ψ 0 y₀) := by
      rw [hτ_y₀, ← hx₀_eq]; exact hΦ_diff_Tx₀.hasFDerivAt
    exact (h1.comp y₀ (hτ_diff.hasFDerivAt.prodMk hΨ0_diff.hasFDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hΞ_2pi_y₀ : Ξ (2 * Real.pi) y₀ = y₀ := by
    rw [← hη_eq_Ξ (2 * Real.pi) ⟨Real.two_pi_pos.le, le_rfl⟩, hη_per.eq, hη_zero]
  have hrhs_fderiv : HasFDerivAt (Ψ 0 ∘ Ξ (2 * Real.pi))
      ((fderiv ℝ (Ψ 0) y₀).comp (fderiv ℝ (Ξ (2 * Real.pi)) y₀)) y₀ :=
    (by rw [hΞ_2pi_y₀]; exact hΨ0_diff.hasFDerivAt : HasFDerivAt (Ψ 0) _ _).comp y₀
      (TauCeti.differentiable_timeDependentFlow hF_cut_lip hF_cut_smooth 0 (2 * Real.pi)
        y₀).hasFDerivAt
  have hfderiv_rel := (hlhs_fderiv.congr_of_eventuallyEq hev_return.symm).unique hrhs_fderiv
  have hΦ_fst : fderiv ℝ (Function.uncurry Φ_v) (T, x₀) (1, 0) = v x₀ := by
    have h2 : HasDerivAt (fun r ↦ Φ_v r x₀) (fderiv ℝ (Function.uncurry Φ_v) (T, x₀) (1, 0)) T :=
      (hΦ_diff_Tx₀.hasFDerivAt.comp_hasDerivAt T ((hasDerivAt_id T).prodMk
        (hasDerivAt_const T x₀))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hΦTx₀ : Φ_v T x₀ = x₀ := by
      rw [← hφ_eq_Φ_v T ⟨hφ_orb.period_pos.le, le_rfl⟩, hφ_orb.periodic.eq]
    rw [h2.unique (TauCeti.hasDerivAt_flowOfLipschitz hv_cut_lip x₀ T), hΦTx₀,
      hv_cut_eq x₀ (hKV_v ⟨0, ⟨le_rfl, hφ_orb.period_pos.le⟩, rfl⟩)]
  have hΦ_snd : ∀ z, fderiv ℝ (Function.uncurry Φ_v) (T, x₀) (0, z) = fderiv ℝ (Φ_v T) x₀ z :=
    fun z ↦ by
      have hd : HasFDerivAt (Φ_v T) ((fderiv ℝ (Function.uncurry Φ_v) (T, x₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ _)) x₀ :=
        (hΦ_diff_Tx₀.hasFDerivAt.comp x₀ ((hasFDerivAt_const T x₀).prodMk
          (hasFDerivAt_id x₀))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      rw [hd.fderiv]; rfl
  have hΞ_monodromy : fderiv ℝ (Ξ (2 * Real.pi)) y₀ = Matrix.toEuclideanCLM (𝕜 := ℝ)
      (TauCeti.dysonSeriesLeft
        (fun θ ↦ euclideanJacobian (reducedField Θ Y θ) (η θ)) (2 * Real.pi)) := by
    have hprop_Ξ := TauCeti.fderiv_timeDependentFlow_eq_dysonSeriesLeft hF_cut_lip hF_cut_smooth
      0 (2 * Real.pi) y₀
    simp only [zero_add, sub_zero] at hprop_Ξ
    have hA_cont : Continuous fun θ ↦ euclideanJacobian (reducedField Θ Y θ) (η θ) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp_rw [euclideanJacobian_apply]
      have hpart : ∀ θ, fderiv ℝ (reducedField Θ Y θ) (η θ) =
          (fderiv ℝ (Function.uncurry (reducedField Θ Y)) (θ, η θ)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin m))) := fun θ ↦
        (((h.contDiffOn_reducedField.contDiffAt ((isOpen_univ.prod h.isOpen_W).mem_nhds
          ⟨trivial, hη_mem θ⟩)).differentiableAt one_ne_zero).hasFDerivAt.comp (η θ)
          ((hasFDerivAt_const θ (η θ)).prodMk (hasFDerivAt_id (η θ)))).fderiv
      simp_rw [hpart]
      exact (PiLp.continuous_apply 2 _ i).comp
        (((h.contDiffOn_reducedField.continuousOn_fderiv_of_isOpen (isOpen_univ.prod h.isOpen_W)
          le_rfl).comp_continuous (continuous_id.prodMk hη_cont) fun θ ↦ ⟨trivial, hη_mem θ⟩
          ).clm_comp continuous_const |>.clm_apply continuous_const)
    rw [toEuclideanCLM_dysonSeriesLeft hA_cont]
    simp_rw [toEuclideanCLM_euclideanJacobian]
    rw [hprop_Ξ]
    have hM₁ : Continuous fun θ ↦ fderiv ℝ (F_cut θ) (Ξ θ y₀) := by
      have hpart : ∀ θ, fderiv ℝ (F_cut θ) (Ξ θ y₀) =
          (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ F_cut p.1 p.2) (θ, Ξ θ y₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ _) := fun θ ↦
        ((hF_cut_smooth.differentiable one_ne_zero (θ, Ξ θ y₀)).hasFDerivAt.comp (Ξ θ y₀)
          ((hasFDerivAt_const θ _).prodMk (hasFDerivAt_id _))).fderiv
      simp_rw [hpart]
      exact ((hF_cut_smooth.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk
        (hΞ_smooth.continuous.comp (continuous_id.prodMk continuous_const)))).clm_comp
        continuous_const
    let L_clm : Matrix (Fin m) (Fin m) ℝ →L[ℝ]
        (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
    have hM₂ : Continuous fun θ ↦ fderiv ℝ (reducedField Θ Y θ) (η θ) := by
      have hL : (fun θ ↦ fderiv ℝ (reducedField Θ Y θ) (η θ)) =
          fun θ ↦ L_clm (euclideanJacobian (reducedField Θ Y θ) (η θ)) := by
        ext θ w i
        have hLa : ∀ M, L_clm M = Matrix.toEuclideanCLM (𝕜 := ℝ) M := fun _ ↦ rfl
        rw [hLa, toEuclideanCLM_euclideanJacobian]
      rw [hL]; exact L_clm.continuous.comp hA_cont
    exact dysonSeriesLeft_eq_of_eqOn_Icc hM₁ hM₂ Real.two_pi_pos.le fun s hs ↦ by
      rw [← hη_eq_Ξ s hs]
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hV_red_open.mem_nhds (hKV_red ⟨s, hs, rfl⟩)] with z hz
      exact hF_cut_eq s hs z hz
  have hv_transverse : v x₀ ∉ LinearMap.range (fderiv ℝ (Ψ 0) y₀).toLinearMap := by
    rintro ⟨w, hw⟩; apply h.transverse_at_y₀
    have hconj0 := h.conjugacy 0 y₀ h.mem_W_y₀
    have hsplit : (Θ 0 y₀, Y 0 y₀) =
        Θ 0 y₀ • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) + (0, Y 0 y₀) := by ext <;> simp
    have hdθ : fderiv ℝ (Function.uncurry Ψ) ((0 : ℝ), y₀) (1, 0) = deriv (fun θ ↦ Ψ θ y₀) 0 :=
      (((hΨ_diff_0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk
        (hasDerivAt_const (0 : ℝ) y₀))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).deriv).symm
    have hdy : fderiv ℝ (Function.uncurry Ψ) ((0 : ℝ), y₀) (0, Y 0 y₀) =
        fderiv ℝ (Ψ 0) y₀ (Y 0 y₀) := by
      have hd : HasFDerivAt (Ψ 0) ((fderiv ℝ (Function.uncurry Ψ) ((0 : ℝ), y₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ _)) y₀ :=
        (hΨ_diff_0.hasFDerivAt.comp y₀ ((hasFDerivAt_const (0 : ℝ) y₀).prodMk
          (hasFDerivAt_id y₀))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      rw [hd.fderiv]; rfl
    rw [hsplit, map_add, map_smul, hdθ, hdy, ← hx₀_eq] at hconj0
    refine ⟨(Θ 0 y₀)⁻¹ • (w - Y 0 y₀), ?_⟩
    rw [map_smul, map_sub]
    change (Θ 0 y₀)⁻¹ • (fderiv ℝ (Ψ 0) y₀ w - fderiv ℝ (Ψ 0) y₀ (Y 0 y₀)) = _
    have hw' : fderiv ℝ (Ψ 0) y₀ w = v x₀ := hw
    rw [hw', ← hconj0, add_sub_cancel_right, smul_smul,
      inv_mul_cancel₀ (h.pos_Θ 0 y₀ h.mem_W_y₀).ne', one_smul]
  let L_mon := (Matrix.toEuclideanCLM (𝕜 := ℝ) (periodicMonodromyMatrix v φ T)).toLinearMap
  let L₀ := (fderiv ℝ (Ψ 0) y₀).toLinearMap
  let M_red_mat := TauCeti.dysonSeriesLeft
    (fun θ ↦ euclideanJacobian (reducedField Θ Y θ) (η θ)) (2 * Real.pi)
  let M_red := (Matrix.toEuclideanCLM (𝕜 := ℝ) M_red_mat).toLinearMap
  let ℓ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ := -(fderiv ℝ τ y₀).toLinearMap
  have hL_apply : ∀ w, L_mon (L₀ w) = ℓ w • v x₀ + L₀ (M_red w) := fun w ↦ by
    have hrel_w := congrArg (fun S : EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 1)) ↦ S w) hfderiv_rel
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] at hrel_w
    have hsplit : (fderiv ℝ τ y₀ w, fderiv ℝ (Ψ 0) y₀ w) =
        fderiv ℝ τ y₀ w • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))) +
        (0, fderiv ℝ (Ψ 0) y₀ w) := by ext <;> simp
    have hΦ_m : fderiv ℝ (Φ_v T) x₀ =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (periodicMonodromyMatrix v φ T) := hΦ_monodromy
    rw [hsplit, map_add, map_smul, hΦ_fst, hΦ_snd, hΦ_m, hΞ_monodromy] at hrel_w
    have hrel_w' : fderiv ℝ τ y₀ w • v x₀ + L_mon (L₀ w) = L₀ (M_red w) := hrel_w
    exact (eq_neg_add_of_add_eq hrel_w').trans (by simp [ℓ, neg_smul])
  have htoMatrix_M_red : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis M_red = M_red_mat :=
    LinearMap.toMatrix_toLin (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis M_red_mat
  rw [← Matrix.charpoly_toLin (periodicMonodromyMatrix v φ T)
    (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis]
  have hfact := charpoly_eq_X_sub_one_mul_of_transverse_split
    (by simp [finrank_euclideanSpace]) h.injective_fderiv_Ψ_zero hv_transverse
    hφ_orb.toEuclideanCLM_monodromy_velocity hL_apply
  rwa [htoMatrix_M_red] at hfact

end IsTransverseAngularReduction

/-! ### Planar Harmonic Oscillator vs Planar Limit Cycle Witnesses -/

/-- Planar linear harmonic oscillator field `v(x, y) = (-y, x)` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarHarmonicField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x.ofLp 1, x.ofLp 0]

theorem planarHarmonicField_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarHarmonicField x = WithLp.toLp 2 ![-x.ofLp 1, x.ofLp 0] := by rfl

/-- Unit-circle periodic trajectory `φ(t) = (cos t, sin t)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarUnitCircleOrbit (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t]

theorem planarUnitCircleOrbit_def (t : ℝ) :
    planarUnitCircleOrbit t = WithLp.toLp 2 ![Real.cos t, Real.sin t] := by rfl

/-- Quadratic energy `H(x, y) = ((x^2 + y^2) / 2)` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarHarmonicEnergy (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) / 2

theorem planarHarmonicEnergy_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarHarmonicEnergy x = ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) / 2 := by rfl

/-- Canonical planar limit-cycle vector field
`v(x, y) = (-y + x(1 - x^2 - y^2), x + y(1 - x^2 - y^2))` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarLimitCycleField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let r2 := (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2
  WithLp.toLp 2 ![-x.ofLp 1 + x.ofLp 0 * (1 - r2), x.ofLp 0 + x.ofLp 1 * (1 - r2)]

theorem planarLimitCycleField_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarLimitCycleField x =
      WithLp.toLp 2
        ![-x.ofLp 1 + x.ofLp 0 * (1 - ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2)),
          x.ofLp 0 + x.ofLp 1 * (1 - ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2))] := by rfl

/-- The unit-circle trajectory `planarUnitCircleOrbit` solves `φ' t = planarHarmonicField (φ t)`. -/
theorem hasDerivAt_planarUnitCircleOrbit (t : ℝ) :
    HasDerivAt planarUnitCircleOrbit (planarHarmonicField (planarUnitCircleOrbit t)) t := by
  have hpi : HasDerivAt (fun s ↦ (planarUnitCircleOrbit s).ofLp)
      ((planarHarmonicField (planarUnitCircleOrbit t)).ofLp) t := hasDerivAt_pi.2 fun i ↦ by
    fin_cases i
    · simpa [planarUnitCircleOrbit, planarHarmonicField] using Real.hasDerivAt_cos t
    · simpa [planarUnitCircleOrbit, planarHarmonicField] using Real.hasDerivAt_sin t
  exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) 2
    (planarUnitCircleOrbit t).ofLp).comp_hasDerivAt t hpi).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- `planarUnitCircleOrbit` is an autonomous periodic orbit of `planarHarmonicField` on `univ` with
minimal period `2 * Real.pi`. -/
theorem isAutonomousPeriodicOrbit_planarHarmonic :
    IsAutonomousPeriodicOrbit planarHarmonicField Set.univ planarUnitCircleOrbit (2 * Real.pi) := by
  refine (isAutonomousPeriodicOrbit_iff _ _ _ _).2
    ⟨isOpen_univ, (contDiff_piLp' 2 fun i ↦ ?_).contDiffOn, Real.two_pi_pos,
      fun t ↦ by ext i; fin_cases i <;> simp [planarUnitCircleOrbit, Real.cos_add_two_pi,
        Real.sin_add_two_pi],
      fun _ ↦ trivial, hasDerivAt_planarUnitCircleOrbit, fun t ht heq ↦ ?_⟩
  · fin_cases i
    · exact (contDiff_piLp_apply (p := 2) (i := 1)).neg
    · exact contDiff_piLp_apply (p := 2) (i := 0)
  · have hc : Real.cos t = 1 := by
      simpa [planarUnitCircleOrbit] using congrArg (fun z ↦ z.ofLp 0) heq
    exact ht.1.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_pi_pos, ht.1])
      ht.2).1 hc)

/-- The periodic monodromy matrix of the planar harmonic oscillator over `[0, 2π]` is `1`, so its
characteristic polynomial `(X - 1)^2` has algebraic multiplicity `2` at `1` while the quadratic
energy `planarHarmonicEnergy` is a regular $C^1$ first integral on `univ`. -/
theorem planarHarmonic_monodromy_and_firstIntegral :
    periodicMonodromyMatrix planarHarmonicField planarUnitCircleOrbit (2 * Real.pi) = 1 ∧
      Polynomial.rootMultiplicity 1
        (periodicMonodromyMatrix planarHarmonicField planarUnitCircleOrbit
          (2 * Real.pi)).charpoly = 2 ∧
      IsC1FirstIntegralOn planarHarmonicField Set.univ planarHarmonicEnergy ∧
      ∀ x ∈ Set.range planarUnitCircleOrbit, gradient planarHarmonicEnergy x ≠ 0 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]
  have hlin : planarHarmonicField = Matrix.toEuclideanCLM (𝕜 := ℝ) J := by
    ext x i
    have h1 := congrFun (Matrix.ofLp_toEuclideanCLM (𝕜 := ℝ) J x) i
    fin_cases i <;> simpa [planarHarmonicField, J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      using h1.symm
  have hjac : ∀ x, euclideanJacobian planarHarmonicField x = J := fun x ↦
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).toEquiv.injective (by
      change Matrix.toEuclideanCLM (𝕜 := ℝ) _ = Matrix.toEuclideanCLM (𝕜 := ℝ) J
      rw [toEuclideanCLM_euclideanJacobian, hlin, ContinuousLinearMap.fderiv])
  let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ Matrix.of ![![Real.cos t, -Real.sin t], ![Real.sin t, Real.cos t]]
  have hPhi : ∀ t, R t =
      variationalFundamentalMatrix planarHarmonicField planarUnitCircleOrbit t := fun t ↦ by
    have hf : ∀ s, HasDerivAt R (J * R s) s := fun s ↦
      hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ by
        rw [show (J * R s) i j = ∑ k : Fin 2, J i k * R s k j from Matrix.mul_apply,
          Fin.sum_univ_two]
        fin_cases i <;> fin_cases j
        · simpa [R, J] using Real.hasDerivAt_cos s
        · simp only [R, J, Matrix.of_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one,
            Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, neg_mul, one_mul, zero_add]
          exact (Real.hasDerivAt_sin s).neg
        · simpa [R, J] using Real.hasDerivAt_sin s
        · simpa [R, J] using Real.hasDerivAt_cos s
    have heq := TauCeti.eq_dysonSeriesLeft_mul continuous_const hf t
    rw [show R 0 = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [R], mul_one] at heq
    simpa [variationalFundamentalMatrix_def, hjac] using heq
  have hmon :
      periodicMonodromyMatrix planarHarmonicField planarUnitCircleOrbit (2 * Real.pi) = 1 := by
    rw [periodicMonodromyMatrix_def, ← hPhi (2 * Real.pi)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [R]
  have hH_fd : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt planarHarmonicEnergy (innerSL ℝ x) x := fun x ↦ by
    rw [show planarHarmonicEnergy = fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 by
      ext z; simp [planarHarmonicEnergy, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; ring]
    exact (((hasStrictFDerivAt_norm_sq x).hasFDerivAt :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) (2 • innerSL ℝ x) x).const_mul
      (1 / 2 : ℝ)).congr_fderiv (by ext w; simp [innerSL_apply_apply])
  refine ⟨hmon, by
    rw [hmon, Matrix.charpoly_one, Fintype.card_fin,
      show (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 by simp]
    exact Polynomial.rootMultiplicity_X_sub_C_pow 1 2,
    (isC1FirstIntegralOn_iff _ _ _).2 ⟨isOpen_univ, ?_, fun x _ ↦ ?_⟩, ?_⟩
  · exact (((contDiff_piLp_apply (p := 2) (i := 0)).pow 2).add
      ((contDiff_piLp_apply (p := 2) (i := 1)).pow 2)).div_const 2 |>.contDiffOn
  · rw [(hH_fd x).fderiv]
    simp [innerSL_apply_apply, planarHarmonicField, PiLp.inner_apply, Fin.sum_univ_two]; ring
  · rintro _ ⟨t, rfl⟩ hgrad
    have h0 : inner ℝ (gradient planarHarmonicEnergy (planarUnitCircleOrbit t))
        (planarUnitCircleOrbit t) = 0 := by rw [hgrad, inner_zero_left]
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient, (hH_fd _).fderiv] at h0
    simp only [innerSL_apply_apply, planarUnitCircleOrbit, PiLp.inner_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      conj_trivial] at h0
    nlinarith [Real.cos_sq_add_sin_sq t]

/-- The explicit $2 \times 2$ periodic monodromy matrix of `planarLimitCycleField` along
`planarUnitCircleOrbit` at period `2 * Real.pi` is `diag(exp(-4π), 1)`. -/
theorem periodicMonodromyMatrix_planarLimitCycle :
    periodicMonodromyMatrix planarLimitCycleField planarUnitCircleOrbit (2 * Real.pi) =
      Matrix.of ![![Real.exp (-4 * Real.pi), 0], ![0, 1]] := by
  let J : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Matrix.of ![![-2 * Real.cos t ^ 2, -1 - 2 * Real.cos t * Real.sin t],
      ![1 - 2 * Real.cos t * Real.sin t, -2 * Real.sin t ^ 2]]
  have hjac : ∀ t, euclideanJacobian planarLimitCycleField (planarUnitCircleOrbit t) = J t := by
    intro t
    let x := planarUnitCircleOrbit t
    let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hx0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) p0 x :=
      PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0
    have hx1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) p1 x :=
      PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 1
    have h1mr2 : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 - ((z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2))
        (-((2 * x.ofLp 0) • p0 + (2 * x.ofLp 1) • p1)) x := by
      have hr2 := (hx0.pow 2).add (hx1.pow 2)
      exact ((hasFDerivAt_const (1 : ℝ) x).sub hr2).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp)
    have hv0 : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          -z.ofLp 1 + z.ofLp 0 * (1 - ((z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2)))
        ((1 - 3 * x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) • p0 +
          (-1 - 2 * x.ofLp 0 * x.ofLp 1) • p1) x :=
      (hx1.neg.add (hx0.mul h1mr2)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp; ring)
    have hv1 : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          z.ofLp 0 + z.ofLp 1 * (1 - ((z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2)))
        ((1 - 2 * x.ofLp 0 * x.ofLp 1) • p0 +
          (1 - x.ofLp 0 ^ 2 - 3 * x.ofLp 1 ^ 2) • p1) x :=
      (hx0.add (hx1.mul h1mr2)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp; ring)
    have hpi : HasFDerivAt (fun z ↦ (planarLimitCycleField z).ofLp)
        (ContinuousLinearMap.pi
          ![(1 - 3 * x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) • p0 +
              (-1 - 2 * x.ofLp 0 * x.ofLp 1) • p1,
            (1 - 2 * x.ofLp 0 * x.ofLp 1) • p0 +
              (1 - x.ofLp 0 ^ 2 - 3 * x.ofLp 1 ^ 2) • p1]) x :=
      hasFDerivAt_pi.2 fun k ↦ by
        fin_cases k
        · exact hv0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        · exact hv1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hfd : HasFDerivAt planarLimitCycleField _ x :=
      ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) 2
        (planarLimitCycleField x).ofLp).comp x hpi).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hcs := Real.cos_sq_add_sin_sq t
    ext i j
    rw [euclideanJacobian_apply, hfd.fderiv]
    fin_cases i <;> fin_cases j <;>
      simp [J, x, planarUnitCircleOrbit, p0, p1, EuclideanSpace.basisFun_apply]
    · linear_combination -hcs
    · linear_combination -hcs
  let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Matrix.of ![![Real.exp (-2 * t) * Real.cos t, -Real.sin t],
      ![Real.exp (-2 * t) * Real.sin t, Real.cos t]]
  have hJ_cont : Continuous J := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · change Continuous fun t ↦ -2 * Real.cos t ^ 2; fun_prop
    · change Continuous fun t ↦ -1 - 2 * Real.cos t * Real.sin t; fun_prop
    · change Continuous fun t ↦ 1 - 2 * Real.cos t * Real.sin t; fun_prop
    · change Continuous fun t ↦ -2 * Real.sin t ^ 2; fun_prop
  have hΦ_deriv : ∀ s, HasDerivAt Φ (J s * Φ s) s := fun s ↦
    hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (-2 * r)) (-2 * Real.exp (-2 * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2)).exp
      have hcs := Real.cos_sq_add_sin_sq s
      rw [show (J s * Φ s) i j = ∑ k : Fin 2, J s i k * Φ s k j from Matrix.mul_apply,
        Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp only [Φ, J, Matrix.of_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      · refine (hexp.mul (Real.hasDerivAt_cos s)).congr_deriv ?_
        linear_combination 2 * Real.exp (-2 * s) * Real.cos s * hcs
      · refine (Real.hasDerivAt_sin s).neg.congr_deriv ?_
        ring
      · refine (hexp.mul (Real.hasDerivAt_sin s)).congr_deriv ?_
        linear_combination 2 * Real.exp (-2 * s) * Real.sin s * hcs
      · refine (Real.hasDerivAt_cos s).congr_deriv ?_
        ring
  have heq := TauCeti.eq_dysonSeriesLeft_mul hJ_cont hΦ_deriv (2 * Real.pi)
  rw [show Φ 0 = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [Φ], mul_one] at heq
  rw [periodicMonodromyMatrix_def, variationalFundamentalMatrix_def]
  simp_rw [hjac]
  rw [← heq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Φ]
  ring

/-- Polar coordinate reduction `Ψ θ y = ((1 + y₀) cos θ, (1 + y₀) sin θ)` on `{y | -1 < y₀}` for the
canonical planar limit-cycle system `planarLimitCycleField`, together with its lifted unit-circle
orbit, explicit monodromy matrix `diag(exp(-4π), 1)`, monodromy characteristic polynomial
`(X - 1)(X - e^{-4π})`, algebraic multiplicity `1` at `1`, full orbitwise gradient vanishing for
any local $C^1$ first integral, and non-existence of any regular local $C^1$ first integral. -/
theorem planarLimitCycle_monodromy_and_nonintegrability :
    IsAutonomousPeriodicOrbit planarLimitCycleField Set.univ planarUnitCircleOrbit (2 * Real.pi) ∧
      periodicMonodromyMatrix planarLimitCycleField planarUnitCircleOrbit (2 * Real.pi) =
        Matrix.of ![![Real.exp (-4 * Real.pi), 0], ![0, 1]] ∧
      (periodicMonodromyMatrix planarLimitCycleField planarUnitCircleOrbit
          (2 * Real.pi)).charpoly =
        (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (Real.exp (-4 * Real.pi))) ∧
      Polynomial.rootMultiplicity 1
        (periodicMonodromyMatrix planarLimitCycleField planarUnitCircleOrbit
          (2 * Real.pi)).charpoly = 1 ∧
      (∀ (U : Set (EuclideanSpace ℝ (Fin 2))) (H : EuclideanSpace ℝ (Fin 2) → ℝ),
        Set.range planarUnitCircleOrbit ⊆ U → IsC1FirstIntegralOn planarLimitCycleField U H →
          ∀ t : ℝ, gradient H (planarUnitCircleOrbit t) = 0) ∧
      ¬ ∃ (U : Set (EuclideanSpace ℝ (Fin 2))) (H : EuclideanSpace ℝ (Fin 2) → ℝ),
          Set.range planarUnitCircleOrbit ⊆ U ∧
            IsC1FirstIntegralOn planarLimitCycleField U H ∧
            ∀ x ∈ Set.range planarUnitCircleOrbit, gradient H x ≠ 0 := by
  let W : Set (EuclideanSpace ℝ (Fin 1)) := {y | -1 < y.ofLp 0}
  let Ψ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun θ y ↦ WithLp.toLp 2 ![(1 + y.ofLp 0) * Real.cos θ, (1 + y.ofLp 0) * Real.sin θ]
  let Θ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
  let Y : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ y ↦ WithLp.toLp 2 ![(1 + y.ofLp 0) * (1 - (1 + y.ofLp 0) ^ 2)]
  have hΨ_fderiv : ∀ θ y, HasFDerivAt (Function.uncurry Ψ)
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))).smulRight
          (WithLp.toLp 2 ![-(1 + y.ofLp 0) * Real.sin θ, (1 + y.ofLp 0) * Real.cos θ]) +
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1)))).smulRight
          (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])) (θ, y) := fun θ y ↦ by
    have hθ : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.1)
        (ContinuousLinearMap.fst ℝ ℝ _) (θ, y) := hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.2)
        (ContinuousLinearMap.snd ℝ ℝ _) (θ, y) := hasFDerivAt_snd
    have hy : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.2.ofLp 0)
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (ContinuousLinearMap.snd ℝ ℝ _))
        (θ, y) :=
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 0).comp (θ, y) hsnd).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hr : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 + p.2.ofLp 0)
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (ContinuousLinearMap.snd ℝ ℝ _))
        (θ, y) :=
      (((hasFDerivAt_const (1 : ℝ) (θ, y)).add hy).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (by simp)
    have hcos : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ Real.cos p.1)
        ((ContinuousLinearMap.fst ℝ ℝ _).smulRight (-Real.sin θ)) (θ, y) := by
      have hd := ((Real.hasDerivAt_cos θ).hasFDerivAt.comp (θ, y) hθ).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      exact hd.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
    have hsin : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ Real.sin p.1)
        ((ContinuousLinearMap.fst ℝ ℝ _).smulRight (Real.cos θ)) (θ, y) := by
      have hd := ((Real.hasDerivAt_sin θ).hasFDerivAt.comp (θ, y) hθ).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      exact hd.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
    let L0 := (1 + y.ofLp 0) • (ContinuousLinearMap.fst ℝ ℝ _).smulRight (-Real.sin θ) +
      Real.cos θ • ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (ContinuousLinearMap.snd ℝ ℝ _))
    let L1 := (1 + y.ofLp 0) • (ContinuousLinearMap.fst ℝ ℝ _).smulRight (Real.cos θ) +
      Real.sin θ • ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (ContinuousLinearMap.snd ℝ ℝ _))
    have hpi : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (Ψ p.1 p.2).ofLp)
        (ContinuousLinearMap.pi ![L0, L1]) (θ, y) := hasFDerivAt_pi.2 fun i ↦ by
      fin_cases i
      · exact (hr.mul hcos).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      · exact (hr.mul hsin).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine (((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) 2
      (Ψ θ y).ofLp).comp (θ, y) hpi).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_)
    ext i; fin_cases i <;> simp [L0, L1] <;> ring
  have hΨ0_fderiv : HasFDerivAt (Ψ 0)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).smulRight (WithLp.toLp 2 ![1, 0])) 0 :=
    (((hΨ_fderiv 0 0).comp (0 : EuclideanSpace ℝ (Fin 1))
      ((hasFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 1))).prodMk
        (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 1))))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (by ext w i; fin_cases i <;> simp)
  have hred : IsTransverseAngularReduction planarLimitCycleField Set.univ W Ψ Θ Y 0 := by
    refine ⟨isOpen_univ, isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0), ?_, ?_,
      fun θ y ↦ by ext i; fin_cases i <;> simp [Ψ, Real.cos_add_two_pi, Real.sin_add_two_pi],
      fun _ _ _ ↦ trivial, fun θ₁ θ₂ y₁ y₂ hy₁ hy₂ hpos hlt heq ↦ ?_, by simp [W], ?_, ?_,
      contDiffOn_const, fun _ _ ↦ rfl, fun _ _ _ ↦ zero_lt_one, ?_, fun _ _ ↦ rfl, fun θ y _ ↦ ?_⟩
    · refine (contDiff_piLp' 2 fun i ↦ ?_).contDiffOn
      have hx0 := contDiff_piLp_apply (𝕜 := ℝ) (n := (1 : WithTop ℕ∞)) (p := 2)
        (E := fun _ : Fin 2 ↦ ℝ) (i := 0)
      have hx1 := contDiff_piLp_apply (𝕜 := ℝ) (n := (1 : WithTop ℕ∞)) (p := 2)
        (E := fun _ : Fin 2 ↦ ℝ) (i := 1)
      fin_cases i
      · exact hx1.neg.add (hx0.mul (contDiff_const.sub ((hx0.pow 2).add (hx1.pow 2))))
      · exact hx0.add (hx1.mul (contDiff_const.sub ((hx0.pow 2).add (hx1.pow 2))))
    · refine (contDiff_piLp' 2 fun i ↦ ?_).contDiffOn
      have hp1 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.1) := contDiff_fst
      have hp2 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 + p.2.ofLp 0) :=
        contDiff_const.add ((contDiff_piLp_apply (p := 2) (i := 0)).comp contDiff_snd)
      fin_cases i
      · exact hp2.mul (Real.contDiff_cos.comp hp1)
      · exact hp2.mul (Real.contDiff_sin.comp hp1)
    · have hr₁ : 0 < 1 + y₁.ofLp 0 := by have : -1 < y₁.ofLp 0 := hy₁; linarith
      have hr₂ : 0 < 1 + y₂.ofLp 0 := by have : -1 < y₂.ofLp 0 := hy₂; linarith
      have heq0 : (1 + y₁.ofLp 0) * Real.cos θ₁ = (1 + y₂.ofLp 0) * Real.cos θ₂ :=
        congrArg (fun z ↦ z.ofLp 0) heq
      have heq1 : (1 + y₁.ofLp 0) * Real.sin θ₁ = (1 + y₂.ofLp 0) * Real.sin θ₂ :=
        congrArg (fun z ↦ z.ofLp 1) heq
      have hsq : (1 + y₁.ofLp 0) ^ 2 = (1 + y₂.ofLp 0) ^ 2 := by
        calc (1 + y₁.ofLp 0) ^ 2
            = ((1 + y₁.ofLp 0) * Real.cos θ₁) ^ 2 + ((1 + y₁.ofLp 0) * Real.sin θ₁) ^ 2 := by
              linear_combination (1 + y₁.ofLp 0) ^ 2 * (Real.cos_sq_add_sin_sq θ₁).symm
          _ = ((1 + y₂.ofLp 0) * Real.cos θ₂) ^ 2 + ((1 + y₂.ofLp 0) * Real.sin θ₂) ^ 2 := by
              rw [heq0, heq1]
          _ = (1 + y₂.ofLp 0) ^ 2 := by
              linear_combination (1 + y₂.ofLp 0) ^ 2 * Real.cos_sq_add_sin_sq θ₂
      have hr_eq : 1 + y₁.ofLp 0 = 1 + y₂.ofLp 0 := by nlinarith
      have hcos_eq : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hr₂.ne' (hr_eq ▸ heq0)
      have hsin_eq : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ hr₂.ne' (hr_eq ▸ heq1)
      have hcdiff : Real.cos (θ₂ - θ₁) = 1 := by
        rw [Real.cos_sub, ← hcos_eq, ← hsin_eq]
        linear_combination Real.cos_sq_add_sin_sq θ₁
      exact hpos.ne' ((Real.cos_eq_one_iff_of_lt_of_lt
        (by linarith [Real.two_pi_pos]) hlt).1 hcdiff)
    · intro a b hab
      rw [hΨ0_fderiv.fderiv] at hab
      ext i; fin_cases i; simpa using congrArg (fun z ↦ z.ofLp 0) hab
    · rintro ⟨w, hw⟩
      have hd' : HasDerivAt (fun θ ↦ Ψ θ 0) _ 0 := ((hΨ_fderiv 0 0).comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk
          (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 1))))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      have hw_eq := congrArg (fun z ↦ z.ofLp 1) hw
      rw [hΨ0_fderiv.fderiv, hd'.deriv] at hw_eq
      norm_num at hw_eq
    · refine (contDiff_piLp' 2 fun i ↦ ?_).contDiffOn
      fin_cases i
      have hy0 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 + p.2.ofLp 0) :=
        contDiff_const.add ((contDiff_piLp_apply (p := 2) (i := 0)).comp contDiff_snd)
      exact hy0.mul (contDiff_const.sub (hy0.pow 2))
    · rw [(hΨ_fderiv θ y).fderiv]
      have hcs := Real.cos_sq_add_sin_sq θ
      ext i; fin_cases i <;> simp [Θ, Y, Ψ, planarLimitCycleField] <;>
        [linear_combination (1 + y.ofLp 0) ^ 3 * Real.cos θ * hcs;
         linear_combination (1 + y.ofLp 0) ^ 3 * Real.sin θ * hcs]
  let η : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hη_cont : Continuous η := continuous_const
  have hη_per : Function.Periodic η (2 * Real.pi) := fun _ ↦ rfl
  have hη_mem : ∀ θ, η θ ∈ W := fun _ ↦ by simp [η, W]
  have hη_deriv : ∀ θ, HasDerivAt η (IsTransverseAngularReduction.reducedField Θ Y θ (η θ)) θ :=
    fun θ ↦ by
      rw [show IsTransverseAngularReduction.reducedField Θ Y θ (η θ) = 0 by
        ext i; fin_cases i; simp [IsTransverseAngularReduction.reducedField, Θ, Y, η]]
      exact hasDerivAt_const θ 0
  have hT_eq : IsTransverseAngularReduction.liftedPeriod Θ η = 2 * Real.pi := by
    simp [IsTransverseAngularReduction.liftedPeriod, IsTransverseAngularReduction.elapsedTime, Θ]
  have hlifted_eq : hred.liftedOrbit hη_cont hη_mem hη_per = planarUnitCircleOrbit := by
    ext t i
    have het : ∀ θ, IsTransverseAngularReduction.elapsedTime Θ η θ = θ := fun θ ↦ by
      simp [IsTransverseAngularReduction.elapsedTime, Θ]
    have hinv : hred.invAngle hη_cont hη_mem hη_per t = t := by
      have h1 := hred.elapsedTime_invAngle (η := η) hη_cont hη_mem hη_per t
      rwa [het] at h1
    change (Ψ (hred.invAngle hη_cont hη_mem hη_per t)
      (η (hred.invAngle hη_cont hη_mem hη_per t))).ofLp i = (planarUnitCircleOrbit t).ofLp i
    rw [hinv]; fin_cases i <;> simp [Ψ, η, planarUnitCircleOrbit]
  have horb : IsAutonomousPeriodicOrbit planarLimitCycleField Set.univ planarUnitCircleOrbit
      (2 * Real.pi) := by
    have h1 := hred.isAutonomousPeriodicOrbit_liftedOrbit (η := η) hη_per hη_mem hη_deriv hη_cont
    rwa [hlifted_eq, hT_eq] at h1
  have hchar_raw := hred.charpoly_periodicMonodromyMatrix_liftedOrbit (η := η)
    hη_per hη_mem rfl hη_deriv hη_cont
  rw [hlifted_eq, hT_eq] at hchar_raw
  let Mneg2 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![-2]]
  have hjac_red : ∀ θ,
      euclideanJacobian (IsTransverseAngularReduction.reducedField Θ Y θ) (η θ) = Mneg2 := by
    intro θ; ext i j; fin_cases i; fin_cases j
    have hy : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) 0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 0 0
    have hr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ 1 + y.ofLp 0)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) 0 :=
      (((hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 1))).add hy).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (by simp)
    have hval : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (1 + y.ofLp 0) * (1 - (1 + y.ofLp 0) ^ 2))
        ((-2 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) 0 :=
      (((hr.mul ((hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 1))).sub (hr.pow 2)))
        ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    have hpi : HasFDerivAt (fun y ↦ (IsTransverseAngularReduction.reducedField Θ Y θ y).ofLp)
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          (-2 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) 0 :=
      hasFDerivAt_pi.2 fun k ↦ by
        fin_cases k
        exact hval.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
          simp [IsTransverseAngularReduction.reducedField, Θ, Y])
    have hfull' : HasFDerivAt (IsTransverseAngularReduction.reducedField Θ Y θ) _
        (0 : EuclideanSpace ℝ (Fin 1)) :=
      ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) (E := fun _ : Fin 1 ↦ ℝ) 2
        (IsTransverseAngularReduction.reducedField Θ Y θ 0).ofLp).comp
        (0 : EuclideanSpace ℝ (Fin 1)) hpi).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    simp [euclideanJacobian_apply, η, hfull'.fderiv, EuclideanSpace.basisFun_apply, Mneg2]
  let E1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Matrix.of ![![Real.exp (-2 * t)]]
  have hdyson_1 : ∀ t, E1 t = TauCeti.dysonSeriesLeft
      (fun θ ↦ euclideanJacobian (IsTransverseAngularReduction.reducedField Θ Y θ) (η θ)) t := by
    simp_rw [hjac_red]
    have hf : ∀ s, HasDerivAt E1 (Mneg2 * E1 s) s := fun s ↦
      hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ by
        rw [show (Mneg2 * E1 s) i j = ∑ k : Fin 1, Mneg2 i k * E1 s k j from Matrix.mul_apply,
          Fin.sum_univ_one]
        fin_cases i; fin_cases j
        simp only [E1, Mneg2, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero]
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2)).exp
    intro t
    have heq := TauCeti.eq_dysonSeriesLeft_mul continuous_const hf t
    rwa [show E1 0 = 1 by ext i j; fin_cases i; fin_cases j; simp [E1], mul_one] at heq
  have hdiag : E1 (2 * Real.pi) = Matrix.diagonal (fun _ : Fin 1 ↦ Real.exp (-4 * Real.pi)) := by
    ext i j; fin_cases i; fin_cases j
    simp only [E1, Matrix.of_apply, Matrix.diagonal_apply_eq]
    exact congrArg Real.exp (by ring)
  rw [← hdyson_1 (2 * Real.pi), hdiag, Matrix.charpoly_diagonal, Fin.prod_univ_one] at hchar_raw
  have hmult_orb : Polynomial.rootMultiplicity 1
      (periodicMonodromyMatrix planarLimitCycleField planarUnitCircleOrbit
        (2 * Real.pi)).charpoly = 1 := by
    rw [hchar_raw, show (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero (1 : ℝ))
        (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C_self,
      Polynomial.rootMultiplicity_eq_zero fun hr ↦ by
        rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hr
        linarith [Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos] : -4 * Real.pi < 0)]]
  exact ⟨horb, periodicMonodromyMatrix_planarLimitCycle, hchar_raw, hmult_orb,
    fun U H hU hH t ↦
      (fderiv_and_gradient_eq_zero_of_rootMultiplicity_one horb hmult_orb
        ((image_subset_range _ _).trans hU) hH t).2,
    not_exists_regular_isC1FirstIntegralOn_range_of_rootMultiplicity_one horb hmult_orb⟩

end PaperLib.Dynamics
