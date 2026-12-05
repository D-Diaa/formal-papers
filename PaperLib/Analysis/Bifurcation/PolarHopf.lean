module

public import PaperLib.Dynamics.Flow.IsochronousAveraging.Bifurcation
public import PaperLib.Dynamics.PlanarPolynomial.EquilibriumClassification
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.Calculus.ContinuousMap.Local

/-!
# Polar Hadamard Blow-Up, Periodic Orbits, and Planar Hopf Invariance

Core kinematic predicates, coordinate/orbital-rescaling invariance theorems, polar Hadamard
blow-up vector-field regularity, and periodic-orbit angle-to-time reconstruction for planar
Hopf bifurcation under standard Lean axioms:

1. **Non-constant periodic solutions (`Bifurcation.IsNonconstantPeriodicSol`)**: autonomous
   $T$-periodic planar integral curves taking at least two distinct values, with time-reversal,
   translation, continuous linear conjugacy, and positive continuous orbital time-rescaling
   transfers.
2. **Planar Hopf bifurcation predicate (`Bifurcation.HasPlanarHopfBifurcationAt`)**: continuous
   small-amplitude periodic-orbit families emanating from an equilibrium branch, invariant under
   moving-equilibrium translations, continuous linear equivalences, and positive parameter-dependent
   orbital time rescalings.
3. **General-$C^n$ Hadamard divided slope and polar blow-up (`Bifurcation.polarDividedField`,
   `Bifurcation.polarRadialVel`, `Bifurcation.polarAngularVel`, `Bifurcation.polarSlope`)**:
   regularity loss of order $1$ for `PaperLib.Dynamics.hadamardDividedSlope` at arbitrary
   $n \in \mathbb{N} \cup \{\infty\}$, $2\pi$-angular periodicity, exact center evaluation at
   $r = 0$, and $C^k$ reconstruction of periodic planar trajectories from polar slope integral
   families.

## Main declarations

- `Bifurcation.IsNonconstantPeriodicSol`: non-constant $T$-periodic autonomous solution predicate.
- `Bifurcation.HasPlanarHopfBifurcationAt`: planar Hopf periodic-orbit bifurcation predicate with
  localization, translation, linear conjugacy, and orbital time-rescaling invariance.
- `Bifurcation.contDiffOn_hadamardDividedSlope`: $C^{n+1} \mapsto C^n$ regularity theorem for
  `PaperLib.Dynamics.hadamardDividedSlope`.
- `Bifurcation.polarDividedField`, `Bifurcation.polarRadialVel`, `Bifurcation.polarAngularVel`,
  `Bifurcation.polarSlope`: polar blow-up vector-field components, periodicity, $C^n$ regularity,
  and center evaluation lemmas.
- `Bifurcation.exists_periodicSol_of_polarSlope`: reconstruction of $C^k$ period curves and
  continuous families of non-constant periodic orbits from polar slope integral curves.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff

namespace Bifurcation

/-! ### 1. Periodic solutions, orbital time rescaling, and planar Hopf bifurcation -/

/-- A curve $\gamma \colon \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ is a non-constant
$T$-periodic solution of the autonomous planar system $\dot{x} = V(x)$ in $U$ if $T > 0$,
$\gamma$ is $T$-periodic, $\gamma(\mathbb{R}) \subseteq U$, $\dot{\gamma}(t) = V(\gamma(t))$
for all $t \in \mathbb{R}$, and $\gamma$ takes at least two distinct values. -/
def IsNonconstantPeriodicSol (V : (ℝ × ℝ) → (ℝ × ℝ)) (U : Set (ℝ × ℝ))
    (T : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧ (∀ t, γ t ∈ U) ∧
    (∀ t, HasDerivAt γ (V (γ t)) t) ∧ ∃ t₁ t₂, γ t₁ ≠ γ t₂

theorem isNonconstantPeriodicSol_def (V : (ℝ × ℝ) → (ℝ × ℝ)) (U : Set (ℝ × ℝ))
    (T : ℝ) (γ : ℝ → ℝ × ℝ) :
    IsNonconstantPeriodicSol V U T γ = (0 < T ∧ Function.Periodic γ T ∧ (∀ t, γ t ∈ U) ∧
      (∀ t, HasDerivAt γ (V (γ t)) t) ∧ ∃ t₁ t₂, γ t₁ ≠ γ t₂) := by rfl

@[simp, grind =] theorem isNonconstantPeriodicSol_iff {V : (ℝ × ℝ) → (ℝ × ℝ)}
    {U : Set (ℝ × ℝ)} {T : ℝ} {γ : ℝ → ℝ × ℝ} :
    IsNonconstantPeriodicSol V U T γ ↔ 0 < T ∧ Function.Periodic γ T ∧ (∀ t, γ t ∈ U) ∧
      (∀ t, HasDerivAt γ (V (γ t)) t) ∧ ∃ t₁ t₂, γ t₁ ≠ γ t₂ := by rfl

section IsNonconstantPeriodicSolProj
variable {V : (ℝ × ℝ) → (ℝ × ℝ)} {U : Set (ℝ × ℝ)} {T : ℝ} {γ : ℝ → ℝ × ℝ}
theorem IsNonconstantPeriodicSol.period_pos (h : IsNonconstantPeriodicSol V U T γ) :
    0 < T := h.1

theorem IsNonconstantPeriodicSol.periodic (h : IsNonconstantPeriodicSol V U T γ) :
    Function.Periodic γ T := h.2.1

theorem IsNonconstantPeriodicSol.mem (h : IsNonconstantPeriodicSol V U T γ) (t : ℝ) :
    γ t ∈ U := h.2.2.1 t

theorem IsNonconstantPeriodicSol.hasDerivAt (h : IsNonconstantPeriodicSol V U T γ) (t : ℝ) :
    HasDerivAt γ (V (γ t)) t := h.2.2.2.1 t

theorem IsNonconstantPeriodicSol.exists_ne (h : IsNonconstantPeriodicSol V U T γ) :
    ∃ t₁ t₂, γ t₁ ≠ γ t₂ := h.2.2.2.2

theorem IsNonconstantPeriodicSol.continuous (h : IsNonconstantPeriodicSol V U T γ) :
    Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (h.hasDerivAt t).continuousAt

theorem IsNonconstantPeriodicSol.mono {U' : Set (ℝ × ℝ)} (h : IsNonconstantPeriodicSol V U T γ)
    (hsub : U ⊆ U') : IsNonconstantPeriodicSol V U' T γ :=
  ⟨h.period_pos, h.periodic, fun t ↦ hsub (h.mem t), h.hasDerivAt, h.exists_ne⟩
end IsNonconstantPeriodicSolProj

/-- Time reversal $t \mapsto \gamma(-t)$ maps a non-constant $T$-periodic solution of $V$ to one
of $-V$. -/
theorem IsNonconstantPeriodicSol.neg_field {V : (ℝ × ℝ) → (ℝ × ℝ)} {U : Set (ℝ × ℝ)}
    {T : ℝ} {γ : ℝ → ℝ × ℝ} (h : IsNonconstantPeriodicSol V U T γ) :
    IsNonconstantPeriodicSol (fun x ↦ -V x) U T (fun t ↦ γ (-t)) := by
  refine ⟨h.period_pos, fun t ↦ ?_, fun t ↦ h.mem (-t), fun t ↦ ?_,
    let ⟨t₁, t₂, hne⟩ := h.exists_ne; ⟨-t₁, -t₂, by simpa using hne⟩⟩
  · have hp := h.periodic (-t - T)
    rw [show -t - T + T = -t by ring] at hp
    simpa [neg_add_rev, sub_eq_add_neg, add_comm] using hp.symm
  · simpa [Function.comp_def] using (h.hasDerivAt (-t)).scomp t (hasDerivAt_id t).neg

/-- Spatial translation $y \mapsto x_0 + y$ transfers non-constant $T$-periodic solutions. -/
theorem IsNonconstantPeriodicSol.translate {V : (ℝ × ℝ) → (ℝ × ℝ)} {U : Set (ℝ × ℝ)}
    {x₀ : ℝ × ℝ} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsNonconstantPeriodicSol (fun y ↦ V (x₀ + y)) {y | x₀ + y ∈ U} T γ) :
    IsNonconstantPeriodicSol V U T (fun t ↦ x₀ + γ t) :=
  ⟨h.period_pos, fun t ↦ by simp [h.periodic t], h.mem,
    fun t ↦ by simpa using (h.hasDerivAt t).const_add x₀,
    let ⟨t₁, t₂, hne⟩ := h.exists_ne; ⟨t₁, t₂, fun heq ↦ hne (add_left_cancel heq)⟩⟩

/-- Continuous linear conjugacy $y \mapsto e(y)$ transfers non-constant $T$-periodic solutions. -/
theorem IsNonconstantPeriodicSol.linearConj {V : (ℝ × ℝ) → (ℝ × ℝ)} {U : Set (ℝ × ℝ)}
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsNonconstantPeriodicSol (fun y ↦ e.symm (V (e y))) (e ⁻¹' U) T γ) :
    IsNonconstantPeriodicSol V U T (fun t ↦ e (γ t)) :=
  ⟨h.period_pos, fun t ↦ by simp [h.periodic t], h.mem, fun t ↦ by
    simpa [Function.comp_def] using
      (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt t),
    let ⟨t₁, t₂, hne⟩ := h.exists_ne; ⟨t₁, t₂, fun heq ↦ hne (e.injective heq)⟩⟩

private lemma periodic_exists_pos_lower_bound {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic g T) (hcont : Continuous g) (hpos : ∀ s, 0 < g s) :
    ∃ m > 0, ∀ s, m ≤ g s := by
  obtain ⟨s₀, -, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hcont.continuousOn
  refine ⟨g s₀, hpos s₀, fun s ↦ ?_⟩
  let k : ℤ := ⌊s / T⌋
  have hk1 : (k : ℝ) * T ≤ s := (le_div_iff₀ hT).mp (Int.floor_le (s / T))
  have hk2 : s < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (s / T))
  have hmem : s - k • T ∈ Icc (0 : ℝ) T := by rw [zsmul_eq_mul]; constructor <;> linarith
  have hper_k : g (s - k • T) = g s := by simpa using (hper.zsmul k (s - k • T)).symm
  exact hper_k ▸ hmin hmem

private lemma periodic_intervalIntegral_shift {g : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic g T)
    (hcont : Continuous g) (s : ℝ) :
    ∫ u in (0 : ℝ)..(s + T), g u = (∫ u in (0 : ℝ)..s, g u) + ∫ u in (0 : ℝ)..T, g u := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 T) (hcont.intervalIntegrable T (s + T)), add_comm]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_right g T (a := 0) (b := s)
  rw [zero_add] at hshift
  rw [← hshift]
  exact intervalIntegral.integral_congr fun u _ ↦ hper u

private lemma strictMono_surjective_of_deriv_ge {σ g : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hσ0 : σ 0 = 0) (hd : ∀ s, HasDerivAt σ (g s) s) (hge : ∀ s, m ≤ g s) :
    StrictMono σ ∧ Function.Surjective σ := by
  have hdiff : Differentiable ℝ σ := fun s ↦ (hd s).differentiableAt
  have hmono : StrictMono σ :=
    strictMono_of_deriv_pos fun s ↦ by rw [(hd s).deriv]; exact lt_of_lt_of_le hm (hge s)
  have hsub : Monotone (fun u ↦ σ u - m * u) :=
    monotone_of_deriv_nonneg (hdiff.sub (differentiable_id.const_mul m)) fun u ↦ by
      rw [(show HasDerivAt (fun v ↦ σ v - m * v) (g u - m * 1) u by
        simpa using (hd u).fun_sub ((hasDerivAt_id u).const_mul m)).deriv]
      linarith [hge u]
  refine ⟨hmono, fun y ↦ ?_⟩
  let R : ℝ := (|y| + 1) / m
  have ha : σ (-R) ≤ y := by
    have := hsub (by linarith [div_pos (by positivity : 0 < |y| + 1) hm] : -R ≤ 0)
    have hmul : m * (-R) = -(|y| + 1) := by dsimp [R]; field_simp [hm.ne']
    linarith [hσ0, neg_abs_le y]
  have hb : y ≤ σ R := by
    have := hsub (div_pos (by positivity : 0 < |y| + 1) hm).le
    have hmul : m * R = |y| + 1 := by dsimp [R]; field_simp [hm.ne']
    linarith [hσ0, le_abs_self y]
  exact (intermediate_value_Icc (by linarith [div_pos (by positivity : 0 < |y| + 1) hm] : -R ≤ R)
    hdiff.continuous.continuousOn ⟨ha, hb⟩).imp fun _ hx ↦ hx.2

private lemma continuousOn_monotone_inv {S : Set ℝ} {σ ψ : ℝ → ℝ → ℝ}
    (hcont_s : ∀ u, ContinuousOn (fun s ↦ σ s u) S)
    (hmono : ∀ s ∈ S, StrictMono (σ s))
    (hinv : ∀ s ∈ S, ∀ t, σ s (ψ s t) = t) :
    ContinuousOn (Function.uncurry ψ) (S ×ˢ univ) := by
  rintro ⟨s₀, t₀⟩ ⟨hs₀, -⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let u₀ : ℝ := ψ s₀ t₀
  have hu₀ : σ s₀ u₀ = t₀ := hinv s₀ hs₀ t₀
  let η : ℝ := min (t₀ - σ s₀ (u₀ - ε)) (σ s₀ (u₀ + ε) - t₀) / 2
  have hη : 0 < η := half_pos (lt_min (sub_pos.mpr (hu₀ ▸ hmono s₀ hs₀ (by linarith)))
    (sub_pos.mpr (hu₀ ▸ hmono s₀ hs₀ (by linarith))))
  obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.continuousWithinAt_iff.mp (hcont_s (u₀ - ε) s₀ hs₀) η hη
  obtain ⟨δ₂, hδ₂, hb2⟩ := Metric.continuousWithinAt_iff.mp (hcont_s (u₀ + ε) s₀ hs₀) η hη
  refine ⟨min (min δ₁ δ₂) η, lt_min (lt_min hδ₁ hδ₂) hη, ?_⟩
  rintro ⟨s, t⟩ ⟨hs, -⟩ hdist
  rw [Prod.dist_eq] at hdist
  have hds : dist s s₀ < min δ₁ δ₂ :=
    (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hdt : |t - t₀| < η := by
    simpa [Real.dist_eq] using (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have h1 := hb1 hs (hds.trans_le (min_le_left _ _))
  have h2 := hb2 hs (hds.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at h1 h2
  have hη_eq : 2 * η = min (t₀ - σ s₀ (u₀ - ε)) (σ s₀ (u₀ + ε) - t₀) := by dsimp [η]; ring
  have hlt_low : u₀ - ε < ψ s t := (hmono s hs).lt_iff_lt.mp (by
    rw [hinv s hs t]
    linarith [abs_lt.mp h1, abs_lt.mp hdt, min_le_left (t₀ - σ s₀ (u₀ - ε)) (σ s₀ (u₀ + ε) - t₀)])
  have hlt_high : ψ s t < u₀ + ε := (hmono s hs).lt_iff_lt.mp (by
    rw [hinv s hs t]
    linarith [abs_lt.mp h2, abs_lt.mp hdt, min_le_right (t₀ - σ s₀ (u₀ - ε)) (σ s₀ (u₀ + ε) - t₀)])
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma orbitalTimeInv_spec {V : (ℝ × ℝ) → (ℝ × ℝ)} {U : Set (ℝ × ℝ)}
    {T : ℝ} {γ : ℝ → ℝ × ℝ} {τ : (ℝ × ℝ) → ℝ}
    (h : IsNonconstantPeriodicSol V U T γ) (hτ_cont : ContinuousOn τ U)
    (hτ_pos : ∀ z ∈ U, 0 < τ z) :
    ∃ ψ : ℝ → ℝ,
      Continuous ψ ∧ Function.Surjective ψ ∧
      (∀ s, ψ (∫ u in (0 : ℝ)..s, 1 / τ (γ u)) = s) ∧
      (∀ t, (∫ u in (0 : ℝ)..(ψ t), 1 / τ (γ u)) = t) ∧
      (StrictMono fun u ↦ ∫ w in (0 : ℝ)..u, 1 / τ (γ w)) ∧
      0 < (∫ u in (0 : ℝ)..T, 1 / τ (γ u)) ∧
      IsNonconstantPeriodicSol (fun z ↦ τ z • V z) U
        (∫ u in (0 : ℝ)..T, 1 / τ (γ u)) (fun t ↦ γ (ψ t)) := by
  let g : ℝ → ℝ := fun u ↦ 1 / τ (γ u)
  have hg_pos : ∀ u, 0 < g u := fun u ↦ one_div_pos.mpr (hτ_pos _ (h.mem u))
  have hg_cont : Continuous g :=
    continuous_const.div (hτ_cont.comp_continuous h.continuous h.mem)
      fun u ↦ (hτ_pos _ (h.mem u)).ne'
  have hg_per : Function.Periodic g T := fun u ↦ by simp [g, h.periodic u]
  obtain ⟨m, hm, hge⟩ := periodic_exists_pos_lower_bound h.period_pos hg_per hg_cont hg_pos
  let σ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, g u
  have hd : ∀ s, HasDerivAt σ (g s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hms := strictMono_surjective_of_deriv_ge hm (by simp [σ]) hd hge
  let iso := hms.1.orderIsoOfSurjective σ hms.2
  let ψ : ℝ → ℝ := fun t ↦ iso.symm t
  have hψ_cont : Continuous ψ := iso.toHomeomorph.continuous_symm
  have hT'_pos : 0 < σ T := by simpa [σ] using hms.1 h.period_pos
  have hψ_shift : ∀ t, ψ (t + σ T) = ψ t + T := fun t ↦ by
    have h1 : σ (ψ t + T) = t + σ T := by
      dsimp only [σ]
      rw [periodic_intervalIntegral_shift hg_per hg_cont (ψ t)]
      exact congrArg (· + ∫ u in (0 : ℝ)..T, g u) (iso.apply_symm_apply t)
    have h2 := iso.symm_apply_apply (ψ t + T)
    change iso.symm (σ (ψ t + T)) = ψ t + T at h2
    rw [h1] at h2
    exact h2
  have hψ_deriv : ∀ t, HasDerivAt ψ (τ (γ (ψ t))) t := fun t ↦ by
    have hloc := HasDerivAt.of_local_left_inverse hψ_cont.continuousAt (hd (ψ t))
      (hg_pos (ψ t)).ne' (Filter.Eventually.of_forall iso.apply_symm_apply)
    simpa [g] using hloc
  refine ⟨ψ, hψ_cont, iso.symm.surjective, iso.symm_apply_apply, iso.apply_symm_apply, hms.1,
    hT'_pos, hT'_pos, fun t ↦ by change γ (ψ (t + σ T)) = γ (ψ t); rw [hψ_shift, h.periodic],
    fun t ↦ h.mem (ψ t), fun t ↦ ?_, ?_⟩
  · have hc := (h.hasDerivAt (ψ t)).scomp t (hψ_deriv t)
    simpa [Function.comp_def] using hc
  · obtain ⟨t₁, t₂, hne⟩ := h.exists_ne
    refine ⟨σ t₁, σ t₂, ?_⟩
    change γ (ψ (σ t₁)) ≠ γ (ψ (σ t₂))
    rw [show ψ (σ t₁) = t₁ from iso.symm_apply_apply t₁,
      show ψ (σ t₂) = t₂ from iso.symm_apply_apply t₂]
    exact hne

/-- Positive continuous orbital time rescaling $V'(z) = \tau(z)\,V(z)$ maps a non-constant
$T$-periodic solution $\gamma$ of $V$ in $U$ to a non-constant $T'$-periodic solution of $V'$
in $U$ with period $T' = \int_0^T \tau(\gamma(u))^{-1}\,du$ and the same orbit image. -/
theorem IsNonconstantPeriodicSol.timeRescale {V : (ℝ × ℝ) → (ℝ × ℝ)} {U : Set (ℝ × ℝ)}
    {T : ℝ} {γ : ℝ → ℝ × ℝ} {τ : (ℝ × ℝ) → ℝ}
    (h : IsNonconstantPeriodicSol V U T γ) (hτ_cont : ContinuousOn τ U)
    (hτ_pos : ∀ z ∈ U, 0 < τ z) :
    ∃ γ' : ℝ → ℝ × ℝ,
      Set.range γ' = Set.range γ ∧
      IsNonconstantPeriodicSol (fun z ↦ τ z • V z) U
        (∫ u in (0 : ℝ)..T, 1 / τ (γ u)) γ' := by
  obtain ⟨ψ, -, hsurj, -, -, -, -, hsol⟩ := orbitalTimeInv_spec h hτ_cont hτ_pos
  refine ⟨fun t ↦ γ (ψ t), Set.ext fun z ↦ ⟨fun ⟨t, ht⟩ ↦ ⟨ψ t, ht⟩, fun ⟨s, hs⟩ ↦
    let ⟨t, ht⟩ := hsurj s; ⟨t, by simpa [ht] using hs⟩⟩, hsol⟩

/-- A parameter-dependent planar vector field $F(\mu, x)$ undergoes a **planar Hopf periodic-orbit
bifurcation** along the equilibrium branch $x_{\mathrm{eq}}$ at $\mu_0$ in $U$ if there exist
$\varepsilon > 0$, continuous parameter and period curves $\mu, T \colon [0, \varepsilon) \to
\mathbb{R}$ with $\mu(0) = \mu_0$ and $T(0) > 0$, and a continuous family of trajectories
$\gamma \colon (0, \varepsilon) \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ such that
for each $s \in (0, \varepsilon)$, $\gamma(s, \cdot)$ is a non-constant $T(s)$-periodic solution
of $F(\mu(s), \cdot)$ in $U$, and $\gamma(s, t) \to x_{\mathrm{eq}}(\mu_0)$ uniformly in $t$ as
$s \to 0^+$. -/
def HasPlanarHopfBifurcationAt (F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (U : Set (ℝ × ℝ))
    (xEq : ℝ → ℝ × ℝ) (μ₀ : ℝ) : Prop :=
  ∃ (ε : ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
    0 < ε ∧ ContinuousOn μ (Ico 0 ε) ∧ μ 0 = μ₀ ∧
    ContinuousOn T (Ico 0 ε) ∧ 0 < T 0 ∧
    ContinuousOn (Function.uncurry γ) (Ioo 0 ε ×ˢ univ) ∧
    (∀ s ∈ Ioo 0 ε, IsNonconstantPeriodicSol (F (μ s)) U (T s) (γ s)) ∧
    (∀ δ > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ t, ‖γ s t - xEq μ₀‖ < δ)

theorem hasPlanarHopfBifurcationAt_def (F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (U : Set (ℝ × ℝ))
    (xEq : ℝ → ℝ × ℝ) (μ₀ : ℝ) :
    HasPlanarHopfBifurcationAt F U xEq μ₀ = (∃ (ε : ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
      0 < ε ∧ ContinuousOn μ (Ico 0 ε) ∧ μ 0 = μ₀ ∧ ContinuousOn T (Ico 0 ε) ∧ 0 < T 0 ∧
      ContinuousOn (Function.uncurry γ) (Ioo 0 ε ×ˢ univ) ∧
      (∀ s ∈ Ioo 0 ε, IsNonconstantPeriodicSol (F (μ s)) U (T s) (γ s)) ∧
      (∀ δ > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ t, ‖γ s t - xEq μ₀‖ < δ)) := by rfl

@[simp, grind =] theorem hasPlanarHopfBifurcationAt_iff {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {U : Set (ℝ × ℝ)} {xEq : ℝ → ℝ × ℝ} {μ₀ : ℝ} :
    HasPlanarHopfBifurcationAt F U xEq μ₀ ↔ ∃ (ε : ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
      0 < ε ∧ ContinuousOn μ (Ico 0 ε) ∧ μ 0 = μ₀ ∧ ContinuousOn T (Ico 0 ε) ∧ 0 < T 0 ∧
      ContinuousOn (Function.uncurry γ) (Ioo 0 ε ×ˢ univ) ∧
      (∀ s ∈ Ioo 0 ε, IsNonconstantPeriodicSol (F (μ s)) U (T s) (γ s)) ∧
      (∀ δ > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ t, ‖γ s t - xEq μ₀‖ < δ) := by rfl

theorem HasPlanarHopfBifurcationAt.mono {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {U U' : Set (ℝ × ℝ)}
    {xEq : ℝ → ℝ × ℝ} {μ₀ : ℝ} (h : HasPlanarHopfBifurcationAt F U xEq μ₀) (hsub : U ⊆ U') :
    HasPlanarHopfBifurcationAt F U' xEq μ₀ :=
  let ⟨ε, μ, T, γ, hε, hμ, hμ0, hT, hT0, hγc, hsol, hamp⟩ := h
  ⟨ε, μ, T, γ, hε, hμ, hμ0, hT, hT0, hγc, fun s hs ↦ (hsol s hs).mono hsub, hamp⟩

/-- Localization of `HasPlanarHopfBifurcationAt` to any neighborhood of
$x_{\mathrm{eq}}(\mu_0)$. -/
theorem hasPlanarHopfBifurcationAt_inter_nhds_iff {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {U V : Set (ℝ × ℝ)} {xEq : ℝ → ℝ × ℝ} {μ₀ : ℝ} (hV : V ∈ 𝓝 (xEq μ₀)) :
    HasPlanarHopfBifurcationAt F (U ∩ V) xEq μ₀ ↔ HasPlanarHopfBifurcationAt F U xEq μ₀ := by
  refine ⟨fun h ↦ h.mono inter_subset_left, ?_⟩
  rintro ⟨ε, μ, T, γ, hε, hμ, hμ0, hT, hT0, hγc, hsol, hamp⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨η, hη, hη_amp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hamp δ hδ))
  have h1 : Ico 0 (min ε η) ⊆ Ico 0 ε := Ico_subset_Ico_right (min_le_left _ _)
  have h2 : Ioo 0 (min ε η) ⊆ Ioo 0 ε := Ioo_subset_Ioo_right (min_le_left _ _)
  refine ⟨min ε η, μ, T, γ, lt_min hε hη, hμ.mono h1, hμ0, hT.mono h1, hT0,
    hγc.mono (Set.prod_mono_left h2), fun s hs ↦ ?_, hamp⟩
  have hs' := hsol s (h2 hs)
  have hdist : dist s 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact lt_of_lt_of_le hs.2 (min_le_right _ _)
  exact ⟨hs'.period_pos, hs'.periodic,
    fun t ↦ ⟨hs'.mem t, hball (by simpa [dist_eq_norm] using hη_amp hdist hs.1 t)⟩,
    hs'.hasDerivAt, hs'.exists_ne⟩

private lemma hasPlanarHopfBifurcationAt_shift {F G : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {I : Set ℝ} {U V : Set (ℝ × ℝ)} {μ₀ : ℝ} {c : ℝ → ℝ × ℝ} {x₀ y₀ : ℝ × ℝ}
    (hI : IsOpen I) (hμ₀ : μ₀ ∈ I) (hc_cont : ContinuousOn c I)
    {r : ℝ} (hr : 0 < r)
    (hFG : ∀ μ ∈ I, ∀ y, ‖y - x₀‖ < r / 2 → ‖c μ - c μ₀‖ < r / 2 →
      y - c μ ∈ V ∧ G μ (y - c μ) = F μ y)
    (h_lim : y₀ = x₀ - c μ₀)
    (h : HasPlanarHopfBifurcationAt F U (fun _ ↦ x₀) μ₀) :
    HasPlanarHopfBifurcationAt G V (fun _ ↦ y₀) μ₀ := by
  obtain ⟨ε, μ, T, γ, hε, hμ, hμ0, hT, hT0, hγc, hsol, hamp⟩ := h
  have hc_at : ContinuousAt c μ₀ := (hc_cont μ₀ hμ₀).continuousAt (hI.mem_nhds hμ₀)
  have hμ_t : Tendsto μ (𝓝[>] 0) (𝓝 μ₀) :=
    hμ0 ▸ (hμ 0 ⟨le_rfl, hε⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGT hε)
  have hc_t : Tendsto (fun s ↦ c (μ s)) (𝓝[>] 0) (𝓝 (c μ₀)) := hc_at.tendsto.comp hμ_t
  obtain ⟨η, hη, hη_all⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hμ_t.eventually (hI.mem_nhds hμ₀)).and
      ((hc_t.eventually (Metric.ball_mem_nhds (c μ₀) (half_pos hr))).and
        (hamp (r / 2) (half_pos hr)))))
  let ε₁ : ℝ := min ε η
  have hsub1 : Ico 0 ε₁ ⊆ Ico 0 ε := Ico_subset_Ico_right (min_le_left _ _)
  have hsub2 : Ioo 0 ε₁ ⊆ Ioo 0 ε := Ioo_subset_Ioo_right (min_le_left _ _)
  have hs_prop : ∀ s ∈ Ioo 0 ε₁, μ s ∈ I ∧ ‖c (μ s) - c μ₀‖ < r / 2 ∧
      ∀ t, ‖γ s t - x₀‖ < r / 2 := fun s hs ↦ by
    have hd : dist s 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact lt_of_lt_of_le hs.2 (min_le_right _ _)
    simpa [dist_eq_norm] using hη_all hd hs.1
  let γ' : ℝ → ℝ → ℝ × ℝ := fun s t ↦ γ s t - c (μ s)
  refine ⟨ε₁, μ, T, γ', lt_min hε hη, hμ.mono hsub1, hμ0, hT.mono hsub1, hT0, ?_, ?_, ?_⟩
  · have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ c (μ p.1)) (Ioo 0 ε₁ ×ˢ univ) :=
      hc_cont.comp ((hμ.mono (hsub2.trans Ioo_subset_Ico_self)).comp continuousOn_fst
        fun _ hp ↦ hp.1) fun _ hp ↦ (hs_prop _ hp.1).1
    exact (hγc.mono (Set.prod_mono_left hsub2)).sub hc1
  · intro s hs
    have hs_p := hs_prop s hs
    have hsol_s := hsol s (hsub2 hs)
    exact ⟨hsol_s.period_pos, fun t ↦ by simp [γ', hsol_s.periodic t],
      fun t ↦ (hFG (μ s) hs_p.1 (γ s t) (hs_p.2.2 t) hs_p.2.1).1,
      fun t ↦ (hFG (μ s) hs_p.1 (γ s t) (hs_p.2.2 t) hs_p.2.1).2.symm ▸
        (hsol_s.hasDerivAt t).sub_const (c (μ s)),
      let ⟨t₁, t₂, hne⟩ := hsol_s.exists_ne; ⟨t₁, t₂, fun heq ↦ hne (sub_left_inj.mp heq)⟩⟩
  · intro δ hδ
    have hev1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖c (μ s) - c μ₀‖ < δ / 2 := by
      filter_upwards [hc_t.eventually (Metric.ball_mem_nhds (c μ₀) (half_pos hδ))] with s hs
      simpa [dist_eq_norm] using hs
    filter_upwards [hev1, hamp (δ / 2) (half_pos hδ)] with s hs1 hs2 t
    rw [h_lim, show γ' s t - (x₀ - c μ₀) = (γ s t - x₀) - (c (μ s) - c μ₀) by
      ext <;> simp [γ'] <;> ring]
    exact (norm_sub_le _ _).trans_lt (by linarith [hs2 t])

/-- Moving-equilibrium translation invariance of `HasPlanarHopfBifurcationAt`. -/
theorem hasPlanarHopfBifurcationAt_translate_iff {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {I : Set ℝ} {U : Set (ℝ × ℝ)} {xEq : ℝ → ℝ × ℝ} {μ₀ : ℝ}
    (hI : IsOpen I) (hμ₀ : μ₀ ∈ I) (hU : IsOpen U) (hx₀ : xEq μ₀ ∈ U)
    (hxEq : ContinuousOn xEq I) :
    HasPlanarHopfBifurcationAt (fun μ y ↦ F μ (xEq μ + y)) {y | xEq μ₀ + y ∈ U}
      (fun _ ↦ (0, 0)) μ₀ ↔
      HasPlanarHopfBifurcationAt F U xEq μ₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (xEq μ₀) hx₀
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine hasPlanarHopfBifurcationAt_shift hI hμ₀ (c := fun μ ↦ -xEq μ)
      (x₀ := (0, 0)) (y₀ := xEq μ₀) hxEq.neg hr (fun μ _ y hy hc ↦ ⟨hball ?_,
        congrArg (F μ) (by rw [sub_neg_eq_add, add_comm])⟩) (by simp) h
    rw [Metric.mem_ball, dist_eq_norm, show y - (-xEq μ) - xEq μ₀ =
      (y - (0, 0)) - ((-xEq μ) - (-xEq μ₀)) by ext <;> simp <;> ring]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  · refine hasPlanarHopfBifurcationAt_shift hI hμ₀ (c := xEq) (x₀ := xEq μ₀)
      (y₀ := (0, 0)) hxEq hr (fun μ _ y hy hc ↦ ⟨hball ?_, congrArg (F μ) ?_⟩)
      (sub_self _).symm (show HasPlanarHopfBifurcationAt F U (fun _ ↦ xEq μ₀) μ₀ from h)
    · rw [Metric.mem_ball, dist_eq_norm, show xEq μ₀ + (y - xEq μ) - xEq μ₀ =
        (y - xEq μ₀) - (xEq μ - xEq μ₀) by ext <;> simp]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    · simp

/-- Invertible linear coordinate invariance of `HasPlanarHopfBifurcationAt`. -/
theorem hasPlanarHopfBifurcationAt_linearConj_iff {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {U : Set (ℝ × ℝ)} {xEq : ℝ → ℝ × ℝ} {μ₀ : ℝ} (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
    HasPlanarHopfBifurcationAt (fun μ y ↦ e.symm (F μ (e y))) (e ⁻¹' U)
      (fun μ ↦ e.symm (xEq μ)) μ₀ ↔
      HasPlanarHopfBifurcationAt F U xEq μ₀ := by
  have helper : ∀ (G : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (W : Set (ℝ × ℝ)) (yEq : ℝ → ℝ × ℝ)
      (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)),
      HasPlanarHopfBifurcationAt (fun μ y ↦ L.symm (G μ (L y))) (L ⁻¹' W)
        (fun μ ↦ L.symm (yEq μ)) μ₀ →
      HasPlanarHopfBifurcationAt G W yEq μ₀ := by
    rintro G W yEq L ⟨ε, μ, T, γ, hε, hμ, hμ0, hT, hT0, hγc, hsol, hamp⟩
    refine ⟨ε, μ, T, fun s t ↦ L (γ s t), hε, hμ, hμ0, hT, hT0,
      L.continuous.comp_continuousOn hγc, fun s hs ↦ (hsol s hs).linearConj L, fun δ hδ ↦ ?_⟩
    let C : ℝ := max ‖(L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ 1
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [hamp (δ / C) (div_pos hδ hC)] with s hs t
    rw [show ‖L (γ s t) - yEq μ₀‖ =
        ‖(L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (γ s t - L.symm (yEq μ₀))‖ by
      rw [map_sub, ContinuousLinearEquiv.coe_coe, L.apply_symm_apply]]
    calc ‖(L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (γ s t - L.symm (yEq μ₀))‖
        ≤ ‖(L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖γ s t - L.symm (yEq μ₀)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖γ s t - L.symm (yEq μ₀)‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ < C * (δ / C) := mul_lt_mul_of_pos_left (hs t) hC
      _ = δ := mul_div_cancel₀ δ hC.ne'
  refine ⟨helper F U xEq e, fun h ↦ ?_⟩
  convert helper (fun μ y ↦ e.symm (F μ (e y))) (e ⁻¹' U) (fun μ ↦ e.symm (xEq μ)) e.symm ?_
  simpa using h

private lemma continuousOn_unit_intervalIntegral {S : Set ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (S ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun s ↦ ∫ v in (0 : ℝ)..1, g s v) S := by
  intro s₀ hs₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hopen : ∀ v : Icc (0 : ℝ) 1, ∃ δ > 0, ∀ s ∈ S, dist s s₀ < δ →
      ∀ w ∈ Icc (0 : ℝ) 1, dist w v < δ → |g s w - g s₀ w| < ε / 2 := fun ⟨v, hv⟩ ↦ by
    obtain ⟨δ₁, hδ₁, hb1⟩ :=
      Metric.continuousWithinAt_iff.mp (hg (s₀, v) ⟨hs₀, hv⟩) (ε / 4) (by linarith)
    refine ⟨δ₁, hδ₁, fun s hs hds w hw hdw ↦ ?_⟩
    have hp1 : dist (s, w) (s₀, v) < δ₁ := by rw [Prod.dist_eq]; exact max_lt hds hdw
    have hp2 : dist (s₀, w) (s₀, v) < δ₁ := by rw [Prod.dist_eq]; exact max_lt (by simp [hδ₁]) hdw
    have h1 := hb1 ⟨hs, hw⟩ hp1
    have h2 := hb1 ⟨hs₀, hw⟩ hp2
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at h1 h2
    calc |g s w - g s₀ w| = |(g s w - g s₀ v) - (g s₀ w - g s₀ v)| := by ring_nf
      _ ≤ |g s w - g s₀ v| + |g s₀ w - g s₀ v| := abs_sub _ _
      _ < ε / 2 := by linarith
  choose δv hδv_pos hδv_bound using hopen
  obtain ⟨tset, htset⟩ := isCompact_Icc.elim_finite_subcover
    (fun v : Icc (0 : ℝ) 1 ↦ Metric.ball (v : ℝ) (δv v)) (fun _ ↦ Metric.isOpen_ball)
    (fun v hv ↦ Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hδv_pos ⟨v, hv⟩)⟩)
  have hne : tset.Nonempty :=
    let ⟨i, hi⟩ := Set.mem_iUnion₂.mp (htset (left_mem_Icc.mpr zero_le_one)); ⟨i, hi.1⟩
  refine ⟨tset.inf' hne δv, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδv_pos i, fun s hs hds ↦ ?_⟩
  have hint (s' : ℝ) (hs' : s' ∈ S) : IntervalIntegrable (g s') MeasureTheory.volume 0 1 :=
    (hg.comp (continuousOn_const.prodMk continuousOn_id)
      fun w hw ↦ ⟨hs', hw⟩).intervalIntegrable_of_Icc zero_le_one
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint s hs) (hint s₀ hs₀)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun w ↦ g s w - g s₀ w) (a := 0) (b := 1) (C := ε / 2) fun w hw ↦ by
      rw [uIoc_of_le zero_le_one] at hw
      obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.mp (htset ⟨hw.1.le, hw.2⟩)
      simpa [Real.norm_eq_abs] using (hδv_bound i s hs
        (lt_of_lt_of_le hds (Finset.inf'_le δv hi_mem)) w ⟨hw.1.le, hw.2⟩ hi_ball).le
  simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hle
  linarith

/-- Positive continuous parameter-dependent orbital time-rescaling transfer for
`HasPlanarHopfBifurcationAt`. -/
theorem HasPlanarHopfBifurcationAt.timeRescale {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {U : Set (ℝ × ℝ)} {xEq : ℝ → ℝ × ℝ} {μ₀ : ℝ} {τ : ℝ → (ℝ × ℝ) → ℝ}
    (hτ_cont : ContinuousAt (Function.uncurry τ) (μ₀, xEq μ₀))
    (hτ_nhds : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (μ₀, xEq μ₀), ContinuousAt (Function.uncurry τ) p)
    (hτ_pos : 0 < τ μ₀ (xEq μ₀)) (h : HasPlanarHopfBifurcationAt F U xEq μ₀) :
    HasPlanarHopfBifurcationAt (fun μ x ↦ τ μ x • F μ x) U xEq μ₀ := by
  classical
  obtain ⟨ε, μ, T, γ, hε, hμ, hμ0, hT, hT0, hγc, hsol, hamp⟩ := h
  have hpos_ev : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (μ₀, xEq μ₀), τ μ₀ (xEq μ₀) / 2 < τ p.1 p.2 :=
    hτ_cont.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds (half_lt_self hτ_pos))
  obtain ⟨r_p, hr_p, hball_p⟩ := Metric.eventually_nhds_iff.mp (hpos_ev.and hτ_nhds)
  have hμ_t : Tendsto μ (𝓝[>] 0) (𝓝 μ₀) :=
    hμ0 ▸ (hμ 0 ⟨le_rfl, hε⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGT hε)
  have hev_γ : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ t, dist (γ s t) (xEq μ₀) < r_p := by
    filter_upwards [hamp r_p hr_p] with s hs t; simpa [dist_eq_norm] using hs t
  obtain ⟨η, hη, hη_both⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hμ_t.eventually (Metric.ball_mem_nhds μ₀ hr_p)).and hev_γ))
  let ε₁ := min ε η
  have hε₁ : 0 < ε₁ := lt_min hε hη
  have h1 : Ico 0 ε₁ ⊆ Ico 0 ε := Ico_subset_Ico_right (min_le_left _ _)
  have h2 : Ioo 0 ε₁ ⊆ Ioo 0 ε := Ioo_subset_Ioo_right (min_le_left _ _)
  let V := Metric.ball (xEq μ₀) r_p
  have hs_in : ∀ s ∈ Ioo 0 ε₁, dist (μ s) μ₀ < r_p ∧ ∀ t, γ s t ∈ V := fun s hs ↦
    hη_both (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
                exact lt_of_lt_of_le hs.2 (min_le_right _ _)) hs.1
  have hτ_s : ∀ s ∈ Ioo 0 ε₁, ContinuousOn (τ (μ s)) V ∧ ∀ z ∈ V, 0 < τ (μ s) z := fun s hs ↦
    ⟨fun z hz ↦ ((hball_p (y := (μ s, z))
      (by rw [Prod.dist_eq]; exact max_lt (hs_in s hs).1 hz)).2.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt,
     fun z hz ↦ lt_trans (half_pos hτ_pos)
      (hball_p (y := (μ s, z)) (by rw [Prod.dist_eq]; exact max_lt (hs_in s hs).1 hz)).1⟩
  have hsol_V : ∀ s ∈ Ioo 0 ε₁, IsNonconstantPeriodicSol (F (μ s)) (U ∩ V) (T s) (γ s) :=
    fun s hs ↦ ⟨(hsol s (h2 hs)).period_pos, (hsol s (h2 hs)).periodic,
      fun t ↦ ⟨(hsol s (h2 hs)).mem t, (hs_in s hs).2 t⟩,
      (hsol s (h2 hs)).hasDerivAt, (hsol s (h2 hs)).exists_ne⟩
  let T' : ℝ → ℝ := fun s ↦
    if s = 0 then T 0 / τ μ₀ (xEq μ₀) else ∫ u in (0 : ℝ)..(T s), 1 / τ (μ s) (γ s u)
  let σ : ℝ → ℝ → ℝ := fun s u ↦ ∫ w in (0 : ℝ)..u, 1 / τ (μ s) (γ s w)
  let spec (s : ℝ) (hs : s ∈ Ioo 0 ε₁) := orbitalTimeInv_spec (hsol_V s hs)
    ((hτ_s s hs).1.mono inter_subset_right) fun z hz ↦ (hτ_s s hs).2 z hz.2
  let ψ : ℝ → ℝ → ℝ := fun s t ↦ if hs : s ∈ Ioo 0 ε₁ then Classical.choose (spec s hs) t else t
  let γ' : ℝ → ℝ → ℝ × ℝ := fun s t ↦ γ s (ψ s t)
  have hψ_spec : ∀ s ∈ Ioo 0 ε₁, (∀ t, σ s (ψ s t) = t) ∧ StrictMono (σ s) ∧
      IsNonconstantPeriodicSol (fun z ↦ τ (μ s) z • F (μ s) z) (U ∩ V) (T' s) (γ' s) :=
    fun s hs ↦ by
      have hsp := Classical.choose_spec (spec s hs)
      have hT's : T' s = ∫ u in (0 : ℝ)..(T s), 1 / τ (μ s) (γ s u) :=
        ite_eq_right_iff.mpr fun h0 ↦ (hs.1.ne' h0).elim
      refine ⟨fun t ↦ by dsimp only [ψ, σ]; split_ifs; exact hsp.2.2.2.1 t, hsp.2.2.2.2.1, ?_⟩
      rw [hT's, show γ' s = fun t ↦ γ s (Classical.choose (spec s hs) t) from
        funext fun t ↦ by dsimp only [γ', ψ]; split_ifs; rfl]
      exact hsp.2.2.2.2.2.2
  have h_int_cont : ContinuousOn (fun q : ℝ × ℝ ↦ 1 / τ (μ q.1) (γ q.1 q.2))
      (Ioo 0 ε₁ ×ˢ univ) := by
    rintro ⟨s, u⟩ ⟨hs, -⟩
    have hdp : dist (μ s, γ s u) (μ₀, xEq μ₀) < r_p := by
      rw [Prod.dist_eq]; exact max_lt (hs_in s hs).1 ((hs_in s hs).2 u)
    have hμ_on : ContinuousOn (fun p : ℝ × ℝ ↦ μ p.1) (Ioo 0 ε₁ ×ˢ univ) :=
      (hμ.mono (h2.trans Ioo_subset_Ico_self)).comp' (continuousOn_fst (s := Ioo 0 ε₁ ×ˢ univ))
        fun _ hp ↦ hp.1
    have hc := (hμ_on (s, u) ⟨hs, mem_univ u⟩).prodMk
      (hγc.mono (Set.prod_mono_left h2) (s, u) ⟨hs, mem_univ u⟩)
    exact continuousWithinAt_const.div ((hball_p hdp).2.tendsto.comp hc.tendsto : _)
      ((hτ_s s hs).2 (γ s u) ((hs_in s hs).2 u)).ne'
  have hσ_eq : ∀ s ∈ Ioo 0 ε₁, ∀ u : ℝ,
      σ s u = u * ∫ v in (0 : ℝ)..1, 1 / τ (μ s) (γ s (u * v)) := fun s _ u ↦ by
    by_cases hu : u = 0
    · subst hu; simp [σ]
    · have hmul := intervalIntegral.integral_comp_mul_left
        (fun w ↦ 1 / τ (μ s) (γ s w)) hu (a := 0) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hmul
      dsimp [σ]; rw [hmul, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  have hT_t : Tendsto T (𝓝[>] 0) (𝓝 (T 0)) :=
    (hT 0 ⟨le_rfl, hε⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGT hε)
  refine ⟨ε₁, μ, T', γ', hε₁, hμ.mono h1, hμ0, ?_, by simpa [T'] using div_pos hT0 hτ_pos, ?_,
      fun s hs ↦ ((hψ_spec s hs).2.2).mono inter_subset_left,
      fun δ hδ ↦ by filter_upwards [hamp δ hδ] with s hs t; exact hs (ψ s t)⟩
  · intro s₀ hs₀
    rcases eq_or_lt_of_le hs₀.1 with rfl | hs₀_pos
    · rw [Metric.continuousWithinAt_iff]; intro δ_T hδ_T
      let c₀ := 1 / τ μ₀ (xEq μ₀)
      have hc₀ : 0 < c₀ := one_div_pos.mpr hτ_pos
      let M_T := T 0 + 1
      have hM_T : 0 < M_T := by linarith
      let η_c := min (δ_T / (2 * M_T)) 1
      obtain ⟨r_c, hr_c, hrc⟩ := Metric.continuousAt_iff.mp
        ((continuousAt_const (y := (1 : ℝ))).div hτ_cont hτ_pos.ne') η_c
        (lt_min (div_pos hδ_T (by positivity)) zero_lt_one)
      obtain ⟨δ_s, hδ_s, hδ_all⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
        ((hμ_t.eventually (Metric.ball_mem_nhds μ₀ hr_c)).and
          ((by filter_upwards [hamp r_c hr_c] with s hs t; simpa [dist_eq_norm] using hs t :
              ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ t, dist (γ s t) (xEq μ₀) < r_c).and
            (hT_t.eventually (Metric.ball_mem_nhds (T 0)
              (lt_min zero_lt_one (div_pos hδ_T (mul_pos two_pos hc₀))))))))
      refine ⟨min δ_s ε₁, lt_min hδ_s hε₁, fun s hs hds ↦ ?_⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp [hδ_T]
      · obtain ⟨hb_μ, hb_γ, hb_T⟩ := hδ_all (lt_of_lt_of_le hds (min_le_left _ _)) hs_pos
        rw [Real.dist_eq] at hb_T
        have hTs : 0 < T s := (hsol s (h2 ⟨hs_pos, hs.2⟩)).period_pos
        have hTs_le : T s ≤ M_T := by linarith [abs_lt.mp (lt_of_lt_of_le hb_T (min_le_left _ _))]
        have hint : IntervalIntegrable (fun u ↦ 1 / τ (μ s) (γ s u))
            MeasureTheory.volume 0 (T s) :=
          (h_int_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun u _ ↦ ⟨⟨hs_pos, hs.2⟩, mem_univ u⟩).intervalIntegrable_of_Icc hTs.le
        have hsplit : T' s - T' 0 =
            (∫ u in (0 : ℝ)..(T s), (1 / τ (μ s) (γ s u) - c₀)) + (T s - T 0) * c₀ := by
          dsimp only [T']
          rw [ite_eq_right_iff.mpr fun h0 ↦ (hs_pos.ne' h0).elim,
            ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0,
            show T 0 / τ μ₀ (xEq μ₀) = T 0 * c₀ by simp [c₀, div_eq_mul_inv],
            intervalIntegral.integral_sub hint intervalIntegrable_const]
          simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
        have h_int_bd := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun u ↦ 1 / τ (μ s) (γ s u) - c₀) (a := 0) (b := T s) (C := η_c) fun u hu ↦ by
            rw [uIoc_of_le hTs.le] at hu
            have hdp : dist (μ s, γ s u) (μ₀, xEq μ₀) < r_c := by
              rw [Prod.dist_eq]; exact max_lt hb_μ (hb_γ u)
            simpa [Real.norm_eq_abs, Real.dist_eq, c₀] using (hrc hdp).le
        simp only [Real.norm_eq_abs, sub_zero, abs_of_pos hTs] at h_int_bd
        have h_a : η_c * T s ≤ δ_T / 2 :=
          (mul_le_mul (min_le_left _ _) hTs_le hTs.le (by positivity)).trans_eq
            (by field_simp [hM_T.ne'])
        have h_b : |(T s - T 0) * c₀| < δ_T / 2 := by
          rw [abs_mul, abs_of_pos hc₀]
          exact (mul_lt_mul_of_pos_right (lt_of_lt_of_le hb_T (min_le_right _ _)) hc₀).trans_eq
            (by field_simp [hc₀.ne'])
        rw [Real.dist_eq, hsplit]; exact (abs_add_le _ _).trans_lt (by linarith)
    · have hs₀_Ioo : s₀ ∈ Ioo 0 ε₁ := ⟨hs₀_pos, hs₀.2⟩
      have hT_Ioo : ContinuousOn T (Ioo 0 ε₁) := hT.mono (Ioo_subset_Ico_self.trans h1)
      have hg_cont : ContinuousOn
          (Function.uncurry fun s v ↦ 1 / τ (μ s) (γ s (T s * v))) (Ioo 0 ε₁ ×ˢ Icc 0 1) :=
        h_int_cont.comp (continuousOn_fst.prodMk
          ((hT_Ioo.comp continuousOn_fst (fun _ (hp : _ ∈ Ioo 0 ε₁ ×ˢ Icc 0 1) ↦ hp.1)).mul
            continuousOn_snd))
          (fun _ (hp : _ ∈ Ioo 0 ε₁ ×ˢ Icc 0 1) ↦ ⟨hp.1, mem_univ _⟩)
      have hcongr : ∀ᶠ s in 𝓝 s₀,
          T' s = T s * ∫ v in (0 : ℝ)..1, 1 / τ (μ s) (γ s (T s * v)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs₀_Ioo] with s hs
        dsimp only [T']
        rw [ite_eq_right_iff.mpr fun h0 ↦ (hs.1.ne' h0).elim]
        exact hσ_eq s hs (T s)
      exact (((hT_Ioo.mul (continuousOn_unit_intervalIntegral hg_cont)) s₀ hs₀_Ioo).continuousAt
        (isOpen_Ioo.mem_nhds hs₀_Ioo) |>.congr (EventuallyEq.symm hcongr)).continuousWithinAt
  · have hσ_cont : ∀ u, ContinuousOn (fun s ↦ σ s u) (Ioo 0 ε₁) := fun u ↦ by
      have hg_u : ContinuousOn (Function.uncurry fun s v ↦ 1 / τ (μ s) (γ s (u * v)))
          (Ioo 0 ε₁ ×ˢ Icc 0 1) :=
        h_int_cont.comp (continuousOn_fst.prodMk (continuousOn_const.mul continuousOn_snd))
          fun _ hp ↦ ⟨hp.1, mem_univ _⟩
      exact (continuousOn_const.mul (continuousOn_unit_intervalIntegral hg_u)).congr
        fun s hs ↦ hσ_eq s hs u
    exact (hγc.mono (Set.prod_mono_left h2)).comp (continuousOn_fst.prodMk
      (continuousOn_monotone_inv hσ_cont (fun s hs ↦ (hψ_spec s hs).2.1)
        (fun s hs ↦ (hψ_spec s hs).1))) fun _ hp ↦ ⟨hp.1, mem_univ _⟩

/-- Equivalence of `HasPlanarHopfBifurcationAt` under positive continuous parameter-dependent
orbital time rescaling $\tau(\mu, x) > 0$. -/
theorem hasPlanarHopfBifurcationAt_timeRescale_iff {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {I : Set ℝ} {U : Set (ℝ × ℝ)} {xEq : ℝ → ℝ × ℝ} {μ₀ : ℝ} {τ : ℝ → (ℝ × ℝ) → ℝ}
    (hI : IsOpen I) (hμ₀ : μ₀ ∈ I) (hU : IsOpen U) (hx₀ : xEq μ₀ ∈ U)
    (hτ_cont : ContinuousOn (Function.uncurry τ) (I ×ˢ U)) (hτ_pos : 0 < τ μ₀ (xEq μ₀)) :
    HasPlanarHopfBifurcationAt (fun μ x ↦ τ μ x • F μ x) U xEq μ₀ ↔
      HasPlanarHopfBifurcationAt F U xEq μ₀ := by
  have hmem : (μ₀, xEq μ₀) ∈ I ×ˢ U := ⟨hμ₀, hx₀⟩
  have hopen := hI.prod hU
  have hτ_at := (hτ_cont _ hmem).continuousAt (hopen.mem_nhds hmem)
  have hτ_nhds : ∀ᶠ p in 𝓝 (μ₀, xEq μ₀), ContinuousAt (Function.uncurry τ) p := by
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact (hτ_cont p hp).continuousAt (hopen.mem_nhds hp)
  refine ⟨fun h ↦ ?_, fun h ↦ h.timeRescale hτ_at hτ_nhds hτ_pos⟩
  have hpos_ev : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (μ₀, xEq μ₀), 0 < τ p.1 p.2 :=
    hτ_at.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds hτ_pos)
  obtain ⟨r_p, hr_p, hball_pos⟩ := Metric.eventually_nhds_iff.mp hpos_ev
  have hτ_inv_at : ContinuousAt (Function.uncurry fun μ x ↦ (τ μ x)⁻¹) (μ₀, xEq μ₀) :=
    hτ_at.inv₀ hτ_pos.ne'
  have hτ_inv_nhds : ∀ᶠ p in 𝓝 (μ₀, xEq μ₀),
      ContinuousAt (Function.uncurry fun μ x ↦ (τ μ x)⁻¹) p := by
    filter_upwards [hτ_nhds, hpos_ev] with p h1 h2
    exact h1.inv₀ h2.ne'
  obtain ⟨ε, μ, T, γ, hε, hμ, hμ0, hT, hT0, hγc, hsol, hamp⟩ :=
    ((hasPlanarHopfBifurcationAt_inter_nhds_iff (V := Metric.ball (xEq μ₀) r_p)
      (Metric.ball_mem_nhds _ hr_p)).mpr h).timeRescale
      hτ_inv_at hτ_inv_nhds (inv_pos.mpr hτ_pos)
  have hμ_t : Tendsto μ (𝓝[>] 0) (𝓝 μ₀) :=
    hμ0 ▸ (hμ 0 ⟨le_rfl, hε⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGT hε)
  obtain ⟨η, hη, hη_μ⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hμ_t.eventually (Metric.ball_mem_nhds μ₀ hr_p)))
  have h1 : Ico 0 (min ε η) ⊆ Ico 0 ε := Ico_subset_Ico_right (min_le_left _ _)
  have h2 : Ioo 0 (min ε η) ⊆ Ioo 0 ε := Ioo_subset_Ioo_right (min_le_left _ _)
  refine ⟨min ε η, μ, T, γ, lt_min hε hη, hμ.mono h1, hμ0, hT.mono h1, hT0,
    hγc.mono (Set.prod_mono_left h2), fun s hs ↦ ?_, hamp⟩
  have hs' := hsol s (h2 hs)
  have hd_μ := hη_μ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact lt_of_lt_of_le hs.2 (min_le_right _ _)) hs.1
  refine ⟨hs'.period_pos, hs'.periodic, fun t ↦ (hs'.mem t).1, fun t ↦ ?_, hs'.exists_ne⟩
  have hne : τ (μ s) (γ s t) ≠ 0 :=
    (hball_pos (y := (μ s, γ s t)) (by rw [Prod.dist_eq]; exact max_lt hd_μ (hs'.mem t).2)).ne'
  have hd_t := hs'.hasDerivAt t
  dsimp only at hd_t
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hd_t

/-! ### 2. General-$C^n$ Hadamard divided slope and polar blow-up vector field API -/

private lemma prod_mul_mem_Ioo_aux {P : Type*} {W : Set P} {δ τ r : ℝ} {p : P}
    (hp : p ∈ W) (hr : r ∈ Ioo (-δ) δ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (p, τ * r) ∈ W ×ˢ Ioo (-δ) δ := by
  have hδ : 0 < δ := by linarith [hr.1, hr.2]
  refine ⟨hp, ?_, ?_⟩
  · rcases le_or_gt 0 r with hge | hlt
    · exact (neg_lt_zero.2 hδ).trans_le (mul_nonneg hτ.1 hge)
    · have := mul_le_mul_of_nonpos_right hτ.2 hlt.le; linarith [hr.1]
  · rcases le_or_gt 0 r with hge | hlt
    · have := mul_le_mul_of_nonneg_right hτ.2 hge; linarith [hr.2]
    · exact (mul_nonpos_of_nonneg_of_nonpos hτ.1 hlt.le).trans_lt hδ

/-- General-$C^n$ regularity of `PaperLib.Dynamics.hadamardDividedSlope`: if $W \subseteq P$ is open
and $R \colon P \times \mathbb{R} \to Y$ is of class $C^{n + 1}$ on
$W \times (-\delta, \delta)$ (for any $n \in \mathbb{N} \cup \{\infty\}$), then
`PaperLib.Dynamics.hadamardDividedSlope R` is of class $C^n$ on $W \times (-\delta, \delta)$. -/
theorem contDiffOn_hadamardDividedSlope {P Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {W : Set P} {δ : ℝ} {R : P × ℝ → Y} {n : ℕ∞}
    (hW : IsOpen W) (hR : ContDiffOn ℝ (n + 1 : ℕ∞) R (W ×ˢ Ioo (-δ) δ)) :
    ContDiffOn ℝ n (PaperLib.Dynamics.hadamardDividedSlope R) (W ×ˢ Ioo (-δ) δ) := by
  let Ω : Set (P × ℝ) := W ×ˢ Ioo (-δ) δ
  have hΩ : IsOpen Ω := hW.prod isOpen_Ioo
  have hDR : ContDiffOn ℝ n (fderiv ℝ R) Ω :=
    hR.fderiv_of_isOpen hΩ (by simp : ((n : ℕ∞ω) + 1 : ℕ∞ω) ≤ ((n + 1 : ℕ∞) : ℕ∞ω))
  let f : (P × ℝ) → ℝ → Y := fun q τ ↦ fderiv ℝ R (q.1, τ * q.2) (0, 1)
  have hf_smooth : ContDiffOn ℝ n (Function.uncurry f) (Ω ×ˢ Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ Y ((0 : P), (1 : ℝ))).contDiff.comp_contDiffOn
      (hDR.comp ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).contDiffOn
        fun p hp ↦ prod_mul_mem_Ioo_aux hp.1.1 hp.1.2 hp.2)
  have h_param : ContDiffOn ℝ n (fun q : P × ℝ ↦ ∫ τ in Ioc (0 : ℝ) 1, f q τ) Ω :=
    hf_smooth.parametric_integral hΩ isCompact_Icc Ioc_subset_Icc_self (by simp)
  refine h_param.congr fun q hq ↦ ?_
  rw [PaperLib.Dynamics.hadamardDividedSlope_eq_integral_fderiv
      hW (hR.differentiableOn (by simp)) hq,
    intervalIntegral.integral_of_le zero_le_one]

/-- Desingularized polar Hadamard divided-slope field for a planar parameter-dependent vector
field $G \colon \mathbb{R} \times (\mathbb{R} \times \mathbb{R}) \to \mathbb{R} \times
\mathbb{R}$, defined by `PaperLib.Dynamics.hadamardDividedSlope` applied to
$((\mu, \theta), r) \mapsto G(\mu, (r\cos\theta, r\sin\theta))$. -/
noncomputable def polarDividedField (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ r θ : ℝ) : ℝ × ℝ :=
  PaperLib.Dynamics.hadamardDividedSlope
    (fun q : (ℝ × ℝ) × ℝ ↦ G (q.1.1, (q.2 * Real.cos q.1.2, q.2 * Real.sin q.1.2)))
    ((μ, θ), r)

theorem polarDividedField_def (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) :
    polarDividedField G = fun μ r θ ↦ PaperLib.Dynamics.hadamardDividedSlope
      (fun q : (ℝ × ℝ) × ℝ ↦ G (q.1.1, (q.2 * Real.cos q.1.2, q.2 * Real.sin q.1.2)))
      ((μ, θ), r) := by rfl

@[simp] theorem polarDividedField_apply (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ r θ : ℝ) :
    polarDividedField G μ r θ = PaperLib.Dynamics.hadamardDividedSlope
      (fun q : (ℝ × ℝ) × ℝ ↦ G (q.1.1, (q.2 * Real.cos q.1.2, q.2 * Real.sin q.1.2)))
      ((μ, θ), r) := by rfl

/-- Desingularized radial velocity $\widetilde{G}_r(\mu, r, \theta) =
(\cos\theta)\,\widetilde{G}_1 + (\sin\theta)\,\widetilde{G}_2$. -/
noncomputable def polarRadialVel (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ r θ : ℝ) : ℝ :=
  Real.cos θ * (polarDividedField G μ r θ).1 + Real.sin θ * (polarDividedField G μ r θ).2

theorem polarRadialVel_def (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) :
    polarRadialVel G = fun μ r θ ↦ Real.cos θ * (polarDividedField G μ r θ).1 +
      Real.sin θ * (polarDividedField G μ r θ).2 := by rfl

@[simp] theorem polarRadialVel_apply (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ r θ : ℝ) :
    polarRadialVel G μ r θ = Real.cos θ * (polarDividedField G μ r θ).1 +
      Real.sin θ * (polarDividedField G μ r θ).2 := by rfl

/-- Desingularized angular velocity $\widetilde{G}_\theta(\mu, r, \theta) =
-(\sin\theta)\,\widetilde{G}_1 + (\cos\theta)\,\widetilde{G}_2$. -/
noncomputable def polarAngularVel (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ r θ : ℝ) : ℝ :=
  -Real.sin θ * (polarDividedField G μ r θ).1 + Real.cos θ * (polarDividedField G μ r θ).2

theorem polarAngularVel_def (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) :
    polarAngularVel G = fun μ r θ ↦ -Real.sin θ * (polarDividedField G μ r θ).1 +
      Real.cos θ * (polarDividedField G μ r θ).2 := by rfl

@[simp] theorem polarAngularVel_apply (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ r θ : ℝ) :
    polarAngularVel G μ r θ = -Real.sin θ * (polarDividedField G μ r θ).1 +
      Real.cos θ * (polarDividedField G μ r θ).2 := by rfl

/-- Polar logarithmic-radius slope $R_{\mathrm{polar}}(\mu, r, \theta) =
\widetilde{G}_r(\mu, r, \theta) / \widetilde{G}_\theta(\mu, r, \theta)$ governing the polar
phase-plane ODE $dr/d\theta = r\,R_{\mathrm{polar}}(\mu, r, \theta)$. -/
noncomputable def polarSlope (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ r θ : ℝ) : ℝ :=
  polarRadialVel G μ r θ / polarAngularVel G μ r θ

theorem polarSlope_def (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) :
    polarSlope G = fun μ r θ ↦ polarRadialVel G μ r θ / polarAngularVel G μ r θ := by rfl

@[simp] theorem polarSlope_apply (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ r θ : ℝ) :
    polarSlope G μ r θ = polarRadialVel G μ r θ / polarAngularVel G μ r θ := by rfl

/-- $C^n$ regularity of `polarDividedField G` on $(I_0 \times \mathbb{R}) \times (-\delta, \delta)$
when $G$ is $C^{n+1}$ on $I_0 \times U_0$. -/
theorem contDiffOn_polarDividedField {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {n : ℕ∞}
    {I₀ : Set ℝ} {U₀ : Set (ℝ × ℝ)} (hI₀ : IsOpen I₀) {δ : ℝ}
    (hmaps : ∀ μ ∈ I₀, ∀ r ∈ Ioo (-δ) δ, ∀ θ : ℝ,
      (μ, (r * Real.cos θ, r * Real.sin θ)) ∈ I₀ ×ˢ U₀)
    (hG : ContDiffOn ℝ (n + 1 : ℕ∞) G (I₀ ×ˢ U₀)) :
    ContDiffOn ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ polarDividedField G q.1.1 q.2 q.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ) δ) :=
  contDiffOn_hadamardDividedSlope (hI₀.prod isOpen_univ)
    (hG.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.mul (contDiff_snd.comp contDiff_fst).cos).prodMk
        (contDiff_snd.mul (contDiff_snd.comp contDiff_fst).sin))).contDiffOn
      fun q hq ↦ hmaps q.1.1 hq.1.1 q.2 hq.2 q.1.2)

/-- $C^n$ regularity of `polarRadialVel G` on $(I_0 \times \mathbb{R}) \times (-\delta, \delta)$
when $G$ is $C^{n+1}$ on $I_0 \times U_0$. -/
theorem contDiffOn_polarRadialVel {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {n : ℕ∞}
    {I₀ : Set ℝ} {U₀ : Set (ℝ × ℝ)} (hI₀ : IsOpen I₀) {δ : ℝ}
    (hmaps : ∀ μ ∈ I₀, ∀ r ∈ Ioo (-δ) δ, ∀ θ : ℝ,
      (μ, (r * Real.cos θ, r * Real.sin θ)) ∈ I₀ ×ˢ U₀)
    (hG : ContDiffOn ℝ (n + 1 : ℕ∞) G (I₀ ×ˢ U₀)) :
    ContDiffOn ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ polarRadialVel G q.1.1 q.2 q.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ) δ) :=
  let hdiv := contDiffOn_polarDividedField hI₀ hmaps hG
  (((contDiff_fst.snd).cos.contDiffOn.mul hdiv.fst).add
    ((contDiff_fst.snd).sin.contDiffOn.mul hdiv.snd)).congr fun q _ ↦
    polarRadialVel_apply G q.1.1 q.2 q.1.2

/-- $C^n$ regularity of `polarAngularVel G` on $(I_0 \times \mathbb{R}) \times (-\delta, \delta)$
when $G$ is $C^{n+1}$ on $I_0 \times U_0$. -/
theorem contDiffOn_polarAngularVel {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {n : ℕ∞}
    {I₀ : Set ℝ} {U₀ : Set (ℝ × ℝ)} (hI₀ : IsOpen I₀) {δ : ℝ}
    (hmaps : ∀ μ ∈ I₀, ∀ r ∈ Ioo (-δ) δ, ∀ θ : ℝ,
      (μ, (r * Real.cos θ, r * Real.sin θ)) ∈ I₀ ×ˢ U₀)
    (hG : ContDiffOn ℝ (n + 1 : ℕ∞) G (I₀ ×ˢ U₀)) :
    ContDiffOn ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ polarAngularVel G q.1.1 q.2 q.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ) δ) :=
  let hdiv := contDiffOn_polarDividedField hI₀ hmaps hG
  (((contDiff_fst.snd).sin.neg.contDiffOn.mul hdiv.fst).add
    ((contDiff_fst.snd).cos.contDiffOn.mul hdiv.snd)).congr fun q _ ↦
    polarAngularVel_apply G q.1.1 q.2 q.1.2

/-- $C^n$ regularity of `polarSlope G` where `polarAngularVel G` is nonvanishing. -/
theorem contDiffOn_polarSlope {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {n : ℕ∞}
    {I₀ : Set ℝ} {U₀ : Set (ℝ × ℝ)} (hI₀ : IsOpen I₀) {δ : ℝ}
    (hmaps : ∀ μ ∈ I₀, ∀ r ∈ Ioo (-δ) δ, ∀ θ : ℝ,
      (μ, (r * Real.cos θ, r * Real.sin θ)) ∈ I₀ ×ˢ U₀)
    (hang_ne : ∀ μ ∈ I₀, ∀ r ∈ Ioo (-δ) δ, ∀ θ : ℝ, polarAngularVel G μ r θ ≠ 0)
    (hG : ContDiffOn ℝ (n + 1 : ℕ∞) G (I₀ ×ˢ U₀)) :
    ContDiffOn ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ polarSlope G q.1.1 q.2 q.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ) δ) :=
  ((contDiffOn_polarRadialVel hI₀ hmaps hG).div
    (contDiffOn_polarAngularVel hI₀ hmaps hG)
    fun q hq ↦ hang_ne q.1.1 hq.1.1 q.2 hq.2 q.1.2).congr
    fun q _ ↦ polarSlope_apply G q.1.1 q.2 q.1.2

/-- Exact evaluation of `polarDividedField G μ 0 θ` in terms of the spatial Jacobian
`PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0)`. -/
theorem polarDividedField_zero_right {G : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    {μ : ℝ} (hGdiff : DifferentiableAt ℝ G (μ, (0, 0))) (θ : ℝ) :
    let J := PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0)
    polarDividedField G μ 0 θ =
      (J 0 0 * Real.cos θ + J 0 1 * Real.sin θ,
       J 1 0 * Real.cos θ + J 1 1 * Real.sin θ) := by
  dsimp [polarDividedField]; rw [PaperLib.Dynamics.hadamardDividedSlope_zero_right]
  have hpair : HasDerivAt (fun r : ℝ ↦ (μ, (r * Real.cos θ, r * Real.sin θ)))
      (0, (Real.cos θ, Real.sin θ)) 0 :=
    (hasDerivAt_const 0 μ).prodMk (((hasDerivAt_id 0).mul_const (Real.cos θ)).prodMk
      ((hasDerivAt_id 0).mul_const (Real.sin θ)) |>.congr_deriv (by simp))
  have hG0 : HasFDerivAt G (fderiv ℝ G (μ, (0, 0))) (μ, (0 * Real.cos θ, 0 * Real.sin θ)) := by
    simpa using hGdiff.hasFDerivAt
  have hd_full : HasDerivAt (fun r : ℝ ↦ G (μ, (r * Real.cos θ, r * Real.sin θ)))
      (fderiv ℝ G (μ, (0, 0)) (0, (Real.cos θ, Real.sin θ))) 0 :=
    hG0.comp_hasDerivAt 0 hpair
  have hG_slice : HasFDerivAt (fun y : ℝ × ℝ ↦ G (μ, y))
      ((fderiv ℝ G (μ, (0, 0))).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) (0, 0) :=
    hGdiff.hasFDerivAt.comp (0, 0) (hasFDerivAt_prodMk_right (𝕜 := ℝ) μ (0, 0))
  have h_eq : fderiv ℝ G (μ, (0, 0)) (0, (Real.cos θ, Real.sin θ)) =
      fderiv ℝ (fun y : ℝ × ℝ ↦ G (μ, y)) (0, 0) (Real.cos θ, Real.sin θ) := by
    rw [hG_slice.fderiv]; rfl
  rw [hd_full.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, h_eq,
    PaperLib.Dynamics.fderiv_eq_matToPlanarCLM, PaperLib.Dynamics.matToPlanarCLM_apply]

/-- $2\pi$-periodicity of `polarDividedField` in $\theta$. -/
theorem polarDividedField_periodic (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ r θ : ℝ) :
    polarDividedField G μ r (θ + 2 * Real.pi) = polarDividedField G μ r θ := by
  simp [polarDividedField_apply, PaperLib.Dynamics.hadamardDividedSlope_def, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- $2\pi$-periodicity of `polarAngularVel` in $\theta$. -/
theorem polarAngularVel_periodic (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ r θ : ℝ) :
    polarAngularVel G μ r (θ + 2 * Real.pi) = polarAngularVel G μ r θ := by
  rw [polarAngularVel_apply, polarAngularVel_apply, polarDividedField_periodic,
    Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- $2\pi$-periodicity of `polarRadialVel` in $\theta$. -/
theorem polarRadialVel_periodic (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ r θ : ℝ) :
    polarRadialVel G μ r (θ + 2 * Real.pi) = polarRadialVel G μ r θ := by
  rw [polarRadialVel_apply, polarRadialVel_apply, polarDividedField_periodic,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- $2\pi$-periodicity of `polarSlope` in $\theta$. -/
theorem polarSlope_periodic (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ r θ : ℝ) :
    polarSlope G μ r (θ + 2 * Real.pi) = polarSlope G μ r θ := by
  rw [polarSlope_apply, polarSlope_apply, polarRadialVel_periodic, polarAngularVel_periodic]

/-- Exact evaluation of `polarAngularVel`, `polarRadialVel`, and `polarSlope` at $r = 0$ when
$D_y G(\mu_0, 0) = \begin{pmatrix} 0 & -\omega_0 \\ \omega_0 & 0 \end{pmatrix}$. -/
theorem polarSlope_zero_center {G : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    {μ₀ ω₀ : ℝ} (hGdiff : DifferentiableAt ℝ G (μ₀, (0, 0)))
    (hLin : PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ₀, y)) (0, 0) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => -ω₀ | 1, 0 => ω₀ | 1, 1 => 0) (θ : ℝ) :
    polarAngularVel G μ₀ 0 θ = ω₀ ∧ polarRadialVel G μ₀ 0 θ = 0 ∧
      polarSlope G μ₀ 0 θ = 0 := by
  have hdiv := polarDividedField_zero_right hGdiff θ
  dsimp only at hdiv; rw [hLin] at hdiv; simp only [Matrix.of_apply] at hdiv
  rw [polarSlope_apply, polarAngularVel_apply, polarRadialVel_apply, hdiv]
  have hang : -Real.sin θ * (0 * Real.cos θ + -ω₀ * Real.sin θ) +
      Real.cos θ * (ω₀ * Real.cos θ + 0 * Real.sin θ) = ω₀ := by
    linear_combination ω₀ * (Real.cos_sq_add_sin_sq θ)
  have hrad : Real.cos θ * (0 * Real.cos θ + -ω₀ * Real.sin θ) +
      Real.sin θ * (ω₀ * Real.cos θ + 0 * Real.sin θ) = 0 := by ring
  exact ⟨hang, hrad, by rw [hrad, zero_div]⟩

/-! ### 3. Periodic polar integral-curve reconstruction -/

private lemma polar_rot_mul {θ a b : ℝ} :
    (Real.cos θ * (Real.cos θ * a - Real.sin θ * b) +
      Real.sin θ * (Real.sin θ * a + Real.cos θ * b),
     -Real.sin θ * (Real.cos θ * a - Real.sin θ * b) +
      Real.cos θ * (Real.sin θ * a + Real.cos θ * b)) = (a, b) := by
  have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  ext <;> dsimp <;> [linear_combination a * h1; linear_combination b * h1]

private lemma polarField_periodic_zsmul {g : ℝ → ℝ} (hg : Function.Periodic g (2 * Real.pi))
    (k : ℤ) (θ : ℝ) : g (θ - k * (2 * Real.pi)) = g θ := by
  simpa [zsmul_eq_mul] using (hg.zsmul k (θ - k * (2 * Real.pi))).symm

private noncomputable def periodicWrap (ρ : C(Icc (0 : ℝ) (2 * Real.pi), ℝ)) (θ : ℝ) : ℝ :=
  ρ ⟨θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi),
    ⟨Int.sub_floor_div_mul_nonneg θ Real.two_pi_pos,
      (Int.sub_floor_div_mul_lt θ Real.two_pi_pos).le⟩⟩

private lemma periodicWrap_periodic (ρ : C(Icc (0 : ℝ) (2 * Real.pi), ℝ)) (θ : ℝ) :
    periodicWrap ρ (θ + 2 * Real.pi) = periodicWrap ρ θ := by
  have hfl : ⌊(θ + 2 * Real.pi) / (2 * Real.pi)⌋ = ⌊θ / (2 * Real.pi)⌋ + 1 := by
    rw [add_div, div_self Real.two_pi_pos.ne', Int.floor_add_one]
  have harg : (θ + 2 * Real.pi) - (⌊(θ + 2 * Real.pi) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) =
      θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
    rw [hfl, Int.cast_add, Int.cast_one]; ring
  dsimp [periodicWrap]; exact congrArg ρ (Subtype.ext harg)

private lemma periodicWrap_icc (ρ : C(Icc (0 : ℝ) (2 * Real.pi), ℝ))
    (h0 : ρ ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩⟩ = 0)
    (h2pi : ρ ⟨2 * Real.pi, ⟨Real.two_pi_pos.le, le_rfl⟩⟩ = 0)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) : periodicWrap ρ θ = ρ ⟨θ, hθ⟩ := by
  dsimp [periodicWrap]
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · have hfl : ⌊(2 * Real.pi) / (2 * Real.pi)⌋ = 1 := by
      rw [div_self Real.two_pi_pos.ne', Int.floor_one]
    have h0_eq : periodicWrap ρ (2 * Real.pi) = ρ ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩⟩ :=
      congrArg ρ (Subtype.ext (by dsimp only; rw [hfl]; simp))
    change periodicWrap ρ (2 * Real.pi) = ρ ⟨2 * Real.pi, hθ⟩
    rw [h0_eq, h0, h2pi]
  · have hfl : ⌊θ / (2 * Real.pi)⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg hθ.1 Real.two_pi_pos.le, (div_lt_one Real.two_pi_pos).mpr hlt⟩
    exact congrArg ρ (Subtype.ext (by dsimp only; rw [hfl]; simp))

private lemma continuousOn_periodicWrap {S : Set ℝ}
    {ρ : ℝ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ)} (hρ_cont : ContinuousOn ρ S)
    (h0 : ∀ s ∈ S, ρ s ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩⟩ = 0)
    (h2pi : ∀ s ∈ S, ρ s ⟨2 * Real.pi, ⟨Real.two_pi_pos.le, le_rfl⟩⟩ = 0) :
    ContinuousOn (fun p : ℝ × ℝ ↦ periodicWrap (ρ p.1) p.2) (S ×ˢ univ) := by
  let K := Icc (0 : ℝ) (2 * Real.pi)
  have hcont_K : ContinuousOn (fun q : ℝ × K ↦ ρ q.1 q.2) (S ×ˢ univ) :=
    ContinuousEval.continuous_eval.comp_continuousOn
      ((hρ_cont.comp' (continuousOn_fst (s := S ×ˢ (univ : Set K)))
        fun (_ : ℝ × K) hp ↦ hp.1).prodMk
        (continuousOn_snd (s := S ×ˢ (univ : Set K))))
  have hphi_cont : ∀ k : ℤ, ContinuousOn (fun p : ℝ × ℝ ↦
      ρ p.1 (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le (p.2 - (k : ℝ) * (2 * Real.pi))))
      (S ×ˢ univ) := fun k ↦ by
    have hmap : Continuous (fun p : ℝ × ℝ ↦
        (p.1, Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le (p.2 - (k : ℝ) * (2 * Real.pi)))) :=
      continuous_fst.prodMk (continuous_projIcc.comp (continuous_snd.sub continuous_const))
    exact hcont_K.comp' hmap.continuousOn fun (_ : ℝ × ℝ) hp ↦ ⟨hp.1, mem_univ _⟩
  have hphi_eq : ∀ k : ℤ,
      ∀ p ∈ S ×ˢ Icc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)),
      periodicWrap (ρ p.1) p.2 = ρ p.1 (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le
        (p.2 - (k : ℝ) * (2 * Real.pi))) := fun k p hp ↦ by
    have huK : p.2 - (k : ℝ) * (2 * Real.pi) ∈ K := ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    rw [Set.projIcc_of_mem Real.two_pi_pos.le huK,
      ← periodicWrap_icc (ρ p.1) (h0 p.1 hp.1) (h2pi p.1 hp.1) huK]
    exact (polarField_periodic_zsmul (periodicWrap_periodic (ρ p.1)) k p.2).symm
  intro ⟨s₀, θ₀⟩ ⟨hs₀, _⟩
  let m : ℤ := ⌊θ₀ / (2 * Real.pi)⌋
  have hm_le : (m : ℝ) * (2 * Real.pi) ≤ θ₀ := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le _)
  have hm_lt : θ₀ < ((m : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one _)
  let A := S ×ˢ Icc (((m : ℝ) - 1) * (2 * Real.pi)) ((m : ℝ) * (2 * Real.pi))
  let B := S ×ˢ Icc ((m : ℝ) * (2 * Real.pi)) (((m : ℝ) + 1) * (2 * Real.pi))
  have hB : ContinuousOn (fun p : ℝ × ℝ ↦ periodicWrap (ρ p.1) p.2) B :=
    ((hphi_cont m).mono (prod_mono_right (subset_univ _))).congr (hphi_eq m)
  rcases hm_le.eq_or_lt with h_eq | h_lt
  · have hA : ContinuousOn (fun p : ℝ × ℝ ↦ periodicWrap (ρ p.1) p.2) A :=
      ((hphi_cont (m - 1)).mono (prod_mono_right (subset_univ _))).congr fun p hp ↦
        hphi_eq (m - 1) p ⟨hp.1, by push_cast; linarith [hp.2.1], by push_cast; linarith [hp.2.2]⟩
    have hAB := (hA (s₀, θ₀) ⟨hs₀, by linarith [Real.two_pi_pos], h_eq.ge⟩).union
      (hB (s₀, θ₀) ⟨hs₀, hm_le, hm_lt.le⟩)
    refine hAB.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨univ ×ˢ Ioo (((m : ℝ) - 1) * (2 * Real.pi)) (((m : ℝ) + 1) * (2 * Real.pi)),
        isOpen_univ.prod isOpen_Ioo, ⟨trivial, by linarith [Real.two_pi_pos], hm_lt⟩,
        fun p hp ↦ ?_⟩)
    rcases le_or_gt p.2 ((m : ℝ) * (2 * Real.pi)) with hle | hgt
    · exact Or.inl ⟨hp.2.1, hp.1.2.1.le, hle⟩
    · exact Or.inr ⟨hp.2.1, hgt.le, hp.1.2.2.le⟩
  · refine (hB (s₀, θ₀) ⟨hs₀, hm_le, hm_lt.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨univ ×ˢ Ioo ((m : ℝ) * (2 * Real.pi)) (((m : ℝ) + 1) * (2 * Real.pi)),
        isOpen_univ.prod isOpen_Ioo, ⟨trivial, h_lt, hm_lt⟩,
        fun _ hp ↦ ⟨hp.2.1, hp.1.2.1.le, hp.1.2.2.le⟩⟩)

private lemma hasDerivAt_periodicWrap {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {I₀ : Set ℝ} {δ s μ : ℝ}
    (hμ : μ ∈ I₀)
    (hslope_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ polarSlope G q.1.1 q.2 q.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ) δ))
    {ρ : C(Icc (0 : ℝ) (2 * Real.pi), ℝ)}
    (h0 : ρ ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩⟩ = 0)
    (h2pi : ρ ⟨2 * Real.pi, ⟨Real.two_pi_pos.le, le_rfl⟩⟩ = 0)
    (hbd : ∀ ϑ : Icc (0 : ℝ) (2 * Real.pi), |s * Real.exp (ρ ϑ)| < δ)
    (hint : ∀ θ (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)),
      ρ ⟨θ, hθ⟩ = ∫ ϑ in (0 : ℝ)..θ,
        polarSlope G μ (s * Real.exp (ρ (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ))) ϑ)
    (θ : ℝ) :
    HasDerivAt (periodicWrap ρ) (polarSlope G μ (s * Real.exp (periodicWrap ρ θ)) θ) θ := by
  let K := Icc (0 : ℝ) (2 * Real.pi)
  have hrho_cont : Continuous (periodicWrap ρ) :=
    (continuousOn_periodicWrap (S := {s}) continuousOn_const (fun _ _ ↦ h0)
      (fun _ _ ↦ h2pi)).comp_continuous (continuous_const.prodMk continuous_id)
      fun t ↦ ⟨rfl, mem_univ t⟩
  let f : ℝ → ℝ := fun ϑ ↦ polarSlope G μ (s * Real.exp (periodicWrap ρ ϑ)) ϑ
  have hcont_sl : Continuous f := by
    refine hslope_cont.comp_continuous ((continuous_const.prodMk continuous_id).prodMk
      (continuous_const.mul (Real.continuous_exp.comp hrho_cont))) fun t ↦ ⟨⟨hμ, mem_univ _⟩, ?_⟩
    exact abs_lt.mp (hbd ⟨t - (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi),
      ⟨Int.sub_floor_div_mul_nonneg t Real.two_pi_pos,
        (Int.sub_floor_div_mul_lt t Real.two_pi_pos).le⟩⟩)
  have hf_per : Function.Periodic f (2 * Real.pi) := fun t ↦ by
    dsimp [f]; rw [periodicWrap_periodic ρ t, polarSlope_periodic]
  let F : ℝ → ℝ := fun t ↦ ∫ ϑ in (0 : ℝ)..t, f ϑ
  have hF_icc : ∀ θ (hθ : θ ∈ K), F θ = ρ ⟨θ, hθ⟩ := fun θ hθ ↦ by
    rw [hint θ hθ]
    refine intervalIntegral.integral_congr fun ϑ hϑ ↦ ?_
    rw [Set.uIcc_of_le hθ.1] at hϑ
    have hϑK : ϑ ∈ K := ⟨hϑ.1, hϑ.2.trans hθ.2⟩
    dsimp [f]
    rw [Set.projIcc_of_mem Real.two_pi_pos.le hϑK, periodicWrap_icc ρ h0 h2pi hϑK]
  have hF_2pi : F (2 * Real.pi) = 0 := by
    rw [hF_icc _ ⟨Real.two_pi_pos.le, le_rfl⟩, h2pi]
  have hF_per : Function.Periodic F (2 * Real.pi) := fun t ↦ by
    dsimp [F]
    rw [periodic_intervalIntegral_shift hf_per hcont_sl t,
      show ∫ u in (0 : ℝ)..(2 * Real.pi), f u = 0 from hF_2pi, add_zero]
  have hwrap_eq : periodicWrap ρ = F := funext fun t ↦ by
    let k : ℤ := ⌊t / (2 * Real.pi)⌋
    have hkK : t - (k : ℝ) * (2 * Real.pi) ∈ K :=
      ⟨Int.sub_floor_div_mul_nonneg t Real.two_pi_pos,
        (Int.sub_floor_div_mul_lt t Real.two_pi_pos).le⟩
    change ρ ⟨t - (k : ℝ) * (2 * Real.pi), hkK⟩ = F t
    rw [← hF_icc _ hkK]
    exact polarField_periodic_zsmul hF_per k t
  have hdF : HasDerivAt F (f θ) θ :=
    intervalIntegral.integral_hasDerivAt_right (hcont_sl.intervalIntegrable 0 θ)
      (hcont_sl.stronglyMeasurableAtFilter _ _) hcont_sl.continuousAt
  have hval : f θ = polarSlope G μ (s * Real.exp (F θ)) θ := by dsimp [f]; rw [hwrap_eq]
  rw [hwrap_eq]; exact hval ▸ hdF

private noncomputable def polarConstLifted :
    C(Icc (0 : ℝ) (2 * Real.pi), (ℝ × ℝ) × ℝ) :=
  ⟨fun ϑ ↦ ((0, (ϑ : ℝ)), 0),
    (continuous_const.prodMk continuous_subtype_val).prodMk continuous_const⟩

private noncomputable def polarMuCLM :
    ℝ →L[ℝ] C(Icc (0 : ℝ) (2 * Real.pi), (ℝ × ℝ) × ℝ) where
  toFun ν := ⟨fun _ ↦ ((ν, 0), 0), continuous_const⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  cont := continuous_iff_continuousAt.mpr fun _ ↦ Metric.continuousAt_iff.mpr fun ε₁ hε₁ ↦
    ⟨ε₁, hε₁, fun _ hy ↦ (ContinuousMap.dist_lt_iff hε₁).mpr fun _ ↦ by
      simpa [Prod.dist_eq, Real.dist_eq] using hy⟩

private noncomputable def polarRadCLM :
    C(Icc (0 : ℝ) (2 * Real.pi), ℝ) →L[ℝ] C(Icc (0 : ℝ) (2 * Real.pi), (ℝ × ℝ) × ℝ) where
  toFun g := ⟨fun ϑ ↦ ((0, 0), g ϑ), continuous_const.prodMk g.continuous⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  cont := continuous_iff_continuousAt.mpr fun _ ↦ Metric.continuousAt_iff.mpr fun ε₁ hε₁ ↦
    ⟨ε₁, hε₁, fun _ hh ↦ (ContinuousMap.dist_lt_iff hε₁).mpr fun ϑ ↦ by
      simpa [Prod.dist_eq, dist_self] using (ContinuousMap.dist_lt_iff hε₁).mp hh ϑ⟩

private lemma periodCurve_contDiffOn {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {I₀ : Set ℝ} {δ ω₀ ε : ℝ} {k : ℕ∞}
    (hI₀ : IsOpen I₀) (hω₀ : 0 < ω₀) (hang_smooth : ContDiffOn ℝ k
      (fun q : (ℝ × ℝ) × ℝ ↦ polarAngularVel G q.1.1 q.2 q.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ) δ))
    (hang_pos : ∀ μ ∈ I₀, ∀ r ∈ Ioo (-δ) δ, ∀ θ : ℝ, ω₀ / 2 < polarAngularVel G μ r θ)
    {μ : ℝ → ℝ} {ρ : ℝ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ)}
    (hμ_smooth : ContDiffOn ℝ k μ (Ioo (-ε) ε)) (hμ_in : ∀ s ∈ Ioo (-ε) ε, μ s ∈ I₀)
    (hρ_smooth : ContDiffOn ℝ k ρ (Ioo (-ε) ε))
    (hρ_bd : ∀ s ∈ Ioo (-ε) ε, ∀ ϑ : Icc (0 : ℝ) (2 * Real.pi), |s * Real.exp (ρ s ϑ)| < δ)
    (h0 : ∀ s ∈ Ioo (-ε) ε, ρ s ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩⟩ = 0)
    (h2pi : ∀ s ∈ Ioo (-ε) ε, ρ s ⟨2 * Real.pi, ⟨Real.two_pi_pos.le, le_rfl⟩⟩ = 0) :
    ContDiffOn ℝ k (fun s ↦ ∫ ϑ in (0 : ℝ)..(2 * Real.pi),
      1 / polarAngularVel G (μ s) (s * Real.exp (periodicWrap (ρ s) ϑ)) ϑ) (Ioo (-ε) ε) := by
  let K := Icc (0 : ℝ) (2 * Real.pi)
  let L_int := ContinuousMap.intervalIntegralOperator (E := ℝ) 0 (2 * Real.pi) Real.two_pi_pos.le
  let evEnd : C(K, ℝ) →L[ℝ] ℝ :=
    ContinuousMap.evalCLM ℝ ⟨2 * Real.pi, ⟨Real.two_pi_pos.le, le_rfl⟩⟩
  let lift2 : ℝ → C(K, (ℝ × ℝ) × ℝ) := fun s ↦
    ⟨fun ϑ : K ↦ ((μ s, (ϑ : ℝ)), s * Real.exp (ρ s ϑ)),
      (continuous_const.prodMk continuous_subtype_val).prodMk
        (continuous_const.mul (Real.continuous_exp.comp (ρ s).continuous))⟩
  have h_pair : ContDiffOn ℝ k (fun s ↦ ((s, μ s), ρ s)) (Ioo (-ε) ε) :=
    (contDiffOn_id.prodMk hμ_smooth).prodMk hρ_smooth
  have hl_on : ContDiffOn ℝ k lift2 (Ioo (-ε) ε) := fun s hs ↦ by
    have he_at : ContDiffAt ℝ (k : ℕ∞ω)
        (fun q : ((ℝ × ℝ) × C(K, ℝ)) ↦ ContinuousMap.mkD
          (fun ϑ : K ↦ q.1.1 * Real.exp (q.2 ϑ)) 0) ((s, μ s), ρ s) := by
      have hexp := ContinuousMap.contDiffAt_mkD_comp (𝕜 := ℝ) (E := ℝ) (F := ℝ) k isOpen_univ
        Real.contDiff_exp.contDiffOn (fun _ ↦ trivial) (0 : C(K, ℝ)) (g := ρ s)
      have hsm : ContDiffAt ℝ (k : ℕ∞ω) (fun q : ℝ × C(K, ℝ) ↦ q.1 • q.2)
          (s, ContinuousMap.mkD (fun ϑ : K ↦ Real.exp (ρ s ϑ)) 0) :=
        contDiffAt_fst.smul contDiffAt_snd
      refine (hsm.comp ((s, μ s), ρ s) (contDiffAt_fst.fst.prodMk
        (hexp.comp ((s, μ s), ρ s) contDiffAt_snd))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ ?_)
      ext ϑ
      change (ContinuousMap.mkD (fun ϑ : K ↦ q.1.1 * Real.exp (q.2 ϑ)) 0) ϑ =
        q.1.1 * (ContinuousMap.mkD (fun ϑ : K ↦ Real.exp (q.2 ϑ)) 0) ϑ
      rw [ContinuousMap.mkD_apply_of_continuous (f := fun ϑ : K ↦ q.1.1 * Real.exp (q.2 ϑ))
          (continuous_const.mul (Real.continuous_exp.comp q.2.continuous)),
        ContinuousMap.mkD_apply_of_continuous (f := fun ϑ : K ↦ Real.exp (q.2 ϑ))
          (Real.continuous_exp.comp q.2.continuous)]
    have hdecomp : lift2 = fun s' ↦ polarConstLifted + polarMuCLM (μ s') +
        polarRadCLM (ContinuousMap.mkD (fun ϑ : K ↦ s' * Real.exp (ρ s' ϑ)) 0) := by
      ext s' ϑ <;> simp only [lift2, ContinuousMap.coe_mk, ContinuousMap.add_apply, Prod.fst_add,
        Prod.snd_add, polarConstLifted, polarMuCLM, polarRadCLM, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, add_zero, zero_add]
      exact (ContinuousMap.mkD_apply_of_continuous
        (continuous_const.mul (Real.continuous_exp.comp (ρ s').continuous))).symm
    have hr_on : ContDiffWithinAt ℝ (k : ℕ∞ω)
        (fun s' ↦ ContinuousMap.mkD (fun ϑ : K ↦ s' * Real.exp (ρ s' ϑ)) 0) (Ioo (-ε) ε) s :=
      (he_at.comp_contDiffWithinAt s (h_pair s hs)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) rfl
    rw [hdecomp]
    exact (contDiffWithinAt_const.add
      (polarMuCLM.contDiff.comp_contDiffWithinAt (hμ_smooth s hs))).add
      (polarRadCLM.contDiff.comp_contDiffWithinAt hr_on)
  have hinv_ang : ContDiffOn ℝ k
      (fun q : (ℝ × ℝ) × ℝ ↦ 1 / polarAngularVel G q.1.1 q.2 q.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ) δ) :=
    contDiffOn_const.div hang_smooth fun q hq ↦ by linarith [hang_pos q.1.1 hq.1.1 q.2 hq.2 q.1.2]
  let F_ang : ℝ → C(K, ℝ) := fun s ↦ ContinuousMap.mkD
    (fun ϑ : K ↦ 1 / polarAngularVel G (μ s) (s * Real.exp (ρ s ϑ)) (ϑ : ℝ)) 0
  have hF_ang_smooth : ContDiffOn ℝ k F_ang (Ioo (-ε) ε) := fun s hs ↦
    (ContinuousMap.contDiffAt_mkD_comp (𝕜 := ℝ) (E := (ℝ × ℝ) × ℝ) (F := ℝ) k
      ((hI₀.prod isOpen_univ).prod isOpen_Ioo) hinv_ang (g := lift2 s)
      (fun ϑ ↦ ⟨⟨hμ_in s hs, mem_univ _⟩, abs_lt.mp (hρ_bd s hs ϑ)⟩) 0).comp_contDiffWithinAt
      s (hl_on s hs)
  refine (evEnd.contDiff.comp_contDiffOn (L_int.contDiff.comp_contDiffOn hF_ang_smooth)).congr
    fun s hs ↦ ?_
  have hcont_inv : Continuous (fun ϑ : K ↦
      1 / polarAngularVel G (μ s) (s * Real.exp (ρ s ϑ)) (ϑ : ℝ)) := by
    have hc : Continuous (fun ϑ : K ↦ ((μ s, (ϑ : ℝ)), s * Real.exp (ρ s ϑ))) :=
      (continuous_const.prodMk continuous_subtype_val).prodMk
        (continuous_const.mul (Real.continuous_exp.comp (ρ s).continuous))
    refine continuous_const.div (hang_smooth.continuousOn.comp_continuous hc fun ϑ ↦
      ⟨⟨hμ_in s hs, mem_univ _⟩, abs_lt.mp (hρ_bd s hs ϑ)⟩) fun ϑ ↦ ?_
    linarith [hang_pos (μ s) (hμ_in s hs) (s * Real.exp (ρ s ϑ))
      (abs_lt.mp (hρ_bd s hs ϑ)) (ϑ : ℝ)]
  dsimp [evEnd, L_int, F_ang]
  rw [ContinuousMap.evalCLM_apply, ContinuousMap.intervalIntegralOperator_apply]
  refine intervalIntegral.integral_congr fun ϑ hϑ ↦ ?_
  have hϑK : ϑ ∈ K := by rwa [Set.uIcc_of_le Real.two_pi_pos.le] at hϑ
  rw [ContinuousMap.mkD_apply_of_continuous hcont_inv,
    Set.projIcc_of_mem Real.two_pi_pos.le hϑK, periodicWrap_icc (ρ s) (h0 s hs) (h2pi s hs) hϑK]

private noncomputable def polarAngVelPer (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ : ℝ → ℝ)
    (ρ : ℝ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ)) (s θ : ℝ) : ℝ :=
  polarAngularVel G (μ s) (s * Real.exp (periodicWrap (ρ s) θ)) θ

private lemma polarAngVelPer_apply (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ : ℝ → ℝ)
    (ρ : ℝ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ)) (s θ : ℝ) :
    polarAngVelPer G μ ρ s θ =
      polarAngularVel G (μ s) (s * Real.exp (periodicWrap (ρ s) θ)) θ := by rfl

private noncomputable def polarTimeOfTheta (G : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ : ℝ → ℝ)
    (ρ : ℝ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ)) (s θ : ℝ) : ℝ :=
  ∫ ϑ in (0 : ℝ)..θ, 1 / polarAngVelPer G μ ρ s ϑ

private lemma polarTimeOfTheta_spec {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {μ : ℝ → ℝ}
    {ρ : ℝ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ)} {ε ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ polarAngVelPer G μ ρ p.1 p.2) (Ioo (-ε) ε ×ˢ univ))
    (hg_pos : ∀ s ∈ Ioo (-ε) ε, ∀ θ : ℝ, ω₀ / 2 < polarAngVelPer G μ ρ s θ)
    {s : ℝ} (hs : s ∈ Ioo (-ε) ε) :
    (∀ θ, HasDerivAt (polarTimeOfTheta G μ ρ s) (1 / polarAngVelPer G μ ρ s θ) θ) ∧
    StrictMono (polarTimeOfTheta G μ ρ s) ∧ Function.Surjective (polarTimeOfTheta G μ ρ s) ∧
    (∀ θ, polarTimeOfTheta G μ ρ s (θ + 2 * Real.pi) =
      polarTimeOfTheta G μ ρ s θ + polarTimeOfTheta G μ ρ s (2 * Real.pi)) := by
  have hg_s : Continuous (polarAngVelPer G μ ρ s) :=
    hg_cont.comp_continuous (continuous_const.prodMk continuous_id) fun θ ↦ ⟨hs, mem_univ θ⟩
  have hg_per : Function.Periodic (polarAngVelPer G μ ρ s) (2 * Real.pi) := fun θ ↦ by
    dsimp [polarAngVelPer]; rw [periodicWrap_periodic (ρ s) θ, polarAngularVel_periodic]
  have hg_inv_per : Function.Periodic (fun θ ↦ 1 / polarAngVelPer G μ ρ s θ) (2 * Real.pi) :=
    fun θ ↦ by dsimp only; rw [hg_per θ]
  have hg_inv_cont : Continuous (fun θ ↦ 1 / polarAngVelPer G μ ρ s θ) :=
    continuous_const.div hg_s fun θ ↦ by linarith [hg_pos s hs θ]
  have hd : ∀ θ, HasDerivAt (polarTimeOfTheta G μ ρ s) (1 / polarAngVelPer G μ ρ s θ) θ :=
    fun θ ↦ intervalIntegral.integral_hasDerivAt_right (hg_inv_cont.intervalIntegrable 0 θ)
      (hg_inv_cont.stronglyMeasurableAtFilter _ _) hg_inv_cont.continuousAt
  obtain ⟨m, hm, hm_le⟩ := periodic_exists_pos_lower_bound Real.two_pi_pos hg_inv_per hg_inv_cont
    fun θ ↦ one_div_pos.mpr (by linarith [hg_pos s hs θ])
  have hms := strictMono_surjective_of_deriv_ge hm (by simp [polarTimeOfTheta]) hd hm_le
  exact ⟨hd, hms.1, hms.2, fun θ ↦ periodic_intervalIntegral_shift hg_inv_per hg_inv_cont θ⟩

private noncomputable def polarThetaOfTime {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {μ : ℝ → ℝ}
    {ρ : ℝ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ)} {ε : ℝ}
    (hspec : ∀ s ∈ Ioo (-ε) ε,
      StrictMono (polarTimeOfTheta G μ ρ s) ∧ Function.Surjective (polarTimeOfTheta G μ ρ s))
    (s t : ℝ) : ℝ :=
  if hs : s ∈ Ioo (-ε) ε then
    ((hspec s hs).1.orderIsoOfSurjective (polarTimeOfTheta G μ ρ s) (hspec s hs).2).symm t else 0

private lemma polarThetaOfTime_spec {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {μ : ℝ → ℝ}
    {ρ : ℝ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ)} {ε ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ polarAngVelPer G μ ρ p.1 p.2) (Ioo (-ε) ε ×ˢ univ))
    (hg_pos : ∀ s ∈ Ioo (-ε) ε, ∀ θ : ℝ, ω₀ / 2 < polarAngVelPer G μ ρ s θ)
    (hspec : ∀ s ∈ Ioo (-ε) ε,
      StrictMono (polarTimeOfTheta G μ ρ s) ∧ Function.Surjective (polarTimeOfTheta G μ ρ s))
    {s : ℝ} (hs : s ∈ Ioo (-ε) ε) :
    (∀ t, polarTimeOfTheta G μ ρ s (polarThetaOfTime hspec s t) = t) ∧
    (∀ θ, polarThetaOfTime hspec s (polarTimeOfTheta G μ ρ s θ) = θ) ∧
    (∀ t, polarThetaOfTime hspec s (t + polarTimeOfTheta G μ ρ s (2 * Real.pi)) =
      polarThetaOfTime hspec s t + 2 * Real.pi) ∧
    (∀ t, HasDerivAt (polarThetaOfTime hspec s)
      (polarAngVelPer G μ ρ s (polarThetaOfTime hspec s t)) t) := by
  have hsp := polarTimeOfTheta_spec hω₀ hg_cont hg_pos hs
  let iso := (hspec s hs).1.orderIsoOfSurjective (polarTimeOfTheta G μ ρ s) (hspec s hs).2
  have h_eq : polarThetaOfTime hspec s = fun t ↦ iso.symm t :=
    funext fun t ↦ by simp [polarThetaOfTime, hs, iso]
  have h1 : ∀ t, polarTimeOfTheta G μ ρ s (polarThetaOfTime hspec s t) = t :=
    fun t ↦ h_eq ▸ iso.apply_symm_apply t
  have h2 : ∀ θ, polarThetaOfTime hspec s (polarTimeOfTheta G μ ρ s θ) = θ :=
    fun θ ↦ h_eq ▸ iso.symm_apply_apply θ
  refine ⟨h1, h2, fun t ↦ ?_, fun t ↦ ?_⟩
  · have ha : polarTimeOfTheta G μ ρ s (polarThetaOfTime hspec s t + 2 * Real.pi) =
        t + polarTimeOfTheta G μ ρ s (2 * Real.pi) := by rw [hsp.2.2.2, h1 t]
    rw [← ha, h2]
  · simpa using HasDerivAt.of_local_left_inverse
      (show Continuous (polarThetaOfTime hspec s) from
        h_eq ▸ iso.toHomeomorph.continuous_symm).continuousAt
      (hsp.1 (polarThetaOfTime hspec s t))
      (one_div_pos.mpr (by linarith [hg_pos s hs (polarThetaOfTime hspec s t)])).ne'
      (Filter.Eventually.of_forall h1)

private lemma continuousOn_integral_inv {g tOf θOfT : ℝ → ℝ → ℝ} {ε ω₀ : ℝ}
    (hε : 0 < ε) (hω₀ : 0 < ω₀) (htOf : ∀ s θ, tOf s θ = ∫ ϑ in (0 : ℝ)..θ, 1 / g s ϑ)
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Ioo (-ε) ε ×ˢ univ))
    (hg_pos : ∀ s ∈ Ioo (-ε) ε, ∀ θ : ℝ, ω₀ / 2 < g s θ)
    (hmono : ∀ s ∈ Ioo (-ε) ε, StrictMono (tOf s))
    (hinv : ∀ s ∈ Ioo (-ε) ε, ∀ t, tOf s (θOfT s t) = t) :
    ContinuousOn (fun p : ℝ × ℝ ↦ θOfT p.1 p.2) (Ioo 0 ε ×ˢ univ) := by
  have hsub : Ioo 0 ε ⊆ Ioo (-ε) ε := Ioo_subset_Ioo_left (neg_lt_zero.mpr hε).le
  have ht_cont : ∀ θ, ContinuousOn (fun s ↦ tOf s θ) (Ioo 0 ε) := fun θ ↦ by
    have h_arg : Continuous (fun p : ℝ × ℝ ↦ (p.1, θ * p.2)) :=
      continuous_fst.prodMk (continuous_const.mul continuous_snd)
    have h_den : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 (θ * p.2)) (Ioo 0 ε ×ˢ Icc 0 1) :=
      hg_cont.comp h_arg.continuousOn fun _ hp ↦ ⟨hsub hp.1, mem_univ _⟩
    let hfun : ℝ → ℝ → ℝ := fun s v ↦ θ / g s (θ * v)
    have h_u : ContinuousOn (Function.uncurry hfun) (Ioo 0 ε ×ˢ Icc 0 1) :=
      (continuousOn_const (c := θ)).div h_den fun p hp ↦
        by linarith [hg_pos p.1 (hsub hp.1) (θ * p.2)]
    refine (continuousOn_unit_intervalIntegral h_u).congr fun s _ ↦ ?_
    rw [htOf s θ]
    by_cases hθ : θ = 0
    · subst hθ; simp [hfun]
    · have hmul := intervalIntegral.integral_comp_mul_left (fun w ↦ 1 / g s w) hθ (a := 0) (b := 1)
      have h1 : (∫ v in (0 : ℝ)..1, hfun s v) = θ * ∫ v in (0 : ℝ)..1, 1 / g s (θ * v) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [hfun]; ring
      simp only [mul_zero, mul_one, smul_eq_mul] at hmul
      dsimp only
      rw [h1, hmul, ← mul_assoc, mul_inv_cancel₀ hθ, one_mul]
  exact continuousOn_monotone_inv (σ := tOf) (ψ := θOfT) ht_cont
    (fun s hs ↦ hmono s (hsub hs)) fun s hs t ↦ hinv s (hsub hs) t

private lemma continuousOn_polarThetaOfTime {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {μ : ℝ → ℝ}
    {ρ : ℝ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ)} {ε ω₀ : ℝ} (hε : 0 < ε) (hω₀ : 0 < ω₀)
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ polarAngVelPer G μ ρ p.1 p.2) (Ioo (-ε) ε ×ˢ univ))
    (hg_pos : ∀ s ∈ Ioo (-ε) ε, ∀ θ : ℝ, ω₀ / 2 < polarAngVelPer G μ ρ s θ)
    (hspec : ∀ s ∈ Ioo (-ε) ε,
      StrictMono (polarTimeOfTheta G μ ρ s) ∧ Function.Surjective (polarTimeOfTheta G μ ρ s)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ polarThetaOfTime hspec p.1 p.2) (Ioo 0 ε ×ˢ univ) :=
  continuousOn_integral_inv hε hω₀ (fun _ _ ↦ rfl) hg_cont hg_pos (fun s hs ↦ (hspec s hs).1)
    fun _ hs t ↦ (polarThetaOfTime_spec hω₀ hg_cont hg_pos hspec hs).1 t

/-- Reconstruction of $C^k$ period curves $T(s)$ and continuous families of non-constant
periodic orbits $\gamma(s, t)$ from a $C^k$ family of polar log-radius curves
$\rho(s) \in C([0, 2\pi], \mathbb{R})$ solving the polar integral equation for `polarSlope G`
with `ρ s 0 = ρ s (2π) = 0`. -/
theorem exists_periodicSol_of_polarSlope {G : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    {Ω : Set (ℝ × (ℝ × ℝ))} {I₀ : Set ℝ} {δ ω₀ ε : ℝ} {k : ℕ∞}
    (hk : 1 ≤ k) (hI₀ : IsOpen I₀) (hδ : 0 < δ) (hω₀ : 0 < ω₀) (hε : 0 < ε)
    (hmaps : ∀ μ ∈ I₀, ∀ r ∈ Ioo (-δ) δ, ∀ θ : ℝ,
      (μ, (r * Real.cos θ, r * Real.sin θ)) ∈ Ω)
    (hΩ_sub : I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ ⊆ Ω)
    (hG : ContDiffOn ℝ (k + 1 : ℕ∞) G Ω)
    (hzero : ∀ μ ∈ I₀, G (μ, (0, 0)) = (0, 0))
    (hang_pos : ∀ μ ∈ I₀, ∀ r ∈ Ioo (-δ) δ, ∀ θ : ℝ, ω₀ / 2 < polarAngularVel G μ r θ)
    {μ : ℝ → ℝ} {ρ : ℝ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ)}
    (hμ_smooth : ContDiffOn ℝ k μ (Ioo (-ε) ε))
    (hμ_in : ∀ s ∈ Ioo (-ε) ε, μ s ∈ I₀)
    (h0_ang : ∀ θ : ℝ, polarAngularVel G (μ 0) 0 θ = ω₀)
    (hρ_smooth : ContDiffOn ℝ k ρ (Ioo (-ε) ε))
    (hρ_bdy : ∀ s ∈ Ioo (-ε) ε,
      ρ s ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩⟩ = 0 ∧
      ρ s ⟨2 * Real.pi, ⟨Real.two_pi_pos.le, le_rfl⟩⟩ = 0)
    (hρ_bd : ∀ s ∈ Ioo (-ε) ε, ∀ ϑ : Icc (0 : ℝ) (2 * Real.pi), |s * Real.exp (ρ s ϑ)| < δ)
    (hρ_int : ∀ s ∈ Ioo (-ε) ε, ∀ θ (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)),
      ρ s ⟨θ, hθ⟩ = ∫ ϑ in (0 : ℝ)..θ,
        polarSlope G (μ s)
          (s * Real.exp (ρ s (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ))) ϑ) :
    ∃ (T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
      ContDiffOn ℝ k T (Ioo (-ε) ε) ∧ T 0 = 2 * Real.pi / ω₀ ∧
      ContinuousOn (Function.uncurry γ) (Ioo 0 ε ×ˢ univ) ∧
      (∀ s ∈ Ioo 0 ε, ∀ t, ‖γ s t‖ ≤ s * Real.exp ‖ρ s‖) ∧
      (∀ s ∈ Ioo 0 ε,
        γ s 0 = (s, 0) ∧ (∀ t, (μ s, γ s t) ∈ Ω) ∧
        IsNonconstantPeriodicSol (fun y ↦ G (μ s, y)) {y | (μ s, y) ∈ Ω} (T s) (γ s)) := by
  classical
  let K := Icc (0 : ℝ) (2 * Real.pi)
  have hmaps0 : ∀ μ ∈ I₀, ∀ r ∈ Ioo (-δ) δ, ∀ θ : ℝ,
      (μ, (r * Real.cos θ, r * Real.sin θ)) ∈ I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ := fun μ hμ r hr θ ↦
    ⟨hμ, Metric.mem_ball.mpr (by
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt
        (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_cos_le_one θ)).trans_lt (abs_lt.mpr hr))
        (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_sin_le_one θ)).trans_lt (abs_lt.mpr hr)))⟩
  have hang_smooth := contDiffOn_polarAngularVel hI₀ hmaps0 (hG.mono hΩ_sub)
  have hslope_smooth := contDiffOn_polarSlope hI₀ hmaps0
    (fun μ hμ r hr θ ↦ by linarith [hang_pos μ hμ r hr θ]) (hG.mono hΩ_sub)
  have hrhoPer_cont := continuousOn_periodicWrap hρ_smooth.continuousOn
    (fun s hs ↦ (hρ_bdy s hs).1) (fun s hs ↦ (hρ_bdy s hs).2)
  have hrhoPer_bd : ∀ s ∈ Ioo (-ε) ε, ∀ θ : ℝ, |s * Real.exp (periodicWrap (ρ s) θ)| < δ :=
    fun s hs θ ↦ hρ_bd s hs ⟨θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi),
      ⟨Int.sub_floor_div_mul_nonneg θ Real.two_pi_pos,
        (Int.sub_floor_div_mul_lt θ Real.two_pi_pos).le⟩⟩
  have hg_pos : ∀ s ∈ Ioo (-ε) ε, ∀ θ : ℝ, ω₀ / 2 < polarAngVelPer G μ ρ s θ := fun s hs θ ↦
    hang_pos (μ s) (hμ_in s hs) (s * Real.exp (periodicWrap (ρ s) θ))
      (abs_lt.mp (hrhoPer_bd s hs θ)) θ
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ polarAngVelPer G μ ρ p.1 p.2)
      (Ioo (-ε) ε ×ˢ univ) := by
    have h_inner : ContinuousOn
        (fun p : ℝ × ℝ ↦ ((μ p.1, p.2), p.1 * Real.exp (periodicWrap (ρ p.1) p.2)))
        (Ioo (-ε) ε ×ˢ univ) :=
      ((hμ_smooth.continuousOn.comp' (continuousOn_fst (s := Ioo (-ε) ε ×ˢ univ))
        fun _ hp ↦ hp.1).prodMk continuousOn_snd).prodMk (continuousOn_fst.mul
        ((Real.continuous_exp.continuousOn (s := univ)).comp' hrhoPer_cont fun _ _ ↦ mem_univ _))
    exact (hang_smooth.continuousOn.comp' h_inner fun p hp ↦
      ⟨⟨hμ_in p.1 hp.1, mem_univ _⟩, abs_lt.mp (hrhoPer_bd p.1 hp.1 p.2)⟩).congr
      fun p _ ↦ polarAngVelPer_apply G μ ρ p.1 p.2
  let T : ℝ → ℝ := fun s ↦ polarTimeOfTheta G μ ρ s (2 * Real.pi)
  have hT_0 : T 0 = 2 * Real.pi / ω₀ := by
    have h_eq : ∀ ϑ, polarAngVelPer G μ ρ 0 ϑ = ω₀ := fun ϑ ↦ by
      dsimp [polarAngVelPer]; rw [zero_mul]; exact h0_ang ϑ
    simp [T, polarTimeOfTheta, h_eq, div_eq_mul_inv]
  have hT_smooth : ContDiffOn ℝ k T (Ioo (-ε) ε) :=
    periodCurve_contDiffOn hI₀ hω₀ hang_smooth hang_pos hμ_smooth hμ_in hρ_smooth hρ_bd
      (fun s hs ↦ (hρ_bdy s hs).1) (fun s hs ↦ (hρ_bdy s hs).2)
  have hspec : ∀ s ∈ Ioo (-ε) ε,
      StrictMono (polarTimeOfTheta G μ ρ s) ∧ Function.Surjective (polarTimeOfTheta G μ ρ s) :=
    fun s hs ↦ ⟨(polarTimeOfTheta_spec hω₀ hg_cont hg_pos hs).2.1,
      (polarTimeOfTheta_spec hω₀ hg_cont hg_pos hs).2.2.1⟩
  let γ : ℝ → ℝ → ℝ × ℝ := fun s t ↦
    let θ := polarThetaOfTime hspec s t
    (s * Real.exp (periodicWrap (ρ s) θ) * Real.cos θ,
     s * Real.exp (periodicWrap (ρ s) θ) * Real.sin θ)
  have htheta_cont := continuousOn_polarThetaOfTime hε hω₀ hg_cont hg_pos hspec
  have hγ_cont : ContinuousOn (Function.uncurry γ) (Ioo 0 ε ×ˢ univ) := by
    have hrad := continuousOn_fst.mul ((Real.continuous_exp.continuousOn (s := univ)).comp'
      (hrhoPer_cont.comp' ((continuousOn_fst (s := Ioo 0 ε ×ˢ univ)).prodMk htheta_cont)
        fun p hp ↦ ⟨Ioo_subset_Ioo_left (neg_lt_zero.mpr hε).le hp.1, mem_univ _⟩)
      fun _ _ ↦ mem_univ _)
    exact (hrad.mul ((Real.continuous_cos.continuousOn (s := univ)).comp' htheta_cont
      fun _ _ ↦ mem_univ _)).prodMk (hrad.mul ((Real.continuous_sin.continuousOn (s := univ)).comp'
        htheta_cont fun _ _ ↦ mem_univ _))
  have hγ_bd : ∀ s ∈ Ioo 0 ε, ∀ t, ‖γ s t‖ ≤ s * Real.exp ‖ρ s‖ := fun s hs t ↦ by
    have hρ_le := (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm (ρ s) ⟨_,
      ⟨Int.sub_floor_div_mul_nonneg (polarThetaOfTime hspec s t) Real.two_pi_pos,
        (Int.sub_floor_div_mul_lt (polarThetaOfTime hspec s t) Real.two_pi_pos).le⟩⟩)
    have hrad_le : |s * Real.exp (periodicWrap (ρ s) (polarThetaOfTime hspec s t))| ≤
        s * Real.exp ‖ρ s‖ := by
      rw [abs_mul, abs_of_pos hs.1, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hρ_le) hs.1.le
    dsimp only [γ]; rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le
      (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_cos_le_one _)).trans hrad_le)
      (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_sin_le_one _)).trans hrad_le)
  have hG1 : ContDiffOn ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦
      G (q.1.1, (q.2 * Real.cos q.1.2, q.2 * Real.sin q.1.2))) ((I₀ ×ˢ univ) ×ˢ Ioo (-δ) δ) :=
    (hG.of_le (WithTop.coe_le_coe.mpr (hk.trans le_self_add))).comp
      ((contDiff_fst.fst).prodMk ((contDiff_snd.mul (contDiff_fst.snd).cos).prodMk
        (contDiff_snd.mul (contDiff_fst.snd).sin))).contDiffOn
      fun q hq ↦ hmaps q.1.1 hq.1.1 q.2 hq.2 q.1.2
  refine ⟨T, γ, hT_smooth, hT_0, hγ_cont, hγ_bd, fun s hs ↦ ?_⟩
  have hs' : s ∈ Ioo (-ε) ε := Ioo_subset_Ioo_left (neg_lt_zero.mpr hε).le hs
  have hinv := polarThetaOfTime_spec hω₀ hg_cont hg_pos hspec hs'
  have hθ0 : polarThetaOfTime hspec s 0 = 0 := by simpa [polarTimeOfTheta] using hinv.2.1 0
  have hγ0 : γ s 0 = (s, 0) := by
    dsimp [γ]
    rw [hθ0, periodicWrap_icc (ρ s) (hρ_bdy s hs').1 (hρ_bdy s hs').2
      ⟨le_rfl, Real.two_pi_pos.le⟩, (hρ_bdy s hs').1, Real.exp_zero, mul_one,
      Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  have hmem_t : ∀ t, (μ s, γ s t) ∈ Ω := fun t ↦
    hmaps (μ s) (hμ_in s hs') (s * Real.exp (periodicWrap (ρ s) (polarThetaOfTime hspec s t)))
      (abs_lt.mp (hrhoPer_bd s hs' (polarThetaOfTime hspec s t))) (polarThetaOfTime hspec s t)
  have hT_pos : 0 < T s := by simpa [T, polarTimeOfTheta] using (hspec s hs').1 Real.two_pi_pos
  have hper : Function.Periodic (γ s) (T s) := fun t ↦ by
    dsimp [γ, T]
    rw [hinv.2.2.1 t, periodicWrap_periodic (ρ s) (polarThetaOfTime hspec s t),
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hode : ∀ t, HasDerivAt (γ s) (G (μ s, γ s t)) t := fun t ↦ by
    let θt := polarThetaOfTime hspec s t
    let rt := s * Real.exp (periodicWrap (ρ s) θt)
    have hdθ : HasDerivAt (polarThetaOfTime hspec s) (polarAngVelPer G μ ρ s θt) t := hinv.2.2.2 t
    have hdrho : HasDerivAt (fun u ↦ periodicWrap (ρ s) (polarThetaOfTime hspec s u))
        (polarSlope G (μ s) rt θt * polarAngVelPer G μ ρ s θt) t := by
      simpa [Function.comp_def] using (hasDerivAt_periodicWrap (hμ_in s hs')
        hslope_smooth.continuousOn (hρ_bdy s hs').1 (hρ_bdy s hs').2
        (hρ_bd s hs') (hρ_int s hs') θt).comp t hdθ
    have hdr : HasDerivAt (fun u ↦ s * Real.exp (periodicWrap (ρ s) (polarThetaOfTime hspec s u)))
        (rt * (polarSlope G (μ s) rt θt * polarAngVelPer G μ ρ s θt)) t := by
      simpa [Function.comp_def, rt, mul_assoc] using
        ((Real.hasDerivAt_exp (periodicWrap (ρ s) θt)).comp t hdrho).const_mul s
    have hdx := hdr.mul ((Real.hasDerivAt_cos θt).comp t hdθ)
    have hdy := hdr.mul ((Real.hasDerivAt_sin θt).comp t hdθ)
    have h_ang_ne : polarAngularVel G (μ s) rt θt ≠ 0 := by
      have h := hg_pos s hs' θt; rw [polarAngVelPer_apply] at h; linarith
    have h_div_eq : polarSlope G (μ s) rt θt * polarAngVelPer G μ ρ s θt =
        polarRadialVel G (μ s) rt θt := by
      rw [polarAngVelPer_apply, polarSlope_apply, div_mul_cancel₀ _ h_ang_ne]
    let R : (ℝ × ℝ) × ℝ → ℝ × ℝ :=
      fun q ↦ G (q.1.1, (q.2 * Real.cos q.1.2, q.2 * Real.sin q.1.2))
    have hR0 : ∀ p ∈ (I₀ ×ˢ univ : Set (ℝ × ℝ)), R (p, 0) = (0, 0) := fun p hp ↦ by
      simp only [R, zero_mul]; exact hzero p.1 hp.1
    have hG_sm : (rt * (polarDividedField G (μ s) rt θt).1,
        rt * (polarDividedField G (μ s) rt θt).2) = G (μ s, γ s t) := by
      have hsm := PaperLib.Dynamics.smul_hadamardDividedSlope_eq (R := R)
        (hI₀.prod isOpen_univ) hδ hG1 hR0 (p := (μ s, θt))
        ⟨hμ_in s hs', mem_univ θt⟩ (abs_lt.mp (hrhoPer_bd s hs' θt))
      simpa [polarDividedField, γ, rt, θt, R, Prod.ext_iff, Prod.fst_smul, Prod.snd_smul,
        smul_eq_mul] using hsm
    have hrot := polar_rot_mul (θ := θt)
      (a := (polarDividedField G (μ s) rt θt).1) (b := (polarDividedField G (μ s) rt θt).2)
    have h_rhs :
        (rt * (polarSlope G (μ s) rt θt * polarAngVelPer G μ ρ s θt) * Real.cos θt +
            rt * (-Real.sin θt * polarAngVelPer G μ ρ s θt),
          rt * (polarSlope G (μ s) rt θt * polarAngVelPer G μ ρ s θt) * Real.sin θt +
            rt * (Real.cos θt * polarAngVelPer G μ ρ s θt)) = G (μ s, γ s t) := by
      rw [h_div_eq, ← hG_sm]
      have hrot1 := congrArg Prod.fst hrot
      have hrot2 := congrArg Prod.snd hrot
      rw [polarRadialVel_apply, polarAngVelPer_apply, polarAngularVel_apply]
      dsimp only at hrot1 hrot2
      ext <;> dsimp <;> [linear_combination rt * hrot1; linear_combination rt * hrot2]
    exact h_rhs ▸ hdx.prodMk hdy
  refine ⟨hγ0, hmem_t, hT_pos, hper, hmem_t, hode, ⟨0, polarTimeOfTheta G μ ρ s Real.pi,
    fun heq ↦ ?_⟩⟩
  have h1 : (γ s 0).1 = s := by rw [hγ0]
  have h2 : (γ s (polarTimeOfTheta G μ ρ s Real.pi)).1 =
      -s * Real.exp (periodicWrap (ρ s) Real.pi) := by
    dsimp [γ]; rw [hinv.2.1 Real.pi, Real.cos_pi]; ring
  linarith [h1.symm.trans ((congrArg Prod.fst heq).trans h2),
    mul_pos hs.1 (by positivity : 0 < 1 + Real.exp (periodicWrap (ρ s) Real.pi))]

end Bifurcation
