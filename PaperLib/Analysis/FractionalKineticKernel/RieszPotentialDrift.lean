module

public import PaperLib.Analysis.FractionalKineticKernel.HomogeneousHolder
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Riesz Potential Gradient Identity and $L^{\infty}$ Fractional Drift Estimates

This module defines the Euclidean Riesz potential $\Lambda^{-\beta}$, the directional and
full singular-integral fractional drift operators $\nabla \Lambda^{-\beta}$ ($\beta \in (0, 1)$,
order $1 - \beta \in (0, 1)$) on finite-dimensional real inner product spaces $V$ and product
phase spaces $X \times V$, and establishes their $C_c^1(V)$ integration-by-parts gradient identity
together with $L^{\infty}$ interpolation estimates:

1. **Normalization constants and operators**:
   `rieszPotentialConst`, `fracDriftConst`, `fracDriftIntegrand`, `rieszPotentialReal`,
   `directionalFracDrift`, `singularFracDrift`, and `singularFracDriftSnd`, together with scaling,
   translation, and inner-product duality lemmas
   (`inner_singularFracDrift_eq_directionalFracDrift`).
2. **Annulus tail integrability and $L^{\infty}$ interpolation bounds**:
   `integrable_and_norm_fracDriftIntegrand_le`, symmetric homogeneous Hölder interpolation
   `norm_singularFracDrift_le_symm_holder`, and $L^{\infty}$--$\dot{C}^{\gamma}$
   interpolation `norm_singularFracDrift_le_supNorm_holder`.
3. **Integration by parts on $C_c^1(V)$**:
   `hasGradientAt_rieszPotentialReal` and `gradient_rieszPotentialReal_eq_singularFracDrift`,
   identifying $\nabla (\Lambda^{-\beta} u) = \mathrm{singularFracDrift}(\beta, u)$ via
   orthonormal coordinate slicing and improper one-dimensional integration by parts.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace FractionalKineticKernel

/-! ### 1. Normalization Constants and Singular-Integral Fractional Drift Operators -/

section FractionalDriftDefs

/-- Classical normalization constant $\gamma_{d,\beta}$ of the Euclidean Riesz potential. -/
def rieszPotentialConst (d : ℕ) (β : ℝ) : ℝ :=
  Real.Gamma (((d : ℝ) - β) / 2) / ((2 : ℝ) ^ β * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (β / 2))

theorem rieszPotentialConst_def (d : ℕ) (β : ℝ) :
    rieszPotentialConst d β = Real.Gamma (((d : ℝ) - β) / 2) /
      ((2 : ℝ) ^ β * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (β / 2)) := by rfl

theorem rieszPotentialConst_pos {d : ℕ} {β : ℝ} (hβ₀ : 0 < β) (hβd : β < d) :
    0 < rieszPotentialConst d β :=
  div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.Gamma_pos_of_pos (half_pos hβ₀)))

/-- Normalization constant $c^{\mathrm{drift}}_{d,\beta} = (d - \beta) \gamma_{d,\beta}$ of the
singular-integral fractional drift operator $\nabla \Lambda^{-\beta}$. -/
def fracDriftConst (d : ℕ) (β : ℝ) : ℝ :=
  ((d : ℝ) - β) * Real.Gamma (((d : ℝ) - β) / 2) /
    ((2 : ℝ) ^ β * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (β / 2))

theorem fracDriftConst_def (d : ℕ) (β : ℝ) :
    fracDriftConst d β = ((d : ℝ) - β) * Real.Gamma (((d : ℝ) - β) / 2) /
      ((2 : ℝ) ^ β * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (β / 2)) := by rfl

theorem fracDriftConst_eq_mul_rieszPotentialConst (d : ℕ) (β : ℝ) :
    fracDriftConst d β = ((d : ℝ) - β) * rieszPotentialConst d β := by
  rw [fracDriftConst_def, rieszPotentialConst_def, mul_div_assoc]

/-- Gamma-recurrence representation $c^{\mathrm{drift}}_{d,\beta} = \frac{2^{1-\beta}
\Gamma((d + 2 - \beta) / 2)}{\pi^{d / 2} \Gamma(\beta / 2)}$ for $\beta \neq d$. -/
theorem fracDriftConst_eq_gamma_succ {d : ℕ} {β : ℝ} (hβd : β ≠ d) :
    fracDriftConst d β =
      (2 : ℝ) ^ (1 - β) * Real.Gamma (((d : ℝ) + 2 - β) / 2) /
        (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (β / 2)) := by
  have hs : ((d : ℝ) - β) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hβd.symm) two_ne_zero
  have hrec : ((d : ℝ) - β) * Real.Gamma (((d : ℝ) - β) / 2) =
      2 * Real.Gamma (((d : ℝ) + 2 - β) / 2) := by
    have h1 := Real.Gamma_add_one hs
    rw [show ((d : ℝ) - β) / 2 + 1 = ((d : ℝ) + 2 - β) / 2 by ring] at h1; linarith
  have h2_eq : (2 : ℝ) / (2 : ℝ) ^ β = (2 : ℝ) ^ (1 - β) := by
    nth_rw 1 [← Real.rpow_one (2 : ℝ)]; exact (Real.rpow_sub two_pos 1 β).symm
  rw [fracDriftConst_def, hrec]
  calc 2 * Real.Gamma (((d : ℝ) + 2 - β) / 2) /
        ((2 : ℝ) ^ β * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (β / 2))
      = ((2 : ℝ) / (2 : ℝ) ^ β) * Real.Gamma (((d : ℝ) + 2 - β) / 2) /
          (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (β / 2)) := by
        rw [div_mul_eq_mul_div, div_div]; ring_nf
    _ = _ := by rw [h2_eq]

theorem fracDriftConst_pos {d : ℕ} {β : ℝ} (hd : 1 ≤ d) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    0 < fracDriftConst d β := by
  have hdR : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  rw [fracDriftConst_eq_mul_rieszPotentialConst]
  exact mul_pos (by linarith) (rieszPotentialConst_pos hβ₀ (by linarith))

end FractionalDriftDefs

section FractionalDriftAlgebraic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Pointwise integrand of `singularFracDrift β u v` (without the outer constant). -/
def fracDriftIntegrand (β : ℝ) (u : V → ℝ) (v a : V) : V :=
  ((u v - u (v - a)) / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • a

theorem fracDriftIntegrand_def (β : ℝ) (u : V → ℝ) (v a : V) :
    fracDriftIntegrand β u v a =
      ((u v - u (v - a)) / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • a := by rfl

end FractionalDriftAlgebraic

section FractionalDriftAnalysis
variable {X V E : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Real-valued Riesz potential $(\Lambda^{-\beta} u)(v) = \gamma_{d,\beta} \int_V u(v - z)
\|z\|^{\beta - d}\, dz$ on $V$. -/
def rieszPotentialReal (β : ℝ) (u : V → ℝ) (v : V) : ℝ :=
  rieszPotentialConst (finrank ℝ V) β * ∫ z : V, u (v - z) * ‖z‖ ^ (β - (finrank ℝ V : ℝ))

theorem rieszPotentialReal_def (β : ℝ) (u : V → ℝ) :
    rieszPotentialReal β u = fun v ↦ rieszPotentialConst (finrank ℝ V) β *
      ∫ z : V, u (v - z) * ‖z‖ ^ (β - (finrank ℝ V : ℝ)) := by rfl

@[simp, grind =] theorem rieszPotentialReal_apply (β : ℝ) (u : V → ℝ) (v : V) :
    rieszPotentialReal β u v = rieszPotentialConst (finrank ℝ V) β *
      ∫ z : V, u (v - z) * ‖z‖ ^ (β - (finrank ℝ V : ℝ)) := by rfl

/-- Directional singular-integral fractional drift operator along $e \in V$. -/
def directionalFracDrift [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (e : V) (u : V → E) (v : V) : E :=
  fracDriftConst (finrank ℝ V) β •
    ∫ a : V, (⟪a, e⟫ / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • (u v - u (v - a))

theorem directionalFracDrift_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (e : V) (u : V → E) :
    directionalFracDrift β e u = fun v ↦ fracDriftConst (finrank ℝ V) β •
      ∫ a : V, (⟪a, e⟫ / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • (u v - u (v - a)) := by rfl

@[simp, grind =] theorem directionalFracDrift_apply [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (e : V) (u : V → E) (v : V) :
    directionalFracDrift β e u v = fracDriftConst (finrank ℝ V) β •
      ∫ a : V, (⟪a, e⟫ / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • (u v - u (v - a)) := by rfl

/-- Singular-integral fractional drift operator $(\nabla \Lambda^{-\beta} u)(v)$ for
$\beta \in (0, 1)$. -/
def singularFracDrift (β : ℝ) (u : V → ℝ) (v : V) : V :=
  fracDriftConst (finrank ℝ V) β •
    ∫ a : V, ((u v - u (v - a)) / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • a

theorem singularFracDrift_def (β : ℝ) (u : V → ℝ) :
    singularFracDrift β u = fun v ↦ fracDriftConst (finrank ℝ V) β •
      ∫ a : V, ((u v - u (v - a)) / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • a := by rfl

@[simp, grind =] theorem singularFracDrift_apply (β : ℝ) (u : V → ℝ) (v : V) :
    singularFracDrift β u v = fracDriftConst (finrank ℝ V) β •
      ∫ a : V, ((u v - u (v - a)) / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • a := by rfl

theorem singularFracDrift_const (β c : ℝ) (v : V) :
    singularFracDrift β (fun _ : V ↦ c) v = 0 := by simp [singularFracDrift]

@[grind =] theorem singularFracDrift_zero (β : ℝ) (v : V) :
    singularFracDrift β (0 : V → ℝ) v = 0 := by simp [singularFracDrift]

theorem singularFracDrift_smul (β c : ℝ) (u : V → ℝ) (v : V) :
    singularFracDrift β (c • u) v = c • singularFracDrift β u v := by
  simp only [singularFracDrift, Pi.smul_apply, smul_eq_mul]
  have heq : (fun a : V ↦ ((c * u v - c * u (v - a)) / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • a) =
      fun a : V ↦ c • (((u v - u (v - a)) / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • a) := by
    ext a; rw [smul_smul, ← mul_sub, mul_div_assoc]
  rw [heq, integral_smul, smul_comm]

theorem singularFracDrift_translate (β : ℝ) (h : V) (u : V → ℝ) (v : V) :
    singularFracDrift β (fun w ↦ u (w - h)) v = singularFracDrift β u (v - h) := by
  simp only [singularFracDrift, sub_right_comm]

/-- Velocity-slice singular-integral fractional drift operator on phase space $X \times V$. -/
def singularFracDriftSnd (β : ℝ) (f : X × V → ℝ) (p : X × V) : V :=
  singularFracDrift β (fun w ↦ f (p.1, w)) p.2

theorem singularFracDriftSnd_def (β : ℝ) (f : X × V → ℝ) :
    singularFracDriftSnd β f = fun p ↦ singularFracDrift β (fun w ↦ f (p.1, w)) p.2 := by rfl

@[simp, grind =] theorem singularFracDriftSnd_apply (β : ℝ) (f : X × V → ℝ) (p : X × V) :
    singularFracDriftSnd β f p = singularFracDrift β (fun w ↦ f (p.1, w)) p.2 := by rfl

/-- Inner-product duality between `singularFracDrift` and `directionalFracDrift`. -/
theorem inner_singularFracDrift_eq_directionalFracDrift {β : ℝ} {u : V → ℝ} {v : V} (e : V)
    (hint : Integrable (fracDriftIntegrand β u v) volume) :
    ⟪singularFracDrift β u v, e⟫ = directionalFracDrift β e u v := by
  rw [singularFracDrift_apply, directionalFracDrift_apply, real_inner_smul_left, smul_eq_mul]
  congr 1
  have hcomm := (innerSL ℝ e).integral_comp_comm hint
  refine (real_inner_comm e _).trans (hcomm.symm.trans (integral_congr_ae
    (Filter.Eventually.of_forall fun a ↦ ?_)))
  simp only [fracDriftIntegrand, innerSL_apply_apply, real_inner_smul_right, real_inner_comm e a,
    smul_eq_mul]; ring

/-! ### 2. Exterior Power-Law Integrability and $L^{\infty}$ Interpolation Estimates -/

private theorem compl_ball_ae_eq_compl_closedBall [Nontrivial V] (R : ℝ) :
    ((ball (0 : V) R)ᶜ : Set V) =ᵐ[volume] (closedBall (0 : V) R)ᶜ := by
  have hsub : {x : V | ¬(x ∈ (ball (0 : V) R)ᶜ ↔ x ∈ (closedBall (0 : V) R)ᶜ)} ⊆
      sphere (0 : V) R := fun x hx ↦ by
    simp only [mem_compl_iff, mem_ball, dist_zero_right, mem_closedBall, not_lt, not_le,
      mem_ofPred_eq] at hx
    rw [mem_sphere_iff_norm, sub_zero]; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hx ⟨fun h ↦ absurd hlt (not_lt.mpr h), fun h ↦ absurd (lt_trans h hlt) (lt_irrefl _)⟩
    · exact hx ⟨fun _ ↦ hgt, fun _ ↦ hgt.le⟩
  exact eventuallyEqSet_iff.mpr (ae_iff.mpr
    (measure_mono_null hsub (Measure.addHaar_sphere volume 0 R)))

/-- Exterior integrability of $\|a\|^s$ on $(B(0, R))^c$ for $s < -d$ in a nontrivial
finite-dimensional inner product space. -/
theorem integrableOn_norm_rpow_compl_ball [Nontrivial V] {s R : ℝ}
    (hR : 0 < R) (hs : s < -(finrank ℝ V : ℝ)) :
    IntegrableOn (fun a : V ↦ ‖a‖ ^ s) (ball (0 : V) R)ᶜ volume :=
  ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR).mpr hs).congr_set_ae
    (compl_ball_ae_eq_compl_closedBall R)

/-- Exact exterior radial integral $\int_{\|a\| \ge R} \|a\|^s\, da$ for $s < -d$. -/
theorem integral_norm_rpow_compl_ball [Nontrivial V] {s R : ℝ}
    (hR : 0 < R) (hs : s < -(finrank ℝ V : ℝ)) :
    ∫ a in (ball (0 : V) R)ᶜ, ‖a‖ ^ s =
      (finrank ℝ V : ℝ) * (volume : Measure V).real (ball (0 : V) 1) *
        (R ^ ((finrank ℝ V : ℝ) + s) / (-s - (finrank ℝ V : ℝ))) := by
  have hd_pos : 1 ≤ finrank ℝ V := Module.finrank_pos
  set g : V → ℝ := ((ball (0 : V) R)ᶜ).indicator (fun a ↦ ‖a‖ ^ s)
  have hg_int : Integrable g volume :=
    IntegrableOn.integrable_indicator (integrableOn_norm_rpow_compl_ball hR hs)
      measurableSet_ball.compl
  rw [← integral_indicator measurableSet_ball.compl]
  change ∫ a, g a = _
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere g hg_int]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      r ^ (finrank ℝ V - 1) •
        ∫ u : sphere (0 : V) 1, g (r • (u : V)) ∂(volume : Measure V).toSphere =
        ((volume : Measure V).toSphere.real univ) *
          (Ici R).indicator (fun t : ℝ ↦ t ^ ((finrank ℝ V : ℝ) - 1 + s)) r := by
    intro r hr; have hr_pos : 0 < r := hr
    have hg_eval : ∀ u : sphere (0 : V) 1,
        g (r • (u : V)) = (Ici R).indicator (fun t ↦ t ^ s) r := fun u ↦ by
      have hnorm : ‖r • (u : V)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere u, mul_one]
      by_cases hRr : R ≤ r
      · simp [g, show r • (u : V) ∈ (ball (0 : V) R)ᶜ by simp [hnorm, hRr], hRr, hnorm]
      · simp [g, show r • (u : V) ∉ (ball (0 : V) R)ᶜ by simp [hnorm, not_le.mp hRr], hRr]
    simp_rw [hg_eval, integral_const, smul_eq_mul]
    by_cases hRr : R ≤ r
    · simp only [mem_Ici, hRr, indicator_of_mem]
      have hpow : (r ^ (finrank ℝ V - 1) : ℝ) * r ^ s = r ^ ((finrank ℝ V : ℝ) - 1 + s) := by
        rw [← Real.rpow_natCast r (finrank ℝ V - 1), ← Real.rpow_add hr_pos]
        congr 1; rw [Nat.cast_sub hd_pos, Nat.cast_one]
      rw [← hpow]; ring
    · simp [mem_Ici, hRr]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
    Measure.toSphere_real_apply_univ]
  congr 1
  have hind_eq : ∫ r in Ioi (0 : ℝ),
      (Ici R).indicator (fun t : ℝ ↦ t ^ ((finrank ℝ V : ℝ) - 1 + s)) r =
      ∫ r in Ioi R, r ^ ((finrank ℝ V : ℝ) - 1 + s) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton R)] with r hr
    simp only [mem_compl_iff, mem_singleton_iff] at hr
    by_cases h1 : R < r
    · simp [h1, h1.le, hR.trans h1]
    · have hle : r < R := lt_of_le_of_ne (not_lt.mp h1) hr
      by_cases h2 : 0 < r <;> simp [h1, not_le.mpr hle, h2]
  rw [hind_eq, integral_Ioi_rpow_of_lt (by linarith) hR,
    show (finrank ℝ V : ℝ) - 1 + s + 1 = (finrank ℝ V : ℝ) + s by ring]
  field_simp [show (finrank ℝ V : ℝ) + s ≠ 0 by linarith,
    show -s - (finrank ℝ V : ℝ) ≠ 0 by linarith]; ring

/-- Annulus splitting integrability and norm bound for `fracDriftIntegrand` and
`singularFracDrift` at scale $R > 0$. -/
theorem integrable_and_norm_fracDriftIntegrand_le [Nontrivial V]
    {β μ₁ μ₂ M₁ M₂ R : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hμ₁ : μ₁ < 1 - β) (hμ₂ : 1 - β < μ₂) (hR : 0 < R)
    {u : V → ℝ} (hu : Continuous u) (v : V)
    (hin : ∀ a ∈ ball (0 : V) R, a ≠ 0 → |u v - u (v - a)| ≤ M₂ * ‖a‖ ^ μ₂)
    (hout : ∀ a ∈ (ball (0 : V) R)ᶜ, |u v - u (v - a)| ≤ M₁ * ‖a‖ ^ μ₁) :
    Integrable (fracDriftIntegrand β u v) volume ∧
      ‖singularFracDrift β u v‖ ≤
        fracDriftConst (finrank ℝ V) β *
          ((finrank ℝ V : ℝ) * (volume : Measure V).real (ball (0 : V) 1)) *
          (M₂ * R ^ (μ₂ - (1 - β)) / (μ₂ - (1 - β)) +
            M₁ * R ^ (μ₁ - (1 - β)) / ((1 - β) - μ₁)) := by
  set d : ℝ := (finrank ℝ V : ℝ)
  set G_in : V → ℝ := (ball (0 : V) R).indicator (fun a ↦ M₂ * ‖a‖ ^ (μ₂ - (1 - β) - d))
  set G_out : V → ℝ := ((ball (0 : V) R)ᶜ).indicator (fun a ↦ M₁ * ‖a‖ ^ (μ₁ - (1 - β) - d))
  have hGin_on : IntegrableOn (fun a : V ↦ M₂ * ‖a‖ ^ (μ₂ - (1 - β) - d)) (ball (0 : V) R)
      volume := (TauCeti.integrableOn_norm_rpow_ball (E := V) (mu := volume) (R := R)
        (by dsimp [d]; linarith)).const_mul M₂
  have hGout_on : IntegrableOn (fun a : V ↦ M₁ * ‖a‖ ^ (μ₁ - (1 - β) - d)) (ball (0 : V) R)ᶜ
      volume := (integrableOn_norm_rpow_compl_ball hR (by dsimp [d]; linarith)).const_mul M₁
  have hGin : Integrable G_in volume := hGin_on.integrable_indicator measurableSet_ball
  have hGout : Integrable G_out volume := hGout_on.integrable_indicator measurableSet_ball.compl
  have hG : Integrable (fun a ↦ G_in a + G_out a) volume := hGin.add hGout
  have hmeas : AEStronglyMeasurable (fracDriftIntegrand β u v) volume :=
    ((continuous_const.sub (hu.comp (continuous_const.sub continuous_id))).measurable.div
      (continuous_norm.measurable.pow_const _)).aestronglyMeasurable.smul
        continuous_id.aestronglyMeasurable
  have hdom : ∀ᵐ a : V ∂volume, ‖fracDriftIntegrand β u v a‖ ≤ G_in a + G_out a := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : V))] with a ha
    simp only [mem_compl_iff, mem_singleton_iff] at ha
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hnorm : ‖fracDriftIntegrand β u v a‖ = |u v - u (v - a)| * ‖a‖ ^ (-(d + 1 - β)) := by
      rw [fracDriftIntegrand, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos ha_pos _), div_mul_eq_mul_div, mul_div_assoc]
      congr 1; nth_rw 1 [← Real.rpow_one ‖a‖]; rw [← Real.rpow_sub ha_pos]; congr 1; ring
    rw [hnorm]
    by_cases hmem : a ∈ ball (0 : V) R
    · simp only [G_in, G_out, indicator_of_mem hmem,
        indicator_of_notMem (show a ∉ (ball (0 : V) R)ᶜ from fun h ↦ h hmem), add_zero]
      exact (mul_le_mul_of_nonneg_right (hin a hmem ha) (by positivity)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add ha_pos]; congr 2; ring)
    · simp only [G_in, G_out, indicator_of_notMem hmem,
        indicator_of_mem (show a ∈ (ball (0 : V) R)ᶜ from hmem), zero_add]
      exact (mul_le_mul_of_nonneg_right (hout a hmem) (by positivity)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add ha_pos]; congr 2; ring)
  refine ⟨hG.mono' hmeas hdom, ?_⟩
  have hc_pos : 0 < fracDriftConst (finrank ℝ V) β :=
    fracDriftConst_pos Module.finrank_pos hβ₀ hβ₁
  rw [singularFracDrift_apply, norm_smul, Real.norm_of_nonneg hc_pos.le]
  have hG_eval : ∫ a : V, (G_in a + G_out a) =
      (d * (volume : Measure V).real (ball (0 : V) 1)) *
        (M₂ * R ^ (μ₂ - (1 - β)) / (μ₂ - (1 - β)) +
          M₁ * R ^ (μ₁ - (1 - β)) / ((1 - β) - μ₁)) := by
    rw [integral_add hGin hGout, integral_indicator measurableSet_ball,
      integral_indicator measurableSet_ball.compl, integral_const_mul, integral_const_mul,
      TauCeti.integral_norm_rpow_ball (by dsimp [d]; linarith) hR.le,
      integral_norm_rpow_compl_ball hR (by dsimp [d]; linarith),
      show d + (μ₂ - (1 - β) - d) = μ₂ - (1 - β) by ring,
      show d + (μ₁ - (1 - β) - d) = μ₁ - (1 - β) by ring,
      show -(μ₁ - (1 - β) - d) - d = (1 - β) - μ₁ by ring]; ring
  exact (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hG hdom) hc_pos.le).trans_eq
    (by rw [hG_eval]; ring)

private theorem integrable_zero_of_diff_eq_zero {β : ℝ} {u : V → ℝ} {v : V}
    (h : ∀ a : V, u v - u (v - a) = 0) :
    Integrable (fracDriftIntegrand β u v) volume ∧ singularFracDrift β u v = 0 := by
  have hzero : fracDriftIntegrand β u v = 0 := by ext a; simp [fracDriftIntegrand, h a]
  have hint0 : (∫ a : V, ((u v - u (v - a)) / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • a) = 0 := by
    have hz : (fun a : V ↦
        ((u v - u (v - a)) / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • a) = fun _ ↦ 0 := hzero
    rw [hz, integral_zero]
  exact ⟨by rw [hzero]; exact integrable_zero _ _ _,
    by rw [singularFracDrift_apply, hint0, smul_zero]⟩

/-- **Symmetric two-sided homogeneous Hölder $L^{\infty}$ interpolation inequality.** -/
theorem norm_singularFracDrift_le_symm_holder [Nontrivial V] {β ε : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1 - β) (_hε₂ : ε < β)
    {u : V → ℝ} (hu₁ : eHomHolderSeminorm (1 - β - ε) u < ⊤)
    (hu₂ : eHomHolderSeminorm (1 - β + ε) u < ⊤) (v : V) :
    Integrable (fracDriftIntegrand β u v) volume ∧
      ‖singularFracDrift β u v‖ ≤
        (2 * fracDriftConst (finrank ℝ V) β *
          ((finrank ℝ V : ℝ) * (volume : Measure V).real (ball (0 : V) 1)) / ε) *
          homHolderSeminorm (1 - β - ε) u ^ ((1 : ℝ) / 2) *
          homHolderSeminorm (1 - β + ε) u ^ ((1 : ℝ) / 2) := by
  have hμ₁_pos : 0 < 1 - β - ε := by linarith
  have hμ₂_pos : 0 < 1 - β + ε := by linarith
  have hu_cont : Continuous u := continuous_of_eHomHolderSeminorm_lt_top hμ₁_pos hu₁
  set C₁ : ℝ := homHolderSeminorm (1 - β - ε) u
  set C₂ : ℝ := homHolderSeminorm (1 - β + ε) u
  have hC₁ : 0 ≤ C₁ := homHolderSeminorm_nonneg _ _
  have hC₂ : 0 ≤ C₂ := homHolderSeminorm_nonneg _ _
  rcases hC₁.eq_or_lt with hC₁0 | hC₁_pos
  · obtain ⟨hi, h0⟩ := integrable_zero_of_diff_eq_zero (β := β) (u := u) (v := v) fun a ↦
      norm_le_zero_iff.mp (by
        have h1 := norm_transDiff_le_homHolderSeminorm_mul_of_pos hμ₁_pos hu₁ v a
        change ‖u v - u (v - a)‖ ≤ C₁ * ‖a‖ ^ (1 - β - ε) at h1
        rw [← hC₁0, zero_mul] at h1; exact h1)
    refine ⟨hi, ?_⟩
    rw [h0, norm_zero, ← hC₁0, Real.zero_rpow (by norm_num)]; norm_num
  rcases hC₂.eq_or_lt with hC₂0 | hC₂_pos
  · obtain ⟨hi, h0⟩ := integrable_zero_of_diff_eq_zero (β := β) (u := u) (v := v) fun a ↦
      norm_le_zero_iff.mp (by
        have h1 := norm_transDiff_le_homHolderSeminorm_mul_of_pos hμ₂_pos hu₂ v a
        change ‖u v - u (v - a)‖ ≤ C₂ * ‖a‖ ^ (1 - β + ε) at h1
        rw [← hC₂0, zero_mul] at h1; exact h1)
    refine ⟨hi, ?_⟩
    rw [h0, norm_zero, ← hC₂0, Real.zero_rpow (by norm_num)]; norm_num
  set R : ℝ := (C₁ / C₂) ^ (1 / (2 * ε))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hC₁_pos hC₂_pos) _
  obtain ⟨hint, hbnd⟩ := integrable_and_norm_fracDriftIntegrand_le hβ₀ hβ₁
    (μ₁ := 1 - β - ε) (μ₂ := 1 - β + ε) (M₁ := C₁) (M₂ := C₂) (R := R)
    (by linarith) (by linarith) hR_pos hu_cont v
    (fun a _ ha ↦ by
      simpa [Real.norm_eq_abs, C₂] using norm_transDiff_le_homHolderSeminorm_mul hu₂ v ha)
    (fun a _ ↦ by simpa [Real.norm_eq_abs, C₁] using
      norm_transDiff_le_homHolderSeminorm_mul_of_pos hμ₁_pos hu₁ v a)
  refine ⟨hint, hbnd.trans_eq ?_⟩
  have hRε : R ^ ε = C₁ ^ ((1 : ℝ) / 2) * C₂ ^ (-(1 : ℝ) / 2) := by
    dsimp [R]; rw [← Real.rpow_mul (div_nonneg hC₁ hC₂),
      show 1 / (2 * ε) * ε = (1 : ℝ) / 2 by field_simp [hε₀.ne'],
      Real.div_rpow hC₁ hC₂, div_eq_mul_inv, ← Real.rpow_neg hC₂, neg_div]
  have hRnε : R ^ (-ε) = C₁ ^ (-(1 : ℝ) / 2) * C₂ ^ ((1 : ℝ) / 2) := by
    rw [Real.rpow_neg hR_pos.le, hRε, mul_inv, ← Real.rpow_neg hC₁, ← Real.rpow_neg hC₂,
      neg_div, neg_neg]
  have hc1 : C₂ * R ^ ε = C₁ ^ ((1 : ℝ) / 2) * C₂ ^ ((1 : ℝ) / 2) := by
    rw [hRε]; calc C₂ * (C₁ ^ ((1 : ℝ) / 2) * C₂ ^ (-(1 : ℝ) / 2))
        = C₁ ^ ((1 : ℝ) / 2) * (C₂ ^ (1 : ℝ) * C₂ ^ (-(1 : ℝ) / 2)) := by rw [Real.rpow_one]; ring
      _ = C₁ ^ ((1 : ℝ) / 2) * C₂ ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hC₂_pos]; congr 2; norm_num
  have hc2 : C₁ * R ^ (-ε) = C₁ ^ ((1 : ℝ) / 2) * C₂ ^ ((1 : ℝ) / 2) := by
    rw [hRnε]; calc C₁ * (C₁ ^ (-(1 : ℝ) / 2) * C₂ ^ ((1 : ℝ) / 2))
        = (C₁ ^ (1 : ℝ) * C₁ ^ (-(1 : ℝ) / 2)) * C₂ ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]; ring
      _ = C₁ ^ ((1 : ℝ) / 2) * C₂ ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hC₁_pos]; congr 2; norm_num
  rw [show 1 - β + ε - (1 - β) = ε by ring, show 1 - β - ε - (1 - β) = -ε by ring,
    show 1 - β - (1 - β - ε) = ε by ring, hc1, hc2]; ring

/-- **$L^{\infty}$--$\dot{C}^{\gamma}$ interpolation inequality for `singularFracDrift`.** -/
theorem norm_singularFracDrift_le_supNorm_holder [Nontrivial V] {β γ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ : 1 - β < γ)
    {u : V → ℝ} (hu_sup : eSupNorm u < ⊤) (hu_hold : eHomHolderSeminorm γ u < ⊤) (v : V) :
    Integrable (fracDriftIntegrand β u v) volume ∧
      ‖singularFracDrift β u v‖ ≤
        (fracDriftConst (finrank ℝ V) β *
          ((finrank ℝ V : ℝ) * (volume : Measure V).real (ball (0 : V) 1)) *
          (1 / (γ - (1 - β)) + 1 / (1 - β))) *
          (2 * supNorm u) ^ (1 - (1 - β) / γ) *
          homHolderSeminorm γ u ^ ((1 - β) / γ) := by
  have hγ_pos : 0 < γ := by linarith
  have hu_cont : Continuous u := continuous_of_eHomHolderSeminorm_lt_top hγ_pos hu_hold
  set M₁ : ℝ := 2 * supNorm u
  set M₂ : ℝ := homHolderSeminorm γ u
  have hM₁ : 0 ≤ M₁ := mul_nonneg two_pos.le (supNorm_nonneg u)
  have hM₂ : 0 ≤ M₂ := homHolderSeminorm_nonneg γ u
  rcases hM₁.eq_or_lt with hM₁0 | hM₁_pos
  · have hu0 : ∀ w : V, u w = 0 := fun w ↦
      norm_le_zero_iff.mp ((norm_le_supNorm hu_sup w).trans (by dsimp [M₁] at hM₁0; linarith))
    obtain ⟨hi, h0⟩ := integrable_zero_of_diff_eq_zero (β := β) (u := u) (v := v) fun a ↦ by
      rw [hu0 v, hu0 (v - a), sub_self]
    refine ⟨hi, ?_⟩
    rw [h0, norm_zero, ← hM₁0]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (fracDriftConst_pos Module.finrank_pos hβ₀ hβ₁).le
        (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg))
      (add_nonneg (div_nonneg one_pos.le (by linarith)) (div_nonneg one_pos.le (by linarith))))
      (Real.rpow_nonneg le_rfl _)) (Real.rpow_nonneg hM₂ _)
  rcases hM₂.eq_or_lt with hM₂0 | hM₂_pos
  · obtain ⟨hi, h0⟩ := integrable_zero_of_diff_eq_zero (β := β) (u := u) (v := v) fun a ↦
      norm_le_zero_iff.mp (by
        have h1 := norm_transDiff_le_homHolderSeminorm_mul_of_pos hγ_pos hu_hold v a
        change ‖u v - u (v - a)‖ ≤ M₂ * ‖a‖ ^ γ at h1
        rw [← hM₂0, zero_mul] at h1; exact h1)
    refine ⟨hi, ?_⟩
    rw [h0, norm_zero, ← hM₂0, Real.zero_rpow (div_pos (by linarith) hγ_pos).ne', mul_zero]
  set R : ℝ := (M₁ / M₂) ^ (1 / γ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hM₁_pos hM₂_pos) _
  obtain ⟨hint, hbnd⟩ := integrable_and_norm_fracDriftIntegrand_le hβ₀ hβ₁
    (μ₁ := 0) (μ₂ := γ) (M₁ := M₁) (M₂ := M₂) (R := R)
    (by linarith) hγ hR_pos hu_cont v
    (fun a _ ha ↦ by
      simpa [Real.norm_eq_abs, M₂] using norm_transDiff_le_homHolderSeminorm_mul hu_hold v ha)
    (fun a _ ↦ by
      rw [Real.rpow_zero, mul_one, ← Real.norm_eq_abs]
      have h1 : ‖u v‖ ≤ supNorm u := norm_le_supNorm hu_sup v
      have h2 : ‖u (v - a)‖ ≤ supNorm u := norm_le_supNorm hu_sup (v - a)
      dsimp [M₁]
      exact (norm_sub_le (u v) (u (v - a))).trans (by linarith))
  refine ⟨hint, hbnd.trans_eq ?_⟩
  set s : ℝ := 1 - β
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have h1 : M₂ * R ^ (γ - s) = M₁ ^ (1 - s / γ) * M₂ ^ (s / γ) := by
    dsimp [R]; rw [← Real.rpow_mul (div_nonneg hM₁ hM₂),
      show 1 / γ * (γ - s) = 1 - s / γ by field_simp [hγ_pos.ne'],
      Real.div_rpow hM₁ hM₂, div_eq_mul_inv, ← Real.rpow_neg hM₂]
    calc M₂ * (M₁ ^ (1 - s / γ) * M₂ ^ (-(1 - s / γ)))
        = M₁ ^ (1 - s / γ) * (M₂ ^ (1 : ℝ) * M₂ ^ (-(1 - s / γ))) := by rw [Real.rpow_one]; ring
      _ = M₁ ^ (1 - s / γ) * M₂ ^ (s / γ) := by
        rw [← Real.rpow_add hM₂_pos]; congr 2; ring
  have h2 : M₁ * R ^ (-s) = M₁ ^ (1 - s / γ) * M₂ ^ (s / γ) := by
    dsimp [R]; rw [← Real.rpow_mul (div_nonneg hM₁ hM₂),
      show 1 / γ * (-s) = -(s / γ) by ring, Real.rpow_neg (div_nonneg hM₁ hM₂),
      Real.div_rpow hM₁ hM₂, inv_div, div_eq_mul_inv, ← Real.rpow_neg hM₁]
    calc M₁ * (M₂ ^ (s / γ) * M₁ ^ (-(s / γ)))
        = (M₁ ^ (1 : ℝ) * M₁ ^ (-(s / γ))) * M₂ ^ (s / γ) := by rw [Real.rpow_one]; ring
      _ = M₁ ^ (1 - s / γ) * M₂ ^ (s / γ) := by
        rw [← Real.rpow_add hM₁_pos]; congr 2
  change fracDriftConst (finrank ℝ V) β *
      ((finrank ℝ V : ℝ) * (volume : Measure V).real (ball (0 : V) 1)) *
      (M₂ * R ^ (γ - s) / (γ - s) + M₁ * R ^ (0 - s) / (s - 0)) = _
  rw [zero_sub, sub_zero, h1, h2]; dsimp [s]; ring

/-! ### 3. Integration by Parts on $C_c^1(V)$ -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem norm_diff_le_of_fderiv_le_local {u : V → ℝ} (hu : Differentiable ℝ u) {L : ℝ}
    (hL : ∀ z : V, ‖fderiv ℝ u z‖ ≤ L) (w a : V) : ‖u w - u (w - a)‖ ≤ L * ‖a‖ := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ u (w - t • a)) (f' := fun t : ℝ ↦ fderiv ℝ u (w - t • a) (-a))
    (fun t _ ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ w - s • a) (-a) t :=
        ((hasDerivAt_const t w).sub ((hasDerivAt_id t).smul_const a)).congr_deriv (by simp)
      exact ((hu (w - t • a)).hasFDerivAt.comp_hasDerivAt t hline).hasDerivWithinAt)
    (fun t _ ↦ ((fderiv ℝ u (w - t • a)).le_opNorm (-a)).trans (by
      rw [norm_neg]; exact mul_le_mul_of_nonneg_right (hL _) (norm_nonneg a)))
    convex_univ (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
  simpa [norm_sub_rev] using hmvt

private theorem integral_ibp_1d {β d ysq : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hd : 1 ≤ d)
    (hysq : 0 ≤ ysq) {h h' : ℝ → ℝ} (hderiv : ∀ t : ℝ, HasDerivAt h (h' t) t)
    (hh_bdd : ∃ K, ∀ t : ℝ, |h t| ≤ K)
    (hzero : ysq = 0 → d = 1 ∧ h 0 = 0 ∧ ∃ L, ∀ t : ℝ, |h' t| ≤ L)
    (hh'_int : Integrable (fun t : ℝ ↦ h' t * (t ^ 2 + ysq) ^ ((β - d) / 2)) volume)
    (hker_int : Integrable (fun t : ℝ ↦ h t * t * (t ^ 2 + ysq) ^ ((β - d - 2) / 2)) volume) :
    ∫ t : ℝ, h' t * (t ^ 2 + ysq) ^ ((β - d) / 2) =
      (d - β) * ∫ t : ℝ, h t * t * (t ^ 2 + ysq) ^ ((β - d - 2) / 2) := by
  obtain ⟨K, hK⟩ := hh_bdd
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
  set F : ℝ → ℝ := fun t ↦ h t * (t ^ 2 + ysq) ^ ((β - d) / 2)
  set F' : ℝ → ℝ := fun t ↦ h' t * (t ^ 2 + ysq) ^ ((β - d) / 2) +
    (β - d) * (h t * t * (t ^ 2 + ysq) ^ ((β - d - 2) / 2))
  have hF_deriv_ne : ∀ t : ℝ, t ≠ 0 → HasDerivAt F (F' t) t := fun t ht ↦ by
    have hpos : 0 < t ^ 2 + ysq := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) hysq
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + ysq) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const ysq
    have h2 := (Real.hasDerivAt_rpow_const (p := (β - d) / 2) (Or.inl hpos.ne')).comp t hsq
    refine ((hderiv t).mul h2).congr_deriv ?_
    rw [show (β - d) / 2 - 1 = (β - d - 2) / 2 by ring]; dsimp [F']; ring
  have hF_cont0 : ContinuousAt F 0 := by
    rcases hysq.eq_or_lt with rfl | hysq_pos
    · obtain ⟨rfl, hh0, L, hL⟩ := hzero rfl
      have hlip : ∀ t : ℝ, |h t| ≤ L * |t| := fun t ↦ by
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h)
          (fun s _ ↦ (hderiv s).hasDerivWithinAt)
          (fun s _ ↦ by
            simpa [Real.norm_eq_abs] using hL s)
          convex_univ (mem_univ (0 : ℝ)) (mem_univ t)
        simpa [Real.norm_eq_abs, hh0] using hmvt
      rw [ContinuousAt, show F 0 = 0 by simp [F, hh0]]
      refine squeeze_zero_norm (fun t ↦ ?_)
        (by simpa [Real.zero_rpow hβ₀.ne'] using
          ((continuous_abs.rpow_const fun _ ↦ Or.inr hβ₀.le).tendsto 0).const_mul L)
      rw [Real.norm_eq_abs]
      by_cases ht : t = 0
      · subst ht; simp [F, hh0, Real.zero_rpow hβ₀.ne']
      · have ht_pos : 0 < |t| := abs_pos.mpr ht
        have hrpow : (t ^ 2 + 0) ^ ((β - 1) / 2) = |t| ^ (β - 1) := by
          rw [add_zero, ← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul ht_pos.le]
          congr 1; norm_num; ring
        rw [show F t = h t * (t ^ 2 + 0) ^ ((β - 1) / 2) from rfl, hrpow, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
        refine (mul_le_mul_of_nonneg_right (hlip t) (by positivity)).trans_eq ?_
        calc L * |t| * |t| ^ (β - 1) = L * (|t| ^ (1 : ℝ) * |t| ^ (β - 1)) := by
              rw [Real.rpow_one]; ring
          _ = L * |t| ^ β := by rw [← Real.rpow_add ht_pos, add_sub_cancel]
    · have hpos : 0 < (0 : ℝ) ^ 2 + ysq := by positivity
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + ysq) (2 * 0) 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).add_const ysq
      exact ((hderiv 0).mul ((Real.hasDerivAt_rpow_const (p := (β - d) / 2)
        (Or.inl hpos.ne')).comp 0 hsq)).continuousAt
  have hF_le : ∀ t : ℝ, t ≠ 0 → |F t| ≤ K * |t| ^ (β - d) := fun t ht ↦ by
    have hpos : 0 < t ^ 2 + ysq := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) hysq
    rw [show F t = h t * (t ^ 2 + ysq) ^ ((β - d) / 2) from rfl, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    have hrpow : (t ^ 2 + ysq) ^ ((β - d) / 2) ≤ |t| ^ (β - d) := by
      refine ((Real.rpow_le_rpow_iff_of_neg hpos (sq_pos_of_ne_zero ht) (by linarith)).mpr
        (by linarith)).trans_eq ?_
      rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
      congr 1; norm_num; ring
    exact mul_le_mul (hK t) hrpow (by positivity) hK0
  have htop : Tendsto F atTop (𝓝 0) := by
    have hg : Tendsto (fun t : ℝ ↦ K * t ^ (-(d - β))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (show 0 < d - β by linarith)).const_mul K
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, show -(d - β) = β - d by ring]
    simpa [abs_of_pos ht] using hF_le t ht.ne'
  have hbot : Tendsto F atBot (𝓝 0) := by
    have hg : Tendsto (fun t : ℝ ↦ K * (-t) ^ (-(d - β))) atBot (𝓝 0) := by
      simpa [Function.comp_def] using
        ((tendsto_rpow_neg_atTop (show 0 < d - β by linarith)).const_mul K).comp
          tendsto_neg_atBot_atTop
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, show -(d - β) = β - d by ring]
    simpa [abs_of_neg ht] using hF_le t ht.ne
  have hF'_int : Integrable F' volume := hh'_int.add (hker_int.const_mul (β - d))
  have hpos_int := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont0.continuousWithinAt
    (fun t ht ↦ hF_deriv_ne t (mem_Ioi.mp ht).ne') hF'_int.integrableOn htop
  have hneg_int := integral_Iic_of_hasDerivAt_of_tendsto hF_cont0.continuousWithinAt
    (fun t ht ↦ hF_deriv_ne t (mem_Iio.mp ht).ne) hF'_int.integrableOn hbot
  have htot : ∫ t : ℝ, F' t = 0 := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hF'_int.integrableOn
        hF'_int.integrableOn, hneg_int, hpos_int]; ring
  have hsplit : ∫ t : ℝ, F' t = (∫ t : ℝ, h' t * (t ^ 2 + ysq) ^ ((β - d) / 2)) +
      (β - d) * ∫ t : ℝ, h t * t * (t ^ 2 + ysq) ^ ((β - d - 2) / 2) := by
    change ∫ t : ℝ, (h' t * (t ^ 2 + ysq) ^ ((β - d) / 2) +
      (β - d) * (h t * t * (t ^ 2 + ysq) ^ ((β - d - 2) / 2))) = _
    rw [integral_add hh'_int (hker_int.const_mul _), integral_const_mul]
  linarith

/-- **Integration-by-parts gradient identity on $C_c^1(V)$.** For $\beta \in (0, 1)$ and any
$C^1$ compactly supported function $u : V \to \mathbb{R}$, the Riesz potential
`rieszPotentialReal β u` has gradient `singularFracDrift β u v` at every $v \in V$. -/
theorem hasGradientAt_rieszPotentialReal [Nontrivial V] {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {u : V → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (v : V) :
    HasGradientAt (rieszPotentialReal β u) (singularFracDrift β u v) v := by
  set d : ℕ := finrank ℝ V
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd_pos
  have hu_diff : Differentiable ℝ u := hu.differentiable one_ne_zero
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hu.continuous
  obtain ⟨L, hL⟩ := (hsupp.fderiv ℝ).exists_bound_of_continuous (hu.continuous_fderiv one_ne_zero)
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : V)
  set R : ℝ := max R₀ 1 + ‖v‖ + 2
  have hsupport_in : ∀ w ∈ ball v 1, ∀ z : V, z ∉ ball (0 : V) R →
      u (w - z) = 0 ∧ fderiv ℝ u (w - z) = 0 := by
    intro w hw z hz
    have hw_norm : ‖w - v‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
    have hz_ge : R ≤ ‖z‖ := by simpa [mem_ball, dist_zero_right] using hz
    have hnot_u : w - z ∉ tsupport u := fun hmem ↦ by
      have h1 : ‖w - z‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hR₀ hmem
      have h2 := norm_sub_norm_le z w; rw [norm_sub_rev] at h2
      have h3 := norm_sub_norm_le w v
      have h4 : R₀ ≤ max R₀ 1 := le_max_left _ _; dsimp [R] at hz_ge; linarith
    exact ⟨image_eq_zero_of_notMem_tsupport hnot_u,
      image_eq_zero_of_notMem_tsupport (fun h ↦ hnot_u (tsupport_fderiv_subset ℝ h))⟩
  have hker_ball : IntegrableOn (fun z : V ↦ ‖z‖ ^ (β - (d : ℝ))) (ball (0 : V) R) volume :=
    TauCeti.integrableOn_norm_rpow_ball (E := V) (mu := volume) (R := R) (by linarith)
  set bnd : V → ℝ := (ball (0 : V) R).indicator (fun z ↦ L * ‖z‖ ^ (β - (d : ℝ)))
  have hbnd_int : Integrable bnd volume :=
    (show IntegrableOn (fun z : V ↦ L * ‖z‖ ^ (β - (d : ℝ))) (ball (0 : V) R) volume from
      hker_ball.const_mul L).integrable_indicator measurableSet_ball
  have hF_int : Integrable (fun z : V ↦ u (v - z) * ‖z‖ ^ (β - (d : ℝ))) volume := by
    have hdom : Integrable ((ball (0 : V) R).indicator
        (fun z ↦ M * ‖z‖ ^ (β - (d : ℝ)))) volume :=
      (show IntegrableOn (fun z : V ↦ M * ‖z‖ ^ (β - (d : ℝ))) (ball (0 : V) R) volume from
        hker_ball.const_mul M).integrable_indicator measurableSet_ball
    refine hdom.mono' ((hu.continuous.comp (continuous_const.sub continuous_id)).measurable.mul
      (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ ball (0 : V) R
    · simp only [indicator_of_mem hz, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM (v - z))
        (Real.rpow_nonneg (norm_nonneg z) _)
    · rw [indicator_of_notMem hz, (hsupport_in v (mem_ball_self one_pos) z hz).1, zero_mul,
        norm_zero]
  set F' : V → V → (V →L[ℝ] ℝ) := fun w z ↦ ‖z‖ ^ (β - (d : ℝ)) • fderiv ℝ u (w - z)
  have hF'_int : Integrable (F' v) volume := by
    refine hbnd_int.mono' ((continuous_norm.measurable.pow_const _).aestronglyMeasurable.smul
      ((hu.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ ball (0 : V) R
    · simp only [bnd, F', indicator_of_mem hz, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hL _) (Real.rpow_nonneg (norm_nonneg z) _)
    · simp only [bnd, F', indicator_of_notMem hz,
        (hsupport_in v (mem_ball_self one_pos) z hz).2, smul_zero, norm_zero, le_refl]
  have hfderiv_int : HasFDerivAt (fun w : V ↦ ∫ z : V, u (w - z) * ‖z‖ ^ (β - (d : ℝ)))
      (∫ z : V, F' v z) v := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := F') (ball_mem_nhds v one_pos)
      (Eventually.of_forall fun w ↦
        ((hu.continuous.comp (continuous_const.sub continuous_id)).measurable.mul
          (continuous_norm.measurable.pow_const _)).aestronglyMeasurable)
      hF_int hF'_int.aestronglyMeasurable (Filter.Eventually.of_forall fun z w hw ↦ ?_)
      hbnd_int (Filter.Eventually.of_forall fun z w _ ↦ ?_)
    · by_cases hz : z ∈ ball (0 : V) R
      · simp only [bnd, F', indicator_of_mem hz, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hL _) (Real.rpow_nonneg (norm_nonneg z) _)
      · simp only [bnd, F', indicator_of_notMem hz, (hsupport_in w hw z hz).2, smul_zero,
          norm_zero, le_refl]
    · have h1 := (hu_diff (w - z)).hasFDerivAt.comp w (hasFDerivAt_sub_const z)
      simpa [F', ContinuousLinearMap.comp_id] using h1.mul_const (‖z‖ ^ (β - (d : ℝ)))
  have hfderiv_riesz : HasFDerivAt (rieszPotentialReal β u)
      (rieszPotentialConst d β • ∫ z : V, F' v z) v :=
    (hfderiv_int.const_smul (rieszPotentialConst d β)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [rieszPotentialReal_apply, d])
  have hu_lip : ∀ a : V, |u v - u (v - a)| ≤ L * ‖a‖ := fun a ↦ by
    simpa [Real.norm_eq_abs] using norm_diff_le_of_fderiv_le_local hu_diff hL v a
  have hdrift_int : Integrable (fracDriftIntegrand β u v) volume :=
    (integrable_and_norm_fracDriftIntegrand_le hβ₀ hβ₁ (μ₁ := 0) (μ₂ := 1) (M₁ := 2 * M)
      (M₂ := L) (by linarith) (by linarith) one_pos hu.continuous v
      (fun a _ _ ↦ by simpa [Real.rpow_one] using hu_lip a)
      (fun a _ ↦ by
        rw [Real.rpow_zero, mul_one, ← Real.norm_eq_abs]
        exact (norm_sub_le _ _).trans (by linarith [hM v, hM (v - a)]))).1
  rw [hasGradientAt_iff_hasFDerivAt]
  suffices hdual : rieszPotentialConst d β • (∫ z : V, F' v z) =
      InnerProductSpace.toDual ℝ V (singularFracDrift β u v) by exact hdual ▸ hfderiv_riesz
  ext e
  rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.integral_apply hF'_int e,
    InnerProductSpace.toDual_apply_apply,
    inner_singularFracDrift_eq_directionalFracDrift e hdrift_int, directionalFracDrift_apply,
    fracDriftConst_eq_mul_rieszPotentialConst, smul_eq_mul, smul_eq_mul, mul_assoc]
  by_cases he : e = 0
  · subst he; simp [F']
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  set u₀ : V := ‖e‖⁻¹ • e
  have hu₀_norm : ‖u₀‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ he_pos.ne']
  have he_eq : e = ‖e‖ • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ he_pos.ne']
  have hunit : ∫ z : V, fderiv ℝ u (v - z) u₀ * ‖z‖ ^ (β - (d : ℝ)) =
      ((d : ℝ) - β) * ∫ z : V, (⟪z, u₀⟫ / ‖z‖ ^ ((d : ℝ) + 2 - β)) * (u v - u (v - z)) := by
    have hL_int : Integrable (fun z : V ↦ fderiv ℝ u (v - z) u₀ * ‖z‖ ^ (β - (d : ℝ))) volume :=
      ((ContinuousLinearMap.apply ℝ ℝ u₀).integrable_comp hF'_int).congr
        (Filter.Eventually.of_forall fun z ↦ by simp [F', mul_comm])
    have hR_int : Integrable (fun z : V ↦ (⟪z, u₀⟫ / ‖z‖ ^ ((d : ℝ) + 2 - β)) * (u v - u (v - z)))
        volume :=
      ((innerSL ℝ u₀).integrable_comp hdrift_int).congr
        (Filter.Eventually.of_forall fun z ↦ by
          simp only [innerSL_apply_apply, fracDriftIntegrand, real_inner_smul_right,
            real_inner_comm u₀ z, d]; ring)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, d = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have horth : Orthonormal ℝ (({(0 : Fin (m + 1))} : Set (Fin (m + 1))).domRestrict
        (fun _ : Fin (m + 1) ↦ u₀)) := by
      rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
      have hij : i = j := by simp only [mem_singleton_iff] at hi hj; exact hi.trans hj.symm
      subst hij; simp [hu₀_norm]
    obtain ⟨b, hb0⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
      (by rw [Fintype.card_fin]; exact hm)
    have hb_zero : b 0 = u₀ := hb0 0 (mem_singleton 0)
    let e_meas : V ≃ᵐ ℝ × (Fin m → ℝ) :=
      b.repr.toHomeomorph.toMeasurableEquiv.trans
        ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).toHomeomorph.toMeasurableEquiv.trans
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0))
    have hmp : MeasurePreserving e_meas (volume : Measure V)
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).comp
        ((PiLp.volume_preserving_ofLp (Fin (m + 1))).comp b.measurePreserving_repr)
    set phi : ℝ × (Fin m → ℝ) → V := fun q ↦ e_meas.symm q
    have hcoord : ∀ (t : ℝ) (y : Fin m → ℝ) (j : Fin (m + 1)),
        (b.repr (phi (t, y))) j = Fin.cons (α := fun _ : Fin (m + 1) ↦ ℝ) t y j := fun t y j ↦ by
      simp [phi, e_meas, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hphi_norm_sq : ∀ (t : ℝ) (y : Fin m → ℝ),
        ‖phi (t, y)‖ ^ 2 = t ^ 2 + ∑ i : Fin m, (y i) ^ 2 := fun t y ↦ by
      rw [← b.repr.norm_map (phi (t, y)), EuclideanSpace.norm_sq_eq]
      simp_rw [hcoord t y, Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
    have hphi_inner : ∀ (t : ℝ) (y : Fin m → ℝ), ⟪phi (t, y), u₀⟫ = t := fun t y ↦ by
      rw [real_inner_comm, ← hb_zero, ← b.repr_apply_apply, hcoord t y 0, Fin.cons_zero]
    have hphi_deriv : ∀ (t : ℝ) (y : Fin m → ℝ), HasDerivAt (fun s : ℝ ↦ phi (s, y)) u₀ t :=
      fun t y ↦ by
        let phi₀ : V := phi (0, y)
        have hlin : (fun s : ℝ ↦ phi (s, y)) = fun s : ℝ ↦ s • u₀ + phi₀ := by
          ext s; apply b.repr.injective; ext j
          rw [map_add, map_smul, hcoord s y j, ← hb_zero, b.repr_self, PiLp.add_apply,
            PiLp.smul_apply, hcoord 0 y j, PiLp.single_apply, smul_eq_mul]
          refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
        rw [hlin]
        simpa using ((hasDerivAt_id t).smul_const u₀).add_const phi₀
    have hL_prod : Integrable (fun q : ℝ × (Fin m → ℝ) ↦
        fderiv ℝ u (v - phi q) u₀ * ‖phi q‖ ^ (β - (d : ℝ))) (volume.prod volume) :=
      (hmp.symm.integrable_comp_emb e_meas.symm.measurableEmbedding).mpr hL_int
    have hR_prod : Integrable (fun q : ℝ × (Fin m → ℝ) ↦
        (⟪phi q, u₀⟫ / ‖phi q‖ ^ ((d : ℝ) + 2 - β)) * (u v - u (v - phi q)))
        (volume.prod volume) :=
      (hmp.symm.integrable_comp_emb e_meas.symm.measurableEmbedding).mpr hR_int
    rw [← hmp.symm.integral_comp', ← hmp.symm.integral_comp',
      integral_prod_symm _ hL_prod, integral_prod_symm _ hR_prod, ← integral_const_mul]
    refine integral_congr_ae ?_
    have hae_y : ∀ᵐ y : Fin m → ℝ ∂volume,
        (∑ i : Fin m, (y i) ^ 2 = 0 → (d : ℝ) = 1 ∧ phi (0, y) = 0) := by
      by_cases hm0 : m = 0
      · subst hm0
        refine Filter.Eventually.of_forall fun y _ ↦ ⟨by exact_mod_cast hm, ?_⟩
        apply norm_eq_zero.mp
        have hsq := hphi_norm_sq 0 y
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsq
        nlinarith [norm_nonneg (phi (0, y))]
      · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Fin m → ℝ))] with y hy_ne h0
        exfalso
        obtain ⟨i, hi⟩ : ∃ i : Fin m, y i ≠ 0 := by
          by_contra hc; push Not at hc; exact hy_ne (funext hc)
        linarith [Finset.sum_pos' (fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (y j))
          ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩]
    filter_upwards [hL_prod.prod_left_ae, hR_prod.prod_left_ae, hae_y] with y hLy hRy hy0
    set ysq : ℝ := ∑ i : Fin m, (y i) ^ 2
    have hysq : 0 ≤ ysq := Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i)
    have hnorm_eq : ∀ (p : ℝ) (t : ℝ), ‖phi (t, y)‖ ^ p = (t ^ 2 + ysq) ^ (p / 2) := fun p t ↦ by
      rw [← hphi_norm_sq t y, ← Real.rpow_natCast ‖phi (t, y)‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; norm_num; ring
    set h : ℝ → ℝ := fun t ↦ u v - u (v - phi (t, y))
    set h' : ℝ → ℝ := fun t ↦ fderiv ℝ u (v - phi (t, y)) u₀
    have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
      have hsub : HasDerivAt (fun s : ℝ ↦ v - phi (s, y)) (-u₀) t :=
        ((hasDerivAt_const t v).sub (hphi_deriv t y)).congr_deriv (by simp)
      exact ((hasDerivAt_const t (u v)).sub
        ((hu_diff _).hasFDerivAt.comp_hasDerivAt t hsub)).congr_deriv (by simp [h'])
    have hLy' : Integrable (fun t : ℝ ↦ h' t * (t ^ 2 + ysq) ^ ((β - (d : ℝ)) / 2)) volume :=
      hLy.congr (Filter.Eventually.of_forall fun t ↦ by simp [h', hnorm_eq (β - (d : ℝ)) t])
    have hRy' : Integrable (fun t : ℝ ↦ h t * t * (t ^ 2 + ysq) ^ ((β - (d : ℝ) - 2) / 2))
        volume :=
      hRy.congr (Filter.Eventually.of_forall fun t ↦ by
        have hp : ‖phi (t, y)‖ ^ (-((d : ℝ) + 2 - β)) =
            (t ^ 2 + ysq) ^ ((β - (d : ℝ) - 2) / 2) := by rw [hnorm_eq]; congr 1; ring
        simp only [h, hphi_inner t y, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), hp]; ring)
    have hibp := integral_ibp_1d hβ₀ hβ₁ hdR hysq hh_deriv
      ⟨2 * M, fun t ↦ by
        rw [show h t = u v - u (v - phi (t, y)) from rfl, ← Real.norm_eq_abs]
        exact (norm_sub_le _ _).trans (by linarith [hM v, hM (v - phi (t, y))])⟩
      (fun h0 ↦ ⟨(hy0 h0).1, by simp [h, (hy0 h0).2], L, fun t ↦ by
        rw [show h' t = fderiv ℝ u (v - phi (t, y)) u₀ from rfl, ← Real.norm_eq_abs]
        exact ((fderiv ℝ u _).le_opNorm u₀).trans (by rw [hu₀_norm, mul_one]; exact hL _)⟩)
      hLy' hRy'
    refine (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)).trans (hibp.trans ?_)
    · simp [h', hnorm_eq (β - (d : ℝ)) t]
    · congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      have hp : ‖phi (t, y)‖ ^ (-((d : ℝ) + 2 - β)) =
          (t ^ 2 + ysq) ^ ((β - (d : ℝ) - 2) / 2) := by rw [hnorm_eq]; congr 1; ring
      simp only [h, hphi_inner t y, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), hp]; ring
  rw [he_eq]
  have hL_scale : ∫ z : V, F' v z (‖e‖ • u₀) =
      ‖e‖ * ∫ z : V, fderiv ℝ u (v - z) u₀ * ‖z‖ ^ (β - (d : ℝ)) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [F', smul_apply, map_smul, smul_eq_mul]; ring
  have hR_scale : ∫ a : V, (⟪a, ‖e‖ • u₀⟫ / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) •
        (u v - u (v - a)) =
      ‖e‖ * ∫ a : V, (⟪a, u₀⟫ / ‖a‖ ^ ((d : ℝ) + 2 - β)) * (u v - u (v - a)) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
    simp only [real_inner_smul_right, smul_eq_mul, d]; ring
  rw [hL_scale, hR_scale, hunit]; dsimp [d]; ring

/-- Gradient identity $\nabla (\Lambda^{-\beta} u)(v) = \mathrm{singularFracDrift}(\beta, u, v)$
for $u \in C_c^1(V)$ and $\beta \in (0, 1)$. -/
theorem gradient_rieszPotentialReal_eq_singularFracDrift [Nontrivial V]
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {u : V → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (v : V) :
    gradient (rieszPotentialReal β u) v = singularFracDrift β u v :=
  (hasGradientAt_rieszPotentialReal hβ₀ hβ₁ hu hsupp v).gradient

end FractionalDriftAnalysis

end FractionalKineticKernel
