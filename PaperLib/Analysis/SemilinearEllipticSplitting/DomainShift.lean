module

public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Domain
public import PaperLib.Analysis.SemilinearEllipticSplitting.ProfileSplitting
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import Mathlib.Analysis.Normed.Module.Convex
import PaperLib.Analysis.SemilinearEllipticSplitting.LionsVanishing
import PaperLib.Analysis.SemilinearEllipticSplitting.BrezisLieb
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# Compact-Frontier Domain Shifting, Limit Equations, and Palais--Smale Bounds

Geometric ball-absorption estimates on compact-frontier open domains $\Omega \subseteq
\mathbb{R}^N$, whole-space test-function shifting into $H_0^1(\Omega)$, passage to autonomous
whole-space limit solutions along receding translations, positive energy-norm gaps for nontrivial
autonomous solutions, and uniform $H_0^1(\Omega)$ boundedness of weak Palais--Smale sequences.

## Main declarations

* `SemilinearEllipticSplitting.DomainShift.autonomousResidual`: autonomous Euler--Lagrange pairing
  $\langle \nabla u, \nabla \psi \rangle + \lambda \langle u, \psi \rangle -
  \int_{\mathbb{R}^N} |u|^{p-2} u \psi \, dx$ on $H^1(\mathbb{R}^N)$.
* `SemilinearEllipticSplitting.DomainShift.eventually_ball_subset_of_compactFrontier`: receding
  centers whose unit balls meet a compact-frontier open domain $\Omega$ eventually absorb
  arbitrarily large metric balls inside $\Omega$.
* `SemilinearEllipticSplitting.DomainShift.exists_approx_translateUniv_extendByZeroL`: strong
  $H^1(\mathbb{R}^N)$ approximation of receding whole-space translates $T_{z_n} w$ by
  zero-extensions from $H_0^1(\Omega)$.
* `SemilinearEllipticSplitting.DomainShift.isAutonomousLimitSol_of_translate_weak_ae`: weak and
  a.e. limits of recentered asymptotically critical remainders solve
  $-\Delta w + \lambda w = |w|^{p-2} w$ on $\mathbb{R}^N$.
* `SemilinearEllipticSplitting.DomainShift.exists_norm_sq_pos_of_isAutonomousLimitSol`: uniform
  positive lower bound on $\|w\|^2$ for nontrivial autonomous whole-space solutions.
* `SemilinearEllipticSplitting.DomainShift.exists_norm_le_of_isWeakPalaisSmaleSeq`: uniform
  $H_0^1(\Omega)$ boundedness of weak Palais--Smale sequences at positive frequency $\lambda > 0$
  with nonnegative admissible potential.
-/

public section
noncomputable section

namespace SemilinearEllipticSplitting.DomainShift

open Bornology Filter _root_.MeasureTheory Metric PaperLib Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Autonomous weak residual and translation invariance -/

section AutonomousResidual

/-- Autonomous whole-space Euler--Lagrange weak residual pairing on `H¹(ℝ^N)`:
`⟪∇u, ∇ψ⟫ + λ ⟪u, ψ⟫ - ∫ |u|^{p-2} u ψ`. -/
def autonomousResidual {N : ℕ} (p lam : ℝ) (u ψ : H₀¹(⊤Ω[N])) : ℝ :=
  ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (ψ : H¹(⊤Ω[N]))⟫_ℝ +
    lam * ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (ψ : H¹(⊤Ω[N]))⟫_ℝ -
    ∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (u : H¹(⊤Ω[N])) x *
      W1p.value (ψ : H¹(⊤Ω[N])) x

/-- Definitional expansion of `SemilinearEllipticSplitting.DomainShift.autonomousResidual`. -/
theorem autonomousResidual_def {N : ℕ} (p lam : ℝ) (u ψ : H₀¹(⊤Ω[N])) :
    autonomousResidual p lam u ψ =
      ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (ψ : H¹(⊤Ω[N]))⟫_ℝ +
        lam * ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (ψ : H¹(⊤Ω[N]))⟫_ℝ -
        ∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (u : H¹(⊤Ω[N])) x *
          W1p.value (ψ : H¹(⊤Ω[N])) x := by
  rfl

private lemma inner_l2_eq_of_ae_translate {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (y : ℝ^[N]) (f₁ g₁ f₂ g₂ : Lp F 2 (volume.restrict ⊤Ω[N]))
    (hf : (f₁ : ℝ^[N] → F) =ᵐ[volume] fun x ↦ f₂ (x - y))
    (hg : (g₁ : ℝ^[N] → F) =ᵐ[volume] fun x ↦ g₂ (x - y)) : ⟪f₁, g₁⟫_ℝ = ⟪f₂, g₂⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def (𝕜 := ℝ), MeasureTheory.L2.inner_def (𝕜 := ℝ)]
  simp only [Opens.coe_top, setIntegral_univ]
  have hae : (fun x ↦ ⟪f₁ x, g₁ x⟫_ℝ) =ᵐ[volume] fun x ↦ ⟪f₂ (x - y), g₂ (x - y)⟫_ℝ :=
    hf.mp (hg.mono fun x hxg hxf ↦ congrArg₂ (inner ℝ) hxf hxg)
  rw [integral_congr_ae hae]
  exact (measurePreserving_sub_right volume y).integral_comp
    (Homeomorph.subRight y).measurableEmbedding (fun x ↦ ⟪f₂ x, g₂ x⟫_ℝ)

private lemma integral_nem_eq_of_ae_translate {N : ℕ} {p : ℝ} (y : ℝ^[N])
    {f₁ g₁ f₂ g₂ : ℝ^[N] → ℝ}
    (hf : f₁ =ᵐ[volume] fun x ↦ f₂ (x - y)) (hg : g₁ =ᵐ[volume] fun x ↦ g₂ (x - y)) :
    (∫ x, |f₁ x| ^ (p - 2) * f₁ x * g₁ x) = ∫ x, |f₂ x| ^ (p - 2) * f₂ x * g₂ x := by
  have hae : (fun x ↦ |f₁ x| ^ (p - 2) * f₁ x * g₁ x) =ᵐ[volume]
      fun x ↦ |f₂ (x - y)| ^ (p - 2) * f₂ (x - y) * g₂ (x - y) :=
    hf.mp (hg.mono fun x hxg hxf ↦ by dsimp only; rw [hxf, hxg])
  rw [integral_congr_ae hae]
  exact (measurePreserving_sub_right volume y).integral_comp
    (Homeomorph.subRight y).measurableEmbedding (fun x ↦ |f₂ x| ^ (p - 2) * f₂ x * g₂ x)

private lemma res_congr {lam a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    a₁ + lam * b₁ - c₁ = a₂ + lam * b₂ - c₂ := by
  rw [ha, hb, hc]

/-- Translation invariance of `SemilinearEllipticSplitting.DomainShift.autonomousResidual`:
`I_∞'(T_y u)(T_y ψ) = I_∞'(u)(ψ)`. -/
theorem autonomousResidual_translateUniv {N : ℕ} (p lam : ℝ) (y : ℝ^[N]) (u ψ : H₀¹(⊤Ω[N])) :
    autonomousResidual p lam (W1p0.translateUniv y u) (W1p0.translateUniv y ψ) =
      autonomousResidual p lam u ψ :=
  (autonomousResidual_def p lam _ _).trans <|
    (res_congr
      (inner_l2_eq_of_ae_translate y _ _ _ _ (W1p0.gradient_translateUniv_ae y u)
        (W1p0.gradient_translateUniv_ae y ψ))
      (inner_l2_eq_of_ae_translate y _ _ _ _ (W1p0.value_translateUniv_ae y u)
        (W1p0.value_translateUniv_ae y ψ))
      (integral_nem_eq_of_ae_translate y (W1p0.value_translateUniv_ae y u)
        (W1p0.value_translateUniv_ae y ψ))).trans (autonomousResidual_def p lam u ψ).symm

/-- Adjoint translation identity `I_∞'(T_{-y} u)(ψ) = I_∞'(u)(T_y ψ)`. -/
theorem autonomousResidual_translateUniv_neg {N : ℕ} (p lam : ℝ) (y : ℝ^[N]) (u ψ : H₀¹(⊤Ω[N])) :
    autonomousResidual p lam (W1p0.translateUniv (-y) u) ψ =
      autonomousResidual p lam u (W1p0.translateUniv y ψ) := by
  have htr : W1p0.translateUniv y (W1p0.translateUniv (-y) u) = u := by
    simpa only [W1p0.translateUniv_symm] using (W1p0.translateUniv y).apply_symm_apply u
  have h := autonomousResidual_translateUniv p lam y (W1p0.translateUniv (-y) u) ψ
  exact h.symm.trans (congrArg (fun x ↦ autonomousResidual p lam x (W1p0.translateUniv y ψ)) htr)

private lemma sub_eq_zero_of_add_zero_eq {a b c : ℝ} (h : a + b + 0 = c) : a + b - c = 0 := by
  linarith

/-- Every autonomous whole-space solution annihilates
`SemilinearEllipticSplitting.DomainShift.autonomousResidual`. -/
theorem autonomousResidual_eq_zero_of_isAutonomousLimitSol {N : ℕ} {p lam : ℝ} {w : H₀¹(⊤Ω[N])}
    (hw : IsAutonomousLimitSol p lam w) (ψ : H₀¹(⊤Ω[N])) :
    autonomousResidual p lam w ψ = 0 := by
  have h := (isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hw) ψ).2.2
  simp only [Opens.coe_top, setIntegral_univ, Pi.zero_apply, zero_mul, integral_zero] at h
  exact (autonomousResidual_def p lam w ψ).trans (sub_eq_zero_of_add_zero_eq h)

private lemma integral_nem_sub_right {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    {f g₁ g₂ g₃ : α → ℝ}
    (h1 : Integrable (fun x ↦ |f x| ^ (p - 2) * f x * g₁ x) μ)
    (h2 : Integrable (fun x ↦ |f x| ^ (p - 2) * f x * g₂ x) μ)
    (hae : ∀ᵐ x ∂μ, g₃ x = g₁ x - g₂ x) :
    (∫ x, |f x| ^ (p - 2) * f x * g₃ x ∂μ) =
      (∫ x, |f x| ^ (p - 2) * f x * g₁ x ∂μ) - (∫ x, |f x| ^ (p - 2) * f x * g₂ x ∂μ) := by
  rw [← integral_sub h1 h2]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx]; ring

private lemma res_sub_alg {lam a a₁ a₂ b b₁ b₂ c c₁ c₂ : ℝ}
    (ha : a = a₁ - a₂) (hb : b = b₁ - b₂) (hc : c = c₁ - c₂) :
    a + lam * b - c = (a₁ + lam * b₁ - c₁) - (a₂ + lam * b₂ - c₂) := by
  rw [ha, hb, hc]; ring

/-- Linearity of `SemilinearEllipticSplitting.DomainShift.autonomousResidual` in its
test-function argument. -/
theorem autonomousResidual_sub_right {N : ℕ} {p lam : ℝ} (hp : IsEnergySubcritical N p)
    (u ψ₁ ψ₂ : H₀¹(⊤Ω[N])) :
    autonomousResidual p lam u (ψ₁ - ψ₂) =
      autonomousResidual p lam u ψ₁ - autonomousResidual p lam u ψ₂ := by
  have hnem := (nemytskii_integrable_and_bound hp).choose_spec.2
  have hsub : ∀ᵐ x ∂volume, W1p.value ((ψ₁ - ψ₂ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x =
      W1p.value (ψ₁ : H¹(⊤Ω[N])) x - W1p.value (ψ₂ : H¹(⊤Ω[N])) x := by
    have h := W1p.value_sub_ae (ψ₁ : H¹(⊤Ω[N])) (ψ₂ : H¹(⊤Ω[N]))
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    exact h
  have hgrad : ⟪W1p.gradient (u : H¹(⊤Ω[N])),
        W1p.gradient ((ψ₁ - ψ₂ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))⟫_ℝ =
      ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (ψ₁ : H¹(⊤Ω[N]))⟫_ℝ -
        ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (ψ₂ : H¹(⊤Ω[N]))⟫_ℝ :=
    (congrArg (inner ℝ (W1p.gradient (u : H¹(⊤Ω[N]))))
      ((congrArg W1p.gradient (Submodule.coe_sub _ ψ₁ ψ₂)).trans
        (W1p.gradient_sub (ψ₁ : H¹(⊤Ω[N])) (ψ₂ : H¹(⊤Ω[N]))))).trans
      (inner_sub_right _ _ _)
  have hval : ⟪W1p.value (u : H¹(⊤Ω[N])),
        W1p.value ((ψ₁ - ψ₂ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))⟫_ℝ =
      ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (ψ₁ : H¹(⊤Ω[N]))⟫_ℝ -
        ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (ψ₂ : H¹(⊤Ω[N]))⟫_ℝ :=
    (congrArg (inner ℝ (W1p.value (u : H¹(⊤Ω[N]))))
      ((congrArg W1p.value (Submodule.coe_sub _ ψ₁ ψ₂)).trans
        (W1p.value_sub (ψ₁ : H¹(⊤Ω[N])) (ψ₂ : H¹(⊤Ω[N]))))).trans
      (inner_sub_right _ _ _)
  have hint := integral_nem_sub_right (hnem u ψ₁).1 (hnem u ψ₂).1 hsub
  exact (autonomousResidual_def p lam u (ψ₁ - ψ₂)).trans <|
    (res_sub_alg hgrad hval hint).trans
      (congrArg₂ (· - ·) (autonomousResidual_def p lam u ψ₁).symm
        (autonomousResidual_def p lam u ψ₂).symm)

private lemma norm_value_le_norm_h01 {N : ℕ} {Omega : Opens ℝ^[N]} (u : H₀¹(Omega)) :
    ‖W1p.value (u : H¹(Omega))‖ ≤ ‖u‖ :=
  (W1p.norm_value_le (u : H¹(Omega))).trans_eq (Submodule.norm_coe u)

private lemma norm_gradient_le_norm_h01 {N : ℕ} {Omega : Opens ℝ^[N]} (u : H₀¹(Omega)) :
    ‖W1p.gradient (u : H¹(Omega))‖ ≤ ‖u‖ :=
  (W1p.norm_gradient_le (u : H¹(Omega))).trans_eq (Submodule.norm_coe u)

private lemma abs_add_sub_bound {a b c A B C : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) : |a + b - c| ≤ A + B + C := by
  have htri := (abs_sub (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)
  linarith

private lemma res_bound_rhs_eq (u lam C p ψ : ℝ) :
    u * ψ + |lam| * u * ψ + C * u ^ (p - 1) * ψ = (u + |lam| * u + C * u ^ (p - 1)) * ψ := by
  ring

/-- Dual continuity bound for `SemilinearEllipticSplitting.DomainShift.autonomousResidual` in its
test-function argument. -/
theorem exists_autonomousResidual_bound {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p) (lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ψ : H₀¹(⊤Ω[N]),
      |autonomousResidual p lam u ψ| ≤
        (‖u‖ + |lam| * ‖u‖ + C * ‖u‖ ^ (p - 1)) * ‖ψ‖ := by
  have hex := nemytskii_integrable_and_bound hp
  refine ⟨hex.choose, hex.choose_spec.1, fun u ψ ↦ ?_⟩
  have h1 : |⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (ψ : H¹(⊤Ω[N]))⟫_ℝ| ≤ ‖u‖ * ‖ψ‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_gradient_le_norm_h01 u) (norm_gradient_le_norm_h01 ψ) (norm_nonneg _)
        (norm_nonneg _))
  have h2 : |lam * ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (ψ : H¹(⊤Ω[N]))⟫_ℝ| ≤
      |lam| * ‖u‖ * ‖ψ‖ :=
    (abs_mul lam _).trans_le <|
      (mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (norm_value_le_norm_h01 u) (norm_value_le_norm_h01 ψ) (norm_nonneg _)
            (norm_nonneg _)))
        (abs_nonneg lam)).trans_eq (mul_assoc _ _ _).symm
  have h3 : |∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (u : H¹(⊤Ω[N])) x *
      W1p.value (ψ : H¹(⊤Ω[N])) x| ≤ hex.choose * ‖u‖ ^ (p - 1) * ‖ψ‖ :=
    abs_integral_le_integral_abs.trans (hex.choose_spec.2 u ψ).2
  exact (congrArg abs (autonomousResidual_def p lam u ψ)).trans_le
    ((abs_add_sub_bound h1 h2 h3).trans_eq (res_bound_rhs_eq _ _ _ _ _))

private lemma integral_nem_self_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    (hp : 2 < p) (f : α → ℝ) :
    (∫ x, |f x| ^ (p - 2) * f x * f x ∂μ) = ∫ x, |f x| ^ p ∂μ := by
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : f x = 0
  · simp [hx, Real.zero_rpow (by linarith : p ≠ 0)]
  · rw [mul_assoc, ← sq, ← sq_abs, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hx),
      sub_add_cancel]

/-- Self-pairing identity `I_∞'(u)(u) = ‖∇u‖² + λ‖u‖² - ∫ |u|^p` for `p > 2`. -/
theorem autonomousResidual_self {N : ℕ} {p : ℝ} (hp : 2 < p) (lam : ℝ) (u : H₀¹(⊤Ω[N])) :
    autonomousResidual p lam u u =
      ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 + lam * ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 -
        ∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ p :=
  (autonomousResidual_def p lam u u).trans
    (res_congr (real_inner_self_eq_norm_sq _) (real_inner_self_eq_norm_sq _)
      (integral_nem_self_eq hp _))

end AutonomousResidual

/-! ### Compact-frontier ball absorption and test-function shifting -/

section DomainShifting

/-- On an open domain $\Omega \subseteq \mathbb{R}^N$ with compact frontier $\partial \Omega$,
receding centers $z_n$ whose unit balls meet $\Omega$ eventually satisfy $B_R(z_n) \subseteq \Omega$
for every radius $R$. -/
theorem eventually_ball_subset_of_compactFrontier {N : ℕ} {Omega : Opens ℝ^[N]}
    (hΩ : IsCompactFrontierOpenDomain (Omega : Set ℝ^[N])) {z : ℕ → ℝ^[N]}
    (hz : Tendsto (fun n ↦ ‖z n‖) atTop atTop)
    (hne : ∀ᶠ n in atTop, (ball (z n) 1 ∩ (Omega : Set ℝ^[N])).Nonempty) :
    ∀ R : ℝ, ∀ᶠ n in atTop, ball (z n) R ⊆ (Omega : Set ℝ^[N]) := by
  refine (hΩ.isCompact_frontier.isBounded.subset_ball (0 : ℝ^[N])).elim fun R₀ hR₀ ↦ ?_
  intro R
  let S : ℝ := max R 1
  filter_upwards [hz.eventually_gt_atTop (max R₀ 0 + S + 1), hne] with n hzn hnen
  have hsub_union : ball (z n) S ⊆ (Omega : Set ℝ^[N]) ∪ (closure (Omega : Set ℝ^[N]))ᶜ := by
    intro x hx
    by_cases hxΩ : x ∈ (Omega : Set ℝ^[N])
    · exact Or.inl hxΩ
    · right
      intro hxcl
      have hxfr : x ∈ frontier (Omega : Set ℝ^[N]) :=
        ⟨hxcl, by rwa [Omega.isOpen.interior_eq]⟩
      have hxR₀ : ‖x‖ < R₀ := mem_ball_zero_iff.mp (hR₀ hxfr)
      have hxz : ‖x - z n‖ < S := by simpa only [mem_ball, dist_eq_norm] using hx
      have htri : ‖z n‖ - ‖x‖ ≤ ‖x - z n‖ :=
        (norm_sub_norm_le (z n) x).trans_eq (norm_sub_rev (z n) x)
      linarith [le_max_left R₀ 0]
  have hneS : (ball (z n) S ∩ (Omega : Set ℝ^[N])).Nonempty :=
    hnen.mono (inter_subset_inter_left _ (ball_subset_ball (le_max_right R 1)))
  have hdisj : Disjoint (Omega : Set ℝ^[N]) (closure (Omega : Set ℝ^[N]))ᶜ :=
    disjoint_compl_right_iff_subset.mpr subset_closure
  have hS : ball (z n) S ⊆ (Omega : Set ℝ^[N]) :=
    (convex_ball (z n) S).isPreconnected.subset_left_of_subset_union
      Omega.isOpen isClosed_closure.isOpen_compl hdisj hsub_union hneS
  exact (ball_subset_ball (le_max_left R 1)).trans hS

private def ofTestFuncTop {N : ℕ} (φ : 𝓓(⊤Ω[N], ℝ)) : H₀¹(⊤Ω[N]) :=
  ⟨W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 φ,
    W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := volume) (p := 2) φ⟩

private lemma exists_ofTestFuncTop_approx {N : ℕ} (u : H₀¹(⊤Ω[N])) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : 𝓓(⊤Ω[N], ℝ), ‖u - ofTestFuncTop φ‖ < δ := by
  have hdense := W1p.denseRange_ofTestFunctionₗ_top (E := ℝ^[N]) (mu := volume) (p := 2)
    (by norm_num)
  have hex := Metric.mem_closure_range_iff.mp (hdense (u : H¹(⊤Ω[N]))) δ hδ
  refine ⟨hex.choose, ?_⟩
  have hdist : ‖u - ofTestFuncTop hex.choose‖ =
      dist (u : H¹(⊤Ω[N])) (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 hex.choose) :=
    (Submodule.norm_coe (u - ofTestFuncTop hex.choose)).symm.trans <|
      (congrArg norm (Submodule.coe_sub _ u (ofTestFuncTop hex.choose))).trans
        (dist_eq_norm (u : H¹(⊤Ω[N])) (ofTestFuncTop hex.choose : H¹(⊤Ω[N]))).symm
  exact hdist.trans_lt hex.choose_spec

private def shiftTestFunc {N : ℕ} (Omega : Opens ℝ^[N]) (φ : 𝓓(⊤Ω[N], ℝ)) {R : ℝ}
    (hsupp : tsupport (φ : ℝ^[N] → ℝ) ⊆ ball (0 : ℝ^[N]) R) (y : ℝ^[N])
    (hball : ball y R ⊆ (Omega : Set ℝ^[N])) : 𝓓(Omega, ℝ) where
  toFun x := φ (x - y)
  contDiff' := φ.contDiff.comp (contDiff_id.sub contDiff_const)
  hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight y)
  tsupport_subset' x hx := by
    have hcl : tsupport (fun t : ℝ^[N] ↦ φ (t - y)) ⊆
        (fun t : ℝ^[N] ↦ t - y) ⁻¹' tsupport (φ : ℝ^[N] → ℝ) :=
      (continuous_id.sub continuous_const).closure_preimage_subset
        (Function.support (φ : ℝ^[N] → ℝ))
    have hxy : x - y ∈ ball (0 : ℝ^[N]) R := hsupp (hcl hx)
    exact hball (by simpa only [mem_ball, dist_eq_norm, sub_zero] using hxy)

private def shiftTestFuncH0 {N : ℕ} (Omega : Opens ℝ^[N]) (φ : 𝓓(⊤Ω[N], ℝ)) {R : ℝ}
    (hsupp : tsupport (φ : ℝ^[N] → ℝ) ⊆ ball (0 : ℝ^[N]) R) (y : ℝ^[N])
    (hball : ball y R ⊆ (Omega : Set ℝ^[N])) : H₀¹(Omega) :=
  ⟨W1p.ofTestFunctionₗ volume Omega 2 (shiftTestFunc Omega φ hsupp y hball),
    W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := volume) (Omega := Omega) (p := 2) _⟩

private lemma extendByZeroL_shiftTestFuncH0 {N : ℕ} (Omega : Opens ℝ^[N]) (φ : 𝓓(⊤Ω[N], ℝ))
    {R : ℝ} (hsupp : tsupport (φ : ℝ^[N] → ℝ) ⊆ ball (0 : ℝ^[N]) R) (y : ℝ^[N])
    (hball : ball y R ⊆ (Omega : Set ℝ^[N])) :
    W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (shiftTestFuncH0 Omega φ hsupp y hball) =
      W1p0.translateUniv y (ofTestFuncTop φ) := by
  refine W1p0.ext_value (p := 2) (Lp.ext ?_)
  simp only [Opens.coe_top, Measure.restrict_univ]
  have h1 := W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2)
    (shiftTestFuncH0 Omega φ hsupp y hball)
  have h2 := (ae_restrict_iff' Omega.isOpen.measurableSet).mp
    (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega) (p := 2)
      (shiftTestFunc Omega φ hsupp y hball))
  have h3 := W1p0.value_translateUniv_ae y (ofTestFuncTop φ)
  have h4 := (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp
    (W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  have hlhs : W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N])
      (shiftTestFuncH0 Omega φ hsupp y hball) : H¹(⊤Ω[N])) x = φ (x - y) := by
    rw [hx1]
    by_cases hxΩ : x ∈ (Omega : Set ℝ^[N])
    · rw [indicator_of_mem hxΩ]
      exact hx2 hxΩ
    · rw [indicator_of_notMem hxΩ]
      symm
      refine image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (hball ?_)
      simpa only [mem_ball, dist_eq_norm, sub_zero] using hsupp hm
  exact hlhs.trans (hx3.trans hx4).symm

private def buildMonoCutoffs (N₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => N₀ 0
  | m + 1 => max (buildMonoCutoffs N₀ m + 1) (N₀ (m + 1))

private lemma strictMono_buildMonoCutoffs (N₀ : ℕ → ℕ) : StrictMono (buildMonoCutoffs N₀) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma le_buildMonoCutoffs (N₀ : ℕ → ℕ) : ∀ m, N₀ m ≤ buildMonoCutoffs N₀ m
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

private lemma dist_norm_zero {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    dist ‖x‖ 0 = ‖x‖ := by
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg x)]

/-- Strong $H^1(\mathbb{R}^N)$ approximation of receding whole-space translates $T_{z_n} w$ by
zero-extensions from $H_0^1(\Omega)$ whenever $B_R(z_n) \subseteq \Omega$ eventually for every
radius $R$. -/
theorem exists_approx_translateUniv_extendByZeroL {N : ℕ} {Omega : Opens ℝ^[N]}
    {z : ℕ → ℝ^[N]} (hball : ∀ R : ℝ, ∀ᶠ n in atTop, ball (z n) R ⊆ (Omega : Set ℝ^[N]))
    (w : H₀¹(⊤Ω[N])) :
    ∃ v : ℕ → H₀¹(Omega),
      Tendsto (fun n ↦ ‖W1p0.translateUniv (z n) w -
        W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (v n)‖) atTop (𝓝 0) := by
  have happrox : ∀ m : ℕ, ∃ φ : 𝓓(⊤Ω[N], ℝ), ‖w - ofTestFuncTop φ‖ < 1 / ((m : ℝ) + 1) :=
    fun m ↦ exists_ofTestFuncTop_approx w (by positivity)
  choose φ hφ using happrox
  choose R hR using fun m ↦ (φ m).hasCompactSupport.isBounded.subset_ball (0 : ℝ^[N])
  choose N₀ hN₀ using fun m ↦ eventually_atTop.mp (hball (R m))
  let M : ℕ → ℕ := buildMonoCutoffs N₀
  have hM_mono : StrictMono M := strictMono_buildMonoCutoffs N₀
  have hM_ball : ∀ m n, M m ≤ n → ball (z n) (R m) ⊆ (Omega : Set ℝ^[N]) :=
    fun m n hmn ↦ hN₀ m n ((le_buildMonoCutoffs N₀ m).trans hmn)
  let S : ℕ → Finset ℕ := fun n ↦ (Finset.range (n + 1)).filter (fun m ↦ M m ≤ n)
  have hS_ne : ∀ n, M 0 ≤ n → (S n).Nonempty := fun n hn ↦
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), hn⟩⟩
  let v : ℕ → H₀¹(Omega) := fun n ↦
    if h : M 0 ≤ n then
      let m := (S n).max' (hS_ne n h)
      have hm : M m ≤ n := (Finset.mem_filter.mp (Finset.max'_mem (S n) (hS_ne n h))).2
      shiftTestFuncH0 Omega (φ m) (hR m) (z n) (hM_ball m n hm)
    else 0
  refine ⟨v, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hm₀_ex := exists_nat_one_div_lt hε
  let m₀ : ℕ := hm₀_ex.choose
  have hm₀ : 1 / ((m₀ : ℝ) + 1) < ε := hm₀_ex.choose_spec
  refine ⟨M m₀, fun n hn ↦ ?_⟩
  have hM0n : M 0 ≤ n := (hM_mono.monotone (Nat.zero_le m₀)).trans hn
  have hm₀_mem : m₀ ∈ S n := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hM_mono.id_le m₀).trans hn)), hn⟩
  let m := (S n).max' (hS_ne n hM0n)
  have hm₀_le : m₀ ≤ m := Finset.le_max' (S n) m₀ hm₀_mem
  have hv_eq : W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (v n) =
      W1p0.translateUniv (z n) (ofTestFuncTop (φ m)) := by
    dsimp [v]
    simp only [hM0n, ↓reduceDIte]
    exact extendByZeroL_shiftTestFuncH0 Omega (φ m) (hR m) (z n) _
  have hsub_eq : W1p0.translateUniv (z n) w -
        W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (v n) =
      W1p0.translateUniv (z n) (w - ofTestFuncTop (φ m)) :=
    (congrArg (W1p0.translateUniv (z n) w - ·) hv_eq).trans (map_sub _ _ _).symm
  have hdist : dist ‖W1p0.translateUniv (z n) w -
        W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (v n)‖ 0 =
      ‖w - ofTestFuncTop (φ m)‖ :=
    (dist_norm_zero _).trans ((congrArg norm hsub_eq).trans (LinearIsometryEquiv.norm_map _ _))
  have hfrac : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((m₀ : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm₀_le)
  exact hdist.trans_lt (((hφ m).trans_le hfrac).trans hm₀)

private lemma eq_zero_of_abs_le_mul_lt {r K d : ℝ} (hK : 0 < K) (h1 : |r| ≤ K * d)
    (h2 : d < |r| / K) : r = 0 := by
  by_contra hne
  have hlt : K * d < |r| := (mul_lt_mul_of_pos_left h2 hK).trans_eq (mul_div_cancel₀ _ hK.ne')
  linarith

private lemma eq_of_add_zero_sub_eq_zero {a b c : ℝ} (h : a + b - c = 0) :
    a + b + 0 = c := by
  linarith

/-- Passage to the autonomous whole-space limit equation $-\Delta w + \lambda w = |w|^{p-2} w$
along a recentered sequence $T_{-z_n} v_n \rightharpoonup w$ (and a.e.) whose domain-tested
autonomous residuals vanish in $(H_0^1(\Omega))^*$. -/
theorem isAutonomousLimitSol_of_translate_weak_ae {N : ℕ} {Omega : Opens ℝ^[N]}
    {p lam : ℝ} (hp : IsEnergySubcritical N p)
    {z : ℕ → ℝ^[N]} (hball : ∀ R : ℝ, ∀ᶠ n in atTop, ball (z n) R ⊆ (Omega : Set ℝ^[N]))
    {v : ℕ → H₀¹(⊤Ω[N])} {w : H₀¹(⊤Ω[N])}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (W1p0.translateUniv (-z n) (v n))) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) w)))
    (hae : ∀ᵐ x ∂volume,
      Tendsto (fun n ↦ W1p.value (W1p0.translateUniv (-z n) (v n) : H¹(⊤Ω[N])) x) atTop
        (𝓝 (W1p.value (w : H¹(⊤Ω[N])) x)))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hres : ∀ (n : ℕ) (ψ : H₀¹(Omega)),
      |autonomousResidual p lam (v n) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ)| ≤
        ε n * ‖ψ‖) :
    IsAutonomousLimitSol p lam w := by
  have htest : ∀ φ : 𝓓(⊤Ω[N], ℝ), autonomousResidual p lam w (ofTestFuncTop φ) = 0 := by
    intro φ
    have hR_ex := φ.hasCompactSupport.isBounded.subset_ball (0 : ℝ^[N])
    let R : ℝ := hR_ex.choose
    have hR := hR_ex.choose_spec
    have hlim_lin := tendsto_value_and_gradient_inner_of_weak hw (ofTestFuncTop φ)
    have hlim_nem := nemytskii_weak_tendsto hp hw hae (ofTestFuncTop φ)
    have hlim : Tendsto (fun n ↦
        autonomousResidual p lam (W1p0.translateUniv (-z n) (v n)) (ofTestFuncTop φ)) atTop
        (𝓝 (autonomousResidual p lam w (ofTestFuncTop φ))) :=
      (autonomousResidual_def p lam w (ofTestFuncTop φ)).symm ▸
        (((hlim_lin.2.add (hlim_lin.1.const_mul lam)).sub hlim_nem).congr fun n ↦
          (autonomousResidual_def p lam (W1p0.translateUniv (-z n) (v n)) (ofTestFuncTop φ)).symm)
    have hbound : ∀ᶠ n in atTop,
        |autonomousResidual p lam (W1p0.translateUniv (-z n) (v n)) (ofTestFuncTop φ)| ≤
          ε n * ‖ofTestFuncTop φ‖ := by
      filter_upwards [hball R] with n hbn
      let ψn : H₀¹(Omega) := shiftTestFuncH0 Omega φ hR (z n) hbn
      have hext : W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψn =
          W1p0.translateUniv (z n) (ofTestFuncTop φ) :=
        extendByZeroL_shiftTestFuncH0 Omega φ hR (z n) hbn
      have hnorm : ‖ψn‖ = ‖ofTestFuncTop φ‖ :=
        (W1p0.norm_extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψn).symm.trans <|
          (congrArg norm hext).trans (LinearIsometryEquiv.norm_map _ _)
      have heq : autonomousResidual p lam (W1p0.translateUniv (-z n) (v n)) (ofTestFuncTop φ) =
          autonomousResidual p lam (v n) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψn) :=
        (autonomousResidual_translateUniv_neg p lam (z n) (v n) (ofTestFuncTop φ)).trans
          (congrArg (autonomousResidual p lam (v n)) hext.symm)
      exact (congrArg abs heq).trans_le ((hres n ψn).trans_eq (congrArg (ε n * ·) hnorm))
    have hzero : Tendsto (fun n ↦
        autonomousResidual p lam (W1p0.translateUniv (-z n) (v n)) (ofTestFuncTop φ)) atTop
        (𝓝 0) :=
      squeeze_zero_norm' hbound (by simpa only [zero_mul] using hε.mul_const ‖ofTestFuncTop φ‖)
    exact tendsto_nhds_unique hlim hzero
  have hres_ex := exists_autonomousResidual_bound hp lam
  let C_res : ℝ := hres_ex.choose
  have hC_res : 0 ≤ C_res := hres_ex.choose_spec.1
  have hres_bd := hres_ex.choose_spec.2
  have hnem_all := (nemytskii_integrable_and_bound hp).choose_spec.2
  refine isAutonomousLimitSol_iff.mpr (isWeakSchrodingerSol_iff.mpr fun η ↦ ?_)
  refine ⟨by simp only [Pi.zero_apply, zero_mul]; exact integrable_zero ℝ^[N] ℝ _,
    by simpa only [Opens.coe_top, Measure.restrict_univ] using (hnem_all w η).1, ?_⟩
  have hres0 : autonomousResidual p lam w η = 0 := by
    by_contra hne
    have hpos : 0 < |autonomousResidual p lam w η| := abs_pos.mpr hne
    let K : ℝ := ‖w‖ + |lam| * ‖w‖ + C_res * ‖w‖ ^ (p - 1) + 1
    have hK : 0 < K := by dsimp [K]; positivity
    have happrox := exists_ofTestFuncTop_approx η (div_pos hpos hK)
    let φ : 𝓓(⊤Ω[N], ℝ) := happrox.choose
    have hφ : ‖η - ofTestFuncTop φ‖ < |autonomousResidual p lam w η| / K := happrox.choose_spec
    have hsub : autonomousResidual p lam w η = autonomousResidual p lam w (η - ofTestFuncTop φ) :=
      (sub_zero _).symm.trans <|
        (congrArg (autonomousResidual p lam w η - ·) (htest φ).symm).trans
          (autonomousResidual_sub_right hp w η (ofTestFuncTop φ)).symm
    have hle : |autonomousResidual p lam w η| ≤ K * ‖η - ofTestFuncTop φ‖ :=
      (congrArg abs hsub).trans_le <|
        (hres_bd w (η - ofTestFuncTop φ)).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    exact hne (eq_zero_of_abs_le_mul_lt hK hle hφ)
  simp only [Opens.coe_top, setIntegral_univ, Pi.zero_apply, zero_mul, integral_zero]
  exact eq_of_add_zero_sub_eq_zero ((autonomousResidual_def p lam w η).symm.trans hres0)

end DomainShifting

/-! ### Energy-norm gap and Palais--Smale boundedness -/

section GapAndBoundedness

private lemma c_lam_sq_le {lam v g n : ℝ} (hn : n ^ 2 = v + g) (hv : 0 ≤ v) (hg : 0 ≤ g) :
    min 1 lam * n ^ 2 ≤ g + lam * v := by
  rw [hn, mul_add]
  have h1 : min 1 lam * v ≤ lam * v := mul_le_mul_of_nonneg_right (min_le_right 1 lam) hv
  have h2 : min 1 lam * g ≤ 1 * g := mul_le_mul_of_nonneg_right (min_le_left 1 lam) hg
  linarith

private lemma gap_algebra {c_lam C₁ p g v n I : ℝ}
    (hc : 0 < c_lam) (hC₁ : 0 < C₁) (hp2 : 2 < p) (hn : 0 < n)
    (hlow : c_lam * n ^ 2 ≤ g + v) (hneh : g + v = I) (hup : I ≤ C₁ * n ^ p) :
    (c_lam / C₁) ^ (2 / (p - 2)) ≤ n ^ 2 := by
  have hp_sub : 0 < p - 2 := by linarith
  have hpow : n ^ p = n ^ 2 * n ^ (p - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hn, add_sub_cancel]
  have hineq : c_lam * n ^ 2 ≤ C₁ * n ^ 2 * n ^ (p - 2) := by
    calc c_lam * n ^ 2 ≤ g + v := hlow
      _ = I := hneh
      _ ≤ C₁ * n ^ p := hup
      _ = C₁ * n ^ 2 * n ^ (p - 2) := by rw [hpow, mul_assoc]
  have hdiv : c_lam / C₁ ≤ n ^ (p - 2) := by
    rw [div_le_iff₀ hC₁]
    have hmul : c_lam * n ^ 2 ≤ (n ^ (p - 2) * C₁) * n ^ 2 := by linarith
    exact le_of_mul_le_mul_right hmul (pow_pos hn 2)
  have hrpow := Real.rpow_le_rpow (div_pos hc hC₁).le hdiv (div_pos two_pos hp_sub).le
  have hrhs : (n ^ (p - 2)) ^ (2 / (p - 2)) = n ^ 2 := by
    rw [← Real.rpow_mul hn.le, mul_div_cancel₀ 2 hp_sub.ne', Real.rpow_two]
  exact hrpow.trans_eq hrhs

/-- Uniform positive lower bound on `‖w‖²` for every nontrivial autonomous whole-space solution
of `-Δw + λw = |w|^{p-2} w` at positive frequency `λ > 0`. -/
theorem exists_norm_sq_pos_of_isAutonomousLimitSol {N : ℕ} {p lam : ℝ}
    (hp : IsEnergySubcritical N p) (hlam : 0 < lam) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ w : H₀¹(⊤Ω[N]), w ≠ 0 → IsAutonomousLimitSol p lam w → γ₀ ≤ ‖w‖ ^ 2 := by
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  have hglob_ex := exists_global_sobolev_rpow_le hp
  let C₀ : ℝ := hglob_ex.choose
  have hglob := hglob_ex.choose_spec.2
  let c_lam : ℝ := min 1 lam
  have hc_lam : 0 < c_lam := lt_min one_pos hlam
  let C₁ : ℝ := max C₀ 1
  have hC₁ : 0 < C₁ := lt_of_lt_of_le one_pos (le_max_right C₀ 1)
  refine ⟨(c_lam / C₁) ^ (2 / (p - 2)), Real.rpow_pos_of_pos (div_pos hc_lam hC₁) _,
    fun w hw_ne hsol ↦ ?_⟩
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hneh := ((isAutonomousLimitSol_iff.mp hsol).nehari_eq hp2).2.2
  simp only [Opens.coe_top, setIntegral_univ, Pi.zero_apply, zero_mul, integral_zero,
    add_zero] at hneh
  have hlow : c_lam * ‖w‖ ^ 2 ≤ ‖W1p.gradient (w : H¹(⊤Ω[N]))‖ ^ 2 +
      lam * ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 :=
    c_lam_sq_le (W1p0.norm_sq_eq w) (sq_nonneg _) (sq_nonneg _)
  have hup : (∫ x, |W1p.value (w : H¹(⊤Ω[N])) x| ^ p) ≤ C₁ * ‖w‖ ^ p :=
    (hglob w).2.2.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1)
      (Real.rpow_nonneg hw_pos.le p))
  exact gap_algebra hc_lam hC₁ hp2 hw_pos hlow hneh hup

private lemma quad_bound_of_le_add {a b B x : ℝ} (ha : 0 < a)
    (hx : 0 ≤ x) (hle : a * x ^ 2 ≤ B + b * x) :
    x ≤ max (2 * b / a) (Real.sqrt (2 * B / a)) := by
  by_cases h1 : x ≤ 2 * b / a
  · exact h1.trans (le_max_left _ _)
  · push Not at h1
    have hbx : b * x ≤ (a / 2) * x ^ 2 := by
      have hmul : 2 * b < x * a := (div_lt_iff₀ ha).mp h1
      nlinarith
    have hsq : x ^ 2 ≤ 2 * B / a := by
      rw [le_div_iff₀ ha]
      linarith
    have hrt : x ≤ Real.sqrt (2 * B / a) :=
      (Real.sqrt_sq hx).symm.trans_le (Real.sqrt_le_sqrt hsq)
    exact hrt.trans (le_max_right _ _)

private lemma ps_quad_alg {p lam c_bd G V2 I_p I_V n εn : ℝ}
    (hp2 : 2 < p) (hlam : 0 < lam) (hn_nn : 0 ≤ n) (hIV_nn : 0 ≤ I_V) (hεn : εn ≤ 1)
    (hlow : min 1 lam * n ^ 2 ≤ G + lam * V2)
    (hact : (1 / 2 : ℝ) * G + (1 / 2 : ℝ) * I_V - (1 / p) * I_p + (lam / 2) * V2 ≤ c_bd)
    (hres : |G + lam * V2 + I_V - I_p| ≤ εn * n) :
    n ≤ max (2 * (1 / p) / (((1 / 2 : ℝ) - 1 / p) * min 1 lam))
      (Real.sqrt (2 * c_bd / (((1 / 2 : ℝ) - 1 / p) * min 1 lam))) := by
  have hp0 : 0 < p := by linarith
  have hα : 0 < (1 / 2 : ℝ) - 1 / p := by
    have : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt two_pos hp2
    linarith
  have hc_lam : 0 < min 1 lam := lt_min one_pos hlam
  have ha : 0 < ((1 / 2 : ℝ) - 1 / p) * min 1 lam := mul_pos hα hc_lam
  have hres_lb : -n ≤ G + lam * V2 + I_V - I_p := by
    have h1 := (abs_le.mp hres).1
    have h2 : εn * n ≤ 1 * n := mul_le_mul_of_nonneg_right hεn hn_nn
    linarith
  have hmul : (1 / p) * (-n) ≤ (1 / p) * (G + lam * V2 + I_V - I_p) :=
    mul_le_mul_of_nonneg_left hres_lb (one_div_nonneg.mpr hp0.le)
  have hcomb : ((1 / 2 : ℝ) - 1 / p) * (G + lam * V2 + I_V) ≤ c_bd + (1 / p) * n := by
    linarith
  have hstep : (((1 / 2 : ℝ) - 1 / p) * min 1 lam) * n ^ 2 ≤
      ((1 / 2 : ℝ) - 1 / p) * (G + lam * V2 + I_V) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hα.le
  exact quad_bound_of_le_add ha hn_nn (hstep.trans hcomb)

private lemma res_four_congr {lam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    a₁ + lam * b₁ + c₁ - d₁ = a₂ + lam * b₂ + c₂ - d₂ := by
  rw [ha, hb, hc, hd]

/-- Every weak Palais--Smale sequence for `schrodingerAction` at positive frequency
`λ > 0` with an admissible (hence a.e. nonnegative) potential is uniformly bounded in
`H₀¹(Ω)`. -/
theorem exists_norm_le_of_isWeakPalaisSmaleSeq {N : ℕ} {Omega : Opens ℝ^[N]}
    {p lam c : ℝ} (hp : IsEnergySubcritical N p) (hlam : 0 < lam)
    {q : ℝ≥0∞} {V : ℝ^[N] → ℝ} (hV : IsAdmissiblePotential q V)
    {u : ℕ → H₀¹(Omega)} (hu : IsWeakPalaisSmaleSeq Omega p lam c V u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖u n‖ ≤ M := by
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  have hV_nn : ∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]), 0 ≤ V x :=
    ae_restrict_of_ae (isAdmissiblePotential_iff.mp hV).2.2.2.1
  have hu' := isWeakPalaisSmaleSeq_iff.mp hu
  let ε : ℕ → ℝ := hu'.2.choose
  have hε : Tendsto ε atTop (𝓝 0) := hu'.2.choose_spec.1
  have hres := hu'.2.choose_spec.2
  have hev_c : ∀ᶠ n in atTop, schrodingerAction Omega p lam V (u n) ≤ |c| + 1 := by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hu'.1 1 one_pos)] with n hn
    rw [Real.dist_eq] at hn
    linarith [(abs_sub_le_iff.mp hn.le).1, le_abs_self c]
  have hev_ε : ∀ᶠ n in atTop, ε n ≤ 1 := by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hε 1 one_pos)] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact (le_abs_self (ε n)).trans hn.le
  let a : ℝ := ((1 / 2 : ℝ) - 1 / p) * min 1 lam
  let M₁ : ℝ := max (2 * (1 / p) / a) (Real.sqrt (2 * (|c| + 1) / a))
  have hev_bd : ∀ᶠ n in atTop, ‖u n‖ ≤ M₁ := by
    filter_upwards [hev_c, hev_ε] with n hcn hεn
    have hV_ae : (fun x ↦ V x * W1p.value (u n : H¹(Omega)) x * W1p.value (u n : H¹(Omega)) x)
        =ᵐ[volume.restrict Omega] fun x ↦ V x * (W1p.value (u n : H¹(Omega)) x) ^ 2 :=
      Eventually.of_forall fun _ ↦ by dsimp only; ring
    have hres_eq : ⟪W1p.gradient (u n : H¹(Omega)), W1p.gradient (u n : H¹(Omega))⟫_ℝ +
          lam * ⟪W1p.value (u n : H¹(Omega)), W1p.value (u n : H¹(Omega))⟫_ℝ +
          (∫ x in Omega, V x * W1p.value (u n : H¹(Omega)) x * W1p.value (u n : H¹(Omega)) x) -
          (∫ x in Omega, |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
            W1p.value (u n : H¹(Omega)) x * W1p.value (u n : H¹(Omega)) x) =
        ‖W1p.gradient (u n : H¹(Omega))‖ ^ 2 + lam * ‖W1p.value (u n : H¹(Omega))‖ ^ 2 +
          (∫ x in Omega, V x * (W1p.value (u n : H¹(Omega)) x) ^ 2) -
          ∫ x in Omega, |W1p.value (u n : H¹(Omega)) x| ^ p :=
      res_four_congr (real_inner_self_eq_norm_sq _) (real_inner_self_eq_norm_sq _)
        (integral_congr_ae hV_ae) (integral_nem_self_eq hp2 _)
    have hres_n := (congrArg abs hres_eq).symm.trans_le (hres n (u n)).2.2
    have hact_eq : (1 / 2 : ℝ) * ‖W1p.gradient (u n : H¹(Omega))‖ ^ 2 +
          (1 / 2 : ℝ) * (∫ x in Omega, V x * (W1p.value (u n : H¹(Omega)) x) ^ 2) -
          (1 / p) * (∫ x in Omega, |W1p.value (u n : H¹(Omega)) x| ^ p) +
          (lam / 2) * ‖W1p.value (u n : H¹(Omega))‖ ^ 2 =
        schrodingerAction Omega p lam V (u n) :=
      ((congrArg (· + (lam / 2) * ‖W1p.value (u n : H¹(Omega))‖ ^ 2)
        (schrodingerEnergy_def Omega p V (u n)).symm).trans
        (schrodingerAction_def Omega p lam V (u n)).symm)
    have hV_int_nn : 0 ≤ ∫ x in Omega, V x * (W1p.value (u n : H¹(Omega)) x) ^ 2 :=
      integral_nonneg_of_ae (hV_nn.mono fun x hx ↦ mul_nonneg hx (sq_nonneg _))
    have hlow : min 1 lam * ‖u n‖ ^ 2 ≤ ‖W1p.gradient (u n : H¹(Omega))‖ ^ 2 +
        lam * ‖W1p.value (u n : H¹(Omega))‖ ^ 2 :=
      c_lam_sq_le (W1p0.norm_sq_eq (u n)) (sq_nonneg _) (sq_nonneg _)
    exact ps_quad_alg hp2 hlam (norm_nonneg (u n)) hV_int_nn hεn hlow
      (hact_eq.trans_le hcn) hres_n
  have hN_ex := eventually_atTop.mp hev_bd
  let N₀ : ℕ := hN_ex.choose
  have hN₀ := hN_ex.choose_spec
  let M : ℝ := max M₁ 0 + ∑ i ∈ Finset.range N₀, ‖u i‖
  refine ⟨M, add_nonneg (le_max_right M₁ 0) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · exact (hN₀ n hn).trans ((le_max_left M₁ 0).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
  · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr (lt_of_not_ge hn)
    have hle : ‖u n‖ ≤ ∑ i ∈ Finset.range N₀, ‖u i‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hmem
    exact hle.trans (le_add_of_nonneg_left (le_max_right M₁ 0))

end GapAndBoundedness

end SemilinearEllipticSplitting.DomainShift
