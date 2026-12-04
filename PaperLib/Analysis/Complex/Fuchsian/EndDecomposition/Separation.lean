/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.Fuchsian.EndDecomposition.CuspSeparation
public import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-!
# Hyperbolic Funnel-End Classification and Full Level-Set Separation Interface

This module completes the classification of complementary components `Ω` of
`(closure (coreComponent F c))ᶜ` along regular level curves `Set.range (flow p)`
(`p ∈ frontier (coreComponent F c)`, minimal return time `T > 0`, deck element `g ∈ Γ` with
`flow p T = g • p.1`) for a finitely generated, discrete, torsion-free, non-abelian Fuchsian
group `Γ ≤ PSL(2, ℝ)`, and re-exports the bounded-disc and parabolic-cusp cases from
`PaperLib.Analysis.Complex.Fuchsian.EndDecomposition.CuspSeparation`:

* **Case 1 (`g = 1`) — Bounded disc component**: `Fuchsian.compact_closure_of_return_eq_one`
  (re-exported from `CuspSeparation`).
* **Case 2 (`g ≠ 1` parabolic) — Cusp end**: `Fuchsian.cusp_region_of_isParabolic`
  (re-exported from `CuspSeparation`).
* **Case 3 (`g ≠ 1` hyperbolic) — Funnel end (`funnel_region_of_conj_dilation`)**:
  given `s₀ * g * s₀⁻¹ = dilation ℓ` (`ℓ > 0`), up to replacing `(g, s₀)` with
  `(g⁻¹, TauCeti.pslS * s₀)`, the funnel-to-annulus map
  `φ(z) = funnelToAnnulus (Real.exp ℓ) (s • z)` maps `flow p` to a `C^1` planar Jordan curve
  enclosing `0`, places `φ '' coreComponent F c` outside `filledHull J`, gives
  `frontier Ω = Set.range (flow p)`, `{h : Γ | h • Ω = Ω} = Subgroup.zpowers g`, and yields
  `θ₁ ∈ (0, π)` and compact `K_band ⊆ ℍ` with `{z : ℍ | ((s • z : ℍ) : ℂ).arg < θ₁} ⊆ Ω` and
  every `z ∈ Ω` lying either in that angular sector or in `Subgroup.zpowers g • K_band`.

## Main declarations

* `Fuchsian.funnel_region_of_conj_dilation` — Case 3 (`g ≠ 1` hyperbolic): `funnelToAnnulus`
  Jordan separation, cyclic stabilizer, open angular sector inclusion, and compact band
  decomposition.

## Source correspondence

* Hyperbolic funnel-end classification and unified separation entrypoint for regular level curves
  of finitely generated discrete torsion-free non-abelian Fuchsian groups, supporting
  `PaperLib.Analysis.Complex.Fuchsian.EndDecomposition`.
-/

public section

noncomputable section

open Bornology Complex Filter Matrix.ProjectiveSpecialLinearGroup MulAction Set
open TauCeti Topology UpperHalfPlane
open scoped ContDiff MatrixGroups NNReal Pointwise

namespace Fuchsian

/-! ### Hyperbolic Funnel End and Angular Sector Decomposition -/

/-- For a torsion-free non-abelian group `Γ ≤ PSL(2, ℝ)` and `s : PSL(2, ℝ)`, there exists
`h ∈ Γ` whose conjugate `k = s * h * s⁻¹` neither fixes `(0, ∞)` nor swaps `(0, ∞)`.
Consequently, either `k • ∞ ∈ (ℝ \ {0})` or `k • 0 ∈ (ℝ \ {0})`. -/
private lemma exists_mem_conj_not_preserve_zero_infty {Γ : Subgroup PSL(2, ℝ)}
    [IsMulTorsionFree Γ] (h_nonab : ∃ a b : Γ, ¬ Commute a b) (s : PSL(2, ℝ)) :
    ∃ h : Γ,
      let k : PSL(2, ℝ) := s * (h : PSL(2, ℝ)) * s⁻¹
      (∃ x : ℝ, x ≠ 0 ∧ k • (OnePoint.infty : OnePoint ℝ) = (x : OnePoint ℝ)) ∨
      (∃ y : ℝ, y ≠ 0 ∧ k • ((0 : ℝ) : OnePoint ℝ) = (y : OnePoint ℝ)) := by
  obtain ⟨h, hh⟩ : ∃ h : Γ,
      ¬ ((s * (h : PSL(2, ℝ)) * s⁻¹) • ((0 : ℝ) : OnePoint ℝ) = (0 : ℝ) ∧
         (s * (h : PSL(2, ℝ)) * s⁻¹) • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty) := by
    by_contra hall
    push Not at hall
    obtain ⟨a, b, hab⟩ := h_nonab
    obtain ⟨ta, hta⟩ := TauCeti.UpperHalfPlane.exists_eq_dilation_of_smul_zero_of_smul_infty
      (hall a).1 (hall a).2
    obtain ⟨tb, htb⟩ := TauCeti.UpperHalfPlane.exists_eq_dilation_of_smul_zero_of_smul_infty
      (hall b).1 (hall b).2
    have hcomm : s * (a : PSL(2, ℝ)) * s⁻¹ * (s * (b : PSL(2, ℝ)) * s⁻¹) =
        s * (b : PSL(2, ℝ)) * s⁻¹ * (s * (a : PSL(2, ℝ)) * s⁻¹) := by
      rw [hta, htb, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        ← Matrix.SpecialLinearGroup.dilation_add, ← Matrix.SpecialLinearGroup.dilation_add,
        add_comm]
    apply hab
    apply Subtype.ext
    have hconj_ab : (MulAut.conj s) ((a : PSL(2, ℝ)) * b) =
        (MulAut.conj s) ((b : PSL(2, ℝ)) * a) := by
      simpa [MulAut.conj_apply, mul_assoc] using hcomm
    exact (MulAut.conj s).injective hconj_ab
  refine ⟨h, ?_⟩
  let k : PSL(2, ℝ) := s * (h : PSL(2, ℝ)) * s⁻¹
  change (∃ x : ℝ, x ≠ 0 ∧ k • (OnePoint.infty : OnePoint ℝ) = (x : OnePoint ℝ)) ∨
    (∃ y : ℝ, y ≠ 0 ∧ k • ((0 : ℝ) : OnePoint ℝ) = (y : OnePoint ℝ))
  rcases eq_or_ne (k • (OnePoint.infty : OnePoint ℝ)) OnePoint.infty with h_inf | h_ne_inf
  · right
    have hk0_ne_0 : k • ((0 : ℝ) : OnePoint ℝ) ≠ ((0 : ℝ) : OnePoint ℝ) := fun h0 ↦ hh ⟨h0, h_inf⟩
    have hk0_ne_inf : k • ((0 : ℝ) : OnePoint ℝ) ≠ OnePoint.infty := by
      intro h0_inf
      have h0eq := (MulAction.injective k) (h0_inf.trans h_inf.symm)
      exact OnePoint.coe_ne_infty (0 : ℝ) h0eq
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp hk0_ne_inf
    refine ⟨y, fun hy0 ↦ hk0_ne_0 (by rw [← hy, hy0]), hy.symm⟩
  · obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.mp h_ne_inf
    by_cases hx0 : x = 0
    · right
      have hk_inf_0 : k • (OnePoint.infty : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
        rw [← hx, hx0]
      have hk0_ne_0 : k • ((0 : ℝ) : OnePoint ℝ) ≠ ((0 : ℝ) : OnePoint ℝ) := fun h0 ↦ by
        have h0eq := (MulAction.injective k) (h0.trans hk_inf_0.symm)
        exact OnePoint.coe_ne_infty (0 : ℝ) h0eq
      have hk0_ne_inf : k • ((0 : ℝ) : OnePoint ℝ) ≠ OnePoint.infty := by
        intro hk0_inf
        have hfix_0 : (TauCeti.pslS * k) • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
          rw [mul_smul, hk0_inf, TauCeti.UpperHalfPlane.pslS_smul_infty]
        have hfix_inf :
            (TauCeti.pslS * k) • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty := by
          rw [mul_smul, hk_inf_0, TauCeti.UpperHalfPlane.pslS_smul_zero]
        obtain ⟨t, ht⟩ := TauCeti.UpperHalfPlane.exists_eq_dilation_of_smul_zero_of_smul_infty
          hfix_0 hfix_inf
        have hk_eq : k = TauCeti.pslS * (Matrix.SpecialLinearGroup.dilation t : PSL(2, ℝ)) := by
          have := congrArg (TauCeti.pslS * ·) ht
          simpa [← mul_assoc, TauCeti.pslS_mul_self] using this
        have hk_sq : k * k = 1 := by
          rw [hk_eq]
          calc TauCeti.pslS * (Matrix.SpecialLinearGroup.dilation t : PSL(2, ℝ)) *
                (TauCeti.pslS * (Matrix.SpecialLinearGroup.dilation t : PSL(2, ℝ)))
              = (TauCeti.pslS * (Matrix.SpecialLinearGroup.dilation t : PSL(2, ℝ)) *
                TauCeti.pslS) * (Matrix.SpecialLinearGroup.dilation t : PSL(2, ℝ)) := by
                  simp [mul_assoc]
            _ = (Matrix.SpecialLinearGroup.dilation (-t) : PSL(2, ℝ)) *
                (Matrix.SpecialLinearGroup.dilation t : PSL(2, ℝ)) := by
                  rw [TauCeti.UpperHalfPlane.pslS_mul_dilation_mul_pslS t]
            _ = 1 := by
                  rw [← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add,
                    neg_add_cancel, Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one]
        have hh_sq : h ^ 2 = 1 := by
          apply Subtype.ext
          apply (MulAut.conj s).injective
          simpa [sq, MulAut.conj_apply, k, mul_assoc] using hk_sq
        have hh1 : h = 1 := (pow_eq_one_iff_left (by norm_num : 2 ≠ 0)).mp hh_sq
        have hk1 : k = 1 := by simp [k, hh1]
        exact h_ne_inf (by simp [hk1])
      obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp hk0_ne_inf
      refine ⟨y, fun hy0 ↦ hk0_ne_0 (by rw [← hy, hy0]), hy.symm⟩
    · exact Or.inl ⟨x, hx0, hx.symm⟩

/-- **Case 3 (`g ≠ 1` hyperbolic): Funnel-annulus Jordan separation and sector decomposition.**
For a hyperbolic minimal-return deck element `g ∈ Γ` (`flow p T = g • p.1`) with
`s₀ * (g : PSL(2, ℝ)) * s₀⁻¹ = dilation ℓ` (`ℓ > 0`), up to replacing `(s₀, g)` with
`(TauCeti.pslS * s₀, g⁻¹)` (`g₁ = g ∨ g₁ = g⁻¹`, `s * g₁ * s⁻¹ = dilation ℓ`), the
funnel-to-annulus map `φ z := funnelToAnnulus (Real.exp ℓ) ((s • z : ℍ) : ℂ)` sends `flow p` to
a `C^1` planar Jordan curve enclosing `0`, places `φ '' coreComponent F c` outside `filledHull J`,
gives `frontier Ω = Set.range (flow p)`, `{h : Γ | h • Ω = Ω} = Subgroup.zpowers g`, and yields
`θ₁ ∈ (0, π)` and compact `K_band ⊆ ℍ` with `{z : ℍ | ((s • z : ℍ) : ℂ).arg < θ₁} ⊆ Ω` and every
`z ∈ Ω` lying either in that angular sector or in `Subgroup.zpowers g • K_band`. -/
theorem funnel_region_of_conj_dilation {Γ : Subgroup PSL(2, ℝ)}
    [IsMulTorsionFree Γ] (h_nonab : ∃ a b : Γ, ¬ Commute a b)
    {K_conn : Set ℍ} {F : ℂ → ℝ} {c : ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hI_K : UpperHalfPlane.I ∈ K_conn)
    (hX_path : IsPathConnected (⋃ g : Γ, g • K_conn))
    (hinv : ∀ (g : Γ) (z : ℍ), F ((g • z : ℍ) : ℂ) = F z)
    (hF_ge1 : ∀ z ∈ ⋃ g : Γ, g • K_conn, 1 ≤ F z) (hc_lt1 : c < 1)
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0)
    {flow : {z : ℍ // F z = c} → ℝ → ℍ}
    (hflow0 : ∀ p, flow p 0 = p.1)
    (hflowF : ∀ p t, F (flow p t) = c)
    (hflowD : ∀ p t, HasDerivAt (fun s ↦ (flow p s : ℂ)) (levelFlowField F (flow p t)) t)
    (hflow_add : ∀ (p : {z : ℍ // F z = c}) (t₁ t₂ : ℝ) (hFc : F (flow p t₁) = c),
      flow ⟨flow p t₁, hFc⟩ t₂ = flow p (t₁ + t₂))
    (p : {z : ℍ // F z = c}) (hp_fr : p.1 ∈ frontier (coreComponent F c))
    {T : ℝ} {g : Γ} (hT_pos : 0 < T) {s₀ : PSL(2, ℝ)} {ℓ : ℝ} (hℓ_pos : 0 < ℓ)
    (hconj₀ : s₀ * (g : PSL(2, ℝ)) * s₀⁻¹ = (Matrix.SpecialLinearGroup.dilation ℓ : PSL(2, ℝ)))
    (hflow_zpow : ∀ (t : ℝ) (n : ℤ), flow p (t + (n : ℝ) * T) = (g ^ n) • flow p t)
    (hperiod_inj : ∀ t₁ ∈ Ico (0 : ℝ) T, ∀ t₂ ∈ Ico (0 : ℝ) T, ∀ h : Γ,
      flow p t₁ = h • flow p t₂ → t₁ = t₂ ∧ h = 1)
    (hstab_range : {h : Γ | h • Set.range (flow p) = Set.range (flow p)} =
      (Subgroup.zpowers g : Set Γ))
    {z₀ : ℍ} (hz₀ : z₀ ∈ (closure (coreComponent F c))ᶜ)
    (hp_Ω : p.1 ∈ frontier (connectedComponentIn (closure (coreComponent F c))ᶜ z₀)) :
    ∃ (g₁ : Γ) (s : PSL(2, ℝ)),
      (g₁ = g ∨ g₁ = g⁻¹) ∧
      s * (g₁ : PSL(2, ℝ)) * s⁻¹ = (Matrix.SpecialLinearGroup.dilation ℓ : PSL(2, ℝ)) ∧
      let Ω : Set ℍ := connectedComponentIn (closure (coreComponent F c))ᶜ z₀
      let φ : ℍ → ℂ := fun z ↦ funnelToAnnulus (Real.exp ℓ) ((s • z : ℍ) : ℂ)
      let J : Set ℂ := φ '' Set.range (flow p)
      IsJordanCurve J ∧
        (0 : ℂ) ∈ filledHull J \ J ∧
        φ '' coreComponent F c ⊆ (filledHull J)ᶜ ∧
        φ '' Ω ⊆ filledHull J \ J ∧
        frontier Ω = Set.range (flow p) ∧
        {h : Γ | h • Ω = Ω} = (Subgroup.zpowers g : Set Γ) ∧
        ∃ (θ₁ : ℝ) (K_band : Set ℍ), 0 < θ₁ ∧ θ₁ < Real.pi ∧ IsCompact K_band ∧
          {z : ℍ | ((s • z : ℍ) : ℂ).arg < θ₁} ⊆ Ω ∧
          ∀ z ∈ Ω, ((s • z : ℍ) : ℂ).arg < θ₁ ∨ ∃ n : ℤ, (g ^ n) • z ∈ K_band := by
  let a : ℝ := Real.exp ℓ
  have ha : 1 < a := Real.one_lt_exp_iff.mpr hℓ_pos
  have hloga : Real.log a = ℓ := Real.log_exp ℓ
  have hI_in_C₀ : UpperHalfPlane.I ∈ coreComponent F c :=
    (iUnion_smul_subset_coreComponent hI_K hX_path hF_ge1 hc_lt1)
      (mem_iUnion.mpr ⟨1, by simpa using hI_K⟩)
  have hI_core : c < F UpperHalfPlane.I := connectedComponentIn_subset _ _ hI_in_C₀
  have hcore_inv_all : ∀ h : Γ, h • coreComponent F c = coreComponent F c :=
    smul_coreComponent hI_K hX_path hinv hF_ge1 hc_lt1
  let G : ℂ → ℂ := funnelToAnnulus a
  have hG_diff : DifferentiableOn ℂ G {ζ : ℂ | 0 < ζ.im} := differentiableOn_funnelToAnnulus a
  have hG_deriv_ne : ∀ ζ : ℂ, 0 < ζ.im → deriv G ζ ≠ 0 :=
    fun ζ hζ ↦ deriv_funnelToAnnulus_ne_zero ha hζ
  let R_top : ℝ := Real.exp (2 * Real.pi ^ 2 / ℓ)
  have hR_top_pos : 0 < R_top := Real.exp_pos _
  have hnorm_G : ∀ τ : ℍ, 1 < ‖G (τ : ℂ)‖ ∧ ‖G (τ : ℂ)‖ < R_top := by
    intro τ
    rw [norm_funnelToAnnulus, hloga]
    have harg_pos : 0 < (τ : ℂ).arg :=
      lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr τ.im_pos.le)
        (fun h0 ↦ τ.im_pos.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2)
    have harg_lt : (τ : ℂ).arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr τ.im_pos.ne')
    refine ⟨Real.one_lt_exp_iff.mpr (div_pos (mul_pos Real.two_pi_pos harg_pos) hℓ_pos),
      Real.exp_lt_exp.mpr ?_⟩
    have hmul : 2 * Real.pi * (τ : ℂ).arg < 2 * Real.pi ^ 2 := by nlinarith [Real.pi_pos]
    exact div_lt_div_of_pos_right hmul hℓ_pos
  have hdil_zpow : ∀ n : ℤ,
      ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) ^ n =
        (Matrix.SpecialLinearGroup.dilation ((n : ℝ) * ℓ) : PSL(2, ℝ)) := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      simp [Matrix.SpecialLinearGroup.dilation_zero]
    | succ k ih =>
      rw [zpow_add_one, ih, ← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add]
      congr 2; push_cast; ring
    | pred k ih =>
      rw [zpow_sub_one, ih, ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv,
        ← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add]
      congr 2; push_cast; ring
  have hexp_zpow : ∀ n : ℤ, Real.exp ((n : ℝ) * ℓ) = a ^ n := by
    intro n
    dsimp [a]
    rw [mul_comm, Real.exp_mul, Real.rpow_intCast]
  -- Common fiber, `0 ∈ filledHull J₀ \ J₀`, and `r_min, r_max` properties for any valid `(g₁, s)`.
  have hsetup : ∀ (g₁ : Γ) (s : PSL(2, ℝ)),
      (g₁ = g ∨ g₁ = g⁻¹) →
      s * (g₁ : PSL(2, ℝ)) * s⁻¹ = (Matrix.SpecialLinearGroup.dilation ℓ : PSL(2, ℝ)) →
      let Φ : ℍ → ℂ := fun z ↦ G ((s • z : ℍ) : ℂ)
      let J₀ : Set ℂ := (fun t ↦ Φ (flow p t)) '' Icc 0 T
      (∀ (n : ℤ) (z : ℍ), ((s • ((g₁ ^ n) • z) : ℍ) : ℂ) = (a : ℂ) ^ n * ((s • z : ℍ) : ℂ)) ∧
      (∀ z₁ z₂ : ℍ, Φ z₁ = Φ z₂ ↔ ∃ n : ℤ, z₁ = (g ^ n) • z₂) ∧
      (0 : ℂ) ∈ filledHull J₀ \ J₀ ∧
      IsCompact J₀ ∧
      (∃ r_min r_max : ℝ, 1 < r_min ∧ r_min ≤ r_max ∧ r_max < R_top ∧
        Metric.ball (0 : ℂ) r_min ⊆ filledHull J₀ \ J₀ ∧
        filledHull J₀ ⊆ Metric.closedBall (0 : ℂ) r_max) := by
    intro g₁ s hg₁_or hconj Φ J₀
    have hs_zpow : ∀ (n : ℤ) (z : ℍ), ((s • ((g₁ ^ n) • z) : ℍ) : ℂ) =
        (a : ℂ) ^ n * ((s • z : ℍ) : ℂ) := by
      intro n z
      have hpow : s * ((g₁ ^ n : Γ) : PSL(2, ℝ)) * s⁻¹ =
          (Matrix.SpecialLinearGroup.dilation ((n : ℝ) * ℓ) : PSL(2, ℝ)) := by
        rw [Subgroup.coe_zpow]
        have hm := congrArg (fun x ↦ x ^ n) hconj
        have hconj_pow : (s * (g₁ : PSL(2, ℝ)) * s⁻¹) ^ n =
            s * (g₁ : PSL(2, ℝ)) ^ n * s⁻¹ :=
          ((MulAut.conj s).toMonoidHom.map_zpow (g₁ : PSL(2, ℝ)) n).symm
        rw [hconj_pow] at hm
        exact hm.trans (hdil_zpow n)
      have hsmul : s • ((g₁ ^ n) • z) =
          (Matrix.SpecialLinearGroup.dilation ((n : ℝ) * ℓ) : SL(2, ℝ)) • (s • z) := by
        calc s • ((g₁ ^ n) • z)
            = (s * ((g₁ ^ n : Γ) : PSL(2, ℝ)) * s⁻¹) • (s • z) := by
                simp [mul_smul, Subgroup.smul_def]
          _ = ((Matrix.SpecialLinearGroup.dilation ((n : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) •
                (s • z) := by rw [hpow]
          _ = (Matrix.SpecialLinearGroup.dilation ((n : ℝ) * ℓ) : SL(2, ℝ)) • (s • z) := by
                rw [UpperHalfPlane.pslMk_smul]
      rw [hsmul, TauCeti.UpperHalfPlane.coe_dilation_smul, hexp_zpow]
      push_cast; rfl
    have hΦ_eq_iff : ∀ z₁ z₂ : ℍ, Φ z₁ = Φ z₂ ↔ ∃ n : ℤ, z₁ = (g ^ n) • z₂ := by
      have h1 : ∀ z₁ z₂ : ℍ, Φ z₁ = Φ z₂ ↔ ∃ n : ℤ, z₁ = (g₁ ^ n) • z₂ := by
        intro z₁ z₂
        simp only [Φ, G, funnelToAnnulus_eq_iff ha (s • z₁).im_pos (s • z₂).im_pos]
        constructor
        · rintro ⟨n, hn⟩
          refine ⟨n, (MulAction.injective s) (UpperHalfPlane.coe_injective ?_)⟩
          rw [hs_zpow]; exact hn
        · rintro ⟨n, rfl⟩
          exact ⟨n, hs_zpow n z₂⟩
      intro z₁ z₂
      rw [h1]
      rcases hg₁_or with rfl | rfl
      · exact Iff.rfl
      · constructor
        · rintro ⟨n, rfl⟩; exact ⟨-n, by simp [zpow_neg]⟩
        · rintro ⟨n, rfl⟩; exact ⟨-n, by simp [zpow_neg]⟩
    have hflow_cont : Continuous (flow p) :=
      UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
        (continuous_iff_continuousAt.mpr fun t ↦ (hflowD p t).continuousAt)
    have hΦ_cont : Continuous Φ := by
      have hG_cont : ContinuousOn G {ζ : ℂ | 0 < ζ.im} := hG_diff.continuousOn
      refine continuous_iff_continuousAt.mpr fun z ↦ ?_
      have h1 : ContinuousAt (fun w : ℍ ↦ ((s • w : ℍ) : ℂ)) z :=
        (UpperHalfPlane.continuous_coe.comp (continuous_const_smul s)).continuousAt
      have h2 : ContinuousAt G ((s • z : ℍ) : ℂ) :=
        hG_cont.continuousAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
          (s • z).im_pos)
      exact ContinuousAt.comp (g := G) (f := fun w : ℍ ↦ ((s • w : ℍ) : ℂ)) h2 h1
    have hJ₀_comp : IsCompact J₀ := isCompact_Icc.image (hΦ_cont.comp hflow_cont)
    let L : ℝ → ℂ := fun t ↦ -2 * Real.pi * Complex.I *
      Complex.log ((s • flow p t : ℍ) : ℂ) / ℓ
    let L' : ℝ → ℂ := fun t ↦ -2 * Real.pi * Complex.I *
      (((s • flow p t : ℍ) : ℂ)⁻¹ *
        (smulDeriv s (flow p t) * levelFlowField F (flow p t : ℂ))) / ℓ
    have hL_deriv : ∀ t, HasDerivAt L (L' t) t := by
      intro t
      have h1 : HasDerivAt (fun u ↦ ((s • flow p u : ℍ) : ℂ))
          (smulDeriv s (flow p t) * levelFlowField F (flow p t : ℂ)) t := by
        have hcomp := (hasStrictDerivAt_coe_smul s (flow p t)).hasDerivAt.comp t (hflowD p t)
        refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
        simp [UpperHalfPlane.ofComplex_apply]
      have hslit : ((s • flow p t : ℍ) : ℂ) ∈ Complex.slitPlane :=
        Or.inr (s • flow p t).im_pos.ne'
      have hlog_d : HasDerivAt (fun u ↦ Complex.log ((s • flow p u : ℍ) : ℂ))
          (((s • flow p t : ℍ) : ℂ)⁻¹ *
            (smulDeriv s (flow p t) * levelFlowField F (flow p t : ℂ))) t := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_log hslit).comp t h1
      exact (hlog_d.const_mul (-2 * Real.pi * Complex.I)).div_const (ℓ : ℂ)
    have hL'_cont : Continuous L' := by
      have hcoe_ne : ∀ t : ℝ, ((s • flow p t : ℍ) : ℂ) ≠ 0 :=
        fun t h0 ↦ (s • flow p t).im_pos.ne' (by rw [← UpperHalfPlane.coe_im, h0]; simp)
      have hinv_cont : Continuous (fun t : ℝ ↦ ((s • flow p t : ℍ) : ℂ)⁻¹) :=
        (UpperHalfPlane.continuous_coe.comp ((continuous_const_smul s).comp hflow_cont)).inv₀
          hcoe_ne
      exact (continuous_const.mul (hinv_cont.mul (((continuous_smulDeriv s).comp hflow_cont).mul
        (continuous_levelFlowField_comp_flow hF hreg hflowF hflowD p)))).div_const _
    have hL_per : ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
        L T = L 0 + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      have hT : flow p T = (g ^ (1 : ℤ)) • flow p 0 := by simpa using hflow_zpow 0 1
      have ha_pos : 0 < a := zero_lt_one.trans ha
      have htau0_ne : ((s • flow p 0 : ℍ) : ℂ) ≠ 0 :=
        fun h0 ↦ (s • flow p 0).im_pos.ne' (by rw [← UpperHalfPlane.coe_im, h0]; simp)
      have hℓC : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ_pos.ne'
      rcases hg₁_or with rfl | rfl
      · refine ⟨-1, Or.inr rfl, ?_⟩
        have hT' : ((s • flow p T : ℍ) : ℂ) = (a : ℂ) * ((s • flow p 0 : ℍ) : ℂ) := by
          rw [hT]; simpa using hs_zpow 1 (flow p 0)
        have hlog : Complex.log ((s • flow p T : ℍ) : ℂ) =
            (ℓ : ℂ) + Complex.log ((s • flow p 0 : ℍ) : ℂ) := by
          rw [hT', Complex.log_ofReal_mul ha_pos htau0_ne, hloga]
        simp only [L, hlog, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        field_simp [hℓC]; ring
      · refine ⟨1, Or.inl rfl, ?_⟩
        have hT' : flow p T = ((g⁻¹ : Γ) ^ (-1 : ℤ)) • flow p 0 := by
          simpa [zpow_neg] using hT
        have hT'' : ((s • flow p T : ℍ) : ℂ) =
            (a⁻¹ : ℝ) * ((s • flow p 0 : ℍ) : ℂ) := by
          rw [hT', hs_zpow (-1) (flow p 0), zpow_neg_one]
          push_cast; rfl
        have hlog : Complex.log ((s • flow p T : ℍ) : ℂ) =
            -(ℓ : ℂ) + Complex.log ((s • flow p 0 : ℍ) : ℂ) := by
          rw [hT'', Complex.log_ofReal_mul (inv_pos.mpr ha_pos) htau0_ne, Real.log_inv, hloga]
          push_cast; ring
        simp only [L, hlog, Int.cast_one, one_mul]
        field_simp [hℓC]; ring
    obtain ⟨k_per, hk_or, hL_per_eq⟩ := hL_per
    have h0_mem : (0 : ℂ) ∈ filledHull J₀ \ J₀ := by
      have hexp_eq : (fun t : ℝ ↦ Complex.exp (L t)) = fun t ↦ Φ (flow p t) := by
        ext t; simp only [Φ, G, funnelToAnnulus_def, L, hloga]
      have h0 := zero_mem_filledHull_exp_of_period hT_pos hL_deriv hL'_cont hk_or hL_per_eq
      rwa [hexp_eq] at h0
    have hJ₀_gt1 : ∀ ζ ∈ J₀, 1 < ‖ζ‖ := by
      rintro _ ⟨t, _, rfl⟩
      exact (hnorm_G (s • flow p t)).1
    have hJ₀_sub_ball : J₀ ⊆ Metric.ball (0 : ℂ) R_top := by
      rintro _ ⟨t, _, rfl⟩
      simpa [Metric.mem_ball, dist_zero_right] using (hnorm_G (s • flow p t)).2
    obtain ⟨r_min, hr_min_gt1, hr_min_sub⟩ :=
      ball_subset_filledHull_sdiff_of_zero_mem hJ₀_comp h0_mem (r₁ := 1) zero_le_one hJ₀_gt1
    obtain ⟨r_max, hr_max_pos, hr_max_lt, hhull_sub⟩ :=
      filledHull_subset_closedBall_lt_of_subset_ball hJ₀_comp hR_top_pos hJ₀_sub_ball
    have hr_le : r_min ≤ r_max := by
      by_contra hlt
      have hmid_nn : 0 ≤ r_max + (r_min - r_max) / 2 := by linarith
      have hpt : ((r_max + (r_min - r_max) / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r_min := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hmid_nn]
        linarith
      have hcb := Metric.mem_closedBall.mp (hhull_sub (hr_min_sub hpt).1)
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hmid_nn] at hcb
      linarith
    refine ⟨hs_zpow, hΦ_eq_iff, h0_mem, hJ₀_comp,
      ⟨r_min, r_max, hr_min_gt1, hr_le, hr_max_lt, hr_min_sub, hhull_sub⟩⟩
  -- Locate an escaping sequence in `coreComponent F c` for `(s₀, g)`.
  obtain ⟨h_esc, hk_esc⟩ := exists_mem_conj_not_preserve_zero_infty h_nonab s₀
  let k₀ : PSL(2, ℝ) := s₀ * (h_esc : PSL(2, ℝ)) * s₀⁻¹
  let τ₀ : ℍ := s₀ • UpperHalfPlane.I
  have hexists_limit : ∃ (n_dir : ℕ → ℤ) (x₀ : ℝ), x₀ ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ ((s₀ • ((h_esc * g ^ (n_dir n)) • UpperHalfPlane.I) : ℍ) : ℂ))
        atTop (nhds (x₀ : ℂ)) := by
    have hs₀_zpow := (hsetup g s₀ (Or.inl rfl) hconj₀).1
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective k₀
    have hA_smul : ∀ w : ℍ, ((k₀ • w : ℍ) : ℂ) =
        ((A.1 0 0 : ℝ) * (w : ℂ) + (A.1 0 1 : ℝ)) /
          ((A.1 1 0 : ℝ) * (w : ℂ) + (A.1 1 1 : ℝ)) := by
      intro w
      rw [← hA, UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
      simp
    rcases hk_esc with ⟨x, hx0, hx⟩ | ⟨y, hy0, hy⟩
    · have hk₀_x : k₀ • (OnePoint.infty : OnePoint ℝ) = (x : OnePoint ℝ) := hx
      have h10_ne : A.1 1 0 ≠ 0 := by
        intro h10
        have hk_inf : k₀ • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty := by
          rw [← hA, OnePoint.pslMk_smul, OnePoint.smul_infty_eq_self_iff]
          simpa using h10
        rw [hk_inf] at hk₀_x
        exact OnePoint.coe_ne_infty x hk₀_x.symm
      have hx_eq : x = A.1 0 0 / A.1 1 0 := by
        rw [← hA, OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite,
          ite_eq_right (by simpa using h10_ne)] at hk₀_x
        exact (OnePoint.coe_injective hk₀_x).symm
      refine ⟨fun n ↦ (n : ℤ), x, hx0, ?_⟩
      have hinv_a : Tendsto (fun n : ℕ ↦ ((a ^ n : ℝ) : ℂ)⁻¹) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (a⁻¹) ^ n) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_le_one.trans ha.le))
            (inv_lt_one_of_one_lt₀ ha)
        have h2 : Tendsto (fun n : ℕ ↦ (((a⁻¹) ^ n : ℝ) : ℂ)) atTop (nhds 0) := by
          have h0 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
          simpa [Function.comp_def] using h0
        refine h2.congr fun n ↦ ?_
        rw [inv_pow, Complex.ofReal_inv]
      have hnum : Tendsto
          (fun n : ℕ ↦ (A.1 0 0 : ℂ) * (τ₀ : ℂ) + (A.1 0 1 : ℂ) * ((a ^ n : ℝ) : ℂ)⁻¹)
          atTop (nhds ((A.1 0 0 : ℂ) * (τ₀ : ℂ))) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv_a)
      have hden : Tendsto
          (fun n : ℕ ↦ (A.1 1 0 : ℂ) * (τ₀ : ℂ) + (A.1 1 1 : ℂ) * ((a ^ n : ℝ) : ℂ)⁻¹)
          atTop (nhds ((A.1 1 0 : ℂ) * (τ₀ : ℂ))) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv_a)
      have htau_ne : (τ₀ : ℂ) ≠ 0 :=
        fun h0 ↦ τ₀.im_pos.ne' (by rw [← UpperHalfPlane.coe_im, h0]; simp)
      have hden_ne : (A.1 1 0 : ℂ) * (τ₀ : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr h10_ne) htau_ne
      have hlim_eq : ((A.1 0 0 : ℂ) * (τ₀ : ℂ)) / ((A.1 1 0 : ℂ) * (τ₀ : ℂ)) = (x : ℂ) := by
        rw [hx_eq]
        push_cast; field_simp [htau_ne, Complex.ofReal_ne_zero.mpr h10_ne]
      have hdiv : Tendsto (fun n : ℕ ↦
          ((A.1 0 0 : ℂ) * (τ₀ : ℂ) + (A.1 0 1 : ℂ) * ((a ^ n : ℝ) : ℂ)⁻¹) /
          ((A.1 1 0 : ℂ) * (τ₀ : ℂ) + (A.1 1 1 : ℂ) * ((a ^ n : ℝ) : ℂ)⁻¹))
          atTop (nhds (x : ℂ)) := hlim_eq ▸ hnum.div hden hden_ne
      refine hdiv.congr' (Eventually.of_forall fun n ↦ ?_)
      have h1 : s₀ • ((h_esc * g ^ (n : ℤ)) • UpperHalfPlane.I) =
          k₀ • (s₀ • ((g ^ (n : ℤ)) • UpperHalfPlane.I)) := by
        simp [k₀, mul_smul, Subgroup.smul_def]
      dsimp only
      rw [h1, hA_smul, hs₀_zpow (n : ℤ) UpperHalfPlane.I]
      have ha_ne : ((a : ℂ) ^ n) ≠ 0 :=
        pow_ne_zero n (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ha).ne')
      rw [zpow_natCast, Complex.ofReal_pow, ← mul_div_mul_right _ _ ha_ne]
      simp only [add_mul, mul_assoc, inv_mul_cancel₀ ha_ne, mul_one, τ₀]
      congr 1 <;> ring
    · have hk₀_y : k₀ • ((0 : ℝ) : OnePoint ℝ) = (y : OnePoint ℝ) := hy
      have h11_ne : A.1 1 1 ≠ 0 := by
        intro h11
        have hk_0 : k₀ • ((0 : ℝ) : OnePoint ℝ) = OnePoint.infty := by
          rw [← hA, OnePoint.pslMk_smul, OnePoint.smul_some_eq_infty_iff]
          simpa using h11
        rw [hk_0] at hk₀_y
        exact OnePoint.coe_ne_infty y hk₀_y.symm
      have hy_eq : y = A.1 0 1 / A.1 1 1 := by
        rw [← hA, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite,
          ite_eq_right (by simpa using h11_ne)] at hk₀_y
        have hcoe := (OnePoint.coe_injective hk₀_y).symm
        simpa using hcoe
      refine ⟨fun n ↦ -(n : ℤ), y, hy0, ?_⟩
      have hinv_a : Tendsto (fun n : ℕ ↦ ((a⁻¹ ^ n : ℝ) : ℂ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (a⁻¹) ^ n) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_le_one.trans ha.le))
            (inv_lt_one_of_one_lt₀ ha)
        have h0 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
        simpa [Function.comp_def] using h0
      have hnum : Tendsto
          (fun n : ℕ ↦ (A.1 0 0 : ℂ) * (((a⁻¹ ^ n : ℝ) : ℂ) * (τ₀ : ℂ)) + (A.1 0 1 : ℂ))
          atTop (nhds (A.1 0 1 : ℂ)) := by
        simpa using (tendsto_const_nhds.mul (hinv_a.mul tendsto_const_nhds)).add tendsto_const_nhds
      have hden : Tendsto
          (fun n : ℕ ↦ (A.1 1 0 : ℂ) * (((a⁻¹ ^ n : ℝ) : ℂ) * (τ₀ : ℂ)) + (A.1 1 1 : ℂ))
          atTop (nhds (A.1 1 1 : ℂ)) := by
        simpa using (tendsto_const_nhds.mul (hinv_a.mul tendsto_const_nhds)).add tendsto_const_nhds
      have hden_ne : (A.1 1 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h11_ne
      have hdiv : Tendsto (fun n : ℕ ↦
          ((A.1 0 0 : ℂ) * (((a⁻¹ ^ n : ℝ) : ℂ) * (τ₀ : ℂ)) + (A.1 0 1 : ℂ)) /
          ((A.1 1 0 : ℂ) * (((a⁻¹ ^ n : ℝ) : ℂ) * (τ₀ : ℂ)) + (A.1 1 1 : ℂ)))
          atTop (nhds (y : ℂ)) := by
        have hyC : (y : ℂ) = (A.1 0 1 : ℂ) / (A.1 1 1 : ℂ) := by rw [hy_eq]; push_cast; rfl
        rw [hyC]; exact hnum.div hden hden_ne
      refine hdiv.congr' (Eventually.of_forall fun n ↦ ?_)
      have h1 : s₀ • ((h_esc * g ^ (-(n : ℤ))) • UpperHalfPlane.I) =
          k₀ • (s₀ • ((g ^ (-(n : ℤ))) • UpperHalfPlane.I)) := by
        simp [k₀, mul_smul, Subgroup.smul_def]
      dsimp only
      rw [h1, hA_smul, hs₀_zpow (-(n : ℤ)) UpperHalfPlane.I]
      simp [zpow_neg, inv_pow, τ₀]
  -- Finish Case 3 for any valid `(g₁, s)` with an escaping sequence tending to `x₀ < 0`.
  have hfinish : ∀ (g₁ : Γ) (s : PSL(2, ℝ)),
      (g₁ = g ∨ g₁ = g⁻¹) →
      s * (g₁ : PSL(2, ℝ)) * s⁻¹ = (Matrix.SpecialLinearGroup.dilation ℓ : PSL(2, ℝ)) →
      (∃ (n_dir : ℕ → ℤ) (x₀ : ℝ), x₀ < 0 ∧
        Tendsto (fun n : ℕ ↦ ((s • ((h_esc * g ^ (n_dir n)) • UpperHalfPlane.I) : ℍ) : ℂ))
          atTop (nhds (x₀ : ℂ))) →
      let Ω : Set ℍ := connectedComponentIn (closure (coreComponent F c))ᶜ z₀
      let φ : ℍ → ℂ := fun z ↦ funnelToAnnulus (Real.exp ℓ) ((s • z : ℍ) : ℂ)
      let J : Set ℂ := φ '' Set.range (flow p)
      IsJordanCurve J ∧
        (0 : ℂ) ∈ filledHull J \ J ∧
        φ '' coreComponent F c ⊆ (filledHull J)ᶜ ∧
        φ '' Ω ⊆ filledHull J \ J ∧
        frontier Ω = Set.range (flow p) ∧
        {h : Γ | h • Ω = Ω} = (Subgroup.zpowers g : Set Γ) ∧
        ∃ (θ₁ : ℝ) (K_band : Set ℍ), 0 < θ₁ ∧ θ₁ < Real.pi ∧ IsCompact K_band ∧
          {z : ℍ | ((s • z : ℍ) : ℂ).arg < θ₁} ⊆ Ω ∧
          ∀ z ∈ Ω, ((s • z : ℍ) : ℂ).arg < θ₁ ∨ ∃ n : ℤ, (g ^ n) • z ∈ K_band := by
    intro g₁ s hg₁_or hconj ⟨n_dir, x₀, hx₀_neg, htend⟩ Ω φ J
    obtain ⟨hs_zpow, hΦ_eq_iff, h0_mem, hJ₀_comp, r_min, r_max, hr_min_gt1, hr_le, hr_max_lt,
      hr_min_sub, hhull_sub⟩ := hsetup g₁ s hg₁_or hconj
    let J₀ : Set ℂ := (fun t ↦ φ (flow p t)) '' Icc 0 T
    -- Since `s • u_n → x₀ < 0` from `ℍ`, `arg (s • u_n) → π`, hence `‖φ(u_n)‖ → R_top > r_max`.
    have harg_tend : Tendsto
        (fun n : ℕ ↦ ((s • ((h_esc * g ^ (n_dir n)) • UpperHalfPlane.I) : ℍ) : ℂ).arg)
        atTop (nhds Real.pi) := by
      have htend_within : Tendsto
          (fun n : ℕ ↦ ((s • ((h_esc * g ^ (n_dir n)) • UpperHalfPlane.I) : ℍ) : ℂ))
          atTop (𝓝[{ζ : ℂ | 0 ≤ ζ.im}] (x₀ : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
          (Eventually.of_forall fun n ↦
            (s • ((h_esc * g ^ (n_dir n)) • UpperHalfPlane.I)).im_pos.le)
      exact (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
        (by simpa using hx₀_neg) (by simp)).comp htend_within
    have hnorm_tend : Tendsto
        (fun n : ℕ ↦ ‖φ ((h_esc * g ^ (n_dir n)) • UpperHalfPlane.I)‖)
        atTop (nhds R_top) := by
      have h1 : ∀ n : ℕ, ‖φ ((h_esc * g ^ (n_dir n)) • UpperHalfPlane.I)‖ =
          Real.exp (2 * Real.pi *
            ((s • ((h_esc * g ^ (n_dir n)) • UpperHalfPlane.I) : ℍ) : ℂ).arg / ℓ) :=
        fun n ↦ by simp [φ, norm_funnelToAnnulus]
      simp_rw [h1]
      have h2 : Tendsto (fun n : ℕ ↦ 2 * Real.pi *
          ((s • ((h_esc * g ^ (n_dir n)) • UpperHalfPlane.I) : ℍ) : ℂ).arg / ℓ)
          atTop (nhds (2 * Real.pi ^ 2 / ℓ)) := by
        have := ((harg_tend.const_mul (2 * Real.pi)).div_const ℓ)
        simpa [sq, mul_assoc] using this
      exact Real.continuous_exp.continuousAt.tendsto.comp h2
    have hout : ∃ w_out ∈ coreComponent F c, φ w_out ∉ filledHull J₀ := by
      obtain ⟨N, hN⟩ := (hnorm_tend.eventually (lt_mem_nhds hr_max_lt)).exists
      refine ⟨(h_esc * g ^ (n_dir N)) • UpperHalfPlane.I, ?_, fun hmem ↦ ?_⟩
      · rw [← hcore_inv_all (h_esc * g ^ (n_dir N))]
        exact ⟨UpperHalfPlane.I, hI_in_C₀, rfl⟩
      · have hcb := Metric.mem_closedBall.mp (hhull_sub hmem)
        rw [dist_zero_right] at hcb
        linarith
    have hsep := planar_jordan_separation_of_holomorphic_proj hF hI_core hreg hflow0 hflowF hflowD
      hflow_add p hp_fr hT_pos hflow_zpow hperiod_inj (fun n ↦ hcore_inv_all (g ^ n))
      hz₀ hp_Ω hG_diff hG_deriv_ne hΦ_eq_iff hout
    rcases hsep with ⟨hJ_eq, hJ_jordan, hC₀_out, hΩ_in, hfrΩ_eq, -⟩
    have hJ_eq' : J₀ = J := hJ_eq
    have h0_mem_J : (0 : ℂ) ∈ filledHull J \ J := hJ_eq' ▸ h0_mem
    have hJ_jordan' : IsJordanCurve J := hJ_eq' ▸ hJ_jordan
    have hC₀_out' : φ '' coreComponent F c ⊆ (filledHull J)ᶜ := hJ_eq' ▸ hC₀_out
    have hΩ_in' : φ '' Ω ⊆ filledHull J \ J := hJ_eq' ▸ hΩ_in
    have hstab_Ω : {h : Γ | h • Ω = Ω} = (Subgroup.zpowers g : Set Γ) :=
      stabilizer_compl_component_eq_zpowers hF hreg hflow0 hflowF hflowD hflow_add
        p hp_fr hz₀ hp_Ω hcore_inv_all hstab_range hfrΩ_eq
    have hΩ_zpow : ∀ n : ℤ, (g ^ n) • Ω = Ω := fun n ↦ by
      have hn : g ^ n ∈ {h : Γ | h • Ω = Ω} := by
        rw [hstab_Ω]; exact Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩
      exact hn
    -- Identify `Ω = φ ⁻¹' (filledHull J \ J)`.
    have hrange_φ : Set.range φ = {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < R_top} := by
      have himg : φ '' Set.univ = funnelToAnnulus a '' {ζ : ℂ | 0 < ζ.im} := by
        ext w
        constructor
        · rintro ⟨z, _, rfl⟩; exact ⟨((s • z : ℍ) : ℂ), (s • z).im_pos, rfl⟩
        · rintro ⟨ζ, hζ, rfl⟩; exact ⟨s⁻¹ • ⟨ζ, hζ⟩, mem_univ _, by simp [φ, a]⟩
      rw [← Set.image_univ, himg]
      have hsec : {ζ : ℂ | 0 < ζ.im} = {ζ : ℂ | 0 < ζ.im ∧ ζ.arg < Real.pi} := by
        ext ζ
        exact ⟨fun (h : 0 < ζ.im) ↦ ⟨h, Complex.arg_lt_pi_iff.mpr (Or.inr h.ne')⟩, fun h ↦ h.1⟩
      rw [hsec, image_funnelToAnnulus_sector ha le_rfl, hloga]
      have hR : Real.exp (2 * Real.pi * Real.pi / ℓ) = R_top := by
        dsimp [R_top]; congr 1; ring
      rw [hR]
    have hhull_sub_ball : filledHull J ⊆ Metric.ball (0 : ℂ) R_top := fun ζ hζ ↦ by
      have hcb := hhull_sub (hJ_eq' ▸ hζ)
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hcb) hr_max_lt
    have hD_sdiff_cb_conn : IsConnected ((filledHull J \ J) ∩ Set.range φ) := by
      have heq : (filledHull J \ J) ∩ Set.range φ =
          (filledHull J \ J) \ Metric.closedBall (0 : ℂ) 1 := by
        ext w
        simp only [mem_inter_iff, Set.mem_sdiff, hrange_φ, Metric.mem_closedBall, dist_zero_right,
          not_le, mem_ofPred_eq]
        constructor
        · rintro ⟨h1, hlt, _⟩; exact ⟨h1, hlt⟩
        · rintro ⟨h1, hgt1⟩
          have hlt := hhull_sub_ball h1.1
          rw [Metric.mem_ball, dist_zero_right] at hlt
          exact ⟨h1, hgt1, hlt⟩
      rw [heq]
      let θ_mid : ℝ := ℓ * Real.log r_min / (2 * Real.pi)
      have hθ_pos : 0 < θ_mid := div_pos (mul_pos hℓ_pos (Real.log_pos hr_min_gt1)) Real.two_pi_pos
      have hθ_lt_pi : θ_mid < Real.pi := by
        have hlt_top : r_min < R_top := lt_of_le_of_lt hr_le hr_max_lt
        have hlog_lt : Real.log r_min < 2 * Real.pi ^ 2 / ℓ := by
          have := Real.log_lt_log (zero_lt_one.trans hr_min_gt1) hlt_top
          rwa [Real.log_exp] at this
        rw [div_lt_iff₀ Real.two_pi_pos]
        have hmul : ℓ * Real.log r_min < 2 * Real.pi ^ 2 := by
          rwa [lt_div_iff₀' hℓ_pos] at hlog_lt
        nlinarith [Real.pi_pos]
      have hB_img : funnelToAnnulus a '' {ζ : ℂ | 0 < ζ.im ∧ ζ.arg < θ_mid} =
          Metric.ball (0 : ℂ) r_min \ Metric.closedBall (0 : ℂ) 1 := by
        rw [image_funnelToAnnulus_sector ha hθ_lt_pi.le, hloga]
        have hexp : Real.exp (2 * Real.pi * θ_mid / ℓ) = r_min := by
          have harg : 2 * Real.pi * θ_mid / ℓ = Real.log r_min := by
            dsimp [θ_mid]; field_simp [hℓ_pos.ne', Real.two_pi_pos.ne']
          rw [harg, Real.exp_log (zero_lt_one.trans hr_min_gt1)]
        rw [hexp]
        ext w
        simp only [mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
          dist_zero_right, not_le]
        exact and_comm
      have hB_conn : IsConnected (Metric.ball (0 : ℂ) r_min \ Metric.closedBall (0 : ℂ) 1) := by
        rw [← hB_img]
        have hsec_eq : {ζ : ℂ | 0 < ζ.im ∧ ζ.arg < θ_mid} =
            Complex.exp '' {u : ℂ | 0 < u.im ∧ u.im < θ_mid} := by
          ext ζ
          constructor
          · rintro ⟨him, harg⟩
            refine ⟨Complex.log ζ, ⟨?_, ?_⟩, Complex.exp_log (fun h0 ↦ by simp [h0] at him)⟩
            · rw [Complex.log_im]
              exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le)
                (fun h0 ↦ him.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2)
            · rwa [Complex.log_im]
          · rintro ⟨u, ⟨hu0, hu_lt⟩, rfl⟩
            have hu_pi : u.im < Real.pi := hu_lt.trans hθ_lt_pi
            refine ⟨?_, ?_⟩
            · rw [Complex.exp_im]
              exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hu0 hu_pi)
            · rw [Complex.exp_eq_exp_re_mul_sin_add_cos, ← Complex.ofReal_exp,
                Complex.arg_mul_cos_add_sin_mul_I (Real.exp_pos _)
                  ⟨by linarith [Real.pi_pos], hu_pi.le⟩]
              exact hu_lt
        rw [hsec_eq, Set.image_image]
        have hstrip_conv : Convex ℝ {u : ℂ | 0 < u.im ∧ u.im < θ_mid} := by
          have h1 : {u : ℂ | 0 < u.im ∧ u.im < θ_mid} = Complex.imCLM ⁻¹' Ioo 0 θ_mid := rfl
          rw [h1]; exact (convex_Ioo 0 θ_mid).linear_preimage Complex.imCLM.toLinearMap
        have hstrip_ne : ({u : ℂ | 0 < u.im ∧ u.im < θ_mid}).Nonempty :=
          ⟨(θ_mid / 2 : ℝ) * Complex.I, by
            simp only [mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
              Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
            exact ⟨half_pos hθ_pos, half_lt_self hθ_pos⟩⟩
        have hcont : ContinuousOn (fun x : ℂ ↦ funnelToAnnulus a (Complex.exp x))
            {u : ℂ | 0 < u.im ∧ u.im < θ_mid} :=
          hG_diff.continuousOn.comp Complex.continuous_exp.continuousOn fun u ⟨hu0, hu_lt⟩ ↦ by
            change 0 < (Complex.exp u).im
            rw [Complex.exp_im]
            exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hu0 (hu_lt.trans hθ_lt_pi))
        have hstrip_conn : IsConnected {u : ℂ | 0 < u.im ∧ u.im < θ_mid} :=
          ⟨hstrip_ne, hstrip_conv.isPreconnected⟩
        exact hstrip_conn.image _ hcont
      exact isConnected_sdiff_of_isOpen_isConnected hJ_jordan'.isClosed.isOpen_filledHull_sdiff
        hJ_jordan'.isConnected_filledHull_sdiff Metric.isOpen_ball (hJ_eq' ▸ hr_min_sub)
        Metric.isClosed_closedBall (Metric.closedBall_subset_ball hr_min_gt1) hB_conn
    have hΩ_eq_pre : Ω = {z : ℍ | φ z ∈ filledHull J \ J} :=
      domain_eq_preimage_filledHull_sdiff hz₀ hG_diff hG_deriv_ne hΦ_eq_iff hΩ_in' hC₀_out'
        hJ_jordan' hΩ_zpow hD_sdiff_cb_conn
    -- Pick `θ₁ ∈ (0, π)` so `{z : ℍ | ((s • z : ℍ) : ℂ).arg < θ₁}` maps into `ball 0 r_min ⊆ Ω`.
    let r_safe : ℝ := (1 + r_min) / 2
    have hr_safe_gt1 : 1 < r_safe := by dsimp [r_safe]; linarith
    have hr_safe_lt_min : r_safe < r_min := by dsimp [r_safe]; linarith
    let θ₁ : ℝ := ℓ * Real.log r_safe / (2 * Real.pi)
    have hθ₁_pos : 0 < θ₁ := div_pos (mul_pos hℓ_pos (Real.log_pos hr_safe_gt1)) Real.two_pi_pos
    have hθ₁_lt_pi : θ₁ < Real.pi := by
      have hlt_top : r_safe < R_top := hr_safe_lt_min.trans (hr_le.trans_lt hr_max_lt)
      have hlog_lt : Real.log r_safe < 2 * Real.pi ^ 2 / ℓ := by
        have := Real.log_lt_log (zero_lt_one.trans hr_safe_gt1) hlt_top
        rwa [Real.log_exp] at this
      rw [div_lt_iff₀ Real.two_pi_pos]
      have hmul : ℓ * Real.log r_safe < 2 * Real.pi ^ 2 := by
        rwa [lt_div_iff₀' hℓ_pos] at hlog_lt
      nlinarith [Real.pi_pos]
    have hsec_sub : {z : ℍ | ((s • z : ℍ) : ℂ).arg < θ₁} ⊆ Ω := by
      intro z hz
      rw [hΩ_eq_pre, ← hJ_eq']
      apply hr_min_sub
      rw [Metric.mem_ball, dist_zero_right]
      simp only [φ, norm_funnelToAnnulus, Real.log_exp]
      have hneg : 2 * Real.pi * ((s • z : ℍ) : ℂ).arg / ℓ < Real.log r_safe := by
        have h1 : Real.log r_safe = 2 * Real.pi * θ₁ / ℓ := by
          dsimp [θ₁]; field_simp [hℓ_pos.ne', Real.two_pi_pos.ne']
        rw [h1]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hz Real.two_pi_pos) hℓ_pos
      exact (Real.exp_lt_exp.mpr hneg).trans_eq
        (Real.exp_log (zero_lt_one.trans hr_safe_gt1)) |>.trans hr_safe_lt_min
    -- Compact band `K_band`: for `z ∈ Ω` with `θ₁ ≤ arg (s • z)`, also `arg (s • z) ≤ θ_max < π`,
    -- and scaling by `g₁ ^ m` moves `‖s • z‖` into `[1, a]`.
    let θ_max : ℝ := ℓ * Real.log r_max / (2 * Real.pi)
    have hθ₁_le_max : θ₁ ≤ θ_max := by
      dsimp [θ₁, θ_max]
      gcongr
      exact hr_safe_lt_min.le.trans hr_le
    have hθ_max_lt_pi : θ_max < Real.pi := by
      have hlog_lt : Real.log r_max < 2 * Real.pi ^ 2 / ℓ := by
        have := Real.log_lt_log (zero_lt_one.trans (hr_min_gt1.trans_le hr_le)) hr_max_lt
        rwa [Real.log_exp] at this
      rw [div_lt_iff₀ Real.two_pi_pos]
      have hmul : ℓ * Real.log r_max < 2 * Real.pi ^ 2 := by
        rwa [lt_div_iff₀' hℓ_pos] at hlog_lt
      nlinarith [Real.pi_pos]
    obtain ⟨θ_s, hθ_s_mem, hθ_s_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨θ₁, le_rfl, hθ₁_le_max⟩ Real.continuous_sin.continuousOn
    have hm_sin_pos : 0 < Real.sin θ_s :=
      Real.sin_pos_of_pos_of_lt_pi (hθ₁_pos.trans_le hθ_s_mem.1)
        (hθ_s_mem.2.trans_lt hθ_max_lt_pi)
    let K_rect : Set ℍ := {τ : ℍ | τ.re ∈ Icc (-a) a ∧ τ.im ∈ Icc (Real.sin θ_s) a}
    have hK_rect_comp : IsCompact K_rect :=
      TauCeti.UpperHalfPlane.isCompact_setOf_re_mem_Icc_im_mem_Icc hm_sin_pos
    let K_band : Set ℍ := (fun τ : ℍ ↦ s⁻¹ • τ) '' K_rect
    have hK_band_comp : IsCompact K_band := hK_rect_comp.image (continuous_const_smul s⁻¹)
    refine ⟨hJ_jordan', h0_mem_J, hC₀_out', hΩ_in', hfrΩ_eq, hstab_Ω,
      θ₁, K_band, hθ₁_pos, hθ₁_lt_pi, hK_band_comp, hsec_sub, ?_⟩
    intro z hzΩ
    by_cases hz_arg : ((s • z : ℍ) : ℂ).arg < θ₁
    · exact Or.inl hz_arg
    · right
      have hz_ge_θ₁ : θ₁ ≤ ((s • z : ℍ) : ℂ).arg := not_lt.mp hz_arg
      have hz_hull : φ z ∈ filledHull J := (hΩ_in' ⟨z, hzΩ, rfl⟩).1
      have hz_norm : ‖φ z‖ ≤ r_max := by
        have h1 := hhull_sub (hJ_eq' ▸ hz_hull)
        simpa [Metric.mem_closedBall, dist_zero_right] using h1
      have hz_le_θmax : ((s • z : ℍ) : ℂ).arg ≤ θ_max := by
        simp only [φ, norm_funnelToAnnulus, Real.log_exp] at hz_norm
        have hlog : 2 * Real.pi * ((s • z : ℍ) : ℂ).arg / ℓ ≤ Real.log r_max :=
          Real.exp_le_exp.mp ((Real.exp_log (zero_lt_one.trans (hr_min_gt1.trans_le hr_le))).symm ▸
            hz_norm)
        have hmul : 2 * Real.pi * ((s • z : ℍ) : ℂ).arg ≤ ℓ * Real.log r_max := by
          have := (div_le_iff₀ hℓ_pos).mp hlog; linarith
        dsimp [θ_max]; rw [le_div_iff₀ Real.two_pi_pos]; linarith
      let τ : ℍ := s • z
      have hτ_norm_pos : 0 < ‖(τ : ℂ)‖ :=
        norm_pos_iff.mpr fun h0 ↦ τ.im_pos.ne' (by rw [← UpperHalfPlane.coe_im, h0]; simp)
      set m : ℤ := -⌊Real.log ‖(τ : ℂ)‖ / ℓ⌋
      have ha_pos : 0 < a := zero_lt_one.trans ha
      have ha_pow_pos : 0 < a ^ m := zpow_pos ha_pos m
      have hpow_eq : a ^ m * ‖(τ : ℂ)‖ = Real.exp (Real.log ‖(τ : ℂ)‖ + (m : ℝ) * ℓ) := by
        rw [Real.exp_add, Real.exp_log hτ_norm_pos, hexp_zpow, mul_comm]
      have hnorm_scaled_ge1 : 1 ≤ a ^ m * ‖(τ : ℂ)‖ := by
        have hlog_ge : 0 ≤ Real.log ‖(τ : ℂ)‖ + (m : ℝ) * ℓ := by
          have h1 := (le_div_iff₀ hℓ_pos).mp (Int.floor_le (Real.log ‖(τ : ℂ)‖ / ℓ))
          push_cast [m]; linarith
        rw [hpow_eq]
        exact Real.one_le_exp_iff.mpr hlog_ge
      have hnorm_scaled_le_a : a ^ m * ‖(τ : ℂ)‖ ≤ a := by
        have hlog_le : Real.log ‖(τ : ℂ)‖ + (m : ℝ) * ℓ ≤ ℓ := by
          have h1 := (div_lt_iff₀ hℓ_pos).mp (Int.lt_floor_add_one (Real.log ‖(τ : ℂ)‖ / ℓ))
          push_cast [m]; linarith
        rw [hpow_eq]
        exact Real.exp_le_exp.mpr hlog_le
      have hm_rect : s • ((g₁ ^ m) • z) ∈ K_rect := by
        have hcoe : ((s • ((g₁ ^ m) • z) : ℍ) : ℂ) = (a : ℂ) ^ m * (τ : ℂ) := hs_zpow m z
        have hnorm_eq : ‖((s • ((g₁ ^ m) • z) : ℍ) : ℂ)‖ = a ^ m * ‖(τ : ℂ)‖ := by
          rw [hcoe, norm_mul, show (a : ℂ) ^ m = ((a ^ m : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg ha_pow_pos.le]
        have harg_eq : ((s • ((g₁ ^ m) • z) : ℍ) : ℂ).arg = (τ : ℂ).arg := by
          rw [hcoe, show (a : ℂ) ^ m = ((a ^ m : ℝ) : ℂ) by push_cast; rfl,
            Complex.arg_real_mul _ ha_pow_pos]
        have hre_abs : |(s • ((g₁ ^ m) • z)).re| ≤ a := by
          rw [← UpperHalfPlane.coe_re]
          exact (Complex.abs_re_le_norm _).trans (hnorm_eq.symm ▸ hnorm_scaled_le_a)
        have him_le : (s • ((g₁ ^ m) • z)).im ≤ a := by
          rw [← UpperHalfPlane.coe_im]
          exact (abs_le.mp ((Complex.abs_im_le_norm _).trans (hnorm_eq.symm ▸ hnorm_scaled_le_a))).2
        have him_ge : Real.sin θ_s ≤ (s • ((g₁ ^ m) • z)).im := by
          have him_sin : (s • ((g₁ ^ m) • z)).im =
              ‖((s • ((g₁ ^ m) • z) : ℍ) : ℂ)‖ * Real.sin ((τ : ℂ).arg) := by
            rw [← UpperHalfPlane.coe_im, ← harg_eq]
            exact (Complex.norm_mul_sin_arg _).symm
          rw [him_sin, hnorm_eq]
          have hsin_ge : Real.sin θ_s ≤ Real.sin ((τ : ℂ).arg) :=
            hθ_s_min ⟨hz_ge_θ₁, hz_le_θmax⟩
          calc Real.sin θ_s = 1 * Real.sin θ_s := (one_mul _).symm
            _ ≤ (a ^ m * ‖(τ : ℂ)‖) * Real.sin θ_s :=
                mul_le_mul_of_nonneg_right hnorm_scaled_ge1 hm_sin_pos.le
            _ ≤ (a ^ m * ‖(τ : ℂ)‖) * Real.sin ((τ : ℂ).arg) :=
                mul_le_mul_of_nonneg_left hsin_ge (mul_nonneg ha_pow_pos.le hτ_norm_pos.le)
        exact ⟨abs_le.mp hre_abs, ⟨him_ge, him_le⟩⟩
      have hm_band : (g₁ ^ m) • z ∈ K_band :=
        ⟨s • ((g₁ ^ m) • z), hm_rect, inv_smul_smul s _⟩
      rcases hg₁_or with rfl | rfl
      · exact ⟨m, hm_band⟩
      · exact ⟨-m, by simpa [zpow_neg] using hm_band⟩
  -- Dispatch on the sign of `x₀`.
  obtain ⟨n_dir, x₀, hx₀_ne, htend⟩ := hexists_limit
  rcases lt_or_gt_of_ne hx₀_ne with hx₀_neg | hx₀_pos
  · exact ⟨g, s₀, Or.inl rfl, hconj₀, hfinish g s₀ (Or.inl rfl) hconj₀ ⟨n_dir, x₀, hx₀_neg, htend⟩⟩
  · have hconj₁ : (TauCeti.pslS * s₀) * ((g⁻¹ : Γ) : PSL(2, ℝ)) * (TauCeti.pslS * s₀)⁻¹ =
        (Matrix.SpecialLinearGroup.dilation ℓ : PSL(2, ℝ)) := by
      have h1 : (TauCeti.pslS * s₀) * ((g⁻¹ : Γ) : PSL(2, ℝ)) * (TauCeti.pslS * s₀)⁻¹ =
          TauCeti.pslS * (s₀ * (g : PSL(2, ℝ)) * s₀⁻¹)⁻¹ * TauCeti.pslS := by
        rw [Subgroup.coe_inv, mul_inv_rev, TauCeti.pslS_inv]; group
      rw [h1, hconj₀, ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv,
        TauCeti.UpperHalfPlane.pslS_mul_dilation_mul_pslS (-ℓ), neg_neg]
    have htend₁ : Tendsto (fun n : ℕ ↦
        (((TauCeti.pslS * s₀) • ((h_esc * g ^ (n_dir n)) • UpperHalfPlane.I) : ℍ) : ℂ))
        atTop (nhds ((-x₀⁻¹ : ℝ) : ℂ)) := by
      have hinv : Tendsto (fun n : ℕ ↦
          -((s₀ • ((h_esc * g ^ (n_dir n)) • UpperHalfPlane.I) : ℍ) : ℂ)⁻¹)
          atTop (nhds ((-x₀⁻¹ : ℝ) : ℂ)) := by
        simpa using (htend.inv₀ (Complex.ofReal_ne_zero.mpr hx₀_ne)).neg
      refine hinv.congr' (Eventually.of_forall fun n ↦ ?_)
      have hs_eq : (TauCeti.pslS * s₀) • ((h_esc * g ^ (n_dir n)) • UpperHalfPlane.I) =
          TauCeti.pslS • (s₀ • ((h_esc * g ^ (n_dir n)) • UpperHalfPlane.I)) :=
        mul_smul TauCeti.pslS s₀ _
      dsimp only
      rw [hs_eq, TauCeti.UpperHalfPlane.pslS_smul, ModularGroup.coe_S_smul, neg_div, one_div]
    exact ⟨g⁻¹, TauCeti.pslS * s₀, Or.inr rfl, hconj₁,
      hfinish g⁻¹ (TauCeti.pslS * s₀) (Or.inr rfl) hconj₁
        ⟨n_dir, -x₀⁻¹, neg_lt_zero.mpr (inv_pos.mpr hx₀_pos), htend₁⟩⟩

end Fuchsian

end
