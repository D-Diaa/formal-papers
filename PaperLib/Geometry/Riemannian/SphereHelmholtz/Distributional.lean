/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SphereHelmholtz.Kernel

import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
import PaperLib.Geometry.Riemannian.DomainPoisson
import PaperLib.Geometry.Riemannian.IsometryLaplacian
import PaperLib.Geometry.Riemannian.SphereLaplacian
import PaperLib.Geometry.Riemannian.SphereMoments
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Distributional Fundamental-Solution Equation and `L¹`-Uniqueness for Spherical Helmholtz Kernels

Proves that `SphereHelmholtz.helmholtzKernel n ε` satisfies the distributional fundamental-solution
identity `∫_{Sⁿ} K_ε(x, y) (φ(x) - ε² Δ_{Sⁿ} φ(x)) dV(x) = φ(y)` for every `C²` test function
`φ : Sⁿ → ℝ` (`2 ≤ n`, `0 < ε`), establishes `L¹`-uniqueness via spherical harmonics and
Stone–Weierstrass density, and evaluates unit-mass and dipole eigenfunction integrals.

## Main declarations

* `SphereHelmholtz.integral_helmholtzKernel_mul_sub_laplaceBeltrami`,
  `SphereHelmholtz.integral_helmholtzKernel_mul_sub_laplaceBeltrami_of_infty`,
  `SphereHelmholtz.eq_ae_helmholtzKernel_of_forall_integral_eq`.
* `SphereHelmholtz.integral_helmholtzKernel_eq_one`,
  `SphereHelmholtz.integral_helmholtzKernel_mul_inner`,
  `SphereHelmholtz.integral_helmholtzKernel_sphereTwo_eq_one`,
  `SphereHelmholtz.integral_helmholtzKernel_mul_coord_sphereTwo`.
-/

public section

open Bundle Manifold MeasureTheory Metric Module Set Filter Function
open scoped ContDiff ENNReal InnerProductSpace Manifold Real Topology

noncomputable section

namespace SphereHelmholtz

/-! ### Section 1: Regularized Kernel Asymptotics and Distributional Identity -/

section Distributional

private lemma alpha_pos {d : ℕ} (hd : 2 ≤ d) : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
  have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma abs_inner_le_one (x y : sphere (0 : E) 1) : |⟪(x : E), (y : E)⟫_ℝ| ≤ 1 := by
  simpa [norm_eq_of_mem_sphere] using abs_real_inner_le_norm (x : E) (y : E)

private lemma inner_lt_one_of_ne {x y : sphere (0 : E) 1} (hxy : x ≠ y) :
    ⟪(x : E), (y : E)⟫_ℝ < 1 :=
  ((abs_le.mp (abs_inner_le_one x y)).2).lt_of_ne fun heq ↦ hxy (Subtype.ext
    ((inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)).mp heq))

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

private lemma contMDiff_inner_coe (y : sphere (0 : E) 1) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun z : sphere (0 : E) 1 ↦ ⟪(z : E), (y : E)⟫_ℝ) := by
  rw [show (fun z : sphere (0 : E) 1 ↦ ⟪(z : E), (y : E)⟫_ℝ) =
      (innerSL ℝ (y : E)) ∘ ((↑) : sphere (0 : E) 1 → E) from funext fun _ ↦ by
        simp [real_inner_comm]]
  exact ((innerSL ℝ (y : E)).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top

private lemma comp_inner_contMDiffAt {k : ℕ∞} {h : ℝ → ℝ} {y x : sphere (0 : E) 1}
    (hh : ContDiffAt ℝ k h ⟪(x : E), (y : E)⟫_ℝ) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ) k (fun z : sphere (0 : E) 1 ↦ h ⟪(z : E), (y : E)⟫_ℝ) x :=
  hh.comp_contMDiffAt (f := fun z : sphere (0 : E) 1 ↦ ⟪(z : E), (y : E)⟫_ℝ)
    ((contMDiff_inner_coe (n := n) y x).of_le (WithTop.coe_le_coe.mpr le_top))

private lemma laplaceBeltrami_comp_inner {h : ℝ → ℝ} (y x : sphere (0 : E) 1)
    (hh : ContDiffAt ℝ 2 h ⟪(x : E), (y : E)⟫_ℝ) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 n) (fun z : sphere (0 : E) 1 ↦ h ⟪(z : E), (y : E)⟫_ℝ) x =
      deriv (deriv h) ⟪(x : E), (y : E)⟫_ℝ * (1 - ⟪(x : E), (y : E)⟫_ℝ ^ 2) -
        (n : ℝ) * ⟪(x : E), (y : E)⟫_ℝ * deriv h ⟪(x : E), (y : E)⟫_ℝ := by
  let g : sphere (0 : E) 1 → ℝ := fun q ↦ ⟪(y : E), (q : E)⟫_ℝ
  have hgx : g x = ⟪(x : E), (y : E)⟫_ℝ := real_inner_comm _ _
  have hg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ g := by
    rw [show g = fun z : sphere (0 : E) 1 ↦ ⟪(z : E), (y : E)⟫_ℝ from
      funext fun _ ↦ real_inner_comm _ _]; exact contMDiff_inner_coe y
  rw [show (fun z : sphere (0 : E) 1 ↦ h ⟪(z : E), (y : E)⟫_ℝ) = h ∘ g from
      funext fun _ ↦ by simp [g, real_inner_comm],
    TauCeti.Manifold.laplaceBeltrami_comp_of_contDiffAt (I := 𝓡 n) (by rwa [hgx])
      ((hg x).of_le (by simp)), hgx,
    PaperLib.Geometry.Riemannian.laplaceBeltrami_inner_coe_sphere,
    TauCeti.norm_mgradient_inner_coe_sphere_sq, norm_eq_of_mem_sphere y, one_pow,
    real_inner_comm (y : E) (x : E)]; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma ae_ne_sphere (hn : 1 ≤ n) (z : sphere (0 : E) 1) :
    ∀ᵐ x ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1), x ≠ z := by
  rw [ae_iff]; simpa using TauCeti.riemannianVolume_sphere_singleton (E := E) hn z

private lemma cosh_sub_one_ge_tail {s : ℝ} (hs : 1 ≤ s) :
    (1 / 10 : ℝ) * Real.exp s ≤ Real.cosh s - 1 := by
  have h25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; exact h
  have hexps : (5 / 2 : ℝ) ≤ Real.exp s := h25.trans (Real.exp_le_exp.mpr hs)
  rw [Real.cosh_eq]; linarith [Real.exp_pos (-s)]

private lemma cosh_sub_one_ge_sq {s : ℝ} : s ^ 2 / 2 ≤ Real.cosh s - 1 := by
  suffices h : ∀ u : ℝ, 0 ≤ u → u ^ 2 / 2 ≤ Real.cosh u - 1 by
    rcases le_total 0 s with hs | hs
    · exact h s hs
    · simpa [Real.cosh_neg] using h (-s) (neg_nonneg.mpr hs)
  intro u hu
  have hm := monotoneOn_of_deriv_nonneg (f := fun t ↦ Real.cosh t - 1 - t ^ 2 / 2) (convex_Ici 0)
    (by fun_prop) (by fun_prop) fun x hx ↦ by
      have hd : HasDerivAt (fun t ↦ Real.cosh t - 1 - t ^ 2 / 2) (Real.sinh x - x) x := by
        convert ((Real.hasDerivAt_cosh x).sub_const 1).sub ((hasDerivAt_pow 2 x).div_const 2)
          using 1; ring
      rw [hd.deriv]; linarith [Real.self_le_sinh_iff.mpr (interior_subset hx)]
  have h0 := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu; norm_num at h0; linarith

private lemma one_sub_cos_ge_sq {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    (2 / Real.pi ^ 2) * r ^ 2 ≤ 1 - Real.cos r := by
  have hcos : 1 - Real.cos r = 2 * Real.sin (r / 2) ^ 2 := by
    have := Real.cos_two_mul (r / 2); rw [mul_div_cancel₀ _ two_ne_zero] at this
    linarith [Real.sin_sq_add_cos_sq (r / 2)]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (2 / Real.pi) * (r / 2))
    (Real.mul_le_sin (x := r / 2) (by linarith) (by linarith)) 2
  have heq : 2 * ((2 / Real.pi) * (r / 2)) ^ 2 = (2 / Real.pi ^ 2) * r ^ 2 := by ring
  rw [hcos]; linarith

private lemma rpow_cosh_sub_le {b q t s : ℝ} (hb : b < 1) (hq : 0 ≤ q) (ht : t ≤ b) :
    (Real.cosh s - t) ^ (-q) ≤ ((1 - max 0 b) / 2) ^ (-q) * Real.exp (-q * s) := by
  have hb' : max 0 b < 1 := max_lt zero_lt_one hb
  have hc : 0 < (1 - max 0 b) / 2 := by linarith
  have hge : (1 - max 0 b) / 2 * Real.exp s ≤ Real.cosh s - t := by
    have h1 := mul_nonneg (le_max_left 0 b) (sub_nonneg.mpr (Real.one_le_cosh s))
    have h2 : Real.exp s / 2 ≤ Real.cosh s := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-s)]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - max 0 b)
    linarith [ht.trans (le_max_right 0 b)]
  calc (Real.cosh s - t) ^ (-q) ≤ (((1 - max 0 b) / 2) * Real.exp s) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hc (Real.exp_pos s)) hge (neg_nonpos.mpr hq)
    _ = _ := by rw [Real.mul_rpow hc.le (Real.exp_pos s).le, ← Real.exp_mul, mul_comm s (-q)]

private lemma exp_mul_rpow_cosh_sub_le {b q k t s : ℝ} (hb : b < 1) (hq : 0 ≤ q) (ht : t ≤ b) :
    Real.exp (k * s) * (Real.cosh s - t) ^ (-q) ≤
      ((1 - max 0 b) / 2) ^ (-q) * Real.exp ((k - q) * s) :=
  (mul_le_mul_of_nonneg_left (rpow_cosh_sub_le hb hq ht (s := s)) (Real.exp_pos _).le).trans_eq
    (by rw [mul_left_comm, ← Real.exp_add]; ring_nf)

private lemma integrableOn_exp_of_bound {f : ℝ → ℝ} {a : ℝ} (C : ℝ) (ha : a < 0)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hb : ∀ s : ℝ, 0 < s → ‖f s‖ ≤ C * Real.exp (a * s)) : IntegrableOn f (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi ha 0).const_mul C).mono' hm
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hb s hs)

private lemma cont_rpow_cosh_sub {t q : ℝ} (ht : t < 1) :
    Continuous fun s : ℝ ↦ (Real.cosh s - t) ^ q :=
  (Real.continuous_cosh.sub continuous_const).rpow_const fun s ↦
    Or.inl (by dsimp only [Pi.sub_apply]; linarith [Real.one_le_cosh s])

private lemma half_le_cosh_sub_mul {η t s : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ht : |t| ≤ 1) :
    (1 / 2 : ℝ) * (Real.cosh s - t) ≤ Real.cosh s - η * t := by
  have h1 := Real.one_le_cosh s; rcases abs_le.mp ht with ⟨ht1, ht2⟩
  rcases le_total 0 t with h0 | h0 <;> nlinarith

private lemma inv_nat_add_two_le_half (k : ℕ) : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
  simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) ≤ (k : ℝ) + 2)

private lemma integrableOn_rpow_cosh_sub_of_lt {q b : ℝ} (hq : 0 < q) (hb : b < 1) {t : ℝ}
    (ht : t ≤ b) : IntegrableOn (fun s ↦ (Real.cosh s - t) ^ (-q)) (Ioi 0) :=
  integrableOn_exp_of_bound (((1 - max 0 b) / 2) ^ (-q)) (neg_lt_zero.mpr hq)
    (cont_rpow_cosh_sub (ht.trans_lt hb)).aestronglyMeasurable fun s _ ↦ by
      have htb : t < 1 := ht.trans_lt hb
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [Real.one_le_cosh s]) _)]
      exact rpow_cosh_sub_le hb hq.le ht

private lemma integrableOn_helmholtzInner_rpow_sub {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (t : ℝ) (ht : |t| ≤ 1) :
    IntegrableOn (fun s ↦ (helmholtzWeight (((d : ℝ) - 1) / 2) ε s - 1) *
        (Real.cosh s - η * t) ^ (-((((d : ℝ) - 1) / 2) + 2))) (Ioi 0) := by
  let α : ℝ := ((d : ℝ) - 1) / 2; have hα : 0 < α := alpha_pos hd
  have hκα := helmholtzKappa_lt hα hε; have hηt : η * t ≤ η := by nlinarith [(abs_le.mp ht).2]
  refine integrableOn_exp_of_bound (2 * ((1 - max 0 η) / 2) ^ (-(α + 2)))
    (by linarith : helmholtzKappa α ε - (α + 2) < 0)
    (((helmholtzWeight_contDiff α ε).continuous.sub continuous_const).mul
      (cont_rpow_cosh_sub (hηt.trans_lt hη1))).aestronglyMeasurable fun s hs ↦ ?_
  have hw1 : |helmholtzWeight α ε s - 1| ≤ 2 * Real.exp (helmholtzKappa α ε * s) :=
    (abs_sub _ _).trans (by
      have hws := abs_helmholtzWeight_le_kappa α ε s; rw [abs_of_pos hs] at hws
      rw [abs_one]; linarith [Real.one_le_exp (mul_nonneg (helmholtzKappa_nonneg α ε) hs.le)])
  have hp0 : 0 ≤ (Real.cosh s - η * t) ^ (-(α + 2)) :=
    Real.rpow_nonneg (by linarith [Real.one_le_cosh s, hηt.trans_lt hη1]) _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0]
  calc |helmholtzWeight α ε s - 1| * (Real.cosh s - η * t) ^ (-(α + 2))
      ≤ 2 * (Real.exp (helmholtzKappa α ε * s) * (Real.cosh s - η * t) ^ (-(α + 2))) := by
        linarith [mul_le_mul_of_nonneg_right hw1 hp0]
    _ ≤ 2 * (((1 - max 0 η) / 2) ^ (-(α + 2)) * Real.exp ((helmholtzKappa α ε - (α + 2)) * s)) :=
        mul_le_mul_of_nonneg_left (exp_mul_rpow_cosh_sub_le (q := α + 2)
          (k := helmholtzKappa α ε) (s := s) hη1 (by positivity) hηt) zero_le_two
    _ = _ := (mul_assoc _ _ _).symm

private lemma head_sq_rpow_integral_bound {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    Real.sin r ^ (d - 1) * ∫ s in Ioc (0 : ℝ) 1,
        s ^ 2 * (Real.cosh s - (1 - δ) * Real.cos r) ^ (-((((d : ℝ) - 1) / 2) + 2)) ≤
      δ ^ (-(1 / 2 : ℝ)) * (2 ^ ((((d : ℝ) - 1) / 2) + 2) *
        (2 / Real.pi ^ 2) ^ (-((d : ℝ) / 2)) * Real.sqrt (4 / Real.pi ^ 2) *
        ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2)) := by
  let α : ℝ := ((d : ℝ) - 1) / 2; let p : ℝ := α + 1 / 2; have hα : 0 < α := alpha_pos hd
  have hp_eq : p = (d : ℝ) / 2 := by dsimp [p, α]; ring
  have hp12 : 1 / 2 < p := by dsimp [p]; linarith
  let c₂ : ℝ := 2 / Real.pi ^ 2; let ν : ℝ := 2 * c₂ * r ^ 2
  have hc₂ : 0 < c₂ := by positivity
  have hν : 0 < ν := by positivity
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hr0.le hrpi.le
  have hηc : (1 - δ) * Real.cos r < 1 := by nlinarith [Real.cos_le_one r]
  have hint_sq : IntegrableOn (fun s : ℝ ↦ s ^ 2 * (Real.cosh s - (1 - δ) * Real.cos r) ^
      (-(α + 2))) (Ioc 0 1) :=
    ((continuous_pow 2).mul (cont_rpow_cosh_sub hηc)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hfac : (fun s : ℝ ↦ (s ^ 2 / 2 + c₂ * r ^ 2) ^ (-p)) =
      fun s ↦ (c₂ * r ^ 2) ^ (-p) * (1 + s ^ 2 / ν) ^ (-p) := funext fun s ↦ by
    have hsplit : s ^ 2 / 2 + c₂ * r ^ 2 = (c₂ * r ^ 2) * (1 + s ^ 2 / ν) := by
      dsimp [ν]; field_simp; ring
    rw [hsplit, Real.mul_rpow (by positivity) (by positivity)]
  have hdom_int : Integrable (fun s : ℝ ↦ (s ^ 2 / 2 + c₂ * r ^ 2) ^ (-p)) :=
    hfac ▸ (TauCeti.integrable_one_add_sq_div_rpow hν hp12).const_mul _
  have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, s ^ 2 * (Real.cosh s - (1 - δ) * Real.cos r) ^ (-(α + 2)) ≤
      2 ^ (α + 3 / 2) * δ ^ (-(1 / 2 : ℝ)) * (s ^ 2 / 2 + c₂ * r ^ 2) ^ (-p) := fun s _ ↦ by
    set D : ℝ := Real.cosh s - (1 - δ) * Real.cos r
    have hD_sq : s ^ 2 / 2 ≤ D := by linarith [cosh_sub_one_ge_sq (s := s), Real.cos_le_one r]
    have hD_δ : δ ≤ D := by nlinarith [Real.one_le_cosh s, Real.cos_le_one r]
    have hD_pos : 0 < D := hδ0.trans_le hD_δ
    have hsum : s ^ 2 / 2 + c₂ * r ^ 2 ≤ Real.cosh s - Real.cos r := by
      linarith [cosh_sub_one_ge_sq (s := s), one_sub_cos_ge_sq hr0.le hrpi.le]
    have hD_half : (1 / 2 : ℝ) * (s ^ 2 / 2 + c₂ * r ^ 2) ≤ D :=
      (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
        (half_le_cosh_sub_mul (by linarith) (by linarith) (Real.abs_cos_le_one r))
    have hDp : D ^ (-p) ≤ 2 ^ p * (s ^ 2 / 2 + c₂ * r ^ 2) ^ (-p) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) hD_half (by linarith : -p ≤ 0)).trans_eq
        (by rw [Real.mul_rpow (by positivity) (by positivity), one_div,
          Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv])
    calc s ^ 2 * D ^ (-(α + 2)) ≤ (2 * D) * D ^ (-(α + 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hD_pos.le _)
      _ = 2 * (D ^ (-(1 / 2 : ℝ)) * D ^ (-p)) := by
          have h1 : D * D ^ (-(α + 2)) = D ^ (1 + -(α + 2)) := by
            nth_rw 1 [← Real.rpow_one D]; exact (Real.rpow_add hD_pos 1 (-(α + 2))).symm
          rw [mul_assoc, h1, ← Real.rpow_add hD_pos]; congr 2; dsimp [p]; ring
      _ ≤ 2 * (δ ^ (-(1 / 2 : ℝ)) * (2 ^ p * (s ^ 2 / 2 + c₂ * r ^ 2) ^ (-p))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul
            (Real.rpow_le_rpow_of_nonpos hδ0 hD_δ (by norm_num)) hDp
            (Real.rpow_nonneg hD_pos.le _) (Real.rpow_nonneg hδ0.le _)) zero_le_two
      _ = 2 ^ (α + 3 / 2) * δ ^ (-(1 / 2 : ℝ)) * (s ^ 2 / 2 + c₂ * r ^ 2) ^ (-p) := by
          have h2p : (2 : ℝ) * (2 : ℝ) ^ p = (2 : ℝ) ^ (α + 3 / 2) := by
            nth_rw 1 [← Real.rpow_one (2 : ℝ)]
            rw [← Real.rpow_add two_pos]; congr 1; dsimp [p]; ring
          linear_combination δ ^ (-(1 / 2 : ℝ)) * (s ^ 2 / 2 + c₂ * r ^ 2) ^ (-p) * h2p
  have hint_full : ∫ s : ℝ, (s ^ 2 / 2 + c₂ * r ^ 2) ^ (-p) =
      c₂ ^ (-p) * Real.sqrt (4 / Real.pi ^ 2) * r ^ (-((d - 1 : ℕ) : ℝ)) *
        ProbabilityTheory.beta (1 / 2) α := by
    rw [hfac, integral_const_mul, TauCeti.integral_one_add_sq_div_rpow hν hp12,
      show p - 1 / 2 = α by dsimp [p]; ring, Real.mul_rpow hc₂.le (sq_nonneg r),
      show ν = (4 / Real.pi ^ 2) * r ^ 2 by dsimp [c₂, ν]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hr0.le, ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr0.le, Nat.cast_ofNat]
    have hrpow : r ^ (2 * -p) * r = r ^ (-((d - 1 : ℕ) : ℝ)) := by
      nth_rw 2 [← Real.rpow_one r]; rw [← Real.rpow_add hr0, Nat.cast_sub (by omega : 1 ≤ d),
        Nat.cast_one, hp_eq]; congr 1; ring
    calc _ = c₂ ^ (-p) * Real.sqrt (4 / Real.pi ^ 2) * (r ^ (2 * -p) * r) *
            ProbabilityTheory.beta (1 / 2) α := by ring
      _ = _ := by rw [hrpow]
  have h1 := (setIntegral_mono_on hint_sq (hdom_int.integrableOn.const_mul _) measurableSet_Ioc
    hpt).trans ((integral_const_mul _ _).le.trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hdom_int (.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _))
      (by positivity)))
  calc Real.sin r ^ (d - 1) * ∫ s in Ioc (0 : ℝ) 1,
        s ^ 2 * (Real.cosh s - (1 - δ) * Real.cos r) ^ (-(α + 2))
      ≤ r ^ (d - 1) * (2 ^ (α + 3 / 2) * δ ^ (-(1 / 2 : ℝ)) * (c₂ ^ (-p) *
          Real.sqrt (4 / Real.pi ^ 2) * r ^ (-((d - 1 : ℕ) : ℝ)) *
            ProbabilityTheory.beta (1 / 2) α)) :=
        mul_le_mul (pow_le_pow_left₀ hsin_nn (Real.sin_le hr0.le) _) (hint_full ▸ h1)
          (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ mul_nonneg (sq_nonneg _)
            (Real.rpow_nonneg (by linarith [Real.one_le_cosh s, hηc]) _)) (pow_nonneg hr0.le _)
    _ = δ ^ (-(1 / 2 : ℝ)) * (2 ^ (α + 3 / 2) * c₂ ^ (-p) * Real.sqrt (4 / Real.pi ^ 2) *
          ProbabilityTheory.beta (1 / 2) α) *
        (r ^ ((d - 1 : ℕ) : ℝ) * r ^ (-((d - 1 : ℕ) : ℝ))) := by rw [Real.rpow_natCast]; ring
    _ ≤ _ := by
        rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, mul_one, hp_eq]
        have h2le := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : α + 3 / 2 ≤ α + 2)
        have hbeta := (ProbabilityTheory.beta_pos (by norm_num : (0 : ℝ) < 1 / 2) hα).le
        gcongr

private lemma tendsto_inv_nat_add_two :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)

private lemma tendsto_sqrt_two_inv :
    Tendsto (fun k : ℕ ↦ Real.sqrt (2 * ((k : ℝ) + 2)⁻¹)) atTop (𝓝 0) := by
  have h20 : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_nat_add_two.const_mul 2
  rw [← Real.sqrt_zero]; exact (Real.continuous_sqrt.tendsto 0).comp h20

private lemma tendsto_ratio_cosh_sub_cos {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) :
    Tendsto (fun k : ℕ ↦ ((Real.cosh (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * τ) -
          (1 - ((k : ℝ) + 2)⁻¹) * Real.cos (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * ρ)) /
        ((k : ℝ) + 2)⁻¹)) atTop (𝓝 (τ ^ 2 + ρ ^ 2 + 1)) := by
  have ha0 := tendsto_sqrt_two_inv
  have h1 : Tendsto (fun k : ℕ ↦ (Real.cosh (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * τ) - 1) /
      ((k : ℝ) + 2)⁻¹) atTop (𝓝 (τ ^ 2)) := by
    have hrew : (fun k : ℕ ↦ (Real.cosh (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * τ) - 1) /
        ((k : ℝ) + 2)⁻¹) = fun k : ℕ ↦ τ ^ 2 * (Real.sinh (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) *
          τ / 2) / (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * τ / 2)) ^ 2 := funext fun k ↦ by
      set δ := ((k : ℝ) + 2)⁻¹; set u := Real.sqrt (2 * δ) * τ / 2
      have hδ : 0 < δ := by positivity
      have hcosh : Real.cosh (2 * u) - 1 = 2 * Real.sinh u ^ 2 := by
        rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq u]
      have hu2 : u ^ 2 = δ * τ ^ 2 / 2 := by
        dsimp [u]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [show Real.sqrt (2 * δ) * τ = 2 * u by dsimp [u]; ring, hcosh, div_pow, hu2]; field_simp
    rw [hrew]
    have hsinh : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[>] 0) (𝓝 1) := by
      simpa [div_eq_inv_mul] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
    have hu0 : Tendsto (fun k : ℕ ↦ Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * τ / 2) atTop (𝓝 0) := by
      simpa only [zero_mul, zero_div] using (ha0.mul_const τ).div_const 2
    have hcomp := (hsinh.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hu0, .of_forall fun k ↦ mem_Ioi.mpr (by positivity)⟩)).pow 2
    simpa only [Function.comp_def, one_pow, mul_one] using
      (tendsto_const_nhds (x := τ ^ 2)).mul hcomp
  have h2 : Tendsto (fun k : ℕ ↦ (1 - Real.cos (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * ρ)) /
      ((k : ℝ) + 2)⁻¹) atTop (𝓝 (ρ ^ 2)) := by
    have hrew : (fun k : ℕ ↦ (1 - Real.cos (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * ρ)) /
        ((k : ℝ) + 2)⁻¹) = fun k : ℕ ↦ ρ ^ 2 * (Real.sin (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) *
          ρ / 2) / (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * ρ / 2)) ^ 2 := funext fun k ↦ by
      set δ := ((k : ℝ) + 2)⁻¹; set u := Real.sqrt (2 * δ) * ρ / 2
      have hδ : 0 < δ := by positivity
      have hcos : 1 - Real.cos (2 * u) = 2 * Real.sin u ^ 2 := by
        rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq u]
      have hu2 : u ^ 2 = δ * ρ ^ 2 / 2 := by
        dsimp [u]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [show Real.sqrt (2 * δ) * ρ = 2 * u by dsimp [u]; ring, hcos, div_pow, hu2]; field_simp
    rw [hrew]
    have hsin : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[>] 0) (𝓝 1) := by
      simpa [div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
    have hu0 : Tendsto (fun k : ℕ ↦ Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * ρ / 2) atTop (𝓝 0) := by
      simpa only [zero_mul, zero_div] using (ha0.mul_const ρ).div_const 2
    have hcomp := (hsin.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hu0, .of_forall fun k ↦ mem_Ioi.mpr (by positivity)⟩)).pow 2
    simpa only [Function.comp_def, one_pow, mul_one] using
      (tendsto_const_nhds (x := ρ ^ 2)).mul hcomp
  have h3 : Tendsto (fun k : ℕ ↦ Real.cos (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * ρ)) atTop (𝓝 1) := by
    have hρ0 : Tendsto (fun k : ℕ ↦ Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * ρ) atTop (𝓝 0) := by
      simpa only [zero_mul] using ha0.mul_const ρ
    rw [← Real.cos_zero]; exact (Real.continuous_cos.tendsto 0).comp hρ0
  have hall : (fun k : ℕ ↦ ((Real.cosh (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * τ) -
      (1 - ((k : ℝ) + 2)⁻¹) * Real.cos (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * ρ)) /
        ((k : ℝ) + 2)⁻¹)) =
      fun k : ℕ ↦ (Real.cosh (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * τ) - 1) / ((k : ℝ) + 2)⁻¹ +
        (1 - Real.cos (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * ρ)) / ((k : ℝ) + 2)⁻¹ +
        Real.cos (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * ρ) := funext fun k ↦ by
    have : ((k : ℝ) + 2)⁻¹ ≠ 0 := by positivity
    field_simp; ring
  rw [hall]; exact (h1.add h2).add h3

private lemma approx_const_prod {d : ℕ} (hd : 2 ≤ d) :
    (4 * (((d : ℝ) - 1) / 2 + 1) * TauCeti.roundSphereVolume (d - 1) /
        TauCeti.roundSphereVolume d) *
      ((1 / 4 : ℝ) * ProbabilityTheory.beta (1 / 2) ((((d : ℝ) - 1) / 2) + 3 / 2) *
        ProbabilityTheory.beta ((((d : ℝ) - 1) / 2) + 1 / 2) 1) = 1 := by
  let α : ℝ := ((d : ℝ) - 1) / 2; have hα : 0 < α := alpha_pos hd
  have hd1 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (d - 1),
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma d, hd1,
    ProbabilityTheory.beta, ProbabilityTheory.beta, Real.Gamma_one, Real.Gamma_one_half_eq]
  have hpi : Real.pi ^ (((d : ℝ) + 1) / 2) = Real.pi ^ ((d : ℝ) / 2) * √Real.pi := by
    rw [show ((d : ℝ) + 1) / 2 = (d : ℝ) / 2 + 1 / 2 by ring, Real.rpow_add Real.pi_pos,
      Real.sqrt_eq_rpow]
  have hΓ1 : Real.Gamma (α + 2) = (α + 1) * Real.Gamma (α + 1) := by
    rw [show α + 2 = (α + 1) + 1 by ring, Real.Gamma_add_one (by positivity)]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h1 := (Real.Gamma_pos_of_pos (by positivity : 0 < ((d : ℝ) + 1) / 2)).ne'
  have h2 := (Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2)).ne'
  have h3 := (Real.Gamma_pos_of_pos (by positivity : 0 < α + 3 / 2)).ne'
  have h4 := (Real.sqrt_pos.2 Real.pi_pos).ne'; have h6 : α + 1 ≠ 0 := by positivity
  have h5 := (Real.rpow_pos_of_pos Real.pi_pos ((d : ℝ) / 2)).ne'
  have hα1 : α + 1 = ((d : ℝ) + 1) / 2 := by dsimp [α]; ring
  have hα12 : α + 1 / 2 = (d : ℝ) / 2 := by dsimp [α]; ring
  have hα32 : α + 3 / 2 = (d : ℝ) / 2 + 1 := by dsimp [α]; ring
  rw [show 1 / 2 + (α + 3 / 2) = α + 2 by ring, hΓ1, hα1, hα12, hα32, hpi]; field_simp

private lemma tendsto_approx_mass {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun k : ℕ ↦
      ((2 - ((k : ℝ) + 2)⁻¹) * ((((d : ℝ) - 1) / 2) + 1) * TauCeti.roundSphereVolume (d - 1) /
          ((2 : ℝ) ^ (((d : ℝ) - 1) / 2) * TauCeti.roundSphereVolume d)) *
        ∫ r in Ioo (0 : ℝ) Real.pi, Real.sin r ^ (d - 1) * (((k : ℝ) + 2)⁻¹ *
          ∫ s in Ioi (0 : ℝ), (Real.cosh s - (1 - ((k : ℝ) + 2)⁻¹) * Real.cos r) ^
            (-((((d : ℝ) - 1) / 2) + 2)))) atTop (𝓝 1) := by
  let α : ℝ := ((d : ℝ) - 1) / 2; have hα : 0 < α := alpha_pos hd
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))
  have hμ_ae : ∀ᵐ p : ℝ × ℝ ∂μ, p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    dsimp [μ]; rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  let F : ℕ → ℝ × ℝ → ℝ := fun k p ↦
    if p.1 < Real.pi / Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) then
      (Real.sin (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * p.1) / Real.sqrt (2 * ((k : ℝ) + 2)⁻¹)) ^
          (d - 1) *
        ((Real.cosh (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * p.2) -
            (1 - ((k : ℝ) + 2)⁻¹) * Real.cos (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * p.1)) /
          ((k : ℝ) + 2)⁻¹) ^ (-(α + 2))
    else 0
  let G0 : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ (d - 1) * (p.2 ^ 2 + p.1 ^ 2 + 1) ^ (-(α + 2))
  have hG0_inner : ∀ ρ : ℝ, 0 < ρ → IntegrableOn (fun τ : ℝ ↦ G0 (ρ, τ)) (Ioi 0) ∧
      ∫ τ in Ioi (0 : ℝ), G0 (ρ, τ) = (1 / 2 : ℝ) * ProbabilityTheory.beta (1 / 2) (α + 3 / 2) *
        (ρ ^ (d - 1) * (1 + ρ ^ 2) ^ (-(α + 3 / 2))) := fun ρ _ ↦ by
    let ν := ρ ^ 2 + 1; have hν : 0 < ν := by positivity
    have heq : (fun τ : ℝ ↦ G0 (ρ, τ)) =
        fun τ ↦ ρ ^ (d - 1) * ν ^ (-(α + 2)) * (1 + τ ^ 2 / ν) ^ (-(α + 2)) := funext fun τ ↦ by
      dsimp [G0]; rw [show τ ^ 2 + ρ ^ 2 + 1 = ν * (1 + τ ^ 2 / ν) by dsimp [ν]; field_simp; ring,
        Real.mul_rpow hν.le (by positivity)]; ring
    refine ⟨heq ▸ ((TauCeti.integrable_one_add_sq_div_rpow hν
        (by linarith)).const_mul _).integrableOn, ?_⟩
    rw [heq, integral_const_mul]
    have hhalf : ∫ τ in Ioi (0 : ℝ), (1 + τ ^ 2 / ν) ^ (-(α + 2)) =
        (1 / 2 : ℝ) * ∫ τ : ℝ, (1 + τ ^ 2 / ν) ^ (-(α + 2)) := by
      have ha := integral_comp_abs (f := fun τ : ℝ ↦ (1 + τ ^ 2 / ν) ^ (-(α + 2)))
      simp only [sq_abs] at ha; linarith
    rw [hhalf, TauCeti.integral_one_add_sq_div_rpow hν (by linarith),
      show α + 2 - 1 / 2 = α + 3 / 2 by ring, Real.sqrt_eq_rpow]
    have hpow : ν ^ (-(α + 2)) * ν ^ (1 / 2 : ℝ) = (1 + ρ ^ 2) ^ (-(α + 3 / 2)) := by
      rw [← Real.rpow_add hν]; congr 1 <;> ring
    calc _ = (1 / 2 : ℝ) * ProbabilityTheory.beta (1 / 2) (α + 3 / 2) *
            (ρ ^ (d - 1) * (ν ^ (-(α + 2)) * ν ^ (1 / 2 : ℝ))) := by ring
      _ = _ := by rw [hpow]
  have hG0_outer_int : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (d - 1) * (1 + ρ ^ 2) ^ (-(α + 3 / 2)))
      (Ioi 0) := by
    have hcont : Continuous (fun ρ : ℝ ↦ ρ ^ (d - 1) * (1 + ρ ^ 2) ^ (-(α + 3 / 2))) :=
      (continuous_pow _).mul ((continuous_const.add (continuous_pow 2)).rpow_const
        fun ρ ↦ Or.inl (by positivity : (1 : ℝ) + ρ ^ 2 ≠ 0))
    rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
    refine ⟨(integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne)).mono'
        hcont.aestronglyMeasurable ?_,
      ((integrableOn_Ioi_rpow_iff (s := -3) one_pos).mpr (by norm_num)).mono'
        hcont.aestronglyMeasurable ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hρ.1.le _),
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _)
        (pow_le_one₀ hρ.1.le hρ.2)).trans
        (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 1 < ρ)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hρ.le) _),
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      calc _ ≤ ρ ^ (d - 1) * (ρ ^ 2) ^ (-(α + 3 / 2)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
              (by linarith)) (pow_nonneg (zero_le_one.trans hρ.le) _)
        _ = ρ ^ (-3 : ℝ) := by
            rw [← Real.rpow_natCast ρ (d - 1), ← Real.rpow_natCast ρ 2,
              ← Real.rpow_mul (zero_le_one.trans hρ.le), ← Real.rpow_add (zero_lt_one.trans hρ)]
            congr 1; have := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ d)
            dsimp [α]; push_cast at this ⊢; linarith
  have hG0_int : Integrable G0 μ := by
    have hG0_meas : AEStronglyMeasurable G0 μ :=
      ((measurable_fst.pow_const (d - 1)).mul (((measurable_snd.pow_const 2).add
        (measurable_fst.pow_const 2)).add measurable_const |>.pow_const _)).aestronglyMeasurable
    rw [integrable_prod_iff hG0_meas]
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ ↦ (hG0_inner ρ hρ).1,
      IntegrableOn.congr_fun
        (hG0_outer_int.const_mul ((1 / 2 : ℝ) * ProbabilityTheory.beta (1 / 2) (α + 3 / 2)))
        (fun ρ hρ ↦ by
          dsimp [G0] at hG0_inner ⊢
          have hnn : ∀ τ, 0 ≤ ρ ^ (d - 1) * (τ ^ 2 + ρ ^ 2 + 1) ^ (-(α + 2)) := fun _ ↦
            mul_nonneg (pow_nonneg hρ.le _) (Real.rpow_nonneg (by positivity) _)
          rw [← (hG0_inner ρ hρ).2]
          exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦
            by rw [abs_of_nonneg (hnn τ)]) measurableSet_Ioi⟩
  have hdom_all : ∀ k : ℕ, ∀ᵐ p ∂μ, ‖F k p‖ ≤ (Real.pi ^ 2 / 2) ^ (α + 2) * G0 p := fun k ↦ by
    filter_upwards [hμ_ae] with p ⟨(hρ : 0 < p.1), (hτ : 0 < p.2)⟩
    dsimp [F, G0]; split_ifs with hlt
    · set δ := ((k : ℝ) + 2)⁻¹; set a := Real.sqrt (2 * δ)
      have hδ0 : 0 < δ := by positivity
      have hδ12 : δ ≤ 1 / 2 := inv_nat_add_two_le_half k
      have ha_pos : 0 < a := by positivity
      have ha2 : a ^ 2 = 2 * δ := Real.sq_sqrt (by positivity)
      have hv : a * p.1 < Real.pi := by rwa [lt_div_iff₀' ha_pos] at hlt
      have hsin_nn : 0 ≤ Real.sin (a * p.1) / a :=
        div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos ha_pos hρ).le hv.le) ha_pos.le
      have hsin_le : Real.sin (a * p.1) / a ≤ p.1 :=
        (div_le_iff₀ ha_pos).mpr ((Real.sin_le (mul_pos ha_pos hρ).le).trans_eq (mul_comm _ _))
      have hdenom : (2 / Real.pi ^ 2) * (p.2 ^ 2 + p.1 ^ 2 + 1) ≤
          (Real.cosh (a * p.2) - (1 - δ) * Real.cos (a * p.1)) / δ := by
        rw [le_div_iff₀ hδ0]
        have hcosh' : δ * p.2 ^ 2 ≤ Real.cosh (a * p.2) - 1 :=
          (by rw [mul_pow, ha2]; ring : δ * p.2 ^ 2 = (a * p.2) ^ 2 / 2) ▸ cosh_sub_one_ge_sq
        have h1c' : (4 / Real.pi ^ 2) * δ * p.1 ^ 2 ≤ 1 - Real.cos (a * p.1) :=
          (by rw [mul_pow, ha2]; ring : (4 / Real.pi ^ 2) * δ * p.1 ^ 2 =
            (2 / Real.pi ^ 2) * (a * p.1) ^ 2) ▸ one_sub_cos_ge_sq (mul_pos ha_pos hρ).le hv.le
        have hmul : (2 / Real.pi ^ 2) * δ * p.1 ^ 2 ≤ (1 - δ) * (1 - Real.cos (a * p.1)) :=
          calc (2 / Real.pi ^ 2) * δ * p.1 ^ 2
              = (1 / 2 : ℝ) * ((4 / Real.pi ^ 2) * δ * p.1 ^ 2) := by ring
            _ ≤ _ := mul_le_mul (by linarith) h1c' (by positivity) (by linarith)
        have hpi1 : (2 / Real.pi ^ 2) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by nlinarith [Real.two_le_pi])
        have ht1 : (2 / Real.pi ^ 2) * p.2 ^ 2 * δ ≤ δ * p.2 ^ 2 :=
          calc (2 / Real.pi ^ 2) * p.2 ^ 2 * δ = ((2 / Real.pi ^ 2) * p.2 ^ 2) * δ := by ring
            _ ≤ (1 * p.2 ^ 2) * δ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi1 (sq_nonneg _)) hδ0.le
            _ = δ * p.2 ^ 2 := by ring
        have ht3 : (2 / Real.pi ^ 2) * δ ≤ δ := mul_le_of_le_one_left hδ0.le hpi1
        have hsplit : Real.cosh (a * p.2) - (1 - δ) * Real.cos (a * p.1) =
            (Real.cosh (a * p.2) - 1) + δ + (1 - δ) * (1 - Real.cos (a * p.1)) := by ring
        have hlhs : (2 / Real.pi ^ 2) * (p.2 ^ 2 + p.1 ^ 2 + 1) * δ = (2 / Real.pi ^ 2) *
            p.2 ^ 2 * δ + (2 / Real.pi ^ 2) * δ * p.1 ^ 2 + (2 / Real.pi ^ 2) * δ := by ring
        linarith
      have hrpow : ((Real.cosh (a * p.2) - (1 - δ) * Real.cos (a * p.1)) / δ) ^ (-(α + 2)) ≤
          (Real.pi ^ 2 / 2) ^ (α + 2) * (p.2 ^ 2 + p.1 ^ 2 + 1) ^ (-(α + 2)) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) hdenom (by linarith)).trans_eq
          (by rw [Real.mul_rpow (by positivity) (by positivity),
            show (2 / Real.pi ^ 2 : ℝ) = (Real.pi ^ 2 / 2)⁻¹ by field_simp,
            Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv])
      have hposD : 0 ≤ (Real.cosh (a * p.2) - (1 - δ) * Real.cos (a * p.1)) / δ :=
        div_nonneg (by nlinarith [Real.one_le_cosh (a * p.2), Real.cos_le_one (a * p.1)]) hδ0.le
      rw [abs_mul, abs_of_nonneg (pow_nonneg hsin_nn _), abs_of_nonneg (Real.rpow_nonneg hposD _)]
      exact (mul_le_mul (pow_le_pow_left₀ hsin_nn hsin_le _) hrpow (Real.rpow_nonneg hposD _)
        (pow_nonneg hρ.le _)).trans_eq (by ring)
    · rw [abs_zero]; exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hρ.le _)
        (Real.rpow_nonneg (by positivity) _))
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) μ := fun k ↦
    (Measurable.ite (measurableSet_Iio.preimage measurable_fst)
      ((((Real.continuous_sin.measurable.comp (measurable_const.mul measurable_fst)).div_const
        _).pow_const _).mul
        ((((Real.continuous_cosh.measurable.comp (measurable_const.mul measurable_snd)).sub
          (measurable_const.mul (Real.continuous_cos.measurable.comp
            (measurable_const.mul measurable_fst)))).div_const _).pow_const _))
      measurable_const).aestronglyMeasurable
  have hF_lim : ∀ᵐ p ∂μ, Tendsto (fun k ↦ F k p) atTop (𝓝 (G0 p)) := by
    filter_upwards [hμ_ae] with p ⟨(hρ : 0 < p.1), (hτ : 0 < p.2)⟩
    have ha0 := tendsto_sqrt_two_inv
    have hev_lt : ∀ᶠ k : ℕ in atTop, p.1 < Real.pi / Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) := by
      have htop : Tendsto (fun k : ℕ ↦ Real.pi * (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹))⁻¹) atTop
          atTop := Tendsto.const_mul_atTop Real.pi_pos (tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.mpr ⟨ha0, .of_forall fun k ↦ mem_Ioi.mpr (by positivity)⟩))
      exact (htop.eventually_gt_atTop p.1).mono fun k hk ↦ by rwa [div_eq_mul_inv]
    have hsin : Tendsto (fun k : ℕ ↦
        (Real.sin (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * p.1) / Real.sqrt (2 * ((k : ℝ) + 2)⁻¹)) ^
          (d - 1)) atTop (𝓝 (p.1 ^ (d - 1))) := by
      have h0 : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[>] 0) (𝓝 1) := by
        simpa [div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
      have hu0 : Tendsto (fun k : ℕ ↦ Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * p.1) atTop (𝓝 0) := by
        simpa only [zero_mul] using ha0.mul_const p.1
      have h1 : Tendsto (fun k : ℕ ↦ p.1 * (Real.sin (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * p.1) /
          (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * p.1))) atTop (𝓝 p.1) := by
        simpa only [Function.comp_def, mul_one] using (tendsto_const_nhds (x := p.1)).mul
          (h0.comp (tendsto_nhdsWithin_iff.mpr
            ⟨hu0, .of_forall fun k ↦ mem_Ioi.mpr (by positivity)⟩))
      have hrew : (fun k : ℕ ↦ Real.sin (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * p.1) /
          Real.sqrt (2 * ((k : ℝ) + 2)⁻¹)) = fun k : ℕ ↦ p.1 *
            (Real.sin (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * p.1) /
              (Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) * p.1)) := funext fun k ↦ by
        have : Real.sqrt (2 * ((k : ℝ) + 2)⁻¹) ≠ 0 := by positivity
        field_simp
      exact (hrew ▸ h1).pow (d - 1)
    have hden := (Real.continuousAt_rpow_const _ (-(α + 2)) (Or.inl (by positivity))).tendsto.comp
      (tendsto_ratio_cosh_sub_cos hρ hτ)
    refine (hsin.mul hden).congr' (hev_lt.mono fun k hk ↦ ?_)
    dsimp only [F, Function.comp_def]; rw [ite_eq_left hk]
  have hlim_int := tendsto_integral_of_dominated_convergence
    (fun p ↦ (Real.pi ^ 2 / 2) ^ (α + 2) * G0 p) hF_meas (hG0_int.const_mul _) hdom_all hF_lim
  have hG0_val : ∫ p : ℝ × ℝ, G0 p ∂μ = (1 / 4 : ℝ) *
      ProbabilityTheory.beta (1 / 2) (α + 3 / 2) * ProbabilityTheory.beta (α + 1 / 2) 1 := by
    rw [MeasureTheory.integral_prod G0 hG0_int]
    have hrew : ∫ ρ in Ioi (0 : ℝ), ∫ τ in Ioi (0 : ℝ), G0 (ρ, τ) =
        ((1 / 2 : ℝ) * ProbabilityTheory.beta (1 / 2) (α + 3 / 2)) *
          ∫ ρ in Ioi (0 : ℝ), ρ ^ (d - 1) * (1 + ρ ^ 2) ^ (-(α + 3 / 2)) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦
        (hG0_inner ρ hρ).2
    have hbeta2 := TauCeti.integral_rpow_mul_one_add_sq_rpow (s := (d : ℝ)) (r := (d : ℝ) + 2)
      (by exact_mod_cast (by omega : 0 < d)) (by linarith)
    have houter : ∫ ρ in Ioi (0 : ℝ), ρ ^ (d - 1) * (1 + ρ ^ 2) ^ (-(α + 3 / 2)) =
        ProbabilityTheory.beta (α + 1 / 2) 1 / 2 := by
      convert hbeta2 using 1
      · refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
        rw [← Real.rpow_natCast ρ (d - 1), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        congr 2; dsimp [α]; ring
      · congr 1; dsimp [α]; ring_nf
    rw [hrew, houter]; ring
  have hsub_eq : ∀ k : ℕ,
      ∫ r in Ioo (0 : ℝ) Real.pi, Real.sin r ^ (d - 1) * (((k : ℝ) + 2)⁻¹ *
          ∫ s in Ioi (0 : ℝ), (Real.cosh s - (1 - ((k : ℝ) + 2)⁻¹) * Real.cos r) ^ (-(α + 2))) =
        (2 : ℝ) ^ (α + 1) * ∫ p : ℝ × ℝ, F k p ∂μ := fun k ↦ by
    set δ := ((k : ℝ) + 2)⁻¹; set a := Real.sqrt (2 * δ)
    have hδ0 : 0 < δ := by positivity
    have hδ12 : δ ≤ 1 / 2 := inv_nat_add_two_le_half k
    have ha0 : 0 < a := by positivity
    have ha2 : a ^ 2 = 2 * δ := Real.sq_sqrt (by positivity)
    have hF_int : Integrable (F k) μ := (hG0_int.const_mul ((Real.pi ^ 2 / 2) ^ (α + 2))).mono'
      (hF_meas k) (hdom_all k)
    have him : (fun ρ : ℝ ↦ a * ρ) '' Ioo 0 (Real.pi / a) = Ioo 0 Real.pi := by
      ext r; refine ⟨fun ⟨ρ, hρ, h⟩ ↦ h ▸ ⟨mul_pos ha0 hρ.1, (lt_div_iff₀' ha0).mp hρ.2⟩,
        fun hr ↦ ⟨r / a, ⟨div_pos hr.1 ha0, div_lt_div_of_pos_right hr.2 ha0⟩,
          mul_div_cancel₀ _ ha0.ne'⟩⟩
    rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun ρ _ ↦ by simpa using ((hasDerivAt_id ρ).const_mul a).hasDerivWithinAt)
      (fun _ _ _ _ hxy ↦ mul_left_cancel₀ ha0.ne' hxy),
      MeasureTheory.integral_prod (F k) hF_int, ← integral_const_mul,
      show ∫ ρ in Ioo 0 (Real.pi / a), |a| • (Real.sin (a * ρ) ^ (d - 1) * (δ *
        ∫ s in Ioi (0 : ℝ), (Real.cosh s - (1 - δ) * Real.cos (a * ρ)) ^ (-(α + 2)))) =
        ∫ ρ in Ioi (0 : ℝ), if ρ < Real.pi / a then a * (Real.sin (a * ρ) ^ (d - 1) * (δ *
          ∫ s in Ioi (0 : ℝ), (Real.cosh s - (1 - δ) * Real.cos (a * ρ)) ^ (-(α + 2)))) else 0
        from by
      have hinter : Ioo (0 : ℝ) (Real.pi / a) = Ioi 0 ∩ Iio (Real.pi / a) := Ioi_inter_Iio
      rw [hinter, inter_comm, ← Measure.restrict_restrict measurableSet_Iio,
        ← integral_indicator measurableSet_Iio]
      exact setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ by
        split_ifs with hlt
        · rw [indicator_of_mem hlt, smul_eq_mul, abs_of_pos ha0]
        · exact indicator_of_notMem hlt _,
      show (fun ρ : ℝ ↦ (2 : ℝ) ^ (α + 1) * ∫ τ in Ioi (0 : ℝ), F k (ρ, τ)) =
        fun ρ ↦ if ρ < Real.pi / a then
          (2 : ℝ) ^ (α + 1) * ∫ τ in Ioi (0 : ℝ), F k (ρ, τ) else 0 from funext fun ρ ↦ by
        split_ifs with hlt
        · rfl
        · simp [show ∀ τ, F k (ρ, τ) = 0 from fun _ ↦ by dsimp [F]; rw [ite_eq_right hlt]]]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
    split_ifs with hlt
    · have hs_sub : ∫ s in Ioi (0 : ℝ), (Real.cosh s - (1 - δ) * Real.cos (a * ρ)) ^ (-(α + 2)) =
          a * ∫ τ in Ioi (0 : ℝ),
            (Real.cosh (a * τ) - (1 - δ) * Real.cos (a * ρ)) ^ (-(α + 2)) := by
        have h := integral_comp_mul_left_Ioi
          (fun s ↦ (Real.cosh s - (1 - δ) * Real.cos (a * ρ)) ^ (-(α + 2))) 0 ha0
        rw [mul_zero, smul_eq_mul] at h; rw [h, mul_inv_cancel_left₀ ha0.ne']
      have htau_eq : ∫ τ in Ioi (0 : ℝ), F k (ρ, τ) =
          (Real.sin (a * ρ) / a) ^ (d - 1) * δ ^ (α + 2) * ∫ τ in Ioi (0 : ℝ),
            (Real.cosh (a * τ) - (1 - δ) * Real.cos (a * ρ)) ^ (-(α + 2)) := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
        dsimp [F]; rw [ite_eq_left hlt]
        have hpos : 0 ≤ Real.cosh (a * τ) - (1 - δ) * Real.cos (a * ρ) := by
          nlinarith [Real.one_le_cosh (a * τ), Real.cos_le_one (a * ρ)]
        have h1 : ((Real.cosh (a * τ) - (1 - δ) * Real.cos (a * ρ)) / δ) ^ (-(α + 2)) =
            δ ^ (α + 2) * (Real.cosh (a * τ) - (1 - δ) * Real.cos (a * ρ)) ^ (-(α + 2)) := by
          rw [div_eq_mul_inv, Real.mul_rpow hpos (inv_nonneg.mpr hδ0.le), Real.inv_rpow hδ0.le,
            Real.rpow_neg hδ0.le, inv_inv]; ring
        rw [h1]; ring
      have ha_pow : a * δ * a * a ^ (d - 1) = (2 : ℝ) ^ (α + 1) * δ ^ (α + 2) := by
        have h2a : a ^ (d - 1) = (2 * δ) ^ α := by
          rw [← Real.rpow_natCast a (d - 1),
            show a = (2 * δ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow (2 * δ),
            ← Real.rpow_mul (by positivity)]
          congr 1; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; dsimp [α]; ring
        rw [mul_assoc a δ a, mul_comm δ a, ← mul_assoc a a δ, ← sq a, ha2, h2a,
          Real.mul_rpow (by positivity) hδ0.le, Real.rpow_add two_pos, Real.rpow_one,
          show δ ^ (α + 2) = δ * δ * δ ^ α by rw [Real.rpow_add hδ0, Real.rpow_two]; ring]; ring
      have hsin_pow : Real.sin (a * ρ) ^ (d - 1) =
          a ^ (d - 1) * (Real.sin (a * ρ) / a) ^ (d - 1) := by
        rw [← mul_pow, mul_div_cancel₀ _ ha0.ne']
      set J := ∫ τ in Ioi (0 : ℝ), (Real.cosh (a * τ) - (1 - δ) * Real.cos (a * ρ)) ^ (-(α + 2))
      rw [hs_sub, htau_eq, hsin_pow]
      calc a * (a ^ (d - 1) * (Real.sin (a * ρ) / a) ^ (d - 1) * (δ * (a * J)))
          = (a * δ * a * a ^ (d - 1)) * ((Real.sin (a * ρ) / a) ^ (d - 1) * J) := by ring
        _ = (2 : ℝ) ^ (α + 1) * ((Real.sin (a * ρ) / a) ^ (d - 1) * δ ^ (α + 2) * J) := by
            rw [ha_pow]; ring
    · rfl
  have hfront : Tendsto (fun k : ℕ ↦
      ((2 - ((k : ℝ) + 2)⁻¹) * (α + 1) * TauCeti.roundSphereVolume (d - 1) /
          ((2 : ℝ) ^ α * TauCeti.roundSphereVolume d)) * (2 : ℝ) ^ (α + 1)) atTop
      (𝓝 (4 * (α + 1) * TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d)) := by
    have h2 : (2 : ℝ) ^ (α + 1) = 2 * (2 : ℝ) ^ α := by
      rw [Real.rpow_add two_pos, Real.rpow_one]; ring
    rw [show (fun k : ℕ ↦ ((2 - ((k : ℝ) + 2)⁻¹) * (α + 1) * TauCeti.roundSphereVolume (d - 1) /
          ((2 : ℝ) ^ α * TauCeti.roundSphereVolume d)) * (2 : ℝ) ^ (α + 1)) =
        fun k : ℕ ↦ (2 - ((k : ℝ) + 2)⁻¹) * 2 * (α + 1) * TauCeti.roundSphereVolume (d - 1) /
          TauCeti.roundSphereVolume d from funext fun k ↦ by
      rw [h2]; have : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'; field_simp]
    have hlim2 := (((((tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_inv_nat_add_two).mul_const
      2).mul_const (α + 1)).mul_const (TauCeti.roundSphereVolume (d - 1))).div_const
      (TauCeti.roundSphereVolume d)
    convert hlim2 using 2; ring
  have hlim_all := hfront.mul hlim_int; rw [hG0_val, approx_const_prod hd] at hlim_all
  exact hlim_all.congr fun k ↦ by have hk := hsub_eq k; dsimp only [α] at hk ⊢; rw [hk]; ring

/-- **Distributional fundamental-solution equation on `Sⁿ`.** For `2 ≤ n`, `0 < ε`, `y ∈ Sⁿ`, and
every `C²` test function `φ`, `∫ K_ε(x, y) (φ x - ε² Δ_{Sⁿ} φ x) dV(x) = φ y`. -/
theorem integral_helmholtzKernel_mul_sub_laplaceBeltrami
    (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (y : sphere (0 : E) 1)
    {φ : sphere (0 : E) 1 → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 φ) :
    ∫ x : sphere (0 : E) 1,
        helmholtzKernel n ε x y * (φ x - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ x)
      ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) = φ y := by
  let vol := TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  let α : ℝ := ((n : ℝ) - 1) / 2; have hα : 0 < α := alpha_pos hn
  let C := helmholtzPrefactor n ε; have hC : 0 < C := helmholtzPrefactor_pos hn hε
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹; let η : ℕ → ℝ := fun k ↦ 1 - δ k
  have hδ_pos : ∀ k, 0 < δ k := fun _ ↦ by positivity
  have hδ_le : ∀ k, δ k ≤ 1 / 2 := inv_nat_add_two_le_half
  have hη_ge : ∀ k, 1 / 2 ≤ η k := fun k ↦ by dsimp [η]; linarith [hδ_le k]
  have hη_lt : ∀ k, η k < 1 := fun k ↦ by dsimp [η]; linarith [hδ_pos k]
  have h1η_nn : ∀ k, 0 ≤ 1 - η k ^ 2 := fun k ↦ by nlinarith [hη_ge k, hη_lt k]
  let K : ℕ → sphere (0 : E) 1 → ℝ := fun k x ↦
    C * helmholtzInnerSeq α ε 0 (η k * ⟪(x : E), (y : E)⟫_ℝ)
  let A : ℕ → sphere (0 : E) 1 → ℝ := fun k x ↦
    ε ^ 2 * (1 - η k ^ 2) * C * α * (α + 1) *
      ∫ s in Ioi (0 : ℝ), (Real.cosh s - η k * ⟪(x : E), (y : E)⟫_ℝ) ^ (-(α + 2))
  let B : ℕ → sphere (0 : E) 1 → ℝ := fun k x ↦
    ε ^ 2 * (1 - η k ^ 2) * C * α * (α + 1) *
      ∫ s in Ioi (0 : ℝ), (helmholtzWeight α ε s - 1) *
        (Real.cosh s - η k * ⟪(x : E), (y : E)⟫_ℝ) ^ (-(α + 2))
  have hq_lt : ∀ k (x : sphere (0 : E) 1), η k * ⟪(x : E), (y : E)⟫_ℝ < 1 := fun k x ↦ by
    nlinarith [hη_ge k, hη_lt k, (abs_le.mp (abs_inner_le_one x y)).2]
  have hK_cd : ∀ k, ContMDiff (𝓡 n) 𝓘(ℝ) 2 (K k) := fun k x ↦
    comp_inner_contMDiffAt (k := 2) ((contDiffAt_const.mul
      ((helmholtzInnerSeq_contDiffOn_infty hα hε).contDiffAt
        (isOpen_Iio.mem_nhds (mem_Iio.mpr (hq_lt k x))) |>.comp _
        (contDiffAt_const.mul contDiffAt_id))).of_le (by simp))
  have hK_pde : ∀ k x, K k x - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K k) x =
      A k x + B k x := fun k x ↦ by
    set t := ⟪(x : E), (y : E)⟫_ℝ; set q := η k * t; have hq : q < 1 := hq_lt k x
    have hh : ContDiffAt ℝ 2 (fun u ↦ C * helmholtzInnerSeq α ε 0 (η k * u)) t :=
      (contDiffAt_const.mul ((helmholtzInnerSeq_contDiffOn_infty hα hε).contDiffAt
        (isOpen_Iio.mem_nhds (mem_Iio.mpr hq)) |>.comp _
        (contDiffAt_const.mul contDiffAt_id))).of_le (by simp)
    have hΔ := laplaceBeltrami_comp_inner (n := n) y x hh
    change TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K k) x = _ at hΔ
    have hd1_fn : ∀ u, η k * u < 1 → deriv (fun v ↦ C * helmholtzInnerSeq α ε 0 (η k * v)) u =
        C * η k * deriv (helmholtzInnerSeq α ε 0) (η k * u) := fun u hu ↦ by
      have h : HasDerivAt (fun v ↦ C * helmholtzInnerSeq α ε 0 (η k * v))
          (C * (((α + (0 : ℕ)) * helmholtzInnerSeq α ε (0 + 1) (η k * u)) * (η k * 1))) u :=
        ((hasDerivAt_helmholtzInnerSeq hα hε 0 hu).2.comp u
          ((hasDerivAt_id u).const_mul (η k))).const_mul C
      rw [h.deriv, deriv_helmholtzInnerSeq_zero hα hε hu]; simp; ring
    have hd2 : deriv (deriv (fun u ↦ C * helmholtzInnerSeq α ε 0 (η k * u))) t =
        C * η k ^ 2 * deriv (deriv (helmholtzInnerSeq α ε 0)) q := by
      have hopen_q : IsOpen {u : ℝ | η k * u < 1} :=
        isOpen_Iio.preimage (continuous_const.mul continuous_id)
      have hev : deriv (fun u ↦ C * helmholtzInnerSeq α ε 0 (η k * u)) =ᶠ[𝓝 t]
          fun u ↦ C * η k * deriv (helmholtzInnerSeq α ε 0) (η k * u) :=
        Filter.mem_of_superset (hopen_q.mem_nhds hq) fun u hu ↦ hd1_fn u hu
      have hcd1 : DifferentiableAt ℝ (deriv (helmholtzInnerSeq α ε 0)) q :=
        (((contDiffOn_helmholtzInnerSeq hα hε 2 0).deriv_of_isOpen isOpen_Iio (m := 1)
          (by norm_num)).differentiableOn one_ne_zero q hq).differentiableAt
          (isOpen_Iio.mem_nhds (mem_Iio.mpr hq))
      have h : HasDerivAt (fun u ↦ C * η k * deriv (helmholtzInnerSeq α ε 0) (η k * u))
          (C * η k * (deriv (deriv (helmholtzInnerSeq α ε 0)) q * (η k * 1))) t :=
        (hcd1.hasDerivAt.comp t ((hasDerivAt_id t).const_mul (η k))).const_mul (C * η k)
      rw [hev.deriv_eq, h.deriv]; ring
    have hI2 : helmholtzInnerSeq α ε 2 q =
        (∫ s in Ioi (0 : ℝ), (Real.cosh s - q) ^ (-(α + 2))) +
        ∫ s in Ioi (0 : ℝ), (helmholtzWeight α ε s - 1) * (Real.cosh s - q) ^ (-(α + 2)) := by
      rw [helmholtzInnerSeq_def, ← integral_add
        (integrableOn_rpow_cosh_sub_of_lt (by positivity) hq le_rfl)
        (integrableOn_helmholtzInner_rpow_sub hn hε (by linarith [hη_ge k]) (hη_lt k) t
          (abs_inner_le_one x y))]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by push_cast; ring
    have hsplit : K k x - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K k) x =
        ε ^ 2 * (1 - η k ^ 2) * C * deriv (deriv (helmholtzInnerSeq α ε 0)) q := by
      rw [hΔ, hd1_fn t hq, hd2]; dsimp [K]
      have hode := helmholtzInnerSeq_ode hn hε hq; have hεne : ε ≠ 0 := hε.ne'
      calc _ = C * (helmholtzInnerSeq α ε 0 q - ε ^ 2 *
            ((1 - q ^ 2) * deriv (deriv (helmholtzInnerSeq α ε 0)) q -
              (n : ℝ) * q * deriv (helmholtzInnerSeq α ε 0) q)) +
          ε ^ 2 * (1 - η k ^ 2) * C * deriv (deriv (helmholtzInnerSeq α ε 0)) q := by
            dsimp [q]; ring
        _ = _ := by rw [hode]; field_simp; ring
    rw [hsplit, deriv_deriv_helmholtzInnerSeq_zero hα hε hq, hI2]; dsimp [A, B, q]; ring
  let g : sphere (0 : E) 1 → ℝ := fun x ↦
    φ x - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ x
  have hg_cont : Continuous g :=
    hφ.continuous.sub (continuous_const.mul (TauCeti.Manifold.continuous_laplaceBeltrami hφ))
  let Fφ : C(sphere (0 : E) 1, ℝ) := ⟨φ, hφ.continuous⟩
  let Fg : C(sphere (0 : E) 1, ℝ) := ⟨g, hg_cont⟩
  have hpre_nn : ∀ k, 0 ≤ ε ^ 2 * (1 - η k ^ 2) * C * α * (α + 1) := fun k ↦ by
    have := h1η_nn k; positivity
  have hA_nonneg : ∀ k x, 0 ≤ A k x := fun k x ↦
    mul_nonneg (hpre_nn k) (setIntegral_nonneg measurableSet_Ioi fun s _ ↦
      Real.rpow_nonneg (by linarith [Real.one_le_cosh s, (hq_lt k x).le]) _)
  have hA_int : ∀ k, Integrable (A k) vol := fun k ↦ by
    have hm : Measurable (A k) := measurable_const.mul
      ((((Real.continuous_cosh.measurable.comp measurable_fst).sub
        (measurable_const.mul ((continuous_subtype_val.inner continuous_const).measurable.comp
          measurable_snd))).pow_const _).stronglyMeasurable.integral_prod_left'.measurable)
    refine (integrable_const (ε ^ 2 * (1 - η k ^ 2) * C * α * (α + 1) *
      ∫ s in Ioi (0 : ℝ), (Real.cosh s - η k) ^ (-(α + 2)))).mono' hm.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    have hle1 : η k * ⟪(x : E), (y : E)⟫_ℝ ≤ η k := by
      nlinarith [hη_ge k, (abs_le.mp (abs_inner_le_one x y)).2]
    rw [Real.norm_eq_abs, abs_of_nonneg (hA_nonneg k x)]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_on
      (integrableOn_rpow_cosh_sub_of_lt (by positivity) (hη_lt k) hle1)
      (integrableOn_rpow_cosh_sub_of_lt (by positivity) (hη_lt k) le_rfl) measurableSet_Ioi
      fun s _ ↦ Real.rpow_le_rpow_of_nonpos
        (by linarith [Real.one_le_cosh s, hη_lt k]) (by linarith) (by linarith))
      (hpre_nn k)
  have hB_int : ∀ k, Integrable (B k) vol := fun k ↦ by
    have hC_int : Integrable
        (fun x ↦ K k x - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K k) x) vol :=
      ((hK_cd k).continuous.sub (continuous_const.mul
        (TauCeti.Manifold.continuous_laplaceBeltrami (hK_cd k)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hC_int.sub (hA_int k)).congr (.of_forall fun x ↦ by
      dsimp only [Pi.sub_apply]; linarith [hK_pde k x])
  have hIBP : ∀ k, ∫ x, K k x * g x ∂vol = ∫ x, A k x * φ x ∂vol + ∫ x, B k x * φ x ∂vol :=
    fun k ↦ by
      have h1 : Integrable (fun x ↦ K k x * φ x) vol :=
        ((hK_cd k).continuous.mul hφ.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable
          (fun x ↦ ε ^ 2 * (K k x * TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ x)) vol :=
        (((hK_cd k).continuous.mul
          (TauCeti.Manifold.continuous_laplaceBeltrami hφ)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul (ε ^ 2)
      have h3 : Integrable
          (fun x ↦ ε ^ 2 * (TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K k) x * φ x)) vol :=
        (((TauCeti.Manifold.continuous_laplaceBeltrami (hK_cd k)).mul
          hφ.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul (ε ^ 2)
      have hgreen := TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left
        (I := 𝓡 n) (M := sphere (0 : E) 1) (hK_cd k) (HasCompactSupport.of_compactSpace _) hφ
      have hAφ := (hA_int k).mul_bdd hφ.continuous.aestronglyMeasurable
        (.of_forall fun x ↦ Fφ.norm_coe_le_norm x)
      have hBφ := (hB_int k).mul_bdd hφ.continuous.aestronglyMeasurable
        (.of_forall fun x ↦ Fφ.norm_coe_le_norm x)
      calc ∫ x, K k x * g x ∂vol
          = ∫ x, K k x * φ x ∂vol -
              ε ^ 2 * ∫ x, K k x * TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ x ∂vol := by
            rw [← integral_const_mul, ← integral_sub h1 h2]
            exact integral_congr_ae (.of_forall fun _ ↦ by dsimp [g]; ring)
        _ = ∫ x, (K k x - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K k) x) * φ x ∂vol := by
            rw [hgreen, ← integral_const_mul, ← integral_sub h1 h3]
            exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
        _ = ∫ x, A k x * φ x ∂vol + ∫ x, B k x * φ x ∂vol := by
            rw [← integral_add hAφ hBφ]
            exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hK_pde k x]; ring)
  have hae := ae_ne_sphere (E := E) (n := n) (by omega) y
  have hLHS : Tendsto (fun k ↦ ∫ x, K k x * g x ∂vol) atTop
      (𝓝 (∫ x, helmholtzKernel n ε x y * g x ∂vol)) := by
    let bound : sphere (0 : E) 1 → ℝ := fun x ↦ (C * 2 ^ α * ‖Fg‖) * Set.indicator ({y}ᶜ) (fun z ↦
      ∫ s in Ioi (0 : ℝ), |helmholtzWeight α ε s| *
        (Real.cosh s - ⟪(z : E), (y : E)⟫_ℝ) ^ (-α)) x
    refine tendsto_integral_of_dominated_convergence bound
      (fun k ↦ ((hK_cd k).continuous.mul hg_cont).aestronglyMeasurable)
      ((integrable_abs_helmholtzInner_sphere hn hε y).const_mul _) ?_ ?_
    · intro k; filter_upwards [hae] with x hx
      have hlt := inner_lt_one_of_ne hx
      have hx_mem : x ∈ ({y}ᶜ : Set (sphere (0 : E) 1)) := hx
      dsimp only [bound]
      rw [Real.norm_eq_abs, abs_mul, indicator_of_mem hx_mem]
      have hK_bd : |K k x| ≤ C * 2 ^ α * ∫ s in Ioi (0 : ℝ), |helmholtzWeight α ε s| *
          (Real.cosh s - ⟪(x : E), (y : E)⟫_ℝ) ^ (-α) := by
        dsimp only [K]; rw [helmholtzInnerSeq_zero_apply, abs_mul, abs_of_pos hC, mul_assoc C,
          ← integral_const_mul, ← Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on
            (IntegrableOn.congr_fun (hasDerivAt_helmholtzInnerSeq hα hε 0 (hq_lt k x)).1.norm
              (fun _ _ ↦ by simp) measurableSet_Ioi)
            ((integrableOn_abs_helmholtzInner_rpow_lt hn hε hlt).const_mul (2 ^ α))
            measurableSet_Ioi fun s _ ↦ ?_)) hC.le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg
          (by linarith [Real.one_le_cosh s, (hq_lt k x).le]) _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos
          (by linarith [Real.one_le_cosh s])
          (half_le_cosh_sub_mul (by linarith [hη_ge k]) (hη_lt k).le (abs_inner_le_one x y))
          (neg_nonpos.mpr hα.le)).trans_eq (by
            rw [Real.mul_rpow (by positivity) (by linarith [Real.one_le_cosh s]), one_div,
              Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]))
          (abs_nonneg _)
      exact (mul_le_mul hK_bd (Fg.norm_coe_le_norm x) (abs_nonneg _) (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioi fun s _ ↦ mul_nonneg (abs_nonneg _)
          (Real.rpow_nonneg (by linarith [Real.one_le_cosh s]) _)))).trans_eq (by ring)
    · filter_upwards [hae] with x hx
      have hη1 : Tendsto (fun k ↦ η k * ⟪(x : E), (y : E)⟫_ℝ) atTop (𝓝 ⟪(x : E), (y : E)⟫_ℝ) := by
        simpa only [sub_zero, one_mul] using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_nat_add_two).mul_const
            ⟪(x : E), (y : E)⟫_ℝ
      have hc := ((contDiffOn_helmholtzInnerSeq hα hε 0 0).continuousOn.continuousAt
        (isOpen_Iio.mem_nhds (mem_Iio.mpr (inner_lt_one_of_ne hx)))).tendsto.comp hη1
      rw [helmholtzKernel_eq_inner n ε hx]
      exact (hc.const_mul C).mul_const (g x)
  have hB_lim : Tendsto (fun k ↦ ∫ x, B k x * φ x ∂vol) atTop (𝓝 0) := by
    let M₂ := |ε⁻¹ ^ 2 - α ^ 2| * Real.exp (helmholtzKappa α ε)
    let C_h := 2 ^ (α + 2) * (2 / Real.pi ^ 2) ^ (-((n : ℝ) / 2)) * Real.sqrt (4 / Real.pi ^ 2) *
      ProbabilityTheory.beta (1 / 2) α
    let κ := helmholtzKappa α ε; have hκα := helmholtzKappa_lt hα hε
    let C_t := (2 : ℝ) ^ (α + 3) * (1 / 10 : ℝ) ^ (-(α + 2)) *
      ∫ s in Ioi (1 : ℝ), Real.exp ((κ - (α + 2)) * s)
    let C_B := 2 * ε ^ 2 * C * α * (α + 1) * (M₂ * C_h + C_t)
    have hlim0 : Tendsto (fun k ↦ ‖Fφ‖ * (TauCeti.roundSphereVolume (n - 1) *
        (Real.pi * (C_B * (δ k ^ (1 / 2 : ℝ) + δ k))))) atTop (𝓝 0) := by
      have hrt : Tendsto (fun k ↦ δ k ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
        have h0 := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0
        rw [Real.zero_rpow (by norm_num)] at h0
        exact h0.comp tendsto_inv_nat_add_two
      have hsum0 : Tendsto (fun k ↦ δ k ^ (1 / 2 : ℝ) + δ k) atTop (𝓝 0) := by
        simpa using hrt.add tendsto_inv_nat_add_two
      simpa using (((hsum0.const_mul C_B).const_mul Real.pi).const_mul
        (TauCeti.roundSphereVolume (n - 1))).const_mul ‖Fφ‖
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim0 (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun k ↦ ?_))
    let B_rad : ℝ → ℝ := fun r ↦ ε ^ 2 * (1 - η k ^ 2) * C * α * (α + 1) *
      ∫ s in Ioi (0 : ℝ), (helmholtzWeight α ε s - 1) *
        (Real.cosh s - η k * Real.cos r) ^ (-(α + 2))
    have hBrad_eq : ∀ x, |B k x| = |B_rad (TauCeti.sphereDist x y)| := fun _ ↦ by
      simp only [B, B_rad, TauCeti.cos_sphereDist]
    have hB_pol : ∫ x, |B k x| ∂vol = TauCeti.roundSphereVolume (n - 1) *
        ∫ r in Ioo (0 : ℝ) Real.pi, Real.sin r ^ (n - 1) * |B_rad r| := by
      simp_rw [hBrad_eq]
      simpa [smul_eq_mul] using TauCeti.integral_comp_sphereDist_riemannianVolume
        (E := E) (by omega : 1 ≤ n) y (fun r ↦ |B_rad r|)
    have hBrad_int : IntegrableOn (fun r ↦ Real.sin r ^ (n - 1) * |B_rad r|) (Ioo 0 Real.pi) := by
      have h1 := (hB_int k).norm; simp_rw [Real.norm_eq_abs, hBrad_eq] at h1
      have h2 := (TauCeti.integrable_comp_sphereDist_riemannianVolume_iff
        (E := E) (by omega : 1 ≤ n) y (g := fun r ↦ |B_rad r|)).mp h1
      simpa only [smul_eq_mul] using h2
    have h1η : 0 ≤ 1 - η k ^ 2 ∧ 1 - η k ^ 2 ≤ 2 * δ k :=
      ⟨h1η_nn k, by dsimp [η]; nlinarith [hδ_pos k, hδ_le k]⟩
    have hBrad_bd : ∀ r ∈ Ioo (0 : ℝ) Real.pi,
        Real.sin r ^ (n - 1) * |B_rad r| ≤ C_B * (δ k ^ (1 / 2 : ℝ) + δ k) := fun r hr ↦ by
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hr.1.le hr.2.le
      have hηc : η k * Real.cos r < 1 := by nlinarith [hη_ge k, hη_lt k, Real.cos_le_one r]
      have hint_sub := integrableOn_helmholtzInner_rpow_sub hn hε (by linarith [hη_ge k])
        (hη_lt k) (Real.cos r) (Real.abs_cos_le_one r)
      have hint_abs : IntegrableOn (fun s ↦ |helmholtzWeight α ε s - 1| *
          (Real.cosh s - η k * Real.cos r) ^ (-(α + 2))) (Ioi 0) :=
        IntegrableOn.congr_fun hint_sub.norm (fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
            (Real.rpow_nonneg (by linarith [Real.one_le_cosh s, hηc]) _)]) measurableSet_Ioi
      have hsplit_s : |∫ s in Ioi (0 : ℝ), (helmholtzWeight α ε s - 1) *
          (Real.cosh s - η k * Real.cos r) ^ (-(α + 2))| ≤
          (∫ s in Ioc (0 : ℝ) 1, |helmholtzWeight α ε s - 1| *
            (Real.cosh s - η k * Real.cos r) ^ (-(α + 2))) +
          ∫ s in Ioi (1 : ℝ), |helmholtzWeight α ε s - 1| *
            (Real.cosh s - η k * Real.cos r) ^ (-(α + 2)) := by
        have hnorm_eq : ∫ s in Ioi (0 : ℝ), ‖(helmholtzWeight α ε s - 1) *
              (Real.cosh s - η k * Real.cos r) ^ (-(α + 2))‖ =
            ∫ s in Ioi (0 : ℝ), |helmholtzWeight α ε s - 1| *
              (Real.cosh s - η k * Real.cos r) ^ (-(α + 2)) :=
          setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
              (Real.rpow_nonneg (by linarith [Real.one_le_cosh s, hηc]) _)]
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        rw [hnorm_eq, (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
          setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hint_abs.mono_set Ioc_subset_Ioi_self)
            (hint_abs.mono_set (Ioi_subset_Ioi zero_le_one))]
      have h_hd : Real.sin r ^ (n - 1) * ∫ s in Ioc (0 : ℝ) 1, |helmholtzWeight α ε s - 1| *
          (Real.cosh s - η k * Real.cos r) ^ (-(α + 2)) ≤ M₂ * C_h * δ k ^ (-(1 / 2 : ℝ)) := by
        have hmono : ∫ s in Ioc (0 : ℝ) 1, |helmholtzWeight α ε s - 1| *
            (Real.cosh s - η k * Real.cos r) ^ (-(α + 2)) ≤ M₂ * ∫ s in Ioc (0 : ℝ) 1,
            s ^ 2 * (Real.cosh s - η k * Real.cos r) ^ (-(α + 2)) := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on (hint_abs.mono_set Ioc_subset_Ioi_self)
            (((continuous_pow 2).mul (cont_rpow_cosh_sub hηc)).continuousOn.integrableOn_Icc
              |>.mono_set Ioc_subset_Icc_self |>.const_mul M₂) measurableSet_Ioc fun s hs ↦ ?_
          rw [← mul_assoc M₂]
          exact mul_le_mul_of_nonneg_right (abs_helmholtzWeight_sub_one_le α ε hs.1.le hs.2)
            (Real.rpow_nonneg (by linarith [Real.one_le_cosh s, hηc]) _)
        calc Real.sin r ^ (n - 1) * ∫ s in Ioc (0 : ℝ) 1, |helmholtzWeight α ε s - 1| *
              (Real.cosh s - η k * Real.cos r) ^ (-(α + 2))
            ≤ M₂ * (Real.sin r ^ (n - 1) * ∫ s in Ioc (0 : ℝ) 1,
                s ^ 2 * (Real.cosh s - (1 - δ k) * Real.cos r) ^ (-(α + 2))) := by
              have hm := mul_le_mul_of_nonneg_left hmono (pow_nonneg hsin_nn (n - 1))
              dsimp only [η] at hm; linarith
          _ ≤ M₂ * (δ k ^ (-(1 / 2 : ℝ)) * C_h) := mul_le_mul_of_nonneg_left
              (head_sq_rpow_integral_bound hn (hδ_pos k) (hδ_le k) hr.1 hr.2) (by positivity)
          _ = M₂ * C_h * δ k ^ (-(1 / 2 : ℝ)) := by ring
      have hCt_nn : 0 ≤ C_t :=
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      have h_tl : Real.sin r ^ (n - 1) * ∫ s in Ioi (1 : ℝ), |helmholtzWeight α ε s - 1| *
          (Real.cosh s - η k * Real.cos r) ^ (-(α + 2)) ≤ C_t := by
        have hmono : ∫ s in Ioi (1 : ℝ), |helmholtzWeight α ε s - 1| *
            (Real.cosh s - η k * Real.cos r) ^ (-(α + 2)) ≤ C_t := by
          dsimp [C_t]; rw [← integral_const_mul]
          refine setIntegral_mono_on (hint_abs.mono_set (Ioi_subset_Ioi zero_le_one))
            ((integrableOn_exp_mul_Ioi (by linarith : κ - (α + 2) < 0) 1).const_mul _)
            measurableSet_Ioi fun s (hs : 1 < s) ↦ ?_
          have hws := abs_helmholtzWeight_le_kappa α ε s
          rw [abs_of_pos (zero_lt_one.trans hs)] at hws
          have hw1 : |helmholtzWeight α ε s - 1| ≤ 2 * Real.exp (κ * s) :=
            (abs_sub _ _).trans <| by
              rw [abs_one]
              linarith [Real.one_le_exp
                (mul_nonneg (helmholtzKappa_nonneg α ε) (zero_le_one.trans hs.le))]
          have hp : (Real.cosh s - η k * Real.cos r) ^ (-(α + 2)) ≤
              (2 : ℝ) ^ (α + 2) * (1 / 10 : ℝ) ^ (-(α + 2)) * Real.exp (-(α + 2) * s) :=
            (Real.rpow_le_rpow_of_nonpos (x := (1 / 2 : ℝ) * ((1 / 10 : ℝ) * Real.exp s))
              (by positivity) ((mul_le_mul_of_nonneg_left
              (by linarith [cosh_sub_one_ge_tail hs.le, Real.cos_le_one r]) (by positivity)).trans
              (half_le_cosh_sub_mul (by linarith [hη_ge k]) (hη_lt k).le (Real.abs_cos_le_one r)))
              (by linarith)).trans_eq <| by
                rw [Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by positivity) (Real.exp_pos s).le, one_div (2 : ℝ),
                  Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, ← Real.exp_mul,
                  mul_comm s]
                ring
          exact (mul_le_mul hw1 hp (Real.rpow_nonneg (by linarith [Real.one_le_cosh s, hηc]) _)
            (by positivity)).trans_eq (by
              have hexp : Real.exp (κ * s) * Real.exp (-(α + 2) * s) =
                  Real.exp ((κ - (α + 2)) * s) := by
                rw [← Real.exp_add]; congr 1; ring
              have h2 : (2 : ℝ) ^ (α + 3) = 2 * (2 : ℝ) ^ (α + 2) := by
                rw [show α + 3 = (α + 2) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]; ring
              rw [h2]
              linear_combination (2 * (2 : ℝ) ^ (α + 2) * (1 / 10 : ℝ) ^ (-(α + 2))) * hexp)
        exact (mul_le_mul_of_nonneg_left hmono (pow_nonneg hsin_nn _)).trans
          (mul_le_of_le_one_left hCt_nn (pow_le_one₀ hsin_nn (Real.sin_le_one r)))
      have hδ12 : δ k * δ k ^ (-(1 / 2 : ℝ)) = δ k ^ (1 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (δ k)]; rw [← Real.rpow_add (hδ_pos k)]; norm_num
      have hstep : 2 * ε ^ 2 * C * α * (α + 1) * δ k * (M₂ * C_h * δ k ^ (-(1 / 2 : ℝ)) + C_t) =
          2 * ε ^ 2 * C * α * (α + 1) * (M₂ * C_h * δ k ^ (1 / 2 : ℝ) + C_t * δ k) := by
        rw [← hδ12]; ring
      have hpre_le : ε ^ 2 * (1 - η k ^ 2) * C * α * (α + 1) ≤
          2 * ε ^ 2 * C * α * (α + 1) * δ k :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1η.2 (sq_nonneg ε)) hC.le) hα.le)
          (by positivity)).trans_eq (by ring)
      have hsin_int_le : Real.sin r ^ (n - 1) * |∫ s in Ioi (0 : ℝ), (helmholtzWeight α ε s - 1) *
            (Real.cosh s - η k * Real.cos r) ^ (-(α + 2))| ≤
          M₂ * C_h * δ k ^ (-(1 / 2 : ℝ)) + C_t := by
        linarith [mul_le_mul_of_nonneg_left hsplit_s (pow_nonneg hsin_nn (n - 1)), h_hd, h_tl]
      dsimp [B_rad]
      rw [abs_mul, abs_of_nonneg (hpre_nn k), mul_left_comm (Real.sin r ^ (n - 1))]
      calc (ε ^ 2 * (1 - η k ^ 2) * C * α * (α + 1)) *
            (Real.sin r ^ (n - 1) * |∫ s in Ioi (0 : ℝ), (helmholtzWeight α ε s - 1) *
              (Real.cosh s - η k * Real.cos r) ^ (-(α + 2))|)
          ≤ (2 * ε ^ 2 * C * α * (α + 1) * δ k) * (M₂ * C_h * δ k ^ (-(1 / 2 : ℝ)) + C_t) :=
            mul_le_mul hpre_le hsin_int_le
              (mul_nonneg (pow_nonneg hsin_nn _) (abs_nonneg _)) (by positivity)
        _ = 2 * ε ^ 2 * C * α * (α + 1) * (M₂ * C_h * δ k ^ (1 / 2 : ℝ) + C_t * δ k) := hstep
        _ ≤ C_B * (δ k ^ (1 / 2 : ℝ) + δ k) := by
            dsimp [C_B]; rw [mul_assoc (2 * ε ^ 2 * C * α * (α + 1))]
            have hCh_nn : 0 ≤ M₂ * C_h := by
              have := (ProbabilityTheory.beta_pos (by norm_num : (0 : ℝ) < 1 / 2) hα).le; positivity
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [mul_nonneg hCh_nn (hδ_pos k).le,
              mul_nonneg hCt_nn (Real.rpow_nonneg (hδ_pos k).le (1 / 2 : ℝ))]
    have hconst : ∫ _ in Ioo (0 : ℝ) Real.pi, C_B * (δ k ^ (1 / 2 : ℝ) + δ k) =
        Real.pi * (C_B * (δ k ^ (1 / 2 : ℝ) + δ k)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal Real.pi_pos.le]
    have hmono_int := hconst ▸ setIntegral_mono_on hBrad_int
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hBrad_bd
    calc ‖∫ x, B k x * φ x ∂vol‖
        ≤ ∫ x, ‖B k x * φ x‖ ∂vol := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖Fφ‖ * |B k x| ∂vol := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((hB_int k).abs.const_mul _) (.of_forall fun x ↦ by
            change ‖B k x * φ x‖ ≤ ‖Fφ‖ * |B k x|
            rw [Real.norm_eq_abs, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (Fφ.norm_coe_le_norm x) (abs_nonneg _))
      _ = ‖Fφ‖ * (TauCeti.roundSphereVolume (n - 1) *
            ∫ r in Ioo (0 : ℝ) Real.pi, Real.sin r ^ (n - 1) * |B_rad r|) := by
          rw [integral_const_mul, hB_pol]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono_int
          (TauCeti.roundSphereVolume_pos (n - 1)).le) (norm_nonneg _)
  let mass : ℕ → ℝ := fun k ↦ ∫ x, A k x ∂vol
  have hmass_lim : Tendsto mass atTop (𝓝 1) := by
    have hmass_eq : ∀ k, mass k =
        ((2 - δ k) * (α + 1) * TauCeti.roundSphereVolume (n - 1) /
            ((2 : ℝ) ^ α * TauCeti.roundSphereVolume n)) *
          ∫ r in Ioo (0 : ℝ) Real.pi, Real.sin r ^ (n - 1) * (δ k *
            ∫ s in Ioi (0 : ℝ), (Real.cosh s - η k * Real.cos r) ^ (-(α + 2))) := fun k ↦ by
      let A_rad : ℝ → ℝ := fun r ↦ ε ^ 2 * (1 - η k ^ 2) * C * α * (α + 1) *
        ∫ s in Ioi (0 : ℝ), (Real.cosh s - η k * Real.cos r) ^ (-(α + 2))
      dsimp [mass]; simp_rw [show ∀ x, A k x = A_rad (TauCeti.sphereDist x y) from fun _ ↦ by
        simp only [A, A_rad, TauCeti.cos_sphereDist]]
      rw [TauCeti.integral_comp_sphereDist_riemannianVolume (E := E) (by omega : 1 ≤ n) y A_rad]
      have hδne : δ k ≠ 0 := (hδ_pos k).ne'
      have hfactor : TauCeti.roundSphereVolume (n - 1) •
          ∫ r in Ioo (0 : ℝ) Real.pi, Real.sin r ^ (n - 1) • A_rad r =
          (TauCeti.roundSphereVolume (n - 1) * (ε ^ 2 * (1 - η k ^ 2) * C * α * (α + 1) / δ k)) *
          ∫ r in Ioo (0 : ℝ) Real.pi, Real.sin r ^ (n - 1) * (δ k *
            ∫ s in Ioi (0 : ℝ), (Real.cosh s - η k * Real.cos r) ^ (-(α + 2))) := by
        rw [smul_eq_mul, mul_assoc (TauCeti.roundSphereVolume (n - 1))]
        congr 1; rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
        dsimp only [A_rad]; rw [smul_eq_mul]
        calc _ = ((ε ^ 2 * (1 - η k ^ 2) * C * α * (α + 1) / δ k) * δ k) *
                (Real.sin r ^ (n - 1) *
                  ∫ s in Ioi (0 : ℝ), (Real.cosh s - η k * Real.cos r) ^ (-(α + 2))) := by
              rw [div_mul_cancel₀ _ hδne]; ring
          _ = _ := by ring
      rw [hfactor]; congr 1
      have h2pow : (2 : ℝ) ^ (((n : ℝ) - 3) / 2) = (2 : ℝ) ^ α / 2 := by
        rw [show (((n : ℝ) - 3) / 2) = α - 1 by dsimp [α]; ring, Real.rpow_sub two_pos,
          Real.rpow_one]
      have hεne : ε ≠ 0 := hε.ne'; have hαne : α ≠ 0 := hα.ne'
      have hVne := (TauCeti.roundSphereVolume_pos n).ne'
      have h2ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      dsimp only [C]; rw [helmholtzPrefactor_def,
        show 1 - η k ^ 2 = δ k * (2 - δ k) by dsimp [η]; ring,
        show (n : ℝ) - 1 = 2 * α by dsimp [α]; ring, h2pow]; field_simp
    exact (tendsto_approx_mass hn).congr fun k ↦ (hmass_eq k).symm
  have hA_diff_lim : Tendsto (fun k ↦ ∫ x, A k x * (φ x - φ y) ∂vol) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro γ hγ
    obtain ⟨r₀, hr₀, hφ_loc⟩ := Metric.continuousAt_iff.mp
      (hφ.continuous.continuousAt (x := y)) (γ / 4) (by positivity)
    let C_off := 2 * ε ^ 2 * C * α * (α + 1) *
      ((r₀ ^ 2 / 4) ^ (-(α + 2)) + (1 / 10 : ℝ) ^ (-(α + 2)) *
        ∫ s in Ioi (1 : ℝ), Real.exp (-(α + 2) * s))
    have hCoff_nn : 0 ≤ C_off := mul_nonneg (by positivity)
      (add_nonneg (by positivity) (mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ (Real.exp_pos _).le)))
    have hmass2 : ∀ᶠ k in atTop, mass k ≤ 2 :=
      hmass_lim.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))
    have hoff_lt : ∀ᶠ k in atTop, (2 * ‖Fφ‖) * C_off * δ k * vol.real univ < γ / 2 := by
      have hlim : Tendsto (fun k ↦ (2 * ‖Fφ‖) * C_off * δ k * vol.real univ) atTop (𝓝 0) := by
        simpa [mul_assoc] using ((tendsto_inv_nat_add_two.const_mul
          ((2 * ‖Fφ‖) * C_off)).mul_const (vol.real univ))
      exact hlim.eventually (Iio_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hmass2.and hoff_lt)
    refine ⟨N, fun k hk ↦ ?_⟩; obtain ⟨hmass_k, hoff_k⟩ := hN k hk
    have hA_off : ∀ x ∉ ball y r₀, A k x ≤ C_off * δ k := fun x hx ↦ by
      have hdist : r₀ ≤ ‖(x : E) - (y : E)‖ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hx
      have h1in : r₀ ^ 2 / 2 ≤ 1 - ⟪(x : E), (y : E)⟫_ℝ := by
        have hsq := pow_le_pow_left₀ hr₀.le hdist 2
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y] at hsq; linarith
      have hη_in : r₀ ^ 2 / 4 ≤ 1 - η k * ⟪(x : E), (y : E)⟫_ℝ := by
        dsimp [η]; nlinarith [hη_ge k, hδ_pos k, (abs_le.mp (abs_inner_le_one x y)).2]
      have hint_q := integrableOn_rpow_cosh_sub_of_lt (by positivity : 0 < α + 2) (hη_lt k)
        (by nlinarith [hη_ge k, (abs_le.mp (abs_inner_le_one x y)).2] :
          η k * ⟪(x : E), (y : E)⟫_ℝ ≤ η k)
      have hsplit_off :
          ∫ s in Ioi (0 : ℝ), (Real.cosh s - η k * ⟪(x : E), (y : E)⟫_ℝ) ^ (-(α + 2)) ≤
            (r₀ ^ 2 / 4) ^ (-(α + 2)) + (1 / 10 : ℝ) ^ (-(α + 2)) *
              ∫ s in Ioi (1 : ℝ), Real.exp (-(α + 2) * s) := by
        rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
          setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hint_q.mono_set Ioc_subset_Ioi_self) (hint_q.mono_set (Ioi_subset_Ioi zero_le_one))]
        refine add_le_add ?_ ?_
        · have hc : ∫ _ in Ioc (0 : ℝ) 1, (r₀ ^ 2 / 4) ^ (-(α + 2)) =
              (r₀ ^ 2 / 4) ^ (-(α + 2)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal zero_le_one, one_mul]
          rw [← hc]
          exact setIntegral_mono_on (hint_q.mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s _ ↦
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [Real.one_le_cosh s])
                (by linarith)
        · rw [← integral_const_mul]
          refine setIntegral_mono_on (hint_q.mono_set (Ioi_subset_Ioi zero_le_one))
            ((integrableOn_exp_mul_Ioi (by linarith : -(α + 2) < 0) 1).const_mul _)
            measurableSet_Ioi fun s (hs : 1 < s) ↦
              (Real.rpow_le_rpow_of_nonpos (x := (1 / 10 : ℝ) * Real.exp s) (by positivity)
                (by linarith [cosh_sub_one_ge_tail hs.le, hq_lt k x]) (by linarith)).trans_eq
                (by rw [Real.mul_rpow (by positivity) (Real.exp_pos s).le, ← Real.exp_mul,
                  mul_comm s])
      have h1η : 1 - η k ^ 2 ≤ 2 * δ k := by dsimp [η]; nlinarith [hδ_pos k, hδ_le k]
      have hpre_off : ε ^ 2 * (1 - η k ^ 2) * C * α * (α + 1) ≤
          2 * ε ^ 2 * C * α * (α + 1) * δ k :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1η (sq_nonneg ε)) hC.le) hα.le)
          (by positivity)).trans_eq (by ring)
      dsimp [A, C_off]
      exact (mul_le_mul hpre_off hsplit_off (setIntegral_nonneg measurableSet_Ioi fun s _ ↦
        Real.rpow_nonneg (by linarith [Real.one_le_cosh s, (hq_lt k x).le]) _)
        (by positivity)).trans_eq (by ring)
    have hφ_sub : ∀ x, |φ x - φ y| ≤ 2 * ‖Fφ‖ := fun x ↦
      ((abs_sub _ _).trans (add_le_add (Fφ.norm_coe_le_norm x) (Fφ.norm_coe_le_norm y))).trans_eq
        (two_mul ‖Fφ‖).symm
    have hint_diff : Integrable (fun x ↦ A k x * (φ x - φ y)) vol :=
      (hA_int k).mul_bdd (hφ.continuous.sub continuous_const).aestronglyMeasurable
        (.of_forall fun x ↦ hφ_sub x)
    have hin : ‖∫ x in ball y r₀, A k x * (φ x - φ y) ∂vol‖ ≤ γ / 2 :=
      calc _ ≤ ∫ x in ball y r₀, ‖A k x * (φ x - φ y)‖ ∂vol := norm_integral_le_integral_norm _
        _ ≤ ∫ x in ball y r₀, (γ / 4) * A k x ∂vol := setIntegral_mono_on
            hint_diff.integrableOn.norm ((hA_int k).integrableOn.const_mul _) measurableSet_ball
            fun x hx ↦ by
              change ‖A k x * (φ x - φ y)‖ ≤ (γ / 4) * A k x
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA_nonneg k x), mul_comm]
              exact mul_le_mul_of_nonneg_right (Real.dist_eq (φ x) (φ y) ▸ (hφ_loc hx).le)
                (hA_nonneg k x)
        _ ≤ (γ / 4) * mass k := by
            rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left
              (setIntegral_le_integral (hA_int k) (.of_forall (hA_nonneg k))) (by positivity)
        _ ≤ γ / 2 := (mul_le_mul_of_nonneg_left hmass_k (by positivity)).trans_eq (by ring)
    have hout : ‖∫ x in (ball y r₀)ᶜ, A k x * (φ x - φ y) ∂vol‖ < γ / 2 :=
      calc _ ≤ ∫ x in (ball y r₀)ᶜ, ‖A k x * (φ x - φ y)‖ ∂vol := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in (ball y r₀)ᶜ, (2 * ‖Fφ‖) * (C_off * δ k) ∂vol := setIntegral_mono_on
            hint_diff.integrableOn.norm (integrableOn_const (hs := measure_lt_top vol _ |>.ne))
            measurableSet_ball.compl fun x hx ↦ by
              change ‖A k x * (φ x - φ y)‖ ≤ (2 * ‖Fφ‖) * (C_off * δ k)
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA_nonneg k x)]
              exact (mul_le_mul (hA_off x hx) (hφ_sub x) (abs_nonneg _)
                (mul_nonneg hCoff_nn (hδ_pos k).le)).trans_eq (by ring)
        _ ≤ (2 * ‖Fφ‖) * C_off * δ k * vol.real univ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm (vol.real _)]
            exact (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _))
              (mul_nonneg (by positivity) (mul_nonneg hCoff_nn (hδ_pos k).le))).trans_eq (by ring)
        _ < γ / 2 := hoff_k
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs,
      ← integral_add_compl (s := ball y r₀) measurableSet_ball hint_diff]
    exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hin hout).trans_eq (add_halves γ))
  have hA_lim : Tendsto (fun k ↦ ∫ x, A k x * φ x ∂vol) atTop (𝓝 (φ y)) := by
    have heq : ∀ k, ∫ x, A k x * φ x ∂vol = ∫ x, A k x * (φ x - φ y) ∂vol + φ y * mass k :=
      fun k ↦ by
        have hAdiff : Integrable (fun x ↦ A k x * (φ x - φ y)) vol :=
          (hA_int k).mul_bdd (hφ.continuous.sub continuous_const).aestronglyMeasurable
            (.of_forall fun x ↦ (abs_sub _ _).trans
              (add_le_add (Fφ.norm_coe_le_norm x) (Fφ.norm_coe_le_norm y)))
        rw [← integral_const_mul, ← integral_add hAdiff ((hA_int k).const_mul (φ y))]
        exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
    simpa [heq] using hA_diff_lim.add (hmass_lim.const_mul (φ y))
  exact tendsto_nhds_unique hLHS (by simpa [hIBP] using hA_lim.add hB_lim)

/-- Convenience specialization of `integral_helmholtzKernel_mul_sub_laplaceBeltrami` to `C^∞`
test functions on `Sⁿ`. -/
theorem integral_helmholtzKernel_mul_sub_laplaceBeltrami_of_infty
    (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (y : sphere (0 : E) 1)
    {φ : sphere (0 : E) 1 → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ) :
    ∫ x : sphere (0 : E) 1,
        helmholtzKernel n ε x y * (φ x - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ x)
      ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) = φ y :=
  integral_helmholtzKernel_mul_sub_laplaceBeltrami hn hε y (hφ.of_le (by simp))

/-! ### Section 2: `L¹`-Uniqueness via Spherical Harmonics and Stone–Weierstrass -/

section Uniqueness

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- **`L¹`-uniqueness of the spherical Helmholtz fundamental solution.** Any `K' ∈ L¹(Sⁿ)`
satisfying `∫ K'(x) (φ(x) - ε² Δ_{Sⁿ} φ(x)) dV(x) = φ(y)` for all smooth `φ` coincides almost
everywhere with `x ↦ helmholtzKernel n ε x y`. -/
theorem eq_ae_helmholtzKernel_of_forall_integral_eq
    (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (y : sphere (0 : E) 1) {K' : sphere (0 : E) 1 → ℝ}
    (hK' : Integrable K' (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)))
    (hEq : ∀ φ : sphere (0 : E) 1 → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ →
      ∫ x, K' x * (φ x - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ x)
        ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) = φ y) :
    K' =ᵐ[TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)]
      fun x ↦ helmholtzKernel n ε x y := by
  let vol := TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  let D : sphere (0 : E) 1 → ℝ := fun x ↦ K' x - helmholtzKernel n ε x y
  have hD_int : Integrable D vol := hK'.sub (integrable_helmholtzKernel hn hε y)
  have hD_orth : ∀ φ : sphere (0 : E) 1 → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ →
      ∫ x, D x * (φ x - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ x) ∂vol = 0 :=
    fun φ hφ ↦ by
      let g : sphere (0 : E) 1 → ℝ := fun x ↦
        φ x - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ x
      have hg : Continuous g := hφ.continuous.sub (continuous_const.mul
        (TauCeti.Manifold.continuous_laplaceBeltrami (hφ.of_le (by simp))))
      let Fg : C(sphere (0 : E) 1, ℝ) := ⟨g, hg⟩
      have hint1 := hK'.mul_bdd hg.aestronglyMeasurable
        (.of_forall fun x ↦ Fg.norm_coe_le_norm x)
      have hint2 := (integrable_helmholtzKernel hn hε y).mul_bdd hg.aestronglyMeasurable
        (.of_forall fun x ↦ Fg.norm_coe_le_norm x)
      rw [show (fun x ↦ D x * g x) = fun x ↦ K' x * g x - helmholtzKernel n ε x y * g x from
          funext fun _ ↦ by dsimp [D]; ring,
        integral_sub hint1 hint2, hEq φ hφ,
        integral_helmholtzKernel_mul_sub_laplaceBeltrami_of_infty hn hε y hφ, sub_self]
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr Fact.out)).repr
  let Φ := e.unitSphereRiemannianIsometry (n := n) (k := n)
  let L₀ : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, D x * f (Φ x) ∂vol
      map_add' := fun f₁ f₂ ↦ by
        simp_rw [ContinuousMap.add_apply, mul_add]
        exact integral_add
          (hD_int.mul_bdd (f₁.continuous.comp Φ.toDiffeomorph.continuous).aestronglyMeasurable
            (.of_forall fun x ↦ f₁.norm_coe_le_norm (Φ x)))
          (hD_int.mul_bdd (f₂.continuous.comp Φ.toDiffeomorph.continuous).aestronglyMeasurable
            (.of_forall fun x ↦ f₂.norm_coe_le_norm (Φ x)))
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show (fun x ↦ D x * (c * f (Φ x))) = fun x ↦ c * (D x * f (Φ x)) by ext; ring]
        exact integral_const_mul c _ }
  let L : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) →L[ℝ] ℝ :=
    L₀.mkContinuous (∫ x, ‖D x‖ ∂vol) fun f ↦
      calc ‖L₀ f‖ ≤ ∫ x, ‖D x * f (Φ x)‖ ∂vol := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖D x‖ * ‖f‖ ∂vol := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (hD_int.norm.mul_const _) (.of_forall fun x ↦ by
              dsimp only; rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (Φ x)) (norm_nonneg _))
        _ = (∫ x, ‖D x‖ ∂vol) * ‖f‖ := integral_mul_const _ _
  have hker_le : (⨆ ℓ : ℕ, MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) ℓ) ≤
      LinearMap.ker L.toLinearMap := by
    refine iSup_le fun ℓ Y hY ↦ ?_
    let c : ℝ := (1 + ε ^ 2 * ((ℓ : ℝ) * ((ℓ : ℝ) + (n : ℝ) - 1)))⁻¹
    have hden_pos : 0 < 1 + ε ^ 2 * ((ℓ : ℝ) * ((ℓ : ℝ) + (n : ℝ) - 1)) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) + (n : ℝ) - 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      positivity
    let ψ : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) := c • Y
    have hψ : ψ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) ℓ :=
      Submodule.smul_mem _ c hY
    have heq_eig : ∀ x, ψ (Φ x) - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n)
        (fun z ↦ ψ (Φ z)) x = Y (Φ x) := fun x ↦ by
      rw [show (fun z ↦ ψ (Φ z)) = (ψ : _ → ℝ) ∘ Φ from rfl,
        Φ.laplaceBeltrami_comp ((MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule hψ
          (Φ x)).of_le (by simp)),
        MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hψ (Φ x)]
      simp only [ψ, ContinuousMap.smul_apply, smul_eq_mul]
      calc _ = (c * (1 + ε ^ 2 * ((ℓ : ℝ) * ((ℓ : ℝ) + (n : ℝ) - 1)))) * Y (Φ x) := by ring
        _ = Y (Φ x) := by dsimp [c]; rw [inv_mul_cancel₀ hden_pos.ne', one_mul]
    rw [LinearMap.mem_ker]; change ∫ x, D x * Y (Φ x) ∂vol = 0
    simpa [heq_eig] using hD_orth (fun x ↦ ψ (Φ x))
      ((MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule hψ).comp
        Φ.toDiffeomorph.contMDiff)
  have hL_zero : ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ), L f = 0 := by
    have htop := Submodule.topologicalClosure_minimal _ hker_le
      (isClosed_singleton.preimage L.continuous)
    rw [MvPolynomial.topologicalClosure_iSup_sphericalHarmonicSubmodule, top_le_iff] at htop
    intro f; exact (LinearMap.mem_ker.mp (htop ▸ trivial) : L f = 0)
  have hD_zero : ∀ᵐ x ∂vol, D x = 0 := ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 n)
    hD_int.locallyIntegrable fun g hg _ ↦ by
      let f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) :=
        ⟨g ∘ Φ.symm, hg.continuous.comp Φ.symm.toDiffeomorph.continuous⟩
      have h0 : ∫ x, D x * f (Φ x) ∂vol = 0 := hL_zero f
      simpa [f, Φ.symm_apply_apply, smul_eq_mul, mul_comm] using h0
  exact hD_zero.mono fun _ hx ↦ sub_eq_zero.mp hx

end Uniqueness

/-! ### Section 3: Unit Mass, Linear Eigenfunction Integrals, and Concrete `S²` Witnesses -/

/-- **Unit total mass of the spherical Helmholtz kernel.** Integrating
`x ↦ helmholtzKernel n ε x y` over `Sⁿ` (`2 ≤ n`, `0 < ε`) yields `1`. -/
theorem integral_helmholtzKernel_eq_one
    (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (y : sphere (0 : E) 1) :
    ∫ x : sphere (0 : E) 1, helmholtzKernel n ε x y
      ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) = 1 := by
  have h := integral_helmholtzKernel_mul_sub_laplaceBeltrami hn hε y
    (φ := fun _ : sphere (0 : E) 1 ↦ (1 : ℝ)) contMDiff_const
  simpa [TauCeti.Manifold.laplaceBeltrami_const] using h

/-- **Dipole eigenfunction integral for the spherical Helmholtz kernel.** For `2 ≤ n`, `0 < ε`,
`y ∈ Sⁿ`, and any ambient vector `v ∈ E`,
`∫_{Sⁿ} K_ε(x, y) ⟪x, v⟫ dV(x) = (1 + n ε²)⁻¹ ⟪y, v⟫`. -/
theorem integral_helmholtzKernel_mul_inner
    (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (y : sphere (0 : E) 1) (v : E) :
    ∫ x : sphere (0 : E) 1, helmholtzKernel n ε x y * ⟪(x : E), v⟫_ℝ
      ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      (1 + (n : ℝ) * ε ^ 2)⁻¹ * ⟪(y : E), v⟫_ℝ := by
  let a : E := (1 + (n : ℝ) * ε ^ 2)⁻¹ • v
  have hden : (1 : ℝ) + (n : ℝ) * ε ^ 2 ≠ 0 := by positivity
  let φ : sphere (0 : E) 1 → ℝ := fun q ↦ ⟪a, (q : E)⟫_ℝ
  have hφ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 φ := by
    rw [show φ = (innerSL ℝ a) ∘ ((↑) : sphere (0 : E) 1 → E) from funext fun _ ↦ rfl]
    exact ((innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top
  have hkey := integral_helmholtzKernel_mul_sub_laplaceBeltrami hn hε y hφ
  have hpoint : ∀ x : sphere (0 : E) 1,
      φ x - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ x = ⟪(x : E), v⟫_ℝ := fun x ↦ by
    dsimp [φ]; rw [PaperLib.Geometry.Riemannian.laplaceBeltrami_inner_coe_sphere]
    simp only [a, inner_smul_left, RCLike.conj_to_real]; rw [real_inner_comm (x : E) v]
    calc _ = (1 + (n : ℝ) * ε ^ 2) * ((1 + (n : ℝ) * ε ^ 2)⁻¹ * ⟪(x : E), v⟫_ℝ) := by ring
      _ = ⟪(x : E), v⟫_ℝ := by rw [mul_inv_cancel_left₀ hden]
  have hy : φ y = (1 + (n : ℝ) * ε ^ 2)⁻¹ * ⟪(y : E), v⟫_ℝ := by
    simp only [φ, a, inner_smul_left, RCLike.conj_to_real]; rw [real_inner_comm (y : E) v]
  simpa only [hpoint, hy] using hkey

end Distributional

section Witnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- **Concrete `S²` constant test-function witness (`n = 2`, `φ = 1`):** for every `0 < ε` and
basepoint `e₀ = (1, 0, 0) ∈ S²`, `∫_{S²} K_ε(x, e₀) dV(x) = 1`. -/
theorem integral_helmholtzKernel_sphereTwo_eq_one {ε : ℝ} (hε : 0 < ε) :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, helmholtzKernel 2 ε x e₀
      ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 1 := by
  intro e₀; exact integral_helmholtzKernel_eq_one (by norm_num) hε e₀

/-- **Concrete `S²` linear eigenfunction witness (`n = 2`, `φ(x) = x₀`):** for every `0 < ε` and
basepoint `e₀ = (1, 0, 0) ∈ S²`, `∫_{S²} K_ε(x, e₀) x₀ dV(x) = (1 + 2 ε²)⁻¹`. -/
theorem integral_helmholtzKernel_mul_coord_sphereTwo {ε : ℝ} (hε : 0 < ε) :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        helmholtzKernel 2 ε x e₀ * (x : EuclideanSpace ℝ (Fin 3)) 0
      ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      (1 + 2 * ε ^ 2)⁻¹ := by
  intro e₀; have h := integral_helmholtzKernel_mul_inner (n := 2) (by norm_num) hε e₀ (e₀ : _)
  have hx : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ⟪(q : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        (q : EuclideanSpace ℝ (Fin 3)) 0 := fun q ↦ by simp [e₀, EuclideanSpace.inner_single_right]
  simp_rw [hx] at h; simpa [e₀] using h

end Witnesses

end SphereHelmholtz
end
