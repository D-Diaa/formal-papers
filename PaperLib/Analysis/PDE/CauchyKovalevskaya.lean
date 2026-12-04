/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Real-Analytic Planar Cauchy–Kovalevskaya Existence Theorem

This module proves the real-analytic Cauchy–Kovalevskaya existence theorem for planar linear
second-order PDEs
$$\partial_\rho^2 B(u, \rho) = a(\rho)\,\partial_\rho B(u, \rho)
  + b(\rho)\,\partial_u^2 B(u, \rho) + d(\rho)\,B(u, \rho)$$
with real-analytic coefficients $a, b, d$ at $\rho_0$ and real-analytic Cauchy data
$B(u, \rho_0) = \varphi(u)$, $\partial_\rho B(u, \rho_0) = \psi(u)$ at $u_0$. The proof is
constructive under standard Lean axioms via the method of majorants ($|c_{i,j}| \le K
\binom{i+j}{i} \alpha^i
\beta^j$), Abel's lemma for monomial series, and term-by-term differentiation.

## Main declarations

* `TauCeti.PDE.IsLinearCauchyKovalevskayaSolOn` with `isLinearCauchyKovalevskayaSolOn_iff`,
  `.mono`, `.zero`, `.add`, and `.smul`.
* `TauCeti.PDE.exists_isLinearCauchyKovalevskayaSolOn`: local real-analytic existence on an open
  rectangle `Ioo (u₀ - r₁) (u₀ + r₁) ×ˢ Ioo (ρ₀ - r₂) (ρ₀ + r₂)` with prescribed Cauchy data.
* `TauCeti.PDE.iterate_partialFst_eq_iteratedDeriv_of_eventuallyEq` and specialized 2nd/3rd-order
  and mixed boundary derivative evaluation lemmas along `ρ = ρ₀`.
* `TauCeti.PDE.isLinearCauchyKovalevskayaSolOn_sq_add_sq`,
  `TauCeti.PDE.not_isLinearCauchyKovalevskayaSolOn_snd_sq`, and
  `TauCeti.PDE.exists_isLinearCauchyKovalevskayaSolOn_and_not`: nontrivial positive/negative
  witnesses.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti.PDE

/-! ### 1. Solution Predicate and Linear Closure Properties -/

section SolutionPredicate

/-- A real-valued planar function `B : ℝ × ℝ → ℝ` is a real-analytic solution on `U` to the
linear second-order Cauchy–Kovalevskaya PDE
`∂_ρ² B(u, ρ) = a(ρ) ∂_ρ B(u, ρ) + b(ρ) ∂_u² B(u, ρ) + d(ρ) B(u, ρ)`. -/
def IsLinearCauchyKovalevskayaSolOn (a b d : ℝ → ℝ) (B : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  AnalyticOnNhd ℝ B U ∧
    ∀ p ∈ U, partialSnd (partialSnd B) p =
      a p.2 * partialSnd B p + b p.2 * partialFst (partialFst B) p + d p.2 * B p

/-- Characterization of `IsLinearCauchyKovalevskayaSolOn` as neighborhood analyticity and the
pointwise PDE identity on `U`. -/
@[simp, grind =]
theorem isLinearCauchyKovalevskayaSolOn_iff (a b d : ℝ → ℝ) (B : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsLinearCauchyKovalevskayaSolOn a b d B U ↔
      AnalyticOnNhd ℝ B U ∧
        ∀ p ∈ U, partialSnd (partialSnd B) p =
          a p.2 * partialSnd B p + b p.2 * partialFst (partialFst B) p + d p.2 * B p :=
  Iff.rfl

private lemma analyticAt_partialFst {B : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hB : AnalyticAt ℝ B p) :
    AnalyticAt ℝ (partialFst B) p :=
  (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).analyticAt _).comp hB.fderiv).congr
    (hB.eventually_analyticAt.mono fun _ hq ↦ hq.differentiableAt.hasFDerivAt.partialFst_eq.symm)

private lemma analyticAt_partialSnd {B : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hB : AnalyticAt ℝ B p) :
    AnalyticAt ℝ (partialSnd B) p :=
  (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).analyticAt _).comp hB.fderiv).congr
    (hB.eventually_analyticAt.mono fun _ hq ↦ hq.differentiableAt.hasFDerivAt.partialSnd_eq.symm)

private lemma partialFst_partialFst_add_of_analyticAt {B₁ B₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h₁ : AnalyticAt ℝ B₁ p) (h₂ : AnalyticAt ℝ B₂ p) :
    partialFst (partialFst (B₁ + B₂)) p =
      partialFst (partialFst B₁) p + partialFst (partialFst B₂) p := by
  have hev : (fun x ↦ partialFst (B₁ + B₂) (x, p.2)) =ᶠ[𝓝 p.1]
      fun x ↦ (partialFst B₁ + partialFst B₂) (x, p.2) :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually
      (h₁.eventually_analyticAt.and h₂.eventually_analyticAt)).mono fun _ hx ↦
      partialFst_add hx.1.differentiableAt.hasFDerivAt.hasDerivAt_fst.differentiableAt
        hx.2.differentiableAt.hasFDerivAt.hasDerivAt_fst.differentiableAt
  rw [partialFst_congr_of_eventuallyEq hev]
  exact partialFst_add
    (analyticAt_partialFst h₁).differentiableAt.hasFDerivAt.hasDerivAt_fst.differentiableAt
    (analyticAt_partialFst h₂).differentiableAt.hasFDerivAt.hasDerivAt_fst.differentiableAt

private lemma partialSnd_partialSnd_add_of_analyticAt {B₁ B₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h₁ : AnalyticAt ℝ B₁ p) (h₂ : AnalyticAt ℝ B₂ p) :
    partialSnd (partialSnd (B₁ + B₂)) p =
      partialSnd (partialSnd B₁) p + partialSnd (partialSnd B₂) p := by
  have hev : (fun y ↦ partialSnd (B₁ + B₂) (p.1, y)) =ᶠ[𝓝 p.2]
      fun y ↦ (partialSnd B₁ + partialSnd B₂) (p.1, y) :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually
      (h₁.eventually_analyticAt.and h₂.eventually_analyticAt)).mono fun _ hy ↦
      partialSnd_add hy.1.differentiableAt.hasFDerivAt.hasDerivAt_snd.differentiableAt
        hy.2.differentiableAt.hasFDerivAt.hasDerivAt_snd.differentiableAt
  rw [partialSnd_congr_of_eventuallyEq hev]
  exact partialSnd_add
    (analyticAt_partialSnd h₁).differentiableAt.hasFDerivAt.hasDerivAt_snd.differentiableAt
    (analyticAt_partialSnd h₂).differentiableAt.hasFDerivAt.hasDerivAt_snd.differentiableAt

/-- Restricting a Cauchy–Kovalevskaya solution from `U` to `V ⊆ U` yields a solution on `V`. -/
theorem IsLinearCauchyKovalevskayaSolOn.mono {a b d : ℝ → ℝ} {B : ℝ × ℝ → ℝ}
    {U V : Set (ℝ × ℝ)} (h : IsLinearCauchyKovalevskayaSolOn a b d B U) (hVU : V ⊆ U) :
    IsLinearCauchyKovalevskayaSolOn a b d B V :=
  ⟨h.1.mono hVU, fun p hp ↦ h.2 p (hVU hp)⟩

/-- The zero function solves the homogeneous linear Cauchy–Kovalevskaya PDE on any domain `U`. -/
theorem IsLinearCauchyKovalevskayaSolOn.zero (a b d : ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsLinearCauchyKovalevskayaSolOn a b d (0 : ℝ × ℝ → ℝ) U := by
  refine ⟨analyticOnNhd_const, fun p _ ↦ ?_⟩
  rw [show partialFst (0 : ℝ × ℝ → ℝ) = fun _ ↦ 0 from funext (partialFst_const 0),
    show partialSnd (0 : ℝ × ℝ → ℝ) = fun _ ↦ 0 from funext (partialSnd_const 0),
    partialFst_const, partialSnd_const, Pi.zero_apply]; ring

/-- Sums of real-analytic solutions of the linear Cauchy–Kovalevskaya PDE on `U` are solutions. -/
theorem IsLinearCauchyKovalevskayaSolOn.add {a b d : ℝ → ℝ} {B₁ B₂ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (h₁ : IsLinearCauchyKovalevskayaSolOn a b d B₁ U)
    (h₂ : IsLinearCauchyKovalevskayaSolOn a b d B₂ U) :
    IsLinearCauchyKovalevskayaSolOn a b d (B₁ + B₂) U := by
  refine ⟨h₁.1.add h₂.1, fun p hp ↦ ?_⟩
  have h1p := h₁.1 p hp
  have h2p := h₂.1 p hp
  have hsnd : partialSnd (B₁ + B₂) p = partialSnd B₁ p + partialSnd B₂ p :=
    partialSnd_add h1p.differentiableAt.hasFDerivAt.hasDerivAt_snd.differentiableAt
      h2p.differentiableAt.hasFDerivAt.hasDerivAt_snd.differentiableAt
  rw [partialSnd_partialSnd_add_of_analyticAt h1p h2p, hsnd,
    partialFst_partialFst_add_of_analyticAt h1p h2p, Pi.add_apply, h₁.2 p hp, h₂.2 p hp]; ring

/-- Scalar multiples of real-analytic solutions of the Cauchy–Kovalevskaya PDE are solutions. -/
theorem IsLinearCauchyKovalevskayaSolOn.smul {a b d : ℝ → ℝ} {B : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (c : ℝ) (h : IsLinearCauchyKovalevskayaSolOn a b d B U) :
    IsLinearCauchyKovalevskayaSolOn a b d (c • B) U := by
  refine ⟨(analyticOnNhd_const (v := c)).smul h.1, fun p hp ↦ ?_⟩
  rw [show partialFst (c • B) = fun q ↦ c • partialFst B q from
      funext (partialFst_const_smul c B),
    show partialSnd (c • B) = fun q ↦ c • partialSnd B q from
      funext (partialSnd_const_smul c B),
    partialFst_const_smul, partialSnd_const_smul, Pi.smul_apply]
  simp only [smul_eq_mul, h.2 p hp]; ring

end SolutionPredicate

/-! ### 2. Boundary Horizontal Derivative Evaluation Lemmas -/

section BoundaryDerivatives

private lemma eventuallyEq_iterate_partialFst_iteratedDeriv {B : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {u₀ ρ₀ : ℝ} (h : (fun u ↦ B (u, ρ₀)) =ᶠ[𝓝 u₀] φ) :
    ∀ n : ℕ, (fun u ↦ partialFst^[n] B (u, ρ₀)) =ᶠ[𝓝 u₀] iteratedDeriv n φ
  | 0 => by simpa only [Function.iterate_zero, id_eq, iteratedDeriv_zero] using h
  | n + 1 => by
    refine (eventuallyEq_iterate_partialFst_iteratedDeriv h n).deriv.mono fun u hu ↦ ?_
    change partialFst^[n + 1] B (u, ρ₀) = iteratedDeriv (n + 1) φ u
    rw [Function.iterate_succ_apply', partialFst_def, iteratedDeriv_succ]; exact hu

/-- Higher-order horizontal partial derivatives along the Cauchy line `ρ = ρ₀` coincide with
iterated derivatives of the boundary datum whenever `u ↦ B (u, ρ₀)` agrees with `φ` on a
neighborhood of `u₀`. -/
theorem iterate_partialFst_eq_iteratedDeriv_of_eventuallyEq {B : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {u₀ ρ₀ : ℝ} (h : (fun u ↦ B (u, ρ₀)) =ᶠ[𝓝 u₀] φ) (n : ℕ) :
    partialFst^[n] B (u₀, ρ₀) = iteratedDeriv n φ u₀ :=
  (eventuallyEq_iterate_partialFst_iteratedDeriv h n).eq_of_nhds

/-- Second horizontal partial derivative at `(u₀, ρ₀)` of a function agreeing with `φ` along
`ρ = ρ₀` near `u₀`. -/
theorem partialFst_partialFst_eq_iteratedDeriv_two_of_eventuallyEq {B : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {u₀ ρ₀ : ℝ} (h : (fun u ↦ B (u, ρ₀)) =ᶠ[𝓝 u₀] φ) :
    partialFst (partialFst B) (u₀, ρ₀) = iteratedDeriv 2 φ u₀ :=
  iterate_partialFst_eq_iteratedDeriv_of_eventuallyEq h 2

/-- Third horizontal partial derivative at `(u₀, ρ₀)` of a function agreeing with `φ` along
`ρ = ρ₀` near `u₀`. -/
theorem partialFst_partialFst_partialFst_eq_iteratedDeriv_three_of_eventuallyEq
    {B : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} {u₀ ρ₀ : ℝ} (h : (fun u ↦ B (u, ρ₀)) =ᶠ[𝓝 u₀] φ) :
    partialFst (partialFst (partialFst B)) (u₀, ρ₀) = iteratedDeriv 3 φ u₀ :=
  iterate_partialFst_eq_iteratedDeriv_of_eventuallyEq h 3

/-- Mixed partial derivative `∂_u ∂_ρ B (u₀, ρ₀)` of a function whose vertical derivative agrees
with `ψ` along `ρ = ρ₀` near `u₀`. -/
theorem partialFst_partialSnd_eq_deriv_of_eventuallyEq {B : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ}
    {u₀ ρ₀ : ℝ} (h : (fun u ↦ partialSnd B (u, ρ₀)) =ᶠ[𝓝 u₀] ψ) :
    partialFst (partialSnd B) (u₀, ρ₀) = deriv ψ u₀ := by
  simpa only [Function.iterate_one, iteratedDeriv_one] using
    iterate_partialFst_eq_iteratedDeriv_of_eventuallyEq h 1

/-- Third-order mixed partial derivative `∂_u² ∂_ρ B (u₀, ρ₀)` of a function whose vertical
derivative agrees with `ψ` along `ρ = ρ₀` near `u₀`. -/
theorem partialFst_partialFst_partialSnd_eq_iteratedDeriv_two_of_eventuallyEq
    {B : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} {u₀ ρ₀ : ℝ} (h : (fun u ↦ partialSnd B (u, ρ₀)) =ᶠ[𝓝 u₀] ψ) :
    partialFst (partialFst (partialSnd B)) (u₀, ρ₀) = iteratedDeriv 2 ψ u₀ :=
  iterate_partialFst_eq_iteratedDeriv_of_eventuallyEq h 2

end BoundaryDerivatives

/-! ### 3. Method of Majorants and Cauchy–Kovalevskaya Existence -/

section MajorantProof

private lemma exists_powerSeries_of_analyticAt {f : ℝ → ℝ} {x₀ : ℝ} (hf : AnalyticAt ℝ f x₀) :
    ∃ (c : ℕ → ℝ) (M R : ℝ), 0 < M ∧ 0 < R ∧ (∀ n, |c n| ≤ M * R⁻¹ ^ n) ∧
      ∀ t, |t| < R → HasSum (fun n ↦ c n * t ^ n) (f (x₀ + t)) := by
  obtain ⟨p, r₀, hr₀⟩ := hf
  obtain ⟨r, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr₀.r_pos
  have hR_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr_pos)
  obtain ⟨M, hM_pos, hMp⟩ :=
    p.norm_le_div_pow_of_pos_of_lt_radius hR_pos (hr_lt.trans_le hr₀.r_le)
  refine ⟨fun n ↦ p n (fun _ ↦ 1), M, (r : ℝ), hM_pos, hR_pos, fun n ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 : |p n (fun _ ↦ 1)| ≤ ‖p n‖ := by
      simpa only [Real.norm_eq_abs, norm_one, Finset.prod_const_one, mul_one] using
        (p n).le_opNorm (fun _ : Fin n ↦ (1 : ℝ))
    exact h1.trans ((hMp n).trans_eq (by rw [div_eq_mul_inv, inv_pow]))
  · have hmem : t ∈ Metric.eball (0 : ℝ) r₀ := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
      exact ((ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr ht).trans (by simpa using hr_lt)
    refine (hr₀.hasSum hmem).congr_fun fun n ↦ ?_
    have hfun : (fun _ : Fin n ↦ t) = fun _ : Fin n ↦ t • (1 : ℝ) := by ext; simp
    rw [hfun, (p n).map_smul_univ]; simp [mul_comm]

private lemma exists_common_powerSeries_five {a b d φ ψ : ℝ → ℝ} {u₀ ρ₀ : ℝ}
    (ha : AnalyticAt ℝ a ρ₀) (hb : AnalyticAt ℝ b ρ₀) (hd : AnalyticAt ℝ d ρ₀)
    (hφ : AnalyticAt ℝ φ u₀) (hψ : AnalyticAt ℝ ψ u₀) :
    ∃ (aSeq bSeq dSeq φSeq ψSeq : ℕ → ℝ) (M K R : ℝ), 0 < M ∧ 0 < K ∧ 0 < R ∧
      (∀ k, |aSeq k| ≤ M * R⁻¹ ^ k) ∧ (∀ k, |bSeq k| ≤ M * R⁻¹ ^ k) ∧
      (∀ k, |dSeq k| ≤ M * R⁻¹ ^ k) ∧ (∀ i, |φSeq i| ≤ K * R⁻¹ ^ i) ∧
      (∀ i, |ψSeq i| ≤ K * R⁻¹ ^ i) ∧
      (∀ y, |y - ρ₀| < R → a y = ∑' k : ℕ, aSeq k * (y - ρ₀) ^ k) ∧
      (∀ y, |y - ρ₀| < R → b y = ∑' k : ℕ, bSeq k * (y - ρ₀) ^ k) ∧
      (∀ y, |y - ρ₀| < R → d y = ∑' k : ℕ, dSeq k * (y - ρ₀) ^ k) ∧
      (∀ x, |x - u₀| < R → φ x = ∑' i : ℕ, φSeq i * (x - u₀) ^ i) ∧
      (∀ x, |x - u₀| < R → ψ x = ∑' i : ℕ, ψSeq i * (x - u₀) ^ i) := by
  obtain ⟨aSeq, Ma, Ra, hMa, hRa, ha_bd, ha_sum⟩ := exists_powerSeries_of_analyticAt ha
  obtain ⟨bSeq, Mb, Rb, hMb, hRb, hb_bd, hb_sum⟩ := exists_powerSeries_of_analyticAt hb
  obtain ⟨dSeq, Md, Rd, hMd, hRd, hd_bd, hd_sum⟩ := exists_powerSeries_of_analyticAt hd
  obtain ⟨φSeq, Kφ, Rφ, hKφ, hRφ, hφ_bd, hφ_sum⟩ := exists_powerSeries_of_analyticAt hφ
  obtain ⟨ψSeq, Kψ, Rψ, hKψ, hRψ, hψ_bd, hψ_sum⟩ := exists_powerSeries_of_analyticAt hψ
  let R : ℝ := min (min Ra Rb) (min Rd (min Rφ Rψ))
  have hR_pos : 0 < R := lt_min (lt_min hRa hRb) (lt_min hRd (lt_min hRφ hRψ))
  have hmono : ∀ {s : ℕ → ℝ} {C₀ R₀ C₁ : ℝ}, 0 < C₀ → C₀ ≤ C₁ → R ≤ R₀ →
      (∀ n, |s n| ≤ C₀ * R₀⁻¹ ^ n) → ∀ n, |s n| ≤ C₁ * R⁻¹ ^ n := fun hC₀ hC hR₀ hs n ↦
    (hs n).trans (mul_le_mul hC
      (pow_le_pow_left₀ (inv_nonneg.mpr (hR_pos.trans_le hR₀).le)
        ((inv_le_inv₀ (hR_pos.trans_le hR₀) hR_pos).mpr hR₀) n)
      (pow_nonneg (inv_nonneg.mpr (hR_pos.trans_le hR₀).le) n) (hC₀.le.trans hC))
  have hval : ∀ {f : ℝ → ℝ} {s : ℕ → ℝ} {x₀ R₀ : ℝ}, R ≤ R₀ →
      (∀ t, |t| < R₀ → HasSum (fun n ↦ s n * t ^ n) (f (x₀ + t))) →
      ∀ x, |x - x₀| < R → f x = ∑' n : ℕ, s n * (x - x₀) ^ n := fun {_ _ x₀ _} hR₀ hsum x hx ↦ by
    have h := hsum (x - x₀) (hx.trans_le hR₀); rw [add_sub_cancel] at h; exact h.tsum_eq.symm
  exact ⟨aSeq, bSeq, dSeq, φSeq, ψSeq, max Ma (max Mb Md), max Kφ Kψ, R,
    lt_of_lt_of_le hMa (le_max_left _ _), lt_of_lt_of_le hKφ (le_max_left _ _), hR_pos,
    hmono hMa (le_max_left _ _) ((min_le_left _ _).trans (min_le_left _ _)) ha_bd,
    hmono hMb ((le_max_left _ _).trans (le_max_right _ _))
      ((min_le_left _ _).trans (min_le_right _ _)) hb_bd,
    hmono hMd ((le_max_right _ _).trans (le_max_right _ _))
      ((min_le_right _ _).trans (min_le_left _ _)) hd_bd,
    hmono hKφ (le_max_left _ _)
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hφ_bd,
    hmono hKψ (le_max_right _ _)
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hψ_bd,
    hval ((min_le_left _ _).trans (min_le_left _ _)) ha_sum,
    hval ((min_le_left _ _).trans (min_le_right _ _)) hb_sum,
    hval ((min_le_right _ _).trans (min_le_left _ _)) hd_sum,
    hval ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hφ_sum,
    hval ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hψ_sum⟩

private noncomputable def ckCoeff (aSeq bSeq dSeq φSeq ψSeq : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => φSeq i
  | 1, i => ψSeq i
  | j + 2, i =>
      (1 / (((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ))) *
        ∑ k ∈ (Finset.range (j + 1)).attach,
          (((j - k.1 + 1 : ℕ) : ℝ) * aSeq k.1 * ckCoeff aSeq bSeq dSeq φSeq ψSeq (j - k.1 + 1) i +
            (((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ)) * bSeq k.1 *
              ckCoeff aSeq bSeq dSeq φSeq ψSeq (j - k.1) (i + 2) +
            dSeq k.1 * ckCoeff aSeq bSeq dSeq φSeq ψSeq (j - k.1) i)
termination_by j => j
decreasing_by all_goals have hk := Finset.mem_range.mp k.2; omega

private lemma ckCoeff_zero (aSeq bSeq dSeq φSeq ψSeq : ℕ → ℝ) (i : ℕ) :
    ckCoeff aSeq bSeq dSeq φSeq ψSeq 0 i = φSeq i := by rw [ckCoeff]

private lemma ckCoeff_one (aSeq bSeq dSeq φSeq ψSeq : ℕ → ℝ) (i : ℕ) :
    ckCoeff aSeq bSeq dSeq φSeq ψSeq 1 i = ψSeq i := by rw [ckCoeff]

private lemma ckCoeff_add_two (aSeq bSeq dSeq φSeq ψSeq : ℕ → ℝ) (j i : ℕ) :
    let c := ckCoeff aSeq bSeq dSeq φSeq ψSeq
    c (j + 2) i = (1 / (((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ))) *
      ∑ k ∈ Finset.range (j + 1),
        (((j - k + 1 : ℕ) : ℝ) * aSeq k * c (j - k + 1) i +
          (((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ)) * bSeq k * c (j - k) (i + 2) +
          dSeq k * c (j - k) i) := by
  dsimp only; rw [ckCoeff]; congr 1
  exact Finset.sum_attach (Finset.range (j + 1)) fun k ↦
    ((j - k + 1 : ℕ) : ℝ) * aSeq k * ckCoeff aSeq bSeq dSeq φSeq ψSeq (j - k + 1) i +
      (((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ)) * bSeq k *
        ckCoeff aSeq bSeq dSeq φSeq ψSeq (j - k) (i + 2) +
      dSeq k * ckCoeff aSeq bSeq dSeq φSeq ψSeq (j - k) i

private lemma choose_term2_le {i j k : ℕ} (hk : k ≤ j) :
    (Nat.choose ((i + 2) + (j - k)) (i + 2) : ℝ) * (((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ)) ≤
      (Nat.choose (i + (j + 2)) i : ℝ) * (((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ)) := by
  have h1 : Nat.choose (i + j + 2) (i + 2) * (i + 2) =
      Nat.choose (i + j + 2) (i + 1) * (j + 1) := by
    have := Nat.choose_succ_right_eq (i + j + 2) (i + 1)
    rwa [show i + j + 2 - (i + 1) = j + 1 by omega] at this
  have h2 : Nat.choose (i + j + 2) (i + 1) * (i + 1) = Nat.choose (i + j + 2) i * (j + 2) := by
    have := Nat.choose_succ_right_eq (i + j + 2) i
    rwa [show i + j + 2 - i = j + 2 by omega] at this
  exact_mod_cast calc
    Nat.choose ((i + 2) + (j - k)) (i + 2) * ((i + 2) * (i + 1))
        ≤ Nat.choose (i + j + 2) (i + 2) * ((i + 2) * (i + 1)) :=
          Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (by omega))
    _ = (Nat.choose (i + j + 2) (i + 2) * (i + 2)) * (i + 1) := by ring
    _ = (Nat.choose (i + j + 2) (i + 1) * (i + 1)) * (j + 1) := by rw [h1]; ring
    _ = Nat.choose (i + (j + 2)) i * ((j + 2) * (j + 1)) := by rw [h2, add_assoc]; ring

private lemma abs_ckCoeff_step_term {aSeq bSeq dSeq : ℕ → ℝ} {c : ℕ → ℕ → ℝ} {M K R α β : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hR : 0 < R) (hα_pos : 0 < α)
    (hβ_one : 1 ≤ β) (hβ_R : 2 * R⁻¹ ≤ β)
    (ha : ∀ k, |aSeq k| ≤ M * R⁻¹ ^ k) (hb : ∀ k, |bSeq k| ≤ M * R⁻¹ ^ k)
    (hd : ∀ k, |dSeq k| ≤ M * R⁻¹ ^ k) {i j k : ℕ} (hkj : k ≤ j)
    (hc1 : |c (j - k + 1) i| ≤ K * (Nat.choose (i + (j - k + 1)) i : ℝ) * α ^ i * β ^ (j - k + 1))
    (hc2 : |c (j - k) (i + 2)| ≤
      K * (Nat.choose ((i + 2) + (j - k)) (i + 2) : ℝ) * α ^ (i + 2) * β ^ (j - k))
    (hc3 : |c (j - k) i| ≤ K * (Nat.choose (i + (j - k)) i : ℝ) * α ^ i * β ^ (j - k)) :
    |((j - k + 1 : ℕ) : ℝ) * aSeq k * c (j - k + 1) i +
      (((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ)) * bSeq k * c (j - k) (i + 2) + dSeq k * c (j - k) i| ≤
    (((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ)) *
      (M * (2 + α ^ 2) * K * (Nat.choose (i + (j + 2)) i : ℝ) *
        α ^ i * β ^ (j + 1) * (1 / 2 : ℝ) ^ k) := by
  let D : ℝ := ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ)
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ_one
  have hq_pow : (R⁻¹ / β) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hβ_pos).mpr (by linarith)) k
  have hβ_exp : ∀ m, k ≤ m → R⁻¹ ^ k * β ^ (m - k) = (R⁻¹ / β) ^ k * β ^ m := fun m hm ↦ by
    rw [div_pow]; have hβk : β ^ k ≠ 0 := pow_ne_zero k hβ_pos.ne'
    field_simp [hβk]; rw [← pow_add, Nat.sub_add_cancel hm]
  have hmul : ∀ {p ch E x y : ℝ} {m : ℕ}, 0 ≤ p → 0 ≤ ch → 0 ≤ E → k ≤ m → m ≤ j + 1 →
      ch * p ≤ (Nat.choose (i + (j + 2)) i : ℝ) * D → |x| ≤ M * R⁻¹ ^ k →
      |y| ≤ K * ch * (E * α ^ i) * β ^ (m - k) →
      |p * x * y| ≤ D * (M * E * K * (Nat.choose (i + (j + 2)) i : ℝ) *
        α ^ i * β ^ (j + 1) * (1 / 2 : ℝ) ^ k) := by
    intro p ch E x y m hp hch hE hkm hmj hchp hx hy
    have hβm : β ^ m ≤ β ^ (j + 1) := pow_le_pow_right₀ hβ_one hmj
    rw [abs_mul, abs_mul, abs_of_nonneg hp]
    calc
      p * |x| * |y| ≤ p * (M * R⁻¹ ^ k) * (K * ch * (E * α ^ i) * β ^ (m - k)) := by gcongr
      _ = (ch * p) * (M * E * K * α ^ i * ((R⁻¹ / β) ^ k * β ^ m)) := by rw [← hβ_exp m hkm]; ring
      _ ≤ ((Nat.choose (i + (j + 2)) i : ℝ) * D) *
            (M * E * K * α ^ i * ((1 / 2 : ℝ) ^ k * β ^ (j + 1))) :=
            mul_le_mul hchp (by gcongr) (by positivity) (by positivity)
      _ = _ := by ring
  have hch1 : (Nat.choose (i + (j - k + 1)) i : ℝ) * ((j - k + 1 : ℕ) : ℝ) ≤
      (Nat.choose (i + (j + 2)) i : ℝ) * D := by
    dsimp only [D]; exact_mod_cast Nat.mul_le_mul (Nat.choose_le_choose _ (by omega))
      (le_trans (by omega : j - k + 1 ≤ j + 1) (Nat.le_mul_of_pos_left _ (by positivity)))
  have hch3 : (Nat.choose (i + (j - k)) i : ℝ) * 1 ≤ (Nat.choose (i + (j + 2)) i : ℝ) * D := by
    rw [mul_one]; dsimp only [D]; exact_mod_cast le_trans (Nat.choose_le_choose _ (by omega))
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < (j + 2) * (j + 1)))
  have ht1 := hmul (m := j + 1) (Nat.cast_nonneg _) (Nat.cast_nonneg _) zero_le_one (by omega)
    le_rfl hch1 (ha k) (by simpa only [one_mul, show j + 1 - k = j - k + 1 by omega] using hc1)
  have ht2 := hmul (m := j) (by positivity) (Nat.cast_nonneg _) (sq_nonneg α) hkj (Nat.le_succ j)
    (choose_term2_le hkj) (hb k) (hc2.trans_eq (by rw [pow_add]; ring))
  have ht3 := hmul (m := j) zero_le_one (Nat.cast_nonneg _) zero_le_one hkj (Nat.le_succ j)
    hch3 (hd k) (by simpa only [one_mul] using hc3)
  rw [one_mul] at ht3
  linarith [abs_add_le
    (((j - k + 1 : ℕ) : ℝ) * aSeq k * c (j - k + 1) i +
      (((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ)) * bSeq k * c (j - k) (i + 2)) (dSeq k * c (j - k) i),
    abs_add_le (((j - k + 1 : ℕ) : ℝ) * aSeq k * c (j - k + 1) i)
      ((((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ)) * bSeq k * c (j - k) (i + 2))]

private lemma abs_ckCoeff_le {aSeq bSeq dSeq φSeq ψSeq : ℕ → ℝ} {M K R α β : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hR : 0 < R)
    (ha : ∀ k, |aSeq k| ≤ M * R⁻¹ ^ k) (hb : ∀ k, |bSeq k| ≤ M * R⁻¹ ^ k)
    (hd : ∀ k, |dSeq k| ≤ M * R⁻¹ ^ k) (hφ : ∀ i, |φSeq i| ≤ K * R⁻¹ ^ i)
    (hψ : ∀ i, |ψSeq i| ≤ K * R⁻¹ ^ i) (hα_one : 1 ≤ α) (hα_R : R⁻¹ ≤ α)
    (hβ_one : 1 ≤ β) (hβ_R : 2 * R⁻¹ ≤ β) (hβ_M : 6 * M * (1 + α ^ 2) ≤ β) :
    ∀ j i, |ckCoeff aSeq bSeq dSeq φSeq ψSeq j i| ≤
      K * (Nat.choose (i + j) i : ℝ) * α ^ i * β ^ j := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα_one
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ_one
  have hRinv : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
  intro j; induction j using Nat.strong_induction_on with
  | ind m ih =>
    intro i; match m with
    | 0 =>
      rw [ckCoeff_zero, add_zero, Nat.choose_self, Nat.cast_one, mul_one, pow_zero, mul_one]
      exact (hφ i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRinv hα_R i) hK.le)
    | 1 =>
      rw [ckCoeff_one, pow_one]
      have hch : (1 : ℝ) ≤ (Nat.choose (i + 1) i : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos (Nat.le_succ i))
      calc
        |ψSeq i| ≤ K * R⁻¹ ^ i := hψ i
        _ ≤ K * α ^ i := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRinv hα_R i) hK.le
        _ = K * 1 * α ^ i * 1 := by ring
        _ ≤ K * (Nat.choose (i + 1) i : ℝ) * α ^ i * β := by gcongr
    | j + 2 =>
      rw [ckCoeff_add_two]
      let D : ℝ := ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ)
      have hD_pos : 0 < D := by dsimp [D]; positivity
      have hhalf : ∑ k ∈ Finset.range (j + 1), ((1 / 2 : ℝ) ^ k) ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        linarith [show ((1 / 2 : ℝ) ^ (j + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (j + 1) by
          ring, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (j + 1)]
      have hfactor : 2 * M * (2 + α ^ 2) ≤ β :=
        (by nlinarith [sq_nonneg α] : 2 * M * (2 + α ^ 2) ≤ 6 * M * (1 + α ^ 2)).trans hβ_M
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hD_pos)]
      calc
        1 / D * |∑ k ∈ Finset.range (j + 1), _|
            ≤ 1 / D * ∑ k ∈ Finset.range (j + 1),
                |((j - k + 1 : ℕ) : ℝ) * aSeq k * ckCoeff aSeq bSeq dSeq φSeq ψSeq (j - k + 1) i +
                  (((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ)) * bSeq k *
                    ckCoeff aSeq bSeq dSeq φSeq ψSeq (j - k) (i + 2) +
                  dSeq k * ckCoeff aSeq bSeq dSeq φSeq ψSeq (j - k) i| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ 1 / D * ∑ k ∈ Finset.range (j + 1),
              (D * (M * (2 + α ^ 2) * K * (Nat.choose (i + (j + 2)) i : ℝ) *
                α ^ i * β ^ (j + 1)) * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ by
              dsimp only [D]; simpa only [mul_assoc] using
                abs_ckCoeff_step_term hM hK hR hα_pos hβ_one hβ_R ha hb hd
                  (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
                  (ih (j - k + 1) (by have := Finset.mem_range.mp hk; omega) i)
                  (ih (j - k) (by have := Finset.mem_range.mp hk; omega) (i + 2))
                  (ih (j - k) (by have := Finset.mem_range.mp hk; omega) i)) (by positivity)
        _ = (M * (2 + α ^ 2) * K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 1)) *
              ∑ k ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ k := by
            rw [← Finset.mul_sum]; field_simp [hD_pos.ne']
        _ ≤ (M * (2 + α ^ 2) * K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 1)) *
              2 := by gcongr
        _ = (2 * M * (2 + α ^ 2)) * (K * (Nat.choose (i + (j + 2)) i : ℝ) *
              α ^ i * β ^ (j + 1)) := by ring
        _ ≤ β * (K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 1)) := by gcongr
        _ = K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 2) := by rw [pow_succ]; ring

private lemma abs_ckCoeff_geom_bound {c : ℕ → ℕ → ℝ} {K α β : ℝ} (hK : 0 < K)
    (hα : 0 < α) (hβ : 0 < β)
    (hc : ∀ j i, |c j i| ≤ K * (Nat.choose (i + j) i : ℝ) * α ^ i * β ^ j) (j i : ℕ) :
    |c j i| ≤ K * (2 * α) ^ i * (2 * β) ^ j := by
  have hch : (Nat.choose (i + j) i : ℝ) ≤ (2 : ℝ) ^ (i + j) := by
    exact_mod_cast calc
      Nat.choose (i + j) i ≤ ∑ m ∈ Finset.range (i + j + 1), Nat.choose (i + j) m :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (i + j) := Nat.sum_range_choose (i + j)
  calc
    |c j i| ≤ K * (Nat.choose (i + j) i : ℝ) * α ^ i * β ^ j := hc j i
    _ ≤ K * (2 : ℝ) ^ (i + j) * α ^ i * β ^ j := by gcongr
    _ = K * (2 * α) ^ i * (2 * β) ^ j := by rw [pow_add, mul_pow, mul_pow]; ring

/-! #### 1D Power Series Differentiation, Cauchy Product, and Double-Sum Helpers -/

private lemma summable_powerSeries_norm {f : ℕ → ℝ} {C A x₀ r x : ℝ}
    (hC : 0 ≤ C) (hA : 0 < A) (hf : ∀ n, |f n| ≤ C * A ^ n)
    (hr : r * A < 1) (hx : |x - x₀| < r) :
    Summable fun n : ℕ ↦ ‖f n * (x - x₀) ^ n‖ := by
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg _) hx
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (mul_nonneg hr_pos.le hA.le) hr).mul_left C)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |f n| * |x - x₀| ^ n ≤ (C * A ^ n) * r ^ n := by gcongr; exact hf n
    _ = C * (r * A) ^ n := by rw [mul_pow]; ring

private lemma abs_tsum_le_of_norm_le_geom {g : ℕ → ℝ} {C q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1)
    (hg : ∀ n, ‖g n‖ ≤ C * q ^ n) : |∑' n : ℕ, g n| ≤ C * (1 - q)⁻¹ := by
  have hmaj := (hasSum_geometric_of_lt_one hq₀ hq).mul_left C
  have hs : Summable fun n : ℕ ↦ ‖g n‖ := .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg hmaj.summable
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hg hmaj.summable).trans_eq hmaj.tsum_eq)

private lemma abs_tsum_powerSeries_le {f : ℕ → ℝ} {C A t r : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hf : ∀ n, |f n| ≤ C * A ^ n) (ht : |t| ≤ r) (hrA : r * A = 1 / 8) :
    |∑' n : ℕ, f n * t ^ n| ≤ 2 * C := by
  have h := abs_tsum_le_of_norm_le_geom (g := fun n ↦ f n * t ^ n) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by norm_num) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc
        |f n| * |t| ^ n ≤ (C * A ^ n) * r ^ n := by gcongr; exact hf n
        _ = C * (1 / 8 : ℝ) ^ n := by rw [← hrA, mul_pow]; ring
  nlinarith

private lemma deriv_eq_powerSeries_of_eqOn {F : ℝ → ℝ} {f : ℕ → ℝ} {C A x₀ r x : ℝ}
    (hC : 0 ≤ C) (hA : 0 < A) (hr_pos : 0 < r) (hf : ∀ n, |f n| ≤ C * A ^ n)
    (hr : 2 * r * A < 1) (hx : x ∈ Ioo (x₀ - r) (x₀ + r))
    (hF : ∀ y ∈ Ioo (x₀ - r) (x₀ + r), F y = ∑' n : ℕ, f n * (y - x₀) ^ n) :
    deriv F x = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * f (n + 1) * (x - x₀) ^ n := by
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else C * A * (2 * r * A) ^ (n - 1)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using (summable_geometric_of_lt_one (by positivity) hr).mul_left (C * A)
  let g' : ℕ → ℝ → ℝ := fun n y ↦ if n = 0 then 0 else (n : ℝ) * f n * (y - x₀) ^ (n - 1)
  have hg : ∀ n : ℕ, ∀ y ∈ Ioo (x₀ - r) (x₀ + r),
      HasDerivAt (fun t ↦ f n * (t - x₀) ^ n) (g' n y) y := fun n y _ ↦ by
    cases n with
    | zero => simpa [g'] using hasDerivAt_const y (f 0)
    | succ k =>
      simpa [g', mul_assoc, mul_left_comm, mul_comm] using
        (((hasDerivAt_id y).sub_const x₀).pow (k + 1)).const_mul (f (k + 1))
  have hg' : ∀ n : ℕ, ∀ y ∈ Ioo (x₀ - r) (x₀ + r), ‖g' n y‖ ≤ u n := fun n y hy ↦ by
    cases n with
    | zero => simp [g', u]
    | succ k =>
      simp only [g', u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
      have hy_abs : |y - x₀| ≤ r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.succ_le_of_lt k.lt_two_pow_self
      calc
        ((k + 1 : ℕ) : ℝ) * |f (k + 1)| * |y - x₀| ^ k
            ≤ (2 : ℝ) ^ k * (C * A ^ (k + 1)) * r ^ k := by gcongr; exact hf (k + 1)
        _ = C * A * (2 * r * A) ^ k := by rw [pow_succ, mul_pow, mul_pow]; ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
    (⟨by linarith, by linarith⟩ : x₀ ∈ Ioo (x₀ - r) (x₀ + r))
    (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [zero_pow (show n ≠ 0 by simpa using hn)]) hx
  have hshift : (∑' n : ℕ, g' n x) = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * f (n + 1) * (x - x₀) ^ n := by
    rw [(.of_norm_bounded hu fun n ↦ hg' n x hx : Summable fun n ↦ g' n x).tsum_eq_zero_add]
    simp [g']
  rw [hshift] at htsum
  exact (Filter.EventuallyEq.deriv_eq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hF)).trans htsum.deriv

private lemma cauchyProd_term_eq (f g : ℕ → ℝ) (y : ℝ) (j : ℕ) :
    (∑ k ∈ Finset.range (j + 1), (f k * y ^ k) * (g (j - k) * y ^ (j - k))) =
      (∑ k ∈ Finset.range (j + 1), f k * g (j - k)) * y ^ j := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  calc
    (f k * y ^ k) * (g (j - k) * y ^ (j - k)) = (f k * g (j - k)) * (y ^ k * y ^ (j - k)) := by ring
    _ = (f k * g (j - k)) * y ^ j := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private lemma tsum_mul_tsum_powerSeries {f g : ℕ → ℝ} {y : ℝ}
    (hf : Summable fun n : ℕ ↦ ‖f n * y ^ n‖) (hg : Summable fun n : ℕ ↦ ‖g n * y ^ n‖) :
    (∑' k : ℕ, f k * y ^ k) * (∑' m : ℕ, g m * y ^ m) =
      ∑' j : ℕ, (∑ k ∈ Finset.range (j + 1), f k * g (j - k)) * y ^ j := by
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg]
  exact tsum_congr (cauchyProd_term_eq f g y)

private lemma summable_cauchyProd_powerSeries {f g : ℕ → ℝ} {y : ℝ}
    (hf : Summable fun n : ℕ ↦ ‖f n * y ^ n‖) (hg : Summable fun n : ℕ ↦ ‖g n * y ^ n‖) :
    Summable fun j : ℕ ↦ (∑ k ∈ Finset.range (j + 1), f k * g (j - k)) * y ^ j :=
  (summable_norm_sum_mul_range_of_summable_norm hf hg).of_norm.congr (cauchyProd_term_eq f g y)

private lemma summable_prod_geometric {C q₁ q₂ : ℝ} (hq₁₀ : 0 ≤ q₁) (hq₁ : q₁ < 1)
    (hq₂₀ : 0 ≤ q₂) (hq₂ : q₂ < 1) :
    Summable fun p : ℕ × ℕ ↦ C * q₁ ^ p.1 * q₂ ^ p.2 := by
  simpa only [mul_assoc] using ((summable_geometric_of_lt_one hq₁₀ hq₁).mul_of_nonneg
    (summable_geometric_of_lt_one hq₂₀ hq₂)
    (fun _ ↦ pow_nonneg hq₁₀ _) (fun _ ↦ pow_nonneg hq₂₀ _)).mul_left C

private lemma tsum_prod_eq_fst {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    (∑' q : ℕ × ℕ, f q) = ∑' i : ℕ, ∑' j : ℕ, f (i, j) :=
  hf.tsum_prod' (fun i ↦ hf.comp_injective (Prod.mk_right_injective i))

private lemma tsum_comm_of_summable {f : ℕ → ℕ → ℝ} (hf : Summable fun q : ℕ × ℕ ↦ f q.1 q.2) :
    (∑' i : ℕ, ∑' j : ℕ, f i j) = ∑' j : ℕ, ∑' i : ℕ, f i j :=
  ((hf : Summable (Function.uncurry f)).tsum_comm'
    (fun i ↦ hf.comp_injective (Prod.mk_right_injective i))
    (fun j ↦ hf.comp_injective (Prod.mk_left_injective j))).symm

private lemma pow_two_shift_mul_le {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (2 * C * (2 * A) ^ (n + 1)) ≤ (4 * C * A) * (4 * A) ^ n := by
  have hn : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
  calc
    ((n + 1 : ℕ) : ℝ) * (2 * C * (2 * A) ^ (n + 1))
        ≤ (2 : ℝ) ^ n * (2 * C * (2 * A) ^ (n + 1)) := by gcongr
    _ = (4 * C * A) * ((2 : ℝ) ^ n * (2 * A) ^ n) := by rw [pow_succ]; ring
    _ = (4 * C * A) * (4 * A) ^ n := by rw [← mul_pow]; congr 2; ring

private lemma ck_second_deriv_term_bound {c : ℕ → ℕ → ℝ} {K α β u₀ r₁ u : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hβ : 0 < β) (hr₁_2α : r₁ * (2 * α) = 1 / 8)
    (hc : ∀ j i, |c j i| ≤ K * (2 * α) ^ i * (2 * β) ^ j)
    (hu : |u - u₀| ≤ r₁) (j i : ℕ) :
    ‖((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ) * c j (i + 2) * (u - u₀) ^ i‖ ≤
      2 * K * (2 * α) ^ 2 * (2 * β) ^ j * (1 / 2 : ℝ) ^ i := by
  have hi1 : ((i + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ i := by
    exact_mod_cast Nat.succ_le_of_lt i.lt_two_pow_self
  have hi2 : ((i + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
    exact_mod_cast Nat.succ_le_of_lt (i + 1).lt_two_pow_self
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity)]
  calc
    ((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ) * |c j (i + 2)| * |u - u₀| ^ i
        ≤ ((2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ i) * (K * (2 * α) ^ (i + 2) * (2 * β) ^ j) * r₁ ^ i := by
          gcongr; exact hc j (i + 2)
    _ = 2 * K * (2 * α) ^ 2 * (2 * β) ^ j *
          ((2 : ℝ) ^ i * (2 : ℝ) ^ i * (2 * α) ^ i * r₁ ^ i) := by rw [pow_succ, pow_add]; ring
    _ = 2 * K * (2 * α) ^ 2 * (2 * β) ^ j * (2 * 2 * (r₁ * (2 * α))) ^ i := by
          rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 2; ring
    _ = 2 * K * (2 * α) ^ 2 * (2 * β) ^ j * (1 / 2 : ℝ) ^ i := by rw [hr₁_2α]; norm_num

/-! #### Analyticity of Bivariate Power Series via Abel's Lemma -/

private def finTwoNatEquiv : (Fin 2 → ℕ) ≃ ℕ × ℕ where
  toFun m := (m 0, m 1)
  invFun q := ![q.1, q.2]
  left_inv m := by ext k; fin_cases k <;> rfl
  right_inv q := by cases q; rfl

private lemma analyticOnNhd_bivariate_tsum {c : ℕ → ℕ → ℝ} {K α β u₀ ρ₀ r₁ r₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hr₁ : r₁ < (2 * α)⁻¹) (hr₂ : r₂ < (2 * β)⁻¹)
    (hc : ∀ j i, |c j i| ≤ K * (2 * α) ^ i * (2 * β) ^ j) :
    AnalyticOnNhd ℝ
      (fun p : ℝ × ℝ ↦ ∑' q : ℕ × ℕ, c q.2 q.1 * (p.1 - u₀) ^ q.1 * (p.2 - ρ₀) ^ q.2)
      (Ioo (u₀ - r₁) (u₀ + r₁) ×ˢ Ioo (ρ₀ - r₂) (ρ₀ + r₂)) := by
  let cC : (Fin 2 → ℕ) → ℂ := fun m ↦ ((c (m 1) (m 0) : ℝ) : ℂ)
  let w : Fin 2 → ℂ := ![(((2 * α)⁻¹ : ℝ) : ℂ), (((2 * β)⁻¹ : ℝ) : ℂ)]
  have hw_bound : ∀ m : Fin 2 → ℕ, ‖(∏ k : Fin 2, w k ^ m k) • cC m‖ ≤ K := fun m ↦ by
    rw [norm_smul, Fin.prod_univ_two, norm_mul, norm_pow, norm_pow]; dsimp [w, cC]
    simp only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * α)),
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * β))]
    calc
      (2 * α)⁻¹ ^ m 0 * (2 * β)⁻¹ ^ m 1 * |c (m 1) (m 0)|
          ≤ (2 * α)⁻¹ ^ m 0 * (2 * β)⁻¹ ^ m 1 * (K * (2 * α) ^ m 0 * (2 * β) ^ m 1) := by
            gcongr; exact hc (m 1) (m 0)
      _ = K * ((2 * α)⁻¹ ^ m 0 * (2 * α) ^ m 0) * ((2 * β)⁻¹ ^ m 1 * (2 * β) ^ m 1) := by ring
      _ = K := by
            rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ (by positivity),
              inv_mul_cancel₀ (by positivity)]; simp
  have hFC := (Complex.analyticOnNhd_monomial_tsum_of_norm_smul_le hw_bound).restrictScalars
    (𝕜 := ℝ)
  let L : ℝ × ℝ →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.pi
    ![Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ),
      Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)]
  let embed : ℝ × ℝ → (Fin 2 → ℂ) := fun p ↦ L (p - (u₀, ρ₀))
  have hembed_lt : ∀ p ∈ Ioo (u₀ - r₁) (u₀ + r₁) ×ˢ Ioo (ρ₀ - r₂) (ρ₀ + r₂),
      ∀ k : Fin 2, ‖embed p k‖ < ‖w k‖ := fun p hp k ↦ by
    fin_cases k
    · change ‖((p.1 - u₀ : ℝ) : ℂ)‖ < ‖(((2 * α)⁻¹ : ℝ) : ℂ)‖
      simp only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * α))]
      exact (abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩).trans hr₁
    · change ‖((p.2 - ρ₀ : ℝ) : ℂ)‖ < ‖(((2 * β)⁻¹ : ℝ) : ℂ)‖
      simp only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * β))]
      exact (abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩).trans hr₂
  have hcomp_an : AnalyticOnNhd ℝ
      (fun p : ℝ × ℝ ↦ Complex.reCLM (∑' m : Fin 2 → ℕ, (∏ k : Fin 2, embed p k ^ m k) • cC m))
      (Ioo (u₀ - r₁) (u₀ + r₁) ×ˢ Ioo (ρ₀ - r₂) (ρ₀ + r₂)) := fun p hp ↦
    (Complex.reCLM.analyticAt _).comp
      ((hFC (embed p) fun k _ ↦ by
        rw [Metric.mem_ball, dist_zero_right]; exact hembed_lt p hp k).comp
        ((L.analyticAt _).comp (analyticAt_id.sub analyticAt_const)))
  refine hcomp_an.congr (isOpen_Ioo.prod isOpen_Ioo) fun p hp ↦ ?_
  have hterm : ∀ m : Fin 2 → ℕ, (∏ k : Fin 2, embed p k ^ m k) • cC m =
      Complex.ofRealCLM (c (m 1) (m 0) * (p.1 - u₀) ^ m 0 * (p.2 - ρ₀) ^ m 1) := fun m ↦ by
    rw [Fin.prod_univ_two]
    change (((p.1 - u₀ : ℝ) : ℂ) ^ m 0 * ((p.2 - ρ₀ : ℝ) : ℂ) ^ m 1) * ((c (m 1) (m 0) : ℝ) : ℂ) =
      ((c (m 1) (m 0) * (p.1 - u₀) ^ m 0 * (p.2 - ρ₀) ^ m 1 : ℝ) : ℂ)
    push_cast; ring
  simp_rw [hterm]
  have hsum_real : Summable fun m : Fin 2 → ℕ ↦
      c (m 1) (m 0) * (p.1 - u₀) ^ m 0 * (p.2 - ρ₀) ^ m 1 :=
    Summable.of_norm ((Complex.summable_norm_monomial_of_norm_smul_le hw_bound
      (hembed_lt p hp)).congr fun m ↦ by rw [hterm m]; exact Complex.norm_real _)
  rw [← Complex.ofRealCLM.map_tsum hsum_real]
  exact (Complex.ofReal_re _).trans (finTwoNatEquiv.tsum_eq
    fun q : ℕ × ℕ ↦ c q.2 q.1 * (p.1 - u₀) ^ q.1 * (p.2 - ρ₀) ^ q.2)

/-! #### Bivariate Term-by-Term Partial Derivative and Coefficient Identities -/

private lemma ck_bivariate_second_fst_eq {c : ℕ → ℕ → ℝ} {K α β u₀ ρ₀ r₁ r₂ u ρ : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hβ : 0 < β) (hr₁ : 0 < r₁)
    (hr₁_2α : r₁ * (2 * α) = 1 / 8) (hr₂_2β : r₂ * (2 * β) = 1 / 8)
    (hc : ∀ j i, |c j i| ≤ K * (2 * α) ^ i * (2 * β) ^ j)
    (hu : u ∈ Ioo (u₀ - r₁) (u₀ + r₁)) (hρ : ρ ∈ Ioo (ρ₀ - r₂) (ρ₀ + r₂))
    (hB_eq_H : ∀ x ∈ Ioo (u₀ - r₁) (u₀ + r₁),
      (∑' q : ℕ × ℕ, c q.2 q.1 * (x - u₀) ^ q.1 * (ρ - ρ₀) ^ q.2) =
        ∑' i : ℕ, (∑' j : ℕ, c j i * (ρ - ρ₀) ^ j) * (x - u₀) ^ i) :
    partialFst (partialFst
        (fun p : ℝ × ℝ ↦ ∑' q : ℕ × ℕ, c q.2 q.1 * (p.1 - u₀) ^ q.1 * (p.2 - ρ₀) ^ q.2)) (u, ρ) =
      ∑' j : ℕ, (∑' i : ℕ, ((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ) * c j (i + 2) * (u - u₀) ^ i) *
        (ρ - ρ₀) ^ j := by
  let B : ℝ × ℝ → ℝ := fun p ↦ ∑' q : ℕ × ℕ, c q.2 q.1 * (p.1 - u₀) ^ q.1 * (p.2 - ρ₀) ^ q.2
  let H : ℕ → ℝ := fun i ↦ ∑' j : ℕ, c j i * (ρ - ρ₀) ^ j
  have hρ_abs : |ρ - ρ₀| ≤ r₂ := abs_le.mpr ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hu_abs : |u - u₀| ≤ r₁ := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hH_bd : ∀ i, |H i| ≤ (2 * K) * (2 * α) ^ i := fun i ↦ by
    have := abs_tsum_powerSeries_le (by positivity : 0 ≤ K * (2 * α) ^ i) (by positivity)
      (fun j ↦ hc j i) hρ_abs hr₂_2β
    linarith
  have hH1_bd : ∀ i, |((i + 1 : ℕ) : ℝ) * H (i + 1)| ≤ (4 * K * α) * (4 * α) ^ i := fun i ↦ by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hH_bd (i + 1)) (Nat.cast_nonneg _)).trans
      (pow_two_shift_mul_le hK.le hα.le i)
  have hpfst : ∀ x ∈ Ioo (u₀ - r₁) (u₀ + r₁),
      partialFst B (x, ρ) = ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * H (i + 1) * (x - u₀) ^ i := fun x hx ↦
    deriv_eq_powerSeries_of_eqOn (by positivity) (by positivity) hr₁ hH_bd (by linarith [hr₁_2α])
      hx hB_eq_H
  change partialFst (partialFst B) (u, ρ) = _
  rw [partialFst_def, deriv_eq_powerSeries_of_eqOn (by positivity) (by positivity) hr₁ hH1_bd
    (by linarith [hr₁_2α]) hu hpfst]
  have hsum_ij : Summable fun q : ℕ × ℕ ↦
      ((q.1 + 2 : ℕ) * (q.1 + 1 : ℕ) : ℝ) * c q.2 (q.1 + 2) * (u - u₀) ^ q.1 * (ρ - ρ₀) ^ q.2 := by
    refine Summable.of_norm_bounded (summable_prod_geometric (C := 2 * K * (2 * α) ^ 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num))
      fun q ↦ ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs]
    calc
      ‖((q.1 + 2 : ℕ) * (q.1 + 1 : ℕ) : ℝ) * c q.2 (q.1 + 2) * (u - u₀) ^ q.1‖ * |ρ - ρ₀| ^ q.2
          ≤ (2 * K * (2 * α) ^ 2 * (2 * β) ^ q.2 * (1 / 2 : ℝ) ^ q.1) * r₂ ^ q.2 := by
            gcongr; exact ck_second_deriv_term_bound hK hα hβ hr₁_2α hc hu_abs q.2 q.1
      _ = 2 * K * (2 * α) ^ 2 * (1 / 2 : ℝ) ^ q.1 * (r₂ ^ q.2 * (2 * β) ^ q.2) := by ring
      _ = 2 * K * (2 * α) ^ 2 * (1 / 2 : ℝ) ^ q.1 * (1 / 8 : ℝ) ^ q.2 := by rw [← mul_pow, hr₂_2β]
  rw [show (∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (((i + 1 + 1 : ℕ) : ℝ) * H (i + 1 + 1)) * (u - u₀) ^ i) =
      ∑' i : ℕ, ∑' j : ℕ,
        ((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ) * c j (i + 2) * (u - u₀) ^ i * (ρ - ρ₀) ^ j from
    tsum_congr fun i ↦ by
      dsimp [H]; rw [← mul_assoc, ← tsum_mul_left, ← tsum_mul_right]
      exact tsum_congr fun _ ↦ by push_cast; ring, tsum_comm_of_summable hsum_ij]
  exact tsum_congr fun _ ↦ by rw [tsum_mul_right]

private lemma ck_G2_bound {c : ℕ → ℕ → ℝ} {K α β u₀ r₁ u : ℝ} (hK : 0 < K) (hα : 0 < α)
    (hβ : 0 < β) (hr₁_2α : r₁ * (2 * α) = 1 / 8)
    (hc : ∀ j i, |c j i| ≤ K * (2 * α) ^ i * (2 * β) ^ j) (hu : |u - u₀| ≤ r₁) (j : ℕ) :
    |∑' i : ℕ, ((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ) * c j (i + 2) * (u - u₀) ^ i| ≤
      (4 * K * (2 * α) ^ 2) * (2 * β) ^ j := by
  have h := abs_tsum_le_of_norm_le_geom (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (ck_second_deriv_term_bound hK hα hβ hr₁_2α hc hu j)
  linarith

private lemma ck_pde_coeff_eq {aSeq bSeq dSeq φSeq ψSeq : ℕ → ℝ} {K α β u₀ r₁ u : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hβ : 0 < β) (hr₁_2α : r₁ * (2 * α) = 1 / 8)
    (hc : ∀ j i, |ckCoeff aSeq bSeq dSeq φSeq ψSeq j i| ≤ K * (2 * α) ^ i * (2 * β) ^ j)
    (hu : |u - u₀| < r₁) (j : ℕ) :
    let c := ckCoeff aSeq bSeq dSeq φSeq ψSeq
    let G : ℕ → ℝ := fun m ↦ ∑' i : ℕ, c m i * (u - u₀) ^ i
    let G₂ : ℕ → ℝ := fun m ↦
      ∑' i : ℕ, ((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ) * c m (i + 2) * (u - u₀) ^ i
    ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ) * G (j + 2) =
      (∑ k ∈ Finset.range (j + 1), aSeq k * (((j - k + 1 : ℕ) : ℝ) * G (j - k + 1))) +
        (∑ k ∈ Finset.range (j + 1), bSeq k * G₂ (j - k)) +
        (∑ k ∈ Finset.range (j + 1), dSeq k * G (j - k)) := by
  intro c G G₂
  have hsum_G : ∀ m : ℕ, Summable fun i : ℕ ↦ c m i * (u - u₀) ^ i := fun m ↦
    (summable_powerSeries_norm (by positivity : 0 ≤ K * (2 * β) ^ m) (by positivity : 0 < 2 * α)
      (fun i ↦ by rw [mul_right_comm]; exact hc m i) (by linarith [hr₁_2α]) hu).of_norm
  have hsum_G2 : ∀ m : ℕ,
      Summable fun i : ℕ ↦ ((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ) * c m (i + 2) * (u - u₀) ^ i := fun m ↦
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
        (2 * K * (2 * α) ^ 2 * (2 * β) ^ m))
      (ck_second_deriv_term_bound hK hα hβ hr₁_2α hc hu.le m)
  let T : ℕ → ℕ → ℝ := fun k i ↦
    (((j - k + 1 : ℕ) : ℝ) * aSeq k * c (j - k + 1) i +
      (((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ)) * bSeq k * c (j - k) (i + 2) +
      dSeq k * c (j - k) i) * (u - u₀) ^ i
  have hterm_sum : ∀ k ∈ Finset.range (j + 1), Summable (T k) := fun k _ ↦
    ((((hsum_G (j - k + 1)).mul_left (((j - k + 1 : ℕ) : ℝ) * aSeq k)).add
      ((hsum_G2 (j - k)).mul_left (bSeq k))).add
      ((hsum_G (j - k)).mul_left (dSeq k))).congr fun _ ↦ by dsimp [T]; ring
  have hD_ne : (((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  calc
    ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ) * G (j + 2)
        = ∑' i : ℕ, ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ) * (c (j + 2) i * (u - u₀) ^ i) := by
          dsimp [G]; rw [tsum_mul_left]
    _ = ∑' i : ℕ, ∑ k ∈ Finset.range (j + 1), T k i := tsum_congr fun i ↦ by
          change ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ) *
            (ckCoeff aSeq bSeq dSeq φSeq ψSeq (j + 2) i * (u - u₀) ^ i) = _
          rw [ckCoeff_add_two, ← mul_assoc, ← mul_assoc, mul_one_div_cancel hD_ne, one_mul,
            Finset.sum_mul]
    _ = ∑ k ∈ Finset.range (j + 1), ∑' i : ℕ, T k i := Summable.tsum_finsetSum hterm_sum
    _ = ∑ k ∈ Finset.range (j + 1), (aSeq k * (((j - k + 1 : ℕ) : ℝ) * G (j - k + 1)) +
          bSeq k * G₂ (j - k) + dSeq k * G (j - k)) := Finset.sum_congr rfl fun k _ ↦ by
          have h1 := (hsum_G (j - k + 1)).mul_left (((j - k + 1 : ℕ) : ℝ) * aSeq k)
          have h2 := (hsum_G2 (j - k)).mul_left (bSeq k)
          have h3 := (hsum_G (j - k)).mul_left (dSeq k)
          have hsplit : (∑' i : ℕ, T k i) =
              (∑' i : ℕ, ((j - k + 1 : ℕ) : ℝ) * aSeq k * (c (j - k + 1) i * (u - u₀) ^ i)) +
              (∑' i : ℕ, bSeq k * (((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ) * c (j - k) (i + 2) *
                (u - u₀) ^ i)) + (∑' i : ℕ, dSeq k * (c (j - k) i * (u - u₀) ^ i)) := by
            rw [← h1.tsum_add h2, ← (h1.add h2).tsum_add h3]
            exact tsum_congr fun _ ↦ by dsimp [T]; ring
          rw [hsplit, tsum_mul_left, tsum_mul_left, tsum_mul_left]; dsimp [G, G₂]; ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

/-! #### Main Existence Theorem -/

/-- **Planar real-analytic Cauchy–Kovalevskaya existence theorem.**
For real-analytic coefficient functions `a, b, d : ℝ → ℝ` at `ρ₀` and real-analytic Cauchy data
`φ, ψ : ℝ → ℝ` at `u₀`, there exist radii `r₁ > 0` and `r₂ > 0` and a real-analytic function
`B : ℝ × ℝ → ℝ` on the open rectangle `Ioo (u₀ - r₁) (u₀ + r₁) ×ˢ Ioo (ρ₀ - r₂) (ρ₀ + r₂)` solving
`∂_ρ² B = a(ρ) ∂_ρ B + b(ρ) ∂_u² B + d(ρ) B` with Cauchy data `B(u, ρ₀) = φ(u)` and
`∂_ρ B(u, ρ₀) = ψ(u)` for all `u ∈ Ioo (u₀ - r₁) (u₀ + r₁)`. -/
theorem exists_isLinearCauchyKovalevskayaSolOn {a b d φ ψ : ℝ → ℝ} {u₀ ρ₀ : ℝ}
    (ha : AnalyticAt ℝ a ρ₀) (hb : AnalyticAt ℝ b ρ₀) (hd : AnalyticAt ℝ d ρ₀)
    (hφ : AnalyticAt ℝ φ u₀) (hψ : AnalyticAt ℝ ψ u₀) :
    ∃ (r₁ r₂ : ℝ) (B : ℝ × ℝ → ℝ), 0 < r₁ ∧ 0 < r₂ ∧
      IsLinearCauchyKovalevskayaSolOn a b d B
        (Ioo (u₀ - r₁) (u₀ + r₁) ×ˢ Ioo (ρ₀ - r₂) (ρ₀ + r₂)) ∧
      (∀ u ∈ Ioo (u₀ - r₁) (u₀ + r₁), B (u, ρ₀) = φ u) ∧
      (∀ u ∈ Ioo (u₀ - r₁) (u₀ + r₁), partialSnd B (u, ρ₀) = ψ u) := by
  obtain ⟨aSeq, bSeq, dSeq, φSeq, ψSeq, M, K, R, hM_pos, hK_pos, hR_pos,
    ha_bd, hb_bd, hd_bd, hφ_bd, hψ_bd, ha_val, hb_val, hd_val, hφ_val, hψ_val⟩ :=
    exists_common_powerSeries_five ha hb hd hφ hψ
  let α : ℝ := max R⁻¹ 1
  have hα_pos : 0 < α := zero_lt_one.trans_le (le_max_right _ _)
  let β : ℝ := max (2 * R⁻¹) (max 1 (6 * M * (1 + α ^ 2)))
  have hβ_R : 2 * R⁻¹ ≤ β := le_max_left _ _
  have hβ_pos : 0 < β := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  let c : ℕ → ℕ → ℝ := ckCoeff aSeq bSeq dSeq φSeq ψSeq
  have hc_geom : ∀ j i, |c j i| ≤ K * (2 * α) ^ i * (2 * β) ^ j :=
    abs_ckCoeff_geom_bound hK_pos hα_pos hβ_pos
      (abs_ckCoeff_le hM_pos hK_pos hR_pos ha_bd hb_bd hd_bd hφ_bd hψ_bd
        (le_max_right _ _) (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) hβ_R
        ((le_max_right _ _).trans (le_max_right _ _)))
  let r₁ : ℝ := (16 * α)⁻¹
  let r₂ : ℝ := (16 * β)⁻¹
  have hr₁_pos : 0 < r₁ := inv_pos.mpr (by positivity)
  have hr₂_pos : 0 < r₂ := inv_pos.mpr (by positivity)
  have hr₁_lt_R : r₁ < R := by
    simpa only [r₁, inv_inv] using (inv_lt_inv₀ (by positivity) (inv_pos.mpr hR_pos)).mpr
      (by linarith [inv_pos.mpr hR_pos, le_max_left R⁻¹ 1] : R⁻¹ < 16 * α)
  have hr₂_lt_R : r₂ < R := by
    simpa only [r₂, inv_inv] using (inv_lt_inv₀ (by positivity) (inv_pos.mpr hR_pos)).mpr
      (by linarith [inv_pos.mpr hR_pos] : R⁻¹ < 16 * β)
  have hr₁_2α : r₁ * (2 * α) = 1 / 8 := by dsimp [r₁]; field_simp [hα_pos.ne']; norm_num
  have hr₂_2β : r₂ * (2 * β) = 1 / 8 := by dsimp [r₂]; field_simp [hβ_pos.ne']; norm_num
  let B : ℝ × ℝ → ℝ := fun p ↦ ∑' q : ℕ × ℕ, c q.2 q.1 * (p.1 - u₀) ^ q.1 * (p.2 - ρ₀) ^ q.2
  let G : ℝ → ℕ → ℝ := fun u j ↦ ∑' i : ℕ, c j i * (u - u₀) ^ i
  have hB_summable : ∀ u ∈ Ioo (u₀ - r₁) (u₀ + r₁), ∀ ρ ∈ Ioo (ρ₀ - r₂) (ρ₀ + r₂),
      Summable fun q : ℕ × ℕ ↦ c q.2 q.1 * (u - u₀) ^ q.1 * (ρ - ρ₀) ^ q.2 := fun u hu ρ hρ ↦ by
    have hu_abs : |u - u₀| ≤ r₁ := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hρ_abs : |ρ - ρ₀| ≤ r₂ := abs_le.mpr ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    refine Summable.of_norm_bounded (summable_prod_geometric (C := K)
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num))
      fun q ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
    calc
      |c q.2 q.1| * |u - u₀| ^ q.1 * |ρ - ρ₀| ^ q.2
          ≤ (K * (2 * α) ^ q.1 * (2 * β) ^ q.2) * r₁ ^ q.1 * r₂ ^ q.2 := by
            gcongr; exact hc_geom q.2 q.1
      _ = K * (r₁ ^ q.1 * (2 * α) ^ q.1) * (r₂ ^ q.2 * (2 * β) ^ q.2) := by ring
      _ = K * (1 / 8 : ℝ) ^ q.1 * (1 / 8 : ℝ) ^ q.2 := by
            rw [← mul_pow, ← mul_pow, hr₁_2α, hr₂_2β]
  have hG_bound : ∀ u ∈ Ioo (u₀ - r₁) (u₀ + r₁), ∀ j, |G u j| ≤ (2 * K) * (2 * β) ^ j :=
    fun u hu j ↦ by
      have := abs_tsum_powerSeries_le (C := K * (2 * β) ^ j) (A := 2 * α) (t := u - u₀)
        (by positivity) (by positivity) (fun i ↦ by rw [mul_right_comm]; exact hc_geom j i)
        (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩) hr₁_2α
      linarith
  have hG1_bound : ∀ u ∈ Ioo (u₀ - r₁) (u₀ + r₁), ∀ j,
      |((j + 1 : ℕ) : ℝ) * G u (j + 1)| ≤ (4 * K * β) * (4 * β) ^ j := fun u hu j ↦ by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hG_bound u hu (j + 1)) (Nat.cast_nonneg _)).trans
      (pow_two_shift_mul_le hK_pos.le hβ_pos.le j)
  have hB_eq_G : ∀ u ∈ Ioo (u₀ - r₁) (u₀ + r₁), ∀ ρ ∈ Ioo (ρ₀ - r₂) (ρ₀ + r₂),
      B (u, ρ) = ∑' j : ℕ, G u j * (ρ - ρ₀) ^ j := fun u hu ρ hρ ↦ by
    have hs := hB_summable u hu ρ hρ
    change (∑' q : ℕ × ℕ, c q.2 q.1 * (u - u₀) ^ q.1 * (ρ - ρ₀) ^ q.2) = _
    rw [tsum_prod_eq_fst hs, tsum_comm_of_summable hs]
    exact tsum_congr fun _ ↦ by dsimp [G]; rw [tsum_mul_right]
  have hB_eq_H : ∀ u ∈ Ioo (u₀ - r₁) (u₀ + r₁), ∀ ρ ∈ Ioo (ρ₀ - r₂) (ρ₀ + r₂),
      B (u, ρ) = ∑' i : ℕ, (∑' j : ℕ, c j i * (ρ - ρ₀) ^ j) * (u - u₀) ^ i := fun u hu ρ hρ ↦ by
    change (∑' q : ℕ × ℕ, c q.2 q.1 * (u - u₀) ^ q.1 * (ρ - ρ₀) ^ q.2) = _
    rw [tsum_prod_eq_fst (hB_summable u hu ρ hρ)]
    exact tsum_congr fun _ ↦ by rw [← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring
  have hpartialSnd_eq : ∀ u ∈ Ioo (u₀ - r₁) (u₀ + r₁), ∀ ρ ∈ Ioo (ρ₀ - r₂) (ρ₀ + r₂),
      partialSnd B (u, ρ) = ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * G u (j + 1) * (ρ - ρ₀) ^ j :=
    fun u hu ρ hρ ↦ deriv_eq_powerSeries_of_eqOn (by positivity) (by positivity) hr₂_pos
      (hG_bound u hu) (by linarith [hr₂_2β]) hρ (fun y hy ↦ hB_eq_G u hu y hy)
  have hpartialSnd2_eq : ∀ u ∈ Ioo (u₀ - r₁) (u₀ + r₁), ∀ ρ ∈ Ioo (ρ₀ - r₂) (ρ₀ + r₂),
      partialSnd (partialSnd B) (u, ρ) =
        ∑' j : ℕ, ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ) * G u (j + 2) * (ρ - ρ₀) ^ j :=
    fun u hu ρ hρ ↦ by
      rw [partialSnd_def, deriv_eq_powerSeries_of_eqOn (by positivity) (by positivity) hr₂_pos
        (hG1_bound u hu) (by linarith [hr₂_2β]) hρ (fun y hy ↦ hpartialSnd_eq u hu y hy)]
      exact tsum_congr fun _ ↦ by push_cast; ring
  refine ⟨r₁, r₂, B, hr₁_pos, hr₂_pos, ?_, ?_, ?_⟩
  · refine ⟨analyticOnNhd_bivariate_tsum hα_pos hβ_pos
      ((inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith))
      ((inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)) hc_geom, ?_⟩
    rintro ⟨u, ρ⟩ ⟨hu, hρ⟩
    have hu_abs : |u - u₀| < r₁ := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hρ_abs : |ρ - ρ₀| < r₂ := abs_lt.mpr ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    have hr₂_Rinv : r₂ * R⁻¹ < 1 := by
      have : r₂ * (β / 2) = 1 / 32 := by dsimp [r₂]; field_simp [hβ_pos.ne']; norm_num
      linarith [mul_le_mul_of_nonneg_left (by linarith : R⁻¹ ≤ β / 2) hr₂_pos.le]
    have hsa := summable_powerSeries_norm hM_pos.le (inv_pos.mpr hR_pos) ha_bd hr₂_Rinv hρ_abs
    have hsb := summable_powerSeries_norm hM_pos.le (inv_pos.mpr hR_pos) hb_bd hr₂_Rinv hρ_abs
    have hsd := summable_powerSeries_norm hM_pos.le (inv_pos.mpr hR_pos) hd_bd hr₂_Rinv hρ_abs
    have hsB := summable_powerSeries_norm (by positivity) (by positivity) (hG_bound u hu)
      (by linarith [hr₂_2β]) hρ_abs
    have hsSnd := summable_powerSeries_norm (by positivity) (by positivity) (hG1_bound u hu)
      (by linarith [hr₂_2β]) hρ_abs
    have hsFst2 := summable_powerSeries_norm (by positivity) (by positivity)
      (ck_G2_bound hK_pos hα_pos hβ_pos hr₁_2α hc_geom hu_abs.le) (by linarith [hr₂_2β]) hρ_abs
    rw [hpartialSnd2_eq u hu ρ hρ, ha_val ρ (hρ_abs.trans hr₂_lt_R), hpartialSnd_eq u hu ρ hρ,
      hb_val ρ (hρ_abs.trans hr₂_lt_R),
      ck_bivariate_second_fst_eq hK_pos hα_pos hβ_pos hr₁_pos hr₁_2α hr₂_2β hc_geom hu hρ
        (fun x hx ↦ hB_eq_H x hx ρ hρ),
      hd_val ρ (hρ_abs.trans hr₂_lt_R), hB_eq_G u hu ρ hρ,
      tsum_mul_tsum_powerSeries hsa hsSnd, tsum_mul_tsum_powerSeries hsb hsFst2,
      tsum_mul_tsum_powerSeries hsd hsB,
      ← (summable_cauchyProd_powerSeries hsa hsSnd).tsum_add
        (summable_cauchyProd_powerSeries hsb hsFst2),
      ← ((summable_cauchyProd_powerSeries hsa hsSnd).add
        (summable_cauchyProd_powerSeries hsb hsFst2)).tsum_add
        (summable_cauchyProd_powerSeries hsd hsB)]
    exact tsum_congr fun j ↦ by
      rw [ck_pde_coeff_eq hK_pos hα_pos hβ_pos hr₁_2α hc_geom hu_abs j]; ring
  · intro u hu
    rw [hB_eq_G u hu ρ₀ ⟨by linarith, by linarith⟩,
      tsum_eq_single 0 (fun j hj ↦ by simp [zero_pow hj]), sub_self, pow_zero, mul_one,
      hφ_val u ((abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩).trans hr₁_lt_R)]
    dsimp [G, c]; exact tsum_congr fun i ↦ by rw [ckCoeff_zero]
  · intro u hu
    rw [hpartialSnd_eq u hu ρ₀ ⟨by linarith, by linarith⟩,
      tsum_eq_single 0 (fun j hj ↦ by simp [zero_pow hj]), Nat.zero_add, Nat.cast_one, one_mul,
      sub_self, pow_zero, mul_one,
      hψ_val u ((abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩).trans hr₁_lt_R)]
    dsimp [G, c]; exact tsum_congr fun i ↦ by rw [ckCoeff_one]

end MajorantProof

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- **Positive nontrivial witness for `IsLinearCauchyKovalevskayaSolOn`**: the nonzero quadratic
polynomial `B(u, ρ) = u^2 + ρ^2` solves `∂_ρ² B = ∂_u² B` on `Set.univ`. -/
theorem isLinearCauchyKovalevskayaSolOn_sq_add_sq :
    IsLinearCauchyKovalevskayaSolOn (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) univ := by
  refine ⟨(((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd univ).pow 2).add
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd univ).pow 2), fun p _ ↦ ?_⟩
  have hfst : partialFst (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) = fun q ↦ 2 * q.1 := by
    ext q; rw [partialFst_def]
    exact (by simpa using (hasDerivAt_pow 2 q.1).fun_add (hasDerivAt_const q.1 (q.2 ^ 2)) :
      HasDerivAt (fun x : ℝ ↦ x ^ 2 + q.2 ^ 2) (2 * q.1) q.1).deriv
  have hsnd : partialSnd (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) = fun q ↦ 2 * q.2 := by
    ext q; rw [partialSnd_def]
    exact (by simpa using (hasDerivAt_const q.2 (q.1 ^ 2)).fun_add (hasDerivAt_pow 2 q.2) :
      HasDerivAt (fun y : ℝ ↦ q.1 ^ 2 + y ^ 2) (2 * q.2) q.2).deriv
  rw [hfst, hsnd, show partialFst (fun q : ℝ × ℝ ↦ 2 * q.1) p = 2 by rw [partialFst_def]; simp,
    show partialSnd (fun q : ℝ × ℝ ↦ 2 * q.2) p = 2 by rw [partialSnd_def]; simp]; ring

/-- **Negative witness for `IsLinearCauchyKovalevskayaSolOn`**: the function `B(u, ρ) = ρ^2` fails
`∂_ρ² B = ∂_u² B` on `Set.univ` since `∂_ρ² B = 2 ≠ 0 = ∂_u² B`. -/
theorem not_isLinearCauchyKovalevskayaSolOn_snd_sq :
    ¬ IsLinearCauchyKovalevskayaSolOn (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun p : ℝ × ℝ ↦ p.2 ^ 2) univ := by
  intro h
  have hp := h.2 (0, 0) trivial
  rw [show partialFst (fun q : ℝ × ℝ ↦ q.2 ^ 2) = fun _ ↦ 0 from
      funext fun q ↦ partialFst_comp_snd (fun y ↦ y ^ 2) q,
    show partialSnd (fun q : ℝ × ℝ ↦ q.2 ^ 2) = fun q ↦ 2 * q.2 by
      ext q; rw [partialSnd_def]; simp, partialFst_const,
    show partialSnd (fun q : ℝ × ℝ ↦ 2 * q.2) (0, 0) = 2 by rw [partialSnd_def]; simp] at hp
  norm_num at hp

/-- Combined non-vacuity and non-tautology witness for `IsLinearCauchyKovalevskayaSolOn`: there
exist a nonzero solution `B₁` and a non-solution `B₂` on `Set.univ`. -/
theorem exists_isLinearCauchyKovalevskayaSolOn_and_not :
    ∃ (a b d : ℝ → ℝ) (B₁ B₂ : ℝ × ℝ → ℝ), B₁ ≠ 0 ∧
      IsLinearCauchyKovalevskayaSolOn a b d B₁ univ ∧
      ¬ IsLinearCauchyKovalevskayaSolOn a b d B₂ univ := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun p ↦ p.1 ^ 2 + p.2 ^ 2, fun p ↦ p.2 ^ 2, ?_,
    isLinearCauchyKovalevskayaSolOn_sq_add_sq, not_isLinearCauchyKovalevskayaSolOn_snd_sq⟩
  intro h0; have h1 := congr_fun h0 (1, 0); norm_num at h1

end Witnesses

end TauCeti.PDE
