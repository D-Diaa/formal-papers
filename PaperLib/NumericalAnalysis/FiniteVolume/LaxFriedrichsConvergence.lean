/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteVolume.GridReconstruction
public import PaperLib.NumericalAnalysis.FiniteVolume.MonotoneConvergence

/-!
# Uniqueness of Subsequential Limits for the 1D Global Lax–Friedrichs Scheme

Combines Crandall–Majda monotone finite-volume convergence
(`NumericalAnalysis.FiniteVolume.tendsto_isKruzkovEntropySolution1D_of_monotoneFV`) with Kružkov's
$L^1$ uniqueness theorem (`TauCeti.PDE.kruzkov1D_uniqueness_ae`) to deduce almost-everywhere
uniqueness at every $t \ge 0$ of subsequential limits of the bounded-TV global Lax–Friedrichs scheme
under subcharacteristic and CFL conditions. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `NumericalAnalysis.FiniteVolume.isKruzkovEntropySolution1D_laxFriedrichs_subseq`:
  any subsequential a.e. limit of the bounded-TV global Lax–Friedrichs scheme is a 1D Kružkov
  entropy solution.
- `NumericalAnalysis.FiniteVolume.tendsto_isKruzkovEntropySolution1D_laxFriedrichs_ae_unique`:
  any two subsequential a.e. limits of the bounded-TV global Lax–Friedrichs scheme agree a.e. at
  every $t \ge 0$.

## References

- P. D. Lax, *Weak solutions of nonlinear hyperbolic equations and their numerical computation*,
  Comm. Pure Appl. Math. **7** (1954), 159–193.
- S. N. Kružkov, *First order quasilinear equations in several independent variables*,
  Math. USSR-Sb. **10** (1970), no. 2, 217–243.
- M. G. Crandall and A. Majda, *Monotone difference approximations for scalar conservation laws*,
  Math. Comp. **34** (1980), no. 149, 1–21.
- R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge Texts in Applied
  Mathematics, Cambridge University Press, 2002.

## Tags

finite volume, Lax-Friedrichs scheme, conservation laws, Kruzkov entropy solution, uniqueness
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace NumericalAnalysis.FiniteVolume

private lemma abs_laxFriedrichsFlux_sub_le {f : ℝ → ℝ} {lam M_u : ℝ} (hlam : 0 ≤ lam)
    (hlip : ∀ x y, x ∈ Set.Icc (-M_u) M_u → y ∈ Set.Icc (-M_u) M_u →
      |f x - f y| ≤ lam * |x - y|)
    {x₁ y₁ x₂ y₂ : ℝ} (hx₁ : |x₁| ≤ M_u) (hy₁ : |y₁| ≤ M_u)
    (hx₂ : |x₂| ≤ M_u) (hy₂ : |y₂| ≤ M_u) :
    |laxFriedrichsFlux f lam x₁ y₁ - laxFriedrichsFlux f lam x₂ y₂| ≤
      lam * (|x₁ - x₂| + |y₁ - y₂|) := by
  have hrew : laxFriedrichsFlux f lam x₁ y₁ - laxFriedrichsFlux f lam x₂ y₂ =
      ((f x₁ - f x₂) + lam * (x₁ - x₂)) / 2 +
        ((f y₁ - f y₂) - lam * (y₁ - y₂)) / 2 := by
    simp only [laxFriedrichsFlux_def]
    ring
  rw [hrew]
  have h1 := hlip x₁ x₂ (abs_le.mp hx₁) (abs_le.mp hx₂)
  have h2 := hlip y₁ y₂ (abs_le.mp hy₁) (abs_le.mp hy₂)
  calc |((f x₁ - f x₂) + lam * (x₁ - x₂)) / 2 + ((f y₁ - f y₂) - lam * (y₁ - y₂)) / 2|
      ≤ |((f x₁ - f x₂) + lam * (x₁ - x₂)) / 2| +
          |((f y₁ - f y₂) - lam * (y₁ - y₂)) / 2| := abs_add_le _ _
    _ ≤ (|f x₁ - f x₂| + lam * |x₁ - x₂|) / 2 +
          (|f y₁ - f y₂| + lam * |y₁ - y₂|) / 2 := by
        rw [abs_div, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        refine add_le_add (div_le_div_of_nonneg_right ?_ zero_le_two)
          (div_le_div_of_nonneg_right ?_ zero_le_two)
        · calc |(f x₁ - f x₂) + lam * (x₁ - x₂)|
              ≤ |f x₁ - f x₂| + |lam * (x₁ - x₂)| := abs_add_le _ _
            _ = |f x₁ - f x₂| + lam * |x₁ - x₂| := by rw [abs_mul, abs_of_nonneg hlam]
        · calc |(f y₁ - f y₂) - lam * (y₁ - y₂)|
              ≤ |f y₁ - f y₂| + |lam * (y₁ - y₂)| := abs_sub _ _
            _ = |f y₁ - f y₂| + lam * |y₁ - y₂| := by rw [abs_mul, abs_of_nonneg hlam]
    _ ≤ (lam * |x₁ - x₂| + lam * |x₁ - x₂|) / 2 +
          (lam * |y₁ - y₂| + lam * |y₁ - y₂|) / 2 := by linarith
    _ = lam * (|x₁ - x₂| + |y₁ - y₂|) := by ring

/-- **Subsequential Convergence of the Global Lax–Friedrichs Scheme**:
For any continuous flux $f$ satisfying $|f(x) - f(y)| \le \lambda |x - y|$ on $[-M_u, M_u]$, any
subsequential a.e. limit $u_{\mathrm{lim}} \in L^\infty((0, \infty) \times \mathbb{R}) \cap
C([0, \infty); L^1_{\mathrm{loc}}(\mathbb{R}))$ of the bounded-TV global Lax–Friedrichs scheme
under the CFL condition $\lambda \Delta t_m \le \Delta x_m$ with initial trace $u_0$ is a 1D
Kružkov entropy solution. -/
theorem isKruzkovEntropySolution1D_laxFriedrichs_subseq
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    {lam M_u M_TV : ℝ} (hlam : 0 ≤ lam) (hMTV : 0 ≤ M_TV)
    (hlip : ∀ x y, x ∈ Set.Icc (-M_u) M_u → y ∈ Set.Icc (-M_u) M_u →
      |f x - f y| ≤ lam * |x - y|)
    {dt dx : ℕ → ℝ} (hdt_pos : ∀ m, 0 < dt m) (hdx_pos : ∀ m, 0 < dx m)
    (hcfl : ∀ m, lam * dt m ≤ dx m)
    (hdt_lim : Tendsto dt atTop (𝓝 0)) (hdx_lim : Tendsto dx atTop (𝓝 0))
    {u : ℕ → ℕ → ℤ → ℝ}
    (hupd : ∀ m n j, u m (n + 1) j =
      conservativeUpdate (dt m) (dx m) (u m n)
        (fun i ↦ laxFriedrichsFlux f lam (u m n i) (u m n (i + 1))) j)
    (hu_bdd : ∀ m n j, |u m n j| ≤ M_u)
    (hu_tv : ∀ m n, HasBoundedDiscreteTV (u m n) ∧ discreteTotalVariation (u m n) ≤ M_TV)
    {u₀ : ℝ → ℝ}
    (hu₀_tendsto : ∀ᵐ x, Tendsto (fun m ↦ fvSpaceApprox (dx m) (u m 0) x) atTop (𝓝 (u₀ x)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {u_lim : ℝ → ℝ → ℝ}
    (hu_memLp : MemLp (Function.uncurry u_lim) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)))
    (hu_loc : ∀ t ≥ 0, LocallyIntegrable (u_lim t) volume)
    (hu_init : u_lim 0 =ᵐ[volume] u₀)
    (hu_cont : ∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
      Tendsto (fun t ↦ eLpNorm (fun x ↦ u_lim t x - u_lim t₀ x) 1 (volume.restrict K))
        (𝓝[Ici 0] t₀) (𝓝 0))
    (hu_lim : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi 0)).prod volume,
      Tendsto (fun k ↦ fvTimeSpaceApprox (dt (φ k)) (dx (φ k)) (u (φ k)) p.1 p.2) atTop
        (𝓝 (u_lim p.1 p.2))) :
    TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ u_lim :=
  tendsto_isKruzkovEntropySolution1D_of_monotoneFV hf_cont
    (fun k ↦ hdt_pos (φ k)) (fun k ↦ hdx_pos (φ k))
    (hdt_lim.comp hφ.tendsto_atTop) (hdx_lim.comp hφ.tendsto_atTop)
    hMTV hlam
    (fun k n j ↦ hupd (φ k) n j) (fun k n j ↦ hu_bdd (φ k) n j)
    (fun k n ↦ hu_tv (φ k) n)
    (fun _ x _ ↦ laxFriedrichsFlux_self f lam x)
    (fun _ _ _ _ _ ↦ abs_laxFriedrichsFlux_sub_le hlam hlip)
    (fun k ↦ laxFriedrichs_isMonotoneThreePointOn (hdt_pos (φ k)).le (hdx_pos (φ k))
      (hcfl (φ k)) hlip)
    hu_memLp hu_loc hu_init hu_cont
    (by filter_upwards [hu₀_tendsto] with x hx; exact hx.comp hφ.tendsto_atTop)
    hu_lim

/-- **Uniqueness of Subsequential Limits for the Global Lax–Friedrichs Scheme**:
For any $C^1$ flux $f$ satisfying $|f(x) - f(y)| \le \lambda |x - y|$ on $[-M_u, M_u]$, any two
subsequential a.e. limits $u_1, u_2 \in L^\infty((0, \infty) \times \mathbb{R}) \cap
C([0, \infty); L^1_{\mathrm{loc}}(\mathbb{R}))$ of the bounded-TV global Lax–Friedrichs scheme
under the CFL condition $\lambda \Delta t_m \le \Delta x_m$ with initial trace $u_0 \in
L^\infty(\mathbb{R})$ are 1D Kružkov entropy solutions and hence satisfy $u_1(t, \cdot) =
u_2(t, \cdot)$ a.e. for every $t \ge 0$. -/
theorem tendsto_isKruzkovEntropySolution1D_laxFriedrichs_ae_unique
    {f : ℝ → ℝ} (hf_c1 : ContDiff ℝ 1 f)
    {lam M_u M_TV : ℝ} (hlam : 0 ≤ lam) (hMTV : 0 ≤ M_TV)
    (hlip : ∀ x y, x ∈ Set.Icc (-M_u) M_u → y ∈ Set.Icc (-M_u) M_u →
      |f x - f y| ≤ lam * |x - y|)
    {dt dx : ℕ → ℝ} (hdt_pos : ∀ m, 0 < dt m) (hdx_pos : ∀ m, 0 < dx m)
    (hcfl : ∀ m, lam * dt m ≤ dx m)
    (hdt_lim : Tendsto dt atTop (𝓝 0)) (hdx_lim : Tendsto dx atTop (𝓝 0))
    {u : ℕ → ℕ → ℤ → ℝ}
    (hupd : ∀ m n j, u m (n + 1) j =
      conservativeUpdate (dt m) (dx m) (u m n)
        (fun i ↦ laxFriedrichsFlux f lam (u m n i) (u m n (i + 1))) j)
    (hu_bdd : ∀ m n j, |u m n j| ≤ M_u)
    (hu_tv : ∀ m n, HasBoundedDiscreteTV (u m n) ∧ discreteTotalVariation (u m n) ≤ M_TV)
    {u₀ : ℝ → ℝ} (hu₀_memLp : MemLp u₀ ∞ volume)
    (hu₀_tendsto : ∀ᵐ x, Tendsto (fun m ↦ fvSpaceApprox (dx m) (u m 0) x) atTop (𝓝 (u₀ x)))
    {φ₁ φ₂ : ℕ → ℕ} (hφ₁ : StrictMono φ₁) (hφ₂ : StrictMono φ₂)
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁_memLp : MemLp (Function.uncurry u₁) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)))
    (hu₁_loc : ∀ t ≥ 0, LocallyIntegrable (u₁ t) volume)
    (hu₁_init : u₁ 0 =ᵐ[volume] u₀)
    (hu₁_cont : ∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
      Tendsto (fun t ↦ eLpNorm (fun x ↦ u₁ t x - u₁ t₀ x) 1 (volume.restrict K))
        (𝓝[Ici 0] t₀) (𝓝 0))
    (hu₁_lim : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi 0)).prod volume,
      Tendsto (fun k ↦ fvTimeSpaceApprox (dt (φ₁ k)) (dx (φ₁ k)) (u (φ₁ k)) p.1 p.2) atTop
        (𝓝 (u₁ p.1 p.2)))
    (hu₂_memLp : MemLp (Function.uncurry u₂) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)))
    (hu₂_loc : ∀ t ≥ 0, LocallyIntegrable (u₂ t) volume)
    (hu₂_init : u₂ 0 =ᵐ[volume] u₀)
    (hu₂_cont : ∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
      Tendsto (fun t ↦ eLpNorm (fun x ↦ u₂ t x - u₂ t₀ x) 1 (volume.restrict K))
        (𝓝[Ici 0] t₀) (𝓝 0))
    (hu₂_lim : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi 0)).prod volume,
      Tendsto (fun k ↦ fvTimeSpaceApprox (dt (φ₂ k)) (dx (φ₂ k)) (u (φ₂ k)) p.1 p.2) atTop
        (𝓝 (u₂ p.1 p.2))) :
    ∀ t ≥ 0, u₁ t =ᵐ[volume] u₂ t := by
  have hsol₁ := isKruzkovEntropySolution1D_laxFriedrichs_subseq hf_c1.continuous hlam hMTV hlip
    hdt_pos hdx_pos hcfl hdt_lim hdx_lim hupd hu_bdd hu_tv hu₀_tendsto hφ₁
    hu₁_memLp hu₁_loc hu₁_init hu₁_cont hu₁_lim
  have hsol₂ := isKruzkovEntropySolution1D_laxFriedrichs_subseq hf_c1.continuous hlam hMTV hlip
    hdt_pos hdx_pos hcfl hdt_lim hdx_lim hupd hu_bdd hu_tv hu₀_tendsto hφ₂
    hu₂_memLp hu₂_loc hu₂_init hu₂_cont hu₂_lim
  exact fun _ ht ↦ TauCeti.PDE.kruzkov1D_uniqueness_ae hf_c1 hu₀_memLp hsol₂ hsol₁ ht

end NumericalAnalysis.FiniteVolume
