module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.NumberTheory.PadicFourier.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Support

/-!
# Schwartz--Bruhat Test Functions, LF Inductive Limit, Lizorkin Spaces, and $p$-adic Distributions

Topological and distributional foundations of $p$-adic Fourier analysis on
$\mathbb{Q}_p^n = (\mathrm{Fin}\,n \to \mathbb{Q}_p)$ over
`PaperLib.NumberTheory.PadicFourier.Basic`:

1. **Sphere character integrals, Young's inequality, and inverse Fourier transform**: three-case
   character integral over `padicSphere p n γ`, $L^1$ convolution and Young's inequality for
   `padicConv p n`, `padicInvFourier p n`, and $L^1$ continuity of `padicFourier p n`.
2. **Schwartz--Bruhat space `BruhatTestFunction p n` and finite-dimensional levels**: bundled
   $C_c^\infty(\mathbb{Q}_p^n)$ test functions, fixed-level submodules `bruhatLevelSubmodule`,
   coset indicator decomposition, finite-dimensionality, and sup-norm Banach structure.
3. **Canonical LF inductive limit topology and automatic continuity**: locally convex Hausdorff LF
   topology on `BruhatTestFunction p n`, level inclusion continuity, and
   `BruhatTestFunction.continuous_of_linear`.
4. **Lizorkin subspaces, projections, and direct sums**: zero-integral `lizorkinSubmodule p n`
   ($\Phi(\mathbb{Q}_p^n)$) and origin-vanishing `puncturedSubmodule p n` ($\Psi(\mathbb{Q}_p^n)$),
   projections via $\chi_0 = \mathbf{1}_{B_p^n(0)}$, direct sums, and automatic continuity.
5. **Distributions, distributional Fourier isomorphisms, and annihilator of $\Phi$**: strong duals
   `BruhatDistribution p n`, `LizorkinDistribution p n`, `PuncturedDistribution p n`, regular
   distributions, Fourier homeomorphisms, $\mathcal{F}\Lambda_f = \Lambda_{\mathcal{F}f}$, and
   annihilator characterization of $\Phi(\mathbb{Q}_p^n)$.

## Main declarations

* `PadicAnalysis.integral_padicSphere_padicCanonicalAddChar`: exact three-case sphere character
  integral.
* `PadicAnalysis.padicConv_integrable`, `PadicAnalysis.integral_norm_padicConv_le`: $L^1$
  convolution and Young.
* `PadicAnalysis.padicInvFourier`, `PadicAnalysis.padicInvFourier_eq_integral`,
  `PadicAnalysis.padicInvFourier_padicFourier`, `PadicAnalysis.padicFourier_padicInvFourier`:
  inverse Fourier.
* `PadicAnalysis.BruhatTestFunction`, `PadicAnalysis.bruhatLevelSubmodule`,
  `PadicAnalysis.exists_coset_representatives_padicBall`,
  `PadicAnalysis.bruhatLevelSubmodule_coset_decomp`:
  Schwartz--Bruhat space, level submodules, and coset decomposition.
* `PadicAnalysis.withSeminorms_bruhatLFSeminorms`,
  `PadicAnalysis.BruhatTestFunction.continuous_of_linear`:
  LF topology and automatic continuity.
* `PadicAnalysis.lizorkinSubmodule`, `PadicAnalysis.LizorkinTestFunction`,
  `PadicAnalysis.puncturedSubmodule`,
  `PadicAnalysis.PuncturedTestFunction`, `PadicAnalysis.bruhatToLizorkinProj`,
  `PadicAnalysis.bruhatToPuncturedProj`,
  `PadicAnalysis.bruhatLizorkinDirectSumCLE`, `PadicAnalysis.bruhatPuncturedDirectSumCLE`,
  `PadicAnalysis.LizorkinTestFunction.continuous_of_linear`,
  `PadicAnalysis.PuncturedTestFunction.continuous_of_linear`: Lizorkin/punctured spaces and
  continuity.
* `PadicAnalysis.BruhatDistribution`, `PadicAnalysis.LizorkinDistribution`,
  `PadicAnalysis.PuncturedDistribution`,
  `PadicAnalysis.regularBruhatDistrib`, `PadicAnalysis.regularLizorkinDistrib`,
  `PadicAnalysis.regularPuncturedDistrib`, `PadicAnalysis.bruhatFourierCLE`,
  `PadicAnalysis.lizorkinFourierCLE`,
  `PadicAnalysis.bruhatDistribFourier`, `PadicAnalysis.puncturedToLizorkinDistribFourier`,
  `PadicAnalysis.lizorkinToPuncturedDistribInvFourier`,
  `PadicAnalysis.bruhatDistribFourier_regular`,
  `PadicAnalysis.bruhatDistrib_eq_zero_on_lizorkin_iff`,
  `PadicAnalysis.eq_const_of_integral_mul_zero_on_lizorkin`: distributions and annihilator of
  $\Phi$.
-/

@[expose] public section

open Bornology Filter MeasureTheory Measure Set TauCeti Topology
open scoped ComplexOrder ENNReal NNReal Pointwise

namespace PadicAnalysis

/-! ### Sphere Character Integrals, Young's Inequality, and Inverse Fourier Transform -/

section SphereConvolutionAndInverse

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (n : ℕ)

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma continuous_padicDot_left (x : Fin n → ℚ_[p]) :
    Continuous (fun y ↦ padicDot x y) := by simp_rw [padicDot_def]; fun_prop

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma continuous_padicDot_right (y : Fin n → ℚ_[p]) :
    Continuous (fun x ↦ padicDot x y) := by simp_rw [padicDot_def]; fun_prop
/-- Additive character integral over `padicBall p n γ`. -/
theorem integral_padicBall_padicCanonicalAddChar (γ : ℤ) (ξ : Fin n → ℚ_[p]) :
    ∫ x in padicBall p n γ, padicCanonicalAddChar p (padicDot x ξ) ∂(padicAddHaar p n) =
      ((p : ℝ) ^ ((n : ℤ) * γ) : ℂ) *
        (padicBall p n (-γ)).indicator (fun _ ↦ (1 : ℂ)) ξ := by
  have h := padicFourier_indicator_padicBall p n γ ξ
  rw [padicFourier_def] at h
  have hind : (fun x : Fin n → ℚ_[p] ↦
      (padicBall p n γ).indicator (fun _ ↦ (1 : ℂ)) x *
        padicCanonicalAddChar p (padicDot x ξ)) =
      (padicBall p n γ).indicator (fun x ↦ padicCanonicalAddChar p (padicDot x ξ)) := by
    ext x; by_cases hx : x ∈ padicBall p n γ <;> simp [hx]
  rwa [hind, integral_indicator (measurableSet_padicBall p n γ)] at h
/-- Exact three-case formula for the additive character integral over `padicSphere p n γ` for
$n \ge 1$ and $\gamma \in \mathbb{Z}$. -/
theorem integral_padicSphere_padicCanonicalAddChar (hn : 1 ≤ n) (γ : ℤ) (ξ : Fin n → ℚ_[p]) :
    ∫ x in padicSphere p n γ, padicCanonicalAddChar p (padicDot x ξ) ∂(padicAddHaar p n) =
      if ‖ξ‖ ≤ (p : ℝ) ^ (-γ) then
        (((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ ((n : ℤ) * γ) : ℝ) : ℂ)
      else if ‖ξ‖ = (p : ℝ) ^ (1 - γ) then
        (-((p : ℝ) ^ ((n : ℤ) * (γ - 1)) : ℝ) : ℂ)
      else 0 := by
  have hψ_cont : Continuous (padicCanonicalAddChar p) :=
    (isSmoothUnitaryAddChar_iff.mp (isSmoothUnitaryAddChar_padicCanonicalAddChar p)).1
  have hint : IntegrableOn (fun x : Fin n → ℚ_[p] ↦ padicCanonicalAddChar p (padicDot x ξ))
      (padicBall p n γ) (padicAddHaar p n) :=
    (hψ_cont.comp (continuous_padicDot_right p n ξ)).continuousOn.integrableOn_compact
      (isCompact_padicBall p n γ)
  rw [padicSphere_eq_sdiff p n hn γ, setIntegral_sdiff (measurableSet_padicBall p n (γ - 1)) hint
      (padicBall_monotone p n (by omega)),
    integral_padicBall_padicCanonicalAddChar, integral_padicBall_padicCanonicalAddChar]
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  split_ifs with h1 h2
  · rw [Set.indicator_of_mem ((mem_padicBall_iff p n).mpr h1),
      Set.indicator_of_mem (padicBall_monotone p n (by omega) ((mem_padicBall_iff p n).mpr h1)),
      mul_one, mul_one]
    have hsplit : (p : ℝ) ^ ((n : ℤ) * (γ - 1)) =
        (p : ℝ) ^ (-(n : ℤ)) * (p : ℝ) ^ ((n : ℤ) * γ) := by
      rw [show (n : ℤ) * (γ - 1) = -(n : ℤ) + (n : ℤ) * γ by ring, zpow_add₀ hp_pos.ne']
    exact_mod_cast (by rw [hsplit]; ring :
      (p : ℝ) ^ ((n : ℤ) * γ) - (p : ℝ) ^ ((n : ℤ) * (γ - 1)) =
        (1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ ((n : ℤ) * γ))
  · have h1_not : ξ ∉ padicBall p n (-γ) := fun hm ↦ h1 ((mem_padicBall_iff p n).mp hm)
    have h2' : ξ ∈ padicBall p n (-(γ - 1)) := by
      rw [mem_padicBall_iff, show -(γ - 1) = 1 - γ by ring]; exact h2.le
    rw [Set.indicator_of_notMem h1_not, Set.indicator_of_mem h2', mul_zero, mul_one, zero_sub]
    norm_cast
  · obtain ⟨k, hk⟩ := norm_eq_zpow_of_ne_zero p n hn (x := ξ)
      (fun h0 ↦ h1 (by rw [h0, norm_zero]; exact zpow_nonneg hp_pos.le _))
    have hmono := zpow_right_strictMono₀ hp1
    have hk_gt : -γ < k := hmono.lt_iff_lt.mp (lt_of_not_ge (hk ▸ h1))
    have hk_ne : k ≠ 1 - γ := fun heq ↦ h2 (hk.trans (congrArg ((p : ℝ) ^ ·) heq))
    have h1_not : ξ ∉ padicBall p n (-γ) := fun hm ↦ h1 ((mem_padicBall_iff p n).mp hm)
    have h2_not : ξ ∉ padicBall p n (-(γ - 1)) := by
      rw [mem_padicBall_iff, hk, not_le]; exact hmono (by omega)
    rw [Set.indicator_of_notMem h1_not, Set.indicator_of_notMem h2_not,
      mul_zero, mul_zero, sub_zero]
/-- Sphere character integral in the low-frequency regime $\|\xi\| \le p^{-\gamma}$. -/
theorem integral_padicSphere_padicCanonicalAddChar_of_le (hn : 1 ≤ n) (γ : ℤ)
    {ξ : Fin n → ℚ_[p]} (hξ : ‖ξ‖ ≤ (p : ℝ) ^ (-γ)) :
    ∫ x in padicSphere p n γ, padicCanonicalAddChar p (padicDot x ξ) ∂(padicAddHaar p n) =
      (((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ ((n : ℤ) * γ) : ℝ) : ℂ) := by
  rw [integral_padicSphere_padicCanonicalAddChar p n hn γ ξ]; split_ifs; rfl
/-- Sphere character integral in the critical-shell regime $\|\xi\| = p^{1 - \gamma}$. -/
theorem integral_padicSphere_padicCanonicalAddChar_of_eq (hn : 1 ≤ n) (γ : ℤ)
    {ξ : Fin n → ℚ_[p]} (hξ : ‖ξ‖ = (p : ℝ) ^ (1 - γ)) :
    ∫ x in padicSphere p n γ, padicCanonicalAddChar p (padicDot x ξ) ∂(padicAddHaar p n) =
      (-((p : ℝ) ^ ((n : ℤ) * (γ - 1)) : ℝ) : ℂ) := by
  have hnot : ¬ (‖ξ‖ ≤ (p : ℝ) ^ (-γ)) := by
    rw [hξ, not_le]
    exact (zpow_right_strictMono₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)) (by omega)
  rw [integral_padicSphere_padicCanonicalAddChar p n hn γ ξ]; split_ifs; rfl
/-- Sphere character integral in the high-frequency regime $\|\xi\| \ge p^{2 - \gamma}$. -/
theorem integral_padicSphere_padicCanonicalAddChar_of_ge (hn : 1 ≤ n) (γ : ℤ)
    {ξ : Fin n → ℚ_[p]} (hξ : (p : ℝ) ^ (2 - γ) ≤ ‖ξ‖) :
    ∫ x in padicSphere p n γ, padicCanonicalAddChar p (padicDot x ξ) ∂(padicAddHaar p n) = 0 := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hmono := zpow_right_strictMono₀ hp1
  have hnot1 : ¬ (‖ξ‖ ≤ (p : ℝ) ^ (-γ)) :=
    not_le_of_gt ((hmono (by omega : -γ < 2 - γ)).trans_le hξ)
  have hnot2 : ¬ (‖ξ‖ = (p : ℝ) ^ (1 - γ)) :=
    ne_of_gt ((hmono (by omega : 1 - γ < 2 - γ)).trans_le hξ)
  rw [integral_padicSphere_padicCanonicalAddChar p n hn γ ξ]; split_ifs; rfl
/-- Identification of `PadicAnalysis.padicConv` with `MeasureTheory.convolution`. -/
theorem padicConv_eq_convolution (f g : (Fin n → ℚ_[p]) → ℂ) :
    padicConv p n f g =
      MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) (padicAddHaar p n) := rfl
/-- $L^1$-integrability of convolution `padicConv p n f g` for $f, g \in L^1(\mathbb{Q}_p^n)$. -/
theorem padicConv_integrable {f g : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) (hg : Integrable g (padicAddHaar p n)) :
    Integrable (padicConv p n f g) (padicAddHaar p n) :=
  hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg
/-- **Young's $L^1$ convolution inequality** on $\mathbb{Q}_p^n$:
$\|f * g\|_{L^1(\mathbb{Q}_p^n)} \le \|f\|_{L^1(\mathbb{Q}_p^n)}\,\|g\|_{L^1(\mathbb{Q}_p^n)}$. -/
theorem integral_norm_padicConv_le {f g : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) (hg : Integrable g (padicAddHaar p n)) :
    ∫ x, ‖padicConv p n f g x‖ ∂(padicAddHaar p n) ≤
      (∫ x, ‖f x‖ ∂(padicAddHaar p n)) * (∫ y, ‖g y‖ ∂(padicAddHaar p n)) := by
  calc ∫ x, ‖padicConv p n f g x‖ ∂(padicAddHaar p n)
      ≤ ∫ x, MeasureTheory.convolution (fun x ↦ ‖f x‖) (fun y ↦ ‖g y‖)
          (ContinuousLinearMap.mul ℝ ℝ) (padicAddHaar p n) x ∂(padicAddHaar p n) :=
        integral_mono (padicConv_integrable p n hf hg).norm
          (hf.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg.norm) fun x ↦ by
            rw [padicConv_def, MeasureTheory.convolution_def]
            exact (norm_integral_le_integral_norm _).trans_eq (by simp)
    _ = (∫ x, ‖f x‖ ∂(padicAddHaar p n)) * (∫ y, ‖g y‖ ∂(padicAddHaar p n)) := by
        simpa using MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf.norm hg.norm
/-- Canonical inverse $p$-adic Fourier transform $(\mathcal{F}_p^{-1} f)(x) = (\mathcal{F}_p f)(-x)$
on $\mathbb{Q}_p^n$. -/
noncomputable def padicInvFourier (f : (Fin n → ℚ_[p]) → ℂ) (x : Fin n → ℚ_[p]) : ℂ :=
  padicFourier p n f (-x)
/-- Definitional formula for `PadicAnalysis.padicInvFourier`. -/
theorem padicInvFourier_def (f : (Fin n → ℚ_[p]) → ℂ) (x : Fin n → ℚ_[p]) :
    padicInvFourier p n f x = padicFourier p n f (-x) := rfl
/-- Conjugate-character integral representation of `PadicAnalysis.padicInvFourier`. -/
theorem padicInvFourier_eq_integral (f : (Fin n → ℚ_[p]) → ℂ) (x : Fin n → ℚ_[p]) :
    padicInvFourier p n f x =
      ∫ ξ, f ξ * star (padicCanonicalAddChar p (padicDot x ξ)) ∂(padicAddHaar p n) := by
  rw [padicInvFourier_def, padicFourier_def]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_); dsimp only
  rw [padicDot_comm ξ (-x), padicDot_neg_left x ξ,
    (isSmoothUnitaryAddChar_padicCanonicalAddChar p).apply_neg (padicDot x ξ)]
/-- Complex-scalar homogeneity of `PadicAnalysis.padicInvFourier`. -/
theorem padicInvFourier_smul (c : ℂ) (f : (Fin n → ℚ_[p]) → ℂ) :
    padicInvFourier p n (c • f) = c • padicInvFourier p n f := by
  ext x; simp [padicInvFourier_def, padicFourier_smul]
/-- Additivity of `PadicAnalysis.padicInvFourier` on $C_c^\infty(\mathbb{Q}_p^n)$. -/
theorem padicInvFourier_add {f g : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) (hg : g ∈ localSchwartz (Fin n → ℚ_[p])) :
    padicInvFourier p n (f + g) = padicInvFourier p n f + padicInvFourier p n g := by
  ext x; simp [padicInvFourier_def, padicFourier_add p n hf hg]
/-- `PadicAnalysis.padicInvFourier` preserves $C_c^\infty(\mathbb{Q}_p^n)$. -/
theorem padicInvFourier_mem_localSchwartz {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) :
    padicInvFourier p n f ∈ localSchwartz (Fin n → ℚ_[p]) :=
  localSchwartz_comp_homeomorph (padicFourier_mem_localSchwartz p n hf) (Homeomorph.neg _)
/-- Left Fourier inversion $\mathcal{F}_p^{-1}(\mathcal{F}_p f) = f$ on
$C_c^\infty(\mathbb{Q}_p^n)$. -/
theorem padicInvFourier_padicFourier {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) :
    padicInvFourier p n (padicFourier p n f) = f :=
  funext (padicFourier_padicFourier_neg p n hf)
/-- Right Fourier inversion $\mathcal{F}_p(\mathcal{F}_p^{-1} f) = f$ on
$C_c^\infty(\mathbb{Q}_p^n)$. -/
theorem padicFourier_padicInvFourier {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) :
    padicFourier p n (padicInvFourier p n f) = f :=
  funext (padicFourier_neg_padicFourier p n hf)
/-- The Fourier transform of any $f \in L^1(\mathbb{Q}_p^n, \mu_p^n)$ is continuous. -/
theorem continuous_padicFourier {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) : Continuous (padicFourier p n f) := by
  have hψ := isSmoothUnitaryAddChar_padicCanonicalAddChar p
  have hψ_cont : Continuous (padicCanonicalAddChar p) := (isSmoothUnitaryAddChar_iff.mp hψ).1
  refine continuous_of_dominated
    (F := fun (y x : Fin n → ℚ_[p]) ↦ f x * padicCanonicalAddChar p (padicDot x y))
    (bound := fun x ↦ ‖f x‖)
    (fun y ↦ hf.aestronglyMeasurable.mul
      (hψ_cont.comp (continuous_padicDot_right p n y)).aestronglyMeasurable)
    (fun y ↦ Eventually.of_forall fun x ↦ by
      rw [norm_mul, (isSmoothUnitaryAddChar_iff.mp hψ).2.1, mul_one])
    hf.norm (Eventually.of_forall fun x ↦ continuous_const.mul
      (hψ_cont.comp (continuous_padicDot_left p n x)))
/-- The Fourier transform of any $f \in L^1(\mathbb{Q}_p^n, \mu_p^n)$ is locally integrable. -/
theorem locallyIntegrable_padicFourier {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) :
    LocallyIntegrable (padicFourier p n f) (padicAddHaar p n) :=
  (continuous_padicFourier p n hf).locallyIntegrable

end SphereConvolutionAndInverse

/-! ### Bundled Schwartz--Bruhat Space, Fixed-Level Submodules, and Sup-Norm -/

section BruhatTestSpace

variable (p : ℕ) [Fact p.Prime] (n : ℕ)
/-- Bundled Schwartz--Bruhat test space $\mathcal{D}(\mathbb{Q}_p^n) = C_c^\infty(\mathbb{Q}_p^n)$
of locally constant, compactly supported complex-valued functions on $\mathbb{Q}_p^n$. -/
structure BruhatTestFunction : Type where
  /-- The underlying function $\mathbb{Q}_p^n \to \mathbb{C}$. -/
  protected toFun : (Fin n → ℚ_[p]) → ℂ
  /-- Membership in `localSchwartz (Fin n → ℚ_[p])`. -/
  protected mem_localSchwartz' : toFun ∈ localSchwartz (Fin n → ℚ_[p])

namespace BruhatTestFunction

variable {p n}

instance : FunLike (BruhatTestFunction p n) (Fin n → ℚ_[p]) ℂ where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr
/-- Pointwise extensionality for `BruhatTestFunction`. -/
@[ext] theorem ext {φ ψ : BruhatTestFunction p n} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h
/-- Construct a `BruhatTestFunction p n` from a function in `localSchwartz (Fin n → ℚ_[p])`. -/
def ofLocalSchwartz (f : (Fin n → ℚ_[p]) → ℂ)
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) : BruhatTestFunction p n := ⟨f, hf⟩
/-- Pointwise evaluation of `BruhatTestFunction.ofLocalSchwartz`. -/
@[simp] theorem ofLocalSchwartz_apply (f : (Fin n → ℚ_[p]) → ℂ)
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) (x : Fin n → ℚ_[p]) :
    ofLocalSchwartz f hf x = f x := rfl
/-- Every `BruhatTestFunction` belongs to `localSchwartz`. -/
theorem mem_localSchwartz (φ : BruhatTestFunction p n) :
    (φ : (Fin n → ℚ_[p]) → ℂ) ∈ localSchwartz (Fin n → ℚ_[p]) := φ.mem_localSchwartz'
/-- Every `BruhatTestFunction` is locally constant. -/
theorem isLocallyConstant (φ : BruhatTestFunction p n) : IsLocallyConstant φ :=
  φ.mem_localSchwartz'.1
/-- Every `BruhatTestFunction` has compact support. -/
theorem hasCompactSupport (φ : BruhatTestFunction p n) : HasCompactSupport φ :=
  φ.mem_localSchwartz'.2
/-- Every `BruhatTestFunction` is continuous. -/
@[fun_prop] protected theorem continuous (φ : BruhatTestFunction p n) : Continuous φ :=
  φ.isLocallyConstant.continuous
/-- Every `BruhatTestFunction` is integrable against `padicAddHaar p n`. -/
theorem integrable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (φ : BruhatTestFunction p n) :
    Integrable φ (padicAddHaar p n) :=
  localSchwartz_integrable (padicAddHaar p n) φ.mem_localSchwartz
/-- Every `BruhatTestFunction` belongs to $L^2(\mathbb{Q}_p^n, \mu_p^n)$. -/
theorem memLp [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (φ : BruhatTestFunction p n) :
    MemLp φ 2 (padicAddHaar p n) :=
  localSchwartz_memLp (padicAddHaar p n) φ.mem_localSchwartz

instance : Zero (BruhatTestFunction p n) where zero := ⟨0, zero_mem _⟩
instance : IsZeroApply (BruhatTestFunction p n) where
instance : Add (BruhatTestFunction p n) where
  add φ ψ := ⟨φ + ψ, add_mem φ.mem_localSchwartz ψ.mem_localSchwartz⟩
instance : IsAddApply (BruhatTestFunction p n) where
instance : Neg (BruhatTestFunction p n) where neg φ := ⟨-φ, neg_mem φ.mem_localSchwartz⟩
instance : IsNegApply (BruhatTestFunction p n) where
instance : Sub (BruhatTestFunction p n) where
  sub φ ψ := ⟨φ - ψ, sub_mem φ.mem_localSchwartz ψ.mem_localSchwartz⟩
instance : IsSubApply (BruhatTestFunction p n) where

instance {R : Type*} [Semiring R] [Module R ℂ] :
    SMul R (BruhatTestFunction p n) where
  smul c φ := ⟨c • (φ : (Fin n → ℚ_[p]) → ℂ),
    ⟨φ.isLocallyConstant.comp (c • ·), φ.hasCompactSupport.smul_left⟩⟩
instance {R : Type*} [Semiring R] [Module R ℂ] :
    IsSMulApply R (BruhatTestFunction p n) where smul_apply _ _ _ := rfl
instance : AddCommGroup (BruhatTestFunction p n) := fast_instance% FunLike.addCommGroup
instance {R : Type*} [Semiring R] [Module R ℂ] :
    Module R (BruhatTestFunction p n) := fast_instance% FunLike.module
instance {R S : Type*} [Semiring R] [Semiring S] [Module R ℂ] [Module S ℂ]
    [SMul R S] [IsScalarTower R S ℂ] :
    IsScalarTower R S (BruhatTestFunction p n) := FunLike.isScalarTower
/-- Pointwise evaluation of `0 : BruhatTestFunction p n`. -/
theorem zero_apply (x : Fin n → ℚ_[p]) : (0 : BruhatTestFunction p n) x = 0 := rfl
/-- Pointwise evaluation of addition on `BruhatTestFunction p n`. -/
theorem add_apply (φ ψ : BruhatTestFunction p n) (x : Fin n → ℚ_[p]) : (φ + ψ) x = φ x + ψ x := rfl
/-- Pointwise evaluation of negation on `BruhatTestFunction p n`. -/
theorem neg_apply (φ : BruhatTestFunction p n) (x : Fin n → ℚ_[p]) : (-φ) x = -φ x := rfl
/-- Pointwise evaluation of subtraction on `BruhatTestFunction p n`. -/
theorem sub_apply (φ ψ : BruhatTestFunction p n) (x : Fin n → ℚ_[p]) : (φ - ψ) x = φ x - ψ x := rfl
/-- Pointwise evaluation of scalar multiplication on `BruhatTestFunction p n`. -/
theorem smul_apply {R : Type*} [Semiring R] [Module R ℂ]
    (c : R) (φ : BruhatTestFunction p n) (x : Fin n → ℚ_[p]) : (c • φ) x = c • φ x := rfl
/-- Pointwise evaluation of finite sums on `BruhatTestFunction p n`. -/
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → BruhatTestFunction p n)
    (x : Fin n → ℚ_[p]) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on <;> simp_all

end BruhatTestFunction

/-- Indicator test function $\mathbf{1}_{a + B_p^n(\ell)} \in \mathcal{D}(\mathbb{Q}_p^n)$
of a coset $a + B_p^n(\ell)$. -/
noncomputable def bruhatCosetIndicator (a : Fin n → ℚ_[p]) (ℓ : ℤ) :
    BruhatTestFunction p n :=
  BruhatTestFunction.ofLocalSchwartz ((a +ᵥ padicBall p n ℓ).indicator (fun _ ↦ (1 : ℂ)))
    (localSchwartz_indicator_isCompact_isOpen
      ((isCompact_padicBall p n ℓ).vadd a) ((isOpen_padicBall p n ℓ).vadd a) 1)
/-- Pointwise evaluation of `bruhatCosetIndicator`. -/
@[simp, grind =] theorem bruhatCosetIndicator_apply (a : Fin n → ℚ_[p]) (ℓ : ℤ)
    (x : Fin n → ℚ_[p]) :
    bruhatCosetIndicator p n a ℓ x = (a +ᵥ padicBall p n ℓ).indicator (fun _ ↦ (1 : ℂ)) x := rfl
/-- Indicator test function $\mathbf{1}_{B_p^n(\gamma)} \in \mathcal{D}(\mathbb{Q}_p^n)$
of a centered ball $B_p^n(\gamma)$. -/
noncomputable def bruhatBallIndicator (γ : ℤ) : BruhatTestFunction p n :=
  BruhatTestFunction.ofLocalSchwartz ((padicBall p n γ).indicator (fun _ ↦ (1 : ℂ)))
    (localSchwartz_indicator_isCompact_isOpen
      (isCompact_padicBall p n γ) (isOpen_padicBall p n γ) 1)
/-- Pointwise evaluation of `bruhatBallIndicator`. -/
@[simp, grind =] theorem bruhatBallIndicator_apply (γ : ℤ) (x : Fin n → ℚ_[p]) :
    bruhatBallIndicator p n γ x = (padicBall p n γ).indicator (fun _ ↦ (1 : ℂ)) x := rfl
/-- Standard unit-ball indicator $\chi_0 = \mathbf{1}_{\mathbb{Z}_p^n} \in
\mathcal{D}(\mathbb{Q}_p^n)$. -/
noncomputable def bruhatUnitBallIndicator : BruhatTestFunction p n := bruhatBallIndicator p n 0
/-- Definitional formula for `bruhatUnitBallIndicator`. -/
theorem bruhatUnitBallIndicator_def :
    bruhatUnitBallIndicator p n = bruhatBallIndicator p n 0 := rfl
/-- Evaluation of `bruhatUnitBallIndicator` at $0$ equals $1$. -/
@[simp] theorem bruhatUnitBallIndicator_apply_zero : bruhatUnitBallIndicator p n 0 = 1 := by
  rw [bruhatUnitBallIndicator_def, bruhatBallIndicator_apply,
    Set.indicator_of_mem (zero_mem_padicBall p n 0)]
/-- Haar integral of `bruhatUnitBallIndicator` equals $1$. -/
@[simp] theorem integral_bruhatUnitBallIndicator [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] :
    ∫ x, bruhatUnitBallIndicator p n x ∂(padicAddHaar p n) = 1 := by
  simp_rw [bruhatUnitBallIndicator_def, bruhatBallIndicator_apply]
  rw [integral_indicator_const _ (measurableSet_padicBall p n 0), Complex.real_smul, mul_one,
    padicAddHaar_real_padicBall]; simp

private lemma mem_vadd_padicBall_iff_add {γ : ℤ} {a x h : Fin n → ℚ_[p]}
    (hh : h ∈ padicBall p n γ) : x ∈ a +ᵥ padicBall p n γ ↔ x + h ∈ a +ᵥ padicBall p n γ := by
  rw [padicBall_eq_localLatticeBox] at hh ⊢
  simp only [mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
  exact ⟨fun ⟨u, hu, hux⟩ ↦
      ⟨u + h, (localLatticeBox ℚ_[p] n (-γ)).add_mem hu hh, by rw [← hux]; abel⟩,
    fun ⟨u, hu, hux⟩ ↦
      ⟨u - h, (localLatticeBox ℚ_[p] n (-γ)).sub_mem hu hh, by linear_combination hux⟩⟩
/-- Fixed-level Schwartz--Bruhat submodule $\mathcal{D}_N^\ell(\mathbb{Q}_p^n) \subseteq
\mathcal{D}(\mathbb{Q}_p^n)$ of functions supported in $B_p^n(N)$ and $B_p^n(\ell)$-invariant. -/
def bruhatLevelSubmodule (ℓ N : ℤ) : Submodule ℂ (BruhatTestFunction p n) where
  carrier := {φ : BruhatTestFunction p n |
    (∀ x, x ∉ padicBall p n N → φ x = 0) ∧
    (∀ x h, h ∈ padicBall p n ℓ → φ (x + h) = φ x)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  add_mem' {φ ψ} hφ hψ :=
    ⟨fun x hx ↦ by simp [hφ.1 x hx, hψ.1 x hx], fun x h hh ↦ by simp [hφ.2 x h hh, hψ.2 x h hh]⟩
  smul_mem' c {φ} hφ :=
    ⟨fun x hx ↦ by simp [hφ.1 x hx], fun x h hh ↦ by simp [hφ.2 x h hh]⟩
/-- Definitional formula for `bruhatLevelSubmodule`. -/
theorem bruhatLevelSubmodule_def (ℓ N : ℤ) :
    (bruhatLevelSubmodule p n ℓ N : Set (BruhatTestFunction p n)) =
      {φ : BruhatTestFunction p n |
        (∀ x, x ∉ padicBall p n N → φ x = 0) ∧
        (∀ x h, h ∈ padicBall p n ℓ → φ (x + h) = φ x)} := rfl
/-- Membership characterization of `bruhatLevelSubmodule`. -/
@[simp, grind =] theorem mem_bruhatLevelSubmodule_iff {ℓ N : ℤ} {φ : BruhatTestFunction p n} :
    φ ∈ bruhatLevelSubmodule p n ℓ N ↔
      (∀ x, x ∉ padicBall p n N → φ x = 0) ∧
      (∀ x h, h ∈ padicBall p n ℓ → φ (x + h) = φ x) := Iff.rfl
/-- Inclusion of level submodules $\mathcal{D}_N^\ell(\mathbb{Q}_p^n) \subseteq
\mathcal{D}_{N'}^{\ell'}(\mathbb{Q}_p^n)$ for $\ell' \le \ell$ and $N \le N'$. -/
theorem bruhatLevelSubmodule_mono {ℓ' ℓ N N' : ℤ} (hℓ : ℓ' ≤ ℓ) (hN : N ≤ N') :
    bruhatLevelSubmodule p n ℓ N ≤ bruhatLevelSubmodule p n ℓ' N' := fun _ hφ ↦
  ⟨fun x hx ↦ hφ.1 x fun hxN ↦ hx (padicBall_monotone p n hN hxN),
   fun x h hh ↦ hφ.2 x h (padicBall_monotone p n hℓ hh)⟩
/-- `bruhatBallIndicator p n γ` belongs to `bruhatLevelSubmodule p n γ γ`. -/
theorem bruhatBallIndicator_mem_level (γ : ℤ) :
    bruhatBallIndicator p n γ ∈ bruhatLevelSubmodule p n γ γ := by
  rw [mem_bruhatLevelSubmodule_iff]
  refine ⟨fun x hx ↦ by rw [bruhatBallIndicator_apply]; exact Set.indicator_of_notMem hx _,
    fun x h hh ↦ ?_⟩
  have hiff : x + h ∈ padicBall p n γ ↔ x ∈ padicBall p n γ := by
    simpa using (mem_vadd_padicBall_iff_add p n (a := (0 : Fin n → ℚ_[p])) hh).symm
  by_cases hx : x ∈ padicBall p n γ
  · rw [bruhatBallIndicator_apply, bruhatBallIndicator_apply,
      Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
  · rw [bruhatBallIndicator_apply, bruhatBallIndicator_apply,
      Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
/-- `bruhatUnitBallIndicator p n` belongs to `bruhatLevelSubmodule p n 0 0`. -/
theorem bruhatUnitBallIndicator_mem_level :
    bruhatUnitBallIndicator p n ∈ bruhatLevelSubmodule p n 0 0 :=
  bruhatBallIndicator_mem_level p n 0
/-- Every `φ : BruhatTestFunction p n` belongs to some level submodule
`bruhatLevelSubmodule p n ℓ N` with $\ell \le N$. -/
theorem exists_mem_bruhatLevelSubmodule (φ : BruhatTestFunction p n) :
    ∃ ℓ N : ℤ, ℓ ≤ N ∧ φ ∈ bruhatLevelSubmodule p n ℓ N := by
  classical
  have hloc : ∀ x : Fin n → ℚ_[p], ∃ ℓ : ℤ, ∀ y, y - x ∈ padicBall p n ℓ → φ y = φ x := fun x ↦ by
    obtain ⟨m, hm⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero
      ((continuous_const_add x).continuousAt.preimage_mem_nhds
        (by rw [add_zero]; exact φ.isLocallyConstant.eventually_eq x))
    exact ⟨-m, fun y hy ↦ by
      rw [padicBall_eq_localLatticeBox, neg_neg] at hy; simpa [add_sub_cancel] using hm hy⟩
  choose ℓ_fn hℓ_fn using hloc
  obtain ⟨I, -, hI_cov⟩ := φ.hasCompactSupport.isCompact.elim_nhds_subcover
    (fun x ↦ x +ᵥ padicBall p n (ℓ_fn x)) fun x _ ↦
    ((isOpen_padicBall p n (ℓ_fn x)).vadd x).mem_nhds
      (mem_vadd_set.mpr ⟨0, zero_mem_padicBall p n (ℓ_fn x), add_zero x⟩)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℤ, ∀ x h, h ∈ padicBall p n ℓ → φ (x + h) = φ x := by
    rcases I.eq_empty_or_nonempty with rfl | hI_ne
    · have hsupp : tsupport φ = ∅ := Set.subset_empty_iff.mp fun x hx ↦ by simpa using hI_cov hx
      exact ⟨0, fun x h _ ↦ by simp [image_eq_zero_of_notMem_tsupport, hsupp]⟩
    · refine ⟨I.inf' hI_ne ℓ_fn, fun x h hh ↦ ?_⟩
      by_cases hx : ∃ z ∈ I, x ∈ z +ᵥ padicBall p n (ℓ_fn z)
      · rcases hx with ⟨z, hz, hxz⟩
        have hxhz := (mem_vadd_padicBall_iff_add p n
          (padicBall_monotone p n (Finset.inf'_le ℓ_fn hz) hh)).mp hxz
        rcases mem_vadd_set.mp hxz with ⟨u₁, hu₁, hu₁_eq⟩
        rcases mem_vadd_set.mp hxhz with ⟨u₂, hu₂, hu₂_eq⟩
        rw [vadd_eq_add] at hu₁_eq hu₂_eq
        rw [← hu₂_eq, ← hu₁_eq, hℓ_fn z (z + u₂) (by simpa using hu₂),
          hℓ_fn z (z + u₁) (by simpa using hu₁)]
      · rw [image_eq_zero_of_notMem_tsupport fun hm ↦
            let ⟨z, hz, hxhz⟩ := Set.mem_iUnion₂.mp (hI_cov hm)
            hx ⟨z, hz, (mem_vadd_padicBall_iff_add p n
              (padicBall_monotone p n (Finset.inf'_le ℓ_fn hz) hh)).mpr hxhz⟩,
          image_eq_zero_of_notMem_tsupport fun hm ↦
            let ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hI_cov hm); hx ⟨z, hz, hxz⟩]
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.bddAbove_image continuous_norm.continuousOn
  have hmax_pos : (0 : ℝ) < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hmax_pos)
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt))
  rw [inv_pow, inv_lt_inv₀ (pow_pos hp_pos N) hmax_pos, ← zpow_natCast] at hN
  refine ⟨min ℓ N, N, min_le_right ℓ N,
    bruhatLevelSubmodule_mono p n (min_le_left ℓ N) le_rfl ⟨fun x hx ↦ ?_, hℓ⟩⟩
  exact image_eq_zero_of_notMem_tsupport fun hx_supp ↦ hx ((mem_padicBall_iff p n).mpr
    ((hR (mem_image_of_mem norm hx_supp)).trans ((le_max_left R 1).trans hN.le)))
/-- Every `φ : BruhatTestFunction p n` belongs to `bruhatLevelSubmodule p n (-k) k` for some
$k \in \mathbb{N}$. -/
theorem exists_nat_mem_bruhatLevelSubmodule (φ : BruhatTestFunction p n) :
    ∃ k : ℕ, φ ∈ bruhatLevelSubmodule p n (-k) k := by
  obtain ⟨ℓ, N, -, hφ⟩ := exists_mem_bruhatLevelSubmodule p n φ
  refine ⟨max (-ℓ).toNat N.toNat, bruhatLevelSubmodule_mono p n ?_ ?_ hφ⟩ <;> omega
/-- Finite coset representatives of `padicBall p n N` modulo `padicBall p n ℓ`. -/
theorem exists_coset_representatives_padicBall (ℓ N : ℤ) :
    ∃ s : Finset (Fin n → ℚ_[p]),
      (∀ a ∈ s, ∃ x ∈ padicBall p n N, x - a ∈ padicBall p n ℓ) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint (a +ᵥ padicBall p n ℓ) (b +ᵥ padicBall p n ℓ)) ∧
      ∀ x ∈ padicBall p n N, ∃ a ∈ s, x ∈ a +ᵥ padicBall p n ℓ := by
  have hK : IsCompact (localLatticeBox ℚ_[p] n (-N) : Set (Fin n → ℚ_[p])) := by
    rw [← padicBall_eq_localLatticeBox]; exact isCompact_padicBall p n N
  simp_rw [padicBall_eq_localLatticeBox]
  exact exists_coset_representatives_localLatticeBox hK (-ℓ)
/-- **Coset indicator decomposition** of `bruhatLevelSubmodule p n ℓ N` for $\ell \le N$. -/
theorem bruhatLevelSubmodule_coset_decomp {ℓ N : ℤ} (hℓN : ℓ ≤ N) :
    ∃ s : Finset (Fin n → ℚ_[p]),
      (∀ a ∈ s, bruhatCosetIndicator p n a ℓ ∈ bruhatLevelSubmodule p n ℓ N) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint (a +ᵥ padicBall p n ℓ) (b +ᵥ padicBall p n ℓ)) ∧
      ∀ φ : BruhatTestFunction p n, φ ∈ bruhatLevelSubmodule p n ℓ N →
        φ = ∑ a ∈ s, φ a • bruhatCosetIndicator p n a ℓ := by
  obtain ⟨s, hs_near, hdisj, hcov⟩ := exists_coset_representatives_padicBall p n ℓ N
  have hcoset_sub (a : Fin n → ℚ_[p]) (ha : a ∈ s) : a +ᵥ padicBall p n ℓ ⊆ padicBall p n N := by
    rcases hs_near a ha with ⟨x₀, hx₀, hxa⟩
    intro z hz; rcases mem_vadd_set.mp hz with ⟨h, hh, rfl⟩
    have hxa_N := padicBall_monotone p n hℓN hxa
    have hh_N := padicBall_monotone p n hℓN hh
    rw [padicBall_eq_localLatticeBox] at hx₀ hxa_N hh_N ⊢
    exact (localLatticeBox ℚ_[p] n (-N)).add_mem
      (by simpa using (localLatticeBox ℚ_[p] n (-N)).sub_mem hx₀ hxa_N) hh_N
  refine ⟨s, fun a ha ↦ ⟨fun x hx ↦ by
    rw [bruhatCosetIndicator_apply]
    exact Set.indicator_of_notMem (fun hm ↦ hx (hcoset_sub a ha hm)) _, fun x h hh ↦ ?_⟩,
    hdisj, fun φ hφ ↦ ?_⟩
  · have hiff := mem_vadd_padicBall_iff_add p n (a := a) (x := x) hh
    by_cases hx : x ∈ a +ᵥ padicBall p n ℓ
    · simp [hiff.mp hx, hx]
    · simp [mt hiff.mpr hx, hx]
  · ext x; rw [BruhatTestFunction.sum_apply]
    by_cases hxN : x ∈ padicBall p n N
    · obtain ⟨a, ha, hxa⟩ := hcov x hxN
      rw [Finset.sum_eq_single a
        (fun b hb hba ↦ by
          rw [BruhatTestFunction.smul_apply, smul_eq_mul, bruhatCosetIndicator_apply,
            Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj a ha b hb hba.symm) hxa),
            mul_zero])
        (fun ha' ↦ (ha' ha).elim)]
      rcases mem_vadd_set.mp hxa with ⟨h, hh, hax⟩; rw [vadd_eq_add] at hax
      rw [BruhatTestFunction.smul_apply, smul_eq_mul, bruhatCosetIndicator_apply,
        Set.indicator_of_mem hxa, mul_one, ← hax, hφ.2 a h hh]
    · rw [hφ.1 x hxN]
      exact (Finset.sum_eq_zero fun a ha ↦ by
        rw [BruhatTestFunction.smul_apply, smul_eq_mul, bruhatCosetIndicator_apply,
          Set.indicator_of_notMem (fun hm ↦ hxN (hcoset_sub a ha hm)), mul_zero]).symm
/-- Every fixed-level Schwartz--Bruhat submodule `bruhatLevelSubmodule p n ℓ N` is
finite-dimensional over $\mathbb{C}$. -/
instance instFiniteDimensionalBruhatLevel (ℓ N : ℤ) :
    FiniteDimensional ℂ (bruhatLevelSubmodule p n ℓ N) := by
  classical
  obtain ⟨s, -, _, hcov⟩ := exists_coset_representatives_padicBall p n ℓ N
  let evalCosets : bruhatLevelSubmodule p n ℓ N →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun φ a ↦ φ.1 a.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine FiniteDimensional.of_injective evalCosets fun φ ψ hEq ↦
    Subtype.ext (BruhatTestFunction.ext fun x ↦ ?_)
  by_cases hxN : x ∈ padicBall p n N
  · obtain ⟨a, ha, hxa⟩ := hcov x hxN
    rcases mem_vadd_set.mp hxa with ⟨h, hh, hax⟩; rw [vadd_eq_add] at hax
    rw [← hax, φ.2.2 a h hh, ψ.2.2 a h hh]; exact congr_fun hEq ⟨a, ha⟩
  · rw [φ.2.1 x hxN, ψ.2.1 x hxN]
/-- Supremum norm $\|\varphi\|_\infty = \sup_{x \in \mathbb{Q}_p^n} \|\varphi(x)\|$ on
`BruhatTestFunction p n`. -/
noncomputable def bruhatSupNorm (φ : BruhatTestFunction p n) : ℝ := ⨆ x : Fin n → ℚ_[p], ‖φ x‖
/-- Definitional formula for `bruhatSupNorm`. -/
theorem bruhatSupNorm_def (φ : BruhatTestFunction p n) :
    bruhatSupNorm p n φ = ⨆ x : Fin n → ℚ_[p], ‖φ x‖ := rfl

private lemma bddAbove_range_norm_bruhat (φ : BruhatTestFunction p n) :
    BddAbove (Set.range fun x : Fin n → ℚ_[p] ↦ ‖φ x‖) :=
  φ.continuous.norm.bddAbove_range_of_hasCompactSupport φ.hasCompactSupport.norm
/-- Pointwise bound $\|\varphi(x)\| \le \|\varphi\|_\infty$. -/
theorem norm_apply_le_bruhatSupNorm (φ : BruhatTestFunction p n) (x : Fin n → ℚ_[p]) :
    ‖φ x‖ ≤ bruhatSupNorm p n φ := le_ciSup (bddAbove_range_norm_bruhat p n φ) x
/-- Nonnegativity of `bruhatSupNorm`. -/
theorem bruhatSupNorm_nonneg (φ : BruhatTestFunction p n) : 0 ≤ bruhatSupNorm p n φ :=
  (norm_nonneg (φ 0)).trans (norm_apply_le_bruhatSupNorm p n φ 0)
/-- `bruhatSupNorm 0 = 0`. -/
@[simp] theorem bruhatSupNorm_zero : bruhatSupNorm p n (0 : BruhatTestFunction p n) = 0 := by
  simp [bruhatSupNorm_def]
/-- Triangle inequality for `bruhatSupNorm`. -/
theorem bruhatSupNorm_add_le (φ ψ : BruhatTestFunction p n) :
    bruhatSupNorm p n (φ + ψ) ≤ bruhatSupNorm p n φ + bruhatSupNorm p n ψ :=
  ciSup_le fun x ↦ (norm_add_le (φ x) (ψ x)).trans
    (add_le_add (norm_apply_le_bruhatSupNorm p n φ x) (norm_apply_le_bruhatSupNorm p n ψ x))
/-- Scalar homogeneity of `bruhatSupNorm`. -/
theorem bruhatSupNorm_smul (c : ℂ) (φ : BruhatTestFunction p n) :
    bruhatSupNorm p n (c • φ) = ‖c‖ * bruhatSupNorm p n φ := by
  rw [bruhatSupNorm_def, bruhatSupNorm_def]
  simp_rw [BruhatTestFunction.smul_apply, smul_eq_mul, norm_mul,
    ← Real.mul_iSup_of_nonneg (norm_nonneg c)]
/-- Negation invariance of `bruhatSupNorm`. -/
theorem bruhatSupNorm_neg (φ : BruhatTestFunction p n) :
    bruhatSupNorm p n (-φ) = bruhatSupNorm p n φ := by
  have h := bruhatSupNorm_smul p n (-1 : ℂ) φ; simpa [neg_one_smul] using h
/-- Definiteness of `bruhatSupNorm`: $\|\varphi\|_\infty = 0 \implies \varphi = 0$. -/
theorem eq_zero_of_bruhatSupNorm_eq_zero {φ : BruhatTestFunction p n}
    (h : bruhatSupNorm p n φ = 0) : φ = 0 :=
  BruhatTestFunction.ext fun x ↦
    norm_eq_zero.mp (le_antisymm (h ▸ norm_apply_le_bruhatSupNorm p n φ x) (norm_nonneg (φ x)))
/-- The supremum seminorm on `BruhatTestFunction p n`. -/
noncomputable def bruhatSupSeminorm : Seminorm ℂ (BruhatTestFunction p n) where
  toFun := bruhatSupNorm p n
  map_zero' := bruhatSupNorm_zero p n
  add_le' := bruhatSupNorm_add_le p n
  neg' := bruhatSupNorm_neg p n
  smul' := bruhatSupNorm_smul p n
/-- Evaluation of `bruhatSupSeminorm`. -/
@[simp, grind =] theorem bruhatSupSeminorm_apply (φ : BruhatTestFunction p n) :
    bruhatSupSeminorm p n φ = bruhatSupNorm p n φ := rfl
/-- Sup-norm `NormedAddCommGroup` structure on `bruhatLevelSubmodule p n ℓ N`. -/
noncomputable instance instNormedAddCommGroupBruhatLevel (ℓ N : ℤ) :
    NormedAddCommGroup (bruhatLevelSubmodule p n ℓ N) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun φ ↦ bruhatSupNorm p n φ.1
      map_zero' := bruhatSupNorm_zero p n
      add_le' := fun φ ψ ↦ bruhatSupNorm_add_le p n φ.1 ψ.1
      neg' := fun φ ↦ bruhatSupNorm_neg p n φ.1
      eq_zero_of_map_eq_zero' := fun _ h ↦ Subtype.ext (eq_zero_of_bruhatSupNorm_eq_zero p n h) }
/-- Sup-norm formula on `bruhatLevelSubmodule p n ℓ N`. -/
@[simp] theorem norm_bruhatLevel_def (ℓ N : ℤ) (φ : bruhatLevelSubmodule p n ℓ N) :
    ‖φ‖ = bruhatSupNorm p n φ.1 := rfl
/-- Sup-norm `NormedSpace ℂ` structure on `bruhatLevelSubmodule p n ℓ N`. -/
noncomputable instance instNormedSpaceBruhatLevel (ℓ N : ℤ) :
    NormedSpace ℂ (bruhatLevelSubmodule p n ℓ N) where
  norm_smul_le c φ := (bruhatSupNorm_smul p n c φ.1).le
noncomputable instance (priority := high) instTopologicalSpaceBruhatLevel (ℓ N : ℤ) :
    TopologicalSpace (bruhatLevelSubmodule p n ℓ N) :=
  PseudoMetricSpace.toUniformSpace.toTopologicalSpace
noncomputable instance (priority := high) instCompleteSpaceBruhatLevel (ℓ N : ℤ) :
    CompleteSpace (bruhatLevelSubmodule p n ℓ N) :=
  FiniteDimensional.completeSpace ℂ (bruhatLevelSubmodule p n ℓ N)
/-- Continuous linear inclusion $\mathcal{D}_N^\ell(\mathbb{Q}_p^n) \hookrightarrow
\mathcal{D}_{N'}^{\ell'}(\mathbb{Q}_p^n)$ for $\ell' \le \ell$ and $N \le N'$. -/
noncomputable def bruhatLevelInclusion {ℓ' ℓ N N' : ℤ} (hℓ : ℓ' ≤ ℓ) (hN : N ≤ N') :
    bruhatLevelSubmodule p n ℓ N →L[ℂ] bruhatLevelSubmodule p n ℓ' N' :=
  LinearMap.toContinuousLinearMap
    { toFun := Submodule.inclusion (bruhatLevelSubmodule_mono p n hℓ hN)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Evaluation of `bruhatLevelInclusion`. -/
@[simp] theorem bruhatLevelInclusion_apply {ℓ' ℓ N N' : ℤ} (hℓ : ℓ' ≤ ℓ) (hN : N ≤ N')
    (φ : bruhatLevelSubmodule p n ℓ N) :
    (bruhatLevelInclusion p n hℓ hN φ : BruhatTestFunction p n) = φ := rfl
/-- Every level inclusion `bruhatLevelInclusion` is a linear isometry. -/
theorem isometry_bruhatLevelInclusion {ℓ' ℓ N N' : ℤ} (hℓ : ℓ' ≤ ℓ) (hN : N ≤ N') :
    Isometry (bruhatLevelInclusion p n hℓ hN) :=
  AddMonoidHomClass.isometry_of_norm (bruhatLevelInclusion p n hℓ hN) fun _ ↦ rfl
/-- Every level inclusion `bruhatLevelInclusion` is a closed topological embedding. -/
theorem isClosedEmbedding_bruhatLevelInclusion {ℓ' ℓ N N' : ℤ} (hℓ : ℓ' ≤ ℓ) (hN : N ≤ N') :
    IsClosedEmbedding (bruhatLevelInclusion p n hℓ hN) :=
  (isometry_bruhatLevelInclusion p n hℓ hN).isClosedEmbedding

end BruhatTestSpace

/-! ### Canonical LF Inductive Limit Topology and Automatic Continuity -/

section BruhatLFTopology

variable (p : ℕ) [Fact p.Prime] (n : ℕ)
/-- Complex seminorms on `BruhatTestFunction p n` whose restriction to every level
`bruhatLevelSubmodule p n ℓ N` is continuous. -/
abbrev BruhatLFContinuitySeminorm : Type :=
  {q : Seminorm ℂ (BruhatTestFunction p n) //
    ∀ ℓ N : ℤ, Continuous (q.comp (bruhatLevelSubmodule p n ℓ N).subtype)}
/-- Defining family of $\mathbb{C}$-seminorms for the LF topology on `BruhatTestFunction p n`. -/
def bruhatLFSeminorms :
    SeminormFamily ℂ (BruhatTestFunction p n) (BruhatLFContinuitySeminorm p n) := fun q ↦ q.1
/-- Canonical LF locally convex inductive limit topology on `BruhatTestFunction p n`. -/
noncomputable instance instTopologicalSpaceBruhatTestFunction :
    TopologicalSpace (BruhatTestFunction p n) :=
  (bruhatLFSeminorms p n).moduleFilterBasis.topology
/-- The LF topology on `BruhatTestFunction p n` is generated by `bruhatLFSeminorms p n`. -/
theorem withSeminorms_bruhatLFSeminorms : WithSeminorms (bruhatLFSeminorms p n) := ⟨rfl⟩

noncomputable instance : IsTopologicalAddGroup (BruhatTestFunction p n) :=
  (withSeminorms_bruhatLFSeminorms p n).isTopologicalAddGroup
noncomputable instance : ContinuousSMul ℂ (BruhatTestFunction p n) :=
  (withSeminorms_bruhatLFSeminorms p n).continuousSMul
noncomputable instance : LocallyConvexSpace ℝ (BruhatTestFunction p n) :=
  (withSeminorms_bruhatLFSeminorms p n).toLocallyConvexSpace
noncomputable instance : PolynormableSpace ℂ (BruhatTestFunction p n) :=
  (withSeminorms_bruhatLFSeminorms p n).toPolynormableSpace

private noncomputable def evalSeminorm (x : Fin n → ℚ_[p]) :
    Seminorm ℂ (BruhatTestFunction p n) :=
  LinearMap.toSeminorm
    { toFun := fun φ : BruhatTestFunction p n ↦ φ x
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma continuous_evalSeminorm_comp (x : Fin n → ℚ_[p]) (ℓ N : ℤ) :
    Continuous ((evalSeminorm p n x).comp (bruhatLevelSubmodule p n ℓ N).subtype) := by
  refine Seminorm.continuous' (r := 1)
    (Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : bruhatLevelSubmodule p n ℓ N) one_pos)
      fun φ hφ ↦ ?_)
  rw [Metric.mem_closedBall, dist_zero_right] at hφ
  rw [Seminorm.mem_closedBall_zero, Seminorm.comp_apply]
  exact (norm_apply_le_bruhatSupNorm p n φ.1 x).trans hφ
/-- The LF topology on `BruhatTestFunction p n` is Hausdorff (`T2Space`). -/
instance instT2SpaceBruhatTestFunction : T2Space (BruhatTestFunction p n) := by
  have ht1 : T1Space (BruhatTestFunction p n) := by
    refine (withSeminorms_bruhatLFSeminorms p n).T1_of_separating fun φ hφ ↦ ?_
    have hex : ∃ x : Fin n → ℚ_[p], φ x ≠ 0 := by
      by_contra! hzero; exact hφ (BruhatTestFunction.ext hzero)
    obtain ⟨x, hx⟩ := hex
    exact ⟨⟨evalSeminorm p n x, continuous_evalSeminorm_comp p n x⟩, norm_ne_zero_iff.mpr hx⟩
  exact inferInstance
/-- Continuous linear inclusion of `bruhatLevelSubmodule p n ℓ N` into
`BruhatTestFunction p n`. -/
noncomputable def bruhatLevelSubtypeCLM (ℓ N : ℤ) :
    bruhatLevelSubmodule p n ℓ N →L[ℂ] BruhatTestFunction p n where
  toLinearMap := (bruhatLevelSubmodule p n ℓ N).subtype
  cont := (withSeminorms_bruhatLFSeminorms p n).continuous_of_continuous_comp _ fun q ↦ q.2 ℓ N
/-- Evaluation of `bruhatLevelSubtypeCLM`. -/
@[simp] theorem bruhatLevelSubtypeCLM_apply (ℓ N : ℤ) (φ : bruhatLevelSubmodule p n ℓ N) :
    bruhatLevelSubtypeCLM p n ℓ N φ = φ.1 := rfl
/-- Continuity of `bruhatLevelSubmodule p n ℓ N → BruhatTestFunction p n`. -/
theorem continuous_bruhatLevelSubtype (ℓ N : ℤ) :
    Continuous ((bruhatLevelSubmodule p n ℓ N).subtype) :=
  (bruhatLevelSubtypeCLM p n ℓ N).continuous
/-- **Automatic continuity on $\mathcal{D}(\mathbb{Q}_p^n)$**: every $\mathbb{C}$-linear map
$T \colon \mathcal{D}(\mathbb{Q}_p^n) \to F$ into a locally convex $\mathbb{C}$-vector space
$F$ is continuous for the canonical LF topology. -/
theorem BruhatTestFunction.continuous_of_linear {F : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F]
    (T : BruhatTestFunction p n →ₗ[ℂ] F) : Continuous T := by
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul ℂ
  have : LocallyConvexSpace ℂ F := LocallyConvexSpace.of_real
  rw [(PolynormableSpace.withSeminorms ℂ F).continuous_iff_continuous_comp T]
  rintro ⟨r, hr⟩
  exact (withSeminorms_bruhatLFSeminorms p n).continuous_seminorm ⟨r.comp T, fun ℓ N ↦
    hr.comp (T.comp (bruhatLevelSubmodule p n ℓ N).subtype).continuous_of_finiteDimensional⟩
/-- Upgrade any $\mathbb{C}$-linear map out of `BruhatTestFunction p n` into a locally convex
$\mathbb{C}$-vector space to a `ContinuousLinearMap`. -/
noncomputable def BruhatTestFunction.clm {F : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F]
    (T : BruhatTestFunction p n →ₗ[ℂ] F) : BruhatTestFunction p n →L[ℂ] F :=
  ⟨T, BruhatTestFunction.continuous_of_linear p n T⟩
/-- Evaluation of `BruhatTestFunction.clm`. -/
@[simp] theorem BruhatTestFunction.clm_apply {F : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F]
    (T : BruhatTestFunction p n →ₗ[ℂ] F) (φ : BruhatTestFunction p n) :
    BruhatTestFunction.clm p n T φ = T φ := rfl
/-- Universal property of the LF topology on `BruhatTestFunction p n`. -/
theorem BruhatTestFunction.continuous_iff_continuous_comp_levels {F : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F]
    (T : BruhatTestFunction p n →ₗ[ℂ] F) :
    Continuous T ↔ ∀ ℓ N : ℤ, Continuous (T.comp (bruhatLevelSubmodule p n ℓ N).subtype) :=
  ⟨fun hT ℓ N ↦ hT.comp (continuous_bruhatLevelSubtype p n ℓ N),
   fun _ ↦ BruhatTestFunction.continuous_of_linear p n T⟩

end BruhatLFTopology

/-! ### Lizorkin Subspaces, Projections, Direct Sums, and Automatic Continuity -/

section PuncturedSpace

variable (p : ℕ) [Fact p.Prime] (n : ℕ)
/-- The punctured Schwartz--Bruhat submodule $\Psi(\mathbb{Q}_p^n) =
\{\psi \in \mathcal{D}(\mathbb{Q}_p^n) \mid \psi(0) = 0\}$. -/
def puncturedSubmodule : Submodule ℂ (BruhatTestFunction p n) where
  carrier := {φ : BruhatTestFunction p n | φ 0 = 0}
  zero_mem' := rfl
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, BruhatTestFunction.add_apply, show φ 0 = 0 from hφ,
      show ψ 0 = 0 from hψ, add_zero]
  smul_mem' c {φ} hφ := by
    rw [Set.mem_ofPred_eq, BruhatTestFunction.smul_apply, show φ 0 = 0 from hφ, smul_zero]
/-- Definitional formula for `puncturedSubmodule`. -/
theorem puncturedSubmodule_def :
    (puncturedSubmodule p n : Set (BruhatTestFunction p n)) =
      {φ : BruhatTestFunction p n | φ 0 = 0} := rfl
/-- Membership characterization of `puncturedSubmodule`. -/
@[simp, grind =] theorem mem_puncturedSubmodule_iff {φ : BruhatTestFunction p n} :
    φ ∈ puncturedSubmodule p n ↔ φ 0 = 0 := Iff.rfl
/-- Punctured Schwartz--Bruhat test space $\Psi(\mathbb{Q}_p^n)$ equipped with the subspace
topology inherited from `BruhatTestFunction p n`. -/
abbrev PuncturedTestFunction : Type := ↥(puncturedSubmodule p n)

noncomputable instance instLocallyConvexSpaceRealPunctured :
    LocallyConvexSpace ℝ (PuncturedTestFunction p n) :=
  IsInducing.locallyConvexSpace
    (f := (puncturedSubmodule p n).subtype.restrictScalars ℝ) .subtypeVal
/-- Pointwise extensionality for `PuncturedTestFunction p n`. -/
@[ext] theorem PuncturedTestFunction.ext
    {φ ψ : PuncturedTestFunction p n} (h : ∀ x, φ.1 x = ψ.1 x) : φ = ψ :=
  Subtype.ext (BruhatTestFunction.ext h)
/-- Membership in `puncturedSubmodule p n` corresponds to `puncturedLocalSchwartz`. -/
theorem mem_puncturedSubmodule_iff_mem_puncturedLocalSchwartz {φ : BruhatTestFunction p n} :
    φ ∈ puncturedSubmodule p n ↔
      (φ : (Fin n → ℚ_[p]) → ℂ) ∈ puncturedLocalSchwartz (Fin n → ℚ_[p]) :=
  (mem_puncturedLocalSchwartz_iff_apply_zero φ.mem_localSchwartz).symm
/-- Continuous linear evaluation at the origin $E_0(\varphi) = \varphi(0)$ on
`BruhatTestFunction p n`. -/
noncomputable def bruhatEvalZeroCLM : BruhatTestFunction p n →L[ℂ] ℂ :=
  BruhatTestFunction.clm p n
    { toFun := fun φ ↦ φ 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Evaluation of `bruhatEvalZeroCLM`. -/
@[simp, grind =] theorem bruhatEvalZeroCLM_apply (φ : BruhatTestFunction p n) :
    bruhatEvalZeroCLM p n φ = φ 0 := rfl
/-- Continuous linear projection $P_\Psi(\varphi) = \varphi - \varphi(0)\,\chi_0$ onto
`PuncturedTestFunction p n`. -/
noncomputable def bruhatToPuncturedProj :
    BruhatTestFunction p n →L[ℂ] PuncturedTestFunction p n :=
  ContinuousLinearMap.codRestrict
    (ContinuousLinearMap.id ℂ (BruhatTestFunction p n) -
      (bruhatEvalZeroCLM p n).smulRight (bruhatUnitBallIndicator p n))
    (puncturedSubmodule p n) fun φ ↦ by rw [mem_puncturedSubmodule_iff]; simp
/-- Underlying `BruhatTestFunction` of `bruhatToPuncturedProj p n φ`. -/
@[simp, grind =] theorem bruhatToPuncturedProj_apply (φ : BruhatTestFunction p n) :
    (bruhatToPuncturedProj p n φ : BruhatTestFunction p n) =
      φ - φ 0 • bruhatUnitBallIndicator p n := rfl
/-- `bruhatToPuncturedProj` restricts to the identity on `PuncturedTestFunction p n`. -/
@[simp] theorem bruhatToPuncturedProj_mem_self (ψ : PuncturedTestFunction p n) :
    bruhatToPuncturedProj p n ψ.1 = ψ := by
  ext x; have h0 : ψ.1 0 = 0 := (mem_puncturedSubmodule_iff p n).mp ψ.2; simp [h0]
/-- Direct-sum decomposition $\varphi = P_\Psi(\varphi) + \varphi(0)\,\chi_0$. -/
theorem bruhat_eq_punctured_add_unitBall (φ : BruhatTestFunction p n) :
    φ = (bruhatToPuncturedProj p n φ : BruhatTestFunction p n) +
      φ 0 • bruhatUnitBallIndicator p n := by simp [sub_add_cancel]

private lemma isCompl_submodule_span_unitBall (S : Submodule ℂ (BruhatTestFunction p n))
    (L : BruhatTestFunction p n →L[ℂ] ℂ)
    (hS : ∀ {φ}, φ ∈ S ↔ L φ = 0)
    (hdecomp : ∀ φ, φ - L φ • bruhatUnitBallIndicator p n ∈ S)
    (hL1 : L (bruhatUnitBallIndicator p n) = 1) :
    IsCompl S (Submodule.span ℂ {bruhatUnitBallIndicator p n}) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨eq_bot_iff.mpr fun φ ⟨hφS, hφ_span⟩ ↦ ?_, eq_top_iff.mpr fun φ _ ↦ ?_⟩
  · rcases Submodule.mem_span_singleton.mp hφ_span with ⟨c, rfl⟩
    have hc : c = 0 := by simpa [map_smul, hL1] using hS.mp hφS
    simp [hc]
  · rw [Submodule.mem_sup]
    exact ⟨φ - L φ • bruhatUnitBallIndicator p n, hdecomp φ,
      L φ • bruhatUnitBallIndicator p n,
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)),
      sub_add_cancel _ _⟩
/-- Algebraic complementation $\mathcal{D}(\mathbb{Q}_p^n) = \Psi(\mathbb{Q}_p^n) \oplus
\mathbb{C}\chi_0$. -/
theorem isCompl_puncturedSubmodule_span_unitBall :
    IsCompl (puncturedSubmodule p n) (Submodule.span ℂ {bruhatUnitBallIndicator p n}) :=
  isCompl_submodule_span_unitBall p n (puncturedSubmodule p n) (bruhatEvalZeroCLM p n)
    (mem_puncturedSubmodule_iff p n)
    (fun φ ↦ (bruhatToPuncturedProj p n φ).2) (bruhatUnitBallIndicator_apply_zero p n)
/-- Topological direct-sum equivalence $\mathcal{D}(\mathbb{Q}_p^n) \simeq_L
\Psi(\mathbb{Q}_p^n) \times \mathbb{C}$. -/
noncomputable def bruhatPuncturedDirectSumCLE :
    BruhatTestFunction p n ≃L[ℂ] PuncturedTestFunction p n × ℂ where
  toFun := fun φ ↦ (bruhatToPuncturedProj p n φ, φ 0)
  invFun := fun q ↦ q.1.1 + q.2 • bruhatUnitBallIndicator p n
  map_add' := fun φ₁ φ₂ ↦ Prod.ext (map_add _ φ₁ φ₂) rfl
  map_smul' := fun c φ ↦ Prod.ext (map_smul _ c φ) rfl
  left_inv := fun φ ↦ (bruhat_eq_punctured_add_unitBall p n φ).symm
  right_inv := fun ⟨ψ, c⟩ ↦ by
    have h0 : ψ.1 0 = 0 := (mem_puncturedSubmodule_iff p n).mp ψ.2
    refine Prod.ext (PuncturedTestFunction.ext p n fun x ↦ ?_) (by simp [h0])
    dsimp only; rw [map_add, map_smul, bruhatToPuncturedProj_mem_self]; simp
  continuous_toFun :=
    (bruhatToPuncturedProj p n).continuous.prodMk (bruhatEvalZeroCLM p n).continuous
  continuous_invFun := (((puncturedSubmodule p n).subtypeL.comp (.fst ℂ _ ℂ)) +
    ((ContinuousLinearMap.snd ℂ (PuncturedTestFunction p n) ℂ).smulRight
      (bruhatUnitBallIndicator p n))).continuous
/-- Forward evaluation of `bruhatPuncturedDirectSumCLE`. -/
@[simp] theorem bruhatPuncturedDirectSumCLE_apply (φ : BruhatTestFunction p n) :
    bruhatPuncturedDirectSumCLE p n φ = (bruhatToPuncturedProj p n φ, φ 0) := rfl
/-- Inverse evaluation of `bruhatPuncturedDirectSumCLE`. -/
@[simp] theorem bruhatPuncturedDirectSumCLE_symm_apply (q : PuncturedTestFunction p n × ℂ) :
    (bruhatPuncturedDirectSumCLE p n).symm q = q.1.1 + q.2 • bruhatUnitBallIndicator p n := rfl
/-- **Automatic continuity on $\Psi(\mathbb{Q}_p^n)$**: every $\mathbb{C}$-linear map
$T \colon \Psi(\mathbb{Q}_p^n) \to F$ into a locally convex $\mathbb{C}$-vector space $F$ is
continuous for the subspace topology. -/
theorem PuncturedTestFunction.continuous_of_linear {F : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F]
    (T : PuncturedTestFunction p n →ₗ[ℂ] F) : Continuous T := by
  have heq : (T : PuncturedTestFunction p n → F) =
      (T.comp (bruhatToPuncturedProj p n).toLinearMap) ∘ Subtype.val := by ext ψ; simp
  rw [heq]; exact (BruhatTestFunction.continuous_of_linear p n _).comp continuous_subtype_val
/-- Upgrade any $\mathbb{C}$-linear map out of `PuncturedTestFunction p n` to a
`ContinuousLinearMap`. -/
noncomputable def PuncturedTestFunction.clm {F : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F]
    (T : PuncturedTestFunction p n →ₗ[ℂ] F) : PuncturedTestFunction p n →L[ℂ] F :=
  ⟨T, PuncturedTestFunction.continuous_of_linear p n T⟩
/-- Evaluation of `PuncturedTestFunction.clm`. -/
@[simp] theorem PuncturedTestFunction.clm_apply {F : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F]
    (T : PuncturedTestFunction p n →ₗ[ℂ] F) (ψ : PuncturedTestFunction p n) :
    PuncturedTestFunction.clm p n T ψ = T ψ := rfl

end PuncturedSpace

section LizorkinSpace

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (n : ℕ)
/-- The $p$-adic Lizorkin test submodule $\Phi(\mathbb{Q}_p^n) =
\{\varphi \in \mathcal{D}(\mathbb{Q}_p^n) \mid \int_{\mathbb{Q}_p^n} \varphi(x)\,d\mu_p^n(x) =
0\}$. -/
def lizorkinSubmodule : Submodule ℂ (BruhatTestFunction p n) where
  carrier := {φ : BruhatTestFunction p n | ∫ x, φ x ∂(padicAddHaar p n) = 0}
  zero_mem' := by simp
  add_mem' {φ ψ} hφ hψ := by
    change ∫ x, (φ x + ψ x) ∂(padicAddHaar p n) = 0
    rw [integral_add φ.integrable ψ.integrable, hφ, hψ, add_zero]
  smul_mem' c {φ} hφ := by
    change ∫ x, (c • φ x) ∂(padicAddHaar p n) = 0
    rw [integral_smul, hφ, smul_zero]
/-- Definitional formula for `lizorkinSubmodule`. -/
theorem lizorkinSubmodule_def :
    (lizorkinSubmodule p n : Set (BruhatTestFunction p n)) =
      {φ : BruhatTestFunction p n | ∫ x, φ x ∂(padicAddHaar p n) = 0} := rfl
/-- Membership characterization of `lizorkinSubmodule`. -/
@[simp, grind =] theorem mem_lizorkinSubmodule_iff {φ : BruhatTestFunction p n} :
    φ ∈ lizorkinSubmodule p n ↔ ∫ x, φ x ∂(padicAddHaar p n) = 0 := Iff.rfl
/-- Lizorkin test space $\Phi(\mathbb{Q}_p^n)$ equipped with the subspace topology inherited from
`BruhatTestFunction p n`. -/
abbrev LizorkinTestFunction : Type := ↥(lizorkinSubmodule p n)

noncomputable instance instLocallyConvexSpaceRealLizorkin :
    LocallyConvexSpace ℝ (LizorkinTestFunction p n) :=
  IsInducing.locallyConvexSpace
    (f := (lizorkinSubmodule p n).subtype.restrictScalars ℝ) .subtypeVal
/-- Pointwise extensionality for `LizorkinTestFunction p n`. -/
@[ext] theorem LizorkinTestFunction.ext {φ ψ : LizorkinTestFunction p n}
    (h : ∀ x, φ.1 x = ψ.1 x) : φ = ψ := Subtype.ext (BruhatTestFunction.ext h)
/-- Membership in `lizorkinSubmodule p n` corresponds to `zeroIntegralLocalSchwartz`. -/
theorem mem_lizorkinSubmodule_iff_mem_zeroIntegralLocalSchwartz {φ : BruhatTestFunction p n} :
    φ ∈ lizorkinSubmodule p n ↔
      (φ : (Fin n → ℚ_[p]) → ℂ) ∈ zeroIntegralLocalSchwartz (Fin n → ℚ_[p]) (padicAddHaar p n) :=
  ⟨fun h ↦ ⟨φ.mem_localSchwartz, h⟩, fun h ↦ h.2⟩
/-- Continuous linear Haar-integral functional $I(\varphi) =
\int_{\mathbb{Q}_p^n} \varphi(x)\,d\mu_p^n(x)$ on `BruhatTestFunction p n`. -/
noncomputable def bruhatIntegralCLM : BruhatTestFunction p n →L[ℂ] ℂ :=
  BruhatTestFunction.clm p n
    { toFun := fun φ ↦ ∫ x, φ x ∂(padicAddHaar p n)
      map_add' := fun φ ψ ↦ by
        simp_rw [BruhatTestFunction.add_apply]; exact integral_add φ.integrable ψ.integrable
      map_smul' := fun c φ ↦ by
        simp_rw [BruhatTestFunction.smul_apply]
        exact integral_smul c (φ : (Fin n → ℚ_[p]) → ℂ) }
/-- Evaluation of `bruhatIntegralCLM`. -/
@[simp, grind =] theorem bruhatIntegralCLM_apply (φ : BruhatTestFunction p n) :
    bruhatIntegralCLM p n φ = ∫ x, φ x ∂(padicAddHaar p n) := rfl
/-- Continuous linear projection $P_\Phi(\varphi) = \varphi - \bigl(\int_{\mathbb{Q}_p^n}
\varphi\,d\mu_p^n\bigr)\,\chi_0$ onto `LizorkinTestFunction p n`. -/
noncomputable def bruhatToLizorkinProj :
    BruhatTestFunction p n →L[ℂ] LizorkinTestFunction p n :=
  ContinuousLinearMap.codRestrict
    (ContinuousLinearMap.id ℂ (BruhatTestFunction p n) -
      (bruhatIntegralCLM p n).smulRight (bruhatUnitBallIndicator p n))
    (lizorkinSubmodule p n)
    fun φ ↦ by
      rw [mem_lizorkinSubmodule_iff]
      change ∫ x, ((φ : (Fin n → ℚ_[p]) → ℂ) -
        (∫ y, φ y ∂(padicAddHaar p n)) • (bruhatUnitBallIndicator p n : (Fin n → ℚ_[p]) → ℂ)) x
        ∂(padicAddHaar p n) = 0
      simp_rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_sub φ.integrable ((bruhatUnitBallIndicator p n).integrable.const_mul _),
        integral_const_mul, integral_bruhatUnitBallIndicator, mul_one, sub_self]
/-- Underlying `BruhatTestFunction` of `bruhatToLizorkinProj p n φ`. -/
@[simp, grind =] theorem bruhatToLizorkinProj_apply (φ : BruhatTestFunction p n) :
    (bruhatToLizorkinProj p n φ : BruhatTestFunction p n) =
      φ - (∫ x, φ x ∂(padicAddHaar p n)) • bruhatUnitBallIndicator p n := rfl
/-- `bruhatToLizorkinProj` restricts to the identity on `LizorkinTestFunction p n`. -/
@[simp] theorem bruhatToLizorkinProj_mem_self (φ : LizorkinTestFunction p n) :
    bruhatToLizorkinProj p n φ.1 = φ := by
  ext x; have hint : ∫ y, φ.1 y ∂(padicAddHaar p n) = 0 := (mem_lizorkinSubmodule_iff p n).mp φ.2
  simp [hint]
/-- Direct-sum decomposition $\varphi = P_\Phi(\varphi) + \bigl(\int_{\mathbb{Q}_p^n}
\varphi\,d\mu_p^n\bigr)\,\chi_0$. -/
theorem bruhat_eq_lizorkin_add_unitBall (φ : BruhatTestFunction p n) :
    φ = (bruhatToLizorkinProj p n φ : BruhatTestFunction p n) +
      (∫ x, φ x ∂(padicAddHaar p n)) • bruhatUnitBallIndicator p n := by simp [sub_add_cancel]
/-- Algebraic complementation $\mathcal{D}(\mathbb{Q}_p^n) = \Phi(\mathbb{Q}_p^n) \oplus
\mathbb{C}\chi_0$. -/
theorem isCompl_lizorkinSubmodule_span_unitBall :
    IsCompl (lizorkinSubmodule p n) (Submodule.span ℂ {bruhatUnitBallIndicator p n}) :=
  isCompl_submodule_span_unitBall p n (lizorkinSubmodule p n) (bruhatIntegralCLM p n)
    (mem_lizorkinSubmodule_iff p n)
    (fun φ ↦ (bruhatToLizorkinProj p n φ).2) (integral_bruhatUnitBallIndicator p n)
/-- Topological direct-sum equivalence $\mathcal{D}(\mathbb{Q}_p^n) \simeq_L
\Phi(\mathbb{Q}_p^n) \times \mathbb{C}$. -/
noncomputable def bruhatLizorkinDirectSumCLE :
    BruhatTestFunction p n ≃L[ℂ] LizorkinTestFunction p n × ℂ where
  toFun := fun φ ↦ (bruhatToLizorkinProj p n φ, ∫ x, φ x ∂(padicAddHaar p n))
  invFun := fun q ↦ q.1.1 + q.2 • bruhatUnitBallIndicator p n
  map_add' := fun φ₁ φ₂ ↦ Prod.ext (map_add _ φ₁ φ₂)
    (by simp_rw [BruhatTestFunction.add_apply]; exact integral_add φ₁.integrable φ₂.integrable)
  map_smul' := fun c φ ↦ Prod.ext (map_smul _ c φ)
    (by simp_rw [BruhatTestFunction.smul_apply]
        exact integral_smul c (φ : (Fin n → ℚ_[p]) → ℂ))
  left_inv := fun φ ↦ (bruhat_eq_lizorkin_add_unitBall p n φ).symm
  right_inv := fun ⟨φ, c⟩ ↦ by
    have hint : ∫ y, φ.1 y ∂(padicAddHaar p n) = 0 := (mem_lizorkinSubmodule_iff p n).mp φ.2
    refine Prod.ext (LizorkinTestFunction.ext p n fun x ↦ ?_) ?_
    · dsimp only; rw [map_add, map_smul, bruhatToLizorkinProj_mem_self]; simp
    · simp_rw [BruhatTestFunction.add_apply, BruhatTestFunction.smul_apply, smul_eq_mul]
      rw [integral_add φ.1.integrable ((bruhatUnitBallIndicator p n).integrable.const_mul c),
        integral_const_mul, hint, integral_bruhatUnitBallIndicator, zero_add, mul_one]
  continuous_toFun :=
    (bruhatToLizorkinProj p n).continuous.prodMk (bruhatIntegralCLM p n).continuous
  continuous_invFun := (((lizorkinSubmodule p n).subtypeL.comp (.fst ℂ _ ℂ)) +
    ((ContinuousLinearMap.snd ℂ (LizorkinTestFunction p n) ℂ).smulRight
      (bruhatUnitBallIndicator p n))).continuous
/-- Forward evaluation of `bruhatLizorkinDirectSumCLE`. -/
@[simp] theorem bruhatLizorkinDirectSumCLE_apply (φ : BruhatTestFunction p n) :
    bruhatLizorkinDirectSumCLE p n φ =
      (bruhatToLizorkinProj p n φ, ∫ x, φ x ∂(padicAddHaar p n)) := rfl
/-- Inverse evaluation of `bruhatLizorkinDirectSumCLE`. -/
@[simp] theorem bruhatLizorkinDirectSumCLE_symm_apply (q : LizorkinTestFunction p n × ℂ) :
    (bruhatLizorkinDirectSumCLE p n).symm q = q.1.1 + q.2 • bruhatUnitBallIndicator p n := rfl
/-- **Automatic continuity on $\Phi(\mathbb{Q}_p^n)$**: every $\mathbb{C}$-linear map
$T \colon \Phi(\mathbb{Q}_p^n) \to F$ into a locally convex $\mathbb{C}$-vector space $F$ is
continuous for the subspace topology. -/
theorem LizorkinTestFunction.continuous_of_linear {F : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F]
    (T : LizorkinTestFunction p n →ₗ[ℂ] F) : Continuous T := by
  have heq : (T : LizorkinTestFunction p n → F) =
      (T.comp (bruhatToLizorkinProj p n).toLinearMap) ∘ Subtype.val := by ext φ; simp
  rw [heq]; exact (BruhatTestFunction.continuous_of_linear p n _).comp continuous_subtype_val
/-- Upgrade any $\mathbb{C}$-linear map out of `LizorkinTestFunction p n` to a
`ContinuousLinearMap`. -/
noncomputable def LizorkinTestFunction.clm {F : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F]
    (T : LizorkinTestFunction p n →ₗ[ℂ] F) : LizorkinTestFunction p n →L[ℂ] F :=
  ⟨T, LizorkinTestFunction.continuous_of_linear p n T⟩
/-- Evaluation of `LizorkinTestFunction.clm`. -/
@[simp] theorem LizorkinTestFunction.clm_apply {F : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F]
    (T : LizorkinTestFunction p n →ₗ[ℂ] F) (φ : LizorkinTestFunction p n) :
    LizorkinTestFunction.clm p n T φ = T φ := rfl

end LizorkinSpace

/-! ### Distributions (Strong Duals), Regular Embeddings, Fourier Isomorphisms, and Annihilator -/

section PadicDistributions

variable (p : ℕ) [Fact p.Prime] (n : ℕ)
/-- Schwartz--Bruhat distributions $\mathcal{D}'(\mathbb{Q}_p^n)$ endowed with the strong dual
topology of uniform convergence on bounded subsets. -/
abbrev BruhatDistribution : Type := BruhatTestFunction p n →L[ℂ] ℂ
/-- Punctured Schwartz--Bruhat distributions $\Psi'(\mathbb{Q}_p^n)$ endowed with the strong dual
topology. -/
abbrev PuncturedDistribution : Type := PuncturedTestFunction p n →L[ℂ] ℂ
/-- Lizorkin distributions $\Phi'(\mathbb{Q}_p^n)$ endowed with the strong dual topology. -/
abbrev LizorkinDistribution [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] : Type :=
  LizorkinTestFunction p n →L[ℂ] ℂ

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
/-- Every locally constant function $\mathbb{Q}_p^n \to \mathbb{C}$ is locally integrable
against `padicAddHaar p n`. -/
theorem IsLocallyConstant.locallyIntegrable_padicAddHaar {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : IsLocallyConstant f) : LocallyIntegrable f (padicAddHaar p n) :=
  hf.continuous.locallyIntegrable
/-- For $f \in L^1_{\mathrm{loc}}(\mathbb{Q}_p^n)$ and $\varphi \in \mathcal{D}(\mathbb{Q}_p^n)$,
$x \mapsto f(x)\,\varphi(x)$ is integrable against `padicAddHaar p n`. -/
theorem LocallyIntegrable.integrable_mul_bruhat {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : LocallyIntegrable f (padicAddHaar p n)) (φ : BruhatTestFunction p n) :
    Integrable (fun x ↦ f x * φ x) (padicAddHaar p n) := by
  have hsub : Function.support (fun x ↦ f x * φ x) ⊆ tsupport φ := fun x hx ↦
    subset_tsupport φ fun h0 ↦ hx (by simp [h0])
  rw [← integrableOn_iff_integrable_of_support_subset hsub]
  exact ((hf.integrableOn_isCompact φ.hasCompactSupport).bdd_mul
    φ.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ norm_apply_le_bruhatSupNorm p n φ x)).congr
    (Eventually.of_forall fun x ↦ mul_comm _ _)
/-- Regular Schwartz--Bruhat distribution $\Lambda_f \in \mathcal{D}'(\mathbb{Q}_p^n)$ attached to
$f \in L^1_{\mathrm{loc}}(\mathbb{Q}_p^n, \mu_p^n)$. -/
noncomputable def regularBruhatDistrib {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : LocallyIntegrable f (padicAddHaar p n)) : BruhatDistribution p n :=
  BruhatTestFunction.clm p n
    { toFun := fun φ ↦ ∫ x, f x * φ x ∂(padicAddHaar p n)
      map_add' := fun φ ψ ↦ by
        simp_rw [BruhatTestFunction.add_apply, mul_add]
        exact integral_add (LocallyIntegrable.integrable_mul_bruhat p n hf φ)
          (LocallyIntegrable.integrable_mul_bruhat p n hf ψ)
      map_smul' := fun c φ ↦ by
        simp_rw [BruhatTestFunction.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show (fun x ↦ f x * (c * φ x)) = fun x ↦ c * (f x * φ x) by ext x; ring,
          integral_const_mul] }
/-- Evaluation of `regularBruhatDistrib`. -/
@[simp, grind =] theorem regularBruhatDistrib_apply {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : LocallyIntegrable f (padicAddHaar p n)) (φ : BruhatTestFunction p n) :
    regularBruhatDistrib p n hf φ = ∫ x, f x * φ x ∂(padicAddHaar p n) := rfl
/-- Regular Lizorkin distribution $\Lambda_f|_{\Phi} \in \Phi'(\mathbb{Q}_p^n)$ attached to
$f \in L^1_{\mathrm{loc}}(\mathbb{Q}_p^n, \mu_p^n)$. -/
noncomputable def regularLizorkinDistrib {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : LocallyIntegrable f (padicAddHaar p n)) : LizorkinDistribution p n :=
  (regularBruhatDistrib p n hf).comp (lizorkinSubmodule p n).subtypeL
/-- Evaluation of `regularLizorkinDistrib`. -/
@[simp, grind =] theorem regularLizorkinDistrib_apply {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : LocallyIntegrable f (padicAddHaar p n)) (φ : LizorkinTestFunction p n) :
    regularLizorkinDistrib p n hf φ = ∫ x, f x * φ.1 x ∂(padicAddHaar p n) := rfl
/-- Regular punctured distribution $\Lambda_f|_{\Psi} \in \Psi'(\mathbb{Q}_p^n)$ attached to
$f \in L^1_{\mathrm{loc}}(\mathbb{Q}_p^n, \mu_p^n)$. -/
noncomputable def regularPuncturedDistrib {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : LocallyIntegrable f (padicAddHaar p n)) : PuncturedDistribution p n :=
  (regularBruhatDistrib p n hf).comp (puncturedSubmodule p n).subtypeL
/-- Evaluation of `regularPuncturedDistrib`. -/
@[simp, grind =] theorem regularPuncturedDistrib_apply {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : LocallyIntegrable f (padicAddHaar p n)) (ψ : PuncturedTestFunction p n) :
    regularPuncturedDistrib p n hf ψ = ∫ x, f x * ψ.1 x ∂(padicAddHaar p n) := rfl
/-- Continuous linear Fourier automorphism $\mathcal{F} \colon \mathcal{D}(\mathbb{Q}_p^n)
\xrightarrow{\sim} \mathcal{D}(\mathbb{Q}_p^n)$ for the canonical LF topology. -/
noncomputable def bruhatFourierCLE : BruhatTestFunction p n ≃L[ℂ] BruhatTestFunction p n :=
  let e : BruhatTestFunction p n ≃ₗ[ℂ] BruhatTestFunction p n :=
    { toFun := fun φ ↦ ⟨padicFourier p n φ, padicFourier_mem_localSchwartz p n φ.mem_localSchwartz⟩
      invFun := fun ψ ↦
        ⟨padicInvFourier p n ψ, padicInvFourier_mem_localSchwartz p n ψ.mem_localSchwartz⟩
      map_add' := fun φ ψ ↦ BruhatTestFunction.ext
        (congr_fun (padicFourier_add p n φ.mem_localSchwartz ψ.mem_localSchwartz))
      map_smul' := fun c φ ↦ BruhatTestFunction.ext (congr_fun (padicFourier_smul p n c φ))
      left_inv := fun φ ↦ BruhatTestFunction.ext
        (congr_fun (padicInvFourier_padicFourier p n φ.mem_localSchwartz))
      right_inv := fun ψ ↦ BruhatTestFunction.ext
        (congr_fun (padicFourier_padicInvFourier p n ψ.mem_localSchwartz)) }
  ⟨e, BruhatTestFunction.continuous_of_linear p n e.toLinearMap,
    BruhatTestFunction.continuous_of_linear p n e.symm.toLinearMap⟩
/-- Underlying function of `bruhatFourierCLE p n φ` is `padicFourier p n φ`. -/
@[simp, grind =] theorem coe_bruhatFourierCLE (φ : BruhatTestFunction p n) :
    (bruhatFourierCLE p n φ : (Fin n → ℚ_[p]) → ℂ) = padicFourier p n φ := rfl
/-- Pointwise evaluation of `bruhatFourierCLE`. -/
theorem bruhatFourierCLE_apply (φ : BruhatTestFunction p n) (y : Fin n → ℚ_[p]) :
    bruhatFourierCLE p n φ y = padicFourier p n φ y := rfl
/-- Underlying function of `(bruhatFourierCLE p n).symm ψ` is `padicInvFourier p n ψ`. -/
@[simp, grind =] theorem coe_bruhatFourierCLE_symm (ψ : BruhatTestFunction p n) :
    ((bruhatFourierCLE p n).symm ψ : (Fin n → ℚ_[p]) → ℂ) = padicInvFourier p n ψ := rfl
/-- Pointwise evaluation of `(bruhatFourierCLE p n).symm`. -/
theorem bruhatFourierCLE_symm_apply (ψ : BruhatTestFunction p n) (x : Fin n → ℚ_[p]) :
    (bruhatFourierCLE p n).symm ψ x = padicInvFourier p n ψ x := rfl
/-- Continuous linear Fourier isomorphism $\mathcal{F} \colon \Phi(\mathbb{Q}_p^n)
\xrightarrow{\sim} \Psi(\mathbb{Q}_p^n)$ between Lizorkin and punctured test spaces. -/
noncomputable def lizorkinFourierCLE :
    LizorkinTestFunction p n ≃L[ℂ] PuncturedTestFunction p n :=
  let e : LizorkinTestFunction p n ≃ₗ[ℂ] PuncturedTestFunction p n :=
    { toFun := fun φ ↦ ⟨bruhatFourierCLE p n φ.1, by
        rw [mem_puncturedSubmodule_iff, bruhatFourierCLE_apply, padicFourier_zero]
        exact (mem_lizorkinSubmodule_iff p n).mp φ.2⟩
      invFun := fun ψ ↦ ⟨(bruhatFourierCLE p n).symm ψ.1, by
        rw [mem_lizorkinSubmodule_iff]; simp_rw [bruhatFourierCLE_symm_apply, padicInvFourier_def]
        rw [integral_neg_eq_self, ← padicFourier_zero p n (padicFourier p n ψ.1),
          padicFourier_padicFourier p n ψ.1.mem_localSchwartz, neg_zero]
        exact (mem_puncturedSubmodule_iff p n).mp ψ.2⟩
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext ((bruhatFourierCLE p n).map_add φ₁.1 φ₂.1)
      map_smul' := fun c φ ↦ Subtype.ext ((bruhatFourierCLE p n).map_smul c φ.1)
      left_inv := fun φ ↦ Subtype.ext ((bruhatFourierCLE p n).left_inv φ.1)
      right_inv := fun ψ ↦ Subtype.ext ((bruhatFourierCLE p n).right_inv ψ.1) }
  ⟨e, LizorkinTestFunction.continuous_of_linear p n e.toLinearMap,
    PuncturedTestFunction.continuous_of_linear p n e.symm.toLinearMap⟩
/-- Evaluation of `lizorkinFourierCLE`. -/
@[simp, grind =] theorem lizorkinFourierCLE_apply (φ : LizorkinTestFunction p n) :
    (lizorkinFourierCLE p n φ : BruhatTestFunction p n) = bruhatFourierCLE p n φ.1 := rfl
/-- Evaluation of `(lizorkinFourierCLE p n).symm`. -/
@[simp, grind =] theorem lizorkinFourierCLE_symm_apply (ψ : PuncturedTestFunction p n) :
    ((lizorkinFourierCLE p n).symm ψ : BruhatTestFunction p n) =
      (bruhatFourierCLE p n).symm ψ.1 := rfl
/-- Distributional Fourier automorphism $\mathcal{F} \colon \mathcal{D}'(\mathbb{Q}_p^n)
\xrightarrow{\sim} \mathcal{D}'(\mathbb{Q}_p^n)$ for the strong dual topology. -/
noncomputable def bruhatDistribFourier :
    BruhatDistribution p n ≃L[ℂ] BruhatDistribution p n :=
  { ContinuousLinearMap.precomp ℂ (bruhatFourierCLE p n).toContinuousLinearMap with
    invFun := ContinuousLinearMap.precomp ℂ (bruhatFourierCLE p n).symm.toContinuousLinearMap
    left_inv := fun T ↦ by ext φ; simp
    right_inv := fun T ↦ by ext φ; simp
    continuous_toFun := (ContinuousLinearMap.precomp ℂ _).continuous
    continuous_invFun := (ContinuousLinearMap.precomp ℂ _).continuous }
/-- Evaluation of `bruhatDistribFourier`. -/
@[simp, grind =] theorem bruhatDistribFourier_apply (T : BruhatDistribution p n)
    (φ : BruhatTestFunction p n) : bruhatDistribFourier p n T φ = T (bruhatFourierCLE p n φ) := rfl
/-- Evaluation of `(bruhatDistribFourier p n).symm`. -/
@[simp, grind =] theorem bruhatDistribFourier_symm_apply (T : BruhatDistribution p n)
    (φ : BruhatTestFunction p n) :
    (bruhatDistribFourier p n).symm T φ = T ((bruhatFourierCLE p n).symm φ) := rfl
/-- Distributional Fourier isomorphism $\mathcal{F} \colon \Psi'(\mathbb{Q}_p^n)
\xrightarrow{\sim} \Phi'(\mathbb{Q}_p^n)$ for the strong dual topologies. -/
noncomputable def puncturedToLizorkinDistribFourier :
    PuncturedDistribution p n ≃L[ℂ] LizorkinDistribution p n :=
  { ContinuousLinearMap.precomp ℂ (lizorkinFourierCLE p n).toContinuousLinearMap with
    invFun := ContinuousLinearMap.precomp ℂ (lizorkinFourierCLE p n).symm.toContinuousLinearMap
    left_inv := fun S ↦ by ext ψ; simp
    right_inv := fun T ↦ by ext φ; simp
    continuous_toFun := (ContinuousLinearMap.precomp ℂ _).continuous
    continuous_invFun := (ContinuousLinearMap.precomp ℂ _).continuous }
/-- Evaluation of `puncturedToLizorkinDistribFourier`. -/
@[simp, grind =] theorem puncturedToLizorkinDistribFourier_apply (S : PuncturedDistribution p n)
    (φ : LizorkinTestFunction p n) :
    puncturedToLizorkinDistribFourier p n S φ = S (lizorkinFourierCLE p n φ) := rfl
/-- Evaluation of `(puncturedToLizorkinDistribFourier p n).symm`. -/
@[simp, grind =] theorem puncturedToLizorkinDistribFourier_symm_apply
    (T : LizorkinDistribution p n) (ψ : PuncturedTestFunction p n) :
    (puncturedToLizorkinDistribFourier p n).symm T ψ = T ((lizorkinFourierCLE p n).symm ψ) := rfl
/-- Distributional inverse Fourier isomorphism $\mathcal{F}^{-1} \colon \Phi'(\mathbb{Q}_p^n)
\xrightarrow{\sim} \Psi'(\mathbb{Q}_p^n)$ for the strong dual topologies. -/
noncomputable def lizorkinToPuncturedDistribInvFourier :
    LizorkinDistribution p n ≃L[ℂ] PuncturedDistribution p n :=
  (puncturedToLizorkinDistribFourier p n).symm
/-- Evaluation of `lizorkinToPuncturedDistribInvFourier`. -/
@[simp, grind =] theorem lizorkinToPuncturedDistribInvFourier_apply (T : LizorkinDistribution p n)
    (ψ : PuncturedTestFunction p n) :
    lizorkinToPuncturedDistribInvFourier p n T ψ = T ((lizorkinFourierCLE p n).symm ψ) := rfl
/-- Evaluation of `(lizorkinToPuncturedDistribInvFourier p n).symm`. -/
@[simp, grind =] theorem lizorkinToPuncturedDistribInvFourier_symm_apply
    (S : PuncturedDistribution p n) (φ : LizorkinTestFunction p n) :
    (lizorkinToPuncturedDistribInvFourier p n).symm S φ = S (lizorkinFourierCLE p n φ) := rfl
/-- Compatibility of distributional and $L^1$ Fourier transforms: for every
$f \in L^1(\mathbb{Q}_p^n, \mu_p^n)$, $\mathcal{F}\Lambda_f = \Lambda_{\mathcal{F}f}$ in
$\mathcal{D}'(\mathbb{Q}_p^n)$. -/
theorem bruhatDistribFourier_regular {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) :
    bruhatDistribFourier p n (regularBruhatDistrib p n hf.locallyIntegrable) =
      regularBruhatDistrib p n (locallyIntegrable_padicFourier p n hf) := by
  ext φ; rw [bruhatDistribFourier_apply, regularBruhatDistrib_apply, regularBruhatDistrib_apply]
  have hψ_cont : Continuous (padicCanonicalAddChar p) :=
    (isSmoothUnitaryAddChar_iff.mp (isSmoothUnitaryAddChar_padicCanonicalAddChar p)).1
  have hdot : Continuous (fun q : (Fin n → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ padicDot q.1 q.2) := by
    simp_rw [padicDot_def]; fun_prop
  let F : (Fin n → ℚ_[p]) → (Fin n → ℚ_[p]) → ℂ :=
    fun x y ↦ f x * φ y * padicCanonicalAddChar p (padicDot x y)
  have hF_int : Integrable (Function.uncurry F) ((padicAddHaar p n).prod (padicAddHaar p n)) :=
    Integrable.mono' (hf.norm.mul_prod φ.integrable.norm)
      ((hf.aestronglyMeasurable.comp_fst.mul φ.continuous.aestronglyMeasurable.comp_snd).mul
        (hψ_cont.comp hdot).aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ by
        dsimp only [Function.uncurry, F]; rw [norm_mul, norm_mul, (isSmoothUnitaryAddChar_iff.mp
          (isSmoothUnitaryAddChar_padicCanonicalAddChar p)).2.1, mul_one])
  have hL : ∫ x, f x * bruhatFourierCLE p n φ x ∂(padicAddHaar p n) =
      ∫ x, ∫ y, F x y ∂(padicAddHaar p n) ∂(padicAddHaar p n) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      change f x * padicFourier p n φ x = _
      rw [padicFourier_def, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only [F]; rw [padicDot_comm y x]; ring))
  have hR : ∫ y, padicFourier p n f y * φ y ∂(padicAddHaar p n) =
      ∫ y, ∫ x, F x y ∂(padicAddHaar p n) ∂(padicAddHaar p n) :=
    integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [padicFourier_def, ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [F]; ring))
  rw [hL, hR, integral_integral_swap hF_int]
/-- **Annihilator of $\Phi(\mathbb{Q}_p^n)$ in $\mathcal{D}'(\mathbb{Q}_p^n)$**: a distribution
$T \in \mathcal{D}'(\mathbb{Q}_p^n)$ vanishes on $\Phi(\mathbb{Q}_p^n)$ if and only if
$T = c\,\mu_p^n$ for some scalar $c \in \mathbb{C}$. -/
theorem bruhatDistrib_eq_zero_on_lizorkin_iff (T : BruhatDistribution p n) :
    (∀ φ : LizorkinTestFunction p n, T φ = 0) ↔
      ∃ c : ℂ, ∀ φ : BruhatTestFunction p n, T φ = c * ∫ x, φ x ∂(padicAddHaar p n) := by
  refine ⟨fun hT ↦ ⟨T (bruhatUnitBallIndicator p n), fun φ ↦ ?_⟩, fun ⟨c, hc⟩ φ ↦ ?_⟩
  · conv_lhs => rw [bruhat_eq_lizorkin_add_unitBall p n φ]
    rw [map_add, map_smul, hT (bruhatToLizorkinProj p n φ), zero_add, smul_eq_mul, mul_comm]
  · rw [hc φ.1, (mem_lizorkinSubmodule_iff p n).mp φ.2, mul_zero]
/-- **Annihilator of $\Phi(\mathbb{Q}_p^n)$ on bounded locally constant functions**: if
$f \colon \mathbb{Q}_p^n \to \mathbb{C}$ is locally constant and bounded and satisfies
$\int_{\mathbb{Q}_p^n} f(x)\,\varphi(x)\,d\mu_p^n(x) = 0$ for all
$\varphi \in \Phi(\mathbb{Q}_p^n)$, then $f$ is constant on $\mathbb{Q}_p^n$. -/
theorem eq_const_of_integral_mul_zero_on_lizorkin {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : IsLocallyConstant f) (hbdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (hzero : ∀ φ : LizorkinTestFunction p n,
      ∫ x, f x * φ.1 x ∂(padicAddHaar p n) = 0) :
    ∀ x y : Fin n → ℚ_[p], f x = f y := by
  obtain ⟨C, hC⟩ := hbdd
  have hf_lp : MemLp f ⊤ (padicAddHaar p n) :=
    memLp_top_of_bound hf.continuous.aestronglyMeasurable C (Eventually.of_forall hC)
  obtain ⟨c, hc⟩ := (bruhatDistrib_eq_zero_on_lizorkin_iff p n
    (regularBruhatDistrib p n (hf_lp.locallyIntegrable le_top))).mp fun φ ↦ by
      rw [regularBruhatDistrib_apply]; exact hzero φ
  have hval (z : Fin n → ℚ_[p]) : f z = c := by
    obtain ⟨m, hm⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero
      ((continuous_const_add z).continuousAt.preimage_mem_nhds
        (by rw [add_zero]; exact hf.eventually_eq z))
    have hTφ := hc (bruhatCosetIndicator p n z (-m))
    rw [regularBruhatDistrib_apply] at hTφ
    have hmeas : MeasurableSet (z +ᵥ padicBall p n (-m)) :=
      ((isOpen_padicBall p n (-m)).vadd z).measurableSet
    have hvol : (padicAddHaar p n).real (z +ᵥ padicBall p n (-m)) =
        (p : ℝ) ^ ((n : ℤ) * (-m)) := by
      rw [measureReal_def, measure_vadd, ← measureReal_def, padicAddHaar_real_padicBall]
    have hind : (fun w : Fin n → ℚ_[p] ↦ f w * bruhatCosetIndicator p n z (-m) w) =
        (z +ᵥ padicBall p n (-m)).indicator (fun _ ↦ f z) := by
      ext w; rw [bruhatCosetIndicator_apply]
      by_cases hw : w ∈ z +ᵥ padicBall p n (-m)
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, mul_one]
        rcases mem_vadd_set.mp hw with ⟨u, hu, huw⟩; rw [vadd_eq_add] at huw
        rw [padicBall_eq_localLatticeBox, neg_neg] at hu; rw [← huw]; exact hm hu
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, mul_zero]
    have hcoset_int : ∫ w, bruhatCosetIndicator p n z (-m) w ∂(padicAddHaar p n) =
        Complex.ofReal ((p : ℝ) ^ ((n : ℤ) * (-m))) := by
      simp_rw [bruhatCosetIndicator_apply]
      rw [integral_indicator_const _ hmeas, hvol, Complex.real_smul, mul_one]
    rw [hind, integral_indicator_const _ hmeas, hvol, Complex.real_smul,
      hcoset_int] at hTφ
    rw [mul_comm c] at hTφ
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _).ne') hTφ
  intro x y; rw [hval x, hval y]

end PadicDistributions

/-! ### Concrete $2$-adic Non-Vacuity and Base-Case Witnesses -/

section PadicTwoWitnesses
/-- **Concrete $2$-adic witness (three-case sphere character integral):** on $\mathbb{Q}_2^2$,
integrating $\psi_2(\langle x, \xi \rangle)$ over $S_2^2(1)$ yields $3$ at $\xi = 0$, $-1$ at
$\xi = (1, 1)$ ($\|\xi\| = 1$), and $0$ at $\xi = (2^{-1}, 2^{-1})$ ($\|\xi\| = 2$). -/
theorem integral_padicSphere_two_witness :
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    (∫ x in padicSphere 2 2 1, padicCanonicalAddChar 2 (padicDot x 0) ∂(padicAddHaar 2 2) = 3) ∧
    (∫ x in padicSphere 2 2 1,
      padicCanonicalAddChar 2 (padicDot x (fun _ : Fin 2 ↦ (1 : ℚ_[2]))) ∂(padicAddHaar 2 2) =
      -1) ∧
    (∫ x in padicSphere 2 2 1,
      padicCanonicalAddChar 2 (padicDot x (fun _ : Fin 2 ↦ (2 : ℚ_[2])⁻¹)) ∂(padicAddHaar 2 2) =
      0) := by
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_padicSphere_padicCanonicalAddChar_of_le 2 2 (by decide) 1 (by simp)]; norm_num
  · rw [integral_padicSphere_padicCanonicalAddChar_of_eq 2 2 (by decide) 1
      (by rw [pi_norm_const, norm_one]; norm_num)]; norm_num
  · exact integral_padicSphere_padicCanonicalAddChar_of_ge 2 2 (by decide) 1
      (by rw [pi_norm_const, norm_inv, show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) from rfl,
        Padic.norm_p]; norm_num)

private lemma padicFourier_ballIndicator {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] (n : ℕ) (γ : ℤ) (ξ : Fin n → ℚ_[p]) :
    padicFourier p n (bruhatBallIndicator p n γ) ξ =
      ((p : ℝ) ^ ((n : ℤ) * γ) : ℂ) *
        (padicBall p n (-γ)).indicator (fun _ ↦ (1 : ℂ)) ξ :=
  padicFourier_indicator_padicBall p n γ ξ

private noncomputable def lizorkinScaleWitness (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] : LizorkinTestFunction p 1 :=
  ⟨bruhatUnitBallIndicator p 1 - (p : ℂ) • bruhatBallIndicator p 1 (-1), by
    rw [mem_lizorkinSubmodule_iff]
    change ∫ x, (bruhatUnitBallIndicator p 1 x -
      (p : ℂ) * bruhatBallIndicator p 1 (-1) x) ∂(padicAddHaar p 1) = 0
    rw [integral_sub (bruhatUnitBallIndicator p 1).integrable
      ((bruhatBallIndicator p 1 (-1)).integrable.const_mul (p : ℂ)),
      integral_bruhatUnitBallIndicator, integral_const_mul,
      show (bruhatBallIndicator p 1 (-1) : (Fin 1 → ℚ_[p]) → ℂ) =
        (padicBall p 1 (-1)).indicator (fun _ ↦ 1) from rfl,
      integral_indicator_const _ (measurableSet_padicBall p 1 (-1)), Complex.real_smul, mul_one,
      padicAddHaar_real_padicBall]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    push_cast; simp [hp0]⟩
/-- **Concrete $2$-adic witness (Lizorkin/punctured Fourier isomorphism):** on $\mathbb{Q}_2^1$,
$\varphi_1 = \mathbf{1}_{\mathbb{Z}_2} - 2\,\mathbf{1}_{2\mathbb{Z}_2}$ is a nonzero element of
$\Phi(\mathbb{Q}_2^1)$ whose Fourier transform under `lizorkinFourierCLE 2 1` is a nonzero
element of $\Psi(\mathbb{Q}_2^1)$ inverting back to $\varphi_1$. -/
theorem lizorkin_punctured_fourier_witness_two :
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    ∃ φ : LizorkinTestFunction 2 1,
      φ.1 ≠ 0 ∧ (lizorkinFourierCLE 2 1 φ).1 ≠ 0 ∧ (lizorkinFourierCLE 2 1 φ).1 0 = 0 ∧
      (lizorkinFourierCLE 2 1).symm (lizorkinFourierCLE 2 1 φ) = φ := by
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  let φ : LizorkinTestFunction 2 1 := lizorkinScaleWitness 2
  refine ⟨φ, fun h0 ↦ ?_, fun h0 ↦ ?_,
    (mem_puncturedSubmodule_iff 2 1).mp (lizorkinFourierCLE 2 1 φ).2,
    (lizorkinFourierCLE 2 1).left_inv φ⟩
  · have hval := congr_arg (fun f : BruhatTestFunction 2 1 ↦ f 0) h0
    simp [φ, lizorkinScaleWitness] at hval; norm_num at hval
  · let y : Fin 1 → ℚ_[2] := fun _ ↦ (2 : ℚ_[2])⁻¹
    have hval := congr_arg (fun f : BruhatTestFunction 2 1 ↦ f y) h0
    rw [lizorkinFourierCLE_apply, bruhatFourierCLE_apply] at hval
    have hF : padicFourier 2 1 φ.1 y =
        padicFourier 2 1 (bruhatUnitBallIndicator 2 1) y -
          (2 : ℂ) * padicFourier 2 1 (bruhatBallIndicator 2 1 (-1)) y := by
      change padicFourier 2 1 ((bruhatUnitBallIndicator 2 1 : (Fin 1 → ℚ_[2]) → ℂ) -
        (2 : ℂ) • (bruhatBallIndicator 2 1 (-1) : (Fin 1 → ℚ_[2]) → ℂ)) y = _
      rw [padicFourier_sub 2 1 (bruhatUnitBallIndicator 2 1).mem_localSchwartz
        ((localSchwartz _).smul_mem 2 (bruhatBallIndicator 2 1 (-1)).mem_localSchwartz),
        padicFourier_smul]; rfl
    have hy_norm : ‖y‖ = 2 := by
      rw [pi_norm_const, norm_inv, show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) from rfl, Padic.norm_p]
      norm_num
    rw [hF, bruhatUnitBallIndicator_def, padicFourier_ballIndicator, padicFourier_ballIndicator,
      Set.indicator_of_notMem (by
        simpa using (show y ∉ padicBall 2 1 0 by rw [mem_padicBall_iff, hy_norm]; norm_num)),
      Set.indicator_of_mem (by
        simpa using (show y ∈ padicBall 2 1 1 by rw [mem_padicBall_iff, hy_norm]; norm_num)),
      BruhatTestFunction.zero_apply] at hval
    norm_num at hval
/-- **Concrete $2$-adic witness (annihilator of $\Phi(\mathbb{Q}_2^1)$):** on $\mathbb{Q}_2^1$, the
Dirac mass $\delta_0$ does not annihilate $\Phi(\mathbb{Q}_2^1)$, whereas the regular distribution
$\Lambda_3$ of the constant function $3$ annihilates $\Phi(\mathbb{Q}_2^1)$ and satisfies
$\Lambda_3(\varphi) = 3 \int_{\mathbb{Q}_2^1} \varphi$. -/
theorem bruhatDistrib_annihilator_witness_two :
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    (¬ ∀ φ : LizorkinTestFunction 2 1, bruhatEvalZeroCLM 2 1 φ.1 = 0) ∧
    (∀ φ : LizorkinTestFunction 2 1,
      regularBruhatDistrib 2 1 (continuous_const (y := (3 : ℂ))).locallyIntegrable φ.1 = 0) ∧
    (∀ φ : BruhatTestFunction 2 1,
      regularBruhatDistrib 2 1 (continuous_const (y := (3 : ℂ))).locallyIntegrable φ =
        3 * ∫ x, φ x ∂(padicAddHaar 2 1)) := by
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  refine ⟨fun hzero ↦ ?_, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have h0 := hzero (lizorkinScaleWitness 2); simp [lizorkinScaleWitness] at h0; norm_num at h0
  · rw [regularBruhatDistrib_apply, integral_const_mul,
      (mem_lizorkinSubmodule_iff 2 1).mp φ.2, mul_zero]
  · rw [regularBruhatDistrib_apply, integral_const_mul]

end PadicTwoWitnesses

end PadicAnalysis
