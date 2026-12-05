module

public import PaperLib.Analysis.PrimitiveEquations.SlabGeometry
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Domain Sobolev Spaces, Weak Primitive Equation Operators, and Periodic Velocity Solutions

Canonical domain Sobolev predicates $H^k(\Omega)$ and $H_0^k(\Omega)$, squared graph norms, weak
partial derivatives, composite velocity/gradient norms, weak anisotropic primitive equation
operators, and periodic strong velocity solutions built on `TauCeti.Wkp` and `wkp0Submodule`.

## Main declarations

* `MemDomainHk`, `MemDomainH0k`, `domainHkNormSq`, `weakPartialDeriv`,
  `MemDomainHk.weakPartialDeriv_mem`, `domainHkNormSq_weakPartialDeriv_le`,
  `not_memDomainH0k_one_const_of_isBounded_nonempty`.
* `MemHorizHk`, `MemHorizH01`, `MemPeriodicDomainHk`, `MemPeriodicHorizHk`, `horizHkNormSq`,
  `scalarGradHkNormSq`, `horizGradHkNormSq`, `diffusiveGradHkNormSq`, `scaledVelHkNormSq`,
  `scaledVelGradHkNormSq`.
* `weakHorizDiv`, `weakBaroclinicVertVel`, `setIntegral_sq_verticalAntideriv_cylSlab_le`,
  `weakAnisotropicLaplacian`, `weakAnisotropicGradInner`, `horizAnisotropicGradSq`,
  `horizCoriolisVec`, `weakConvect3D`, `peHorizMomentumResidual`.
* `IsAdmissiblePeriodicVelocityInit`, `IsPeriodicPEVelocityStrongSolution`.
-/

@[expose] public section
noncomputable section
namespace TauCeti.PDE

open MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

/-! ### 1. Canonical domain Sobolev spaces on `TauCeti.Wkp` -/

section DomainSobolev

/-- Membership $u \in H^k(\Omega)$ represented directly by `TauCeti.Wkp volume ⟨Ω, hΩ⟩ 2 k`. -/
def MemDomainHk (Ω : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∃ (hΩ : IsOpen Ω) (U : Wkp volume ⟨Ω, hΩ⟩ 2 k),
    (Wkp.value k U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] u

/-- Zero-boundary membership $u \in H_0^k(\Omega)$ via `TauCeti.wkp0Submodule`. -/
def MemDomainH0k (Ω : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∃ (hΩ : IsOpen Ω) (U : Wkp volume ⟨Ω, hΩ⟩ 2 k), U ∈ wkp0Submodule volume ⟨Ω, hΩ⟩ 2 k ∧
    (Wkp.value k U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] u

section
variable {Ω : Set (EuclideanSpace ℝ (Fin 3))} {k : ℕ} {u v : EuclideanSpace ℝ (Fin 3) → ℝ}
/-- Characterization of `MemDomainHk` via a `Wkp` representative matching $u$ a.e. on $\Omega$. -/
@[simp, grind =] theorem memDomainHk_iff : MemDomainHk Ω k u ↔
    ∃ (hΩ : IsOpen Ω) (U : Wkp volume ⟨Ω, hΩ⟩ 2 k),
      (Wkp.value k U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] u := Iff.rfl

/-- Characterization of `MemDomainH0k` via a `wkp0Submodule` representative matching $u$ a.e. on
$\Omega$. -/
@[simp, grind =] theorem memDomainH0k_iff : MemDomainH0k Ω k u ↔
    ∃ (hΩ : IsOpen Ω) (U : Wkp volume ⟨Ω, hΩ⟩ 2 k), U ∈ wkp0Submodule volume ⟨Ω, hΩ⟩ 2 k ∧
      (Wkp.value k U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] u := Iff.rfl

/-- Characterization of `MemDomainHk` when $\Omega$ is already known to be open. -/
theorem memDomainHk_iff_of_isOpen (hΩ : IsOpen Ω) : MemDomainHk Ω k u ↔
    ∃ U : Wkp volume ⟨Ω, hΩ⟩ 2 k,
      (Wkp.value k U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] u :=
  ⟨fun ⟨_, U, hU⟩ ↦ ⟨U, hU⟩, fun ⟨U, hU⟩ ↦ ⟨hΩ, U, hU⟩⟩

/-- Characterization of `MemDomainH0k` when $\Omega$ is already known to be open. -/
theorem memDomainH0k_iff_of_isOpen (hΩ : IsOpen Ω) : MemDomainH0k Ω k u ↔
    ∃ U : Wkp volume ⟨Ω, hΩ⟩ 2 k, U ∈ wkp0Submodule volume ⟨Ω, hΩ⟩ 2 k ∧
      (Wkp.value k U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] u :=
  ⟨fun ⟨_, U, hU⟩ ↦ ⟨U, hU⟩, fun ⟨U, hU⟩ ↦ ⟨hΩ, U, hU⟩⟩

/-- Inclusion $H_0^k(\Omega) \subseteq H^k(\Omega)$. -/
theorem MemDomainH0k.memDomainHk (hu : MemDomainH0k Ω k u) : MemDomainHk Ω k u :=
  let ⟨hΩ, U, _, hU⟩ := hu; ⟨hΩ, U, hU⟩

/-- Any witness of `MemDomainHk Ω k u` certifies that $\Omega$ is open. -/
theorem MemDomainHk.isOpen (hu : MemDomainHk Ω k u) : IsOpen Ω := hu.1

/-- Almost-everywhere congruence of `MemDomainHk` on $\Omega$. -/
theorem MemDomainHk.congr_ae (hu : MemDomainHk Ω k u) (huv : u =ᵐ[volume.restrict Ω] v) :
    MemDomainHk Ω k v := let ⟨hΩ, U, hU⟩ := hu; ⟨hΩ, U, hU.trans huv⟩

/-- Almost-everywhere congruence of `MemDomainH0k` on $\Omega$. -/
theorem MemDomainH0k.congr_ae (hu : MemDomainH0k Ω k u) (huv : u =ᵐ[volume.restrict Ω] v) :
    MemDomainH0k Ω k v := let ⟨hΩ, U, hU0, hU⟩ := hu; ⟨hΩ, U, hU0, hU.trans huv⟩

private lemma exists_lowerOrder_le {Omega : Opens (EuclideanSpace ℝ (Fin 3))} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (U : Wkp volume Omega 2 k₂) :
    ∃ V : Wkp volume Omega 2 k₁, Wkp.value k₁ V = Wkp.value k₂ U ∧ ‖V‖ ≤ ‖U‖ := by
  induction hk with
  | refl => exact ⟨U, rfl, le_rfl⟩
  | @step m _ ih => obtain ⟨V, hV, hN⟩ := ih (Wkp.lowerOrder m U); exact
      ⟨V, hV.trans (Wkp.value_succ m U).symm, hN.trans (Wkp.norm_lowerOrder_le m U)⟩

/-- Sobolev order monotonicity: $k_1 \le k_2$ gives $H^{k_2}(\Omega) \subseteq H^{k_1}(\Omega)$. -/
theorem MemDomainHk.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hu : MemDomainHk Ω k₂ u) :
    MemDomainHk Ω k₁ u :=
  let ⟨hΩ, U, hU⟩ := hu; let ⟨V, hV, _⟩ := exists_lowerOrder_le hk U; ⟨hΩ, V, by rwa [hV]⟩

/-- Closure of $H^k(\Omega)$ under pointwise addition. -/
theorem MemDomainHk.add (hu : MemDomainHk Ω k u) (hv : MemDomainHk Ω k v) :
    MemDomainHk Ω k (u + v) := let ⟨hΩ, U, hU⟩ := hu; let ⟨_, V, hV⟩ := hv
  ⟨hΩ, U + V, by rw [Wkp.value_add]; exact (Lp.coeFn_add _ _).trans (hU.add hV)⟩

/-- Closure of $H^k(\Omega)$ under real scalar multiplication. -/
theorem MemDomainHk.smul (c : ℝ) (hu : MemDomainHk Ω k u) : MemDomainHk Ω k (c • u) :=
  let ⟨hΩ, U, hU⟩ := hu
  ⟨hΩ, c • U, by rw [Wkp.value_smul]; exact (Lp.coeFn_smul c _).trans (hU.const_smul c)⟩

/-- Closure of $H^k(\Omega)$ under pointwise negation. -/
theorem MemDomainHk.neg (hu : MemDomainHk Ω k u) : MemDomainHk Ω k (-u) := by
  rw [show -u = (-1 : ℝ) • u by ext x; simp]; exact hu.smul (-1)

/-- Closure of $H^k(\Omega)$ under pointwise subtraction. -/
theorem MemDomainHk.sub (hu : MemDomainHk Ω k u) (hv : MemDomainHk Ω k v) :
    MemDomainHk Ω k (u - v) := by rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- The zero function belongs to $H^k(\Omega)$ on every open set $\Omega$. -/
theorem memDomainHk_zero_fun (hΩ : IsOpen Ω) (k : ℕ) : MemDomainHk Ω k 0 :=
  ⟨hΩ, 0, by rw [← Wkp.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _⟩

/-- The zero function belongs to $H_0^k(\Omega)$ on every open set $\Omega$. -/
theorem memDomainH0k_zero_fun (hΩ : IsOpen Ω) (k : ℕ) : MemDomainH0k Ω k 0 :=
  ⟨hΩ, 0, Submodule.zero_mem _, by rw [← Wkp.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _⟩

/-- Order-zero Sobolev membership $H^0(\Omega)$ coincides with $L^2(\Omega)$ on open $\Omega$. -/
theorem memDomainHk_zero_iff_memLp (hΩ : IsOpen Ω) :
    MemDomainHk Ω 0 u ↔ MemLp u 2 (volume.restrict Ω) :=
  ⟨fun ⟨_, U, hU⟩ ↦ (Lp.memLp (Wkp.value 0 U)).ae_eq hU,
   fun hu ↦ ⟨hΩ, hu.toLp u, by simpa only [Wkp.value_zero] using hu.coeFn_toLp⟩⟩

/-- Every globally smooth function belongs to $H^k(\Omega)$ on any bounded open $\Omega$. -/
theorem memDomainHk_of_contDiff_of_isBounded (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (k : ℕ) (hu : ContDiff ℝ ∞ u) : MemDomainHk Ω k u :=
  let ⟨U, hU⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := ⟨Ω, hΩ⟩) (p := 2) k isOpen_univ (hu.contDiffOn.of_le (by simp))
    hbdd.isCompact_closure subset_closure (subset_univ _); ⟨hΩ, U, hU⟩

/-- Every smooth function compactly supported inside an open set $\Omega$ belongs to
$H_0^k(\Omega)$. -/
theorem memDomainH0k_of_contDiff_hasCompactSupport (hΩ : IsOpen Ω) (k : ℕ)
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    MemDomainH0k Ω k u :=
  let phi : 𝓓((⟨Ω, hΩ⟩ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) := ⟨u, hu, hcs, hsub⟩
  ⟨hΩ, Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k phi,
    Wkp.ofTestFunctionₗ_mem_wkp0Submodule k phi, by
      rw [Wkp.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae (mu := volume) 2 phi⟩
end

/-- Squared $H^k(\Omega)$ graph norm $\|u\|_{H^k(\Omega)}^2$ on `TauCeti.Wkp` ($0$ outside). -/
def domainHkNormSq (Ω : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ := by
  classical exact if h : MemDomainHk Ω k u then
    ‖Classical.choose (Classical.choose_spec (memDomainHk_iff.mp h))‖ ^ 2 else 0
section
variable (Ω : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
/-- Definitional unfolding of `domainHkNormSq`. -/
theorem domainHkNormSq_def : domainHkNormSq Ω k u = by
    classical exact if h : MemDomainHk Ω k u then
      ‖Classical.choose (Classical.choose_spec (memDomainHk_iff.mp h))‖ ^ 2 else 0 := rfl

/-- Nonnegativity of `domainHkNormSq`. -/
theorem domainHkNormSq_nonneg : 0 ≤ domainHkNormSq Ω k u := by
  classical rw [domainHkNormSq_def]; split_ifs; exacts [sq_nonneg _, le_rfl]
end
section
variable {Ω : Set (EuclideanSpace ℝ (Fin 3))} {k : ℕ} {u v : EuclideanSpace ℝ (Fin 3) → ℝ}
/-- Totalized junk-value guard: `domainHkNormSq Ω k u = 0` whenever $u \notin H^k(\Omega)$. -/
theorem domainHkNormSq_of_not_memDomainHk (hu : ¬ MemDomainHk Ω k u) :
    domainHkNormSq Ω k u = 0 := by classical rw [domainHkNormSq_def]; simp only [hu, ↓reduceDIte]

/-- Identification of `domainHkNormSq Ω k u` with $\|U\|^2$ for any `Wkp` representative $U$. -/
theorem domainHkNormSq_eq_norm_sq {hΩ : IsOpen Ω} (U : Wkp volume ⟨Ω, hΩ⟩ 2 k)
    (hU : (Wkp.value k U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] u) :
    domainHkNormSq Ω k u = ‖U‖ ^ 2 := by
  classical have hm : MemDomainHk Ω k u := ⟨hΩ, U, hU⟩
  rw [domainHkNormSq_def]; simp only [hm, ↓reduceDIte]
  exact congrArg (fun W : Wkp volume ⟨Ω, hΩ⟩ 2 k ↦ ‖W‖ ^ 2) <| Wkp.ext k (Lp.ext
    ((Classical.choose_spec (Classical.choose_spec (memDomainHk_iff.mp hm))).trans hU.symm))

/-- Almost-everywhere congruence of `domainHkNormSq` on $\Omega$. -/
theorem domainHkNormSq_congr_ae (huv : u =ᵐ[volume.restrict Ω] v) :
    domainHkNormSq Ω k u = domainHkNormSq Ω k v := by
  by_cases hu : MemDomainHk Ω k u
  · obtain ⟨_, U, hU⟩ := hu; rw [domainHkNormSq_eq_norm_sq U hU,
      domainHkNormSq_eq_norm_sq U (hU.trans huv)]
  · exact (domainHkNormSq_of_not_memDomainHk hu).trans
      (domainHkNormSq_of_not_memDomainHk fun hv ↦ hu (hv.congr_ae huv.symm)).symm

/-- The squared $H^k(\Omega)$ norm of the zero function vanishes. -/
@[simp] theorem domainHkNormSq_zero_fun (Ω : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ) :
    domainHkNormSq Ω k 0 = 0 := by
  by_cases hΩ : IsOpen Ω
  · rw [domainHkNormSq_eq_norm_sq (hΩ := hΩ) 0 (by
      rw [← Wkp.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _)]; simp
  · exact domainHkNormSq_of_not_memDomainHk fun h ↦ hΩ h.isOpen

/-- Order monotonicity $\|u\|_{H^{k_1}(\Omega)}^2 \le \|u\|_{H^{k_2}(\Omega)}^2$ for $k_1 \le k_2$
and $u \in H^{k_2}(\Omega)$. -/
theorem domainHkNormSq_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hu : MemDomainHk Ω k₂ u) :
    domainHkNormSq Ω k₁ u ≤ domainHkNormSq Ω k₂ u := by
  obtain ⟨_, U, hU⟩ := hu; obtain ⟨V, hV, hN⟩ := exists_lowerOrder_le hk U
  rw [domainHkNormSq_eq_norm_sq V (by rwa [hV]), domainHkNormSq_eq_norm_sq U hU]
  exact pow_le_pow_left₀ (norm_nonneg _) hN 2

/-- Quadratic scaling $\|c u\|_{H^k(\Omega)}^2 = c^2 \|u\|_{H^k(\Omega)}^2$. -/
theorem domainHkNormSq_smul (c : ℝ) :
    domainHkNormSq Ω k (c • u) = c ^ 2 * domainHkNormSq Ω k u := by
  by_cases hc : c = 0
  · subst hc; simp [zero_smul]
  · by_cases hu : MemDomainHk Ω k u
    · obtain ⟨_, U, hU⟩ := hu; rw [domainHkNormSq_eq_norm_sq U hU, domainHkNormSq_eq_norm_sq
        (c • U) (by rw [Wkp.value_smul]; exact (Lp.coeFn_smul c _).trans (hU.const_smul c)),
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    · rw [domainHkNormSq_of_not_memDomainHk hu,
        domainHkNormSq_of_not_memDomainHk fun h ↦ hu (by simpa [hc] using h.smul c⁻¹), mul_zero]

/-- Invariance of `domainHkNormSq` under negation. -/
@[simp] theorem domainHkNormSq_neg : domainHkNormSq Ω k (-u) = domainHkNormSq Ω k u := by
  rw [show -u = (-1 : ℝ) • u by ext x; simp, domainHkNormSq_smul]; norm_num

/-- Quasi-triangle inequality $\|u + v\|_{H^k}^2 \le 2\|u\|_{H^k}^2 + 2\|v\|_{H^k}^2$ on
$H^k(\Omega)$. -/
theorem domainHkNormSq_add_le (hu : MemDomainHk Ω k u) (hv : MemDomainHk Ω k v) :
    domainHkNormSq Ω k (u + v) ≤ 2 * domainHkNormSq Ω k u + 2 * domainHkNormSq Ω k v := by
  obtain ⟨_, U, hU⟩ := hu; obtain ⟨_, V, hV⟩ := hv
  rw [domainHkNormSq_eq_norm_sq U hU, domainHkNormSq_eq_norm_sq V hV, domainHkNormSq_eq_norm_sq
    (U + V) (by rw [Wkp.value_add]; exact (Lp.coeFn_add _ _).trans (hU.add hV))]
  nlinarith [pow_le_pow_left₀ (norm_nonneg (U + V)) (norm_add_le U V) 2, sq_nonneg (‖U‖ - ‖V‖)]

/-- At order $k = 0$, `domainHkNormSq Ω 0 u` equals the $L^2(\Omega)$ integral
$\int_\Omega u(x)^2\,dx$ for $u \in L^2(\Omega)$ on open $\Omega$. -/
theorem domainHkNormSq_zero_eq_setIntegral_sq (hΩ : IsOpen Ω)
    (hu : MemLp u 2 (volume.restrict Ω)) : domainHkNormSq Ω 0 u = ∫ x in Ω, u x ^ 2 := by
  rw [domainHkNormSq_eq_norm_sq (hΩ := hΩ) (U := (hu.toLp u : Wkp volume ⟨Ω, hΩ⟩ 2 0))
    (by simpa only [Wkp.value_zero] using hu.coeFn_toLp), ← real_inner_self_eq_norm_sq,
    L2.inner_def]
  exact integral_congr_ae (hu.coeFn_toLp.mono fun _ hx ↦ by
    dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx])
end

/-- Representative weak coordinate partial derivative $\partial_j u$ on $\Omega$ ($0$ outside). -/
def weakPartialDeriv (Ω : Set (EuclideanSpace ℝ (Fin 3))) (j : Fin 3)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ := by
  classical exact if h : MemDomainHk Ω 1 u then
    ⇑((EuclideanSpace.proj (𝕜 := ℝ) j).compLp (Wkp.iteratedGradient 0
      (Classical.choose (Classical.choose_spec (memDomainHk_iff.mp h))))) else 0
section
variable {Ω : Set (EuclideanSpace ℝ (Fin 3))} {u v w : EuclideanSpace ℝ (Fin 3) → ℝ}
/-- Definitional unfolding of `weakPartialDeriv`. -/
theorem weakPartialDeriv_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (j : Fin 3)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) : weakPartialDeriv Ω j u = by
    classical exact if h : MemDomainHk Ω 1 u then
      ⇑((EuclideanSpace.proj (𝕜 := ℝ) j).compLp (Wkp.iteratedGradient 0
        (Classical.choose (Classical.choose_spec (memDomainHk_iff.mp h))))) else 0 := rfl

/-- Totalized junk-value guard: `weakPartialDeriv Ω j u = 0` whenever $u \notin H^1(\Omega)$. -/
theorem weakPartialDeriv_of_not_memDomainHk (j : Fin 3) (hu : ¬ MemDomainHk Ω 1 u) :
    weakPartialDeriv Ω j u = 0 := by
  classical rw [weakPartialDeriv_def]; simp only [hu, ↓reduceDIte]

private lemma weakPartialDeriv_ae_eq_iteratedGradient {hΩ : IsOpen Ω} (j : Fin 3)
    (U : Wkp volume ⟨Ω, hΩ⟩ 2 1)
    (hU : (Wkp.value 1 U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] u) :
    weakPartialDeriv Ω j u =ᵐ[volume.restrict Ω] fun x ↦ Wkp.iteratedGradient 0 U x j := by
  classical have hm : MemDomainHk Ω 1 u := ⟨hΩ, U, hU⟩
  rw [weakPartialDeriv_def]; simp only [hm, ↓reduceDIte]
  rw [congrArg (fun W : Wkp volume ⟨Ω, hΩ⟩ 2 1 ↦ ⇑((EuclideanSpace.proj (𝕜 := ℝ) j).compLp
    (Wkp.iteratedGradient 0 W))) (Wkp.ext 1 (Lp.ext ((Classical.choose_spec (Classical.choose_spec
      (memDomainHk_iff.mp hm))).trans hU.symm)))]
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLp (Wkp.iteratedGradient 0 U)

/-- Identification of `weakPartialDeriv Ω j u` with the $j$-th coordinate of `W1p.gradient U`
a.e. on $\Omega$. -/
theorem weakPartialDeriv_ae_eq_gradient {hΩ : IsOpen Ω} (j : Fin 3) (U : W1p volume ⟨Ω, hΩ⟩ 2)
    (hU : (W1p.value U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] u) :
    weakPartialDeriv Ω j u =ᵐ[volume.restrict Ω] fun x ↦ W1p.gradient U x j := by
  let U' : Wkp volume ⟨Ω, hΩ⟩ 2 1 := U
  have hg := weakPartialDeriv_ae_eq_iteratedGradient j U' (u := u)
    (by rw [Wkp.value_one U']; exact hU)
  rw [Wkp.iteratedGradient_zero U'] at hg; exact hg

private lemma proj_eq_inner_single (j : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    y j = ⟪y, EuclideanSpace.single j (1 : ℝ)⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; fin_cases j <;> simp

/-- Uniqueness a.e. of `weakPartialDeriv Ω j u` against any distributional directional derivative
along $e_j$. -/
theorem weakPartialDeriv_ae_eq_of_hasWeakLineDerivOn {hΩ : IsOpen Ω} (j : Fin 3)
    (hu : MemDomainHk Ω 1 u)
    (hw : HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ u w (EuclideanSpace.single j 1)) :
    weakPartialDeriv Ω j u =ᵐ[volume.restrict Ω] w := by
  obtain ⟨U, hU⟩ := (memDomainHk_iff_of_isOpen hΩ).mp hu
  exact (weakPartialDeriv_ae_eq_iteratedGradient j U hU).trans <|
    (((Wkp.hasWeakFDerivOn_value U).hasWeakLineDerivOn (EuclideanSpace.single j 1)
      |>.congr_ae hU).congr_ae_deriv (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; rw [innerSL_apply_apply, proj_eq_inner_single])).ae_eq hw

/-- Almost-everywhere congruence of `weakPartialDeriv` on $\Omega$. -/
theorem weakPartialDeriv_congr_ae (j : Fin 3) (huv : u =ᵐ[volume.restrict Ω] v) :
    weakPartialDeriv Ω j u = weakPartialDeriv Ω j v := by
  classical by_cases hu : MemDomainHk Ω 1 u
  · have hv : MemDomainHk Ω 1 v := hu.congr_ae huv
    rw [weakPartialDeriv_def, weakPartialDeriv_def]; simp only [hu, hv, ↓reduceDIte]
    exact congrArg (fun W : Wkp volume ⟨Ω, hu.isOpen⟩ 2 1 ↦
      ⇑((EuclideanSpace.proj (𝕜 := ℝ) j).compLp (Wkp.iteratedGradient 0 W))) <|
      Wkp.ext 1 (Lp.ext (((Classical.choose_spec (Classical.choose_spec
        (memDomainHk_iff.mp hu))).trans huv).trans
        (Classical.choose_spec (Classical.choose_spec (memDomainHk_iff.mp hv))).symm))
  · exact (weakPartialDeriv_of_not_memDomainHk j hu).trans
      (weakPartialDeriv_of_not_memDomainHk j fun hv ↦ hu (hv.congr_ae huv.symm)).symm

/-- The weak partial derivative of the zero function vanishes a.e. on $\Omega$. -/
theorem weakPartialDeriv_zero_ae (Ω : Set (EuclideanSpace ℝ (Fin 3))) (j : Fin 3) :
    weakPartialDeriv Ω j 0 =ᵐ[volume.restrict Ω] 0 := by
  by_cases hΩ : IsOpen Ω
  · exact (weakPartialDeriv_ae_eq_iteratedGradient j (0 : Wkp volume ⟨Ω, hΩ⟩ 2 1) (by
      rw [← Wkp.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _)).trans
      ((by rw [← Wkp.iteratedGradientL_apply, map_zero]; exact Lp.coeFn_zero _ 2 _ :
        (Wkp.iteratedGradient 0 (0 : Wkp volume ⟨Ω, hΩ⟩ 2 1) : _ → _) =ᵐ[volume.restrict Ω] 0).mono
        fun _ hx ↦ by dsimp only; rw [hx]; simp)
  · rw [weakPartialDeriv_of_not_memDomainHk j fun h ↦ hΩ h.isOpen]

/-- For globally smooth $u$ on bounded open $\Omega$, `weakPartialDeriv Ω j u` agrees a.e. with
the classical directional Fréchet derivative $Du(x)(e_j)$. -/
theorem weakPartialDeriv_eq_fderiv_ae_of_contDiff (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (j : Fin 3) (hu : ContDiff ℝ ∞ u) : weakPartialDeriv Ω j u =ᵐ[volume.restrict Ω]
      fun x ↦ fderiv ℝ u x (EuclideanSpace.single j 1) := by
  obtain ⟨U, hU⟩ :=
    (memDomainHk_iff_of_isOpen hΩ).mp (memDomainHk_of_contDiff_of_isBounded hΩ hbdd 1 hu)
  exact (weakPartialDeriv_ae_eq_iteratedGradient j U hU).trans
    ((Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 U (hu.contDiffOn.of_le (by simp)) hU).mono
      fun _ hx ↦ by dsimp only; rw [hx, iteratedGradientChain_zero, proj_eq_inner_single,
        gradient, InnerProductSpace.toDual_symm_apply])

/-- On any bounded open $\Omega$, the weak partial derivative of a constant vanishes a.e. -/
theorem weakPartialDeriv_const_ae_zero (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (j : Fin 3) (c : ℝ) : weakPartialDeriv Ω j (fun _ ↦ c) =ᵐ[volume.restrict Ω] 0 :=
  (weakPartialDeriv_eq_fderiv_ae_of_contDiff hΩ hbdd j contDiff_const).trans
    (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- Almost-everywhere additivity of `weakPartialDeriv` on $H^1(\Omega)$. -/
theorem weakPartialDeriv_add_ae (j : Fin 3) (hu : MemDomainHk Ω 1 u) (hv : MemDomainHk Ω 1 v) :
    weakPartialDeriv Ω j (u + v) =ᵐ[volume.restrict Ω]
      weakPartialDeriv Ω j u + weakPartialDeriv Ω j v := by
  obtain ⟨U, hU⟩ := (memDomainHk_iff_of_isOpen hu.isOpen).mp hu
  obtain ⟨V, hV⟩ := (memDomainHk_iff_of_isOpen hu.isOpen).mp hv
  have hadd : Wkp.iteratedGradient 0 (U + V) =
      Wkp.iteratedGradient 0 U + Wkp.iteratedGradient 0 V := by
    rw [← Wkp.iteratedGradientL_apply, ← Wkp.iteratedGradientL_apply,
      ← Wkp.iteratedGradientL_apply, map_add]
  filter_upwards [weakPartialDeriv_ae_eq_iteratedGradient j (U + V) (u := u + v) (by
    rw [Wkp.value_add]; exact (Lp.coeFn_add _ _).trans (hU.add hV)),
    weakPartialDeriv_ae_eq_iteratedGradient j U hU, weakPartialDeriv_ae_eq_iteratedGradient j V hV,
    (by rw [hadd]; exact Lp.coeFn_add _ _ : (Wkp.iteratedGradient 0 (U + V) : _ → _)
      =ᵐ[volume.restrict Ω] Wkp.iteratedGradient 0 U + Wkp.iteratedGradient 0 V)]
    with _ hxUV hxU hxV hxg; rw [hxUV, hxg, Pi.add_apply, PiLp.add_apply, Pi.add_apply, hxU, hxV]

/-- Almost-everywhere scalar homogeneity of `weakPartialDeriv` on $H^1(\Omega)$. -/
theorem weakPartialDeriv_smul_ae (j : Fin 3) (c : ℝ) (hu : MemDomainHk Ω 1 u) :
    weakPartialDeriv Ω j (c • u) =ᵐ[volume.restrict Ω] c • weakPartialDeriv Ω j u := by
  obtain ⟨U, hU⟩ := (memDomainHk_iff_of_isOpen hu.isOpen).mp hu
  have hsm : Wkp.iteratedGradient 0 (c • U) = c • Wkp.iteratedGradient 0 U := by
    rw [← Wkp.iteratedGradientL_apply, ← Wkp.iteratedGradientL_apply, map_smul]
  filter_upwards [weakPartialDeriv_ae_eq_iteratedGradient j (c • U) (u := c • u) (by
    rw [Wkp.value_smul]; exact (Lp.coeFn_smul c _).trans (hU.const_smul c)),
    weakPartialDeriv_ae_eq_iteratedGradient j U hU,
    (by rw [hsm]; exact Lp.coeFn_smul c _ : (Wkp.iteratedGradient 0 (c • U) : _ → _)
      =ᵐ[volume.restrict Ω] c • Wkp.iteratedGradient 0 U)] with _ hxcU hxU hxg
  rw [hxcU, hxg, Pi.smul_apply, PiLp.smul_apply, Pi.smul_apply, hxU]

/-- Almost-everywhere subtractivity of `weakPartialDeriv` on $H^1(\Omega)$. -/
theorem weakPartialDeriv_sub_ae (j : Fin 3) (hu : MemDomainHk Ω 1 u) (hv : MemDomainHk Ω 1 v) :
    weakPartialDeriv Ω j (u - v) =ᵐ[volume.restrict Ω]
      weakPartialDeriv Ω j u - weakPartialDeriv Ω j v := by
  rw [show u - v = u + (-1 : ℝ) • v by ext x; simp [sub_eq_add_neg]]
  filter_upwards [weakPartialDeriv_add_ae j hu (hv.smul (-1)), weakPartialDeriv_smul_ae j (-1) hv]
    with _ h1 h2; rw [h1, Pi.add_apply, Pi.sub_apply, h2, Pi.smul_apply, neg_one_smul,
    sub_eq_add_neg]

section
open ContinuousLinearMap Wkp
private def dirContractL (v : EuclideanSpace ℝ (Fin 3)) :
    (m : ℕ) → IteratedGradient (EuclideanSpace ℝ (Fin 3)) (m + 1) →L[ℝ]
      IteratedGradient (EuclideanSpace ℝ (Fin 3)) m
  | 0 => LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ adjoint A v, map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp }
  | m + 1 => compL ℝ (EuclideanSpace ℝ (Fin 3)) _ _ (dirContractL v m)

private lemma opNorm_dirContractL_le (v : EuclideanSpace ℝ (Fin 3)) :
    ∀ m : ℕ, ‖dirContractL v m‖ ≤ ‖v‖
  | 0 => opNorm_le_bound _ (norm_nonneg v) fun A ↦
      (le_opNorm (adjoint A) v).trans (by rw [LinearIsometryEquiv.norm_map, mul_comm])
  | m + 1 => opNorm_le_bound _ (norm_nonneg v) fun A ↦ (opNorm_comp_le (dirContractL v m) A).trans
      (mul_le_mul_of_nonneg_right (opNorm_dirContractL_le v m) (norm_nonneg A))

private lemma norm_compLp_dirContractL_le {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ 1) (m : ℕ)
    (f : Lp (IteratedGradient (EuclideanSpace ℝ (Fin 3)) (m + 1)) 2 μ) :
    ‖(dirContractL v m).compLp f‖ ≤ ‖f‖ := ((dirContractL v m).norm_compLp_le f).trans <|
  mul_le_of_le_one_left (norm_nonneg f) ((opNorm_dirContractL_le v m).trans hv)

private lemma hasWeakLineDerivOn_innerSL {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
    (v : EuclideanSpace ℝ (Fin 3)) (U : Wkp volume Omega 2 1) :
    HasWeakLineDerivOn volume Omega (value 1 U) ((innerSL ℝ v).compLp (iteratedGradient 0 U)) v :=
  ((hasWeakFDerivOn_value U).hasWeakLineDerivOn v).congr_ae_deriv <|
    ((innerSL ℝ v).coeFn_compLp _).mono fun _ hx ↦ by
      dsimp only; rw [hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]

private lemma norm_compLp_innerSL_le {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ 1) (U : Wkp volume Omega 2 1) :
    ‖(innerSL ℝ v).compLp (iteratedGradient 0 U)‖ ≤ ‖U‖ :=
  ((innerSL ℝ v).norm_compLp_le _).trans <| (mul_le_of_le_one_left (norm_nonneg _) <|
    (opNorm_le_bound _ (norm_nonneg v) fun x ↦ by
      rw [innerSL_apply_apply]; exact norm_inner_le_norm v x).trans hv).trans
    (norm_iteratedGradient_le 0 U)

private lemma exists_wkp_dirDeriv_norm_le {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ 1) :
    ∀ (k : ℕ) (U : Wkp volume Omega 2 (k + 1)), ∃ D : Wkp volume Omega 2 k,
      HasWeakLineDerivOn volume Omega (value (k + 1) U) (value k D) v ∧ ‖D‖ ≤ ‖U‖ ∧
      ∀ m (hm : k = m + 1), iteratedGradient m (hm ▸ D) =
        (dirContractL v m).compLp (iteratedGradient (m + 1) (hm ▸ U))
  | 0, U => ⟨(innerSL ℝ v).compLp (iteratedGradient 0 U),
      by simpa only [value_zero] using hasWeakLineDerivOn_innerSL v U,
      norm_compLp_innerSL_le hv U, fun _ hm ↦ by cases hm⟩
  | 1, U => by
    let U₁ := lowerOrder 1 U; let dVal := (innerSL ℝ v).compLp (iteratedGradient 0 U₁)
    let dGrad := (dirContractL v 0).compLp (iteratedGradient 1 U)
    have hd : HasWeakFDerivOn volume Omega dVal (fun x ↦ innerSL ℝ (dGrad x)) :=
      (((hasWeakFDerivOn_iteratedGradient 0 U).clm_comp (innerSL ℝ v)).congr_ae
        (Filter.EventuallyEq.symm ((innerSL ℝ v).coeFn_compLp _))).congr_ae_deriv <|
        ((dirContractL v 0).coeFn_compLp (iteratedGradient 1 U)).mono fun _ hx ↦ by
          ext h; dsimp only [dGrad]; rw [hx, innerSL_apply_apply, comp_apply, innerSL_apply_apply]
          exact (adjoint_inner_left _ h v).symm
    let D : Wkp volume Omega 2 1 := W1p.mk dVal dGrad hd
    refine ⟨D, by rw [value_one D, W1p.value_mk, value_succ]; exact hasWeakLineDerivOn_innerSL v U₁,
      le_of_sq_le_sq ?_ (norm_nonneg U), fun m hm ↦ ?_⟩
    · rw [norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 D,
        norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 U,
        lowerOrder_zero D, iteratedGradient_zero D, W1p.value_mk, W1p.gradient_mk]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_compLp_innerSL_le hv U₁) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_compLp_dirContractL_le hv 0 _) 2)
    · cases hm; exact (iteratedGradient_zero D).trans (W1p.gradient_mk _ _ hd)
  | m + 2, U => by
    obtain ⟨D, hDline, hDnorm, hDgrad⟩ :=
      exists_wkp_dirDeriv_norm_le hv (m + 1) (lowerOrder (m + 2) U)
    let Dhigh := (dirContractL v (m + 1)).compLp (iteratedGradient (m + 2) U)
    have hweak : HasWeakFDerivOn volume Omega (iteratedGradient m D) Dhigh := by
      rw [hDgrad m rfl]
      exact (((hasWeakFDerivOn_iteratedGradient (m + 1) U).clm_comp (dirContractL v m)).congr_ae
        (Filter.EventuallyEq.symm ((dirContractL v m).coeFn_compLp _))).congr_ae_deriv <|
        ((dirContractL v (m + 1)).coeFn_compLp _).mono fun _ hx ↦ by rw [hx]; rfl
    let D' : Wkp volume Omega 2 (m + 2) := Wkp.mk m D Dhigh hweak
    refine ⟨D', by rw [value_mk, value_succ (m + 2) U]; exact hDline,
      le_of_sq_le_sq ?_ (norm_nonneg U), fun m' hm' ↦ ?_⟩
    · rw [norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (m + 1) D',
        norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (m + 2) U,
        lowerOrder_mk, iteratedGradient_mk]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hDnorm 2)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_compLp_dirContractL_le hv (m + 1) _) 2)
    · injection hm' with hm''; subst hm''; exact iteratedGradient_mk m D Dhigh hweak
end
private lemma weakPartialDeriv_mem_and_norm_le {k : ℕ} (j : Fin 3)
    (hu : MemDomainHk Ω (k + 1) u) : MemDomainHk Ω k (weakPartialDeriv Ω j u) ∧
      domainHkNormSq Ω k (weakPartialDeriv Ω j u) ≤ domainHkNormSq Ω (k + 1) u := by
  obtain ⟨hΩ, U, hU⟩ := hu; obtain ⟨D, hDline, hDnorm, -⟩ :=
    exists_wkp_dirDeriv_norm_le (v := EuclideanSpace.single j (1 : ℝ)) (by simp) k U
  have hDae : (Wkp.value k D : _ → ℝ) =ᵐ[volume.restrict Ω] weakPartialDeriv Ω j u :=
    (weakPartialDeriv_ae_eq_of_hasWeakLineDerivOn j
      (MemDomainHk.mono (by omega : 1 ≤ k + 1) ⟨hΩ, U, hU⟩) (hDline.congr_ae hU)).symm
  refine ⟨⟨hΩ, D, hDae⟩, ?_⟩; rw [domainHkNormSq_eq_norm_sq D hDae, domainHkNormSq_eq_norm_sq U hU]
  exact pow_le_pow_left₀ (norm_nonneg _) hDnorm 2

/-- If $u \in H^{k+1}(\Omega)$, then every weak partial $\partial_j u$ lies in $H^k(\Omega)$. -/
theorem MemDomainHk.weakPartialDeriv_mem {k : ℕ} (j : Fin 3) (hu : MemDomainHk Ω (k + 1) u) :
    MemDomainHk Ω k (weakPartialDeriv Ω j u) := (weakPartialDeriv_mem_and_norm_le j hu).1

/-- If $u \in H^{k+1}(\Omega)$, then $\|\partial_j u\|_{H^k(\Omega)}^2 \le \|u\|_{H^{k+1}}^2$. -/
theorem domainHkNormSq_weakPartialDeriv_le {k : ℕ} (j : Fin 3) (hu : MemDomainHk Ω (k + 1) u) :
    domainHkNormSq Ω k (weakPartialDeriv Ω j u) ≤ domainHkNormSq Ω (k + 1) u :=
  (weakPartialDeriv_mem_and_norm_le j hu).2
end

/-- Poincaré sharpness: on bounded nonempty open $\Omega \subseteq \mathbb{R}^3$, no nonzero
constant belongs to $H_0^1(\Omega)$. -/
theorem not_memDomainH0k_one_const_of_isBounded_nonempty {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) {c : ℝ} (hc : c ≠ 0) :
    ¬ MemDomainH0k Ω 1 (fun _ ↦ c) := fun h ↦ by
  obtain ⟨U, hU0, hUval⟩ := (memDomainH0k_iff_of_isOpen hΩ).mp h
  let U₁ : W1p volume ⟨Ω, hΩ⟩ 2 := U; obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : _)
  have hpoinc := W1p.norm_value_le_mul_norm_gradient_of_subset_ball (Omega := ⟨Ω, hΩ⟩) hR
    ((SetLike.ext_iff.mp (wkp0Submodule_one (mu := volume) (Omega := ⟨Ω, hΩ⟩) (p := 2)) U).mp hU0)
  have hg : W1p.gradient U₁ = 0 := Lp.ext <| by
    have hcl := Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 U contDiffOn_const hUval
    rw [Wkp.iteratedGradient_zero U] at hcl
    filter_upwards [hcl, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict Ω)]
      with _ hx h0; rw [hx, iteratedGradientChain_zero, h0]; simp [gradient]
  rw [hg, norm_zero, mul_zero] at hpoinc
  have h0 : (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c) =ᵐ[volume.restrict Ω] 0 :=
    (show (W1p.value U₁ : _ → ℝ) =ᵐ[volume.restrict Ω] fun _ ↦ c by
      rw [← Wkp.value_one U]; exact hUval).symm.trans
      (by rw [norm_le_zero_iff.mp hpoinc]; exact Lp.coeFn_zero ℝ 2 _)
  have : Filter.NeBot (ae (volume.restrict Ω)) :=
    ae_neBot.mpr (by simp [Measure.restrict_eq_zero, (hΩ.measure_pos volume hne).ne'])
  obtain ⟨_, hx⟩ := h0.exists; exact hc hx

/-- Non-vacuity witness: a nonzero smooth bump in $H_0^k$ of `periodicBox 1 1 1`. -/
theorem exists_memDomainH0k_periodicBox (k : ℕ) : ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
    ¬ (u =ᵐ[volume.restrict (periodicBox 1 1 1)] 0) ∧ MemDomainH0k (periodicBox 1 1 1) k u := by
  have hΩ := isOpen_periodicBox 1 1 1
  obtain ⟨x, hx⟩ := nonempty_periodicBox zero_lt_one zero_lt_one zero_lt_one
  obtain ⟨g, hgs, hgc, hg, _, hgx⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hΩ.mem_nhds hx)
  let phi : 𝓓(periodicBoxOpens 1 1 1, ℝ) := ⟨g, hg, hgc, hgs⟩
  refine ⟨g, fun hae ↦ ?_, memDomainH0k_of_contDiff_hasCompactSupport hΩ k hg hgc hgs⟩
  have hgx0 : g x = 0 := congrArg (fun q : 𝓓(periodicBoxOpens 1 1 1, ℝ) ↦ q x) <|
    testFunctionLp_injective (nu := volume) 2 <| Lp.ext <| Filter.EventuallyEq.trans
      (Filter.EventuallyEq.trans (testFunctionLp_apply_ae 2 phi) hae)
      (Filter.EventuallyEq.symm (testFunctionLp_apply_ae 2 (0 : 𝓓(periodicBoxOpens 1 1 1, ℝ))))
  linarith

/-- Non-tautology witness: the constant function $1$ does not belong to $H^k(\mathbb{R}^3)$. -/
theorem not_memDomainHk_univ_const_one (k : ℕ) :
    ¬ MemDomainHk (univ : Set (EuclideanSpace ℝ (Fin 3))) k (fun _ ↦ (1 : ℝ)) := fun h ↦ by
  have h0 := (memDomainHk_zero_iff_memLp isOpen_univ).mp (h.mono (Nat.zero_le k))
  rw [Measure.restrict_univ] at h0; have hint := h0.integrable_sq
  simp only [one_pow, integrable_const_iff, one_ne_zero, false_or] at hint
  have hlt : volume (univ : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ := hint.measure_univ_lt_top
  simp at hlt

end DomainSobolev

/-! ### 2. Horizontal and periodic Sobolev spaces and composite squared norms -/

section CompositeNorms

/-- Componentwise membership $\mathbf{u}_h \in H^k(\Omega)^2$. -/
def MemHorizHk (Ω : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ)
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i : Fin 2, MemDomainHk Ω k (fun x ↦ uh x i)

/-- Componentwise zero-boundary membership $\mathbf{u}_h \in H_0^1(\Omega)^2$. -/
def MemHorizH01 (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i : Fin 2, MemDomainH0k Ω 1 (fun x ↦ uh x i)

/-- Periodic scalar Sobolev membership on `periodicBox` and `extPeriodicBox`. -/
def MemPeriodicDomainHk (L₁ L₂ h : ℝ) (k : ℕ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  MemDomainHk (periodicBox L₁ L₂ h) k u ∧ MemDomainHk (extPeriodicBox L₁ L₂ h) k u

/-- Periodic horizontal Sobolev membership on `periodicBox` and `extPeriodicBox`. -/
def MemPeriodicHorizHk (L₁ L₂ h : ℝ) (k : ℕ)
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  MemHorizHk (periodicBox L₁ L₂ h) k uh ∧ MemHorizHk (extPeriodicBox L₁ L₂ h) k uh

section
variable {Ω : Set (EuclideanSpace ℝ (Fin 3))} {L₁ L₂ h : ℝ} {k : ℕ}
  {u v : EuclideanSpace ℝ (Fin 3) → ℝ}
  {uh vh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
/-- Characterization of `MemHorizHk` by componentwise membership in $H^k(\Omega)$. -/
@[simp, grind =] theorem memHorizHk_iff :
    MemHorizHk Ω k uh ↔ ∀ i : Fin 2, MemDomainHk Ω k (fun x ↦ uh x i) := Iff.rfl

/-- Characterization of `MemHorizH01` by componentwise membership in $H_0^1(\Omega)$. -/
@[simp, grind =] theorem memHorizH01_iff :
    MemHorizH01 Ω uh ↔ ∀ i : Fin 2, MemDomainH0k Ω 1 (fun x ↦ uh x i) := Iff.rfl

/-- Inclusion $H_0^1(\Omega)^2 \subseteq H^1(\Omega)^2$. -/
theorem MemHorizH01.memHorizHk (hu : MemHorizH01 Ω uh) : MemHorizHk Ω 1 uh :=
  fun i ↦ (hu i).memDomainHk

/-- Sobolev order monotonicity $H^{k_2}(\Omega)^2 \subseteq H^{k_1}(\Omega)^2$ for
$k_1 \le k_2$. -/
theorem MemHorizHk.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hu : MemHorizHk Ω k₂ uh) :
    MemHorizHk Ω k₁ uh := fun i ↦ (hu i).mono hk

/-- Closure of $H^k(\Omega)^2$ under pointwise addition. -/
theorem MemHorizHk.add (hu : MemHorizHk Ω k uh) (hv : MemHorizHk Ω k vh) :
    MemHorizHk Ω k (uh + vh) := fun i ↦ (hu i).add (hv i)

/-- Closure of $H^k(\Omega)^2$ under real scalar multiplication. -/
theorem MemHorizHk.smul (c : ℝ) (hu : MemHorizHk Ω k uh) : MemHorizHk Ω k (c • uh) :=
  fun i ↦ (hu i).smul c

/-- Closure of $H^k(\Omega)^2$ under pointwise subtraction. -/
theorem MemHorizHk.sub (hu : MemHorizHk Ω k uh) (hv : MemHorizHk Ω k vh) :
    MemHorizHk Ω k (uh - vh) := fun i ↦ (hu i).sub (hv i)

/-- Almost-everywhere congruence of `MemHorizHk` on $\Omega$. -/
theorem MemHorizHk.congr_ae (hu : MemHorizHk Ω k uh) (huv : uh =ᵐ[volume.restrict Ω] vh) :
    MemHorizHk Ω k vh :=
  fun i ↦ (hu i).congr_ae (huv.mono fun _ hx ↦ congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) hx)

/-- The zero horizontal vector field belongs to $H^k(\Omega)^2$ on every open set $\Omega$. -/
theorem memHorizHk_zero_fun (hΩ : IsOpen Ω) (k : ℕ) :
    MemHorizHk Ω k (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) :=
  fun _ ↦ memDomainHk_zero_fun hΩ k

/-- The zero horizontal vector field belongs to $H_0^1(\Omega)^2$ on every open set $\Omega$. -/
theorem memHorizH01_zero_fun (hΩ : IsOpen Ω) :
    MemHorizH01 Ω (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) :=
  fun _ ↦ memDomainH0k_zero_fun hΩ 1

/-- Poincaré sharpness: on a bounded nonempty open set $\Omega \subseteq \mathbb{R}^3$, no
nonzero constant horizontal vector field belongs to $H_0^1(\Omega)^2$. -/
theorem not_memHorizH01_const_of_isBounded_nonempty (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) {c : EuclideanSpace ℝ (Fin 2)} (hc : c ≠ 0) :
    ¬ MemHorizH01 Ω (fun _ ↦ c) := fun h ↦ by
  have ⟨i, hi⟩ : ∃ i : Fin 2, c i ≠ 0 := by
    by_contra hall; push Not at hall; exact hc (by ext i; exact hall i)
  exact not_memDomainH0k_one_const_of_isBounded_nonempty hΩ hbdd hne hi (h i)

/-- Characterization of `MemPeriodicDomainHk` by membership on both `periodicBox` and
`extPeriodicBox`. -/
@[simp, grind =] theorem memPeriodicDomainHk_iff : MemPeriodicDomainHk L₁ L₂ h k u ↔
    MemDomainHk (periodicBox L₁ L₂ h) k u ∧ MemDomainHk (extPeriodicBox L₁ L₂ h) k u := Iff.rfl

/-- Sobolev order monotonicity for `MemPeriodicDomainHk`. -/
theorem MemPeriodicDomainHk.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hu : MemPeriodicDomainHk L₁ L₂ h k₂ u) : MemPeriodicDomainHk L₁ L₂ h k₁ u :=
  ⟨hu.1.mono hk, hu.2.mono hk⟩

/-- Closure of `MemPeriodicDomainHk` under pointwise addition. -/
theorem MemPeriodicDomainHk.add (hu : MemPeriodicDomainHk L₁ L₂ h k u)
    (hv : MemPeriodicDomainHk L₁ L₂ h k v) : MemPeriodicDomainHk L₁ L₂ h k (u + v) :=
  ⟨hu.1.add hv.1, hu.2.add hv.2⟩

/-- Closure of `MemPeriodicDomainHk` under real scalar multiplication. -/
theorem MemPeriodicDomainHk.smul (c : ℝ) (hu : MemPeriodicDomainHk L₁ L₂ h k u) :
    MemPeriodicDomainHk L₁ L₂ h k (c • u) := ⟨hu.1.smul c, hu.2.smul c⟩

/-- Closure of `MemPeriodicDomainHk` under pointwise subtraction. -/
theorem MemPeriodicDomainHk.sub (hu : MemPeriodicDomainHk L₁ L₂ h k u)
    (hv : MemPeriodicDomainHk L₁ L₂ h k v) : MemPeriodicDomainHk L₁ L₂ h k (u - v) :=
  ⟨hu.1.sub hv.1, hu.2.sub hv.2⟩

/-- The zero scalar function belongs to `MemPeriodicDomainHk L₁ L₂ h k`. -/
theorem memPeriodicDomainHk_zero_fun (L₁ L₂ h : ℝ) (k : ℕ) :
    MemPeriodicDomainHk L₁ L₂ h k (0 : EuclideanSpace ℝ (Fin 3) → ℝ) :=
  ⟨memDomainHk_zero_fun (isOpen_periodicBox L₁ L₂ h) k,
   memDomainHk_zero_fun (isOpen_extPeriodicBox L₁ L₂ h) k⟩

/-- Every globally smooth scalar function belongs to `MemPeriodicDomainHk L₁ L₂ h k`. -/
theorem memPeriodicDomainHk_of_contDiff (L₁ L₂ h : ℝ) (k : ℕ) (hu : ContDiff ℝ ∞ u) :
    MemPeriodicDomainHk L₁ L₂ h k u :=
  ⟨memDomainHk_of_contDiff_of_isBounded (isOpen_periodicBox L₁ L₂ h)
      (isBounded_periodicBox L₁ L₂ h) k hu,
   memDomainHk_of_contDiff_of_isBounded (isOpen_extPeriodicBox L₁ L₂ h)
      (isBounded_extPeriodicBox L₁ L₂ h) k hu⟩

/-- Characterization of `MemPeriodicHorizHk` by membership on both `periodicBox` and
`extPeriodicBox`. -/
@[simp, grind =] theorem memPeriodicHorizHk_iff : MemPeriodicHorizHk L₁ L₂ h k uh ↔
    MemHorizHk (periodicBox L₁ L₂ h) k uh ∧ MemHorizHk (extPeriodicBox L₁ L₂ h) k uh := Iff.rfl

/-- Sobolev order monotonicity for `MemPeriodicHorizHk`. -/
theorem MemPeriodicHorizHk.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hu : MemPeriodicHorizHk L₁ L₂ h k₂ uh) : MemPeriodicHorizHk L₁ L₂ h k₁ uh :=
  ⟨hu.1.mono hk, hu.2.mono hk⟩

/-- Closure of `MemPeriodicHorizHk` under pointwise addition. -/
theorem MemPeriodicHorizHk.add (hu : MemPeriodicHorizHk L₁ L₂ h k uh)
    (hv : MemPeriodicHorizHk L₁ L₂ h k vh) : MemPeriodicHorizHk L₁ L₂ h k (uh + vh) :=
  ⟨hu.1.add hv.1, hu.2.add hv.2⟩

/-- Closure of `MemPeriodicHorizHk` under real scalar multiplication. -/
theorem MemPeriodicHorizHk.smul (c : ℝ) (hu : MemPeriodicHorizHk L₁ L₂ h k uh) :
    MemPeriodicHorizHk L₁ L₂ h k (c • uh) := ⟨hu.1.smul c, hu.2.smul c⟩

/-- Closure of `MemPeriodicHorizHk` under pointwise subtraction. -/
theorem MemPeriodicHorizHk.sub (hu : MemPeriodicHorizHk L₁ L₂ h k uh)
    (hv : MemPeriodicHorizHk L₁ L₂ h k vh) : MemPeriodicHorizHk L₁ L₂ h k (uh - vh) :=
  ⟨hu.1.sub hv.1, hu.2.sub hv.2⟩

/-- The zero horizontal vector field belongs to `MemPeriodicHorizHk L₁ L₂ h k`. -/
theorem memPeriodicHorizHk_zero_fun (L₁ L₂ h : ℝ) (k : ℕ) :
    MemPeriodicHorizHk L₁ L₂ h k (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) :=
  ⟨memHorizHk_zero_fun (isOpen_periodicBox L₁ L₂ h) k,
   memHorizHk_zero_fun (isOpen_extPeriodicBox L₁ L₂ h) k⟩

/-- Every globally smooth horizontal vector field belongs to `MemPeriodicHorizHk L₁ L₂ h k`. -/
theorem memPeriodicHorizHk_of_contDiff (L₁ L₂ h : ℝ) (k : ℕ)
    (hu : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ uh x i)) : MemPeriodicHorizHk L₁ L₂ h k uh :=
  ⟨fun i ↦ (memPeriodicDomainHk_of_contDiff L₁ L₂ h k (hu i)).1,
   fun i ↦ (memPeriodicDomainHk_of_contDiff L₁ L₂ h k (hu i)).2⟩
end

/-- Squared horizontal $H^k(\Omega)^2$ norm $\|\mathbf{u}_h\|_{H^k(\Omega)}^2$. -/
def horizHkNormSq (Ω : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ)
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, domainHkNormSq Ω k (fun x ↦ uh x i)

/-- Squared $H^k(\Omega)$ norm $\|\nabla w\|_{H^k(\Omega)}^2$ of the 3D gradient of $w$. -/
def scalarGradHkNormSq (Ω : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∑ j : Fin 3, domainHkNormSq Ω k (weakPartialDeriv Ω j w)

/-- Squared $H^k(\Omega)$ norm $\|\nabla \mathbf{u}_h\|_{H^k(\Omega)}^2$. -/
def horizGradHkNormSq (Ω : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ)
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, scalarGradHkNormSq Ω k (fun x ↦ uh x i)

/-- Squared diffusive gradient $H^k$ norm $\|\partial_2 c\|_{H^k}^2 + \|\partial_3 c\|_{H^k}^2$. -/
def diffusiveGradHkNormSq (Ω : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ)
    (c : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  domainHkNormSq Ω k (weakPartialDeriv Ω 1 c) + domainHkNormSq Ω k (weakPartialDeriv Ω 2 c)

/-- Aspect-ratio-scaled squared velocity norm $\|(\mathbf{u}_h, \varepsilon u_3)\|_{H^k}^2$. -/
def scaledVelHkNormSq (Ω : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ) (ε : ℝ)
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3 : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  horizHkNormSq Ω k uh + domainHkNormSq Ω k (ε • u3)

/-- Aspect-ratio-scaled squared velocity-gradient norm
$\|\nabla(\mathbf{u}_h, \varepsilon u_3)\|_{H^k}^2$. -/
def scaledVelGradHkNormSq (Ω : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ) (ε : ℝ)
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3 : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  horizGradHkNormSq Ω k uh + scalarGradHkNormSq Ω k (ε • u3)

section
variable (Ω : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ) (ε : ℝ)
  (w c u3 : EuclideanSpace ℝ (Fin 3) → ℝ)
  (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
/-- Definitional unfolding of `horizHkNormSq`. -/
theorem horizHkNormSq_def :
    horizHkNormSq Ω k uh = ∑ i : Fin 2, domainHkNormSq Ω k (fun x ↦ uh x i) := rfl

/-- Expanded two-component formula for `horizHkNormSq`. -/
@[simp, grind =] theorem horizHkNormSq_apply : horizHkNormSq Ω k uh =
    domainHkNormSq Ω k (fun x ↦ uh x 0) + domainHkNormSq Ω k (fun x ↦ uh x 1) := Fin.sum_univ_two _

/-- Nonnegativity of `horizHkNormSq`. -/
theorem horizHkNormSq_nonneg : 0 ≤ horizHkNormSq Ω k uh :=
  Finset.sum_nonneg fun _ _ ↦ domainHkNormSq_nonneg Ω k _

/-- Vanishing of `horizHkNormSq` for the zero horizontal vector field. -/
theorem horizHkNormSq_zero :
    horizHkNormSq Ω k (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) = 0 := by
  rw [horizHkNormSq_apply]; change domainHkNormSq Ω k 0 + domainHkNormSq Ω k 0 = 0; simp

/-- Definitional unfolding of `scalarGradHkNormSq`. -/
theorem scalarGradHkNormSq_def :
    scalarGradHkNormSq Ω k w = ∑ j : Fin 3, domainHkNormSq Ω k (weakPartialDeriv Ω j w) := rfl

/-- Expanded three-partial formula for `scalarGradHkNormSq`. -/
@[simp, grind =] theorem scalarGradHkNormSq_apply : scalarGradHkNormSq Ω k w =
    domainHkNormSq Ω k (weakPartialDeriv Ω 0 w) + domainHkNormSq Ω k (weakPartialDeriv Ω 1 w) +
      domainHkNormSq Ω k (weakPartialDeriv Ω 2 w) := by
  simp [scalarGradHkNormSq, Fin.sum_univ_three]

/-- Nonnegativity of `scalarGradHkNormSq`. -/
theorem scalarGradHkNormSq_nonneg : 0 ≤ scalarGradHkNormSq Ω k w :=
  Finset.sum_nonneg fun _ _ ↦ domainHkNormSq_nonneg Ω k _

/-- Vanishing of `scalarGradHkNormSq` for the zero scalar function. -/
theorem scalarGradHkNormSq_zero :
    scalarGradHkNormSq Ω k (0 : EuclideanSpace ℝ (Fin 3) → ℝ) = 0 := by
  rw [scalarGradHkNormSq_apply]; have h (j) : domainHkNormSq Ω k (weakPartialDeriv Ω j 0) = 0 := by
    rw [domainHkNormSq_congr_ae (weakPartialDeriv_zero_ae Ω j), domainHkNormSq_zero_fun]
  rw [h 0, h 1, h 2]; ring

/-- Definitional unfolding of `horizGradHkNormSq`. -/
theorem horizGradHkNormSq_def :
    horizGradHkNormSq Ω k uh = ∑ i : Fin 2, scalarGradHkNormSq Ω k (fun x ↦ uh x i) := rfl

/-- Expanded two-component formula for `horizGradHkNormSq`. -/
@[simp, grind =] theorem horizGradHkNormSq_apply : horizGradHkNormSq Ω k uh =
    scalarGradHkNormSq Ω k (fun x ↦ uh x 0) + scalarGradHkNormSq Ω k (fun x ↦ uh x 1) :=
  Fin.sum_univ_two _

/-- Nonnegativity of `horizGradHkNormSq`. -/
theorem horizGradHkNormSq_nonneg : 0 ≤ horizGradHkNormSq Ω k uh :=
  Finset.sum_nonneg fun _ _ ↦ scalarGradHkNormSq_nonneg Ω k _

/-- Vanishing of `horizGradHkNormSq` for the zero horizontal vector field. -/
theorem horizGradHkNormSq_zero :
    horizGradHkNormSq Ω k (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) = 0 := by
  rw [horizGradHkNormSq_apply]; change scalarGradHkNormSq Ω k 0 + scalarGradHkNormSq Ω k 0 = 0
  rw [scalarGradHkNormSq_zero, add_zero]

/-- Definitional unfolding of `diffusiveGradHkNormSq`. -/
theorem diffusiveGradHkNormSq_def : diffusiveGradHkNormSq Ω k c =
    domainHkNormSq Ω k (weakPartialDeriv Ω 1 c) + domainHkNormSq Ω k (weakPartialDeriv Ω 2 c) := rfl

/-- Evaluation formula for `diffusiveGradHkNormSq`. -/
@[simp, grind =] theorem diffusiveGradHkNormSq_apply : diffusiveGradHkNormSq Ω k c =
    domainHkNormSq Ω k (weakPartialDeriv Ω 1 c) + domainHkNormSq Ω k (weakPartialDeriv Ω 2 c) := rfl

/-- Nonnegativity of `diffusiveGradHkNormSq`. -/
theorem diffusiveGradHkNormSq_nonneg : 0 ≤ diffusiveGradHkNormSq Ω k c :=
  add_nonneg (domainHkNormSq_nonneg Ω k _) (domainHkNormSq_nonneg Ω k _)

/-- Vanishing of `diffusiveGradHkNormSq` for the zero concentration field. -/
theorem diffusiveGradHkNormSq_zero :
    diffusiveGradHkNormSq Ω k (0 : EuclideanSpace ℝ (Fin 3) → ℝ) = 0 := by
  rw [diffusiveGradHkNormSq_apply, domainHkNormSq_congr_ae (weakPartialDeriv_zero_ae Ω 1),
    domainHkNormSq_congr_ae (weakPartialDeriv_zero_ae Ω 2), domainHkNormSq_zero_fun, add_zero]

/-- Definitional unfolding of `scaledVelHkNormSq`. -/
theorem scaledVelHkNormSq_def :
    scaledVelHkNormSq Ω k ε uh u3 = horizHkNormSq Ω k uh + domainHkNormSq Ω k (ε • u3) := rfl

/-- Evaluation formula for `scaledVelHkNormSq`. -/
@[simp, grind =] theorem scaledVelHkNormSq_apply :
    scaledVelHkNormSq Ω k ε uh u3 = horizHkNormSq Ω k uh + domainHkNormSq Ω k (ε • u3) := rfl

/-- Nonnegativity of `scaledVelHkNormSq`. -/
theorem scaledVelHkNormSq_nonneg : 0 ≤ scaledVelHkNormSq Ω k ε uh u3 :=
  add_nonneg (horizHkNormSq_nonneg Ω k uh) (domainHkNormSq_nonneg Ω k _)

/-- Vanishing of `scaledVelHkNormSq` for the zero velocity field. -/
theorem scaledVelHkNormSq_zero :
    scaledVelHkNormSq Ω k ε (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (0 : EuclideanSpace ℝ (Fin 3) → ℝ) = 0 := by
  rw [scaledVelHkNormSq_apply, horizHkNormSq_zero, smul_zero, domainHkNormSq_zero_fun, add_zero]

/-- Definitional unfolding of `scaledVelGradHkNormSq`. -/
theorem scaledVelGradHkNormSq_def : scaledVelGradHkNormSq Ω k ε uh u3 =
    horizGradHkNormSq Ω k uh + scalarGradHkNormSq Ω k (ε • u3) := rfl

/-- Evaluation formula for `scaledVelGradHkNormSq`. -/
@[simp, grind =] theorem scaledVelGradHkNormSq_apply : scaledVelGradHkNormSq Ω k ε uh u3 =
    horizGradHkNormSq Ω k uh + scalarGradHkNormSq Ω k (ε • u3) := rfl

/-- Nonnegativity of `scaledVelGradHkNormSq`. -/
theorem scaledVelGradHkNormSq_nonneg : 0 ≤ scaledVelGradHkNormSq Ω k ε uh u3 :=
  add_nonneg (horizGradHkNormSq_nonneg Ω k uh) (scalarGradHkNormSq_nonneg Ω k _)

/-- Vanishing of `scaledVelGradHkNormSq` for the zero velocity field. -/
theorem scaledVelGradHkNormSq_zero :
    scaledVelGradHkNormSq Ω k ε (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (0 : EuclideanSpace ℝ (Fin 3) → ℝ) = 0 := by
  rw [scaledVelGradHkNormSq_apply, horizGradHkNormSq_zero, smul_zero, scalarGradHkNormSq_zero,
    add_zero]
end
section
variable {Ω : Set (EuclideanSpace ℝ (Fin 3))} {k : ℕ} {ε : ℝ}
  {u v : EuclideanSpace ℝ (Fin 3) → ℝ}
  {uh vh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
/-- Almost-everywhere congruence of `horizHkNormSq` on $\Omega$. -/
theorem horizHkNormSq_congr_ae (huv : uh =ᵐ[volume.restrict Ω] vh) :
    horizHkNormSq Ω k uh = horizHkNormSq Ω k vh := Finset.sum_congr rfl fun i _ ↦
  domainHkNormSq_congr_ae (huv.mono fun _ hx ↦ congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) hx)

/-- Almost-everywhere congruence of `scalarGradHkNormSq` on $\Omega$. -/
theorem scalarGradHkNormSq_congr_ae (huv : u =ᵐ[volume.restrict Ω] v) :
    scalarGradHkNormSq Ω k u = scalarGradHkNormSq Ω k v :=
  Finset.sum_congr rfl fun j _ ↦ by rw [weakPartialDeriv_congr_ae j huv]

/-- Almost-everywhere congruence of `horizGradHkNormSq` on $\Omega$. -/
theorem horizGradHkNormSq_congr_ae (huv : uh =ᵐ[volume.restrict Ω] vh) :
    horizGradHkNormSq Ω k uh = horizGradHkNormSq Ω k vh := Finset.sum_congr rfl fun i _ ↦
  scalarGradHkNormSq_congr_ae
    (huv.mono fun _ hx ↦ congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) hx)

/-- Almost-everywhere congruence of `diffusiveGradHkNormSq` on $\Omega$. -/
theorem diffusiveGradHkNormSq_congr_ae (huv : u =ᵐ[volume.restrict Ω] v) :
    diffusiveGradHkNormSq Ω k u = diffusiveGradHkNormSq Ω k v := by
  simp only [diffusiveGradHkNormSq_apply, weakPartialDeriv_congr_ae 1 huv,
    weakPartialDeriv_congr_ae 2 huv]

/-- Almost-everywhere congruence of `scaledVelHkNormSq` on $\Omega$. -/
theorem scaledVelHkNormSq_congr_ae (huh : uh =ᵐ[volume.restrict Ω] vh)
    (hu3 : u =ᵐ[volume.restrict Ω] v) :
    scaledVelHkNormSq Ω k ε uh u = scaledVelHkNormSq Ω k ε vh v := by
  rw [scaledVelHkNormSq_apply, scaledVelHkNormSq_apply, horizHkNormSq_congr_ae huh,
    domainHkNormSq_congr_ae (hu3.const_smul ε)]

/-- Almost-everywhere congruence of `scaledVelGradHkNormSq` on $\Omega$. -/
theorem scaledVelGradHkNormSq_congr_ae (huh : uh =ᵐ[volume.restrict Ω] vh)
    (hu3 : u =ᵐ[volume.restrict Ω] v) :
    scaledVelGradHkNormSq Ω k ε uh u = scaledVelGradHkNormSq Ω k ε vh v := by
  rw [scaledVelGradHkNormSq_apply, scaledVelGradHkNormSq_apply, horizGradHkNormSq_congr_ae huh,
    scalarGradHkNormSq_congr_ae (hu3.const_smul ε)]
end

end CompositeNorms

/-! ### 3. Weak primitive equation differential and diagnostic operators -/

section WeakOperators

/-- Weak horizontal divergence $\nabla_h \cdot \mathbf{u}_h = \partial_0 u_0 + \partial_1 u_1$. -/
def weakHorizDiv (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  weakPartialDeriv Ω 0 (fun y ↦ uh y 0) x + weakPartialDeriv Ω 1 (fun y ↦ uh y 1) x

/-- Weak baroclinic vertical velocity $-\int_{z_0}^z (\nabla_h \cdot \mathbf{u}_h)\,d\xi$. -/
def weakBaroclinicVertVel (Ω : Set (EuclideanSpace ℝ (Fin 3))) (z₀ : ℝ)
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  - ∫ ξ in z₀..slabVert x, weakHorizDiv Ω uh (slabJoin (slabHoriz x) ξ)

/-- Weak anisotropic viscous Laplacian $\sum_{j=0}^2 \nu_{j+1}\partial_j^2 w$. -/
def weakAnisotropicLaplacian (ν₁ ν₂ ν₃ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ν₁ * weakPartialDeriv Ω 0 (weakPartialDeriv Ω 0 w) x +
    ν₂ * weakPartialDeriv Ω 1 (weakPartialDeriv Ω 1 w) x +
    ν₃ * weakPartialDeriv Ω 2 (weakPartialDeriv Ω 2 w) x

/-- Pointwise anisotropic gradient density $\sum_{j=0}^2 \nu_{j+1}\partial_j u\,\partial_j v$. -/
def weakAnisotropicGradInner (ν₁ ν₂ ν₃ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u v : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ν₁ * weakPartialDeriv Ω 0 u x * weakPartialDeriv Ω 0 v x +
    ν₂ * weakPartialDeriv Ω 1 u x * weakPartialDeriv Ω 1 v x +
    ν₃ * weakPartialDeriv Ω 2 u x * weakPartialDeriv Ω 2 v x

/-- Integrated anisotropic viscous dissipation $\sum_i \int_\Omega |\nabla_\nu u_i|^2$. -/
def horizAnisotropicGradSq (ν₁ ν₂ ν₃ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, ∫ x in Ω, weakAnisotropicGradInner ν₁ ν₂ ν₃ Ω (fun y ↦ uh y i) (fun y ↦ uh y i) x

/-- Horizontal Coriolis vector $b(\mathbf{w}) = (-\gamma w_1, \gamma w_0) \in \mathbb{R}^2$. -/
def horizCoriolisVec (γ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-γ * w 1, γ * w 0]

/-- Weak 3D directional convection $(\mathbf{u} \cdot \nabla) w$. -/
def weakConvect3D (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3 w : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  uh x 0 * weakPartialDeriv Ω 0 w x + uh x 1 * weakPartialDeriv Ω 1 w x +
    u3 x * weakPartialDeriv Ω 2 w x

/-- Pointwise $i$-th horizontal momentum PDE residual for the 3D viscous primitive equations. -/
def peHorizMomentumResidual (ν₁ ν₂ ν₃ γ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (uh dtUh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3 p : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dtUh x i + weakConvect3D Ω uh u3 (fun y ↦ uh y i) x -
    weakAnisotropicLaplacian ν₁ ν₂ ν₃ Ω (fun y ↦ uh y i) x +
    horizCoriolisVec γ (uh x) i + weakPartialDeriv Ω i.castSucc p x

section
variable (ν₁ ν₂ ν₃ γ z₀ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  (uh dtUh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
  (u v w u3 p : EuclideanSpace ℝ (Fin 3) → ℝ)
  (x : EuclideanSpace ℝ (Fin 3)) (wh : EuclideanSpace ℝ (Fin 2))
/-- Pointwise evaluation formula for `weakHorizDiv`. -/
@[simp, grind =] theorem weakHorizDiv_apply : weakHorizDiv Ω uh x =
    weakPartialDeriv Ω 0 (fun y ↦ uh y 0) x + weakPartialDeriv Ω 1 (fun y ↦ uh y 1) x := rfl

/-- Pointwise evaluation formula for `weakBaroclinicVertVel`. -/
@[simp, grind =] theorem weakBaroclinicVertVel_apply : weakBaroclinicVertVel Ω z₀ uh x =
    - ∫ ξ in z₀..slabVert x, weakHorizDiv Ω uh (slabJoin (slabHoriz x) ξ) := rfl

/-- Vanishing of `weakBaroclinicVertVel` at the base level $z = z_0$. -/
@[grind =] theorem weakBaroclinicVertVel_at_base (y : EuclideanSpace ℝ (Fin 2)) :
    weakBaroclinicVertVel Ω z₀ uh (slabJoin y z₀) = 0 := by simp

/-- Pointwise evaluation formula for `weakAnisotropicLaplacian`. -/
@[simp, grind =] theorem weakAnisotropicLaplacian_apply : weakAnisotropicLaplacian ν₁ ν₂ ν₃ Ω w x =
    ν₁ * weakPartialDeriv Ω 0 (weakPartialDeriv Ω 0 w) x +
      ν₂ * weakPartialDeriv Ω 1 (weakPartialDeriv Ω 1 w) x +
      ν₃ * weakPartialDeriv Ω 2 (weakPartialDeriv Ω 2 w) x := rfl

/-- Pointwise evaluation formula for `weakAnisotropicGradInner`. -/
@[simp, grind =] theorem weakAnisotropicGradInner_apply :
    weakAnisotropicGradInner ν₁ ν₂ ν₃ Ω u v x =
      ν₁ * weakPartialDeriv Ω 0 u x * weakPartialDeriv Ω 0 v x +
        ν₂ * weakPartialDeriv Ω 1 u x * weakPartialDeriv Ω 1 v x +
        ν₃ * weakPartialDeriv Ω 2 u x * weakPartialDeriv Ω 2 v x := rfl

/-- Definitional unfolding of `horizAnisotropicGradSq`. -/
theorem horizAnisotropicGradSq_def : horizAnisotropicGradSq ν₁ ν₂ ν₃ Ω uh = ∑ i : Fin 2,
    ∫ x in Ω, weakAnisotropicGradInner ν₁ ν₂ ν₃ Ω (fun y ↦ uh y i) (fun y ↦ uh y i) x := rfl

/-- Expanded two-component formula for `horizAnisotropicGradSq`. -/
@[simp, grind =] theorem horizAnisotropicGradSq_apply : horizAnisotropicGradSq ν₁ ν₂ ν₃ Ω uh =
    (∫ x in Ω, weakAnisotropicGradInner ν₁ ν₂ ν₃ Ω (fun y ↦ uh y 0) (fun y ↦ uh y 0) x) +
    (∫ x in Ω, weakAnisotropicGradInner ν₁ ν₂ ν₃ Ω (fun y ↦ uh y 1) (fun y ↦ uh y 1) x) :=
  Fin.sum_univ_two _

/-- Definitional unfolding of `horizCoriolisVec`. -/
theorem horizCoriolisVec_def : horizCoriolisVec γ wh = WithLp.toLp 2 ![-γ * wh 1, γ * wh 0] := rfl

/-- First component $(-\gamma w_1)$ of `horizCoriolisVec γ wh`. -/
@[simp, grind =] theorem horizCoriolisVec_zero : horizCoriolisVec γ wh 0 = -γ * wh 1 := rfl

/-- Second component $(\gamma w_0)$ of `horizCoriolisVec γ wh`. -/
@[simp, grind =] theorem horizCoriolisVec_one : horizCoriolisVec γ wh 1 = γ * wh 0 := rfl

/-- Vanishing of `horizCoriolisVec` at the zero vector. -/
@[simp, grind =] theorem horizCoriolisVec_zero_vec : horizCoriolisVec γ 0 = 0 := by
  ext j; fin_cases j <;> simp

/-- Pointwise energetic neutrality $\langle b(\mathbf{w}), \mathbf{w} \rangle = 0$ of
`horizCoriolisVec`. -/
@[simp] theorem inner_horizCoriolisVec_self : ⟪horizCoriolisVec γ wh, wh⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

/-- Pointwise evaluation formula for `weakConvect3D`. -/
@[simp, grind =] theorem weakConvect3D_apply : weakConvect3D Ω uh u3 w x =
    uh x 0 * weakPartialDeriv Ω 0 w x + uh x 1 * weakPartialDeriv Ω 1 w x +
      u3 x * weakPartialDeriv Ω 2 w x := rfl

/-- Pointwise evaluation formula for `peHorizMomentumResidual`. -/
@[simp, grind =] theorem peHorizMomentumResidual_apply (i : Fin 2) :
    peHorizMomentumResidual ν₁ ν₂ ν₃ γ Ω uh dtUh u3 p i x =
      dtUh x i + weakConvect3D Ω uh u3 (fun y ↦ uh y i) x -
        weakAnisotropicLaplacian ν₁ ν₂ ν₃ Ω (fun y ↦ uh y i) x +
        horizCoriolisVec γ (uh x) i + weakPartialDeriv Ω i.castSucc p x := rfl

/-- Vanishing of `horizAnisotropicGradSq` for the zero horizontal velocity field. -/
theorem horizAnisotropicGradSq_zero :
    horizAnisotropicGradSq ν₁ ν₂ ν₃ Ω
      (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) = 0 := by
  have hz : (∫ x in Ω, weakAnisotropicGradInner ν₁ ν₂ ν₃ Ω 0 0 x) = 0 := (integral_congr_ae <| by
    filter_upwards [weakPartialDeriv_zero_ae Ω 0, weakPartialDeriv_zero_ae Ω 1,
      weakPartialDeriv_zero_ae Ω 2] with _ h0 h1 h2
    simp only [weakAnisotropicGradInner_apply, h0, h1, h2, Pi.zero_apply, mul_zero,
      add_zero]).trans (integral_zero _ _)
  rw [horizAnisotropicGradSq_apply]; change (∫ x in Ω, weakAnisotropicGradInner ν₁ ν₂ ν₃ Ω 0 0 x) +
    (∫ x in Ω, weakAnisotropicGradInner ν₁ ν₂ ν₃ Ω 0 0 x) = 0; rw [hz, add_zero]

/-- The weak horizontal divergence of the zero horizontal velocity field vanishes a.e. -/
theorem weakHorizDiv_zero_ae :
    weakHorizDiv Ω (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict Ω] 0 := by
  filter_upwards [weakPartialDeriv_zero_ae Ω 0, weakPartialDeriv_zero_ae Ω 1] with x h0 h1
  change weakPartialDeriv Ω 0 0 x + weakPartialDeriv Ω 1 0 x = 0
  rw [h0, h1, Pi.zero_apply, add_zero]

/-- The weak anisotropic Laplacian of the zero scalar function vanishes a.e. on $\Omega$. -/
theorem weakAnisotropicLaplacian_zero_ae :
    weakAnisotropicLaplacian ν₁ ν₂ ν₃ Ω (0 : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict Ω] 0 := by
  have h2 (j : Fin 3) : weakPartialDeriv Ω j (weakPartialDeriv Ω j 0) =ᵐ[volume.restrict Ω] 0 := by
    rw [weakPartialDeriv_congr_ae j (weakPartialDeriv_zero_ae Ω j)]
    exact weakPartialDeriv_zero_ae Ω j
  filter_upwards [h2 0, h2 1, h2 2] with _ h0 h1 h2
  simp only [weakAnisotropicLaplacian_apply, Pi.zero_apply, h0, h1, h2, mul_zero, add_zero]

/-- Weak 3D convection of the zero scalar field vanishes a.e. on $\Omega$. -/
theorem weakConvect3D_zero_right_ae :
    weakConvect3D Ω uh u3 (0 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] 0 := by
  filter_upwards [weakPartialDeriv_zero_ae Ω 0, weakPartialDeriv_zero_ae Ω 1,
    weakPartialDeriv_zero_ae Ω 2] with _ h0 h1 h2
  simp only [weakConvect3D_apply, Pi.zero_apply, h0, h1, h2, mul_zero, add_zero]
end
section
variable {ν₁ ν₂ ν₃ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
/-- Pointwise nonnegativity of `weakAnisotropicGradInner` on the diagonal when
$\nu_1, \nu_2, \nu_3 \ge 0$. -/
theorem weakAnisotropicGradInner_self_nonneg (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (hν₃ : 0 ≤ ν₃)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ weakAnisotropicGradInner ν₁ ν₂ ν₃ Ω u u x := by
  rw [weakAnisotropicGradInner_apply]; nlinarith [sq_nonneg (weakPartialDeriv Ω 0 u x),
    sq_nonneg (weakPartialDeriv Ω 1 u x), sq_nonneg (weakPartialDeriv Ω 2 u x)]

/-- Nonnegativity of `horizAnisotropicGradSq` when $\nu_1, \nu_2, \nu_3 \ge 0$. -/
theorem horizAnisotropicGradSq_nonneg (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (hν₃ : 0 ≤ ν₃)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ horizAnisotropicGradSq ν₁ ν₂ ν₃ Ω uh := Finset.sum_nonneg fun _ _ ↦
  integral_nonneg fun x ↦ weakAnisotropicGradInner_self_nonneg hν₁ hν₂ hν₃ Ω _ x

/-- Weak 3D convection vanishes a.e. when $\mathbf{u}_h = 0$ and $u_3 = 0$ a.e. on $\Omega$. -/
theorem weakConvect3D_zero_left_ae {u3 : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu3 : u3 =ᵐ[volume.restrict Ω] 0) (w : EuclideanSpace ℝ (Fin 3) → ℝ) :
    weakConvect3D Ω (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) u3 w
      =ᵐ[volume.restrict Ω] 0 :=
  hu3.mono fun _ hx ↦ by simp [weakConvect3D_apply, hx]

/-- On any bounded open $\Omega$, the horizontal momentum PDE residual vanishes a.e. for zero
velocity and constant pressure. -/
theorem peHorizMomentumResidual_zero_const_ae (ν₁ ν₂ ν₃ γ : ℝ) (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (u3 : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ℝ) (i : Fin 2) :
    peHorizMomentumResidual ν₁ ν₂ ν₃ γ Ω 0 0 u3 (fun _ ↦ c) i =ᵐ[volume.restrict Ω] 0 := by
  filter_upwards [weakConvect3D_zero_right_ae Ω 0 u3, weakAnisotropicLaplacian_zero_ae ν₁ ν₂ ν₃ Ω,
    weakPartialDeriv_const_ae_zero hΩ hbdd i.castSucc c] with x hconv hlap hp
  change (0 : ℝ) + weakConvect3D Ω 0 u3 0 x - weakAnisotropicLaplacian ν₁ ν₂ ν₃ Ω 0 x +
    horizCoriolisVec γ 0 i + weakPartialDeriv Ω i.castSucc (fun _ ↦ c) x = 0
  rw [hconv, hlap, hp, horizCoriolisVec_zero_vec]; simp
end

private lemma ae_fiber_eq_zero_of_ae_eq_zero_cylSlab {Γ : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : g =ᵐ[volume.restrict (slabCyl Γ a b)] 0) :
    ∀ᵐ y ∂volume.restrict Γ, ∀ᵐ ξ ∂volume.restrict (Ioo a b), g (slabJoin y ξ) = 0 := by
  have hg_sq : IntegrableOn (fun x ↦ g x ^ 2) (slabCyl Γ a b) volume :=
    (integrableOn_zero (s := slabCyl Γ a b) (μ := volume)).congr_fun_ae (hg.mono fun _ hx ↦ by
      change (0 : ℝ) = _ ^ 2; rw [hx, Pi.zero_apply, zero_pow two_ne_zero])
  have hprod := integrable_prod_restrict_of_integrableOn_cylSlab hg_sq
  have hint0 : (∫ y in Γ, ∫ ξ in Ioo a b, g (slabJoin y ξ) ^ 2) = 0 := by
    rw [← setIntegral_cylSlab hg_sq]
    exact (integral_congr_ae (hg.mono fun _ hx ↦ by
      change _ ^ 2 = (0 : ℝ)
      rw [hx, Pi.zero_apply, zero_pow two_ne_zero])).trans (integral_zero _ _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _) hprod.integral_prod_left).mp hint0,
    hprod.prod_right_ae] with _ hy hyi
  exact ((integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hyi).mp hy).mono fun _ ↦ sq_eq_zero_iff.mp

/-- If $\nabla_h \cdot \mathbf{u}_h = 0$ a.e. on $\Gamma \times (a, b)$, then the baroclinic
vertical velocity vanishes a.e. on $\Gamma \times (a, b)$. -/
theorem weakBaroclinicVertVel_ae_eq_zero_of_weakHorizDiv_ae_eq_zero
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ}
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hdiv : weakHorizDiv (slabCyl Γ a b) uh =ᵐ[volume.restrict (slabCyl Γ a b)] 0) :
    weakBaroclinicVertVel (slabCyl Γ a b) a uh =ᵐ[volume.restrict (slabCyl Γ a b)] 0 := by
  have hmp : MeasurePreserving slabMeasurableEquiv
      ((volume.restrict Γ).prod (volume.restrict (Ioo a b))) (volume.restrict (slabCyl Γ a b)) := by
    rw [Measure.prod_restrict, ← preimage_slabMeasurableEquiv_cylSlab]
    exact measurePreserving_slabMeasurableEquiv.restrict_preimage_emb
      slabMeasurableEquiv.measurableEmbedding _
  have hpull : (weakBaroclinicVertVel (slabCyl Γ a b) a uh ∘ slabMeasurableEquiv)
      =ᵐ[(volume.restrict Γ).prod (volume.restrict (Ioo a b))] 0 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict Γ)
      (ν := volume.restrict (Ioo a b))).ae (ae_fiber_eq_zero_of_ae_eq_zero_cylSlab hdiv),
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict Γ)
        (ν := volume.restrict (Ioo a b))).ae (ae_restrict_mem measurableSet_Ioo)] with p hpy hpz
    simp only [Function.comp_apply, slabMeasurableEquiv_apply, weakBaroclinicVertVel_apply,
      slabHoriz_slabJoin, slabVert_slabJoin, Pi.zero_apply, neg_eq_zero]
    rw [intervalIntegral.integral_of_le hpz.1.le, integral_Ioc_eq_integral_Ioo]
    exact (integral_congr_ae (ae_mono (Measure.restrict_mono (show Ioo a p.2 ⊆ Ioo a b from
      fun _ hξ ↦ ⟨hξ.1, hξ.2.trans hpz.2⟩) le_rfl) hpy)).trans (integral_zero _ _)
  exact ((hmp.symm slabMeasurableEquiv).quasiMeasurePreserving.ae_eq_comp hpull).mono fun _ hx ↦ by
    simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply, Pi.zero_apply] using hx

/-- If $\nabla_h \cdot \mathbf{u}_h = 0$ a.e. on $\Gamma \times (a, b)$ ($a \le b$), then the
top-lid vertical velocity vanishes for almost every $y \in \Gamma$. -/
theorem weakBaroclinicVertVel_top_ae_eq_zero_of_weakHorizDiv_ae_eq_zero
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ} (hab : a ≤ b)
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hdiv : weakHorizDiv (slabCyl Γ a b) uh =ᵐ[volume.restrict (slabCyl Γ a b)] 0) :
    ∀ᵐ y ∂volume.restrict Γ, weakBaroclinicVertVel (slabCyl Γ a b) a uh (slabJoin y b) = 0 := by
  filter_upwards [ae_fiber_eq_zero_of_ae_eq_zero_cylSlab hdiv] with _ hy
  simp only [weakBaroclinicVertVel_apply, slabHoriz_slabJoin, slabVert_slabJoin, neg_eq_zero]
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact (integral_congr_ae hy).trans (integral_zero _ _)

private lemma sq_setIntegral_Ioc_le {a z : ℝ} (haz : a < z) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a z) volume) (hf2 : IntegrableOn (fun ξ ↦ f ξ ^ 2) (Ioc a z) volume) :
    (∫ ξ in Ioc a z, f ξ) ^ 2 ≤ (z - a) * ∫ ξ in Ioc a z, f ξ ^ 2 := by
  have hp : 0 < z - a := sub_pos.mpr haz; let I := ∫ ξ in Ioc a z, f ξ; let c := I / (z - a)
  have h1 : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Ioc a z) volume := by simp [Real.volume_Ioc]
  have h12 : IntegrableOn (fun ξ ↦ f ξ ^ 2 - (2 * c) * f ξ) (Ioc a z) volume :=
    hf2.sub (hf.const_mul (2 * c))
  have hnn : 0 ≤ ∫ ξ in Ioc a z, (f ξ - c) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  simp_rw [show ∀ ξ, (f ξ - c) ^ 2 = (f ξ ^ 2 - (2 * c) * f ξ) + c ^ 2 from fun _ ↦ by ring] at hnn
  rw [integral_add h12 h1, integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul,
    setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hp.le,
    smul_eq_mul] at hnn
  have halg : (z - a) * ((∫ ξ in Ioc a z, f ξ ^ 2) - 2 * c * I + (z - a) * c ^ 2) =
      (z - a) * (∫ ξ in Ioc a z, f ξ ^ 2) - I ^ 2 := by dsimp [c]; field_simp [hp.ne']; ring
  linarith [mul_nonneg hp.le hnn]

/-- Unconditional cylindrical vertical-antiderivative $L^2$ Hardy/Cauchy–Schwarz estimate:
on $\Gamma \times (a, b)$ ($a \le b$), $\int (-\int_a^{x_2} g)^2 \le (b - a)^2 \int g^2$. -/
theorem setIntegral_sq_verticalAntideriv_cylSlab_le {Γ : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ}
    (hab : a ≤ b) {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : MemLp g 2 (volume.restrict (slabCyl Γ a b)))
    (hw_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (- ∫ ξ in a..slabVert x, g (slabJoin (slabHoriz x) ξ)) ^ 2) (slabCyl Γ a b) volume) :
    ∫ x in slabCyl Γ a b, (- ∫ ξ in a..slabVert x, g (slabJoin (slabHoriz x) ξ)) ^ 2 ≤
      (b - a) ^ 2 * ∫ x in slabCyl Γ a b, g x ^ 2 := by
  have hg_sq := hg.integrable_sq; rw [setIntegral_cylSlab hw_int, setIntegral_cylSlab hg_sq,
    ← integral_const_mul]; simp only [slabHoriz_slabJoin, slabVert_slabJoin]
  have hg_prod := integrable_prod_restrict_of_integrableOn_cylSlab hg_sq
  have hw_prod : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (- ∫ ξ in a..p.2, g (slabJoin p.1 ξ)) ^ 2)
      ((volume.restrict Γ).prod (volume.restrict (Ioo a b))) := by
    simpa only [slabHoriz_slabJoin, slabVert_slabJoin] using
      integrable_prod_restrict_of_integrableOn_cylSlab hw_int
  refine integral_mono_ae hw_prod.integral_prod_left
    (hg_prod.integral_prod_left.const_mul ((b - a) ^ 2)) ?_
  filter_upwards [hg_prod.prod_right_ae, hw_prod.prod_right_ae] with y hy_sq hy_w
  have hci : IntegrableOn (fun _ : ℝ ↦ (b - a) * ∫ ξ in Ioo a b, g (slabJoin y ξ) ^ 2)
      (Ioo a b) volume := integrableOn_const (hs := by simp [Real.volume_Ioo])
  have hle_z : ∀ᵐ z ∂volume.restrict (Ioo a b),
      (- ∫ ξ in a..z, g (slabJoin y ξ)) ^ 2 ≤ (b - a) * ∫ ξ in Ioo a b, g (slabJoin y ξ) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz; rw [neg_sq]
    by_cases h_int : IntervalIntegrable (fun ξ ↦ g (slabJoin y ξ)) volume a z
    · have hsub : Ioc a z ⊆ Ioo a b := fun _ hξ ↦ ⟨hξ.1, hξ.2.trans_lt hz.2⟩
      rw [intervalIntegral.integral_of_le hz.1.le]
      exact (sq_setIntegral_Ioc_le hz.1 h_int.1 (IntegrableOn.mono_set hy_sq hsub)).trans
        (mul_le_mul (by linarith [hz.2]) (setIntegral_mono_set hy_sq
          (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset)
          (integral_nonneg fun _ ↦ sq_nonneg _) (sub_nonneg.mpr hab))
    · rw [intervalIntegral.integral_undef h_int, zero_pow two_ne_zero]
      exact mul_nonneg (sub_nonneg.mpr hab) (integral_nonneg fun _ ↦ sq_nonneg _)
  calc ∫ z in Ioo a b, (- ∫ ξ in a..z, g (slabJoin y ξ)) ^ 2
    _ ≤ ∫ _ in Ioo a b, (b - a) * ∫ ξ in Ioo a b, g (slabJoin y ξ) ^ 2 :=
        integral_mono_ae hy_w hci hle_z
    _ = (b - a) ^ 2 * ∫ ξ in Ioo a b, g (slabJoin y ξ) ^ 2 := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]; ring

end WeakOperators

/-! ### 4. Shared periodic velocity admissibility and PE strong solution predicates -/

section PeriodicVelocitySolutions

/-- Admissible parity-symmetric periodic initial velocity data $(\mathbf{u}_{h,0}, u_{3,0})$ on
$\Omega = (0, L_1) \times (0, L_2) \times (-h, h)$. -/
def IsAdmissiblePeriodicVelocityInit (L₁ L₂ h : ℝ)
    (uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  0 < L₁ ∧ 0 < L₂ ∧ 0 < h ∧ MemPeriodicHorizHk L₁ L₂ h 3 uh₀ ∧ MemPeriodicDomainHk L₁ L₂ h 2 u3₀ ∧
  IsBoxPeriodic L₁ L₂ h uh₀ ∧ IsEvenInZ uh₀ ∧ IsBoxPeriodic L₁ L₂ h u3₀ ∧ IsOddInZ u3₀ ∧
  u3₀ =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh₀

/-- Global parity-symmetric periodic $H^3 / H^4$ strong velocity solution of the 3D viscous
primitive equations on $(0, L_1) \times (0, L_2) \times (-h, h)$. -/
def IsPeriodicPEVelocityStrongSolution (ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ)
    (uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3 p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  uh 0 = uh₀ ∧ (∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (uh t) ∧ IsEvenInZ (uh t)) ∧
  (∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (u3 t) ∧ IsOddInZ (u3 t)) ∧
  (∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (p t) ∧ IsEvenInZ (p t)) ∧
  (∀ t, 0 ≤ t → MemPeriodicHorizHk L₁ L₂ h 3 (uh t)) ∧
  (∃ M₃, 0 ≤ M₃ ∧ ∀ t, 0 ≤ t → horizHkNormSq (periodicBox L₁ L₂ h) 3 (uh t) ≤ M₃) ∧
  (∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicHorizHk L₁ L₂ h 4 (uh t)) ∧
  (∀ T, 0 ≤ T → IntegrableOn (fun t ↦ horizHkNormSq (periodicBox L₁ L₂ h) 4 (uh t)) (Icc 0 T)) ∧
  (∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicHorizHk L₁ L₂ h 2 (dtUh t)) ∧
  (∀ T, 0 ≤ T → IntegrableOn (fun t ↦ horizHkNormSq (periodicBox L₁ L₂ h) 2 (dtUh t)) (Icc 0 T)) ∧
  HasHorizWeakTimeDerivGlobal (periodicBox L₁ L₂ h) uh dtUh ∧
  (∀ t, 0 ≤ t → MemPeriodicDomainHk L₁ L₂ h 2 (u3 t)) ∧
  (∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 3 (u3 t)) ∧
  (∀ T, 0 ≤ T →
    IntegrableOn (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (u3 t)) (Icc 0 T)) ∧
  (∀ t, 0 ≤ t → u3 t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
    weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uh t)) ∧
  (∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 1 (p t)) ∧
  (∀ᵐ t ∂volume.restrict (Ici 0),
    weakPartialDeriv (periodicBox L₁ L₂ h) 2 (p t) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0) ∧
  ∀ᵐ t ∂volume.restrict (Ici 0), ∀ i : Fin 2,
    peHorizMomentumResidual ν₁ ν₂ ν₃ γ (periodicBox L₁ L₂ h) (uh t) (dtUh t) (u3 t) (p t) i
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0

section
variable {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ} {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
  {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
  {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
  {u3 p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
/-- Characterization of `IsAdmissiblePeriodicVelocityInit` by positivity of box lengths, periodic
Sobolev regularity, parity symmetry, and the diagnostic vertical velocity relation. -/
@[simp, grind =] theorem isAdmissiblePeriodicVelocityInit_iff :
    IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀ ↔
      0 < L₁ ∧ 0 < L₂ ∧ 0 < h ∧ MemPeriodicHorizHk L₁ L₂ h 3 uh₀ ∧
      MemPeriodicDomainHk L₁ L₂ h 2 u3₀ ∧ IsBoxPeriodic L₁ L₂ h uh₀ ∧ IsEvenInZ uh₀ ∧
      IsBoxPeriodic L₁ L₂ h u3₀ ∧ IsOddInZ u3₀ ∧ u3₀ =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh₀ := Iff.rfl

/-- Characterization of `IsPeriodicPEVelocityStrongSolution` by initial data, periodicity/parity,
energy/regularity bounds, diagnostic vertical velocity, hydrostatic pressure invariance, and
vanishing horizontal momentum residual. -/
@[simp, grind =] theorem isPeriodicPEVelocityStrongSolution_iff :
    IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 p ↔
      uh 0 = uh₀ ∧ (∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (uh t) ∧ IsEvenInZ (uh t)) ∧
      (∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (u3 t) ∧ IsOddInZ (u3 t)) ∧
      (∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (p t) ∧ IsEvenInZ (p t)) ∧
      (∀ t, 0 ≤ t → MemPeriodicHorizHk L₁ L₂ h 3 (uh t)) ∧
      (∃ M₃, 0 ≤ M₃ ∧ ∀ t, 0 ≤ t → horizHkNormSq (periodicBox L₁ L₂ h) 3 (uh t) ≤ M₃) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicHorizHk L₁ L₂ h 4 (uh t)) ∧
      (∀ T, 0 ≤ T → IntegrableOn (fun t ↦ horizHkNormSq (periodicBox L₁ L₂ h) 4 (uh t))
        (Icc 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicHorizHk L₁ L₂ h 2 (dtUh t)) ∧
      (∀ T, 0 ≤ T → IntegrableOn (fun t ↦ horizHkNormSq (periodicBox L₁ L₂ h) 2 (dtUh t))
        (Icc 0 T)) ∧
      HasHorizWeakTimeDerivGlobal (periodicBox L₁ L₂ h) uh dtUh ∧
      (∀ t, 0 ≤ t → MemPeriodicDomainHk L₁ L₂ h 2 (u3 t)) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 3 (u3 t)) ∧
      (∀ T, 0 ≤ T →
        IntegrableOn (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (u3 t)) (Icc 0 T)) ∧
      (∀ t, 0 ≤ t → u3 t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uh t)) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 1 (p t)) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), weakPartialDeriv (periodicBox L₁ L₂ h) 2 (p t)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0) ∧
      ∀ᵐ t ∂volume.restrict (Ici 0), ∀ i : Fin 2,
        peHorizMomentumResidual ν₁ ν₂ ν₃ γ (periodicBox L₁ L₂ h) (uh t) (dtUh t) (u3 t) (p t) i
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 := Iff.rfl
end

/-- Non-vacuity witness: the baroclinic shear wave $(\cos(\pi x_2), 0)$ with $u_{3,0} = 0$ is
nonzero admissible periodic initial velocity data on `periodicBox 1 1 1`. -/
theorem exists_isAdmissiblePeriodicVelocityInit_nonzero :
    ∃ (uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ),
      uh₀ 0 ≠ 0 ∧ IsAdmissiblePeriodicVelocityInit 1 1 1 uh₀ u3₀ := by
  let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Real.cos (Real.pi * proj2 x)
  let uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![f x, 0]
  have hf_cd : ContDiff ℝ ∞ f := Real.contDiff_cos.comp (contDiff_const.mul proj2.contDiff)
  have hper_f : IsBoxPeriodic 1 1 1 f := by
    simpa [f, proj2, slabVert_apply] using isBoxPeriodic_cos_vert (L₁ := 1) (L₂ := 1) one_ne_zero
  have heven_f : IsEvenInZ f := by simp [f, proj2]
  refine ⟨uh₀, 0, fun h0 ↦ by
      have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [uh₀, f, proj2] at hv,
    zero_lt_one, zero_lt_one, zero_lt_one,
    memPeriodicHorizHk_of_contDiff 1 1 1 3 (fun i ↦ by fin_cases i; exacts [hf_cd, contDiff_const]),
    memPeriodicDomainHk_zero_fun 1 1 1 2,
    ⟨fun x ↦ by ext i; fin_cases i; exacts [hper_f.1 x, rfl],
     fun x ↦ by ext i; fin_cases i; exacts [hper_f.2.1 x, rfl],
     fun x ↦ by ext i; fin_cases i; exacts [hper_f.2.2 x, rfl]⟩,
    fun x ↦ by ext i; fin_cases i; exacts [heven_f x, rfl],
    isBoxPeriodic_const 1 1 1 0, isOddInZ_zero, ?_⟩
  have hfd0 : ∀ x, fderiv ℝ f x (EuclideanSpace.single 0 (1 : ℝ)) = 0 := fun x ↦ by
    have hd := (Real.hasDerivAt_cos (Real.pi * proj2 x)).comp_hasFDerivAt x
      (by simpa using proj2.hasFDerivAt.const_mul Real.pi :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.pi * proj2 y) (Real.pi • proj2) x)
    rw [show f = Real.cos ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.pi * proj2 y from rfl,
      hd.fderiv]; simp [proj2]
  have hdiv : weakHorizDiv (periodicBox 1 1 1) uh₀ =ᵐ[volume.restrict (periodicBox 1 1 1)] 0 := by
    filter_upwards [(weakPartialDeriv_eq_fderiv_ae_of_contDiff (isOpen_periodicBox 1 1 1)
      (isBounded_periodicBox 1 1 1) 0 hf_cd).trans (Filter.Eventually.of_forall hfd0),
      weakPartialDeriv_zero_ae (periodicBox 1 1 1) 1] with x h0 h1
    change weakPartialDeriv (periodicBox 1 1 1) 0 f x +
      weakPartialDeriv (periodicBox 1 1 1) 1 0 x = 0; rw [h0, h1, Pi.zero_apply, add_zero]
  exact (weakBaroclinicVertVel_ae_eq_zero_of_weakHorizDiv_ae_eq_zero hdiv).symm

/-- Non-tautology witness: $u_{3,0} \equiv 1$ fails `IsAdmissiblePeriodicVelocityInit`. -/
theorem not_isAdmissiblePeriodicVelocityInit_const_odd :
    ¬ IsAdmissiblePeriodicVelocityInit 1 1 1 0 (fun _ ↦ (1 : ℝ)) :=
  fun h ↦ not_isOddInZ_const_of_ne_zero one_ne_zero h.2.2.2.2.2.2.2.2.1

/-- Stationary constant-pressure strong velocity solution $(0, 0, 0, c)$ on any periodic box. -/
theorem isPeriodicPEVelocityStrongSolution_constPressure (ν₁ ν₂ ν₃ γ L₁ L₂ h c : ℝ) :
    IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h 0 0 0 0 (fun _ _ ↦ c) := by
  have hΩ := isOpen_periodicBox L₁ L₂ h; have hbdd := isBounded_periodicBox L₁ L₂ h
  have hci : ∀ T : ℝ, IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 T) volume :=
    fun _ ↦ continuous_const.continuousOn.integrableOn_Icc
  refine ⟨rfl, fun _ _ ↦ ⟨isBoxPeriodic_const L₁ L₂ h 0, isEvenInZ_zero⟩,
    fun _ _ ↦ ⟨isBoxPeriodic_const L₁ L₂ h 0, isOddInZ_zero⟩,
    fun _ _ ↦ ⟨isBoxPeriodic_const L₁ L₂ h c, isEvenInZ_const c⟩,
    fun _ _ ↦ memPeriodicHorizHk_zero_fun L₁ L₂ h 3,
    ⟨0, le_rfl, fun _ _ ↦ by rw [Pi.zero_apply, horizHkNormSq_zero]⟩,
    ae_of_all _ fun _ ↦ memPeriodicHorizHk_zero_fun L₁ L₂ h 4,
    fun T _ ↦ by simpa only [Pi.zero_apply, horizHkNormSq_zero] using hci T,
    ae_of_all _ fun _ ↦ memPeriodicHorizHk_zero_fun L₁ L₂ h 2,
    fun T _ ↦ by simpa only [Pi.zero_apply, horizHkNormSq_zero] using hci T,
    hasHorizWeakTimeDerivGlobal_const _ 0, fun _ _ ↦ memPeriodicDomainHk_zero_fun L₁ L₂ h 2,
    ae_of_all _ fun _ ↦ memPeriodicDomainHk_zero_fun L₁ L₂ h 3,
    fun T _ ↦ by simpa only [Pi.zero_apply, scalarGradHkNormSq_zero] using hci T,
    fun _ _ ↦ (weakBaroclinicVertVel_ae_eq_zero_of_weakHorizDiv_ae_eq_zero
      (weakHorizDiv_zero_ae (periodicBox L₁ L₂ h))).symm,
    ae_of_all _ fun _ ↦ memPeriodicDomainHk_of_contDiff L₁ L₂ h 1 contDiff_const,
    ae_of_all _ fun _ ↦ weakPartialDeriv_const_ae_zero hΩ hbdd 2 c,
    ae_of_all _ fun _ i ↦ peHorizMomentumResidual_zero_const_ae ν₁ ν₂ ν₃ γ hΩ hbdd 0 c i⟩

/-- Zero strong velocity solution $(0, 0, 0, 0)$ on any periodic box. -/
theorem isPeriodicPEVelocityStrongSolution_zero (ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ) :
    IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h 0 0 0 0 0 :=
  isPeriodicPEVelocityStrongSolution_constPressure ν₁ ν₂ ν₃ γ L₁ L₂ h 0

/-- Non-tautology witness: the zero trajectory fails for nonzero initial data $(1, 0)$. -/
theorem not_isPeriodicPEVelocityStrongSolution_mismatch_init (ν₁ ν₂ ν₃ γ : ℝ) :
    ¬ IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ 1 1 1 (fun _ ↦ WithLp.toLp 2 ![1, 0])
      0 0 0 0 := fun h ↦ by
  have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) ↦ f 0 0) h.1
  simp at h0

end PeriodicVelocitySolutions

end TauCeti.PDE
