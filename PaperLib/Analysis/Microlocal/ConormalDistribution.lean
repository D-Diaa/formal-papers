/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Microlocal.SingularSupport
public import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol

import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Fourier.Integrable

/-!
# Conormal and Paired Conormal Distributions

Let `Ω` be an open subset of a finite-dimensional real inner product space `E`. Following
Hörmander (*The Analysis of Linear Partial Differential Operators III*, §18.2) and
Melrose–Uhlmann (*Comm. Pure Appl. Math.* 32 (1979), 483–519), this file develops the intrinsic
geometry, symbol classes, distributional spaces, and invariant oscillatory-testing principal
symbol calculus of conormal distributions $I^m(N^*Y)$ and paired conormal distributions
$I^{p, l}(N^*Y_0, N^*Y_1)$.

## Main declarations

* `PaperLib.Microlocal.conormalBundleOn`: the punctured conormal bundle
  $N^*Y \cap (T^*\Omega \setminus 0)$ defined intrinsically via smooth curve tangents along $Y$.
* `PaperLib.Microlocal.IsSubmanifoldChartAt`, `PaperLib.Microlocal.IsCleanSubmanifold`,
  `PaperLib.Microlocal.IsPairedSubmanifoldChartAt`, `PaperLib.Microlocal.IsCleanPairedSubmanifold`:
  local smooth single and nested submanifold-straightening charts, instantiated on singletons
  $\{x_0\}$, affine subspaces $x_0 + W$, and point-in-affine-subspace pairs $(\{x_0\}, x_0 + W_1)$.
* `PaperLib.Microlocal.conormalSymbolOrder`, `PaperLib.Microlocal.IsConormalAmplitude`: Hörmander's
  symbol order $m + \frac{r+k}{4} - \frac{k}{2}$ and amplitude class
  $S^{m + n/4 - (n-r)/2}(\mathbb{R}^r \times \mathbb{R}^k)$, with vector-space closure, order
  monotonicity, constant-amplitude membership at critical order $n/4$, and
  `TauCeti.HomogeneousSymbol` cutoff bridge.
* `PaperLib.Microlocal.pairedSymbolOrders`, `PaperLib.Microlocal.IsPairedConormalAmplitude`:
  Melrose–Uhlmann's bi-orders $(M, M') = (p - \frac{n}{4} + \frac{k_1}{2} + \frac{d}{2},
  l - \frac{k_1}{2})$ and product-type symbol class
  $S^{M, M'}(\mathbb{R}^d \times \mathbb{R}^{k_2} \times \mathbb{R}^{k_1})$.
* `PaperLib.Microlocal.IsLocalConormalPiece`, `PaperLib.Microlocal.MemConormalDist`: conormal
  distributions $T \in I^m(N^*Y)$ on $\Omega$.
* `PaperLib.Microlocal.IsLocalPairedPiece`, `PaperLib.Microlocal.MemPairedConormalDist`,
  `PaperLib.Microlocal.MemPrototypePairedConormalDist`: paired conormal distributions
  $T \in I^{p, l}(N^*Y_0, N^*Y_1)$ and prototype class
  $I^p(N^*Y_0, N^*Y_1) := I^{p, -1/2}(N^*Y_0, N^*Y_1)$ ($d = 0, k_1 = 1, k_2 = \dim E - 1$).
* `PaperLib.Microlocal.conormalTestingExponent`, `PaperLib.Microlocal.IsTransversalPhaseAt`,
  `PaperLib.Microlocal.HasConormalPrincipalSymbolWithPhase`,
  `PaperLib.Microlocal.HasConormalPrincipalSymbolAt`: Hörmander's invariant oscillatory-testing
  principal symbol relation at $(z, \zeta) \in N^*Y$ with asymptotic exponent
  $-m + \frac{\dim E}{4}$, linearity, uniqueness, quantitative stability bound, Dirac delta base
  case, and sharpness counterexamples.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer (2007), §18.2,
  doi:10.1007/978-3-540-49938-1.
* R. B. Melrose and G. A. Uhlmann, *Lagrangian Intersection and the Cauchy Problem*, Comm. Pure
  Appl. Math. **32** (1979), no. 4, 483–519, doi:10.1002/cpa.3160320403.
* A. Greenleaf and G. Uhlmann, *Recovering singularities of a potential from singularities of
  scattering data*, Comm. Math. Phys. **157** (1993), no. 3, 549–572, doi:10.1007/BF02096882.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace TestFunction Distribution
open scoped ContDiff Distributions FourierTransform InnerProductSpace Pointwise Topology

namespace PaperLib.Microlocal

/-! ### 1. Intrinsic Punctured Conormal Bundle `conormalBundleOn` -/

section ConormalBundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **punctured conormal bundle** $N^*Y \cap (T^*\Omega \setminus 0)$ of $Y \subseteq E$ over
$\Omega \subseteq E$: pairs $(y, \zeta)$ with $y \in \Omega \cap Y$, $\zeta \neq 0$, and
$\langle \zeta, \gamma'(0) \rangle_{\mathbb{R}} = 0$ for every curve $\gamma : \mathbb{R} \to E$
differentiable at $0$ with $\gamma(0) = y$ that stays in $Y$ near $0$. -/
@[expose] def conormalBundleOn (Ω : Opens E) (Y : Set E) : Set (E × E) :=
  {p | p.1 ∈ (Ω : Set E) ∩ Y ∧ p.2 ≠ 0 ∧
    ∀ γ : ℝ → E, DifferentiableAt ℝ γ 0 → γ 0 = p.1 → (∀ᶠ t in 𝓝 0, γ t ∈ Y) →
      ⟪p.2, deriv γ 0⟫_ℝ = 0}

theorem conormalBundleOn_def (Ω : Opens E) (Y : Set E) :
    conormalBundleOn Ω Y = {p | p.1 ∈ (Ω : Set E) ∩ Y ∧ p.2 ≠ 0 ∧
      ∀ γ : ℝ → E, DifferentiableAt ℝ γ 0 → γ 0 = p.1 → (∀ᶠ t in 𝓝 0, γ t ∈ Y) →
        ⟪p.2, deriv γ 0⟫_ℝ = 0} := rfl

@[grind =]
theorem mem_conormalBundleOn_iff {Ω : Opens E} {Y : Set E} {y ξ : E} :
    (y, ξ) ∈ conormalBundleOn Ω Y ↔ y ∈ (Ω : Set E) ∩ Y ∧ ξ ≠ 0 ∧
      ∀ γ : ℝ → E, DifferentiableAt ℝ γ 0 → γ 0 = y → (∀ᶠ t in 𝓝 0, γ t ∈ Y) →
        ⟪ξ, deriv γ 0⟫_ℝ = 0 := Iff.rfl

theorem conormalBundleOn_subset (Ω : Opens E) (Y : Set E) :
    conormalBundleOn Ω Y ⊆ ((Ω : Set E) ∩ Y) ×ˢ ({0}ᶜ : Set E) := fun _ hp ↦ ⟨hp.1, hp.2.1⟩

theorem smul_mem_conormalBundleOn {Ω : Opens E} {Y : Set E} {y ξ : E}
    (h : (y, ξ) ∈ conormalBundleOn Ω Y) {c : ℝ} (hc : c ≠ 0) :
    (y, c • ξ) ∈ conormalBundleOn Ω Y := by
  refine ⟨h.1, smul_ne_zero hc h.2.1, fun γ hγ hγ0 hγY ↦ ?_⟩
  rw [inner_smul_left, RCLike.conj_to_real, h.2.2 γ hγ hγ0 hγY, mul_zero]

@[simp, grind =]
theorem smul_mem_conormalBundleOn_iff {Ω : Opens E} {Y : Set E} {y ξ : E} {c : ℝ} (hc : c ≠ 0) :
    (y, c • ξ) ∈ conormalBundleOn Ω Y ↔ (y, ξ) ∈ conormalBundleOn Ω Y :=
  ⟨fun h ↦ by
      simpa [smul_smul, inv_mul_cancel₀ hc] using smul_mem_conormalBundleOn h (inv_ne_zero hc),
    fun h ↦ smul_mem_conormalBundleOn h hc⟩

/-- For `x₀ ∈ Ω`, the punctured conormal bundle of `{x₀}` over `Ω` is `{x₀} × (E \ {0})`. -/
theorem conormalBundleOn_singleton {Ω : Opens E} {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    conormalBundleOn Ω {x₀} = {p : E × E | p.1 = x₀ ∧ p.2 ≠ 0} := by
  ext ⟨y, ξ⟩
  simp only [mem_conormalBundleOn_iff, mem_inter_iff, SetLike.mem_coe, mem_singleton_iff,
    mem_ofPred_eq]
  refine ⟨fun ⟨⟨_, rfl⟩, hξ, _⟩ ↦ ⟨rfl, hξ⟩, fun ⟨rfl, hξ⟩ ↦ ⟨⟨hx₀, rfl⟩, hξ, fun γ _ _ hγ ↦ ?_⟩⟩
  have heq : γ =ᶠ[𝓝 0] fun _ ↦ y := hγ
  rw [heq.deriv_eq, deriv_const, inner_zero_right]

theorem conormalBundleOn_singleton_eq_prod {Ω : Opens E} {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    conormalBundleOn Ω {x₀} = ({x₀} : Set E) ×ˢ ({0}ᶜ : Set E) := by
  ext ⟨y, ξ⟩; rw [conormalBundleOn_singleton hx₀]; simp

/-- Exact conormal bundle of an affine subspace `x₀ +ᵥ (W : Set E)`. -/
theorem conormalBundleOn_vadd_submodule (Ω : Opens E) (x₀ : E) (W : Submodule ℝ E) :
    conormalBundleOn Ω (x₀ +ᵥ (W : Set E)) =
      ((Ω : Set E) ∩ (x₀ +ᵥ (W : Set E))) ×ˢ ((Wᗮ : Set E) \ {0}) := by
  ext ⟨y, ξ⟩
  simp only [mem_conormalBundleOn_iff, mem_prod, Set.mem_sdiff, SetLike.mem_coe, mem_singleton_iff]
  constructor
  · rintro ⟨hy, hξ, htan⟩
    refine ⟨hy, (W.mem_orthogonal ξ).2 fun v hv ↦ ?_, hξ⟩
    obtain ⟨w₀, hw₀, rfl⟩ := mem_vadd_set.1 hy.2
    let γ : ℝ → E := fun t ↦ (x₀ +ᵥ w₀) + t • v
    have hderiv : HasDerivAt γ v 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (x₀ +ᵥ w₀)
    have hγY : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ x₀ +ᵥ (W : Set E) :=
      Eventually.of_forall fun t ↦ ⟨w₀ + t • v, W.add_mem hw₀ (W.smul_mem t hv), by
        simp [γ, vadd_eq_add, add_assoc]⟩
    have h0 := htan γ hderiv.differentiableAt (by simp [γ]) hγY
    rw [hderiv.deriv] at h0; rwa [real_inner_comm]
  · rintro ⟨hy, hξW, hξ0⟩
    refine ⟨hy, hξ0, fun γ hγ _ hγY ↦ ?_⟩
    obtain ⟨w₀, hw₀, hy_eq⟩ := mem_vadd_set.1 hy.2
    have hlin : HasDerivAt ((innerSL ℝ ξ) ∘ fun t ↦ γ t - y) ((innerSL ℝ ξ) (deriv γ 0)) 0 :=
      (innerSL ℝ ξ).hasFDerivAt.comp_hasDerivAt 0 (hγ.hasDerivAt.sub_const y)
    have hzero : ((innerSL ℝ ξ) ∘ fun t ↦ γ t - y) =ᶠ[𝓝 0] 0 := by
      filter_upwards [hγY] with t ht
      obtain ⟨w, hw, htw⟩ := mem_vadd_set.1 ht
      have hdiff : γ t - y = w - w₀ := by rw [← htw, ← hy_eq, vadd_eq_add, vadd_eq_add]; abel
      simp only [Function.comp_apply, innerSL_apply_apply, Pi.zero_apply, hdiff]
      rw [real_inner_comm]
      exact (W.mem_orthogonal ξ).1 hξW (w - w₀) (W.sub_mem hw hw₀)
    simpa using hlin.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)

theorem conormalBundleOn_submodule (Ω : Opens E) (W : Submodule ℝ E) :
    conormalBundleOn Ω (W : Set E) = ((Ω : Set E) ∩ (W : Set E)) ×ˢ ((Wᗮ : Set E) \ {0}) := by
  simpa using conormalBundleOn_vadd_submodule Ω 0 W

/-- Identification of `TauCeti`'s surface-measure wave front set with `conormalBundleOn`. -/
theorem waveFrontSet_ofFun_one_map_subtype_eq_conormalBundleOn [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (Ω : Opens E) (W : Submodule ℝ E) :
    (ofFun Ω (1 : E → ℂ) (volume.map ((↑) : W → E)) ⊤).waveFrontSet =
      conormalBundleOn Ω (W : Set E) := by
  rw [waveFrontSet_ofFun_one_map_subtype, conormalBundleOn_submodule]

end ConormalBundle

/-! ### 2. Clean Local Submanifold and Paired Submanifold Straightening Charts -/

section SubmanifoldCharts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `(U, V, κ, κ_inv)` is a smooth **submanifold-straightening chart** of `(Ω, Y)` of dimension `r`
and codimension `k` around `x` (`r + k = finrank ℝ E`), straightening `U ∩ Y` to `{(κ y).2 = 0}`. -/
@[expose] def IsSubmanifoldChartAt (Ω : Opens E) (Y : Set E) (r k : ℕ) (x : E)
    (U : Set E) (V : Set (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k)))
    (κ : E → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k))
    (κ_inv : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k) → E) : Prop :=
  r + k = Module.finrank ℝ E ∧ IsOpen U ∧ U ⊆ Ω ∧ x ∈ U ∧ IsOpen V ∧
  ContDiffOn ℝ ∞ κ U ∧ ContDiffOn ℝ ∞ κ_inv V ∧ MapsTo κ U V ∧ MapsTo κ_inv V U ∧
  LeftInvOn κ_inv κ U ∧ RightInvOn κ_inv κ V ∧ ∀ y ∈ U, (y ∈ Y ↔ (κ y).2 = 0)

theorem isSubmanifoldChartAt_def (Ω : Opens E) (Y : Set E) (r k : ℕ) (x : E)
    (U : Set E) (V : Set (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k)))
    (κ : E → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k))
    (κ_inv : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k) → E) :
    IsSubmanifoldChartAt Ω Y r k x U V κ κ_inv =
      (r + k = Module.finrank ℝ E ∧ IsOpen U ∧ U ⊆ Ω ∧ x ∈ U ∧ IsOpen V ∧
      ContDiffOn ℝ ∞ κ U ∧ ContDiffOn ℝ ∞ κ_inv V ∧ MapsTo κ U V ∧ MapsTo κ_inv V U ∧
      LeftInvOn κ_inv κ U ∧ RightInvOn κ_inv κ V ∧ ∀ y ∈ U, (y ∈ Y ↔ (κ y).2 = 0)) := rfl

/-- `Y` is a **clean `r`-dimensional submanifold** of `Ω` (`0 ≤ r ≤ finrank ℝ E`). -/
@[expose] def IsCleanSubmanifold (Ω : Opens E) (Y : Set E) (r : ℕ) : Prop :=
  r ≤ Module.finrank ℝ E ∧ IsOpen ((Ω : Set E) \ Y) ∧
  ∀ x ∈ (Ω : Set E) ∩ Y,
    ∃ U V κ κ_inv, IsSubmanifoldChartAt Ω Y r (Module.finrank ℝ E - r) x U V κ κ_inv

theorem isCleanSubmanifold_def (Ω : Opens E) (Y : Set E) (r : ℕ) :
    IsCleanSubmanifold Ω Y r =
      (r ≤ Module.finrank ℝ E ∧ IsOpen ((Ω : Set E) \ Y) ∧
      ∀ x ∈ (Ω : Set E) ∩ Y,
        ∃ U V κ κ_inv, IsSubmanifoldChartAt Ω Y r (Module.finrank ℝ E - r) x U V κ κ_inv) := rfl

@[grind =]
theorem isCleanSubmanifold_iff {Ω : Opens E} {Y : Set E} {r : ℕ} :
    IsCleanSubmanifold Ω Y r ↔
      r ≤ Module.finrank ℝ E ∧ IsOpen ((Ω : Set E) \ Y) ∧
      ∀ x ∈ (Ω : Set E) ∩ Y,
        ∃ U V κ κ_inv, IsSubmanifoldChartAt Ω Y r (Module.finrank ℝ E - r) x U V κ κ_inv := Iff.rfl

/-- Clean submanifolds restrict to smaller open sets `Ω' ≤ Ω`. -/
theorem IsCleanSubmanifold.mono_opens {Ω Ω' : Opens E} {Y : Set E} {r : ℕ} (hle : Ω' ≤ Ω)
    (hY : IsCleanSubmanifold Ω Y r) :
    IsCleanSubmanifold Ω' Y r := by
  refine ⟨hY.1, ?_, fun x hx ↦ ?_⟩
  · have heq : (Ω' : Set E) \ Y = (Ω' : Set E) ∩ ((Ω : Set E) \ Y) := by
      ext y; exact ⟨fun ⟨hy, hyY⟩ ↦ ⟨hy, hle hy, hyY⟩, fun ⟨hy, _, hyY⟩ ↦ ⟨hy, hyY⟩⟩
    rw [heq]; exact Ω'.isOpen.inter hY.2.1
  · obtain ⟨U, V, κ, κinv, hdim, hUo, _, hxU, hVo, hκ, hκinv, hUV, hVU, hleft, hright, hYeq⟩ :=
      hY.2.2 x ⟨hle hx.1, hx.2⟩
    obtain ⟨W₀, hW₀_open, hpre⟩ := continuousOn_iff'.1 hκinv.continuousOn (Ω' : Set E) Ω'.isOpen
    refine ⟨U ∩ Ω', W₀ ∩ V, κ, κinv, hdim, hUo.inter Ω'.isOpen, inter_subset_right,
      ⟨hxU, hx.1⟩, hW₀_open.inter hVo, hκ.mono inter_subset_left, hκinv.mono inter_subset_right,
      fun y hy ↦ ?_, fun p hp ↦ ?_, hleft.mono inter_subset_left,
      hright.mono inter_subset_right, fun y hy ↦ hYeq y hy.1⟩
    · rw [← hpre]; refine ⟨?_, hUV hy.1⟩
      change κinv (κ y) ∈ (Ω' : Set E); rw [hleft hy.1]; exact hy.2
    · rw [← hpre] at hp; exact ⟨hVU hp.2, hp.1⟩

/-- Smooth **paired submanifold-straightening chart** around `x` for nested submanifolds
`Y₀ ⊆ Y₁` in `Ω`, with ambient dimension `d + k₂ + k₁ = finrank ℝ E`. -/
@[expose] def IsPairedSubmanifoldChartAt (Ω : Opens E) (Y₀ Y₁ : Set E) (d k₂ k₁ : ℕ) (x : E)
    (U : Set E)
    (V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁)))
    (κ : E → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁))
    (κ_inv :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁) → E) :
    Prop :=
  d + k₂ + k₁ = Module.finrank ℝ E ∧ IsOpen U ∧ U ⊆ Ω ∧ x ∈ U ∧ IsOpen V ∧
  ContDiffOn ℝ ∞ κ U ∧ ContDiffOn ℝ ∞ κ_inv V ∧ MapsTo κ U V ∧ MapsTo κ_inv V U ∧
  LeftInvOn κ_inv κ U ∧ RightInvOn κ_inv κ V ∧
  (∀ y ∈ U, y ∈ Y₁ ↔ (κ y).2.1 = 0) ∧ (∀ y ∈ U, y ∈ Y₀ ↔ (κ y).2.1 = 0 ∧ (κ y).2.2 = 0)

theorem isPairedSubmanifoldChartAt_def (Ω : Opens E) (Y₀ Y₁ : Set E) (d k₂ k₁ : ℕ) (x : E)
    (U : Set E)
    (V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁)))
    (κ : E → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁))
    (κ_inv :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁) → E) :
    IsPairedSubmanifoldChartAt Ω Y₀ Y₁ d k₂ k₁ x U V κ κ_inv =
      (d + k₂ + k₁ = Module.finrank ℝ E ∧ IsOpen U ∧ U ⊆ Ω ∧ x ∈ U ∧ IsOpen V ∧
      ContDiffOn ℝ ∞ κ U ∧ ContDiffOn ℝ ∞ κ_inv V ∧ MapsTo κ U V ∧ MapsTo κ_inv V U ∧
      LeftInvOn κ_inv κ U ∧ RightInvOn κ_inv κ V ∧
      (∀ y ∈ U, y ∈ Y₁ ↔ (κ y).2.1 = 0) ∧
      (∀ y ∈ U, y ∈ Y₀ ↔ (κ y).2.1 = 0 ∧ (κ y).2.2 = 0)) := rfl

/-- `(Y₀, Y₁)` is a **clean nested submanifold pair** of dimensions `(d, d + k₁)` and codimension
`k₂` in `Ω` (`d + k₂ + k₁ = finrank ℝ E`). -/
@[expose] def IsCleanPairedSubmanifold (Ω : Opens E) (Y₀ Y₁ : Set E) (d k₂ k₁ : ℕ) : Prop :=
  d + k₂ + k₁ = Module.finrank ℝ E ∧ Y₀ ⊆ Y₁ ∧
  IsCleanSubmanifold Ω Y₀ d ∧ IsCleanSubmanifold Ω Y₁ (d + k₁) ∧
  ∀ x ∈ (Ω : Set E) ∩ Y₀,
    ∃ U V κ κ_inv, IsPairedSubmanifoldChartAt Ω Y₀ Y₁ d k₂ k₁ x U V κ κ_inv

theorem isCleanPairedSubmanifold_def (Ω : Opens E) (Y₀ Y₁ : Set E) (d k₂ k₁ : ℕ) :
    IsCleanPairedSubmanifold Ω Y₀ Y₁ d k₂ k₁ =
      (d + k₂ + k₁ = Module.finrank ℝ E ∧ Y₀ ⊆ Y₁ ∧ IsCleanSubmanifold Ω Y₀ d ∧
      IsCleanSubmanifold Ω Y₁ (d + k₁) ∧
      ∀ x ∈ (Ω : Set E) ∩ Y₀,
        ∃ U V κ κ_inv, IsPairedSubmanifoldChartAt Ω Y₀ Y₁ d k₂ k₁ x U V κ κ_inv) := rfl

variable [FiniteDimensional ℝ E]

/-- Every affine subspace `x₀ +ᵥ (W : Set E)` is a clean `(Module.finrank ℝ W)`-dimensional
submanifold of `Ω`. -/
theorem isCleanSubmanifold_vadd_submodule (Ω : Opens E) (x₀ : E) (W : Submodule ℝ E) :
    IsCleanSubmanifold Ω (x₀ +ᵥ (W : Set E)) (Module.finrank ℝ W) := by
  let r := Module.finrank ℝ W
  let k := Module.finrank ℝ E - r
  have hr_le : r ≤ Module.finrank ℝ E := Submodule.finrank_le W
  have hrk : r + k = Module.finrank ℝ E := Nat.add_sub_of_le hr_le
  have hk_orth : Module.finrank ℝ Wᗮ = k := by
    have := Submodule.finrank_add_finrank_orthogonal W; omega
  have hclosed : IsClosed (x₀ +ᵥ (W : Set E)) := by
    have heq : x₀ +ᵥ (W : Set E) = (fun x ↦ -x₀ + x) ⁻¹' (W : Set E) := by
      ext y; refine ⟨?_, fun h ↦ ⟨-x₀ + y, h, by simp [vadd_eq_add]⟩⟩
      rintro ⟨w, hw, rfl⟩; simpa [vadd_eq_add] using hw
    rw [heq]; exact W.isClosed_of_finiteDimensional.preimage (continuous_const.add continuous_id)
  refine ⟨hr_le, Ω.isOpen.sdiff hclosed, fun x hx ↦ ?_⟩
  obtain ⟨w₀, hw₀, rfl⟩ := mem_vadd_set.1 hx.2
  let e₁ : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) := (stdOrthonormalBasis ℝ W).repr
  let e₂ : Wᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hk_orth)).repr
  let L : E → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k) :=
    fun z ↦ (e₁ (W.orthogonalProjectionOnto z), e₂ (Wᗮ.orthogonalProjectionOnto z))
  let L_inv : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k) → E :=
    fun p ↦ (e₁.symm p.1 : E) + (e₂.symm p.2 : E)
  have hL_sm : ContDiff ℝ ∞ L :=
    (e₁.toContinuousLinearEquiv.contDiff.comp W.orthogonalProjectionOnto.contDiff).prodMk
      (e₂.toContinuousLinearEquiv.contDiff.comp Wᗮ.orthogonalProjectionOnto.contDiff)
  have hLinv_sm : ContDiff ℝ ∞ L_inv :=
    ((W.subtypeL.contDiff.comp e₁.symm.toContinuousLinearEquiv.contDiff).comp contDiff_fst).add
      ((Wᗮ.subtypeL.contDiff.comp e₂.symm.toContinuousLinearEquiv.contDiff).comp contDiff_snd)
  have hL_left (z : E) : L_inv (L z) = z := by
    dsimp only [L, L_inv]
    rw [e₁.symm_apply_apply, e₂.symm_apply_apply, ← W.starProjection_apply,
      ← Wᗮ.starProjection_apply]
    exact W.starProjection_add_starProjection_orthogonal z
  have hL_right (p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k)) : L (L_inv p) = p := by
    dsimp only [L, L_inv]
    have h₁ : W.orthogonalProjectionOnto ((e₁.symm p.1 : E) + (e₂.symm p.2 : E)) = e₁.symm p.1 := by
      rw [map_add, W.orthogonalProjectionOnto_mem_subspace_eq_self (e₁.symm p.1),
        (W.orthogonalProjectionOnto_eq_zero_iff).2 (by simp), add_zero]
    have h₂ : Wᗮ.orthogonalProjectionOnto ((e₁.symm p.1 : E) + (e₂.symm p.2 : E)) =
        e₂.symm p.2 := by
      rw [map_add, Wᗮ.orthogonalProjectionOnto_mem_subspace_eq_self (e₂.symm p.2),
        (Wᗮ.orthogonalProjectionOnto_eq_zero_iff).2
          (W.le_orthogonal_orthogonal (e₁.symm p.1).2), zero_add]
    rw [h₁, h₂, e₁.apply_symm_apply, e₂.apply_symm_apply]
  let κ := fun y ↦ L (y - (x₀ +ᵥ w₀))
  let κ_inv := fun p ↦ (x₀ +ᵥ w₀) + L_inv p
  have hκ_sm : ContDiff ℝ ∞ κ := hL_sm.comp (contDiff_id.sub contDiff_const)
  have hκinv_sm : ContDiff ℝ ∞ κ_inv := contDiff_const.add hLinv_sm
  refine ⟨(Ω : Set E), κ_inv ⁻¹' (Ω : Set E), κ, κ_inv, hrk, Ω.isOpen, subset_rfl, hx.1,
    Ω.isOpen.preimage hκinv_sm.continuous, hκ_sm.contDiffOn, hκinv_sm.contDiffOn,
    fun y hy ↦ by change κ_inv (κ y) ∈ (Ω : Set E); simpa [κ, κ_inv, hL_left] using hy,
    fun _ hp ↦ hp,
    fun y _ ↦ by dsimp only [κ, κ_inv]; rw [hL_left, add_sub_cancel],
    fun p _ ↦ by dsimp only [κ, κ_inv]; rw [add_sub_cancel_left, hL_right],
    fun y _ ↦ ?_⟩
  dsimp only [κ, L]
  rw [e₂.map_eq_zero_iff, Wᗮ.orthogonalProjectionOnto_eq_zero_iff, W.orthogonal_orthogonal]
  refine ⟨?_, fun hmem ↦ ⟨w₀ + (y - (x₀ +ᵥ w₀)), W.add_mem hw₀ hmem, by
    simp only [vadd_eq_add]; abel⟩⟩
  rintro ⟨w, hw, rfl⟩
  have hsub : (x₀ +ᵥ w) - (x₀ +ᵥ w₀) = w - w₀ := by simp only [vadd_eq_add]; abel
  rw [hsub]; exact W.sub_mem hw hw₀

theorem isCleanSubmanifold_submodule (Ω : Opens E) (W : Submodule ℝ E) :
    IsCleanSubmanifold Ω (W : Set E) (Module.finrank ℝ W) := by
  simpa using isCleanSubmanifold_vadd_submodule Ω 0 W

/-- Every singleton `{x₀}` is a clean `0`-dimensional submanifold of `Ω`. -/
theorem isCleanSubmanifold_singleton (Ω : Opens E) (x₀ : E) :
    IsCleanSubmanifold Ω {x₀} 0 := by
  have h := isCleanSubmanifold_vadd_submodule Ω x₀ (⊥ : Submodule ℝ E)
  have hset : x₀ +ᵥ ((⊥ : Submodule ℝ E) : Set E) = {x₀} := by ext y; simp
  rwa [hset, finrank_bot] at h

/-- Any point-in-affine-subspace pair `({x₀}, x₀ +ᵥ (W₁ : Set E))` forms a clean paired
submanifold of `Ω` with `d = 0`, `k₂ = finrank W₁ᗮ`, `k₁ = finrank W₁` (instantiating the
prototype `d = 0, k₁ = 1, k₂ = finrank E - 1` geometry when `finrank W₁ = 1`). -/
theorem isCleanPairedSubmanifold_singleton_vadd_submodule (Ω : Opens E) (x₀ : E)
    (W₁ : Submodule ℝ E) :
    IsCleanPairedSubmanifold Ω {x₀} (x₀ +ᵥ (W₁ : Set E))
      0 (Module.finrank ℝ W₁ᗮ) (Module.finrank ℝ W₁) := by
  let k₂ := Module.finrank ℝ W₁ᗮ; let k₁ := Module.finrank ℝ W₁
  have hsum : 0 + k₂ + k₁ = Module.finrank ℝ E := by
    have := Submodule.finrank_add_finrank_orthogonal W₁; omega
  have hsub : ({x₀} : Set E) ⊆ x₀ +ᵥ (W₁ : Set E) :=
    singleton_subset_iff.2 ⟨0, W₁.zero_mem, by simp⟩
  have hclean₁ : IsCleanSubmanifold Ω (x₀ +ᵥ (W₁ : Set E)) (0 + k₁) := by
    simpa using isCleanSubmanifold_vadd_submodule Ω x₀ W₁
  refine ⟨hsum, hsub, isCleanSubmanifold_singleton Ω x₀, hclean₁, fun x ⟨hxΩ, hx_eq⟩ ↦ ?_⟩
  have hx₀ : x₀ ∈ Ω := mem_singleton_iff.1 hx_eq ▸ hxΩ
  rw [mem_singleton_iff.1 hx_eq]
  let e₂ : W₁ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k₂) := (stdOrthonormalBasis ℝ W₁ᗮ).repr
  let e₁ : W₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k₁) := (stdOrthonormalBasis ℝ W₁).repr
  let L : E → EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁) :=
    fun z ↦ (0, (e₂ (W₁ᗮ.orthogonalProjectionOnto z), e₁ (W₁.orthogonalProjectionOnto z)))
  let L_inv :
      EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁) → E :=
    fun p ↦ (e₂.symm p.2.1 : E) + (e₁.symm p.2.2 : E)
  have hL_sm : ContDiff ℝ ∞ L :=
    contDiff_const.prodMk
      ((e₂.toContinuousLinearEquiv.contDiff.comp W₁ᗮ.orthogonalProjectionOnto.contDiff).prodMk
        (e₁.toContinuousLinearEquiv.contDiff.comp W₁.orthogonalProjectionOnto.contDiff))
  have hLinv_sm : ContDiff ℝ ∞ L_inv :=
    ((W₁ᗮ.subtypeL.contDiff.comp e₂.symm.toContinuousLinearEquiv.contDiff).comp
      (contDiff_fst.comp contDiff_snd)).add
      ((W₁.subtypeL.contDiff.comp e₁.symm.toContinuousLinearEquiv.contDiff).comp
        (contDiff_snd.comp contDiff_snd))
  have hL_left (z : E) : L_inv (L z) = z := by
    dsimp only [L, L_inv]
    rw [e₂.symm_apply_apply, e₁.symm_apply_apply, ← W₁ᗮ.starProjection_apply,
      ← W₁.starProjection_apply, add_comm]
    exact W₁.starProjection_add_starProjection_orthogonal z
  have hL_right
      (p : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁)) :
      L (L_inv p) = p := by
    dsimp only [L, L_inv]
    have h₂ : W₁ᗮ.orthogonalProjectionOnto ((e₂.symm p.2.1 : E) + (e₁.symm p.2.2 : E)) =
        e₂.symm p.2.1 := by
      rw [map_add, W₁ᗮ.orthogonalProjectionOnto_mem_subspace_eq_self (e₂.symm p.2.1),
        W₁ᗮ.orthogonalProjectionOnto_eq_zero_iff.2
          (W₁.le_orthogonal_orthogonal (e₁.symm p.2.2).2), add_zero]
    have h₁ : W₁.orthogonalProjectionOnto ((e₂.symm p.2.1 : E) + (e₁.symm p.2.2 : E)) =
        e₁.symm p.2.2 := by
      rw [map_add, W₁.orthogonalProjectionOnto_mem_subspace_eq_self (e₁.symm p.2.2),
        W₁.orthogonalProjectionOnto_eq_zero_iff.2 (by simp), zero_add]
    exact Prod.ext (Subsingleton.elim _ _)
      (by rw [h₂, h₁, e₂.apply_symm_apply, e₁.apply_symm_apply])
  let κ := fun y ↦ L (y - x₀)
  let κ_inv := fun p ↦ x₀ + L_inv p
  have hκ_sm : ContDiff ℝ ∞ κ := hL_sm.comp (contDiff_id.sub contDiff_const)
  have hκinv_sm : ContDiff ℝ ∞ κ_inv := contDiff_const.add hLinv_sm
  refine ⟨(Ω : Set E), κ_inv ⁻¹' (Ω : Set E), κ, κ_inv, hsum, Ω.isOpen, subset_rfl, hx₀,
    Ω.isOpen.preimage hκinv_sm.continuous, hκ_sm.contDiffOn, hκinv_sm.contDiffOn,
    fun y hy ↦ by change κ_inv (κ y) ∈ (Ω : Set E); simpa [κ, κ_inv, hL_left] using hy,
    fun _ hp ↦ hp,
    fun y _ ↦ by dsimp only [κ, κ_inv]; rw [hL_left, add_sub_cancel],
    fun p _ ↦ by dsimp only [κ, κ_inv]; rw [add_sub_cancel_left, hL_right],
    fun y _ ↦ ?_, fun y _ ↦ ?_⟩
  · dsimp only [κ, L]
    rw [e₂.map_eq_zero_iff, W₁ᗮ.orthogonalProjectionOnto_eq_zero_iff, W₁.orthogonal_orthogonal]
    refine ⟨?_, fun hmem ↦ ⟨y - x₀, hmem, by simp [vadd_eq_add]⟩⟩
    rintro ⟨w, hw, rfl⟩; simpa [vadd_eq_add] using hw
  · dsimp only [κ, L]; rw [e₂.map_eq_zero_iff, e₁.map_eq_zero_iff, mem_singleton_iff]
    refine ⟨by rintro rfl; simp, fun ⟨h₂0, h₁0⟩ ↦ ?_⟩
    have hz := hL_left (y - x₀); dsimp only [L, L_inv] at hz
    rw [e₂.symm_apply_apply, e₁.symm_apply_apply, h₂0, h₁0, Submodule.coe_zero,
      Submodule.coe_zero, add_zero] at hz
    exact sub_eq_zero.1 hz.symm

end SubmanifoldCharts

/-! ### 3. Conormal Symbol Class and Melrose–Uhlmann Paired Symbol Class -/

section SymbolClasses

/-- Hörmander's **conormal symbol order** $m + \frac{r+k}{4} - \frac{k}{2}$ ($n = r + k$). -/
@[expose] def conormalSymbolOrder (r k : ℕ) (m : ℝ) : ℝ :=
  m + ((r + k : ℝ) / 4) - ((k : ℝ) / 2)

theorem conormalSymbolOrder_def (r k : ℕ) (m : ℝ) :
    conormalSymbolOrder r k m = m + ((r + k : ℝ) / 4) - ((k : ℝ) / 2) := rfl

@[simp, grind =]
theorem conormalSymbolOrder_zero_self_div_four (n : ℕ) :
    conormalSymbolOrder 0 n ((n : ℝ) / 4) = 0 := by
  rw [conormalSymbolOrder_def]; push_cast; ring

/-- `a : ℝ^r × ℝ^k → ℂ` is a **conormal amplitude of order `m`**
($a \in S^{m + n/4 - (n-r)/2}(\mathbb{R}^r \times \mathbb{R}^k)$). -/
@[expose] def IsConormalAmplitude (r k : ℕ) (m : ℝ)
    (a : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k) → ℂ) : Prop :=
  ContDiff ℝ ∞ a ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin r)), IsCompact K → ∀ α β : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x' ∈ K, ∀ (ξ'' : EuclideanSpace ℝ (Fin k))
        (u : Fin α → EuclideanSpace ℝ (Fin r)) (w : Fin β → EuclideanSpace ℝ (Fin k)),
        ‖iteratedFDeriv ℝ (α + β) a (x', ξ'')
            (Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, w i)))‖ ≤
          C * (1 + ‖ξ''‖ ^ 2) ^ ((conormalSymbolOrder r k m - β) / 2) *
            (∏ i, ‖u i‖) * ∏ i, ‖w i‖

theorem isConormalAmplitude_def (r k : ℕ) (m : ℝ)
    (a : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k) → ℂ) :
    IsConormalAmplitude r k m a =
      (ContDiff ℝ ∞ a ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin r)), IsCompact K → ∀ α β : ℕ, ∃ C : ℝ, 0 ≤ C ∧
          ∀ x' ∈ K, ∀ (ξ'' : EuclideanSpace ℝ (Fin k))
            (u : Fin α → EuclideanSpace ℝ (Fin r)) (w : Fin β → EuclideanSpace ℝ (Fin k)),
            ‖iteratedFDeriv ℝ (α + β) a (x', ξ'')
                (Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, w i)))‖ ≤
              C * (1 + ‖ξ''‖ ^ 2) ^ ((conormalSymbolOrder r k m - β) / 2) *
                (∏ i, ‖u i‖) * ∏ i, ‖w i‖) := rfl

@[simp]
theorem isConormalAmplitude_zero (r k : ℕ) (m : ℝ) : IsConormalAmplitude r k m 0 :=
  ⟨contDiff_const, fun _ _ _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ ↦ by simp [iteratedFDeriv_zero]⟩⟩

theorem IsConormalAmplitude.add {r k : ℕ} {m : ℝ}
    {a₁ a₂ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k) → ℂ}
    (h₁ : IsConormalAmplitude r k m a₁) (h₂ : IsConormalAmplitude r k m a₂) :
    IsConormalAmplitude r k m (a₁ + a₂) := by
  refine ⟨h₁.1.add h₂.1, fun K hK α β ↦ ?_⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := h₁.2 K hK α β; obtain ⟨C₂, hC₂, hb₂⟩ := h₂.2 K hK α β
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x' hx' ξ'' u w ↦ ?_⟩
  rw [iteratedFDeriv_add_apply (h₁.1.contDiffAt.of_le (mod_cast le_top))
    (h₂.1.contDiffAt.of_le (mod_cast le_top)), add_apply]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ _ + _ := add_le_add (hb₁ x' hx' ξ'' u w) (hb₂ x' hx' ξ'' u w)
    _ = (C₁ + C₂) * (1 + ‖ξ''‖ ^ 2) ^ ((conormalSymbolOrder r k m - β) / 2) *
        (∏ i, ‖u i‖) * ∏ i, ‖w i‖ := by ring

theorem IsConormalAmplitude.smul {r k : ℕ} {m : ℝ} (c : ℂ)
    {a : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k) → ℂ}
    (ha : IsConormalAmplitude r k m a) : IsConormalAmplitude r k m (c • a) := by
  refine ⟨ha.1.const_smul c, fun K hK α β ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := ha.2 K hK α β
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun x' hx' ξ'' u w ↦ ?_⟩
  rw [iteratedFDeriv_const_smul_apply (ha.1.contDiffAt.of_le (mod_cast le_top)),
    smul_apply, norm_smul]
  calc ‖c‖ * ‖_‖ ≤ ‖c‖ * _ := mul_le_mul_of_nonneg_left (hb x' hx' ξ'' u w) (norm_nonneg c)
    _ = (‖c‖ * C) * (1 + ‖ξ''‖ ^ 2) ^ ((conormalSymbolOrder r k m - β) / 2) *
        (∏ i, ‖u i‖) * ∏ i, ‖w i‖ := by ring

theorem IsConormalAmplitude.neg {r k : ℕ} {m : ℝ}
    {a : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k) → ℂ}
    (ha : IsConormalAmplitude r k m a) : IsConormalAmplitude r k m (-a) := by
  simpa using ha.smul (-1 : ℂ)

theorem IsConormalAmplitude.sub {r k : ℕ} {m : ℝ}
    {a₁ a₂ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k) → ℂ}
    (h₁ : IsConormalAmplitude r k m a₁) (h₂ : IsConormalAmplitude r k m a₂) :
    IsConormalAmplitude r k m (a₁ - a₂) := by simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsConormalAmplitude.mono {r k : ℕ} {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂)
    {a : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k) → ℂ}
    (ha : IsConormalAmplitude r k m₁ a) : IsConormalAmplitude r k m₂ a := by
  refine ⟨ha.1, fun K hK α β ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := ha.2 K hK α β
  refine ⟨C, hC, fun x' hx' ξ'' u w ↦ (hb x' hx' ξ'' u w).trans ?_⟩
  have hexp : (conormalSymbolOrder r k m₁ - β) / 2 ≤ (conormalSymbolOrder r k m₂ - β) / 2 := by
    simp only [conormalSymbolOrder_def]; linarith
  have hbase : (1 : ℝ) ≤ 1 + ‖ξ''‖ ^ 2 := by linarith [sq_nonneg ‖ξ''‖]
  rw [mul_assoc _ (∏ i, ‖u i‖), mul_assoc _ (∏ i, ‖u i‖)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hexp) hC) (by positivity)

/-- Every constant amplitude `(x', ξ'') ↦ c` belongs to `IsConormalAmplitude 0 n (n / 4)`. -/
theorem isConormalAmplitude_const (n : ℕ) (c : ℂ) :
    IsConormalAmplitude 0 n ((n : ℝ) / 4)
      (fun _ : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin n) ↦ c) := by
  refine ⟨contDiff_const, fun _ _ α β ↦ ⟨‖c‖, norm_nonneg c, fun _ _ _ _ _ ↦ ?_⟩⟩
  rcases Nat.eq_zero_or_pos (α + β) with h0 | hpos
  · have hα : α = 0 := Nat.eq_zero_of_add_eq_zero_right h0
    have hβ : β = 0 := Nat.eq_zero_of_add_eq_zero_left h0
    subst hα; subst hβ; simp [iteratedFDeriv_zero_apply]
  · rw [iteratedFDeriv_const_of_ne hpos.ne']
    simp only [Pi.zero_apply, zero_apply, norm_zero]; positivity

/-- Sharpness of critical order `n / 4` for constant amplitudes: in positive dimension `0 < n`,
no nonzero constant `c ≠ 0` belongs to `IsConormalAmplitude 0 n m'` for `m' < n / 4`. -/
theorem not_isConormalAmplitude_const_lt {n : ℕ} (hn : 0 < n) {c : ℂ} (hc : c ≠ 0)
    {m' : ℝ} (hm' : m' < (n : ℝ) / 4) :
    ¬ IsConormalAmplitude 0 n m'
      (fun _ : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin n) ↦ c) := by
  intro ha
  obtain ⟨C, hC, hb⟩ := ha.2 {0} isCompact_singleton 0 0
  let α : ℝ := -conormalSymbolOrder 0 n m' / 2
  have hα : 0 < α := by dsimp [α]; rw [conormalSymbolOrder_def]; push_cast; linarith
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
  let B : ℝ := (2 * (C + 1)) / ‖c‖
  have hB_pos : 0 < B := div_pos (by linarith) hc_pos
  let R : ℝ := max 1 (B ^ ((1 : ℝ) / (2 * α)))
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  let ξ'' : EuclideanSpace ℝ (Fin n) := R • EuclideanSpace.single ⟨0, hn⟩ 1
  have hξ_norm : ‖ξ''‖ = R := by simp [ξ'', norm_smul, Real.norm_of_nonneg hR_pos.le]
  have hval := hb 0 rfl ξ'' Fin.elim0 Fin.elim0
  simp only [Nat.add_zero, iteratedFDeriv_zero_apply, CharP.cast_eq_zero, sub_zero,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hval
  have hbase_ge : R ^ (2 : ℝ) ≤ 1 + ‖ξ''‖ ^ 2 := by rw [hξ_norm, Real.rpow_two]; linarith
  have hpow_ge : R ^ (2 * α) ≤ (1 + ‖ξ''‖ ^ 2) ^ α := by
    rw [show 2 * α = (2 : ℝ) * α by ring, Real.rpow_mul hR_pos.le]
    exact Real.rpow_le_rpow (by positivity) hbase_ge hα.le
  have hR_pow_ge : B ≤ R ^ (2 * α) := by
    have hge : B ^ ((1 : ℝ) / (2 * α)) ≤ R := le_max_right _ _
    have h2α : (0 : ℝ) ≤ 2 * α := by positivity
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) hge h2α
    have hne : 2 * α ≠ 0 := by positivity
    rwa [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hne, Real.rpow_one] at h
  have hrpow_le : (1 + ‖ξ''‖ ^ 2) ^ (conormalSymbolOrder 0 n m' / 2) ≤ ‖c‖ / (2 * (C + 1)) := by
    rw [show conormalSymbolOrder 0 n m' / 2 = -α by dsimp [α]; ring, Real.rpow_neg (by positivity)]
    have hinv := inv_anti₀ hB_pos (hR_pow_ge.trans hpow_ge)
    simpa [B, inv_div] using hinv
  have hlt : C * (1 + ‖ξ''‖ ^ 2) ^ (conormalSymbolOrder 0 n m' / 2) < ‖c‖ := by
    calc C * (1 + ‖ξ''‖ ^ 2) ^ (conormalSymbolOrder 0 n m' / 2)
        ≤ (C + 1) * (‖c‖ / (2 * (C + 1))) :=
          mul_le_mul (by linarith) hrpow_le (by positivity) (by positivity)
      _ = ‖c‖ / 2 := by field_simp
      _ < ‖c‖ := half_lt_self hc_pos
  exact hlt.not_ge hval

/-- Cutting off any `TauCeti.HomogeneousSymbol` of degree `conormalSymbolOrder r k m` by
`χ : TauCeti.FrequencyCutoff` produces a conormal amplitude of order `m`. -/
theorem isConormalAmplitude_of_homogeneousSymbol (r k : ℕ) (m : ℝ)
    (χ : TauCeti.FrequencyCutoff (EuclideanSpace ℝ (Fin k)))
    (s : TauCeti.HomogeneousSymbol (EuclideanSpace ℝ (Fin r)) (EuclideanSpace ℝ (Fin k))
      ℂ ℂ (conormalSymbolOrder r k m)) :
    IsConormalAmplitude r k m (fun p ↦ (χ p.2 • s.coefficient p) 1) := by
  let eval1 : (ℂ →L[ℂ] ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ
  have heval1_norm : ‖eval1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    simpa [eval1] using L.le_opNorm (1 : ℂ)
  have hsm : ContDiff ℝ ∞ fun p ↦ χ p.2 • s.coefficient p := s.contDiff_smul_coefficient χ
  refine ⟨eval1.contDiff.comp hsm, fun K hK α β ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := s.exists_norm_iteratedFDeriv_smul_coefficient_le χ hK α β
  refine ⟨C, hC, fun x' hx' ξ'' u w ↦ ?_⟩
  have hcomp := eval1.iteratedFDeriv_comp_left hsm.contDiffAt (x := (x', ξ'')) (i := α + β)
    (mod_cast le_top)
  change ‖iteratedFDeriv ℝ (α + β) (eval1 ∘ fun p ↦ χ p.2 • s.coefficient p) (x', ξ'')
      (Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, w i)))‖ ≤ _
  rw [hcomp]
  calc ‖eval1 (iteratedFDeriv ℝ (α + β) (fun p ↦ χ p.2 • s.coefficient p) (x', ξ'')
          (Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, w i))))‖
      ≤ ‖eval1‖ * ‖iteratedFDeriv ℝ (α + β) (fun p ↦ χ p.2 • s.coefficient p) (x', ξ'')
          (Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, w i)))‖ := eval1.le_opNorm _
    _ ≤ 1 * (C * (1 + ‖ξ''‖ ^ 2) ^ ((conormalSymbolOrder r k m - β) / 2) *
          (∏ i, ‖u i‖) * ∏ i, ‖w i‖) :=
        mul_le_mul heval1_norm (hb x' hx' ξ'' u w) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Melrose–Uhlmann's **paired symbol bi-orders**
$(M, M') = (p - \frac{d + k_2 + k_1}{4} + \frac{k_1}{2} + \frac{d}{2},\; l - \frac{k_1}{2})$. -/
@[expose] def pairedSymbolOrders (d k₂ k₁ : ℕ) (p l : ℝ) : ℝ × ℝ :=
  (p - ((d + k₂ + k₁ : ℝ) / 4) + ((k₁ : ℝ) / 2) + ((d : ℝ) / 2), l - ((k₁ : ℝ) / 2))

theorem pairedSymbolOrders_def (d k₂ k₁ : ℕ) (p l : ℝ) :
    pairedSymbolOrders d k₂ k₁ p l =
      (p - ((d + k₂ + k₁ : ℝ) / 4) + ((k₁ : ℝ) / 2) + ((d : ℝ) / 2), l - ((k₁ : ℝ) / 2)) := rfl

/-- `b : ℝ^d × ℝ^{k₂} × ℝ^{k₁} → ℂ` is a **paired conormal amplitude** of bi-order `(p, l)` in
the Melrose–Uhlmann paired symbol class $S^{M, M'}$. -/
@[expose] def IsPairedConormalAmplitude (d k₂ k₁ : ℕ) (p l : ℝ)
    (b : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁) → ℂ) :
    Prop :=
  ContDiff ℝ ∞ b ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ α β γ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x''' ∈ K, ∀ (ξ'' : EuclideanSpace ℝ (Fin k₂)) (ξ' : EuclideanSpace ℝ (Fin k₁))
        (u : Fin α → EuclideanSpace ℝ (Fin d)) (v : Fin β → EuclideanSpace ℝ (Fin k₁))
        (w : Fin γ → EuclideanSpace ℝ (Fin k₂)),
        ‖iteratedFDeriv ℝ ((α + β) + γ) b (x''', (ξ'', ξ'))
            (Fin.append (Fin.append (fun i ↦ (u i, (0, 0))) (fun i ↦ (0, (0, v i))))
              (fun i ↦ (0, (w i, 0))))‖ ≤
          C * (1 + ‖ξ'‖ ^ 2 + ‖ξ''‖ ^ 2) ^ (((pairedSymbolOrders d k₂ k₁ p l).1 - γ) / 2) *
            (1 + ‖ξ'‖ ^ 2) ^ (((pairedSymbolOrders d k₂ k₁ p l).2 - β) / 2) *
            (∏ i, ‖u i‖) * (∏ i, ‖v i‖) * ∏ i, ‖w i‖

theorem isPairedConormalAmplitude_def (d k₂ k₁ : ℕ) (p l : ℝ)
    (b : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁) → ℂ) :
    IsPairedConormalAmplitude d k₂ k₁ p l b =
      (ContDiff ℝ ∞ b ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ α β γ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
          ∀ x''' ∈ K, ∀ (ξ'' : EuclideanSpace ℝ (Fin k₂)) (ξ' : EuclideanSpace ℝ (Fin k₁))
            (u : Fin α → EuclideanSpace ℝ (Fin d)) (v : Fin β → EuclideanSpace ℝ (Fin k₁))
            (w : Fin γ → EuclideanSpace ℝ (Fin k₂)),
            ‖iteratedFDeriv ℝ ((α + β) + γ) b (x''', (ξ'', ξ'))
                (Fin.append (Fin.append (fun i ↦ (u i, (0, 0))) (fun i ↦ (0, (0, v i))))
                  (fun i ↦ (0, (w i, 0))))‖ ≤
              C * (1 + ‖ξ'‖ ^ 2 + ‖ξ''‖ ^ 2) ^ (((pairedSymbolOrders d k₂ k₁ p l).1 - γ) / 2) *
                (1 + ‖ξ'‖ ^ 2) ^ (((pairedSymbolOrders d k₂ k₁ p l).2 - β) / 2) *
                (∏ i, ‖u i‖) * (∏ i, ‖v i‖) * ∏ i, ‖w i‖) := rfl

@[simp]
theorem isPairedConormalAmplitude_zero (d k₂ k₁ : ℕ) (p l : ℝ) :
    IsPairedConormalAmplitude d k₂ k₁ p l 0 :=
  ⟨contDiff_const, fun _ _ _ _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ _ ↦ by simp [iteratedFDeriv_zero]⟩⟩

theorem IsPairedConormalAmplitude.add {d k₂ k₁ : ℕ} {p l : ℝ}
    {b₁ b₂ :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁) → ℂ}
    (h₁ : IsPairedConormalAmplitude d k₂ k₁ p l b₁)
    (h₂ : IsPairedConormalAmplitude d k₂ k₁ p l b₂) :
    IsPairedConormalAmplitude d k₂ k₁ p l (b₁ + b₂) := by
  refine ⟨h₁.1.add h₂.1, fun K hK α β γ ↦ ?_⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := h₁.2 K hK α β γ; obtain ⟨C₂, hC₂, hb₂⟩ := h₂.2 K hK α β γ
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x''' hx''' ξ'' ξ' u v w ↦ ?_⟩
  rw [iteratedFDeriv_add_apply (h₁.1.contDiffAt.of_le (mod_cast le_top))
    (h₂.1.contDiffAt.of_le (mod_cast le_top)), add_apply]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ _ + _ := add_le_add (hb₁ x''' hx''' ξ'' ξ' u v w) (hb₂ x''' hx''' ξ'' ξ' u v w)
    _ = (C₁ + C₂) *
          (1 + ‖ξ'‖ ^ 2 + ‖ξ''‖ ^ 2) ^ (((pairedSymbolOrders d k₂ k₁ p l).1 - γ) / 2) *
          (1 + ‖ξ'‖ ^ 2) ^ (((pairedSymbolOrders d k₂ k₁ p l).2 - β) / 2) *
          (∏ i, ‖u i‖) * (∏ i, ‖v i‖) * ∏ i, ‖w i‖ := by ring

theorem IsPairedConormalAmplitude.smul {d k₂ k₁ : ℕ} {p l : ℝ} (c : ℂ)
    {b : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁) → ℂ}
    (hb : IsPairedConormalAmplitude d k₂ k₁ p l b) :
    IsPairedConormalAmplitude d k₂ k₁ p l (c • b) := by
  refine ⟨hb.1.const_smul c, fun K hK α β γ ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hb.2 K hK α β γ
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun x''' hx''' ξ'' ξ' u v w ↦ ?_⟩
  rw [iteratedFDeriv_const_smul_apply (hb.1.contDiffAt.of_le (mod_cast le_top)),
    smul_apply, norm_smul]
  calc ‖c‖ * ‖_‖ ≤ ‖c‖ * _ :=
        mul_le_mul_of_nonneg_left (hbd x''' hx''' ξ'' ξ' u v w) (norm_nonneg c)
    _ = (‖c‖ * C) *
          (1 + ‖ξ'‖ ^ 2 + ‖ξ''‖ ^ 2) ^ (((pairedSymbolOrders d k₂ k₁ p l).1 - γ) / 2) *
          (1 + ‖ξ'‖ ^ 2) ^ (((pairedSymbolOrders d k₂ k₁ p l).2 - β) / 2) *
          (∏ i, ‖u i‖) * (∏ i, ‖v i‖) * ∏ i, ‖w i‖ := by ring

theorem IsPairedConormalAmplitude.neg {d k₂ k₁ : ℕ} {p l : ℝ}
    {b : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁) → ℂ}
    (hb : IsPairedConormalAmplitude d k₂ k₁ p l b) :
    IsPairedConormalAmplitude d k₂ k₁ p l (-b) := by simpa using hb.smul (-1 : ℂ)

theorem IsPairedConormalAmplitude.sub {d k₂ k₁ : ℕ} {p l : ℝ}
    {b₁ b₂ :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁) → ℂ}
    (h₁ : IsPairedConormalAmplitude d k₂ k₁ p l b₁)
    (h₂ : IsPairedConormalAmplitude d k₂ k₁ p l b₂) :
    IsPairedConormalAmplitude d k₂ k₁ p l (b₁ - b₂) := by simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsPairedConormalAmplitude.mono {d k₂ k₁ : ℕ} {p₁ p₂ l₁ l₂ : ℝ}
    (hp : p₁ ≤ p₂) (hl : l₁ ≤ l₂)
    {b : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁) → ℂ}
    (hb : IsPairedConormalAmplitude d k₂ k₁ p₁ l₁ b) :
    IsPairedConormalAmplitude d k₂ k₁ p₂ l₂ b := by
  refine ⟨hb.1, fun K hK α β γ ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hb.2 K hK α β γ
  refine ⟨C, hC, fun x''' hx''' ξ'' ξ' u v w ↦ (hbd x''' hx''' ξ'' ξ' u v w).trans ?_⟩
  have hw₁ := Real.rpow_le_rpow_of_exponent_le
    (by linarith [sq_nonneg ‖ξ'‖, sq_nonneg ‖ξ''‖] : (1 : ℝ) ≤ 1 + ‖ξ'‖ ^ 2 + ‖ξ''‖ ^ 2)
    (by simp only [pairedSymbolOrders_def]; linarith :
      ((pairedSymbolOrders d k₂ k₁ p₁ l₁).1 - γ) / 2 ≤
        ((pairedSymbolOrders d k₂ k₁ p₂ l₂).1 - γ) / 2)
  have hw₂ := Real.rpow_le_rpow_of_exponent_le
    (by linarith [sq_nonneg ‖ξ'‖] : (1 : ℝ) ≤ 1 + ‖ξ'‖ ^ 2)
    (by simp only [pairedSymbolOrders_def]; linarith :
      ((pairedSymbolOrders d k₂ k₁ p₁ l₁).2 - β) / 2 ≤
        ((pairedSymbolOrders d k₂ k₁ p₂ l₂).2 - β) / 2)
  have hmain : C * (1 + ‖ξ'‖ ^ 2 + ‖ξ''‖ ^ 2) ^ (((pairedSymbolOrders d k₂ k₁ p₁ l₁).1 - γ) / 2) *
        (1 + ‖ξ'‖ ^ 2) ^ (((pairedSymbolOrders d k₂ k₁ p₁ l₁).2 - β) / 2) ≤
      C * (1 + ‖ξ'‖ ^ 2 + ‖ξ''‖ ^ 2) ^ (((pairedSymbolOrders d k₂ k₁ p₂ l₂).1 - γ) / 2) *
        (1 + ‖ξ'‖ ^ 2) ^ (((pairedSymbolOrders d k₂ k₁ p₂ l₂).2 - β) / 2) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hw₁ hw₂ (by positivity) (by positivity)) hC
  calc _ = (C * (1 + ‖ξ'‖ ^ 2 + ‖ξ''‖ ^ 2) ^ (((pairedSymbolOrders d k₂ k₁ p₁ l₁).1 - γ) / 2) *
        (1 + ‖ξ'‖ ^ 2) ^ (((pairedSymbolOrders d k₂ k₁ p₁ l₁).2 - β) / 2)) *
        ((∏ i, ‖u i‖) * (∏ i, ‖v i‖) * ∏ i, ‖w i‖) := by ring
    _ ≤ (C * (1 + ‖ξ'‖ ^ 2 + ‖ξ''‖ ^ 2) ^ (((pairedSymbolOrders d k₂ k₁ p₂ l₂).1 - γ) / 2) *
        (1 + ‖ξ'‖ ^ 2) ^ (((pairedSymbolOrders d k₂ k₁ p₂ l₂).2 - β) / 2)) *
        ((∏ i, ‖u i‖) * (∏ i, ‖v i‖) * ∏ i, ‖w i‖) :=
          mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = _ := by ring

end SymbolClasses

/-! ### 4. Conormal Distributions $I^m(N^*Y)$ and Paired Distributions $I^{p, l}(N^*Y_0, N^*Y_1)$ -/

section ConormalDistributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `P : 𝓓(Ω, ℂ) → ℝ → ℂ` is a **local chart conormal oscillatory piece** of order `m` on `U₀`
at `x ∈ Ω ∩ Y`. -/
@[expose] def IsLocalConormalPiece (Ω : Opens E) (Y : Set E) (r : ℕ) (m : ℝ) (x : E)
    (U₀ : Set E) (P : 𝓓(Ω, ℂ) → ℝ → ℂ) : Prop :=
  ∃ U V κ κ_inv a,
    IsSubmanifoldChartAt Ω Y r (Module.finrank ℝ E - r) x U V κ κ_inv ∧
    U₀ ⊆ U ∧ IsConormalAmplitude r (Module.finrank ℝ E - r) m a ∧
    ∀ (φ : 𝓓(Ω, ℂ)) (R : ℝ),
      P φ R = ∫ ξ'' in ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - r))) R,
        ∫ y : E,
          Complex.exp (Complex.I * ((⟪(κ y).2, ξ''⟫_ℝ : ℝ) : ℂ)) * a ((κ y).1, ξ'') * φ y

theorem IsLocalConormalPiece.mono_set {Ω : Opens E} {Y : Set E} {r : ℕ} {m : ℝ} {x : E}
    {U₀ U₀' : Set E} {P : 𝓓(Ω, ℂ) → ℝ → ℂ} (hsub : U₀' ⊆ U₀)
    (h : IsLocalConormalPiece Ω Y r m x U₀ P) : IsLocalConormalPiece Ω Y r m x U₀' P :=
  let ⟨U, V, κ, κinv, a, hch, hU, ha, hP⟩ := h; ⟨U, V, κ, κinv, a, hch, hsub.trans hU, ha, hP⟩

theorem IsLocalConormalPiece.mono {Ω : Opens E} {Y : Set E} {r : ℕ} {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂)
    {x : E} {U₀ : Set E} {P : 𝓓(Ω, ℂ) → ℝ → ℂ} (h : IsLocalConormalPiece Ω Y r m₁ x U₀ P) :
    IsLocalConormalPiece Ω Y r m₂ x U₀ P :=
  let ⟨U, V, κ, κinv, a, hch, hU, ha, hP⟩ := h; ⟨U, V, κ, κinv, a, hch, hU, ha.mono hm, hP⟩

theorem IsLocalConormalPiece.smul {Ω : Opens E} {Y : Set E} {r : ℕ} {m : ℝ} (c : ℂ)
    {x : E} {U₀ : Set E} {P : 𝓓(Ω, ℂ) → ℝ → ℂ} (h : IsLocalConormalPiece Ω Y r m x U₀ P) :
    IsLocalConormalPiece Ω Y r m x U₀ (fun φ R ↦ c * P φ R) := by
  obtain ⟨U, V, κ, κinv, a, hch, hU, ha, hP⟩ := h
  refine ⟨U, V, κ, κinv, c • a, hch, hU, ha.smul c, fun φ R ↦ ?_⟩
  dsimp only; rw [hP φ R, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ'' ↦ ?_)
  dsimp only; rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- A distribution $T \in \mathcal{D}'(\Omega, \mathbb{C})$ belongs to Hörmander's space
$I^m(N^*Y)$ (`MemConormalDist Ω Y r m T`). -/
@[expose] def MemConormalDist (Ω : Opens E) (Y : Set E) (r : ℕ) (m : ℝ)
    (T : 𝓓'(Ω, ℂ)) : Prop :=
  IsCleanSubmanifold Ω Y r ∧
  (∀ x ∈ (Ω : Set E) \ Y, T.IsSmoothNear x) ∧
  ∀ x ∈ (Ω : Set E) ∩ Y,
    ∃ (U₀ : Set E) (T_reg : 𝓓'(Ω, ℂ)) (L : ℕ) (P : Fin (L + 1) → 𝓓(Ω, ℂ) → ℝ → ℂ),
      IsOpen U₀ ∧ U₀ ⊆ Ω ∧ x ∈ U₀ ∧ T_reg.IsSmoothNear x ∧
      (∀ j, IsLocalConormalPiece Ω Y r m x U₀ (P j)) ∧
      ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ U₀ →
        Tendsto (fun R : ℝ ↦ T_reg.complexPairing φ + ∑ j, P j φ R)
          atTop (𝓝 (T.complexPairing φ))

theorem memConormalDist_def (Ω : Opens E) (Y : Set E) (r : ℕ) (m : ℝ) (T : 𝓓'(Ω, ℂ)) :
    MemConormalDist Ω Y r m T =
      (IsCleanSubmanifold Ω Y r ∧
      (∀ x ∈ (Ω : Set E) \ Y, T.IsSmoothNear x) ∧
      ∀ x ∈ (Ω : Set E) ∩ Y,
        ∃ (U₀ : Set E) (T_reg : 𝓓'(Ω, ℂ)) (L : ℕ) (P : Fin (L + 1) → 𝓓(Ω, ℂ) → ℝ → ℂ),
          IsOpen U₀ ∧ U₀ ⊆ Ω ∧ x ∈ U₀ ∧ T_reg.IsSmoothNear x ∧
          (∀ j, IsLocalConormalPiece Ω Y r m x U₀ (P j)) ∧
          ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ U₀ →
            Tendsto (fun R : ℝ ↦ T_reg.complexPairing φ + ∑ j, P j φ R)
              atTop (𝓝 (T.complexPairing φ))) := rfl

/-- Single-chart constructor for `MemConormalDist`. -/
theorem memConormalDist_of_singleChart {Ω : Opens E} {Y : Set E} {r : ℕ} {m : ℝ} {T : 𝓓'(Ω, ℂ)}
    (hY : IsCleanSubmanifold Ω Y r)
    (hsmooth : ∀ x ∈ (Ω : Set E) \ Y, T.IsSmoothNear x)
    (hchart : ∀ x ∈ (Ω : Set E) ∩ Y,
      ∃ (U : Set E)
        (V : Set (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - r))))
        (κ : E → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - r)))
        (κ_inv : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - r)) → E)
        (T_reg : 𝓓'(Ω, ℂ))
        (a : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - r)) → ℂ),
        IsSubmanifoldChartAt Ω Y r (Module.finrank ℝ E - r) x U V κ κ_inv ∧
        T_reg.IsSmoothNear x ∧
        IsConormalAmplitude r (Module.finrank ℝ E - r) m a ∧
        ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ U →
          Tendsto (fun R : ℝ ↦
            T_reg.complexPairing φ +
              ∫ ξ'' in ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - r))) R,
                ∫ y : E,
                  Complex.exp (Complex.I * ((⟪(κ y).2, ξ''⟫_ℝ : ℝ) : ℂ)) *
                    a ((κ y).1, ξ'') * φ y)
            atTop (𝓝 (T.complexPairing φ))) :
    MemConormalDist Ω Y r m T := by
  refine ⟨hY, hsmooth, fun x hx ↦ ?_⟩
  obtain ⟨U, V, κ, κinv, T_reg, a, hch, hreg, ha, hlim⟩ := hchart x hx
  refine ⟨U, T_reg, 0, fun _ φ R ↦
      ∫ ξ'' in ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - r))) R,
        ∫ y : E, Complex.exp (Complex.I * ((⟪(κ y).2, ξ''⟫_ℝ : ℝ) : ℂ)) * a ((κ y).1, ξ'') * φ y,
    hch.2.1, hch.2.2.1, hch.2.2.2.1, hreg,
    fun _ ↦ ⟨U, V, κ, κinv, a, hch, subset_rfl, ha, fun _ _ ↦ rfl⟩, fun φ hφ ↦ ?_⟩
  simpa using hlim φ hφ

/-- The singular support of any `T ∈ I^m(N^*Y)` is contained in `Ω ∩ Y`. -/
theorem MemConormalDist.singularSupport_subset {Ω : Opens E} {Y : Set E} {r : ℕ} {m : ℝ}
    {T : 𝓓'(Ω, ℂ)} (hT : MemConormalDist Ω Y r m T) :
    T.singularSupport ⊆ (Ω : Set E) ∩ Y := fun x hx ↦
  let ⟨hxΩ, hns⟩ := mem_singularSupport_iff_not_isSmoothNear.1 hx
  ⟨hxΩ, by_contra fun hxY ↦ hns (hT.2.1 x ⟨hxΩ, hxY⟩)⟩

/-- **Smooth distribution inclusion**: if `IsCleanSubmanifold Ω Y r` and `T` is smooth near every
point of `Ω`, then `T ∈ I^m(N^*Y)` for every `m : ℝ`. -/
theorem memConormalDist_of_isSmoothNear {Ω : Opens E} {Y : Set E} {r : ℕ}
    (hY : IsCleanSubmanifold Ω Y r) (m : ℝ) {T : 𝓓'(Ω, ℂ)}
    (hT : ∀ x ∈ (Ω : Set E), T.IsSmoothNear x) : MemConormalDist Ω Y r m T :=
  memConormalDist_of_singleChart hY (fun x hx ↦ hT x hx.1) fun x hx ↦ by
    obtain ⟨U, V, κ, κ_inv, hch⟩ := hY.2.2 x hx
    refine ⟨U, V, κ, κ_inv, T, 0, hch, hT x hx.1, isConormalAmplitude_zero _ _ m, fun φ _ ↦ ?_⟩
    simp only [Pi.zero_apply, mul_zero, zero_mul, integral_zero, add_zero]
    exact tendsto_const_nhds

theorem memConormalDist_zero {Ω : Opens E} {Y : Set E} {r : ℕ}
    (hY : IsCleanSubmanifold Ω Y r) (m : ℝ) : MemConormalDist Ω Y r m 0 :=
  memConormalDist_of_isSmoothNear hY m fun x hx ↦
    ⟨Ω, Ω.isOpen, subset_rfl, hx, (0 : E → ℂ), contDiffOn_const, fun φ _ ↦ by simp⟩

theorem MemConormalDist.add {Ω : Opens E} {Y : Set E} {r : ℕ} {m : ℝ} {T₁ T₂ : 𝓓'(Ω, ℂ)}
    (h₁ : MemConormalDist Ω Y r m T₁) (h₂ : MemConormalDist Ω Y r m T₂) :
    MemConormalDist Ω Y r m (T₁ + T₂) := by
  refine ⟨h₁.1, fun x hx ↦ (h₁.2.1 x hx).add (h₂.2.1 x hx), fun x hx ↦ ?_⟩
  obtain ⟨U₀₁, Treg₁, L₁, P₁, hU₀₁o, hU₀₁Ω, hx₁, hreg₁, hP₁, hlim₁⟩ := h₁.2.2 x hx
  obtain ⟨U₀₂, Treg₂, L₂, P₂, hU₀₂o, _, hx₂, hreg₂, hP₂, hlim₂⟩ := h₂.2.2 x hx
  let e : Fin ((L₁ + 1) + (L₂ + 1)) ≃ Fin ((L₁ + L₂ + 1) + 1) := finCongr (by omega)
  refine ⟨U₀₁ ∩ U₀₂, Treg₁ + Treg₂, L₁ + L₂ + 1, fun j ↦ Fin.addCases P₁ P₂ (e.symm j),
    hU₀₁o.inter hU₀₂o, inter_subset_left.trans hU₀₁Ω, ⟨hx₁, hx₂⟩, hreg₁.add hreg₂,
    fun j ↦ Fin.addCases (motive := fun i ↦
        IsLocalConormalPiece Ω Y r m x (U₀₁ ∩ U₀₂) (Fin.addCases P₁ P₂ i))
      (fun i₁ ↦ by simpa using (hP₁ i₁).mono_set inter_subset_left)
      (fun i₂ ↦ by simpa using (hP₂ i₂).mono_set inter_subset_right) (e.symm j),
    fun φ hφ ↦ ?_⟩
  have ht := (hlim₁ φ (hφ.trans inter_subset_left)).add (hlim₂ φ (hφ.trans inter_subset_right))
  rw [← complexPairing_add] at ht
  refine ht.congr fun R ↦ ?_
  have hsum : (∑ j : Fin ((L₁ + L₂ + 1) + 1), Fin.addCases P₁ P₂ (e.symm j) φ R) =
      (∑ i₁, P₁ i₁ φ R) + ∑ i₂, P₂ i₂ φ R := by
    rw [e.symm.sum_comp (fun i ↦ Fin.addCases (motive := fun _ ↦ 𝓓(Ω, ℂ) → ℝ → ℂ) P₁ P₂ i φ R),
      Fin.sum_univ_add]
    simp [Fin.addCases_left, Fin.addCases_right]
  rw [hsum, complexPairing_add]; ring

theorem MemConormalDist.smul {Ω : Opens E} {Y : Set E} {r : ℕ} {m : ℝ} (c : ℂ) {T : 𝓓'(Ω, ℂ)}
    (hT : MemConormalDist Ω Y r m T) : MemConormalDist Ω Y r m (c • T) := by
  refine ⟨hT.1, fun x hx ↦ (hT.2.1 x hx).smul c, fun x hx ↦ ?_⟩
  obtain ⟨U₀, Treg, L, P, hU₀o, hU₀Ω, hxU₀, hreg, hP, hlim⟩ := hT.2.2 x hx
  refine ⟨U₀, c • Treg, L, fun j φ R ↦ c * P j φ R, hU₀o, hU₀Ω, hxU₀, hreg.smul c,
    fun j ↦ (hP j).smul c, fun φ hφ ↦ ?_⟩
  have ht := (hlim φ hφ).const_mul c
  rw [← complexPairing_smul] at ht
  exact ht.congr fun R ↦ by rw [mul_add, Finset.mul_sum, complexPairing_smul]

theorem MemConormalDist.neg {Ω : Opens E} {Y : Set E} {r : ℕ} {m : ℝ} {T : 𝓓'(Ω, ℂ)}
    (hT : MemConormalDist Ω Y r m T) : MemConormalDist Ω Y r m (-T) := by
  have h_eq : (-1 : ℂ) • T = -T := by ext φ; simp
  exact h_eq ▸ hT.smul (-1 : ℂ)

theorem MemConormalDist.sub {Ω : Opens E} {Y : Set E} {r : ℕ} {m : ℝ} {T₁ T₂ : 𝓓'(Ω, ℂ)}
    (h₁ : MemConormalDist Ω Y r m T₁) (h₂ : MemConormalDist Ω Y r m T₂) :
    MemConormalDist Ω Y r m (T₁ - T₂) := by simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem MemConormalDist.mono {Ω : Opens E} {Y : Set E} {r : ℕ} {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂)
    {T : 𝓓'(Ω, ℂ)} (hT : MemConormalDist Ω Y r m₁ T) : MemConormalDist Ω Y r m₂ T := by
  refine ⟨hT.1, hT.2.1, fun x hx ↦ ?_⟩
  obtain ⟨U₀, Treg, L, P, hU₀o, hU₀Ω, hxU₀, hreg, hP, hlim⟩ := hT.2.2 x hx
  exact ⟨U₀, Treg, L, P, hU₀o, hU₀Ω, hxU₀, hreg, fun j ↦ (hP j).mono hm, hlim⟩

/-- `Q : 𝓓(Ω, ℂ) → ℝ → ℂ` is a **local chart paired conormal oscillatory piece** of bi-order
`(p, l)` on `U₀` at `x ∈ Ω ∩ Y₀`. -/
@[expose] def IsLocalPairedPiece (Ω : Opens E) (Y₀ Y₁ : Set E) (d k₂ k₁ : ℕ) (p l : ℝ) (x : E)
    (U₀ : Set E) (Q : 𝓓(Ω, ℂ) → ℝ → ℂ) : Prop :=
  ∃ U V κ κ_inv b,
    IsPairedSubmanifoldChartAt Ω Y₀ Y₁ d k₂ k₁ x U V κ κ_inv ∧
    U₀ ⊆ U ∧ IsPairedConormalAmplitude d k₂ k₁ p l b ∧
    ∀ (φ : 𝓓(Ω, ℂ)) (R : ℝ),
      Q φ R = ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin k₂) × EuclideanSpace ℝ (Fin k₁)) R,
        ∫ y : E,
          Complex.exp (Complex.I * (((⟪(κ y).2.2, ξ.2⟫_ℝ + ⟪(κ y).2.1, ξ.1⟫_ℝ : ℝ) : ℂ))) *
            b ((κ y).1, (ξ.1, ξ.2)) * φ y

theorem IsLocalPairedPiece.mono_set {Ω : Opens E} {Y₀ Y₁ : Set E} {d k₂ k₁ : ℕ} {p l : ℝ}
    {x : E} {U₀ U₀' : Set E} {Q : 𝓓(Ω, ℂ) → ℝ → ℂ} (hsub : U₀' ⊆ U₀)
    (h : IsLocalPairedPiece Ω Y₀ Y₁ d k₂ k₁ p l x U₀ Q) :
    IsLocalPairedPiece Ω Y₀ Y₁ d k₂ k₁ p l x U₀' Q :=
  let ⟨U, V, κ, κinv, b, hch, hU, hb, hQ⟩ := h; ⟨U, V, κ, κinv, b, hch, hsub.trans hU, hb, hQ⟩

theorem IsLocalPairedPiece.mono {Ω : Opens E} {Y₀ Y₁ : Set E} {d k₂ k₁ : ℕ} {p₁ p₂ l₁ l₂ : ℝ}
    (hp : p₁ ≤ p₂) (hl : l₁ ≤ l₂) {x : E} {U₀ : Set E} {Q : 𝓓(Ω, ℂ) → ℝ → ℂ}
    (h : IsLocalPairedPiece Ω Y₀ Y₁ d k₂ k₁ p₁ l₁ x U₀ Q) :
    IsLocalPairedPiece Ω Y₀ Y₁ d k₂ k₁ p₂ l₂ x U₀ Q :=
  let ⟨U, V, κ, κinv, b, hch, hU, hb, hQ⟩ := h; ⟨U, V, κ, κinv, b, hch, hU, hb.mono hp hl, hQ⟩

theorem IsLocalPairedPiece.smul {Ω : Opens E} {Y₀ Y₁ : Set E} {d k₂ k₁ : ℕ} {p l : ℝ} (c : ℂ)
    {x : E} {U₀ : Set E} {Q : 𝓓(Ω, ℂ) → ℝ → ℂ}
    (h : IsLocalPairedPiece Ω Y₀ Y₁ d k₂ k₁ p l x U₀ Q) :
    IsLocalPairedPiece Ω Y₀ Y₁ d k₂ k₁ p l x U₀ (fun φ R ↦ c * Q φ R) := by
  obtain ⟨U, V, κ, κinv, b, hch, hU, hb, hQ⟩ := h
  refine ⟨U, V, κ, κinv, c • b, hch, hU, hb.smul c, fun φ R ↦ ?_⟩
  dsimp only; rw [hQ φ R, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Melrose–Uhlmann **paired conormal distribution** $T \in I^{p, l}(N^*Y_0, N^*Y_1)$ on
$\Omega$. -/
@[expose] def MemPairedConormalDist (Ω : Opens E) (Y₀ Y₁ : Set E) (d k₂ k₁ : ℕ) (p l : ℝ)
    (T : 𝓓'(Ω, ℂ)) : Prop :=
  IsCleanPairedSubmanifold Ω Y₀ Y₁ d k₂ k₁ ∧
  (∀ Ω' : Opens E, (Ω' : Set E) ⊆ (Ω : Set E) \ Y₀ →
    MemConormalDist Ω' Y₁ (d + k₁) p (restrictCLM T : 𝓓'(Ω', ℂ))) ∧
  ∀ x ∈ (Ω : Set E) ∩ Y₀,
    ∃ (U₀ : Set E) (T_reg : 𝓓'(Ω, ℂ)) (L : ℕ) (Q : Fin (L + 1) → 𝓓(Ω, ℂ) → ℝ → ℂ),
      IsOpen U₀ ∧ U₀ ⊆ Ω ∧ x ∈ U₀ ∧ T_reg.IsSmoothNear x ∧
      (∀ j, IsLocalPairedPiece Ω Y₀ Y₁ d k₂ k₁ p l x U₀ (Q j)) ∧
      ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ U₀ →
        Tendsto (fun R : ℝ ↦ T_reg.complexPairing φ + ∑ j, Q j φ R)
          atTop (𝓝 (T.complexPairing φ))

/-- Prototype Melrose–Uhlmann paired conormal distribution class
$I^p(N^*Y_0, N^*Y_1) := I^{p, -1/2}(N^*Y_0, N^*Y_1)$ with $d = 0$, $k_1 = 1$,
$k_2 = \dim E - 1$. -/
abbrev MemPrototypePairedConormalDist (Ω : Opens E) (Y₀ Y₁ : Set E) (p : ℝ)
    (T : 𝓓'(Ω, ℂ)) : Prop :=
  MemPairedConormalDist Ω Y₀ Y₁ 0 (Module.finrank ℝ E - 1) 1 p (-1 / 2) T

theorem memPrototypePairedConormalDist_def (Ω : Opens E) (Y₀ Y₁ : Set E) (p : ℝ)
    (T : 𝓓'(Ω, ℂ)) :
    MemPrototypePairedConormalDist Ω Y₀ Y₁ p T =
      MemPairedConormalDist Ω Y₀ Y₁ 0 (Module.finrank ℝ E - 1) 1 p (-1 / 2) T := rfl

/-- Away from `Y₀`, i.e. on any open subset `Ω' ⊆ Ω \ Y₀`, every paired conormal distribution
`T ∈ I^{p, l}(N^*Y_0, N^*Y_1)` restricts to `restrictCLM T ∈ I^p(N^*Y_1)`. -/
theorem MemPairedConormalDist.memConormalDist_restrict {Ω Ω' : Opens E} {Y₀ Y₁ : Set E}
    {d k₂ k₁ : ℕ} {p l : ℝ} {T : 𝓓'(Ω, ℂ)}
    (hT : MemPairedConormalDist Ω Y₀ Y₁ d k₂ k₁ p l T)
    (hΩ' : (Ω' : Set E) ⊆ (Ω : Set E) \ Y₀) :
    MemConormalDist Ω' Y₁ (d + k₁) p (restrictCLM T : 𝓓'(Ω', ℂ)) := hT.2.1 Ω' hΩ'

/-- Smooth distributions on `Ω` belong to `MemPairedConormalDist Ω Y₀ Y₁ d k₂ k₁ p l`. -/
theorem memPairedConormalDist_of_isSmoothNear {Ω : Opens E} {Y₀ Y₁ : Set E} {d k₂ k₁ : ℕ}
    (hY : IsCleanPairedSubmanifold Ω Y₀ Y₁ d k₂ k₁) (p l : ℝ) {T : 𝓓'(Ω, ℂ)}
    (hT : ∀ x ∈ (Ω : Set E), T.IsSmoothNear x) :
    MemPairedConormalDist Ω Y₀ Y₁ d k₂ k₁ p l T := by
  refine ⟨hY, fun Ω' hΩ' ↦ ?_, fun x hx ↦ ?_⟩
  · have hle : Ω' ≤ Ω := fun y hy ↦ (hΩ' hy).1
    refine memConormalDist_of_isSmoothNear (hY.2.2.2.1.mono_opens hle) p fun x hx ↦ ?_
    by_contra hns
    have hmem : x ∈ (restrictCLM T : 𝓓'(Ω', ℂ)).singularSupport :=
      mem_singularSupport_iff_not_isSmoothNear.2 ⟨hx, hns⟩
    rw [singularSupport_restrictCLM hle] at hmem
    exact (mem_singularSupport_iff_not_isSmoothNear.1 hmem.1).2 (hT x (hle hx))
  · obtain ⟨U, V, κ, κinv, hch⟩ := hY.2.2.2.2 x hx
    exact ⟨U, T, 0, fun _ _ _ ↦ 0, hch.2.1, hch.2.2.1, hch.2.2.2.1, hT x hx.1,
      fun _ ↦ ⟨U, V, κ, κinv, 0, hch, subset_rfl, isPairedConormalAmplitude_zero d k₂ k₁ p l,
        fun _ _ ↦ by simp⟩,
      fun _ _ ↦ by simp⟩

theorem memPairedConormalDist_zero {Ω : Opens E} {Y₀ Y₁ : Set E} {d k₂ k₁ : ℕ}
    (hY : IsCleanPairedSubmanifold Ω Y₀ Y₁ d k₂ k₁) (p l : ℝ) :
    MemPairedConormalDist Ω Y₀ Y₁ d k₂ k₁ p l 0 :=
  memPairedConormalDist_of_isSmoothNear hY p l fun x hx ↦
    ⟨Ω, Ω.isOpen, subset_rfl, hx, (0 : E → ℂ), contDiffOn_const, fun φ _ ↦ by simp⟩

theorem MemPairedConormalDist.add {Ω : Opens E} {Y₀ Y₁ : Set E} {d k₂ k₁ : ℕ} {p l : ℝ}
    {T₁ T₂ : 𝓓'(Ω, ℂ)}
    (h₁ : MemPairedConormalDist Ω Y₀ Y₁ d k₂ k₁ p l T₁)
    (h₂ : MemPairedConormalDist Ω Y₀ Y₁ d k₂ k₁ p l T₂) :
    MemPairedConormalDist Ω Y₀ Y₁ d k₂ k₁ p l (T₁ + T₂) := by
  refine ⟨h₁.1, fun Ω' hΩ' ↦ by rw [map_add]; exact (h₁.2.1 Ω' hΩ').add (h₂.2.1 Ω' hΩ'),
    fun x hx ↦ ?_⟩
  obtain ⟨U₀₁, Treg₁, L₁, Q₁, hU₀₁o, hU₀₁Ω, hx₁, hreg₁, hQ₁, hlim₁⟩ := h₁.2.2 x hx
  obtain ⟨U₀₂, Treg₂, L₂, Q₂, hU₀₂o, _, hx₂, hreg₂, hQ₂, hlim₂⟩ := h₂.2.2 x hx
  let e : Fin ((L₁ + 1) + (L₂ + 1)) ≃ Fin ((L₁ + L₂ + 1) + 1) := finCongr (by omega)
  refine ⟨U₀₁ ∩ U₀₂, Treg₁ + Treg₂, L₁ + L₂ + 1, fun j ↦ Fin.addCases Q₁ Q₂ (e.symm j),
    hU₀₁o.inter hU₀₂o, inter_subset_left.trans hU₀₁Ω, ⟨hx₁, hx₂⟩, hreg₁.add hreg₂,
    fun j ↦ Fin.addCases (motive := fun i ↦
        IsLocalPairedPiece Ω Y₀ Y₁ d k₂ k₁ p l x (U₀₁ ∩ U₀₂) (Fin.addCases Q₁ Q₂ i))
      (fun i₁ ↦ by simpa using (hQ₁ i₁).mono_set inter_subset_left)
      (fun i₂ ↦ by simpa using (hQ₂ i₂).mono_set inter_subset_right) (e.symm j),
    fun φ hφ ↦ ?_⟩
  have ht := (hlim₁ φ (hφ.trans inter_subset_left)).add (hlim₂ φ (hφ.trans inter_subset_right))
  rw [← complexPairing_add] at ht
  refine ht.congr fun R ↦ ?_
  have hsum : (∑ j : Fin ((L₁ + L₂ + 1) + 1), Fin.addCases Q₁ Q₂ (e.symm j) φ R) =
      (∑ i₁, Q₁ i₁ φ R) + ∑ i₂, Q₂ i₂ φ R := by
    rw [e.symm.sum_comp (fun i ↦ Fin.addCases (motive := fun _ ↦ 𝓓(Ω, ℂ) → ℝ → ℂ) Q₁ Q₂ i φ R),
      Fin.sum_univ_add]
    simp [Fin.addCases_left, Fin.addCases_right]
  rw [hsum, complexPairing_add]; ring

theorem MemPairedConormalDist.smul {Ω : Opens E} {Y₀ Y₁ : Set E} {d k₂ k₁ : ℕ} {p l : ℝ}
    (c : ℂ) {T : 𝓓'(Ω, ℂ)} (hT : MemPairedConormalDist Ω Y₀ Y₁ d k₂ k₁ p l T) :
    MemPairedConormalDist Ω Y₀ Y₁ d k₂ k₁ p l (c • T) := by
  refine ⟨hT.1, fun Ω' hΩ' ↦ ?_, fun x hx ↦ ?_⟩
  · have hres : (restrictCLM (c • T) : 𝓓'(Ω', ℂ)) = c • (restrictCLM T : 𝓓'(Ω', ℂ)) := by
      ext φ; by_cases _hle : Ω' ≤ Ω <;> simp [restrictCLM_apply]
    rw [hres]; exact (hT.2.1 Ω' hΩ').smul c
  · obtain ⟨U₀, Treg, L, Q, hU₀o, hU₀Ω, hxU₀, hreg, hQ, hlim⟩ := hT.2.2 x hx
    refine ⟨U₀, c • Treg, L, fun j φ R ↦ c * Q j φ R, hU₀o, hU₀Ω, hxU₀, hreg.smul c,
      fun j ↦ (hQ j).smul c, fun φ hφ ↦ ?_⟩
    have ht := (hlim φ hφ).const_mul c
    rw [← complexPairing_smul] at ht
    exact ht.congr fun R ↦ by rw [mul_add, Finset.mul_sum, complexPairing_smul]

theorem MemPairedConormalDist.neg {Ω : Opens E} {Y₀ Y₁ : Set E} {d k₂ k₁ : ℕ} {p l : ℝ}
    {T : 𝓓'(Ω, ℂ)} (hT : MemPairedConormalDist Ω Y₀ Y₁ d k₂ k₁ p l T) :
    MemPairedConormalDist Ω Y₀ Y₁ d k₂ k₁ p l (-T) := by
  have h_eq : (-1 : ℂ) • T = -T := by ext φ; simp
  exact h_eq ▸ hT.smul (-1 : ℂ)

theorem MemPairedConormalDist.sub {Ω : Opens E} {Y₀ Y₁ : Set E} {d k₂ k₁ : ℕ} {p l : ℝ}
    {T₁ T₂ : 𝓓'(Ω, ℂ)}
    (h₁ : MemPairedConormalDist Ω Y₀ Y₁ d k₂ k₁ p l T₁)
    (h₂ : MemPairedConormalDist Ω Y₀ Y₁ d k₂ k₁ p l T₂) :
    MemPairedConormalDist Ω Y₀ Y₁ d k₂ k₁ p l (T₁ - T₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem MemPairedConormalDist.mono {Ω : Opens E} {Y₀ Y₁ : Set E} {d k₂ k₁ : ℕ}
    {p₁ p₂ l₁ l₂ : ℝ} (hp : p₁ ≤ p₂) (hl : l₁ ≤ l₂) {T : 𝓓'(Ω, ℂ)}
    (hT : MemPairedConormalDist Ω Y₀ Y₁ d k₂ k₁ p₁ l₁ T) :
    MemPairedConormalDist Ω Y₀ Y₁ d k₂ k₁ p₂ l₂ T := by
  refine ⟨hT.1, fun Ω' hΩ' ↦ (hT.2.1 Ω' hΩ').mono hp, fun x hx ↦ ?_⟩
  obtain ⟨U₀, Treg, L, Q, hU₀o, hU₀Ω, hxU₀, hreg, hQ, hlim⟩ := hT.2.2 x hx
  exact ⟨U₀, Treg, L, Q, hU₀o, hU₀Ω, hxU₀, hreg, fun j ↦ (hQ j).mono hp hl, hlim⟩

end ConormalDistributions

/-! ### 5. Invariant Oscillatory-Testing Principal Symbol, Dirac Delta Base Case, and Sharpness -/

section PrincipalSymbol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hörmander's **conormal oscillatory-testing exponent** $-m + \frac{n}{4}$. -/
@[expose] def conormalTestingExponent (n : ℕ) (m : ℝ) : ℝ := -m + (n : ℝ) / 4

theorem conormalTestingExponent_def (n : ℕ) (m : ℝ) :
    conormalTestingExponent n m = -m + (n : ℝ) / 4 := rfl

@[simp, grind =]
theorem conormalTestingExponent_self_div_four (n : ℕ) :
    conormalTestingExponent n ((n : ℝ) / 4) = 0 := by rw [conormalTestingExponent_def]; ring

theorem conormalTestingExponent_eq_neg_conormalSymbolOrder_zero (n : ℕ) (m : ℝ) :
    conormalTestingExponent n m = -conormalSymbolOrder 0 n m := by
  rw [conormalTestingExponent_def, conormalSymbolOrder_def]; push_cast; ring

/-- A real phase $\psi \in C^\infty(E, \mathbb{R})$ is **transversal to $N^*Y$** at $(z, \zeta)$
if $\psi(z) = 0$, $\mathrm{d}\psi(z) = \langle \cdot, \zeta \rangle$, and $\psi|_Y$ satisfies a
strict quadratic lower bound $c \|p - z\|^2 \le \psi(p)$ near $z$. -/
@[expose] def IsTransversalPhaseAt (Y : Set E) (z ζ : E) (ψ : E → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ ψ z = 0 ∧ fderiv ℝ ψ z = innerSL ℝ ζ ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p in 𝓝 z, p ∈ Y → c * ‖p - z‖ ^ 2 ≤ ψ p

theorem isTransversalPhaseAt_def (Y : Set E) (z ζ : E) (ψ : E → ℝ) :
    IsTransversalPhaseAt Y z ζ ψ =
      (ContDiff ℝ ∞ ψ ∧ ψ z = 0 ∧ fderiv ℝ ψ z = innerSL ℝ ζ ∧
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ p in 𝓝 z, p ∈ Y → c * ‖p - z‖ ^ 2 ≤ ψ p) := rfl

/-- On `{x₀}`, the linear phase `p ↦ ⟪p - x₀, ζ⟫_ℝ` is transversal at `(x₀, ζ)`. -/
theorem isTransversalPhaseAt_singleton_linear (x₀ ζ : E) :
    IsTransversalPhaseAt {x₀} x₀ ζ (fun p ↦ ⟪p - x₀, ζ⟫_ℝ) := by
  have hfn : (fun p : E ↦ ⟪p - x₀, ζ⟫_ℝ) = (innerSL ℝ ζ) ∘ fun p ↦ p - x₀ :=
    funext fun p ↦ real_inner_comm ζ (p - x₀)
  have hderiv : HasFDerivAt (fun p : E ↦ ⟪p - x₀, ζ⟫_ℝ) (innerSL ℝ ζ) x₀ := by
    rw [hfn, ← (innerSL ℝ ζ).comp_id]
    exact (innerSL ℝ ζ).hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)
  refine ⟨hfn ▸ (innerSL ℝ ζ).contDiff.comp (contDiff_id.sub contDiff_const),
    by simp, hderiv.fderiv, 1, one_pos, Eventually.of_forall fun p hp ↦ ?_⟩
  rw [mem_singleton_iff.1 hp]; simp

variable [FiniteDimensional ℝ E]

/-- Smooth complex oscillatory test function `p ↦ ϕ p * exp (-i * (ψ p / τ))` in `𝓓(Ω, ℂ)`. -/
def conormalPhaseCutoff {Ω : Opens E} (ϕ : 𝓓(Ω, ℂ)) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (τ : ℝ) : 𝓓(Ω, ℂ) :=
  let h : E → ℂ := fun p ↦ Complex.exp (-Complex.I * ((ψ p / τ : ℝ) : ℂ))
  have hh : ContDiff ℝ ∞ h :=
    Complex.contDiff_exp.comp
      (contDiff_const.mul (ofRealCLM.contDiff.comp (hψ.mul contDiff_const)))
  TestFunction.smulLeftOnCLM hh.contDiffOn ϕ

@[simp, grind =]
theorem conormalPhaseCutoff_apply {Ω : Opens E} (ϕ : 𝓓(Ω, ℂ)) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (τ : ℝ) (p : E) :
    conormalPhaseCutoff ϕ hψ τ p =
      ϕ p * Complex.exp (-Complex.I * ((ψ p / τ : ℝ) : ℂ)) := by
  simp [conormalPhaseCutoff, mul_comm]

/-- Phase-explicit oscillatory-testing principal symbol relation at `(z, ζ) ∈ conormalBundleOn Ω Y`
for a fixed smooth phase `ψ`. -/
@[expose] def HasConormalPrincipalSymbolWithPhase (Ω : Opens E) (Y : Set E) (m : ℝ)
    (ψ : E → ℝ) (T : 𝓓'(Ω, ℂ)) (z ζ : E) (σ_val : ℂ) : Prop :=
  (z, ζ) ∈ conormalBundleOn Ω Y ∧
  ∃ hψ : ContDiff ℝ ∞ ψ, ψ z = 0 ∧ fderiv ℝ ψ z = innerSL ℝ ζ ∧
    ∃ U_z : Set E, IsOpen U_z ∧ U_z ⊆ Ω ∧ z ∈ U_z ∧
      ∀ ϕ : 𝓓(Ω, ℂ), tsupport ϕ ⊆ U_z → (ϕ : E → ℂ) z = 1 →
        ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C_rem : ℝ, 0 ≤ C_rem ∧ ∃ g : ℝ → ℂ,
          (∀ τ ∈ Ioc 0 τ₀, ‖g τ‖ ≤ C_rem * τ) ∧
          ∀ τ ∈ Ioc 0 τ₀,
            T.complexPairing (conormalPhaseCutoff ϕ hψ τ) =
              ((τ ^ conormalTestingExponent (Module.finrank ℝ E) m : ℝ) : ℂ) * (σ_val + g τ)

/-- **Invariant oscillatory-testing principal symbol relation**
`HasConormalPrincipalSymbolAt Ω Y r m T z ζ σ_val` on a clean `r`-dimensional submanifold `Y`
with the canonical transversal linear phase `p ↦ ⟪p - z, ζ⟫_ℝ`. -/
@[expose] def HasConormalPrincipalSymbolAt (Ω : Opens E) (Y : Set E) (r : ℕ) (m : ℝ)
    (T : 𝓓'(Ω, ℂ)) (z ζ : E) (σ_val : ℂ) : Prop :=
  IsCleanSubmanifold Ω Y r ∧
  IsTransversalPhaseAt Y z ζ (fun p ↦ ⟪p - z, ζ⟫_ℝ) ∧
  HasConormalPrincipalSymbolWithPhase Ω Y m (fun p ↦ ⟪p - z, ζ⟫_ℝ) T z ζ σ_val

theorem hasConormalPrincipalSymbolAt_def (Ω : Opens E) (Y : Set E) (r : ℕ) (m : ℝ)
    (T : 𝓓'(Ω, ℂ)) (z ζ : E) (σ_val : ℂ) :
    HasConormalPrincipalSymbolAt Ω Y r m T z ζ σ_val =
      (IsCleanSubmanifold Ω Y r ∧
       IsTransversalPhaseAt Y z ζ (fun p ↦ ⟪p - z, ζ⟫_ℝ) ∧
       HasConormalPrincipalSymbolWithPhase Ω Y m (fun p ↦ ⟪p - z, ζ⟫_ℝ) T z ζ σ_val) := rfl

/-- Extraction of an explicit test cutoff `ϕ : 𝓓(Ω, ℂ)` with `ϕ z = 1`. -/
theorem HasConormalPrincipalSymbolAt.exists_cutoff {Ω : Opens E} {Y : Set E} {r : ℕ} {m : ℝ}
    {T : 𝓓'(Ω, ℂ)} {z ζ : E} {σ_val : ℂ}
    (h : HasConormalPrincipalSymbolAt Ω Y r m T z ζ σ_val) :
    ∃ (hψ : ContDiff ℝ ∞ (fun p : E ↦ ⟪p - z, ζ⟫_ℝ)) (ϕ : 𝓓(Ω, ℂ)),
      (ϕ : E → ℂ) z = 1 ∧
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C_rem : ℝ, 0 ≤ C_rem ∧ ∃ g : ℝ → ℂ,
        (∀ τ ∈ Ioc 0 τ₀, ‖g τ‖ ≤ C_rem * τ) ∧
        ∀ τ ∈ Ioc 0 τ₀,
          T.complexPairing (conormalPhaseCutoff ϕ hψ τ) =
            ((τ ^ conormalTestingExponent (Module.finrank ℝ E) m : ℝ) : ℂ) * (σ_val + g τ) := by
  obtain ⟨_, _, _, hψ, _, _, U_z, hUo, hUΩ, hzU, hall⟩ := h
  obtain ⟨ϕ, hϕU, hϕz⟩ := TestFunction.exists_tsupport_subset_apply_eq (Ω := Ω) (n := ⊤)
    (hUo.mem_nhds hzU) hUΩ (1 : ℂ)
  exact ⟨hψ, ϕ, hϕz, hall ϕ hϕU hϕz⟩

/-- Zero distribution principal symbol with a fixed smooth phase. -/
theorem hasConormalPrincipalSymbolWithPhase_zero {Ω : Opens E} {Y : Set E} (m : ℝ)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) {z ζ : E} (hzζ : (z, ζ) ∈ conormalBundleOn Ω Y)
    (hψ0 : ψ z = 0) (hdψ : fderiv ℝ ψ z = innerSL ℝ ζ) :
    HasConormalPrincipalSymbolWithPhase Ω Y m ψ 0 z ζ 0 :=
  ⟨hzζ, hψ, hψ0, hdψ, (Ω : Set E), Ω.isOpen, subset_rfl, hzζ.1.1,
    fun _ _ _ ↦ ⟨1, one_pos, 0, le_rfl, 0, fun _ _ ↦ by simp, fun τ _ ↦ by
      rw [← zero_smul ℂ (0 : 𝓓'(Ω, ℂ)), complexPairing_smul]; simp⟩⟩

/-- Additivity of `HasConormalPrincipalSymbolAt` in `(T, σ_val)`. -/
theorem HasConormalPrincipalSymbolAt.add {Ω : Opens E} {Y : Set E} {r : ℕ} {m : ℝ}
    {T₁ T₂ : 𝓓'(Ω, ℂ)} {z ζ : E} {σ₁ σ₂ : ℂ}
    (h₁ : HasConormalPrincipalSymbolAt Ω Y r m T₁ z ζ σ₁)
    (h₂ : HasConormalPrincipalSymbolAt Ω Y r m T₂ z ζ σ₂) :
    HasConormalPrincipalSymbolAt Ω Y r m (T₁ + T₂) z ζ (σ₁ + σ₂) := by
  obtain ⟨hY, htr, hzζ, hψ, hψ0, hdψ, U₁, hU₁o, hU₁Ω, hz₁, hall₁⟩ := h₁
  obtain ⟨_, _, _, _, _, _, U₂, hU₂o, _, hz₂, hall₂⟩ := h₂
  refine ⟨hY, htr, hzζ, hψ, hψ0, hdψ, U₁ ∩ U₂, hU₁o.inter hU₂o, inter_subset_left.trans hU₁Ω,
    ⟨hz₁, hz₂⟩, fun ϕ hϕU hϕz ↦ ?_⟩
  obtain ⟨τ₁, hτ₁, C₁, hC₁, g₁, hg₁, heq₁⟩ := hall₁ ϕ (hϕU.trans inter_subset_left) hϕz
  obtain ⟨τ₂, hτ₂, C₂, hC₂, g₂, hg₂, heq₂⟩ := hall₂ ϕ (hϕU.trans inter_subset_right) hϕz
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun τ ↦ g₁ τ + g₂ τ,
    fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hτ₁' : τ ∈ Ioc 0 τ₁ := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
    have hτ₂' : τ ∈ Ioc 0 τ₂ := ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
    calc ‖g₁ τ + g₂ τ‖ ≤ ‖g₁ τ‖ + ‖g₂ τ‖ := norm_add_le _ _
      _ ≤ C₁ * τ + C₂ * τ := add_le_add (hg₁ τ hτ₁') (hg₂ τ hτ₂')
      _ = (C₁ + C₂) * τ := by ring
  · have hτ₁' : τ ∈ Ioc 0 τ₁ := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
    have hτ₂' : τ ∈ Ioc 0 τ₂ := ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
    rw [complexPairing_add, heq₁ τ hτ₁', heq₂ τ hτ₂']; ring

/-- Complex-scalar linearity of `HasConormalPrincipalSymbolAt` in `(T, σ_val)`. -/
theorem HasConormalPrincipalSymbolAt.smul {Ω : Opens E} {Y : Set E} {r : ℕ} {m : ℝ}
    (c : ℂ) {T : 𝓓'(Ω, ℂ)} {z ζ : E} {σ_val : ℂ}
    (h : HasConormalPrincipalSymbolAt Ω Y r m T z ζ σ_val) :
    HasConormalPrincipalSymbolAt Ω Y r m (c • T) z ζ (c * σ_val) := by
  obtain ⟨hY, htr, hzζ, hψ, hψ0, hdψ, U_z, hUo, hUΩ, hzU, hall⟩ := h
  refine ⟨hY, htr, hzζ, hψ, hψ0, hdψ, U_z, hUo, hUΩ, hzU, fun ϕ hϕU hϕz ↦ ?_⟩
  obtain ⟨τ₀, hτ₀, C_rem, hC, g, hg, heq⟩ := hall ϕ hϕU hϕz
  refine ⟨τ₀, hτ₀, ‖c‖ * C_rem, mul_nonneg (norm_nonneg c) hC, fun τ ↦ c * g τ,
    fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hg τ hτ) (norm_nonneg c)
  · rw [complexPairing_smul, heq τ hτ]; ring

theorem HasConormalPrincipalSymbolAt.neg {Ω : Opens E} {Y : Set E} {r : ℕ} {m : ℝ}
    {T : 𝓓'(Ω, ℂ)} {z ζ : E} {σ_val : ℂ}
    (h : HasConormalPrincipalSymbolAt Ω Y r m T z ζ σ_val) :
    HasConormalPrincipalSymbolAt Ω Y r m (-T) z ζ (-σ_val) := by
  have h_eq : (-1 : ℂ) • T = -T := by ext φ; simp
  have h_val : (-1 : ℂ) * σ_val = -σ_val := by ring
  exact h_eq ▸ h_val ▸ h.smul (-1 : ℂ)

theorem HasConormalPrincipalSymbolAt.sub {Ω : Opens E} {Y : Set E} {r : ℕ} {m : ℝ}
    {T₁ T₂ : 𝓓'(Ω, ℂ)} {z ζ : E} {σ₁ σ₂ : ℂ}
    (h₁ : HasConormalPrincipalSymbolAt Ω Y r m T₁ z ζ σ₁)
    (h₂ : HasConormalPrincipalSymbolAt Ω Y r m T₂ z ζ σ₂) :
    HasConormalPrincipalSymbolAt Ω Y r m (T₁ - T₂) z ζ (σ₁ - σ₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Uniqueness of the principal symbol value `σ_val` in `HasConormalPrincipalSymbolAt`. -/
theorem HasConormalPrincipalSymbolAt.unique {Ω : Opens E} {Y : Set E} {r : ℕ} {m : ℝ}
    {T : 𝓓'(Ω, ℂ)} {z ζ : E} {σ₁ σ₂ : ℂ}
    (h₁ : HasConormalPrincipalSymbolAt Ω Y r m T z ζ σ₁)
    (h₂ : HasConormalPrincipalSymbolAt Ω Y r m T z ζ σ₂) : σ₁ = σ₂ := by
  have hdiff : HasConormalPrincipalSymbolAt Ω Y r m 0 z ζ (σ₁ - σ₂) := by simpa using h₁.sub h₂
  obtain ⟨hψ, ϕ, _, τ₀, hτ₀, C_rem, _, g, hg, heq⟩ := hdiff.exists_cutoff
  by_contra hne
  have hpos : 0 < ‖σ₁ - σ₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  let τ : ℝ := min (τ₀ / 2) (‖σ₁ - σ₂‖ / (2 * (C_rem + 1)))
  have hτ_pos : 0 < τ := lt_min (half_pos hτ₀) (div_pos hpos (by positivity))
  have hτ_mem : τ ∈ Ioc 0 τ₀ := ⟨hτ_pos, (min_le_left _ _).trans (half_le_self hτ₀.le)⟩
  have h0 := heq τ hτ_mem
  have hpair0 : (0 : 𝓓'(Ω, ℂ)).complexPairing (conormalPhaseCutoff ϕ hψ τ) = 0 := by
    rw [← zero_smul ℂ (0 : 𝓓'(Ω, ℂ)), complexPairing_smul, zero_mul]
  rw [hpair0] at h0
  have hrpow_ne : (((τ ^ conormalTestingExponent (Module.finrank ℝ E) m : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hτ_pos _).ne'
  have hsum0 : (σ₁ - σ₂) + g τ = 0 := (mul_eq_zero.1 h0.symm).resolve_left hrpow_ne
  have hbound : ‖σ₁ - σ₂‖ ≤ C_rem * τ := by
    have hnorm_eq : ‖σ₁ - σ₂‖ = ‖g τ‖ := by rw [eq_neg_of_add_eq_zero_left hsum0, norm_neg]
    exact hnorm_eq ▸ hg τ hτ_mem
  have hlt : C_rem * τ < ‖σ₁ - σ₂‖ := by
    calc C_rem * τ ≤ (C_rem + 1) * (‖σ₁ - σ₂‖ / (2 * (C_rem + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) hτ_pos.le (by positivity)
      _ = ‖σ₁ - σ₂‖ / 2 := by field_simp
      _ < ‖σ₁ - σ₂‖ := half_lt_self hpos
  exact hlt.not_ge hbound

/-- Quantitative principal-symbol stability extraction: if `‖⟨T, ϕ e^{-iψ/τ}⟩‖ ≤ ε` for
`τ ∈ (0, τ₀]`, then `‖σ_val‖ ≤ C_rem * τ + τ ^ (m - finrank E / 4) * ε`. -/
theorem HasConormalPrincipalSymbolAt.exists_norm_le_of_pairing_bound
    {Ω : Opens E} {Y : Set E} {r : ℕ} {m : ℝ} {T : 𝓓'(Ω, ℂ)} {z ζ : E} {σ_val : ℂ}
    (h : HasConormalPrincipalSymbolAt Ω Y r m T z ζ σ_val) :
    ∃ (hψ : ContDiff ℝ ∞ (fun p : E ↦ ⟪p - z, ζ⟫_ℝ)) (ϕ : 𝓓(Ω, ℂ)) (τ₀ C_rem : ℝ),
      (ϕ : E → ℂ) z = 1 ∧ 0 < τ₀ ∧ 0 ≤ C_rem ∧
      ∀ {ε : ℝ}, (∀ τ ∈ Ioc 0 τ₀, ‖T.complexPairing (conormalPhaseCutoff ϕ hψ τ)‖ ≤ ε) →
        ∀ τ ∈ Ioc 0 τ₀,
          ‖σ_val‖ ≤ C_rem * τ + τ ^ (m - (Module.finrank ℝ E : ℝ) / 4) * ε := by
  obtain ⟨hψ, ϕ, hϕz, τ₀, hτ₀, C_rem, hC, g, hg, heq⟩ := h.exists_cutoff
  refine ⟨hψ, ϕ, τ₀, C_rem, hϕz, hτ₀, hC, fun {ε} hbd τ hτ ↦ ?_⟩
  have hpos : 0 < τ := hτ.1
  have h1 := hbd τ hτ
  rw [heq τ hτ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)] at h1
  have hmult := mul_le_mul_of_nonneg_left h1
    (Real.rpow_nonneg hpos.le (m - (Module.finrank ℝ E : ℝ) / 4))
  rw [← mul_assoc, ← Real.rpow_add hpos, conormalTestingExponent_def,
    show m - (Module.finrank ℝ E : ℝ) / 4 + (-m + (Module.finrank ℝ E : ℝ) / 4) = 0 by ring,
    Real.rpow_zero, one_mul] at hmult
  have htri : ‖σ_val‖ - ‖g τ‖ ≤ ‖σ_val + g τ‖ := by simpa using norm_sub_le (σ_val + g τ) (g τ)
  linarith [hg τ hτ]

/-! #### Base Case: Dirac Point Mass `δ_{x₀} ∈ I^{n/4}(N^*{x₀})` and Sharpness -/

/-- **Dirac delta principal symbol base case**: for `x₀ ∈ Ω` and `ζ ≠ 0`, the Dirac point mass at
`x₀` satisfies `HasConormalPrincipalSymbolAt Ω {x₀} 0 (finrank E / 4)` at `(x₀, ζ)` with nonzero
principal symbol `1`. -/
theorem hasConormalPrincipalSymbolAt_delta {Ω : Opens E} {x₀ ζ : E}
    (hx₀ : x₀ ∈ Ω) (hζ : ζ ≠ 0) :
    HasConormalPrincipalSymbolAt Ω {x₀} 0 ((Module.finrank ℝ E : ℝ) / 4)
      (mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ))) x₀ ζ 1 := by
  have hzζ : (x₀, ζ) ∈ conormalBundleOn Ω {x₀} := by
    rw [conormalBundleOn_singleton hx₀]; exact ⟨rfl, hζ⟩
  have htr := isTransversalPhaseAt_singleton_linear x₀ ζ
  refine ⟨isCleanSubmanifold_singleton Ω x₀, htr, hzζ, htr.1, htr.2.1, htr.2.2.1,
    (Ω : Set E), Ω.isOpen, subset_rfl, hx₀,
    fun ϕ _ hϕx₀ ↦ ⟨1, one_pos, 0, le_rfl, 0, fun τ _ ↦ by simp, fun τ _ ↦ ?_⟩⟩
  rw [complexPairing_mapCLM_ofRealCLM_delta, conormalPhaseCutoff_apply, hϕx₀,
    conormalTestingExponent_self_div_four]
  simp

/-- **Critical-order sharpness (`m' < finrank E / 4`)**: for any strictly lower order
`m' < finrank E / 4`, the Dirac point mass at `x₀` cannot satisfy
`HasConormalPrincipalSymbolAt Ω {x₀} 0 m'` at `(x₀, ζ)` for **any** `σ_val : ℂ`. -/
theorem not_hasConormalPrincipalSymbolAt_delta_lt_any {Ω : Opens E} (x₀ ζ : E)
    {m' : ℝ} (hm' : m' < (Module.finrank ℝ E : ℝ) / 4) (σ_val : ℂ) :
    ¬ HasConormalPrincipalSymbolAt Ω {x₀} 0 m'
      (mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ))) x₀ ζ σ_val := by
  intro h
  obtain ⟨_, ϕ, hϕx₀, τ₀, hτ₀, C_rem, hC, g, hg, heq⟩ := h.exists_cutoff
  let α : ℝ := conormalTestingExponent (Module.finrank ℝ E) m'
  have hα : 0 < α := by dsimp [α, conormalTestingExponent]; linarith
  let M : ℝ := ‖σ_val‖ + C_rem + 1
  have hM : 0 < M := by positivity
  let τ : ℝ := min (min (τ₀ / 2) 1) ((2 * M) ^ (-(1 : ℝ) / α))
  have hτ_pos : 0 < τ :=
    lt_min (lt_min (half_pos hτ₀) one_pos) (Real.rpow_pos_of_pos (by positivity) _)
  have hτ_le1 : τ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hτ_mem : τ ∈ Ioc 0 τ₀ :=
    ⟨hτ_pos, ((min_le_left _ _).trans (min_le_left _ _)).trans (half_le_self hτ₀.le)⟩
  have hval := heq τ hτ_mem
  rw [complexPairing_mapCLM_ofRealCLM_delta, conormalPhaseCutoff_apply, hϕx₀] at hval
  simp only [sub_self, inner_zero_left, zero_div, ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at hval
  have hnorm := congrArg norm hval
  rw [norm_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hτ_pos.le α)] at hnorm
  have hsum_le : ‖σ_val + g τ‖ ≤ M := by
    have htri := norm_add_le σ_val (g τ); have hgt := hg τ hτ_mem
    have hC1 := mul_le_mul_of_nonneg_left hτ_le1 hC; dsimp [M]; linarith
  have hrpow_le : τ ^ α ≤ (2 * M)⁻¹ := by
    have hpow := Real.rpow_le_rpow hτ_pos.le (min_le_right _ _) hα.le
    rwa [← Real.rpow_mul (by positivity),
      show -(1 : ℝ) / α * α = -1 by field_simp, Real.rpow_neg_one] at hpow
  have hlt : τ ^ α * ‖σ_val + g τ‖ < 1 := by
    calc τ ^ α * ‖σ_val + g τ‖
        ≤ (2 * M)⁻¹ * M :=
          mul_le_mul hrpow_le hsum_le (norm_nonneg _) (inv_nonneg.2 (by positivity))
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  linarith [hnorm, hlt]

/-- Specialization of `not_hasConormalPrincipalSymbolAt_delta_lt_any` at `σ_val = 0`. -/
theorem not_hasConormalPrincipalSymbolAt_delta_lt {Ω : Opens E} (x₀ ζ : E)
    {m' : ℝ} (hm' : m' < (Module.finrank ℝ E : ℝ) / 4) :
    ¬ HasConormalPrincipalSymbolAt Ω {x₀} 0 m'
      (mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ))) x₀ ζ 0 :=
  not_hasConormalPrincipalSymbolAt_delta_lt_any x₀ ζ hm' 0

variable [MeasurableSpace E] [BorelSpace E]

/-- **Dirac delta conormal base case**: for any `x₀ ∈ Ω`, the complex Dirac point mass
`mapCLM ofRealCLM (delta x₀)` belongs to `MemConormalDist Ω {x₀} 0 (finrank E / 4)`. -/
theorem memConormalDist_delta_singleton {Ω : Opens E} {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    MemConormalDist Ω {x₀} 0 ((Module.finrank ℝ E : ℝ) / 4)
      (mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ))) := by
  let n := Module.finrank ℝ E
  let δ₀ : 𝓓'(Ω, ℂ) := mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ))
  have hdsupp : dsupport ⇑δ₀ ⊆ {x₀} :=
    dsupport_apply_apply_subset ofRealCLM.toLinearMap.toAddMonoidHom
  refine memConormalDist_of_singleChart (isCleanSubmanifold_singleton Ω x₀)
    (fun x ⟨hxΩ, hxne⟩ ↦ isSmoothNear_of_notMem_dsupport hxΩ fun h ↦ hxne (hdsupp h))
    fun x ⟨_, hx_eq⟩ ↦ ?_
  rw [mem_singleton_iff.1 hx_eq]
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 0)) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr (Nat.sub_zero n).symm)).repr
  let κ : E → EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (n - 0)) := fun y ↦ (0, e (y - x₀))
  let κ_inv : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (n - 0)) → E :=
    fun p ↦ x₀ + e.symm p.2
  let V : Set (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (n - 0))) := κ_inv ⁻¹' (Ω : Set E)
  have hκ_sm : ContDiff ℝ ∞ κ :=
    contDiff_const.prodMk (e.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const))
  have hκinv_sm : ContDiff ℝ ∞ κ_inv :=
    contDiff_const.add (e.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd)
  have hch : IsSubmanifoldChartAt Ω {x₀} 0 (n - 0) x₀ (Ω : Set E) V κ κ_inv :=
    ⟨by omega, Ω.isOpen, subset_rfl, hx₀, Ω.isOpen.preimage hκinv_sm.continuous,
      hκ_sm.contDiffOn, hκinv_sm.contDiffOn,
      fun y hy ↦ by change κ_inv (κ y) ∈ (Ω : Set E); simpa [κ, κ_inv] using hy,
      fun _ hp ↦ hp, fun y _ ↦ by simp [κ, κ_inv],
      fun p _ ↦ Prod.ext (Subsingleton.elim _ _) (by simp [κ, κ_inv]),
      fun y _ ↦ by simp [κ, sub_eq_zero]⟩
  have h0_smooth : (0 : 𝓓'(Ω, ℂ)).IsSmoothNear x₀ :=
    ⟨Ω, Ω.isOpen, subset_rfl, hx₀, (0 : E → ℂ), contDiffOn_const, fun φ _ ↦ by simp⟩
  let c_n : ℂ := (((2 * Real.pi) ^ (n - 0))⁻¹ : ℝ)
  refine ⟨(Ω : Set E), V, κ, κ_inv, 0, fun _ ↦ c_n, hch, h0_smooth,
    by simpa [n] using isConormalAmplitude_const (n - 0) c_n, fun φ _ ↦ ?_⟩
  have hpair0 : (0 : 𝓓'(Ω, ℂ)).complexPairing φ = 0 := by
    rw [← zero_smul ℂ (0 : 𝓓'(Ω, ℂ)), complexPairing_smul, zero_mul]
  rw [complexPairing_mapCLM_ofRealCLM_delta]; simp_rw [hpair0, zero_add]
  let G : E → ℂ := fun ζ ↦ 𝐞 ⟪ζ, x₀⟫_ℝ • 𝓕 (φ : E → ℂ) ζ
  have hF_int : Integrable (𝓕 (φ : E → ℂ)) volume :=
    φ.contDiff.integrable_fourier_of_hasCompactSupport φ.hasCompactSupport
  have hG_int : Integrable G volume := by
    have hcont_char : Continuous fun ζ : E ↦ 𝐞 ⟪ζ, x₀⟫_ℝ :=
      Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
    exact hF_int.norm.mono' (hcont_char.aestronglyMeasurable.smul hF_int.aestronglyMeasurable)
      (Eventually.of_forall fun ζ ↦ by simp [G])
  have hG_inv : ∫ ζ : E, G ζ = φ x₀ := by
    rw [show ∫ ζ : E, G ζ = 𝓕⁻ (𝓕 (φ : E → ℂ)) x₀ by rw [Real.fourierInv_eq]]
    exact congrFun (φ.continuous.fourierInv_fourier_eq
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport) hF_int) x₀
  let F : EuclideanSpace ℝ (Fin (n - 0)) → ℂ := fun ξ'' ↦
    ∫ y : E, Complex.exp (Complex.I * ((⟪(κ y).2, ξ''⟫_ℝ : ℝ) : ℂ)) * c_n * φ y
  have hF_eq (ξ'' : EuclideanSpace ℝ (Fin (n - 0))) :
      F ξ'' = c_n * G ((-(2 * Real.pi))⁻¹ • e.symm ξ'') := by
    dsimp only [F, G, κ]
    rw [Circle.smul_def, smul_eq_mul, Real.fourier_eq, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Real.fourierChar_apply]
    have hinner : ⟪e (y - x₀), ξ''⟫_ℝ =
        2 * Real.pi * ⟪(-(2 * Real.pi))⁻¹ • e.symm ξ'', x₀⟫_ℝ +
          2 * Real.pi * -⟪y, (-(2 * Real.pi))⁻¹ • e.symm ξ''⟫_ℝ := by
      have he : ⟪e (y - x₀), ξ''⟫_ℝ = ⟪y - x₀, e.symm ξ''⟫_ℝ := by
        simpa using (e.symm.inner_map_map (e (y - x₀)) ξ'').symm
      rw [he, inner_sub_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hne : -(2 * Real.pi) ≠ 0 := neg_ne_zero.2 Real.two_pi_pos.ne'
      field_simp [hne]; rw [real_inner_comm x₀ (e.symm ξ'')]; ring
    have hexp : Complex.exp (Complex.I * ((⟪e (y - x₀), ξ''⟫_ℝ : ℝ) : ℂ)) =
        Complex.exp ((2 * Real.pi * ⟪(-(2 * Real.pi))⁻¹ • e.symm ξ'', x₀⟫_ℝ : ℝ) * Complex.I) *
          Complex.exp
            ((2 * Real.pi * -⟪y, (-(2 * Real.pi))⁻¹ • e.symm ξ''⟫_ℝ : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; rw [hinner]; push_cast; ring
    rw [hexp]; ring
  have hmp := e.symm.measurePreserving
  have hmemb := e.symm.toHomeomorph.measurableEmbedding
  have hG_smul_int : Integrable (fun w : E ↦ G ((-(2 * Real.pi))⁻¹ • w)) volume :=
    hG_int.comp_smul (inv_ne_zero (neg_ne_zero.2 Real.two_pi_pos.ne'))
  have hF_integrable : Integrable F volume := by
    rw [funext hF_eq]; exact ((hmp.integrable_comp_emb hmemb).2 hG_smul_int).const_mul c_n
  have hF_integral : ∫ ξ'', F ξ'' = φ x₀ := by
    rw [funext hF_eq, integral_const_mul,
      hmp.integral_comp hmemb (fun w : E ↦ G ((-(2 * Real.pi))⁻¹ • w)),
      Measure.integral_comp_inv_smul volume G (-(2 * Real.pi)), hG_inv]
    have habs : |(-(2 * Real.pi)) ^ Module.finrank ℝ E| = (2 * Real.pi) ^ n := by
      rw [abs_pow, abs_neg, abs_of_pos Real.two_pi_pos]
    rw [Complex.real_smul, habs]; dsimp only [c_n]
    rw [Nat.sub_zero, ← mul_assoc, ← ofReal_mul,
      inv_mul_cancel₀ (pow_ne_zero n Real.two_pi_pos.ne'), ofReal_one, one_mul]
  rw [← hF_integral]
  have hdom : Tendsto (fun R : ℝ ↦
      ∫ ξ'', (ball (0 : EuclideanSpace ℝ (Fin (n - 0))) R).indicator F ξ'')
      atTop (𝓝 (∫ ξ'', F ξ'')) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ'' ↦ ‖F ξ''‖)
      (Eventually.of_forall fun _ ↦
        hF_integrable.aestronglyMeasurable.indicator measurableSet_ball)
      (Eventually.of_forall fun _ ↦
        Eventually.of_forall fun ξ'' ↦ norm_indicator_le_norm_self F ξ'')
      hF_integrable.norm (Eventually.of_forall fun ξ'' ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖ξ''‖] with R hR
    symm; exact indicator_of_mem (by simpa using hR) F
  exact hdom.congr fun R ↦ integral_indicator measurableSet_ball

/-- **Base-point sharpness (`y₀ ≠ x₀`)**: for `y₀ ∈ Ω` with `y₀ ≠ x₀`, the Dirac point mass at
`y₀` does **not** belong to `MemConormalDist Ω {x₀} 0 m` for any order `m : ℝ`. -/
theorem not_memConormalDist_delta_of_ne {Ω : Opens E} {x₀ y₀ : E}
    (hy₀ : y₀ ∈ Ω) (hne : y₀ ≠ x₀) (m : ℝ) :
    ¬ MemConormalDist Ω {x₀} 0 m (mapCLM ofRealCLM (delta y₀ : 𝓓'(Ω, ℝ))) := by
  have : Nontrivial E := ⟨y₀, x₀, hne⟩; intro hmem; have hsub := hmem.singularSupport_subset
  rw [singularSupport_delta hy₀, singleton_subset_iff, mem_inter_iff, mem_singleton_iff] at hsub
  exact hne hsub.2
end PrincipalSymbol
end PaperLib.Microlocal
