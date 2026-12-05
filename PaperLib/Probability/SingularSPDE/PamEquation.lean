module

public import PaperLib.Probability.SingularSPDE.TorusBonyAlgebra

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Paracontrolled Distributions, Enhanced Noise, and 2D PAM Equations

Core (under standard Lean axioms) definitions and basic lemmas for paracontrolled distributions, the
renormalized
paracontrolled product, enhanced 2D PAM noise, the modewise periodic Duhamel heat integral, and
mild/classical 2D PAM solutions on $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$.
-/

@[expose] public section

open Filter MeasureTheory Topology UnitAddTorus
open scoped ContDiff

namespace ProbabilityTheory

section BesovAndParacontrolledDefs
variable {d : ℕ}
/-- Subtraction triangle inequality for `torusBesovNorm`. -/
theorem torusBesovNorm_sub_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ)
    {u v : TorusDistribution d} (hu : MemTorusBesovHolder χ ϱ β u)
    (hv : MemTorusBesovHolder χ ϱ β v) :
    torusBesovNorm χ ϱ β (u - v) ≤ torusBesovNorm χ ϱ β u + torusBesovNorm χ ϱ β v := by
  rw [sub_eq_add_neg, ← torusBesovNorm_neg χ ϱ β v]; exact torusBesovNorm_add_le β hu hv.neg

/-- Scalar scaling bound for `torusBesovNorm`. -/
theorem torusBesovNorm_smul_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ) (c : ℂ)
    {u : TorusDistribution d} (hu : MemTorusBesovHolder χ ϱ β u) :
    torusBesovNorm χ ϱ β (c • u) ≤ ‖c‖ * torusBesovNorm χ ϱ β u :=
  torusBesovNorm_le_of_bound fun j hj x ↦ by
    rw [torusLPBlock_smul, Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.norm_torusLPBlock_le hj x) (norm_nonneg c)

/-- Weighted pointwise block lower bound for `torusBesovNorm`. -/
theorem rpow_mul_norm_torusLPBlock_le_torusBesovNorm {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {u : TorusDistribution d} (hu : MemTorusBesovHolder χ ϱ β u) {j : ℤ} (hj : -1 ≤ j)
    (x : UnitAddTorus (Fin d)) :
    (2 : ℝ) ^ ((j : ℝ) * β) * ‖torusLPBlock χ ϱ j u x‖ ≤ torusBesovNorm χ ϱ β u := by
  refine (mul_le_mul_of_nonneg_left (hu.norm_torusLPBlock_le hj x) (by positivity)).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add two_pos, show (j : ℝ) * β + -(j : ℝ) * β = 0 by ring,
    Real.rpow_zero, mul_one]

/-- The zero trajectory is Besov-continuous on every time set. -/
theorem isContOnTorusBesov_zero (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (s : Set ℝ) :
    IsContOnTorusBesov χ ϱ β s (fun _ : ℝ ↦ (0 : TorusDistribution d)) :=
  ⟨fun _ _ ↦ MemTorusBesovHolder.zero χ ϱ β, fun _ _ ↦ by
    simp only [sub_self, torusBesovNorm_zero]; exact tendsto_const_nhds⟩

/-- Any constant trajectory in $\mathcal{C}^\beta(\mathbb{T}^d)$ is Besov-continuous. -/
theorem isContOnTorusBesov_const {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (s : Set ℝ)
    {u : TorusDistribution d} (hu : MemTorusBesovHolder χ ϱ β u) :
    IsContOnTorusBesov χ ϱ β s (fun _ : ℝ ↦ u) :=
  ⟨fun _ _ ↦ hu, fun _ _ ↦ by simp only [sub_self, torusBesovNorm_zero]; exact tendsto_const_nhds⟩

/-- Paracontrolled remainder $u^\sharp := u - u' \prec g \in \mathcal{S}'(\mathbb{T}^d)$
(Gubinelli–Imkeller–Perkowski 2015, Definition 3.1). -/
noncomputable def torusParacontrolledRem (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u u' g : TorusDistribution d) : TorusDistribution d := u - torusParaproduct χ ϱ u' g

@[simp, grind =] theorem torusParacontrolledRem_apply (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u u' g : TorusDistribution d) :
    torusParacontrolledRem χ ϱ u u' g = u - torusParaproduct χ ϱ u' g := rfl

/-- GIP (2015, Definition 3.1) paracontrolled distribution predicate on $\mathbb{T}^d$:
$u \in \mathcal{C}^\alpha$, $u' \in \mathcal{C}^\beta$, $g \in \mathcal{C}^\alpha$, and
$u^\sharp = u - u' \prec g \in \mathcal{C}^{\alpha + \beta}(\mathbb{T}^d)$. -/
def IsParacontrolled (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (α β : ℝ)
    (u u' g : TorusDistribution d) : Prop :=
  MemTorusBesovHolder χ ϱ α u ∧ MemTorusBesovHolder χ ϱ β u' ∧ MemTorusBesovHolder χ ϱ α g ∧
    MemTorusBesovHolder χ ϱ (α + β) (torusParacontrolledRem χ ϱ u u' g)

@[simp, grind =] theorem isParacontrolled_iff (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (α β : ℝ)
    (u u' g : TorusDistribution d) :
    IsParacontrolled χ ϱ α β u u' g ↔
      MemTorusBesovHolder χ ϱ α u ∧ MemTorusBesovHolder χ ϱ β u' ∧ MemTorusBesovHolder χ ϱ α g ∧
        MemTorusBesovHolder χ ϱ (α + β) (torusParacontrolledRem χ ϱ u u' g) := Iff.rfl

theorem IsParacontrolled.zero {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} (α β : ℝ)
    {g : TorusDistribution d} (hg : MemTorusBesovHolder χ ϱ α g) :
    IsParacontrolled χ ϱ α β 0 0 g :=
  ⟨MemTorusBesovHolder.zero χ ϱ α, MemTorusBesovHolder.zero χ ϱ β, hg, by
    simpa [torusParacontrolledRem] using MemTorusBesovHolder.zero χ ϱ (α + β)⟩

theorem IsParacontrolled.mono_beta {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {α β₁ β₂ : ℝ}
    (hβ : β₁ ≤ β₂) {u u' g : TorusDistribution d} (h : IsParacontrolled χ ϱ α β₂ u u' g) :
    IsParacontrolled χ ϱ α β₁ u u' g := ⟨h.1, h.2.1.mono hβ, h.2.2.1, h.2.2.2.mono (by linarith)⟩

/-- Under standard Lean axioms, negative witness: $\delta_0$ fails `IsParacontrolled` for every
$\alpha > 0$. -/
theorem not_isParacontrolled_dirac_zero (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (β : ℝ)
    (u' g : TorusDistribution d) :
    ¬ IsParacontrolled (canonicalLPChi d) (canonicalLPRho d) α β
        (TorusDistribution.dirac 0) u' g :=
  fun h ↦ not_memTorusBesovHolder_dirac_zero hd hα h.1

/-- Renormalized paracontrolled product
$u \diamond \widehat{\xi} := u \prec \xi + \xi \prec u + u^\sharp \circ \xi +
\mathcal{C}(u', X, \xi) + u' \cdot \Xi$ on $\mathcal{S}'(\mathbb{T}^d)$. -/
noncomputable def pamRenormalizedProduct (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ)
    (X ξ Ξ u u' uSharp : TorusDistribution d) : TorusDistribution d :=
  torusParaproduct χ ϱ u ξ + torusParaproduct χ ϱ ξ u + torusResonant χ ϱ uSharp ξ +
    torusCommutator χ ϱ u' X ξ + torusProduct χ ϱ u' Ξ

@[simp, grind =] theorem pamRenormalizedProduct_apply (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ)
    (X ξ Ξ u u' uSharp : TorusDistribution d) :
    pamRenormalizedProduct χ ϱ X ξ Ξ u u' uSharp =
      torusParaproduct χ ϱ u ξ + torusParaproduct χ ϱ ξ u + torusResonant χ ϱ uSharp ξ +
        torusCommutator χ ϱ u' X ξ + torusProduct χ ϱ u' Ξ := rfl

theorem pamRenormalizedProduct_zero (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ)
    (X ξ Ξ : TorusDistribution d) : pamRenormalizedProduct χ ϱ X ξ Ξ 0 0 0 = 0 := by
  simp [pamRenormalizedProduct]

theorem pamRenormalizedProduct_zero_noise (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u u' uSharp : TorusDistribution d) : pamRenormalizedProduct χ ϱ 0 0 0 u u' uSharp = 0 := by
  simp [pamRenormalizedProduct]

/-- Wick-renormalized mollified resonant product
$\Xi_\varepsilon := ((1 - \Delta)^{-1}\xi_\varepsilon) \circ \xi_\varepsilon -
c_\varepsilon(\varphi)$ on $\mathbb{T}^2$. -/
noncomputable def pamRenormResonant (χ ϱ φ : EuclideanSpace ℝ (Fin 2) → ℝ) (ε : ℝ)
    (ξ : TorusDistribution 2) : TorusDistribution 2 :=
  torusResonant χ ϱ (torusBesselInv (torusMollify φ ε ξ)) (torusMollify φ ε ξ) -
    TorusDistribution.ofRealConst (pamWickConstant φ ε)

@[simp, grind =] theorem pamRenormResonant_apply (χ ϱ φ : EuclideanSpace ℝ (Fin 2) → ℝ) (ε : ℝ)
    (ξ : TorusDistribution 2) :
    pamRenormResonant χ ϱ φ ε ξ =
      torusResonant χ ϱ (torusBesselInv (torusMollify φ ε ξ)) (torusMollify φ ε ξ) -
        TorusDistribution.ofRealConst (pamWickConstant φ ε) := rfl

/-- Deterministic enhanced noise regularity for 2D PAM at $\alpha \in (2/3, 1)$:
$\xi \in \mathcal{C}^{\alpha - 2}$, $(1 - \Delta)^{-1}\xi \in \mathcal{C}^\alpha$,
$\Xi \in \mathcal{C}^{2\alpha - 2}$. -/
def IsPamEnhancedNoise (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ)
    (ξ Ξ : TorusDistribution 2) : Prop :=
  MemTorusBesovHolder χ ϱ (α - 2) ξ ∧ MemTorusBesovHolder χ ϱ α (torusBesselInv ξ) ∧
    MemTorusBesovHolder χ ϱ (2 * α - 2) Ξ

@[simp, grind =] theorem isPamEnhancedNoise_iff (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ)
    (ξ Ξ : TorusDistribution 2) :
    IsPamEnhancedNoise χ ϱ α ξ Ξ ↔
      MemTorusBesovHolder χ ϱ (α - 2) ξ ∧ MemTorusBesovHolder χ ϱ α (torusBesselInv ξ) ∧
        MemTorusBesovHolder χ ϱ (2 * α - 2) Ξ := Iff.rfl

theorem IsPamEnhancedNoise.zero (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ) :
    IsPamEnhancedNoise χ ϱ α 0 0 :=
  ⟨MemTorusBesovHolder.zero _ _ _,
    by rw [torusBesselInv_zero]; exact MemTorusBesovHolder.zero _ _ _,
    MemTorusBesovHolder.zero _ _ _⟩

/-- Under standard Lean axioms, negative witness: $(1 - \Delta)\delta_0$ fails
`IsPamEnhancedNoise` for every
$\alpha > 0$ (in particular all $\alpha \in (2/3, 1)$). -/
theorem not_isPamEnhancedNoise_dirac_zero {α : ℝ} (hα : 0 < α) (Ξ : TorusDistribution 2) :
    ¬ IsPamEnhancedNoise (canonicalLPChi 2) (canonicalLPRho 2) α
        (TorusDistribution.dirac 0 - torusLaplacian (TorusDistribution.dirac 0)) Ξ := fun h ↦ by
  have h0 := h.2.1
  have hinv : torusBesselInv
      (TorusDistribution.dirac (0 : UnitAddTorus (Fin 2)) -
        torusLaplacian (TorusDistribution.dirac 0)) = TorusDistribution.dirac 0 := by
    ext k
    simp only [torusBesselInv_val, Submodule.coe_sub, Pi.sub_apply, torusLaplacian_val]
    have hpos : (0 : ℝ) < 1 + 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 := by positivity
    have hfac : (TorusDistribution.dirac (0 : UnitAddTorus (Fin 2))).val k -
        ((-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 : ℝ) : ℂ) *
          (TorusDistribution.dirac 0).val k =
        ((1 + 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 : ℝ) : ℂ) *
          (TorusDistribution.dirac 0).val k := by push_cast; ring
    rw [hfac, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
      Complex.ofReal_one, one_mul]
  rw [hinv] at h0
  exact not_memTorusBesovHolder_dirac_zero (d := 2) (by omega) hα h0

/-- Enhanced 2D PAM noise $(\xi, \Xi)$ obtained as the $\varepsilon \to 0^+$ limit of
$(\varphi_\varepsilon * \xi, \Xi_\varepsilon)$ in
$\mathcal{C}^{\alpha - 2}(\mathbb{T}^2) \times \mathcal{C}^{2\alpha - 2}(\mathbb{T}^2)$. -/
def HasPamEnhancedNoise (χ ϱ φ : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ)
    (ξ Ξ : TorusDistribution 2) : Prop :=
  IsPamEnhancedNoise χ ϱ α ξ Ξ ∧
    Tendsto (fun ε : ℝ ↦ torusBesovNorm χ ϱ (α - 2) (torusMollify φ ε ξ - ξ))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) ∧
    Tendsto (fun ε : ℝ ↦ torusBesovNorm χ ϱ (2 * α - 2) (pamRenormResonant χ ϱ φ ε ξ - Ξ))
      (𝓝[Set.Ioi 0] 0) (𝓝 0)

@[simp, grind =] theorem hasPamEnhancedNoise_iff (χ ϱ φ : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ)
    (ξ Ξ : TorusDistribution 2) :
    HasPamEnhancedNoise χ ϱ φ α ξ Ξ ↔
      IsPamEnhancedNoise χ ϱ α ξ Ξ ∧
        Tendsto (fun ε : ℝ ↦ torusBesovNorm χ ϱ (α - 2) (torusMollify φ ε ξ - ξ))
          (𝓝[Set.Ioi 0] 0) (𝓝 0) ∧
        Tendsto (fun ε : ℝ ↦ torusBesovNorm χ ϱ (2 * α - 2) (pamRenormResonant χ ϱ φ ε ξ - Ξ))
          (𝓝[Set.Ioi 0] 0) (𝓝 0) := Iff.rfl

/-- Combined Besov–Hölder distance on initial data and enhanced 2D PAM noise triples. -/
noncomputable def pamEnhancedDist (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ)
    (u₁ ξ₁ Ξ₁ u₂ ξ₂ Ξ₂ : TorusDistribution 2) : ℝ :=
  torusBesovNorm χ ϱ α (u₁ - u₂) + torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) +
    torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)

@[simp, grind =] theorem pamEnhancedDist_apply (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ)
    (u₁ ξ₁ Ξ₁ u₂ ξ₂ Ξ₂ : TorusDistribution 2) :
    pamEnhancedDist χ ϱ α u₁ ξ₁ Ξ₁ u₂ ξ₂ Ξ₂ =
      torusBesovNorm χ ϱ α (u₁ - u₂) + torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) +
        torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂) := rfl

/-- Modewise periodic Duhamel heat integral $\int_0^t e^{(t - s)\Delta} w(s)\,\mathrm{d}s$. -/
noncomputable def torusDuhamelIntegral (w : ℝ → TorusDistribution d) (t : ℝ) :
    TorusDistribution d :=
  torusDistOfFourierSeq fun k ↦ ∫ s in Set.Ioc 0 t,
    (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w s).val k

/-- Modewise Bochner integrability and temperate Fourier growth of the Duhamel heat integral. -/
def HasTorusDuhamelIntegral (w : ℝ → TorusDistribution d) (t : ℝ) : Prop :=
  (∀ k : Fin d → ℤ, IntegrableOn (fun s : ℝ ↦
    (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w s).val k)
    (Set.Ioc 0 t) volume) ∧
  IsTemperateFourierSeq (fun k : Fin d → ℤ ↦ ∫ s in Set.Ioc 0 t,
    (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w s).val k)

@[simp] theorem torusDuhamelIntegral_zero_dist (t : ℝ) :
    torusDuhamelIntegral (fun _ : ℝ ↦ (0 : TorusDistribution d)) t = 0 := by
  simp only [torusDuhamelIntegral, Submodule.coe_zero, Pi.zero_apply, mul_zero, integral_zero]
  exact torusDistOfFourierSeq_zero

@[simp] theorem torusDuhamelIntegral_zero_time (w : ℝ → TorusDistribution d) :
    torusDuhamelIntegral w 0 = 0 := by
  simp only [torusDuhamelIntegral, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure]
  exact torusDistOfFourierSeq_zero

theorem hasTorusDuhamelIntegral_zero (t : ℝ) :
    HasTorusDuhamelIntegral (fun _ : ℝ ↦ (0 : TorusDistribution d)) t :=
  ⟨fun _ ↦ by simp, isTemperateFourierSeq_of_bounded le_rfl fun _ ↦ by simp⟩

/-- Paracontrolled mild solution pair $(u, u^\sharp)$ to the renormalized PAM equation on $[0, T]$,
incorporating the sharp $t = 0$ little-Besov continuity law. -/
def IsPamMildSolution (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (α T : ℝ)
    (u₀ ξ Ξ : TorusDistribution d) (u uSharp : ℝ → TorusDistribution d) : Prop :=
  (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T,
    MemTorusBesovHolder χ ϱ α (u t) ∧ torusBesovNorm χ ϱ α (u t) ≤ M) ∧
  IsContOnTorusBesov χ ϱ α (Set.Ioc 0 T) u ∧
  (∀ α' : ℝ, α' < α → IsContOnTorusBesov χ ϱ α' (Set.Icc 0 T) u) ∧
  (MemLittleTorusBesovHolder χ ϱ α u₀ → MemLittleTorusBesovHolder χ ϱ α (torusBesselInv ξ) →
    IsContOnTorusBesov χ ϱ α (Set.Icc 0 T) u) ∧
  IsContOnTorusBesov χ ϱ (2 * α) (Set.Ioc 0 T) uSharp ∧
  BddAbove ((fun t : ℝ ↦ t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (uSharp t)) '' Set.Ioc 0 T) ∧
  (∀ t ∈ Set.Ioc 0 T, u t = torusParaproduct χ ϱ (u t) (torusBesselInv ξ) + uSharp t) ∧
  ∀ t ∈ Set.Icc 0 T,
    HasTorusDuhamelIntegral
      (fun s ↦ pamRenormalizedProduct χ ϱ (torusBesselInv ξ) ξ Ξ (u s) (u s) (uSharp s)) t ∧
    u t = torusHeatSemigroup t u₀ + torusDuhamelIntegral
      (fun s ↦ pamRenormalizedProduct χ ϱ (torusBesselInv ξ) ξ Ξ (u s) (u s) (uSharp s)) t

theorem IsPamMildSolution.initial_eq {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {α T : ℝ}
    {u₀ ξ Ξ : TorusDistribution d} {u uSharp : ℝ → TorusDistribution d}
    (h : IsPamMildSolution χ ϱ α T u₀ ξ Ξ u uSharp) (hT : 0 ≤ T) : u 0 = u₀ := by
  have hd := (h.2.2.2.2.2.2.2 0 ⟨le_rfl, hT⟩).2
  rwa [torusHeatSemigroup_zero, torusDuhamelIntegral_zero_time, add_zero] at hd

theorem IsPamMildSolution.isParacontrolled {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {α T : ℝ}
    {u₀ ξ Ξ : TorusDistribution d} {u uSharp : ℝ → TorusDistribution d}
    (h : IsPamMildSolution χ ϱ α T u₀ ξ Ξ u uSharp)
    (hX : MemTorusBesovHolder χ ϱ α (torusBesselInv ξ)) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    IsParacontrolled χ ϱ α α (u t) (u t) (torusBesselInv ξ) := by
  refine ⟨h.2.1.1 t ht, h.2.1.1 t ht, hX, ?_⟩
  rw [show torusParacontrolledRem χ ϱ (u t) (u t) (torusBesselInv ξ) = uSharp t from
    sub_eq_of_eq_add' (h.2.2.2.2.2.2.1 t ht), show α + α = 2 * α by ring]
  exact h.2.2.2.2.1.1 t ht

/-- Classical solution $u_\varepsilon$ to the mollified Wick-renormalized PAM equation
$\partial_t u_\varepsilon = \Delta u_\varepsilon + u_\varepsilon (\xi_\varepsilon - c_\varepsilon)$
on $[0, T] \times \mathbb{T}^d$ with $u_\varepsilon(0) = u_0$ and sharp $t = 0$ Besov continuity. -/
def IsPamClassicalSolution (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (α T : ℝ)
    (u₀ ξEps : TorusDistribution d) (cEps : ℝ) (uEps : ℝ → TorusDistribution d) : Prop :=
  (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T,
    MemTorusBesovHolder χ ϱ α (uEps t) ∧ torusBesovNorm χ ϱ α (uEps t) ≤ M) ∧
  IsContOnTorusBesov χ ϱ α (Set.Ioc 0 T) uEps ∧
  (∀ α' : ℝ, α' < α → IsContOnTorusBesov χ ϱ α' (Set.Icc 0 T) uEps) ∧
  (MemLittleTorusBesovHolder χ ϱ α u₀ → IsContOnTorusBesov χ ϱ α (Set.Icc 0 T) uEps) ∧
  uEps 0 = u₀ ∧
  ∀ t ∈ Set.Ioc 0 T, ∀ k : Fin d → ℤ, HasDerivWithinAt (fun s : ℝ ↦ (uEps s).val k)
    ((torusLaplacian (uEps t) +
      torusProduct χ ϱ (uEps t) (ξEps - TorusDistribution.ofRealConst cEps)).val k)
    (Set.Ioc 0 T) t

end BesovAndParacontrolledDefs

end ProbabilityTheory
