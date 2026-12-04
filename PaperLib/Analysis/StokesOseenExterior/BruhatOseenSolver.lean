module

public import PaperLib.Analysis.PDE.StokesOseenExterior.TorusSpatialBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Exact Annular Frequency-Space Oseen Solver on Torus-Space

This module constructs the exact solution $(u, W, Dp, Du, D^2 u, p)$ of the modified
time-periodic Oseen system
$$i s u + \partial_t u - \Delta u - \lambda \partial_1 u + \nabla p = g, \quad \mathrm{div}\,u = 0$$
on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$ for finite trigonometric-Schwartz forcings $g$
whose spatial Fourier symbols $\psi_{k, j} \in \mathcal{S}(\mathbb{R}^3; \mathbb{C})$ are
compactly supported away from the spatial frequency origin $\xi = 0$.

The module establishes:
1. Uniform lower bounds, smoothness, and boundedness of the dilated space-time Oseen dispersion
   $N(k, 2\pi \xi)$ and the four Oseen multipliers when
   $s \notin \frac{2\pi}{\mathcal{T}}\mathbb{Z}$.
2. Exact frequency-space algebraic PDE, divergence-free, and derivative identities.
3. Real-space fields, continuity, $L^q$ membership, pointwise PDE/divergence-free identities, and
   exact linearity under subtraction of annular mode families.
-/

@[expose] public section

namespace TauCeti.PDE

open MeasureTheory Filter Topology
open scoped ENNReal NNReal FourierTransform SchwartzMap LineDeriv

/-! ### Dispersion Nonvanishing, Smoothness, and Multiplier Boundedness -/

section DispersionAndMultipliers

/-- If $s \notin \omega \mathbb{Z}$, then $s \ne 0$ and $s + \omega k \ne 0$ for all
$k \in \mathbb{Z}$. -/
theorem add_mul_ne_zero_of_notMem_lattice {om s : ℝ} (hs : s ∉ latticeMultipleSet om) :
    s ≠ 0 ∧ ∀ k : ℤ, s + om * (k : ℝ) ≠ 0 := by
  refine ⟨fun h0 ↦ hs (mem_latticeMultipleSet_iff.mpr ⟨0, by simp [h0]⟩), fun k hk ↦
    hs (mem_latticeMultipleSet_iff.mpr ⟨-k, ?_⟩)⟩
  push_cast
  linarith

/-- Uniform positive lower bound on $\|N(\eta, \xi)\|$ whenever $s + \omega \eta \ne 0$ and
$\lambda > 0$. -/
theorem norm_spaceTimeOseenDispersion_ge_min {s om lam η : ℝ} (hlam : 0 < lam)
    (ha : s + om * η ≠ 0) (ξ : Euclid3) :
    min (|s + om * η| / 2) ((|s + om * η| / (2 * lam)) ^ 2) ≤
      ‖spaceTimeOseenDispersion s om lam η ξ‖ := by
  by_cases hcase : 2 * lam * |ξ 0| ≤ |s + om * η|
  · have htri := abs_sub_abs_le_abs_sub (s + om * η) (lam * ξ 0)
    rw [abs_mul, abs_of_pos hlam] at htri
    have hge : |s + om * η| / 2 ≤ ‖spaceTimeOseenDispersion s om lam η ξ‖ :=
      (by linarith : |s + om * η| / 2 ≤ |s + om * η - lam * ξ 0|).trans
        (norm_spaceTimeOseenDispersion_ge_abs_im s om lam η ξ)
    exact (min_le_left _ _).trans hge
  · push Not at hcase
    have hle : |s + om * η| / (2 * lam) ≤ ‖ξ‖ := by
      rw [div_le_iff₀ (by positivity)]
      have hcoord : |ξ 0| ≤ ‖ξ‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le ξ 0
      calc |s + om * η| ≤ 2 * lam * |ξ 0| := hcase.le
        _ ≤ 2 * lam * ‖ξ‖ := mul_le_mul_of_nonneg_left hcoord (by positivity)
        _ = ‖ξ‖ * (2 * lam) := mul_comm _ _
    have hsq : (|s + om * η| / (2 * lam)) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      have h0 : 0 ≤ |s + om * η| / (2 * lam) := by positivity
      nlinarith
    exact (min_le_right _ _).trans
      (hsq.trans (norm_spaceTimeOseenDispersion_ge_norm_sq s om lam η ξ))

private lemma contDiff_norm_sq_euclid3 :
    ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Euclid3 ↦ ‖ξ‖ ^ 2) := by
  have heq : (fun ξ : Euclid3 ↦ ‖ξ‖ ^ 2) =
      fun ξ : Euclid3 ↦ ∑ i : Fin 3, (ξ i) ^ 2 := by
    ext ξ
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2

private lemma contDiff_spaceTimeOseenDispersion_smul (s om lam η : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun ξ : Euclid3 ↦ spaceTimeOseenDispersion s om lam η ((2 * Real.pi) • ξ)) := by
  have hsmul : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Euclid3 ↦ (2 * Real.pi) • ξ) :=
    contDiff_id.const_smul (2 * Real.pi)
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Euclid3 ↦ ‖(2 * Real.pi) • ξ‖ ^ 2) :=
    contDiff_norm_sq_euclid3.comp hsmul
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun ξ : Euclid3 ↦ s + om * η - lam * (((2 * Real.pi) • ξ) 0)) :=
    contDiff_const.sub
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hsmul))
  have heq : (fun ξ : Euclid3 ↦ spaceTimeOseenDispersion s om lam η ((2 * Real.pi) • ξ)) =
      fun ξ : Euclid3 ↦
        (Complex.ofRealCLM (‖(2 * Real.pi) • ξ‖ ^ 2)) +
          Complex.I * (Complex.ofRealCLM (s + om * η - lam * (((2 * Real.pi) • ξ) 0))) := by
    ext ξ; exact spaceTimeOseenDispersion_def s om lam η ((2 * Real.pi) • ξ)
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp h1).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h2))

private lemma spaceTimeOseenDispersion_smul_ne_zero {s om lam η : ℝ} (ha : s + om * η ≠ 0)
    (ξ : Euclid3) :
    spaceTimeOseenDispersion s om lam η ((2 * Real.pi) • ξ) ≠ 0 :=
  norm_pos_iff.mp (norm_spaceTimeOseenDispersion_pos_of_add_ne_zero ha ((2 * Real.pi) • ξ))

/-- Smoothness of the reciprocal dilated Oseen dispersion when $s + \omega \eta \ne 0$. -/
lemma contDiff_inv_spaceTimeOseenDispersion_smul {s om lam η : ℝ}
    (ha : s + om * η ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun ξ : Euclid3 ↦ (spaceTimeOseenDispersion s om lam η ((2 * Real.pi) • ξ))⁻¹) :=
  (contDiff_spaceTimeOseenDispersion_smul s om lam η).inv
    (spaceTimeOseenDispersion_smul_ne_zero ha)

/-- Continuity and uniform boundedness of the dilated symbol `oseenMultiplierM0`. -/
lemma oseenM0_cont_bdd {s om lam η : ℝ} (hlam : 0 < lam) (ha : s + om * η ≠ 0) :
    Continuous (fun ξ : Euclid3 ↦ oseenMultiplierM0 s om lam η ((2 * Real.pi) • ξ)) ∧
      ∃ M : ℝ, ∀ ξ : Euclid3,
        ‖oseenMultiplierM0 s om lam η ((2 * Real.pi) • ξ)‖ ≤ M := by
  have hcont : Continuous
      (fun ξ : Euclid3 ↦ oseenMultiplierM0 s om lam η ((2 * Real.pi) • ξ)) := by
    have heq : (fun ξ : Euclid3 ↦ oseenMultiplierM0 s om lam η ((2 * Real.pi) • ξ)) =
        fun ξ : Euclid3 ↦ (Complex.I * (s : ℂ)) *
          (spaceTimeOseenDispersion s om lam η ((2 * Real.pi) • ξ))⁻¹ := by
      ext ξ; rw [oseenMultiplierM0_def, div_eq_mul_inv]
    rw [heq]
    exact continuous_const.mul (contDiff_inv_spaceTimeOseenDispersion_smul ha).continuous
  set δ : ℝ := min (|s + om * η| / 2) ((|s + om * η| / (2 * lam)) ^ 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨hcont, |s| / δ, fun ξ ↦ ?_⟩
  rw [oseenMultiplierM0_def, norm_div, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_left (abs_nonneg s) hδ
    (norm_spaceTimeOseenDispersion_ge_min hlam ha ((2 * Real.pi) • ξ))

/-- Continuity and uniform boundedness of the dilated symbol `oseenMultiplierM1`. -/
lemma oseenM1_cont_bdd {s om lam η : ℝ} (hlam : 0 < lam) (ha : s + om * η ≠ 0) :
    Continuous (fun ξ : Euclid3 ↦ oseenMultiplierM1 s om lam η ((2 * Real.pi) • ξ)) ∧
      ∃ M : ℝ, ∀ ξ : Euclid3,
        ‖oseenMultiplierM1 s om lam η ((2 * Real.pi) • ξ)‖ ≤ M := by
  have hcont : Continuous
      (fun ξ : Euclid3 ↦ oseenMultiplierM1 s om lam η ((2 * Real.pi) • ξ)) := by
    have heq : (fun ξ : Euclid3 ↦ oseenMultiplierM1 s om lam η ((2 * Real.pi) • ξ)) =
        fun ξ : Euclid3 ↦ (Complex.I * ((om * η : ℝ) : ℂ)) *
          (spaceTimeOseenDispersion s om lam η ((2 * Real.pi) • ξ))⁻¹ := by
      ext ξ; rw [oseenMultiplierM1_def, div_eq_mul_inv]
    rw [heq]
    exact continuous_const.mul (contDiff_inv_spaceTimeOseenDispersion_smul ha).continuous
  set δ : ℝ := min (|s + om * η| / 2) ((|s + om * η| / (2 * lam)) ^ 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨hcont, |om * η| / δ, fun ξ ↦ ?_⟩
  rw [oseenMultiplierM1_def, norm_div, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hδ
    (norm_spaceTimeOseenDispersion_ge_min hlam ha ((2 * Real.pi) • ξ))

/-- Continuity and uniform boundedness of the dilated symbol `oseenMultiplierM2`. -/
lemma oseenM2_cont_bdd {s om lam η : ℝ} (hlam : 0 < lam) (ha : s + om * η ≠ 0) :
    Continuous (fun ξ : Euclid3 ↦ oseenMultiplierM2 s om lam η ((2 * Real.pi) • ξ)) ∧
      ∃ M : ℝ, ∀ ξ : Euclid3,
        ‖oseenMultiplierM2 s om lam η ((2 * Real.pi) • ξ)‖ ≤ M := by
  have hcont : Continuous
      (fun ξ : Euclid3 ↦ oseenMultiplierM2 s om lam η ((2 * Real.pi) • ξ)) := by
    have heq : (fun ξ : Euclid3 ↦ oseenMultiplierM2 s om lam η ((2 * Real.pi) • ξ)) =
        fun ξ : Euclid3 ↦ -(Complex.I * Complex.ofRealCLM (lam * (((2 * Real.pi) • ξ) 0))) *
          (spaceTimeOseenDispersion s om lam η ((2 * Real.pi) • ξ))⁻¹ := by
      ext ξ; rw [oseenMultiplierM2_def, div_eq_mul_inv]; rfl
    rw [heq]
    refine (continuous_const.mul
      (Complex.ofRealCLM.continuous.comp (continuous_const.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp
          (continuous_id.const_smul (2 * Real.pi)))))).neg.mul
      (contDiff_inv_spaceTimeOseenDispersion_smul ha).continuous
  set δ : ℝ := min (|s + om * η| / 2) ((|s + om * η| / (2 * lam)) ^ 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨hcont, |s + om * η| / δ + 1, fun ξ ↦ ?_⟩
  set ξ' : Euclid3 := (2 * Real.pi) • ξ
  set N : ℝ := ‖spaceTimeOseenDispersion s om lam η ξ'‖
  have hN_ge : δ ≤ N := norm_spaceTimeOseenDispersion_ge_min hlam ha ξ'
  have hN_pos : 0 < N := lt_of_lt_of_le hδ hN_ge
  rw [oseenMultiplierM2_def, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have htri : |lam * ξ' 0| ≤ |s + om * η| + N := by
    have h1 : |lam * ξ' 0| ≤ |s + om * η| + |s + om * η - lam * ξ' 0| := by
      simpa using abs_sub (s + om * η) (s + om * η - lam * ξ' 0)
    exact h1.trans (add_le_add_right (norm_spaceTimeOseenDispersion_ge_abs_im s om lam η ξ') _)
  calc |lam * ξ' 0| / N
      ≤ (|s + om * η| + N) / N := div_le_div_of_nonneg_right htri hN_pos.le
    _ = |s + om * η| / N + 1 := by field_simp [hN_pos.ne']
    _ ≤ |s + om * η| / δ + 1 :=
        add_le_add_left (div_le_div_of_nonneg_left (abs_nonneg _) hδ hN_ge) 1

/-- Continuity and uniform boundedness of the dilated symbol `oseenMultiplierHess`. -/
lemma oseenHess_cont_bdd {s om lam η : ℝ} (ha : s + om * η ≠ 0) (j l : Fin 3) :
    Continuous (fun ξ : Euclid3 ↦ oseenMultiplierHess s om lam η j l ((2 * Real.pi) • ξ)) ∧
      ∃ M : ℝ, ∀ ξ : Euclid3,
        ‖oseenMultiplierHess s om lam η j l ((2 * Real.pi) • ξ)‖ ≤ M := by
  have hcont : Continuous
      (fun ξ : Euclid3 ↦ oseenMultiplierHess s om lam η j l ((2 * Real.pi) • ξ)) := by
    have heq : (fun ξ : Euclid3 ↦ oseenMultiplierHess s om lam η j l ((2 * Real.pi) • ξ)) =
        fun ξ : Euclid3 ↦
          -(Complex.ofRealCLM ((((2 * Real.pi) • ξ) j) * (((2 * Real.pi) • ξ) l))) *
            (spaceTimeOseenDispersion s om lam η ((2 * Real.pi) • ξ))⁻¹ := by
      ext ξ; rw [oseenMultiplierHess_def, div_eq_mul_inv]; rfl
    rw [heq]
    refine (Complex.ofRealCLM.continuous.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp
          (continuous_id.const_smul (2 * Real.pi))).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) l).comp
          (continuous_id.const_smul (2 * Real.pi))))).neg.mul
      (contDiff_inv_spaceTimeOseenDispersion_smul ha).continuous
  exact ⟨hcont, 1, fun ξ ↦
    norm_oseenMultiplierHess_le s om lam η j l ((2 * Real.pi) • ξ)⟩

end DispersionAndMultipliers

/-! ### Annular Frequency-Space Symbols and Exact Oseen Profiles -/

section AnnularOseenProfiles

/-- Annular frequency-support predicate on a time-mode family $\psi : \mathbb{Z} \to \mathrm{Fin}\,3
\to \mathcal{S}(\mathbb{R}^3; \mathbb{C})$: every entry has compact support and vanishes on an open
ball around the spatial frequency origin $0$. -/
def IsAnnularSymbol (ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)) : Prop :=
  (∀ k : ℤ, ∀ j : Fin 3, HasCompactSupport (ψ k j : Euclid3 → ℂ)) ∧
    (∀ k : ℤ, ∀ j : Fin 3, ∃ r : ℝ, 0 < r ∧
      ∀ ξ : Euclid3, ‖ξ‖ < r → ψ k j ξ = 0)

/-- Unfolding characterization of `IsAnnularSymbol`. -/
@[simp, grind =]
lemma isAnnularSymbol_iff {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} :
    IsAnnularSymbol ψ ↔
      (∀ k : ℤ, ∀ j : Fin 3, HasCompactSupport (ψ k j : Euclid3 → ℂ)) ∧
        (∀ k : ℤ, ∀ j : Fin 3, ∃ r : ℝ, 0 < r ∧
          ∀ ξ : Euclid3, ‖ξ‖ < r → ψ k j ξ = 0) :=
  Iff.rfl

/-- The zero symbol family satisfies `IsAnnularSymbol`. -/
theorem isAnnularSymbol_zero : IsAnnularSymbol (0 : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)) :=
  ⟨fun _ _ ↦ HasCompactSupport.zero, fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ rfl⟩⟩

/-- Closure of `IsAnnularSymbol` under pointwise subtraction. -/
theorem IsAnnularSymbol.sub {ψ₁ ψ₂ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)}
    (h₁ : IsAnnularSymbol ψ₁) (h₂ : IsAnnularSymbol ψ₂) :
    IsAnnularSymbol (fun k j ↦ ψ₁ k j - ψ₂ k j) := by
  refine ⟨fun k j ↦ (h₁.1 k j).sub (h₂.1 k j), fun k j ↦ ?_⟩
  obtain ⟨r₁, hr₁, hz₁⟩ := h₁.2 k j
  obtain ⟨r₂, hr₂, hz₂⟩ := h₂.2 k j
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ξ hξ ↦ ?_⟩
  have h1 := hz₁ ξ (lt_of_lt_of_le hξ (min_le_left _ _))
  have h2 := hz₂ ξ (lt_of_lt_of_le hξ (min_le_right _ _))
  simp [h1, h2]

/-- Padding an annular family defined on a finite mode set `F` by `0` outside `F` produces a
global `IsAnnularSymbol` family. -/
theorem isAnnularSymbol_pad (F : Finset ℤ) {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)}
    (hsupp : ∀ k ∈ F, ∀ j : Fin 3, HasCompactSupport (ψ k j : Euclid3 → ℂ))
    (hzero : ∀ k ∈ F, ∀ j : Fin 3,
      ∃ r : ℝ, 0 < r ∧ ∀ ξ : Euclid3, ‖ξ‖ < r → ψ k j ξ = 0) :
    IsAnnularSymbol (fun k j ↦ if k ∈ F then ψ k j else 0) := by
  refine ⟨fun k j ↦ ?_, fun k j ↦ ?_⟩
  · by_cases hk : k ∈ F
    · simpa [hk] using hsupp k hk j
    · simp [hk, HasCompactSupport.zero]
  · by_cases hk : k ∈ F
    · simpa [hk] using hzero k hk j
    · exact ⟨1, zero_lt_one, fun ξ _ ↦ by simp [hk]⟩

/-- Smoothness of the product $m \cdot \varphi$ when $m$ is smooth away from $0$ and $\varphi$
vanishes on an open ball around $0$. -/
lemma contDiff_mul_of_vanish_ball {m : Euclid3 → ℂ}
    (hm : ContDiffOn ℝ (⊤ : ℕ∞) m {(0 : Euclid3)}ᶜ) {φ : 𝓢(Euclid3, ℂ)}
    (hφ0 : ∃ r : ℝ, 0 < r ∧ ∀ ξ : Euclid3, ‖ξ‖ < r → φ ξ = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Euclid3 ↦ m ξ * φ ξ) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst hξ
    obtain ⟨r, hr, hzero⟩ := hφ0
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Euclid3) hr] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    simp [hzero y hy]
  · exact (hm.contDiffAt (isOpen_ne.mem_nhds hξ)).mul ((φ.smooth (⊤ : ℕ∞)).contDiffAt)

/-- Multiply a compactly supported Schwartz symbol vanishing near $0$ by a smooth symbol on
$\mathbb{R}^3 \setminus \{0\}$. -/
noncomputable def annularMul (m : Euclid3 → ℂ)
    (hm : ContDiffOn ℝ (⊤ : ℕ∞) m {(0 : Euclid3)}ᶜ) (φ : 𝓢(Euclid3, ℂ))
    (hsupp : HasCompactSupport (φ : Euclid3 → ℂ))
    (hzero : ∃ r : ℝ, 0 < r ∧ ∀ ξ : Euclid3, ‖ξ‖ < r → φ ξ = 0) :
    𝓢(Euclid3, ℂ) :=
  (hsupp.mul_left).toSchwartzMap (contDiff_mul_of_vanish_ball hm hzero)

/-- Pointwise evaluation of `annularMul`. -/
lemma annularMul_apply (m : Euclid3 → ℂ)
    (hm : ContDiffOn ℝ (⊤ : ℕ∞) m {(0 : Euclid3)}ᶜ) (φ : 𝓢(Euclid3, ℂ))
    (hsupp : HasCompactSupport (φ : Euclid3 → ℂ))
    (hzero : ∃ r : ℝ, 0 < r ∧ ∀ ξ : Euclid3, ‖ξ‖ < r → φ ξ = 0) (ξ : Euclid3) :
    annularMul m hm φ hsupp hzero ξ = m ξ * φ ξ := rfl

/-- Frequency-space differentiation operator $\varphi \mapsto (2\pi i \xi_\ell) \varphi$ on
$\mathcal{S}(\mathbb{R}^3; \mathbb{C})$. -/
noncomputable def freqDeriv (l : Fin 3) (φ : 𝓢(Euclid3, ℂ)) : 𝓢(Euclid3, ℂ) :=
  (2 * Real.pi * Complex.I) •
    SchwartzMap.smulLeftCLM ℂ
      (fun ξ : Euclid3 ↦ inner ℝ ξ (EuclideanSpace.single l (1 : ℝ))) φ

private lemma inner_euclid3_single_one (ξ : Euclid3) (l : Fin 3) :
    inner ℝ ξ (EuclideanSpace.single l (1 : ℝ)) = ξ l := by
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single l]
  · simp [EuclideanSpace.single]
  · intro i _ hil; simp [EuclideanSpace.single, hil]
  · intro h; exact absurd (Finset.mem_univ l) h

/-- Pointwise evaluation of `freqDeriv`. -/
lemma freqDeriv_apply (l : Fin 3) (φ : 𝓢(Euclid3, ℂ)) (ξ : Euclid3) :
    freqDeriv l φ ξ = (2 * Real.pi * Complex.I * (ξ l : ℂ)) * φ ξ := by
  have htg :
      (fun y : Euclid3 ↦ inner ℝ y (EuclideanSpace.single l (1 : ℝ))).HasTemperateGrowth := by
    fun_prop
  change (2 * Real.pi * Complex.I) *
      (SchwartzMap.smulLeftCLM ℂ
        (fun y : Euclid3 ↦ inner ℝ y (EuclideanSpace.single l (1 : ℝ))) φ ξ) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, inner_euclid3_single_one,
    Complex.real_smul]
  ring

/-- Inverse Fourier transform intertwines `freqDeriv l` with $\partial_{e_\ell}$. -/
lemma lineDerivOp_fourierInv_eq_freqDeriv (l : Fin 3) (φ : 𝓢(Euclid3, ℂ)) :
    ∂_{EuclideanSpace.single l (1 : ℝ)} (𝓕⁻ φ) = 𝓕⁻ (freqDeriv l φ) :=
  SchwartzMap.lineDerivOp_fourierInv_eq φ (EuclideanSpace.single l (1 : ℝ))

/-- Smoothness of the pressure symbol $\xi \mapsto -i \xi_m / (2\pi \|\xi\|^2)$ away from $0$. -/
lemma contDiffOn_pressureSymbol (m : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun ξ : Euclid3 ↦
        -Complex.I * (ξ m : ℂ) / (2 * Real.pi * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))
      {(0 : Euclid3)}ᶜ := by
  have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Euclid3 ↦ -Complex.I * (ξ m : ℂ)) :=
    contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff)
  have hden : ContDiff ℝ (⊤ : ℕ∞)
      (fun ξ : Euclid3 ↦ (2 * Real.pi : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_norm_sq_euclid3)
  have hne : ∀ ξ ∈ ({(0 : Euclid3)}ᶜ : Set Euclid3),
      (2 * Real.pi : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := hξ
    refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) ?_
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ0))
  simpa only [div_eq_mul_inv, Pi.inv_apply] using
    hnum.contDiffOn.mul (hden.contDiffOn.inv hne)

/-- Frequency-space pressure symbol $\widehat{\mathfrak{p}}_k$. -/
noncomputable def annularPhat {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ)
    (k : ℤ) : 𝓢(Euclid3, ℂ) :=
  ∑ m : Fin 3, annularMul
    (fun ξ : Euclid3 ↦ -Complex.I * (ξ m : ℂ) / (2 * Real.pi * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))
    (contDiffOn_pressureSymbol m) (ψ k m) (hψ.1 k m) (hψ.2 k m)

/-- Pointwise evaluation of `annularPhat`. -/
lemma annularPhat_apply {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ)
    (k : ℤ) (ξ : Euclid3) :
    annularPhat hψ k ξ =
      ∑ m : Fin 3,
        (-Complex.I * (ξ m : ℂ) / (2 * Real.pi * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) * ψ k m ξ := by
  simp [annularPhat, annularMul_apply]

/-- Frequency-space pressure-gradient symbol $\widehat{D\mathfrak{p}}_{k, j}$. -/
noncomputable def annularDpHat {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)}
    (hψ : IsAnnularSymbol ψ) (k : ℤ) (j : Fin 3) : 𝓢(Euclid3, ℂ) :=
  freqDeriv j (annularPhat hψ k)

/-- Pointwise evaluation of `annularDpHat` as a Riesz double-transform sum. -/
lemma annularDpHat_apply {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ)
    (k : ℤ) (j : Fin 3) (ξ : Euclid3) :
    annularDpHat hψ k j ξ =
      ∑ m : Fin 3, ((ξ j * ξ m / ‖ξ‖ ^ 2 : ℝ) : ℂ) * ψ k m ξ := by
  rw [annularDpHat, freqDeriv_apply, annularPhat_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hξ : ξ = 0
  · subst hξ
    obtain ⟨r, hr, hz⟩ := hψ.2 k m
    have hz0 : ψ k m 0 = 0 := hz 0 (by simpa using hr)
    simp [hz0]
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnorm : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))
    push_cast
    field_simp [hpi, hnorm]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- Frequency-space Helmholtz-projected forcing symbol $\widehat{\mathbb{P} g}_{k, j}$. -/
noncomputable def annularPgHat {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)}
    (hψ : IsAnnularSymbol ψ) (k : ℤ) (j : Fin 3) : 𝓢(Euclid3, ℂ) :=
  ψ k j - annularDpHat hψ k j

/-- Compact support of the Helmholtz-projected annular forcing symbol. -/
lemma annularPgHat_hasCompactSupport {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)}
    (hψ : IsAnnularSymbol ψ) (k : ℤ) (j : Fin 3) :
    HasCompactSupport (annularPgHat hψ k j : Euclid3 → ℂ) := by
  refine (hψ.1 k j).sub ?_
  have heq : (annularDpHat hψ k j : Euclid3 → ℂ) =
      ∑ m : Fin 3,
        fun ξ : Euclid3 ↦ ((ξ j * ξ m / ‖ξ‖ ^ 2 : ℝ) : ℂ) * ψ k m ξ := by
    ext ξ; simpa [Finset.sum_apply] using annularDpHat_apply hψ k j ξ
  rw [heq]
  exact HasCompactSupport.finset_sum fun m _ ↦ (hψ.1 k m).mul_left

/-- Vanishing near the spatial frequency origin for the Helmholtz-projected annular symbol. -/
lemma annularPgHat_vanish_ball {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)}
    (hψ : IsAnnularSymbol ψ) (k : ℤ) (j : Fin 3) :
    ∃ r : ℝ, 0 < r ∧ ∀ ξ : Euclid3, ‖ξ‖ < r → annularPgHat hψ k j ξ = 0 := by
  obtain ⟨r0, hr0, hz0⟩ := hψ.2 k 0
  obtain ⟨r1, hr1, hz1⟩ := hψ.2 k 1
  obtain ⟨r2, hr2, hz2⟩ := hψ.2 k 2
  refine ⟨min r0 (min r1 r2), lt_min hr0 (lt_min hr1 hr2), fun ξ hξ ↦ ?_⟩
  have hz (m : Fin 3) : ψ k m ξ = 0 := by
    fin_cases m
    · exact hz0 ξ (lt_of_lt_of_le hξ (min_le_left _ _))
    · exact hz1 ξ (lt_of_lt_of_le hξ ((min_le_right _ _).trans (min_le_left _ _)))
    · exact hz2 ξ (lt_of_lt_of_le hξ ((min_le_right _ _).trans (min_le_right _ _)))
  change ψ k j ξ - annularDpHat hψ k j ξ = 0
  rw [hz j, annularDpHat_apply]
  simp [hz]

private lemma annularPgHat_div_free {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)}
    (hψ : IsAnnularSymbol ψ) (k : ℤ) (ξ : Euclid3) :
    ∑ j : Fin 3, (ξ j : ℂ) * annularPgHat hψ k j ξ = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hnorm : (‖ξ‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
    have hnormC : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
    have hsum_sq : ∑ j : Fin 3, ((ξ j : ℂ) * (ξ j : ℂ)) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      have hR : ∑ j : Fin 3, ξ j * ξ j = ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, sq]
      exact_mod_cast hR
    have hstep : ∑ j : Fin 3, (ξ j : ℂ) * annularDpHat hψ k j ξ =
        ∑ m : Fin 3, (ξ m : ℂ) * ψ k m ξ := by
      simp_rw [annularDpHat_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hterm (j : Fin 3) :
          (ξ j : ℂ) * (((ξ j * ξ m / ‖ξ‖ ^ 2 : ℝ) : ℂ) * ψ k m ξ) =
            ((ξ j : ℂ) * (ξ j : ℂ)) *
              (((ξ m : ℂ) * ψ k m ξ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
        push_cast; ring
      simp_rw [hterm]
      rw [← Finset.sum_mul, hsum_sq, mul_div_cancel₀ _ hnormC]
    calc ∑ j : Fin 3, (ξ j : ℂ) * annularPgHat hψ k j ξ
        = ∑ j : Fin 3, ((ξ j : ℂ) * ψ k j ξ - (ξ j : ℂ) * annularDpHat hψ k j ξ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change (ξ j : ℂ) * (ψ k j ξ - annularDpHat hψ k j ξ) = _
          ring
      _ = (∑ j : Fin 3, (ξ j : ℂ) * ψ k j ξ) -
            (∑ j : Fin 3, (ξ j : ℂ) * annularDpHat hψ k j ξ) := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [hstep, sub_self]

/-- Frequency-space Oseen velocity symbol $\widehat{u}_{k, j}$. -/
noncomputable def annularUhat (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T))
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) (k : ℤ) (j : Fin 3) :
    𝓢(Euclid3, ℂ) :=
  annularMul
    (fun ξ : Euclid3 ↦
      (spaceTimeOseenDispersion s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ))⁻¹)
    (contDiff_inv_spaceTimeOseenDispersion_smul
      ((add_mul_ne_zero_of_notMem_lattice hs).2 k)).contDiffOn
    (annularPgHat hψ k j) (annularPgHat_hasCompactSupport hψ k j)
    (annularPgHat_vanish_ball hψ k j)

/-- Pointwise evaluation of `annularUhat`. -/
lemma annularUhat_apply (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T))
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) (k : ℤ) (j : Fin 3)
    (ξ : Euclid3) :
    annularUhat T lam s hs hψ k j ξ =
      (spaceTimeOseenDispersion s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ))⁻¹ *
        annularPgHat hψ k j ξ := rfl

/-- Frequency-space velocity-gradient symbol $\widehat{Du}_{k, j, \ell}$. -/
noncomputable def annularDuHat (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T))
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) (k : ℤ) (j l : Fin 3) :
    𝓢(Euclid3, ℂ) :=
  freqDeriv l (annularUhat T lam s hs hψ k j)

/-- Frequency-space velocity-Hessian symbol $\widehat{D^2 u}_{k, j, \ell, r}$. -/
noncomputable def annularD2uHat (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T))
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ)
    (k : ℤ) (j l r : Fin 3) : 𝓢(Euclid3, ℂ) :=
  freqDeriv r (annularDuHat T lam s hs hψ k j l)

/-- Frequency-space shifted time-derivative symbol $\widehat{W}_{k, j}$. -/
noncomputable def annularWtHat (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T))
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) (k : ℤ) (j : Fin 3) :
    𝓢(Euclid3, ℂ) :=
  (Complex.I * ((s + (2 * Real.pi / T) * (k : ℝ) : ℝ) : ℂ)) • annularUhat T lam s hs hψ k j

private lemma annularDuHat_div_free (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T))
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ)
    (k : ℤ) (ξ : Euclid3) :
    ∑ l : Fin 3, annularDuHat T lam s hs hψ k l l ξ = 0 := by
  set Dinv : ℂ :=
    (spaceTimeOseenDispersion s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ))⁻¹
  have hterm (l : Fin 3) :
      annularDuHat T lam s hs hψ k l l ξ =
        ((2 * Real.pi * Complex.I) * Dinv) * ((ξ l : ℂ) * annularPgHat hψ k l ξ) := by
    rw [annularDuHat, freqDeriv_apply, annularUhat_apply]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, annularPgHat_div_free hψ k ξ, mul_zero]

/-- Symmetry of the frequency-space velocity Hessian symbol in its spatial indices. -/
lemma annularD2uHat_symm (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T))
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ)
    (k : ℤ) (j l r : Fin 3) :
    annularD2uHat T lam s hs hψ k j l r = annularD2uHat T lam s hs hψ k j r l := by
  ext ξ
  simp only [annularD2uHat, annularDuHat, freqDeriv_apply]
  ring

private lemma annularOseen_freq_pde (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T))
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) (k : ℤ) (j : Fin 3)
    (ξ : Euclid3) :
    annularWtHat T lam s hs hψ k j ξ -
      (∑ l : Fin 3, annularD2uHat T lam s hs hψ k j l l ξ) -
      (lam : ℂ) * annularDuHat T lam s hs hψ k j 0 ξ +
      annularDpHat hψ k j ξ = ψ k j ξ := by
  set om : ℝ := 2 * Real.pi / T
  set N : ℂ := spaceTimeOseenDispersion s om lam (k : ℝ) ((2 * Real.pi) • ξ)
  set U : ℂ := N⁻¹ * annularPgHat hψ k j ξ
  have hN : N ≠ 0 :=
    spaceTimeOseenDispersion_smul_ne_zero ((add_mul_ne_zero_of_notMem_lattice hs).2 k) ξ
  have hlap : ∑ l : Fin 3, annularD2uHat T lam s hs hψ k j l l ξ =
      -(((‖(2 * Real.pi) • ξ‖ ^ 2 : ℝ) : ℂ)) * U := by
    have hterm (l : Fin 3) :
        annularD2uHat T lam s hs hψ k j l l ξ =
          -((((((2 * Real.pi) • ξ) l) ^ 2 : ℝ) : ℂ)) * U := by
      simp only [annularD2uHat, annularDuHat, freqDeriv_apply, annularUhat_apply,
        PiLp.smul_apply, smul_eq_mul]
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc (2 * ↑Real.pi * Complex.I * ↑(ξ l)) *
            ((2 * ↑Real.pi * Complex.I * ↑(ξ l)) * U)
          = (Complex.I ^ 2 * (2 * ↑Real.pi * ↑(ξ l)) ^ 2) * U := by ring
        _ = -((2 * ↑Real.pi * ↑(ξ l)) ^ 2) * U := by rw [hI2]; ring
    simp_rw [hterm]
    rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    congr 1
    have hR : ∑ l : Fin 3, (((2 * Real.pi) • ξ) l) ^ 2 = ‖(2 * Real.pi) • ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hC : (∑ l : Fin 3, (((((2 * Real.pi) • ξ) l) ^ 2 : ℝ) : ℂ)) =
        (((‖(2 * Real.pi) • ξ‖ ^ 2 : ℝ) : ℂ)) := by exact_mod_cast hR
    rw [hC]
  have hwt : annularWtHat T lam s hs hψ k j ξ =
      (Complex.I * ((s + om * (k : ℝ) : ℝ) : ℂ)) * U := rfl
  have hdrift : (lam : ℂ) * annularDuHat T lam s hs hψ k j 0 ξ =
      (Complex.I * ((lam * (((2 * Real.pi) • ξ) 0) : ℝ) : ℂ)) * U := by
    simp only [annularDuHat, freqDeriv_apply, annularUhat_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast; ring
  have hcomb :
      annularWtHat T lam s hs hψ k j ξ -
        (∑ l : Fin 3, annularD2uHat T lam s hs hψ k j l l ξ) -
        (lam : ℂ) * annularDuHat T lam s hs hψ k j 0 ξ =
      annularPgHat hψ k j ξ := by
    rw [hwt, hlap, hdrift]
    have hN_eq : N = ((‖(2 * Real.pi) • ξ‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((s + om * (k : ℝ) - lam * (((2 * Real.pi) • ξ) 0) : ℝ) : ℂ) :=
      spaceTimeOseenDispersion_def s om lam (k : ℝ) ((2 * Real.pi) • ξ)
    have hfac :
        Complex.I * ((s + om * (k : ℝ) : ℝ) : ℂ) -
          (-(((‖(2 * Real.pi) • ξ‖ ^ 2 : ℝ) : ℂ))) -
          Complex.I * ((lam * (((2 * Real.pi) • ξ) 0) : ℝ) : ℂ) = N := by
      rw [hN_eq]; push_cast; ring
    calc Complex.I * ↑(s + om * ↑k) * U -
          -↑(‖(2 * Real.pi) • ξ‖ ^ 2) * U -
          Complex.I * ↑(lam * ((2 * Real.pi) • ξ) 0) * U
        = (Complex.I * ↑(s + om * ↑k) - (-↑(‖(2 * Real.pi) • ξ‖ ^ 2)) -
            Complex.I * ↑(lam * ((2 * Real.pi) • ξ) 0)) * U := by ring
      _ = N * U := by rw [hfac]
      _ = annularPgHat hψ k j ξ := by dsimp [U]; rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  rw [hcomb]
  change (ψ k j ξ - annularDpHat hψ k j ξ) + annularDpHat hψ k j ξ = ψ k j ξ
  ring

end AnnularOseenProfiles

/-! ### Real-Space Annular Oseen Fields and Linearity -/

section RealSpaceFieldsAndLinearity

private lemma piLp_norm_le_sum {ι : Type*} [Fintype ι] (v : PiLp 2 fun _ : ι ↦ ℂ) :
    ‖v‖ ≤ ∑ i : ι, ‖v i‖ := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : ι, ‖v i‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : ι, ‖v i‖ ^ 2
        ≤ ∑ i : ι, ‖v i‖ * ∑ j : ι, ‖v j‖ :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [sq]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun j _ ↦ norm_nonneg (v j)) (Finset.mem_univ i))
              (norm_nonneg (v i))
      _ = (∑ i : ι, ‖v i‖) ^ 2 := by rw [← Finset.sum_mul, sq]
  nlinarith [norm_nonneg v, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (v i)]

/-- Coordinatewise $L^q$ triangle inequality for `WithLp.toLp 2`-valued maps. -/
lemma eLpNorm_toLp_le_sum {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {q : ℝ} (hq : 1 ≤ q) {f : α → ι → ℂ}
    (hf : ∀ i : ι, AEStronglyMeasurable (fun a ↦ f a i) μ) :
    eLpNorm (fun a ↦ (WithLp.toLp 2 (f a) : PiLp 2 fun _ : ι ↦ ℂ)) (ENNReal.ofReal q) μ ≤
      ∑ i : ι, eLpNorm (fun a ↦ f a i) (ENNReal.ofReal q) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hmeas : AEStronglyMeasurable
      (fun a ↦ (WithLp.toLp 2 (f a) : PiLp 2 fun _ : ι ↦ ℂ)) μ :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℂ)).comp_aestronglyMeasurable
      (aestronglyMeasurable_iff_aemeasurable.mpr
        (AEMeasurable.of_eval fun i ↦ (hf i).aemeasurable))
  refine (eLpNorm_mono_real hmeas (fun a ↦ piLp_norm_le_sum (WithLp.toLp 2 (f a)))).trans ?_
  have hsum : (fun a ↦ ∑ i : ι, ‖f a i‖) = ∑ i : ι, fun a ↦ ‖f a i‖ := by
    ext a; simp
  rw [hsum]
  refine (eLpNorm_sum_le hp1).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact eLpNorm_norm _ (hf i)

/-- Coordinatewise `MemLp` implies `MemLp` for `WithLp.toLp 2`-valued maps. -/
lemma memLp_toLp_of_coord {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {q : ℝ} (hq : 1 ≤ q) {f : α → ι → ℂ}
    (hf : ∀ i : ι, MemLp (fun a ↦ f a i) (ENNReal.ofReal q) μ) :
    MemLp (fun a ↦ (WithLp.toLp 2 (f a) : PiLp 2 fun _ : ι ↦ ℂ)) (ENNReal.ofReal q) μ :=
  lt_of_le_of_lt (eLpNorm_toLp_le_sum hq fun i ↦ (hf i).aestronglyMeasurable)
    (ENNReal.sum_lt_top.mpr fun i _ ↦ (hf i).eLpNorm_lt_top)

/-- Coordinatewise `lpNorm` triangle inequality for `WithLp.toLp 2`-valued maps. -/
lemma lpNorm_toLp_le_sum {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {q : ℝ} (hq : 1 ≤ q) {f : α → ι → ℂ}
    (hf : ∀ i : ι, MemLp (fun a ↦ f a i) (ENNReal.ofReal q) μ) :
    lpNorm (fun a ↦ (WithLp.toLp 2 (f a) : PiLp 2 fun _ : ι ↦ ℂ)) (ENNReal.ofReal q) μ ≤
      ∑ i : ι, lpNorm (fun a ↦ f a i) (ENNReal.ofReal q) μ := by
  rw [← toReal_eLpNorm]
  simp_rw [← toReal_eLpNorm]
  have hfin : (∑ i : ι, eLpNorm (fun a ↦ f a i) (ENNReal.ofReal q) μ) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun i _ ↦ (hf i).eLpNorm_lt_top).ne
  calc (eLpNorm (fun a ↦ (WithLp.toLp 2 (f a) : PiLp 2 fun _ : ι ↦ ℂ))
          (ENNReal.ofReal q) μ).toReal
      ≤ (∑ i : ι, eLpNorm (fun a ↦ f a i) (ENNReal.ofReal q) μ).toReal :=
        ENNReal.toReal_mono hfin (eLpNorm_toLp_le_sum hq fun i ↦ (hf i).aestronglyMeasurable)
    _ = ∑ i : ι, (eLpNorm (fun a ↦ f a i) (ENNReal.ofReal q) μ).toReal :=
        ENNReal.toReal_sum fun i _ ↦ (hf i).eLpNorm_lt_top.ne

/-- Coordinate dominance of `eLpNorm` for `PiLp 2`-valued maps. -/
lemma eLpNorm_coord_le {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {p : ℝ≥0∞} {f : α → PiLp 2 fun _ : ι ↦ ℂ}
    (hf : AEStronglyMeasurable f μ) (i : ι) :
    eLpNorm (fun a ↦ f a i) p μ ≤ eLpNorm f p μ :=
  (eLpNorm_mono_real ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) i).comp_aestronglyMeasurable hf)
    fun a ↦ PiLp.norm_apply_le (f a) i).trans_eq (eLpNorm_norm _ hf)

/-- Coordinate dominance of `lpNorm` for `PiLp 2`-valued maps. -/
lemma lpNorm_coord_le {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {p : ℝ≥0∞} {f : α → PiLp 2 fun _ : ι ↦ ℂ} (hf : MemLp f p μ) (i : ι) :
    lpNorm (fun a ↦ f a i) p μ ≤ lpNorm f p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (eLpNorm_coord_le hf.aestronglyMeasurable i)

/-- Vector-valued annular trigonometric-Schwartz forcing on $\mathbb{T}_{\mathcal{T}} \times
\mathbb{R}^3$. -/
noncomputable def annularOseenForcing (T : ℝ) (F : Finset ℤ)
    (ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)) : AddCircle T × Euclid3 → Vec3C :=
  fun z ↦ WithLp.toLp 2 fun j : Fin 3 ↦ torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k j)) z

/-- Helmholtz-projected annular forcing field $\mathbb{P} g$ on $\mathbb{T}_{\mathcal{T}} \times
\mathbb{R}^3$. -/
noncomputable def annularOseenPg (T : ℝ) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    AddCircle T × Euclid3 → Vec3C :=
  fun z ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    torusTrigEval T F (fun k ↦ 𝓕⁻ (annularPgHat hψ k j)) z

/-- Exact annular Oseen velocity field $u$ on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$. -/
noncomputable def annularOseenU (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    AddCircle T × Euclid3 → Vec3C :=
  fun z ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    torusTrigEval T F (fun k ↦ 𝓕⁻ (annularUhat T lam s hs hψ k j)) z

/-- Exact annular Oseen shifted time derivative $W = i s u + \partial_t u$. -/
noncomputable def annularOseenWt (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    AddCircle T × Euclid3 → Vec3C :=
  fun z ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    torusTrigEval T F (fun k ↦ 𝓕⁻ (annularWtHat T lam s hs hψ k j)) z

/-- Exact annular Oseen pressure gradient $D\mathfrak{p}$. -/
noncomputable def annularOseenDp (T : ℝ) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    AddCircle T × Euclid3 → Vec3C :=
  fun z ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    torusTrigEval T F (fun k ↦ 𝓕⁻ (annularDpHat hψ k j)) z

/-- Exact annular Oseen velocity gradient $Du$. -/
noncomputable def annularOseenDu (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    AddCircle T × Euclid3 → Mat3C :=
  fun z ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
    torusTrigEval T F (fun k ↦ 𝓕⁻ (annularDuHat T lam s hs hψ k p.1 p.2)) z

/-- Exact annular Oseen velocity Hessian $D^2 u$. -/
noncomputable def annularOseenD2u (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    AddCircle T × Euclid3 → Hess3C :=
  fun z ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 × Fin 3 ↦
    torusTrigEval T F (fun k ↦ 𝓕⁻ (annularD2uHat T lam s hs hψ k p.1 p.2.1 p.2.2)) z

/-- Exact annular Oseen raw pressure $\mathfrak{p}^{\mathrm{raw}}$ (decaying in $x$, used for
$q < 3$). -/
noncomputable def annularOseenPRaw (T : ℝ) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    AddCircle T × Euclid3 → ℂ :=
  torusTrigEval T F (fun k ↦ 𝓕⁻ (annularPhat hψ k))

/-- Exact annular Oseen mean-subtracted pressure $\mathfrak{p} - \fint_{B_1} \mathfrak{p}$
(normalized on $B(0, 1)$, used for $q \ge 3$). -/
noncomputable def annularOseenPSubMean (T : ℝ) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    AddCircle T × Euclid3 → ℂ :=
  fun z ↦ annularOseenPRaw T F hψ z -
    ⨍ y in Metric.ball (0 : Euclid3) 1, annularOseenPRaw T F hψ (z.1, y)

private lemma setAverage_ball_annularOseenPRaw (T : ℝ) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) (t : AddCircle T) :
    (⨍ y in Metric.ball (0 : Euclid3) 1, annularOseenPRaw T F hψ (t, y)) =
      ∑ k ∈ F, (fourier k t : ℂ) *
        (⨍ y in Metric.ball (0 : Euclid3) 1,
          (𝓕⁻ (annularPhat hψ k) : 𝓢(Euclid3, ℂ)) y) := by
  let S : Set Euclid3 := Metric.ball (0 : Euclid3) 1
  have hterm (k : ℤ) : IntegrableOn (fun y : Euclid3 ↦
      (fourier k t : ℂ) * (𝓕⁻ (annularPhat hψ k) : 𝓢(Euclid3, ℂ)) y) S volume :=
    ((𝓕⁻ (annularPhat hψ k) : 𝓢(Euclid3, ℂ)).integrable.integrableOn).const_mul _
  have hfun : (fun y : Euclid3 ↦ annularOseenPRaw T F hψ (t, y)) =
      fun y ↦ ∑ k ∈ F,
        (fourier k t : ℂ) * (𝓕⁻ (annularPhat hψ k) : 𝓢(Euclid3, ℂ)) y := rfl
  rw [setAverage_eq, hfun, integral_finsetSum F fun k _ ↦ hterm k, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, setAverage_eq, Complex.real_smul, Complex.real_smul]
  ring

/-- Continuity of `annularOseenForcing`. -/
theorem continuous_annularOseenForcing (T : ℝ) (F : Finset ℤ)
    (ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)) : Continuous (annularOseenForcing T F ψ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_torusTrigEval T F _)

/-- Continuity of `annularOseenU`. -/
theorem continuous_annularOseenU (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    Continuous (annularOseenU T lam s hs F hψ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_torusTrigEval T F _)

/-- Continuity of `annularOseenWt`. -/
theorem continuous_annularOseenWt (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    Continuous (annularOseenWt T lam s hs F hψ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_torusTrigEval T F _)

/-- Continuity of `annularOseenDp`. -/
theorem continuous_annularOseenDp (T : ℝ) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    Continuous (annularOseenDp T F hψ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_torusTrigEval T F _)

/-- Continuity of `annularOseenDu`. -/
theorem continuous_annularOseenDu (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    Continuous (annularOseenDu T lam s hs F hψ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_torusTrigEval T F _)

/-- Continuity of `annularOseenD2u`. -/
theorem continuous_annularOseenD2u (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    Continuous (annularOseenD2u T lam s hs F hψ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_torusTrigEval T F _)

/-- Continuity of `annularOseenPRaw`. -/
theorem continuous_annularOseenPRaw (T : ℝ) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    Continuous (annularOseenPRaw T F hψ) :=
  continuous_torusTrigEval T F _

/-- Continuity of `annularOseenPSubMean`. -/
theorem continuous_annularOseenPSubMean (T : ℝ) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    Continuous (annularOseenPSubMean T F hψ) := by
  have heq : annularOseenPSubMean T F hψ = fun z ↦ annularOseenPRaw T F hψ z -
      ∑ k ∈ F, (fourier k z.1 : ℂ) *
        (⨍ y in Metric.ball (0 : Euclid3) 1,
          (𝓕⁻ (annularPhat hψ k) : 𝓢(Euclid3, ℂ)) y) := by
    ext z
    exact congrArg (annularOseenPRaw T F hψ z - ·) (setAverage_ball_annularOseenPRaw T F hψ z.1)
  rw [heq]
  exact (continuous_annularOseenPRaw T F hψ).sub
    (continuous_finsetSum F fun k _ ↦ ((fourier k).continuous.comp continuous_fst).mul
      continuous_const)

/-- $L^q$ membership of `annularOseenForcing`. -/
theorem memLp_annularOseenForcing (T : ℝ) [Fact (0 < T)] {q : ℝ} (hq : 1 ≤ q) (F : Finset ℤ)
    (ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)) :
    MemLp (annularOseenForcing T F ψ) (ENNReal.ofReal q) (torusSpaceMeasure T) :=
  memLp_toLp_of_coord hq fun j ↦
    memLp_torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k j)) (ENNReal.ofReal q)

/-- $L^q$ membership of `annularOseenU`. -/
theorem memLp_annularOseenU (T : ℝ) [Fact (0 < T)] {q : ℝ} (hq : 1 ≤ q) (lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    MemLp (annularOseenU T lam s hs F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) :=
  memLp_toLp_of_coord hq fun _ ↦ memLp_torusTrigEval T F _ (ENNReal.ofReal q)

/-- $L^q$ membership of `annularOseenWt`. -/
theorem memLp_annularOseenWt (T : ℝ) [Fact (0 < T)] {q : ℝ} (hq : 1 ≤ q) (lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    MemLp (annularOseenWt T lam s hs F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) :=
  memLp_toLp_of_coord hq fun _ ↦ memLp_torusTrigEval T F _ (ENNReal.ofReal q)

/-- $L^q$ membership of `annularOseenDp`. -/
theorem memLp_annularOseenDp (T : ℝ) [Fact (0 < T)] {q : ℝ} (hq : 1 ≤ q) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    MemLp (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) :=
  memLp_toLp_of_coord hq fun _ ↦ memLp_torusTrigEval T F _ (ENNReal.ofReal q)

/-- $L^q$ membership of `annularOseenDu`. -/
theorem memLp_annularOseenDu (T : ℝ) [Fact (0 < T)] {q : ℝ} (hq : 1 ≤ q) (lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    MemLp (annularOseenDu T lam s hs F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) :=
  memLp_toLp_of_coord hq fun _ ↦ memLp_torusTrigEval T F _ (ENNReal.ofReal q)

/-- $L^q$ membership of `annularOseenD2u`. -/
theorem memLp_annularOseenD2u (T : ℝ) [Fact (0 < T)] {q : ℝ} (hq : 1 ≤ q) (lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    MemLp (annularOseenD2u T lam s hs F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) :=
  memLp_toLp_of_coord hq fun _ ↦ memLp_torusTrigEval T F _ (ENNReal.ofReal q)

/-- $L^q$ membership of `annularOseenPRaw`. -/
theorem memLp_annularOseenPRaw (T : ℝ) [Fact (0 < T)] {q : ℝ} (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    MemLp (annularOseenPRaw T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) :=
  memLp_torusTrigEval T F _ (ENNReal.ofReal q)

/-- Pointwise divergence-free identity $\mathrm{div}\,u = 0$ for `annularOseenDu`. -/
lemma annularOseen_div_free (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ)
    (z : AddCircle T × Euclid3) :
    ∑ l : Fin 3, annularOseenDu T lam s hs F hψ z (l, l) = 0 := by
  have heq : (∑ l : Fin 3, annularOseenDu T lam s hs F hψ z (l, l)) =
      ∑ k ∈ F, (fourier k z.1 : ℂ) *
        (𝓕⁻ (∑ l : Fin 3, annularDuHat T lam s hs hψ k l l) : 𝓢(Euclid3, ℂ)) z.2 := by
    change (∑ l : Fin 3, ∑ k ∈ F, (fourier k z.1 : ℂ) *
        (𝓕⁻ (annularDuHat T lam s hs hψ k l l) : 𝓢(Euclid3, ℂ)) z.2) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, FourierTransform.fourierInv_sum, sum_apply]
  rw [heq]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h0 : (∑ l : Fin 3, annularDuHat T lam s hs hψ k l l) = 0 := by
    ext ξ; simpa [sum_apply] using annularDuHat_div_free T lam s hs hψ k ξ
  rw [h0, FourierTransform.fourierInv_zero]
  simp

/-- Pointwise modified time-periodic Oseen momentum equation for the annular solver. -/
lemma annularOseen_pointwise_pde (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ)
    (z : AddCircle T × Euclid3) (j : Fin 3) :
    annularOseenWt T lam s hs F hψ z j -
      (∑ l : Fin 3, annularOseenD2u T lam s hs F hψ z (j, l, l)) -
      (lam : ℂ) * annularOseenDu T lam s hs F hψ z (j, 0) +
      annularOseenDp T F hψ z j = annularOseenForcing T F ψ z j := by
  have hmode (k : ℤ) :
      annularWtHat T lam s hs hψ k j -
        (∑ l : Fin 3, annularD2uHat T lam s hs hψ k j l l) -
        (lam : ℂ) • annularDuHat T lam s hs hψ k j 0 +
        annularDpHat hψ k j = ψ k j := by
    ext ξ
    simpa [sum_apply, smul_eq_mul] using annularOseen_freq_pde T lam s hs hψ k j ξ
  change (∑ k ∈ F, (fourier k z.1 : ℂ) *
        (𝓕⁻ (annularWtHat T lam s hs hψ k j) : 𝓢(Euclid3, ℂ)) z.2) -
      (∑ l : Fin 3, ∑ k ∈ F, (fourier k z.1 : ℂ) *
        (𝓕⁻ (annularD2uHat T lam s hs hψ k j l l) : 𝓢(Euclid3, ℂ)) z.2) -
      (lam : ℂ) * (∑ k ∈ F, (fourier k z.1 : ℂ) *
        (𝓕⁻ (annularDuHat T lam s hs hψ k j 0) : 𝓢(Euclid3, ℂ)) z.2) +
      (∑ k ∈ F, (fourier k z.1 : ℂ) *
        (𝓕⁻ (annularDpHat hψ k j) : 𝓢(Euclid3, ℂ)) z.2) =
    ∑ k ∈ F, (fourier k z.1 : ℂ) * (𝓕⁻ (ψ k j) : 𝓢(Euclid3, ℂ)) z.2
  rw [Finset.sum_comm (s := Finset.univ) (t := F), Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinv :=
    congrArg (fun φ : 𝓢(Euclid3, ℂ) ↦ (𝓕⁻ φ : 𝓢(Euclid3, ℂ)) z.2) (hmode k)
  simp only [sub_eq_add_neg, FourierTransform.fourierInv_add, FourierTransform.fourierInv_neg,
    FourierTransform.fourierInv_sum, FourierTransform.fourierInv_smul, add_apply, neg_apply,
    sum_apply, smul_apply, smul_eq_mul] at hinv
  rw [← hinv, ← Finset.mul_sum]
  ring

private lemma annularOseen_hats_zero (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T))
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) {k : ℤ}
    (hk : ∀ j : Fin 3, ψ k j = 0) :
    annularPhat hψ k = 0 ∧
      (∀ j : Fin 3, annularDpHat hψ k j = 0) ∧
      (∀ j : Fin 3, annularPgHat hψ k j = 0) ∧
      (∀ j : Fin 3, annularUhat T lam s hs hψ k j = 0) ∧
      (∀ j l : Fin 3, annularDuHat T lam s hs hψ k j l = 0) ∧
      (∀ j l r : Fin 3, annularD2uHat T lam s hs hψ k j l r = 0) ∧
      (∀ j : Fin 3, annularWtHat T lam s hs hψ k j = 0) := by
  have hp : annularPhat hψ k = 0 := by ext ξ; simp [annularPhat_apply, hk]
  have hdp (j : Fin 3) : annularDpHat hψ k j = 0 := by ext ξ; simp [annularDpHat_apply, hk]
  have hpg (j : Fin 3) : annularPgHat hψ k j = 0 := by
    change ψ k j - annularDpHat hψ k j = 0; rw [hk j, hdp j, sub_zero]
  have hu (j : Fin 3) : annularUhat T lam s hs hψ k j = 0 := by
    ext ξ; rw [annularUhat_apply, hpg j]; simp
  have hdu (j l : Fin 3) : annularDuHat T lam s hs hψ k j l = 0 := by
    ext ξ; rw [annularDuHat, freqDeriv_apply, hu j]; simp
  have hd2u (j l r : Fin 3) : annularD2uHat T lam s hs hψ k j l r = 0 := by
    ext ξ; rw [annularD2uHat, freqDeriv_apply, hdu j l]; simp
  have hwt (j : Fin 3) : annularWtHat T lam s hs hψ k j = 0 := by
    change _ • annularUhat T lam s hs hψ k j = 0; rw [hu j, smul_zero]
  exact ⟨hp, hdp, hpg, hu, hdu, hd2u, hwt⟩

private lemma annularOseen_hats_sub (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T))
    {ψ₁ ψ₂ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)}
    (h₁ : IsAnnularSymbol ψ₁) (h₂ : IsAnnularSymbol ψ₂) (k : ℤ) :
    annularPhat (h₁.sub h₂) k = annularPhat h₁ k - annularPhat h₂ k ∧
      (∀ j : Fin 3,
        annularDpHat (h₁.sub h₂) k j = annularDpHat h₁ k j - annularDpHat h₂ k j) ∧
      (∀ j : Fin 3,
        annularPgHat (h₁.sub h₂) k j = annularPgHat h₁ k j - annularPgHat h₂ k j) ∧
      (∀ j : Fin 3, annularUhat T lam s hs (h₁.sub h₂) k j =
        annularUhat T lam s hs h₁ k j - annularUhat T lam s hs h₂ k j) ∧
      (∀ j l : Fin 3, annularDuHat T lam s hs (h₁.sub h₂) k j l =
        annularDuHat T lam s hs h₁ k j l - annularDuHat T lam s hs h₂ k j l) ∧
      (∀ j l r : Fin 3, annularD2uHat T lam s hs (h₁.sub h₂) k j l r =
        annularD2uHat T lam s hs h₁ k j l r - annularD2uHat T lam s hs h₂ k j l r) ∧
      (∀ j : Fin 3, annularWtHat T lam s hs (h₁.sub h₂) k j =
        annularWtHat T lam s hs h₁ k j - annularWtHat T lam s hs h₂ k j) := by
  have hp : annularPhat (h₁.sub h₂) k = annularPhat h₁ k - annularPhat h₂ k := by
    ext ξ; simp only [annularPhat_apply, sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hdp (j : Fin 3) :
      annularDpHat (h₁.sub h₂) k j = annularDpHat h₁ k j - annularDpHat h₂ k j := by
    ext ξ; simp only [annularDpHat_apply, sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hpg (j : Fin 3) :
      annularPgHat (h₁.sub h₂) k j = annularPgHat h₁ k j - annularPgHat h₂ k j := by
    ext ξ
    change (ψ₁ k j ξ - ψ₂ k j ξ) - annularDpHat (h₁.sub h₂) k j ξ =
      (ψ₁ k j ξ - annularDpHat h₁ k j ξ) - (ψ₂ k j ξ - annularDpHat h₂ k j ξ)
    rw [hdp j]; simp only [sub_apply]; ring
  have hu (j : Fin 3) : annularUhat T lam s hs (h₁.sub h₂) k j =
      annularUhat T lam s hs h₁ k j - annularUhat T lam s hs h₂ k j := by
    ext ξ; simp only [annularUhat_apply, hpg j, sub_apply, mul_sub]
  have hdu (j l : Fin 3) : annularDuHat T lam s hs (h₁.sub h₂) k j l =
      annularDuHat T lam s hs h₁ k j l - annularDuHat T lam s hs h₂ k j l := by
    ext ξ; simp only [annularDuHat, freqDeriv_apply, hu j, sub_apply, mul_sub]
  have hd2u (j l r : Fin 3) : annularD2uHat T lam s hs (h₁.sub h₂) k j l r =
      annularD2uHat T lam s hs h₁ k j l r - annularD2uHat T lam s hs h₂ k j l r := by
    ext ξ; simp only [annularD2uHat, freqDeriv_apply, hdu j l, sub_apply, mul_sub]
  have hwt (j : Fin 3) : annularWtHat T lam s hs (h₁.sub h₂) k j =
      annularWtHat T lam s hs h₁ k j - annularWtHat T lam s hs h₂ k j := by
    change _ • annularUhat T lam s hs (h₁.sub h₂) k j = _
    rw [hu j, smul_sub]; rfl
  exact ⟨hp, hdp, hpg, hu, hdu, hd2u, hwt⟩

private lemma torusTrigEval_subset (T : ℝ) {F₁ F₂ : Finset ℤ} (hsub : F₁ ⊆ F₂)
    (φ : ℤ → 𝓢(Euclid3, ℂ)) (hzero : ∀ k ∈ F₂, k ∉ F₁ → φ k = 0) :
    torusTrigEval T F₁ φ = torusTrigEval T F₂ φ := by
  ext z
  rw [torusTrigEval_def, torusTrigEval_def]
  exact Finset.sum_subset hsub fun k hk2 hk1 ↦ by simp [hzero k hk2 hk1]

private lemma torusTrigEval_fourierInv_sub_union (T : ℝ) (F₁ F₂ : Finset ℤ)
    (θ₁ θ₂ θsub : ℤ → 𝓢(Euclid3, ℂ))
    (hz₁ : ∀ k ∉ F₁, θ₁ k = 0) (hz₂ : ∀ k ∉ F₂, θ₂ k = 0)
    (hsub : ∀ k : ℤ, θsub k = θ₁ k - θ₂ k) :
    torusTrigEval T (F₁ ∪ F₂) (fun k ↦ 𝓕⁻ (θsub k)) =
      torusTrigEval T F₁ (fun k ↦ 𝓕⁻ (θ₁ k)) -
        torusTrigEval T F₂ (fun k ↦ 𝓕⁻ (θ₂ k)) := by
  have h1 : torusTrigEval T F₁ (fun k ↦ 𝓕⁻ (θ₁ k)) =
      torusTrigEval T (F₁ ∪ F₂) (fun k ↦ 𝓕⁻ (θ₁ k)) :=
    torusTrigEval_subset T Finset.subset_union_left _ fun k _ hk ↦ by
      rw [hz₁ k hk, FourierTransform.fourierInv_zero]
  have h2 : torusTrigEval T F₂ (fun k ↦ 𝓕⁻ (θ₂ k)) =
      torusTrigEval T (F₁ ∪ F₂) (fun k ↦ 𝓕⁻ (θ₂ k)) :=
    torusTrigEval_subset T Finset.subset_union_right _ fun k _ hk ↦ by
      rw [hz₂ k hk, FourierTransform.fourierInv_zero]
  rw [h1, h2, ← torusTrigEval_sub]
  congr 1; ext k
  rw [Pi.sub_apply, hsub k, sub_eq_add_neg, FourierTransform.fourierInv_add,
    FourierTransform.fourierInv_neg, ← sub_eq_add_neg]

/-- **Exact subtraction linearity of the annular Oseen solver** across possibly distinct finite
mode sets `F₁`, `F₂`, provided `ψ₁` vanishes outside `F₁` and
`ψ₂` vanishes outside `F₂`. -/
theorem annularOseen_sub (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F₁ F₂ : Finset ℤ)
    {ψ₁ ψ₂ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)}
    (h₁ : IsAnnularSymbol ψ₁) (h₂ : IsAnnularSymbol ψ₂)
    (hz₁ : ∀ k ∉ F₁, ∀ j : Fin 3, ψ₁ k j = 0)
    (hz₂ : ∀ k ∉ F₂, ∀ j : Fin 3, ψ₂ k j = 0) :
    annularOseenForcing T (F₁ ∪ F₂) (fun k j ↦ ψ₁ k j - ψ₂ k j) =
        annularOseenForcing T F₁ ψ₁ - annularOseenForcing T F₂ ψ₂ ∧
      annularOseenU T lam s hs (F₁ ∪ F₂) (h₁.sub h₂) =
        annularOseenU T lam s hs F₁ h₁ - annularOseenU T lam s hs F₂ h₂ ∧
      annularOseenWt T lam s hs (F₁ ∪ F₂) (h₁.sub h₂) =
        annularOseenWt T lam s hs F₁ h₁ - annularOseenWt T lam s hs F₂ h₂ ∧
      annularOseenDp T (F₁ ∪ F₂) (h₁.sub h₂) =
        annularOseenDp T F₁ h₁ - annularOseenDp T F₂ h₂ ∧
      annularOseenDu T lam s hs (F₁ ∪ F₂) (h₁.sub h₂) =
        annularOseenDu T lam s hs F₁ h₁ - annularOseenDu T lam s hs F₂ h₂ ∧
      annularOseenD2u T lam s hs (F₁ ∪ F₂) (h₁.sub h₂) =
        annularOseenD2u T lam s hs F₁ h₁ - annularOseenD2u T lam s hs F₂ h₂ ∧
      annularOseenPRaw T (F₁ ∪ F₂) (h₁.sub h₂) =
        annularOseenPRaw T F₁ h₁ - annularOseenPRaw T F₂ h₂ ∧
      annularOseenPSubMean T (F₁ ∪ F₂) (h₁.sub h₂) =
        annularOseenPSubMean T F₁ h₁ - annularOseenPSubMean T F₂ h₂ := by
  have hforcing : annularOseenForcing T (F₁ ∪ F₂) (fun k j ↦ ψ₁ k j - ψ₂ k j) =
      annularOseenForcing T F₁ ψ₁ - annularOseenForcing T F₂ ψ₂ := by
    ext z j
    exact congrFun (torusTrigEval_fourierInv_sub_union T F₁ F₂ (fun k ↦ ψ₁ k j)
      (fun k ↦ ψ₂ k j) (fun k ↦ ψ₁ k j - ψ₂ k j) (fun k hk ↦ hz₁ k hk j)
      (fun k hk ↦ hz₂ k hk j) (fun _ ↦ rfl)) z
  have hu : annularOseenU T lam s hs (F₁ ∪ F₂) (h₁.sub h₂) =
      annularOseenU T lam s hs F₁ h₁ - annularOseenU T lam s hs F₂ h₂ := by
    ext z j
    exact congrFun (torusTrigEval_fourierInv_sub_union T F₁ F₂ _ _ _
      (fun k hk ↦ (annularOseen_hats_zero T lam s hs h₁ (hz₁ k hk)).2.2.2.1 j)
      (fun k hk ↦ (annularOseen_hats_zero T lam s hs h₂ (hz₂ k hk)).2.2.2.1 j)
      (fun k ↦ (annularOseen_hats_sub T lam s hs h₁ h₂ k).2.2.2.1 j)) z
  have hwt : annularOseenWt T lam s hs (F₁ ∪ F₂) (h₁.sub h₂) =
      annularOseenWt T lam s hs F₁ h₁ - annularOseenWt T lam s hs F₂ h₂ := by
    ext z j
    exact congrFun (torusTrigEval_fourierInv_sub_union T F₁ F₂ _ _ _
      (fun k hk ↦ (annularOseen_hats_zero T lam s hs h₁ (hz₁ k hk)).2.2.2.2.2.2 j)
      (fun k hk ↦ (annularOseen_hats_zero T lam s hs h₂ (hz₂ k hk)).2.2.2.2.2.2 j)
      (fun k ↦ (annularOseen_hats_sub T lam s hs h₁ h₂ k).2.2.2.2.2.2 j)) z
  have hdp : annularOseenDp T (F₁ ∪ F₂) (h₁.sub h₂) =
      annularOseenDp T F₁ h₁ - annularOseenDp T F₂ h₂ := by
    ext z j
    exact congrFun (torusTrigEval_fourierInv_sub_union T F₁ F₂ _ _ _
      (fun k hk ↦ (annularOseen_hats_zero T lam s hs h₁ (hz₁ k hk)).2.1 j)
      (fun k hk ↦ (annularOseen_hats_zero T lam s hs h₂ (hz₂ k hk)).2.1 j)
      (fun k ↦ (annularOseen_hats_sub T lam s hs h₁ h₂ k).2.1 j)) z
  have hdu : annularOseenDu T lam s hs (F₁ ∪ F₂) (h₁.sub h₂) =
      annularOseenDu T lam s hs F₁ h₁ - annularOseenDu T lam s hs F₂ h₂ := by
    ext z p
    exact congrFun (torusTrigEval_fourierInv_sub_union T F₁ F₂ _ _ _
      (fun k hk ↦ (annularOseen_hats_zero T lam s hs h₁ (hz₁ k hk)).2.2.2.2.1 p.1 p.2)
      (fun k hk ↦ (annularOseen_hats_zero T lam s hs h₂ (hz₂ k hk)).2.2.2.2.1 p.1 p.2)
      (fun k ↦ (annularOseen_hats_sub T lam s hs h₁ h₂ k).2.2.2.2.1 p.1 p.2)) z
  have hd2u : annularOseenD2u T lam s hs (F₁ ∪ F₂) (h₁.sub h₂) =
      annularOseenD2u T lam s hs F₁ h₁ - annularOseenD2u T lam s hs F₂ h₂ := by
    ext z p
    exact congrFun (torusTrigEval_fourierInv_sub_union T F₁ F₂ _ _ _
      (fun k hk ↦
        (annularOseen_hats_zero T lam s hs h₁ (hz₁ k hk)).2.2.2.2.2.1 p.1 p.2.1 p.2.2)
      (fun k hk ↦
        (annularOseen_hats_zero T lam s hs h₂ (hz₂ k hk)).2.2.2.2.2.1 p.1 p.2.1 p.2.2)
      (fun k ↦ (annularOseen_hats_sub T lam s hs h₁ h₂ k).2.2.2.2.2.1 p.1 p.2.1 p.2.2)) z
  have hpraw : annularOseenPRaw T (F₁ ∪ F₂) (h₁.sub h₂) =
      annularOseenPRaw T F₁ h₁ - annularOseenPRaw T F₂ h₂ :=
    torusTrigEval_fourierInv_sub_union T F₁ F₂ _ _ _
      (fun k hk ↦ (annularOseen_hats_zero T lam s hs h₁ (hz₁ k hk)).1)
      (fun k hk ↦ (annularOseen_hats_zero T lam s hs h₂ (hz₂ k hk)).1)
      (fun k ↦ (annularOseen_hats_sub T lam s hs h₁ h₂ k).1)
  have hpsub : annularOseenPSubMean T (F₁ ∪ F₂) (h₁.sub h₂) =
      annularOseenPSubMean T F₁ h₁ - annularOseenPSubMean T F₂ h₂ := by
    ext z
    change annularOseenPRaw T (F₁ ∪ F₂) (h₁.sub h₂) z -
        ⨍ y in Metric.ball (0 : Euclid3) 1,
          annularOseenPRaw T (F₁ ∪ F₂) (h₁.sub h₂) (z.1, y) =
      (annularOseenPRaw T F₁ h₁ z -
        ⨍ y in Metric.ball (0 : Euclid3) 1, annularOseenPRaw T F₁ h₁ (z.1, y)) -
      (annularOseenPRaw T F₂ h₂ z -
        ⨍ y in Metric.ball (0 : Euclid3) 1, annularOseenPRaw T F₂ h₂ (z.1, y))
    have hc1 : Continuous (fun y : Euclid3 ↦ annularOseenPRaw T F₁ h₁ (z.1, y)) :=
      (continuous_annularOseenPRaw T F₁ h₁).comp (continuous_const.prodMk continuous_id)
    have hint1 : IntegrableOn (fun y : Euclid3 ↦ annularOseenPRaw T F₁ h₁ (z.1, y))
        (Metric.ball (0 : Euclid3) 1) volume :=
      (hc1.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Euclid3) 1)).mono_set
        Metric.ball_subset_closedBall
    have hc2 : Continuous (fun y : Euclid3 ↦ annularOseenPRaw T F₂ h₂ (z.1, y)) :=
      (continuous_annularOseenPRaw T F₂ h₂).comp (continuous_const.prodMk continuous_id)
    have hint2 : IntegrableOn (fun y : Euclid3 ↦ annularOseenPRaw T F₂ h₂ (z.1, y))
        (Metric.ball (0 : Euclid3) 1) volume :=
      (hc2.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Euclid3) 1)).mono_set
        Metric.ball_subset_closedBall
    rw [hpraw]
    simp_rw [Pi.sub_apply]
    have havg : (⨍ y in Metric.ball (0 : Euclid3) 1,
          (annularOseenPRaw T F₁ h₁ (z.1, y) - annularOseenPRaw T F₂ h₂ (z.1, y))) =
        (⨍ y in Metric.ball (0 : Euclid3) 1, annularOseenPRaw T F₁ h₁ (z.1, y)) -
          (⨍ y in Metric.ball (0 : Euclid3) 1, annularOseenPRaw T F₂ h₂ (z.1, y)) := by
      rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_sub hint1 hint2, smul_sub]
    rw [havg]; ring
  exact ⟨hforcing, hu, hwt, hdp, hdu, hd2u, hpraw, hpsub⟩

end RealSpaceFieldsAndLinearity


end TauCeti.PDE
