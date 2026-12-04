module

public import PaperLib.Geometry.StrebelDessinModuli.LocalFlatChart

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Analytic.Inverse

/-!
# Local Structure of Strebel Critical Sets

Proves the local structure theorem for the critical set `K = (⋃ p, U p)ᶜ` of any Strebel witness
`W : StrebelWitness q P L` on a Hausdorff Riemann surface `X`:

* `upperHalfDisk`, `sectorCoord`, `criticalRay`: open half-disk, sector coordinate maps, and
  critical rays in a `k`-prong flat chart (`k = m + 2`).
* `localStructure_criticalSet`: in any flat chart of order `m` centered at `x ∈ K`, `K` coincides
  locally with the `m + 2` critical rays, and each open sector maps into a unique ring domain
  `W.U p_j` with `W.ψ p_j (e.symm (sectorCoord k j ζ)) = C_j * exp (i * (2π / L p_j) * ζ)` for a
  unimodular constant `C_j`.
* `localStructure_regularCritical`: specialization to regular critical points (`m = 0`, `k = 2`).
-/

@[expose] public noncomputable section

open Filter Function IsManifold Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

/-! ### 3. Sectors, Rays, and the Local Structure Theorem for Strebel Critical Sets -/

section LocalStructure

/-- Open upper half-disk `{ζ ∈ ℂ | ‖ζ‖ < R ∧ 0 < ζ.im}`. -/
def upperHalfDisk (R : ℝ) : Set ℂ := {ζ : ℂ | ‖ζ‖ < R ∧ 0 < ζ.im}

/-- Membership characterization for `upperHalfDisk`. -/
@[simp] theorem mem_upperHalfDisk_iff {R : ℝ} {ζ : ℂ} :
    ζ ∈ upperHalfDisk R ↔ ‖ζ‖ < R ∧ 0 < ζ.im := Iff.rfl

/-- `upperHalfDisk R` is open. -/
theorem isOpen_upperHalfDisk (R : ℝ) : IsOpen (upperHalfDisk R) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)

/-- `upperHalfDisk R` is convex. -/
theorem convex_upperHalfDisk (R : ℝ) : Convex ℝ (upperHalfDisk R) := by
  have h1 : Convex ℝ {ζ : ℂ | ‖ζ‖ < R} := by
    simpa [Metric.ball, dist_eq_norm] using convex_ball (0 : ℂ) R
  have h2 : Convex ℝ {ζ : ℂ | 0 < ζ.im} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]; exact hy
    · nlinarith
  exact h1.inter h2

/-- The `j`-th sector coordinate map `upperHalfDisk (r^(k/2)) → Metric.ball 0 r` for a
`k`-prong local flat chart. -/
def sectorCoord (k : ℕ) (j : Fin k) (ζ : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)) *
    Complex.exp (((2 : ℂ) / (k : ℂ)) * Complex.log ζ)

/-- Definitional formula for `sectorCoord`. -/
theorem sectorCoord_def (k : ℕ) (j : Fin k) (ζ : ℂ) :
    sectorCoord k j ζ =
      Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)) *
        Complex.exp (((2 : ℂ) / (k : ℂ)) * Complex.log ζ) := rfl

/-- The `j`-th outgoing critical ray `{t e^{2π i j / k} | 0 ≤ t < r}` in `Metric.ball 0 r`. -/
def criticalRay (r : ℝ) (k : ℕ) (j : Fin k) : Set ℂ :=
  {w : ℂ | ∃ t ∈ Set.Ico (0 : ℝ) r,
    w = (t : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ))}

/-- `0` lies on every `criticalRay r k j` when `0 < r`. -/
@[simp] theorem zero_mem_criticalRay {r : ℝ} (hr : 0 < r) (k : ℕ) (j : Fin k) :
    (0 : ℂ) ∈ criticalRay r k j :=
  ⟨0, ⟨le_refl 0, hr⟩, by simp⟩

/-- Every point of `upperHalfDisk R` lies in `Complex.slitPlane`. -/
theorem mem_slitPlane_of_mem_upperHalfDisk {R : ℝ} {ζ : ℂ} (hζ : ζ ∈ upperHalfDisk R) :
    ζ ∈ Complex.slitPlane :=
  Or.inr hζ.2.ne'

/-- Every point of `upperHalfDisk R` is nonzero. -/
theorem ne_zero_of_mem_upperHalfDisk {R : ℝ} {ζ : ℂ} (hζ : ζ ∈ upperHalfDisk R) : ζ ≠ 0 :=
  fun h ↦ by simpa [h] using hζ.2

/-- Norm of `sectorCoord k j ζ` equals `‖ζ‖ ^ (2 / k)` for `ζ ∈ upperHalfDisk R`. -/
theorem norm_sectorCoord {k : ℕ} (j : Fin k) {R : ℝ} {ζ : ℂ}
    (hζ : ζ ∈ upperHalfDisk R) :
    ‖sectorCoord k j ζ‖ = ‖ζ‖ ^ ((2 : ℝ) / (k : ℝ)) := by
  have hζ0 : ζ ≠ 0 := ne_zero_of_mem_upperHalfDisk hζ
  rw [sectorCoord, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp]
  have hre : (((2 : ℂ) / (k : ℂ)) * Complex.log ζ).re =
      ((2 : ℝ) / (k : ℝ)) * Real.log ‖ζ‖ := by
    have h2k : ((2 : ℂ) / (k : ℂ)) = (((2 : ℝ) / (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h2k, Complex.re_ofReal_mul, Complex.log_re]
  rw [hre, mul_comm, Real.rpow_def_of_pos (norm_pos_iff.mpr hζ0)]

/-- `sectorCoord k j` maps `upperHalfDisk (r^(k/2))` into `Metric.ball 0 r \ {0}`. -/
theorem sectorCoord_mem_ball_sdiff_zero {k : ℕ} (hk : k ≠ 0) (j : Fin k) {r : ℝ} (hr : 0 < r)
    {ζ : ℂ} (hζ : ζ ∈ upperHalfDisk (r ^ ((k : ℝ) / 2))) :
    sectorCoord k j ζ ∈ Metric.ball (0 : ℂ) r \ {0} := by
  have hζ0 : ζ ≠ 0 := ne_zero_of_mem_upperHalfDisk hζ
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_sectorCoord j hζ]
    have h1 : ‖ζ‖ ^ ((2 : ℝ) / (k : ℝ)) < (r ^ ((k : ℝ) / 2)) ^ ((2 : ℝ) / (k : ℝ)) :=
      Real.rpow_lt_rpow (norm_nonneg ζ) hζ.1 (by positivity)
    rwa [← Real.rpow_mul hr.le, show ((k : ℝ) / 2) * (2 / (k : ℝ)) = 1 by field_simp [hkpos.ne'],
      Real.rpow_one] at h1
  · intro h0
    have := norm_sectorCoord j hζ
    rw [h0, norm_zero] at this
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hζ0) _).ne this

/-- The `k`-th power of `sectorCoord k j ζ` equals `ζ ^ 2`. -/
theorem sectorCoord_pow_eq_sq {k : ℕ} (hk : k ≠ 0) (j : Fin k) {R : ℝ} {ζ : ℂ}
    (hζ : ζ ∈ upperHalfDisk R) :
    (sectorCoord k j ζ) ^ k = ζ ^ 2 := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hζ0 : ζ ≠ 0 := ne_zero_of_mem_upperHalfDisk hζ
  rw [sectorCoord, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h1 : (k : ℂ) * (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)) =
      (j : ℕ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hkC]
  have h2 : (k : ℂ) * (((2 : ℂ) / (k : ℂ)) * Complex.log ζ) = (2 : ℕ) * Complex.log ζ := by
    push_cast; field_simp [hkC]
  rw [h1, h2, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
    Complex.exp_nat_mul, Complex.exp_log hζ0]

/-- Complex derivative of `sectorCoord k j` on `upperHalfDisk R`. -/
theorem hasDerivAt_sectorCoord {k : ℕ} (j : Fin k) {R : ℝ} {ζ : ℂ}
    (hζ : ζ ∈ upperHalfDisk R) :
    HasDerivAt (sectorCoord k j) (((2 : ℂ) / (k : ℂ)) * sectorCoord k j ζ / ζ) ζ := by
  have hlog : HasDerivAt Complex.log ζ⁻¹ ζ :=
    Complex.hasDerivAt_log (mem_slitPlane_of_mem_upperHalfDisk hζ)
  have hmul : HasDerivAt (fun z ↦ ((2 : ℂ) / (k : ℂ)) * Complex.log z)
      (((2 : ℂ) / (k : ℂ)) * ζ⁻¹) ζ := hlog.const_mul ((2 : ℂ) / (k : ℂ))
  have hexp : HasDerivAt (sectorCoord k j)
      (Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)) *
        (Complex.exp (((2 : ℂ) / (k : ℂ)) * Complex.log ζ) * (((2 : ℂ) / (k : ℂ)) * ζ⁻¹))) ζ :=
    hmul.cexp.const_mul (Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)))
  refine hexp.congr_deriv ?_
  simp only [sectorCoord, div_eq_mul_inv]; ring

/-- `sectorCoord k j` is differentiable on `upperHalfDisk R`. -/
theorem differentiableOn_sectorCoord {k : ℕ} (j : Fin k) (R : ℝ) :
    DifferentiableOn ℂ (sectorCoord k j) (upperHalfDisk R) :=
  fun _ hζ ↦ (hasDerivAt_sectorCoord j hζ).differentiableAt.differentiableWithinAt

/-- Every point of `Metric.ball 0 r` lies either on one of the `k` critical rays or in the image
of `upperHalfDisk (r^(k/2))` under one of the `k` sector maps `sectorCoord k j`. -/
theorem mem_ball_iff_mem_criticalRay_or_sector {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 2 ≤ k)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r) :
    (∃ j : Fin k, w ∈ criticalRay r k j) ∨
      ∃ j : Fin k, ∃ ζ ∈ upperHalfDisk (r ^ ((k : ℝ) / 2)), sectorCoord k j ζ = w := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_ne : k ≠ 0 := by omega
  by_cases hw0 : w = 0
  · subst hw0
    exact Or.inl ⟨⟨0, by omega⟩, zero_mem_criticalRay hr k ⟨0, by omega⟩⟩
  · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hnorm_lt : ‖w‖ < r := mem_ball_zero_iff.mp hw
    -- Shift `w.arg ∈ (-π, π]` into `θ ∈ [0, 2π)` so `w = ‖w‖ * exp (i θ)`.
    let θ : ℝ := if 0 ≤ w.arg then w.arg else w.arg + 2 * Real.pi
    have hθ_nonneg : 0 ≤ θ := by
      simp only [θ]; split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg w]
    have hθ_lt : θ < 2 * Real.pi := by
      simp only [θ]; split_ifs with h
      · linarith [Complex.arg_le_pi w, Real.pi_pos]
      · linarith [not_le.mp h]
    have hw_polar : w = (‖w‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
      calc
        w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) :=
            (Complex.norm_mul_exp_arg_mul_I w).symm
        _ = (‖w‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
            congr 1
            rw [mul_comm Complex.I]
            dsimp only [θ]; split_ifs
            · rfl
            · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    -- Find index `j = ⌊k * θ / (2 π)⌋ < k`.
    let qθ : ℝ := (k : ℝ) * θ / (2 * Real.pi)
    have hqθ_nonneg : 0 ≤ qθ := by positivity
    have hqθ_lt : qθ < (k : ℝ) := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    let jNat : ℕ := Nat.floor qθ
    have hjNat_lt : jNat < k := (Nat.floor_lt hqθ_nonneg).mpr hqθ_lt
    let j : Fin k := ⟨jNat, hjNat_lt⟩
    have hj_le : 2 * Real.pi * (j : ℝ) / (k : ℝ) ≤ θ := by
      have hfl : (jNat : ℝ) ≤ qθ := Nat.floor_le hqθ_nonneg
      rw [div_le_iff₀ hkpos]
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have := (le_div_iff₀ h2pi).mp hfl
      dsimp only [j]; linarith
    have hj_lt : θ < 2 * Real.pi * ((j : ℝ) + 1) / (k : ℝ) := by
      have hfl : qθ < (jNat : ℝ) + 1 := Nat.lt_floor_add_one qθ
      rw [lt_div_iff₀ hkpos]
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have := (div_lt_iff₀ h2pi).mp hfl
      dsimp only [j]; linarith
    rcases eq_or_lt_of_le hj_le with heq | hlt
    · refine Or.inl ⟨j, ‖w‖, ⟨hnorm_pos.le, hnorm_lt⟩, ?_⟩
      exact hw_polar.trans (by rw [heq])
    · right
      let φ : ℝ := ((k : ℝ) / 2) * (θ - 2 * Real.pi * (j : ℝ) / (k : ℝ))
      have hφ_pos : 0 < φ := by
        dsimp only [φ]; nlinarith
      have hφ_lt : φ < Real.pi := by
        have hdiff : θ - 2 * Real.pi * (j : ℝ) / (k : ℝ) < 2 * Real.pi / (k : ℝ) := by
          have : 2 * Real.pi * ((j : ℝ) + 1) / (k : ℝ) - 2 * Real.pi * (j : ℝ) / (k : ℝ) =
              2 * Real.pi / (k : ℝ) := by ring
          linarith
        dsimp only [φ]
        calc
          (k : ℝ) / 2 * (θ - 2 * Real.pi * (j : ℝ) / (k : ℝ))
            < (k : ℝ) / 2 * (2 * Real.pi / (k : ℝ)) := by nlinarith
          _ = Real.pi := by field_simp [hkpos.ne']
      let ζ : ℂ := ((‖w‖ ^ ((k : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
      have hζ_norm : ‖ζ‖ = ‖w‖ ^ ((k : ℝ) / 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hζ_mem : ζ ∈ upperHalfDisk (r ^ ((k : ℝ) / 2)) := by
        refine ⟨?_, ?_⟩
        · rw [hζ_norm]
          exact Real.rpow_lt_rpow hnorm_pos.le hnorm_lt (by positivity)
        · simp only [ζ, mul_comm Complex.I, Complex.exp_mul_I, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add, Complex.add_im,
            Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.I_im, mul_one,
            Complex.sin_ofReal_im, Complex.I_re, mul_zero]
          exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt)
      refine ⟨j, ζ, hζ_mem, ?_⟩
      have hlog_ζ : Complex.log ζ =
          (((k : ℝ) / 2 * Real.log ‖w‖ : ℝ) : ℂ) + Complex.I * (φ : ℂ) := by
        have hζ_eq : ζ = Complex.exp ((((k : ℝ) / 2 * Real.log ‖w‖ : ℝ) : ℂ) +
            Complex.I * (φ : ℂ)) := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, mul_comm ((k : ℝ) / 2),
            ← Real.rpow_def_of_pos hnorm_pos]
        rw [hζ_eq, Complex.log_exp]
        · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul]
          linarith [Real.pi_pos]
        · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul]
          exact hφ_lt.le
      have hexp_eq : Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) +
          ((2 : ℂ) / (k : ℂ)) * ((((k : ℝ) / 2 * Real.log ‖w‖ : ℝ) : ℂ) +
            Complex.I * (φ : ℂ)) =
          ((Real.log ‖w‖ : ℝ) : ℂ) + Complex.I * (θ : ℂ) := by
        have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
        have hφC : (φ : ℂ) = ((k : ℂ) / 2) * ((θ : ℂ) - 2 * Real.pi * (j : ℂ) / (k : ℂ)) := by
          dsimp only [φ]; push_cast; ring
        rw [hφC]; push_cast; field_simp [hkC]; ring
      calc
        sectorCoord k j ζ
          = Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) +
              ((2 : ℂ) / (k : ℂ)) * ((((k : ℝ) / 2 * Real.log ‖w‖ : ℝ) : ℂ) +
                Complex.I * (φ : ℂ))) := by
            rw [sectorCoord, hlog_ζ, ← Complex.exp_add]
        _ = Complex.exp (((Real.log ‖w‖ : ℝ) : ℂ) + Complex.I * (θ : ℂ)) := by rw [hexp_eq]
        _ = (‖w‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
            rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hnorm_pos]
        _ = w := hw_polar.symm

/-- On any flat chart `e` of order `m` (`k = m + 2`), the pullback of `q` along
`e.symm ∘ sectorCoord k j` has constant coefficient `1` on `upperHalfDisk (r^(k/2))`. -/
theorem coeff_pullback_sectorMap_eq_one {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {q : QuadraticDifferential X} {r : ℝ} (hr : 0 < r) {m : ℕ}
    {e : OpenPartialHomeomorph X ℂ} (he_max : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (he_target : e.target = Metric.ball 0 r)
    (hcoeff : ∀ w ∈ Metric.ball (0 : ℂ) r,
      q.coeff e w = ((((m + 2 : ℕ) : ℂ) / 2) ^ 2) * w ^ m)
    (j : Fin (m + 2)) {ζ : ℂ} (hζ : ζ ∈ upperHalfDisk (r ^ (((m + 2 : ℕ) : ℝ) / 2))) :
    (q.pullback (e.symm ∘ sectorCoord (m + 2) j)).coeff (OpenPartialHomeomorph.refl ℂ) ζ = 1 := by
  let k : ℕ := m + 2
  have hk_ne : k ≠ 0 := by omega
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
  have hζ0 : ζ ≠ 0 := ne_zero_of_mem_upperHalfDisk hζ
  have hsc_ball := sectorCoord_mem_ball_sdiff_zero hk_ne j hr hζ
  have hsc_t : sectorCoord k j ζ ∈ e.target := he_target.symm ▸ hsc_ball.1
  have hmd1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (sectorCoord k j) ζ :=
    (hasDerivAt_sectorCoord j hζ).differentiableAt.mdifferentiableAt
  have hmd2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm (sectorCoord k j ζ) :=
    mdifferentiableAt_symm_of_mem_maximalAtlas he_max hsc_t
  have hpb := q.coeff_pullback (φ := e.symm ∘ sectorCoord k j) refl_mem_maximalAtlas_one he_max
    (mem_univ ζ) (e.map_target hsc_t) (hmd2.comp ζ hmd1)
  have hcomp_eq : ((e ∘ (e.symm ∘ sectorCoord k j)) ∘ (OpenPartialHomeomorph.refl ℂ).symm) =ᶠ[𝓝 ζ]
      sectorCoord k j := by
    have hopen := isOpen_upperHalfDisk (r ^ ((k : ℝ) / 2))
    filter_upwards [hopen.mem_nhds hζ] with u hu
    simp only [Function.comp_apply, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq]
    exact e.right_inv (he_target.symm ▸ (sectorCoord_mem_ball_sdiff_zero hk_ne j hr hu).1)
  simp only [OpenPartialHomeomorph.refl_apply, id_eq, Function.comp_apply, e.right_inv hsc_t] at hpb
  rw [hpb, hcoeff _ hsc_ball.1, hcomp_eq.deriv_eq, (hasDerivAt_sectorCoord j hζ).deriv]
  have hpow : (sectorCoord k j ζ) ^ m * (sectorCoord k j ζ) ^ 2 = (sectorCoord k j ζ) ^ k := by
    rw [← pow_add]
  calc
    ((k : ℂ) / 2) ^ 2 * sectorCoord k j ζ ^ m * ((2 / (k : ℂ)) * sectorCoord k j ζ / ζ) ^ 2
      = (((k : ℂ) / 2) * (2 / (k : ℂ))) ^ 2 *
          ((sectorCoord k j ζ) ^ m * (sectorCoord k j ζ) ^ 2) / ζ ^ 2 := by ring
    _ = 1 ^ 2 * (sectorCoord k j ζ) ^ k / ζ ^ 2 := by
        rw [hpow]; congr 2; field_simp [hkC]
    _ = 1 := by
        rw [one_pow, one_mul, sectorCoord_pow_eq_sq hk_ne j hζ, div_self (pow_ne_zero 2 hζ0)]

/-- Connectedness bootstrapping: a nonempty subset `A ⊆ S` of a preconnected set `S` that is both
relatively open and relatively closed in `S` contains all of `S`. -/
theorem subset_of_isPreconnected_clopen {α : Type*} [TopologicalSpace α] {S A : Set α}
    (hS : IsPreconnected S) (hAS : A ⊆ S) {a₀ : α} (ha₀ : a₀ ∈ A)
    (hopen : ∀ a ∈ A, ∃ U : Set α, IsOpen U ∧ a ∈ U ∧ S ∩ U ⊆ A)
    (hclosed : ∀ x ∈ S, x ∈ closure A → x ∈ A) : S ⊆ A := by
  let Uo : Set α := ⋃ a ∈ A, ⋃ U : {U : Set α // IsOpen U ∧ a ∈ U ∧ S ∩ U ⊆ A}, U.1
  have hUo_open : IsOpen Uo :=
    isOpen_biUnion fun _ _ ↦ isOpen_iUnion fun U ↦ U.2.1
  have hA_eq : A = S ∩ Uo := by
    ext x
    simp only [Uo, mem_inter_iff, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨U, hUopen, hxU, hSU⟩ := hopen x hx
      exact ⟨hAS hx, x, hx, ⟨U, hUopen, hxU, hSU⟩, hxU⟩
    · rintro ⟨hxS, a, -, U, hxU⟩
      exact U.2.2.2 ⟨hxS, hxU⟩
  let Uc : Set α := (closure A)ᶜ
  have hUc_open : IsOpen Uc := isClosed_closure.isOpen_compl
  have hSsub : S ⊆ Uo ∪ Uc := fun x hx ↦ by
    by_cases h : x ∈ A
    · exact Or.inl (hA_eq ▸ h).2
    · exact Or.inr fun hcl ↦ h (hclosed x hx hcl)
  by_contra hnot
  obtain ⟨x, hxS, hxA⟩ := Set.not_subset.mp hnot
  have hxUc : x ∈ Uc := fun hcl ↦ hxA (hclosed x hxS hcl)
  obtain ⟨y, hyS, hyUo, hyUc⟩ := hS Uo Uc hUo_open hUc_open hSsub
    ⟨a₀, hAS ha₀, (hA_eq ▸ ha₀).2⟩ ⟨x, hxS, hxUc⟩
  exact hyUc (subset_closure (hA_eq ▸ ⟨hyS, hyUo⟩))

/-- Helper: on a convex open subset `B` where `g` is holomorphic and nonzero with
`(g' / g)² = (i α)²`, `g' / g` is constant and `g z = g z₀ * exp (ε i α (z - z₀))`. -/
private theorem eq_mul_exp_of_deriv_div_sq_eq_on_ball {B : Set ℂ} {g : ℂ → ℂ} {α ε : ℝ}
    (hB_open : IsOpen B) (hB_conv : Convex ℝ B) (hg : DifferentiableOn ℂ g B)
    (hg_ne : ∀ z ∈ B, g z ≠ 0)
    (hsq : ∀ z ∈ B, (deriv g z / g z) ^ 2 = (Complex.I * (α : ℂ)) ^ 2)
    {z₀ : ℂ} (hz₀ : z₀ ∈ B) (hsign : deriv g z₀ / g z₀ = (ε : ℂ) * (Complex.I * (α : ℂ)))
    (hε : ε = 1 ∨ ε = -1) :
    (∀ z ∈ B, deriv g z / g z = (ε : ℂ) * (Complex.I * (α : ℂ))) ∧
    (∀ z ∈ B, g z = g z₀ * Complex.exp ((ε : ℂ) * (Complex.I * (α : ℂ)) * (z - z₀))) := by
  have hd_cont : ContinuousOn (fun z ↦ deriv g z / g z) B :=
    (hg.deriv hB_open).continuousOn.div hg.continuousOn hg_ne
  let c₀ : ℂ := (ε : ℂ) * (Complex.I * (α : ℂ))
  have hconst_d : ∀ z ∈ B, deriv g z / g z = c₀ := by
    let S : Set ℂ := {z ∈ B | deriv g z / g z = c₀}
    have hopen : IsOpen S := by
      by_cases hα : α = 0
      · convert hB_open using 1
        ext z; simp only [S, mem_ofPred_eq, and_iff_left_iff_imp, c₀, hα, Complex.ofReal_zero,
          mul_zero]
        intro hz; simpa [hα] using hsq z hz
      · have hne : c₀ ≠ -c₀ := by
          intro h
          have hc0 : c₀ = 0 := by
            have h2 : (2 : ℂ) * c₀ = 0 := by linear_combination h
            exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
          rcases hε with rfl | rfl <;>
            simp [c₀, Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hα] at hc0
        convert hd_cont.isOpen_inter_preimage hB_open
            (Metric.isOpen_ball (x := c₀) (ε := ‖c₀ - (-c₀)‖)) using 1
        ext z
        simp only [S, mem_ofPred_eq, mem_inter_iff, mem_preimage, Metric.mem_ball, dist_eq_norm,
          and_congr_right_iff]
        intro hz
        refine ⟨fun h ↦ by
            rw [h, sub_self, norm_zero]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hne),
          fun h ↦ ?_⟩
        have hcases := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq z hz)
        rcases hε with rfl | rfl
        · rcases hcases with h1 | h2
          · simpa [c₀] using h1
          · exfalso; rw [h2] at h
            have : -(Complex.I * (α : ℂ)) = -c₀ := by simp [c₀]
            rw [this, norm_sub_rev] at h; exact lt_irrefl _ h
        · rcases hcases with h1 | h2
          · exfalso; rw [h1] at h
            have : Complex.I * (α : ℂ) = -c₀ := by simp [c₀]
            rw [this, norm_sub_rev] at h; exact lt_irrefl _ h
          · simpa [c₀] using h2
    have hsub := subset_of_isPreconnected_clopen (S := B) (A := S) hB_conv.isPreconnected
      (fun _ h ↦ h.1) ⟨hz₀, hsign⟩
      (fun a ha ↦ ⟨S, hopen, ha, fun _ h ↦ h.2⟩)
      (fun x hxB hxcl ↦ by
        refine ⟨hxB, ?_⟩
        have hlim : Tendsto (fun z ↦ deriv g z / g z) (𝓝[S] x) (𝓝 (deriv g x / g x)) :=
          (hd_cont.continuousAt (hB_open.mem_nhds hxB)).tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto (fun z ↦ deriv g z / g z) (𝓝[S] x) (𝓝 c₀) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hz ↦ hz.2.symm)
        have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxcl
        exact tendsto_nhds_unique hlim hlim2)
    exact fun z hz ↦ (hsub hz).2
  refine ⟨hconst_d, fun z hz ↦ ?_⟩
  let h : ℂ → ℂ := fun u ↦ g u * Complex.exp (-c₀ * (u - z₀))
  have hh_deriv : ∀ u ∈ B, deriv h u = 0 := fun u hu ↦ by
    have hgu := (hg u hu).differentiableAt (hB_open.mem_nhds hu)
    have h1 : HasDerivAt (fun x ↦ Complex.exp (-c₀ * (x - z₀)))
        (Complex.exp (-c₀ * (u - z₀)) * (-c₀)) u := by
      have hlin : HasDerivAt (fun x ↦ -c₀ * (x - z₀)) (-c₀) u := by
        simpa using ((hasDerivAt_id u).sub_const z₀).const_mul (-c₀)
      simpa [mul_comm] using hlin.cexp
    have hhd : HasDerivAt h
        (deriv g u * Complex.exp (-c₀ * (u - z₀)) +
          g u * (Complex.exp (-c₀ * (u - z₀)) * -c₀)) u :=
      hgu.hasDerivAt.fun_mul h1
    rw [hhd.deriv, (div_eq_iff (hg_ne u hu)).mp (hconst_d u hu)]; ring
  have hh_diff : DifferentiableOn ℂ h B := fun u hu ↦
    (((hg u hu).differentiableAt (hB_open.mem_nhds hu)).fun_mul
      ((((differentiableAt_id.sub_const z₀).const_mul (-c₀)).cexp))).differentiableWithinAt
  have hh_const : h z = h z₀ :=
    hB_open.is_const_of_deriv_eq_zero hB_conv.isPreconnected hh_diff
      (fun u hu ↦ hh_deriv u hu) hz hz₀
  have hh0 : h z₀ = g z₀ := by simp [h]
  rw [hh0] at hh_const
  calc
    g z = h z * Complex.exp (c₀ * (z - z₀)) := by
      simp only [h, mul_assoc, ← Complex.exp_add]
      rw [show -c₀ * (z - z₀) + c₀ * (z - z₀) = 0 by ring, Complex.exp_zero, mul_one]
    _ = g z₀ * Complex.exp (c₀ * (z - z₀)) := by rw [hh_const]

/-- Analytic continuation along a preconnected subset `T ⊆ D` where `‖C * exp (ε i α ζ)‖ < 1`. -/
private theorem sector_continue_on_preconnected {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (W : StrebelWitness q P L) (p : P) {D T : Set ℂ} {F : ℂ → X} {α ε : ℝ} {C ζ₀ : ℂ}
    (hD_open : IsOpen D) (hF_cont : ContinuousOn F D)
    (hT_sub : T ⊆ D) (hT_conn : IsPreconnected T) (hζ₀_T : ζ₀ ∈ T)
    (hε : ε = 1 ∨ ε = -1)
    (hg_props : ∀ ζ ∈ D ∩ F ⁻¹' W.U p,
      DifferentiableAt ℂ (W.ψ p ∘ F) ζ ∧ (W.ψ p ∘ F) ζ ≠ 0 ∧
      (deriv (W.ψ p ∘ F) ζ / (W.ψ p ∘ F) ζ) ^ 2 = (Complex.I * (α : ℂ)) ^ 2)
    (hnorm : ∀ ζ ∈ T, ‖C * Complex.exp ((ε : ℂ) * (Complex.I * (α : ℂ)) * ζ)‖ < 1)
    (hζ₀_U : F ζ₀ ∈ W.U p)
    (hζ₀_val : W.ψ p (F ζ₀) = C * Complex.exp ((ε : ℂ) * (Complex.I * (α : ℂ)) * ζ₀))
    (hζ₀_sign : deriv (W.ψ p ∘ F) ζ₀ / (W.ψ p ∘ F) ζ₀ = (ε : ℂ) * (Complex.I * (α : ℂ))) :
    ∀ ζ ∈ T, F ζ ∈ W.U p ∧
      W.ψ p (F ζ) = C * Complex.exp ((ε : ℂ) * (Complex.I * (α : ℂ)) * ζ) := by
  let g := W.ψ p ∘ F
  let c₀ : ℂ := (ε : ℂ) * (Complex.I * (α : ℂ))
  let σ : ℂ → X := fun ζ ↦ W.φ p (C * Complex.exp (c₀ * ζ))
  let V : Set ℂ := D ∩ F ⁻¹' W.U p
  have hV_open : IsOpen V := hF_cont.isOpen_inter_preimage hD_open (W.isOpen_U p)
  have hσ_cont : ∀ ζ ∈ T, ContinuousAt σ ζ := fun ζ hζ ↦ by
    have h1 : Continuous (fun z : ℂ ↦ C * Complex.exp (c₀ * z)) :=
      continuous_const.mul (continuous_const.mul continuous_id).cexp
    exact ContinuousAt.comp (g := W.φ p) (f := fun z : ℂ ↦ C * Complex.exp (c₀ * z))
      ((W.continuousOn_φ p).continuousAt
        (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hnorm ζ hζ))))
      h1.continuousAt
  let A : Set ℂ := {ζ ∈ T | F ζ = σ ζ ∧ deriv g ζ / g ζ = c₀}
  have hζ₀_A : ζ₀ ∈ A := by
    refine ⟨hζ₀_T, ?_, hζ₀_sign⟩
    have := congrArg (W.φ p) hζ₀_val
    simpa only [σ, c₀, W.rightInvOn p hζ₀_U] using this
  have hA_sub : T ⊆ A := subset_of_isPreconnected_clopen (S := T) (A := A) hT_conn
    (fun _ h ↦ h.1) hζ₀_A
    (fun ζ hζA ↦ by
      have hζV : ζ ∈ V := ⟨hT_sub hζA.1, by
        change F ζ ∈ W.U p
        rw [hζA.2.1]; exact W.mapsTo_φ p (mem_ball_zero_iff.mpr (hnorm ζ hζA.1))⟩
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open ζ hζV
      refine ⟨Metric.ball ζ δ, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos, fun u hu ↦ ?_⟩
      have hball := eq_mul_exp_of_deriv_div_sq_eq_on_ball (α := α) (ε := ε)
        Metric.isOpen_ball (convex_ball ζ δ)
        (fun z hz ↦ (hg_props z (hδ_sub hz)).1.differentiableWithinAt)
        (fun z hz ↦ (hg_props z (hδ_sub hz)).2.1)
        (fun z hz ↦ (hg_props z (hδ_sub hz)).2.2)
        (Metric.mem_ball_self hδ_pos) hζA.2.2 hε
      have hgζ : g ζ = C * Complex.exp (c₀ * ζ) := by
        simp only [g, Function.comp_apply, hζA.2.1, σ]
        exact W.leftInvOn p (mem_ball_zero_iff.mpr (hnorm ζ hζA.1))
      have hgu : g u = C * Complex.exp (c₀ * u) := by
        have hgu' := hball.2 u hu.2
        change g u = g ζ * Complex.exp (c₀ * (u - ζ)) at hgu'
        rw [hgu', hgζ, mul_assoc, ← Complex.exp_add]
        congr 2; ring
      have hFuU : F u ∈ W.U p := (hδ_sub hu.2).2
      refine ⟨hu.1, ?_, hball.1 u hu.2⟩
      rw [← W.rightInvOn p hFuU]
      simpa only [σ, g, Function.comp_apply] using congrArg (W.φ p) hgu)
    (fun ζ hζT hζcl ↦ by
      have hEq : F ζ = σ ζ := by
        have hlim1 : Tendsto F (𝓝[A] ζ) (𝓝 (F ζ)) :=
          (hF_cont.continuousAt
            (hD_open.mem_nhds (hT_sub hζT))).tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto F (𝓝[A] ζ) (𝓝 (σ ζ)) :=
          ((hσ_cont ζ hζT).tendsto.mono_left nhdsWithin_le_nhds).congr'
            (eventually_nhdsWithin_of_forall fun u hu ↦ hu.2.1.symm)
        have : (𝓝[A] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hζcl
        exact tendsto_nhds_unique hlim1 hlim2
      have hζV : ζ ∈ V := ⟨hT_sub hζT, by
        change F ζ ∈ W.U p
        rw [hEq]; exact W.mapsTo_φ p (mem_ball_zero_iff.mpr (hnorm ζ hζT))⟩
      have hg_diffV : DifferentiableOn ℂ g V :=
        fun z hz ↦ (hg_props z hz).1.differentiableWithinAt
      have hd_cont : ContinuousOn (fun z ↦ deriv g z / g z) V :=
        (hg_diffV.deriv hV_open).continuousOn.div hg_diffV.continuousOn
          (fun z hz ↦ (hg_props z hz).2.1)
      have hd_eq : deriv g ζ / g ζ = c₀ := by
        have hlim1 : Tendsto (fun z ↦ deriv g z / g z) (𝓝[A] ζ) (𝓝 (deriv g ζ / g ζ)) :=
          (hd_cont.continuousAt (hV_open.mem_nhds hζV)).tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto (fun z ↦ deriv g z / g z) (𝓝[A] ζ) (𝓝 c₀) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ hu.2.2.symm)
        have : (𝓝[A] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hζcl
        exact tendsto_nhds_unique hlim1 hlim2
      exact ⟨hζT, hEq, hd_eq⟩)
  intro ζ hζ
  have hζA := hA_sub hζ
  refine ⟨by rw [hζA.2.1]; exact W.mapsTo_φ p (mem_ball_zero_iff.mpr (hnorm ζ hζ)), ?_⟩
  rw [hζA.2.1]
  exact W.leftInvOn p (mem_ball_zero_iff.mpr (hnorm ζ hζ))

/-- **Local Structure Theorem for Strebel critical sets.** In any local flat chart `e` of order `m`
(`k = m + 2`) centered at `x ∈ W.criticalSet` avoiding the poles `P`, every open sector
`sectorCoord k j '' upperHalfDisk (r^(k/2))` maps into a unique ring domain `W.U p_j` with
`W.ψ p_j (e.symm (sectorCoord k j ζ)) = C_j * exp (i * (2π / L p_j) * ζ)` (`‖C_j‖ = 1`), and
`e.source ∩ W.criticalSet` is precisely the image of the `k` critical rays. -/
theorem localStructure_criticalSet {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (W : StrebelWitness q P L)
    {x : X} (hx : x ∈ W.criticalSet) {r : ℝ} (hr : 0 < r) {m : ℕ}
    {e : OpenPartialHomeomorph X ℂ} (he_max : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hx_e : x ∈ e.source) (hex : e x = 0)
    (he_target : e.target = Metric.ball 0 r) (he_poles : e.source ⊆ (P : Set X)ᶜ)
    (hcoeff : ∀ w ∈ Metric.ball (0 : ℂ) r,
      q.coeff e w = ((((m + 2 : ℕ) : ℂ) / 2) ^ 2) * w ^ m) :
    (∀ j : Fin (m + 2), ∃ (p : P) (C : ℂ), ‖C‖ = 1 ∧
      ∀ ζ ∈ upperHalfDisk (r ^ (((m + 2 : ℕ) : ℝ) / 2)),
        e.symm (sectorCoord (m + 2) j ζ) ∈ W.U p ∧
        W.ψ p (e.symm (sectorCoord (m + 2) j ζ)) =
          C * Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * ζ)) ∧
    e.source ∩ W.criticalSet =
      e.symm '' (⋃ j : Fin (m + 2), criticalRay r (m + 2) j) := by
  set k : ℕ := m + 2
  have hk2 : 2 ≤ k := by omega
  have hk_ne : k ≠ 0 := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  set R : ℝ := r ^ ((k : ℝ) / 2)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hr _
  have he0 : e.symm 0 = x := by rw [← hex, e.left_inv hx_e]
  have hsec : ∀ j : Fin k, ∃ (p : P) (C : ℂ), ‖C‖ = 1 ∧
      ∀ ζ ∈ upperHalfDisk R,
        e.symm (sectorCoord k j ζ) ∈ W.U p ∧
        W.ψ p (e.symm (sectorCoord k j ζ)) =
          C * Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * ζ) := by
    intro j
    let F : ℂ → X := e.symm ∘ sectorCoord k j
    have hF_mdiff : ∀ ζ ∈ upperHalfDisk R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F ζ := fun ζ hζ ↦
      (mdifferentiableAt_symm_of_mem_maximalAtlas he_max
        (he_target.symm ▸ (sectorCoord_mem_ball_sdiff_zero hk_ne j hr hζ).1)).comp ζ
        (hasDerivAt_sectorCoord j hζ).differentiableAt.mdifferentiableAt
    have hF_cont : ContinuousOn F (upperHalfDisk R) :=
      fun ζ hζ ↦ (hF_mdiff ζ hζ).continuousAt.continuousWithinAt
    have hVp_open : ∀ p : P, IsOpen (upperHalfDisk R ∩ F ⁻¹' W.U p) := fun p ↦
      hF_cont.isOpen_inter_preimage (isOpen_upperHalfDisk R) (W.isOpen_U p)
    have hg_props : ∀ (p : P) (ζ : ℂ), ζ ∈ upperHalfDisk R ∩ F ⁻¹' W.U p →
        DifferentiableAt ℂ (W.ψ p ∘ F) ζ ∧ (W.ψ p ∘ F) ζ ≠ 0 ∧
        (deriv (W.ψ p ∘ F) ζ / (W.ψ p ∘ F) ζ) ^ 2 =
          (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ)) ^ 2 := by
      intro p ζ hζ
      have hLp : 0 < L p.1 := (hq.isStrebelRingPole p.2).1
      have hLpC : (L p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLp.ne'
      have hg_diff : DifferentiableAt ℂ (W.ψ p ∘ F) ζ :=
        mdifferentiableAt_iff_differentiableAt.mp
          (((W.mdiff_ψ p _ hζ.2).mdifferentiableAt ((W.isOpen_U p).mem_nhds hζ.2)).comp ζ
            (hF_mdiff ζ hζ.1))
      have hg_ne : W.ψ p (F ζ) ≠ 0 := by
        intro h0
        have hFp : F ζ = p.1 := (W.ψ_eq_zero_iff hζ.2).mp h0
        have hFsrc : F ζ ∈ e.source :=
          e.map_target (he_target.symm ▸ (sectorCoord_mem_ball_sdiff_zero hk_ne j hr hζ.1).1)
        exact he_poles hFsrc (hFp ▸ p.2)
      refine ⟨hg_diff, hg_ne, ?_⟩
      have hgz_ball : W.ψ p (F ζ) ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
        ⟨W.mapsTo_ψ p hζ.2, hg_ne⟩
      have hpb1 := coeff_pullback_sectorMap_eq_one hr he_max he_target hcoeff j hζ.1
      have hF_eq : F =ᶠ[𝓝 ζ] W.φ p ∘ (W.ψ p ∘ F) := by
        filter_upwards [(hVp_open p).mem_nhds hζ] with u hu
        exact (W.rightInvOn p hu.2).symm
      have hmd_φ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (W.φ p) (W.ψ p (F ζ)) :=
        (W.mdiff_φ p _ hgz_ball.1).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hgz_ball.1)
      have hcoeff_comp : (q.pullback F).coeff (OpenPartialHomeomorph.refl ℂ) ζ =
          (q.pullback (W.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) (W.ψ p (F ζ)) *
            (deriv (W.ψ p ∘ F) ζ) ^ 2 := by
        have h0 : (OpenPartialHomeomorph.refl ℂ).symm ζ = ζ := rfl
        have h1 : (q.pullback F).coeff (OpenPartialHomeomorph.refl ℂ) ζ =
            (q.pullback (W.φ p ∘ (W.ψ p ∘ F))).coeff (OpenPartialHomeomorph.refl ℂ) ζ := by
          simp only [QuadraticDifferential.coeff_def]
          rw [h0, q.pullback_congr_apply hF_eq]
        rw [h1]
        have hcomp := q.pullback_comp_apply hg_diff.mdifferentiableAt hmd_φ
        have hpb2 := (q.pullback (W.φ p)).coeff_pullback
          refl_mem_maximalAtlas_one refl_mem_maximalAtlas_one
          (mem_univ ζ) (mem_univ (W.ψ p (F ζ))) hg_diff.mdifferentiableAt
        have h2 : (q.pullback (W.φ p ∘ (W.ψ p ∘ F))).coeff (OpenPartialHomeomorph.refl ℂ) ζ =
            ((q.pullback (W.φ p)).pullback (W.ψ p ∘ F)).coeff (OpenPartialHomeomorph.refl ℂ) ζ := by
          simp only [QuadraticDifferential.coeff_def]
          rw [h0, hcomp]
        rw [h2]
        simpa only [OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
          id_eq, Function.comp_id, Function.id_comp, Function.comp_apply] using hpb2
      rw [hpb1, W.coeff_pullback_φ p _ hgz_ball] at hcoeff_comp
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      dsimp only [Function.comp_apply]
      push_cast
      have h1' : -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) / (W.ψ p (F ζ)) ^ 2 *
          deriv (W.ψ p ∘ F) ζ ^ 2 = 1 := hcoeff_comp.symm
      field_simp [hg_ne, hLpC, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] at h1' ⊢
      linear_combination -h1' - (4 * (Real.pi : ℂ) ^ 2 * (W.ψ p (F ζ)) ^ 2) * hI2
    -- Helper: `F (t * ζ₀) → x` as `t → 0⁺` for any `ζ₀ ∈ upperHalfDisk R`.
    have htend_ray : ∀ ζ₀ ∈ upperHalfDisk R,
        Tendsto (fun t : ℝ ↦ F ((t : ℂ) * ζ₀)) (𝓝[>] (0 : ℝ)) (𝓝 x) := fun ζ₀ hζ₀ ↦ by
      have hsc_zero : Tendsto (fun t : ℝ ↦ sectorCoord k j ((t : ℂ) * ζ₀))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hnorm_pos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr (ne_zero_of_mem_upperHalfDisk hζ₀)
        let δ : ℝ := min 1 ((ε / 2) ^ ((k : ℝ) / 2) / ‖ζ₀‖)
        have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (Real.rpow_pos_of_pos (half_pos hε) _)
          hnorm_pos)
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
        have ht_mem : (t : ℂ) * ζ₀ ∈ upperHalfDisk R := by
          refine ⟨?_, ?_⟩
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
            exact lt_of_le_of_lt
              (mul_le_of_le_one_left (norm_nonneg _) (ht.2.le.trans (min_le_left _ _))) hζ₀.1
          · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            exact mul_pos ht.1 hζ₀.2
        rw [dist_zero_right, norm_sectorCoord j ht_mem, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le]
        have hprod_lt : t * ‖ζ₀‖ < (ε / 2) ^ ((k : ℝ) / 2) := by
          have ht2 : t < (ε / 2) ^ ((k : ℝ) / 2) / ‖ζ₀‖ := lt_of_lt_of_le ht.2 (min_le_right _ _)
          exact (lt_div_iff₀ hnorm_pos).mp ht2
        have hrp : (t * ‖ζ₀‖) ^ ((2 : ℝ) / (k : ℝ)) <
            ((ε / 2) ^ ((k : ℝ) / 2)) ^ ((2 : ℝ) / (k : ℝ)) :=
          Real.rpow_lt_rpow (mul_nonneg ht.1.le (norm_nonneg _)) hprod_lt (by positivity)
        rw [← Real.rpow_mul (half_pos hε).le,
          show ((k : ℝ) / 2) * (2 / (k : ℝ)) = 1 by field_simp [hkpos.ne'], Real.rpow_one] at hrp
        linarith
      have hcont0 : ContinuousAt e.symm 0 :=
        e.continuousAt_symm (he_target.symm ▸ Metric.mem_ball_self hr)
      rw [← he0]
      exact hcont0.tendsto.comp hsc_zero
    -- Continuation on upper slices: for any `ζ₀ ∈ V p`, sign is `+1` and formula holds on
    -- `{ζ ∈ upperHalfDisk R | ζ₀.im ≤ ζ.im}`.
    have hslice : ∀ (p : P) (ζ₀ : ℂ), ζ₀ ∈ upperHalfDisk R ∩ F ⁻¹' W.U p →
        ∀ ζ ∈ upperHalfDisk R, ζ₀.im ≤ ζ.im →
          F ζ ∈ W.U p ∧
          W.ψ p (F ζ) =
            (W.ψ p (F ζ₀) * Complex.exp (-Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * ζ₀)) *
              Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * ζ) := by
      intro p ζ₀ hζ₀
      have hLp : 0 < L p.1 := (hq.isStrebelRingPole p.2).1
      set α : ℝ := 2 * Real.pi / L p.1
      have hα_pos : 0 < α := div_pos (by positivity) hLp
      have hgp0 := hg_props p ζ₀ hζ₀
      -- Rule out sign `-1`.
      have hsign_pos : deriv (W.ψ p ∘ F) ζ₀ / (W.ψ p ∘ F) ζ₀ = Complex.I * (α : ℂ) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hgp0.2.2 with hpos | hneg
        · exact hpos
        · exfalso
          let C_neg : ℂ := W.ψ p (F ζ₀) * Complex.exp (Complex.I * (α : ℂ) * ζ₀)
          let T_ray : Set ℂ := (fun t : ℝ ↦ (t : ℂ) * ζ₀) '' Set.Ioc 0 1
          have hT_sub : T_ray ⊆ upperHalfDisk R := by
            rintro _ ⟨t, ht, rfl⟩
            refine ⟨?_, ?_⟩
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
              exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hζ₀.1.1
            · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
              exact mul_pos ht.1 hζ₀.1.2
          have hT_conn : IsPreconnected T_ray :=
            (isPreconnected_Ioc (a := (0 : ℝ)) (b := 1)).image _
              (Complex.continuous_ofReal.mul continuous_const).continuousOn
          have hnorm_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
              ‖C_neg * Complex.exp ((-1 : ℝ) * (Complex.I * (α : ℂ)) * ((t : ℂ) * ζ₀))‖ < 1 := by
            intro t ht
            have hnorm_g0 : ‖W.ψ p (F ζ₀)‖ < 1 := mem_ball_zero_iff.mp (W.mapsTo_ψ p hζ₀.2)
            have hprod : C_neg * Complex.exp ((-1 : ℝ) * (Complex.I * (α : ℂ)) * ((t : ℂ) * ζ₀)) =
                W.ψ p (F ζ₀) * Complex.exp (Complex.I * (α : ℂ) * ((1 - t : ℝ) : ℂ) * ζ₀) := by
              simp only [C_neg, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
            rw [hprod, norm_mul, Complex.norm_exp]
            have hre : (Complex.I * (α : ℂ) * ((1 - t : ℝ) : ℂ) * ζ₀).re =
                -(α * (1 - t) * ζ₀.im) := by
              simp [Complex.mul_re, Complex.mul_im]
            rw [hre]
            have hnn : 0 ≤ α * (1 - t) * ζ₀.im :=
              mul_nonneg (mul_nonneg hα_pos.le (sub_nonneg.mpr ht.2)) hζ₀.1.2.le
            have hexp_le : Real.exp (-(α * (1 - t) * ζ₀.im)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn)
            exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hexp_le) hnorm_g0
          have hval0_neg : W.ψ p (F ζ₀) =
              C_neg * Complex.exp (((-1 : ℝ) : ℂ) * (Complex.I * (α : ℂ)) * ζ₀) := by
            simp only [C_neg, mul_assoc, ← Complex.exp_add]
            have hzero : Complex.I * ((α : ℂ) * ζ₀) +
                ((-1 : ℝ) : ℂ) * (Complex.I * ((α : ℂ) * ζ₀)) = 0 := by
              push_cast; ring
            rw [hzero, Complex.exp_zero, mul_one]
          have hcont_ray := sector_continue_on_preconnected W p (T := T_ray)
            (isOpen_upperHalfDisk R) hF_cont
            hT_sub hT_conn ⟨1, ⟨zero_lt_one, le_refl 1⟩, by simp⟩ (Or.inr rfl) (hg_props p)
            (by rintro _ ⟨t, ht, rfl⟩; exact hnorm_neg t ⟨ht.1.le, ht.2⟩) hζ₀.2
            hval0_neg (by simpa [α] using hneg)
          -- Let `t → 0⁺`: `F (t * ζ₀) = W.φ p (C_neg * exp (-i α t ζ₀)) → W.φ p C_neg ∈ W.U p`.
          have hC_ball : C_neg ∈ Metric.ball (0 : ℂ) 1 := by
            simpa [mem_ball_zero_iff] using hnorm_neg 0 ⟨le_refl 0, zero_le_one⟩
          have hlim_phi : Tendsto (fun t : ℝ ↦ F ((t : ℂ) * ζ₀)) (𝓝[>] (0 : ℝ))
              (𝓝 (W.φ p C_neg)) := by
            have h1 : ContinuousAt (fun t : ℝ ↦ W.φ p (C_neg *
                Complex.exp ((-1 : ℝ) * (Complex.I * (α : ℂ)) * ((t : ℂ) * ζ₀)))) 0 := by
              have harg : Continuous (fun t : ℝ ↦ C_neg *
                  Complex.exp ((-1 : ℝ) * (Complex.I * (α : ℂ)) * ((t : ℂ) * ζ₀))) :=
                continuous_const.mul ((continuous_const.mul
                  (Complex.continuous_ofReal.mul continuous_const)).cexp)
              exact ((W.continuousOn_φ p).continuousAt
                (Metric.isOpen_ball.mem_nhds (by simpa using hC_ball))).comp harg.continuousAt
            have h1' : Tendsto (fun t : ℝ ↦ W.φ p (C_neg *
                Complex.exp ((-1 : ℝ) * (Complex.I * (α : ℂ)) * ((t : ℂ) * ζ₀))))
                (𝓝[>] (0 : ℝ)) (𝓝 (W.φ p C_neg)) := by
              simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
            refine h1'.congr' ?_
            filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
            have hval := hcont_ray ((t : ℂ) * ζ₀) ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
            rw [← hval.2, W.rightInvOn p hval.1]
          have hx_eq : x = W.φ p C_neg := tendsto_nhds_unique (htend_ray ζ₀ hζ₀.1) hlim_phi
          exact (W.mem_criticalSet_iff.mp hx p) (hx_eq ▸ W.mapsTo_φ p hC_ball)
      -- Apply `sector_continue_on_preconnected` with `ε = +1` on `T := {ζ ∈ H⁺(R) | ζ₀.im ≤ ζ.im}`.
      let C : ℂ := W.ψ p (F ζ₀) * Complex.exp (-Complex.I * (α : ℂ) * ζ₀)
      let T : Set ℂ := upperHalfDisk R ∩ {ζ : ℂ | ζ₀.im ≤ ζ.im}
      have hT_conv : Convex ℝ T := by
        refine (convex_upperHalfDisk R).inter ?_
        intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hz₁ hz₂ ⊢
        calc ζ₀.im = (a + b) * ζ₀.im := by rw [hab, one_mul]
          _ = a * ζ₀.im + b * ζ₀.im := by ring
          _ ≤ a * z₁.im + b * z₂.im :=
            add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
      have hnorm_pos : ∀ ζ ∈ T,
          ‖C * Complex.exp (((1 : ℝ) : ℂ) * (Complex.I * (α : ℂ)) * ζ)‖ < 1 := by
        intro ζ hζ
        have hnorm_g0 : ‖W.ψ p (F ζ₀)‖ < 1 := mem_ball_zero_iff.mp (W.mapsTo_ψ p hζ₀.2)
        have hprod : C * Complex.exp (((1 : ℝ) : ℂ) * (Complex.I * (α : ℂ)) * ζ) =
            W.ψ p (F ζ₀) * Complex.exp (Complex.I * (α : ℂ) * (ζ - ζ₀)) := by
          simp only [C, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [hprod, norm_mul, Complex.norm_exp]
        have hre : (Complex.I * (α : ℂ) * (ζ - ζ₀)).re = -(α * (ζ.im - ζ₀.im)) := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre]
        have hle_im : ζ₀.im ≤ ζ.im := hζ.2
        have hexp_le : Real.exp (-(α * (ζ.im - ζ₀.im))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hexp_le) hnorm_g0
      have hval0_pos : W.ψ p (F ζ₀) =
          C * Complex.exp (((1 : ℝ) : ℂ) * (Complex.I * (α : ℂ)) * ζ₀) := by
        simp only [C, mul_assoc, ← Complex.exp_add]
        have hzero : -Complex.I * ((α : ℂ) * ζ₀) +
            ((1 : ℝ) : ℂ) * (Complex.I * ((α : ℂ) * ζ₀)) = 0 := by
          push_cast; ring
        rw [hzero, Complex.exp_zero, mul_one]
      have hζ₀_T : ζ₀ ∈ T := ⟨hζ₀.1, le_refl ζ₀.im⟩
      have hcont := sector_continue_on_preconnected W p (T := T)
        (isOpen_upperHalfDisk R) hF_cont
        (fun _ h ↦ h.1) hT_conv.isPreconnected hζ₀_T
        (Or.inl rfl) (hg_props p)
        hnorm_pos hζ₀.2 hval0_pos (by simpa [α] using hsign_pos)
      intro ζ hζ hle
      simpa [C, α] using hcont ζ ⟨hζ, hle⟩
    -- Use density of `⋃ p, W.U p` in arbitrarily low strips `{ζ ∈ H⁺(R) | ζ.im < η}`.
    have hexists_low : ∀ η : ℝ, 0 < η → η ≤ R / 2 →
        ∃ (ζ : ℂ) (p : P), ζ ∈ upperHalfDisk R ∧ ζ.im < η ∧ F ζ ∈ W.U p := by
      intro η hη hηR
      let ζ₁ : ℂ := Complex.I * ((η / 2 : ℝ) : ℂ)
      have hζ₁_mem : ζ₁ ∈ upperHalfDisk R ∧ ζ₁.im < η := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp only [ζ₁, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (half_pos hη).le]; linarith
        · simp [ζ₁]; linarith
        · simp [ζ₁]; linarith
      have hsc_ana : AnalyticAt ℂ (sectorCoord k j) ζ₁ :=
        (differentiableOn_sectorCoord j R).analyticAt ((isOpen_upperHalfDisk R).mem_nhds hζ₁_mem.1)
      have hsc_dne : deriv (sectorCoord k j) ζ₁ ≠ 0 := by
        rw [(hasDerivAt_sectorCoord j hζ₁_mem.1).deriv]
        exact div_ne_zero (mul_ne_zero (div_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hk_ne))
          (sectorCoord_mem_ball_sdiff_zero hk_ne j hr hζ₁_mem.1).2)
          (ne_zero_of_mem_upperHalfDisk hζ₁_mem.1)
      have hO_open : IsOpen {ζ ∈ upperHalfDisk R | ζ.im < η} :=
        (isOpen_upperHalfDisk R).inter (isOpen_lt Complex.continuous_im continuous_const)
      obtain ⟨Θ, hΘ_coe, hζ₁Θ, hΘ_sub, -, -⟩ := hsc_ana.exists_openPartialHomeomorph
        (hsc_ana.hasStrictDerivAt.hasStrictFDerivAt_equiv hsc_dne).hasFDerivAt.fderiv
        (hO_open.mem_nhds hζ₁_mem)
      have hT_sub : Θ.target ⊆ e.target := by
        rintro w hw
        have hu : Θ.symm w ∈ {ζ ∈ upperHalfDisk R | ζ.im < η} := hΘ_sub (Θ.map_target hw)
        rw [← Θ.right_inv hw, hΘ_coe, he_target]
        exact (sectorCoord_mem_ball_sdiff_zero hk_ne j hr hu.1).1
      have himg_open : IsOpen (e.symm '' Θ.target) := by
        have heq : e.symm '' Θ.target = e.source ∩ e ⁻¹' Θ.target := by
          ext y; simp only [mem_image, mem_inter_iff, mem_preimage]
          exact ⟨by
              rintro ⟨w, hw, rfl⟩
              exact ⟨e.map_target (hT_sub hw), by rwa [e.right_inv (hT_sub hw)]⟩,
            fun ⟨hy, hey⟩ ↦ ⟨e y, hey, e.left_inv hy⟩⟩
        rw [heq]; exact e.continuousOn.isOpen_inter_preimage e.open_source Θ.open_target
      have himg_ne : (e.symm '' Θ.target).Nonempty :=
        ⟨e.symm (Θ ζ₁), Θ ζ₁, Θ.map_source hζ₁Θ, rfl⟩
      obtain ⟨y, hy_img, hy_U⟩ := W.dense_iUnion.inter_open_nonempty _ himg_open himg_ne
      obtain ⟨w, hwΘ, rfl⟩ := hy_img
      obtain ⟨p, hp⟩ := mem_iUnion.mp hy_U
      have hζ_mem := hΘ_sub (Θ.map_target hwΘ)
      refine ⟨Θ.symm w, p, hζ_mem.1, hζ_mem.2, ?_⟩
      simpa only [F, Function.comp_apply, ← hΘ_coe, Θ.right_inv hwΘ] using hp
    -- Fix reference point `ζ_* = i * (R / 2)` to determine unique `p_j` and `C_j`.
    let ζ_star : ℂ := Complex.I * ((R / 2 : ℝ) : ℂ)
    have hζ_star : ζ_star ∈ upperHalfDisk R := by
      refine ⟨?_, ?_⟩
      · simp only [ζ_star, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hR_pos).le]; linarith
      · simp [ζ_star]; linarith
    obtain ⟨ζ_init, p_j, hζ_init_H, hζ_init_im, hζ_init_U⟩ :=
      hexists_low (R / 2) (half_pos hR_pos) (le_refl _)
    have hstar_in : F ζ_star ∈ W.U p_j :=
      (hslice p_j ζ_init ⟨hζ_init_H, hζ_init_U⟩ ζ_star hζ_star
        (by simpa [ζ_star] using hζ_init_im.le)).1
    set α_j : ℝ := 2 * Real.pi / L p_j.1
    have hαj_pos : 0 < α_j := div_pos (by positivity) (hq.isStrebelRingPole p_j.2).1
    let C_j : ℂ := W.ψ p_j (F ζ_star) * Complex.exp (-Complex.I * (α_j : ℂ) * ζ_star)
    have hall : ∀ ζ ∈ upperHalfDisk R,
        F ζ ∈ W.U p_j ∧ W.ψ p_j (F ζ) = C_j * Complex.exp (Complex.I * (α_j : ℂ) * ζ) := by
      intro ζ hζ
      let η : ℝ := min ζ.im (R / 2)
      have hη_pos : 0 < η := lt_min hζ.2 (half_pos hR_pos)
      obtain ⟨ζ_η, p_η, hζ_η_H, hζ_η_im, hζ_η_U⟩ := hexists_low η hη_pos (min_le_right _ _)
      have hstar_η := hslice p_η ζ_η ⟨hζ_η_H, hζ_η_U⟩ ζ_star hζ_star
        (by
          have h1 : ζ_η.im < R / 2 := lt_of_lt_of_le hζ_η_im (min_le_right _ _)
          simpa [ζ_star] using h1.le)
      have hp_eq : p_η = p_j := by
        by_contra hne
        exact Set.disjoint_left.mp (W.pairwise_disjoint hne) hstar_η.1 hstar_in
      subst hp_eq
      have hC_eq : W.ψ p_η (F ζ_η) * Complex.exp (-Complex.I * (α_j : ℂ) * ζ_η) = C_j := by
        have hst := hstar_η.2
        dsimp only [C_j]
        rw [hst, mul_assoc, mul_assoc, ← Complex.exp_add]
        rw [show Complex.I * ((2 * Real.pi / L p_η.1 : ℝ) : ℂ) * ζ_star +
              -Complex.I * (α_j : ℂ) * ζ_star = 0 by
            dsimp only [α_j]; push_cast; ring,
          Complex.exp_zero, mul_one]
      have hres := hslice p_η ζ_η ⟨hζ_η_H, hζ_η_U⟩ ζ hζ
        (le_trans hζ_η_im.le (min_le_left _ _))
      refine ⟨hres.1, ?_⟩
      rw [hres.2, ← hC_eq]
    -- Prove `‖C_j‖ = 1`: `≤ 1` by letting `t → 0⁺`, and `< 1` impossible since `x ∉ W.U p_j`.
    have hCj_norm : ‖C_j‖ = 1 := by
      have hle : ‖C_j‖ ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hlog_pos : 0 < Real.log ‖C_j‖ := Real.log_pos hgt
        let t : ℝ := min (R / 2) (Real.log ‖C_j‖ / (2 * α_j))
        have ht_pos : 0 < t := lt_min (half_pos hR_pos) (div_pos hlog_pos (by positivity))
        let ζt : ℂ := Complex.I * (t : ℂ)
        have hζt : ζt ∈ upperHalfDisk R := by
          refine ⟨?_, by simpa [ζt] using ht_pos⟩
          simp only [ζt, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg ht_pos.le]
          linarith [min_le_left (R / 2) (Real.log ‖C_j‖ / (2 * α_j))]
        have hval := hall ζt hζt
        have hlt1 : ‖W.ψ p_j (F ζt)‖ < 1 := mem_ball_zero_iff.mp (W.mapsTo_ψ p_j hval.1)
        rw [hval.2, norm_mul, Complex.norm_exp] at hlt1
        have hre : (Complex.I * (α_j : ℂ) * ζt).re = -(α_j * t) := by
          simp [ζt, Complex.mul_re, Complex.mul_im]
        rw [hre] at hlt1
        have hαt : α_j * t ≤ Real.log ‖C_j‖ / 2 := by
          have ht2 : t ≤ Real.log ‖C_j‖ / (2 * α_j) := min_le_right _ _
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * α_j)).mp ht2
          linarith
        have hge1 : 1 ≤ ‖C_j‖ * Real.exp (-(α_j * t)) := by
          rw [← Real.exp_log (lt_trans zero_lt_one hgt), ← Real.exp_add]
          exact Real.one_le_exp (by linarith)
        linarith
      have hnotlt : ¬ ‖C_j‖ < 1 := by
        intro hlt
        have hlim_phi : Tendsto (fun t : ℝ ↦ F ((t : ℂ) * ζ_star)) (𝓝[>] (0 : ℝ))
            (𝓝 (W.φ p_j C_j)) := by
          have h1 : ContinuousAt (fun t : ℝ ↦ W.φ p_j (C_j *
              Complex.exp (Complex.I * (α_j : ℂ) * ((t : ℂ) * ζ_star)))) 0 := by
            have harg : Continuous (fun t : ℝ ↦ C_j *
                Complex.exp (Complex.I * (α_j : ℂ) * ((t : ℂ) * ζ_star))) :=
              continuous_const.mul ((continuous_const.mul
                (Complex.continuous_ofReal.mul continuous_const)).cexp)
            exact ((W.continuousOn_φ p_j).continuousAt
              (Metric.isOpen_ball.mem_nhds (by simpa [mem_ball_zero_iff] using hlt))).comp
              harg.continuousAt
          have h1' : Tendsto (fun t : ℝ ↦ W.φ p_j (C_j *
              Complex.exp (Complex.I * (α_j : ℂ) * ((t : ℂ) * ζ_star))))
              (𝓝[>] (0 : ℝ)) (𝓝 (W.φ p_j C_j)) := by
            simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
          refine h1'.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          have ht_mem : (t : ℂ) * ζ_star ∈ upperHalfDisk R := by
            refine ⟨?_, ?_⟩
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
              exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2.le) hζ_star.1
            · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
              exact mul_pos ht.1 hζ_star.2
          have hval := hall ((t : ℂ) * ζ_star) ht_mem
          rw [← hval.2, W.rightInvOn p_j hval.1]
        have hx_eq : x = W.φ p_j C_j := tendsto_nhds_unique (htend_ray ζ_star hζ_star) hlim_phi
        exact (W.mem_criticalSet_iff.mp hx p_j)
          (hx_eq ▸ W.mapsTo_φ p_j (mem_ball_zero_iff.mpr hlt))
      exact le_antisymm hle (not_lt.mp hnotlt)
    exact ⟨p_j, C_j, hCj_norm, hall⟩
  refine ⟨hsec, ?_⟩
  -- Deduce `e.source ∩ W.criticalSet = e.symm '' (⋃ j, criticalRay r k j)`.
  ext y
  constructor
  · rintro ⟨hy_e, hy_K⟩
    have hew : e y ∈ Metric.ball (0 : ℂ) r := he_target ▸ e.map_source hy_e
    rcases mem_ball_iff_mem_criticalRay_or_sector hr hk2 hew with ⟨j, hj⟩ | ⟨j, ζ, hζ, heq⟩
    · exact ⟨e y, mem_iUnion.mpr ⟨j, hj⟩, e.left_inv hy_e⟩
    · exfalso
      obtain ⟨p_j, _, _, hall⟩ := hsec j
      have hU := (hall ζ hζ).1
      rw [heq, e.left_inv hy_e] at hU
      exact W.mem_criticalSet_iff.mp hy_K p_j hU
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hw
    have hw_ball : (t : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)) ∈
        Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ht.2
    refine ⟨e.map_target (he_target.symm ▸ hw_ball), ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa [he0] using hx
    · -- For `0 < t < r`, approach along `ζ_s = t^(k/2) * exp (i * s)` as `s → 0⁺`.
      rw [W.mem_criticalSet_iff]
      intro p hp
      obtain ⟨p_j, C_j, hCj_norm, hall⟩ := hsec j
      let ζs : ℝ → ℂ := fun s ↦ ((t ^ ((k : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (s : ℂ))
      have hζs_mem : ∀ s ∈ Set.Ioo (0 : ℝ) Real.pi, ζs s ∈ upperHalfDisk R := fun s hs ↦ by
        refine ⟨?_, ?_⟩
        · simp only [ζs, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _),
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact Real.rpow_lt_rpow ht_pos.le ht.2 (half_pos hkpos)
        · simp only [ζs, mul_comm Complex.I, Complex.exp_mul_I, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add, Complex.add_im,
            Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.I_im, mul_one,
            Complex.sin_ofReal_im, Complex.I_re, mul_zero]
          exact mul_pos (Real.rpow_pos_of_pos ht_pos _) (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)
      have hsc_eq : ∀ s ∈ Set.Ioo (0 : ℝ) Real.pi,
          sectorCoord k j (ζs s) =
            (t : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 / (k : ℝ) * s : ℝ) : ℂ)) := fun s hs ↦ by
        have hlog : Complex.log (ζs s) =
            (((k : ℝ) / 2 * Real.log t : ℝ) : ℂ) + Complex.I * (s : ℂ) := by
          have h1 : ζs s = Complex.exp ((((k : ℝ) / 2 * Real.log t : ℝ) : ℂ) +
              Complex.I * (s : ℂ)) := by
            rw [Complex.exp_add, ← Complex.ofReal_exp, mul_comm ((k : ℝ) / 2),
              ← Real.rpow_def_of_pos ht_pos]
          rw [h1, Complex.log_exp]
          · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
              Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul]
            linarith [Real.pi_pos, hs.1]
          · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
              Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul]
            exact hs.2.le
        rw [sectorCoord, hlog]
        have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
        have h2 : ((2 : ℂ) / (k : ℂ)) * ((((k : ℝ) / 2 * Real.log t : ℝ) : ℂ) +
            Complex.I * (s : ℂ)) =
            ((Real.log t : ℝ) : ℂ) + Complex.I * ((2 / (k : ℝ) * s : ℝ) : ℂ) := by
          push_cast; field_simp [hkC]
        rw [h2, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ht_pos]; ring
      let w₀ : ℂ := (t : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ))
      have hsc_tend : Tendsto (fun s : ℝ ↦ sectorCoord k j (ζs s)) (𝓝[>] (0 : ℝ)) (𝓝 w₀) := by
        have h1 : Tendsto (fun s : ℝ ↦ w₀ *
            Complex.exp (Complex.I * ((2 / (k : ℝ) * s : ℝ) : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 w₀) := by
          have hc : Continuous (fun s : ℝ ↦ w₀ *
              Complex.exp (Complex.I * ((2 / (k : ℝ) * s : ℝ) : ℂ))) :=
            continuous_const.mul ((continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).cexp)
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        refine h1.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s hs
        exact (hsc_eq s hs).symm
      have hF_tend : Tendsto (fun s : ℝ ↦ e.symm (sectorCoord k j (ζs s))) (𝓝[>] (0 : ℝ))
          (𝓝 (e.symm w₀)) :=
        (e.continuousAt_symm (he_target.symm ▸ hw_ball)).tendsto.comp hsc_tend
      have hev_U : ∀ᶠ s in 𝓝[>] (0 : ℝ), e.symm (sectorCoord k j (ζs s)) ∈ W.U p :=
        hF_tend.eventually ((W.isOpen_U p).mem_nhds hp)
      have hp_eq : p = p_j := by
        obtain ⟨s, hsUp, hsIoo⟩ := (hev_U.and (Ioo_mem_nhdsGT Real.pi_pos)).exists
        by_contra hne
        exact Set.disjoint_left.mp (W.pairwise_disjoint hne) hsUp (hall (ζs s) (hζs_mem s hsIoo)).1
      subst hp_eq
      have hψ_tend1 : Tendsto (fun s : ℝ ↦ W.ψ p (e.symm (sectorCoord k j (ζs s))))
          (𝓝[>] (0 : ℝ)) (𝓝 (W.ψ p (e.symm w₀))) :=
        ((W.continuousOn_ψ p).continuousAt ((W.isOpen_U p).mem_nhds hp)).tendsto.comp hF_tend
      have hψ_tend2 : Tendsto (fun s : ℝ ↦ W.ψ p (e.symm (sectorCoord k j (ζs s))))
          (𝓝[>] (0 : ℝ))
          (𝓝 (C_j * Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) *
            ((t ^ ((k : ℝ) / 2) : ℝ) : ℂ)))) := by
        have hc : Continuous (fun s : ℝ ↦ C_j *
            Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * ζs s)) :=
          continuous_const.mul ((continuous_const.mul (continuous_const.mul
            (continuous_const.mul Complex.continuous_ofReal).cexp)).cexp)
        have h1 : Tendsto (fun s : ℝ ↦ C_j *
            Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * ζs s))
            (𝓝[>] (0 : ℝ))
            (𝓝 (C_j * Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) *
              ((t ^ ((k : ℝ) / 2) : ℝ) : ℂ)))) := by
          simpa [ζs] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        refine h1.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s hs
        exact (hall (ζs s) (hζs_mem s hs)).2.symm
      have hψ_eq := tendsto_nhds_unique hψ_tend1 hψ_tend2
      have hnorm_lt : ‖W.ψ p (e.symm w₀)‖ < 1 := mem_ball_zero_iff.mp (W.mapsTo_ψ p hp)
      rw [hψ_eq, norm_mul, hCj_norm, one_mul, mul_assoc, ← Complex.ofReal_mul,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I] at hnorm_lt
      exact lt_irrefl 1 hnorm_lt

/-- Regular-point specialization (`m = 0`, `k = 2`) of `localStructure_criticalSet`: in any flat
chart `e` with `q.coeff e ≡ 1` centered at `x ∈ W.criticalSet`, the critical set is the real
diameter `{w ∈ ball 0 r | w.im = 0}`, the upper half-disk maps into `W.U p_L` via
`C_L * exp (i * (2π / L p_L) * w)`, and the lower half-disk maps into `W.U p_R` via
`C_R * exp (-i * (2π / L p_R) * w)`. -/
theorem localStructure_regularCritical {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {q : QuadraticDifferential X} {P : Finset X}
    {L : X → ℝ} (hq : q.IsStrebelOn P L) (W : StrebelWitness q P L)
    {x : X} (hx : x ∈ W.criticalSet) {r : ℝ} (hr : 0 < r)
    {e : OpenPartialHomeomorph X ℂ} (he_max : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hx_e : x ∈ e.source) (hex : e x = 0)
    (he_target : e.target = Metric.ball 0 r) (he_poles : e.source ⊆ (P : Set X)ᶜ)
    (hcoeff : ∀ w ∈ Metric.ball (0 : ℂ) r, q.coeff e w = 1) :
    (∃ (pL : P) (CL : ℂ), ‖CL‖ = 1 ∧ ∀ w ∈ Metric.ball (0 : ℂ) r, 0 < w.im →
      e.symm w ∈ W.U pL ∧
      W.ψ pL (e.symm w) = CL * Complex.exp (Complex.I * ((2 * Real.pi / L pL.1 : ℝ) : ℂ) * w)) ∧
    (∃ (pR : P) (CR : ℂ), ‖CR‖ = 1 ∧ ∀ w ∈ Metric.ball (0 : ℂ) r, w.im < 0 →
      e.symm w ∈ W.U pR ∧
      W.ψ pR (e.symm w) = CR * Complex.exp (-Complex.I * ((2 * Real.pi / L pR.1 : ℝ) : ℂ) * w)) ∧
    e.source ∩ W.criticalSet = e.symm '' {w ∈ Metric.ball (0 : ℂ) r | w.im = 0} := by
  have hcoeff0 : ∀ w ∈ Metric.ball (0 : ℂ) r,
      q.coeff e w = ((((0 + 2 : ℕ) : ℂ) / 2) ^ 2) * w ^ 0 := by
    intro w hw; rw [hcoeff w hw]; norm_num
  obtain ⟨hsec, hcrit⟩ := localStructure_criticalSet hq W hx hr he_max hx_e hex he_target
    he_poles hcoeff0
  have hR : r ^ (((0 + 2 : ℕ) : ℝ) / 2) = r := by norm_num
  have hsc0 : ∀ ζ ∈ upperHalfDisk r, sectorCoord 2 ⟨0, by omega⟩ ζ = ζ := fun ζ hζ ↦ by
    simp only [sectorCoord, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero,
      Complex.exp_zero, one_mul, Nat.cast_ofNat, div_self (two_ne_zero (α := ℂ)),
      Complex.exp_log (ne_zero_of_mem_upperHalfDisk hζ)]
  have hsc1 : ∀ ζ ∈ upperHalfDisk r, sectorCoord 2 ⟨1, by omega⟩ ζ = -ζ := fun ζ hζ ↦ by
    simp only [sectorCoord, Nat.cast_one, mul_one, Nat.cast_ofNat,
      div_self (two_ne_zero (α := ℂ)), one_mul, Complex.exp_log (ne_zero_of_mem_upperHalfDisk hζ)]
    have hpi : Complex.I * ((2 * Real.pi / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.exp_pi_mul_I]; ring
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨pL, CL, hCL, hall⟩ := hsec ⟨0, by omega⟩
    refine ⟨pL, CL, hCL, fun w hw hpos ↦ ?_⟩
    have hwH : w ∈ upperHalfDisk r := ⟨mem_ball_zero_iff.mp hw, hpos⟩
    simpa only [hR, hsc0 w hwH] using hall w (hR.symm ▸ hwH)
  · obtain ⟨pR, CR, hCR, hall⟩ := hsec ⟨1, by omega⟩
    refine ⟨pR, CR, hCR, fun w hw hneg ↦ ?_⟩
    have hmwH : -w ∈ upperHalfDisk r := by
      refine ⟨?_, by simp [hneg]⟩
      simpa [mem_ball_zero_iff] using hw
    have hval := hall (-w) (hR.symm ▸ hmwH)
    rw [hsc1 (-w) hmwH, neg_neg] at hval
    refine ⟨hval.1, ?_⟩
    rw [hval.2]; congr 2; ring
  · rw [hcrit]; congr 1; ext w
    have hpi : Complex.I * ((2 * Real.pi * (1 : ℝ) / ((0 + 2 : ℕ) : ℝ) : ℝ) : ℂ) =
        Real.pi * Complex.I := by
      push_cast; ring
    simp only [mem_iUnion, mem_ofPred_eq, mem_ball_zero_iff]
    constructor
    · rintro ⟨j, t, ht, rfl⟩
      fin_cases j
      · dsimp only
        simp only [Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero,
          mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1, Complex.ofReal_im]
        exact ⟨ht.2, trivial⟩
      · dsimp only
        simp only [Nat.cast_one]
        rw [hpi, Complex.exp_pi_mul_I, mul_neg_one, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg ht.1, Complex.neg_im, Complex.ofReal_im, neg_zero]
        exact ⟨ht.2, rfl⟩
    · rintro ⟨hnorm, him⟩
      have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by simp [him])
      have hre_lt : |w.re| < r := by
        have h1 : ‖(w.re : ℂ)‖ < r := hw_real ▸ hnorm
        rwa [Complex.norm_real, Real.norm_eq_abs] at h1
      by_cases hnonneg : 0 ≤ w.re
      · refine ⟨⟨0, by omega⟩, w.re, ⟨hnonneg, by rwa [abs_of_nonneg hnonneg] at hre_lt⟩, ?_⟩
        simpa using hw_real
      · push Not at hnonneg
        refine ⟨⟨1, by omega⟩, -w.re, ⟨by linarith, by rwa [abs_of_neg hnonneg] at hre_lt⟩, ?_⟩
        simp only [Nat.cast_one]
        rw [hpi, Complex.exp_pi_mul_I, mul_neg_one, Complex.ofReal_neg, neg_neg]
        exact hw_real

end LocalStructure

end TauCeti.RiemannSurface

