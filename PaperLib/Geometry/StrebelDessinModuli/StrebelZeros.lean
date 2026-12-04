module

public import PaperLib.Geometry.StrebelDessinModuli.StrebelBoundary

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary Zeros and Sector Injectivity on the Strebel Critical Graph

Proves the foundational boundary-zero and local chart properties of a Strebel quadratic
differential on `OnePoint ℂ`:
- `CriticalChart.ray_eq_iff`: injectivity of canonical rays for positive radii.
- `StrebelAtlas.extφ_criticalChart_real_interval`: boundary parametrization across the entire
  real diameter `(-C.ρ, C.ρ)` of any `CriticalChart`.
- `CriticalChart.sector_pair_ne`: distinct sectors of a `CriticalChart` give distinct pairs
  `(pole j, exp (I * angle j))`.
- `StrebelAtlas.boundaryZeros`, `StrebelAtlas.finite_boundaryZeros`, and
  `StrebelAtlas.nonempty_boundaryZeros`: every ring-domain boundary hits `D.zeroSet` in a finite
  nonempty set when `3 ≤ P.card`.
-/

@[expose] public noncomputable section

open Complex Metric Set Filter Topology Function OnePoint
open scoped Real

namespace TauCeti.RiemannSurface

/-! ### 1. Ray Injectivity, Diameter Parametrization, and Sector Pair Distinctness -/

/-- The complex exponential `exp (I * θ)` has norm `1` for every real `θ`. -/
theorem norm_exp_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

private theorem exp_two_pi_div_inj {n : ℕ} (hn : 0 < n) {j₁ j₂ : Fin n}
    (h : Complex.exp (Complex.I * ((2 * Real.pi * (j₁.1 : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (j₂.1 : ℝ) / (n : ℝ) : ℝ) : ℂ))) :
    j₁ = j₂ := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨m, hm⟩ := h
  have him := congrArg Complex.im hm
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, one_mul, mul_zero,
    add_zero, zero_add, mul_one] at him
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiff : ((j₁.1 : ℝ) - (j₂.1 : ℝ)) = (m : ℝ) * (n : ℝ) := by
    have h1 : 2 * Real.pi * ((j₁.1 : ℝ) - (j₂.1 : ℝ)) / (n : ℝ) =
        (m : ℝ) * (2 * Real.pi) := by
      have : 2 * Real.pi * ((j₁.1 : ℝ) - (j₂.1 : ℝ)) / (n : ℝ) =
          2 * Real.pi * (j₁.1 : ℝ) / (n : ℝ) -
            2 * Real.pi * (j₂.1 : ℝ) / (n : ℝ) := by ring
      linarith
    have h2 : 2 * Real.pi * ((j₁.1 : ℝ) - (j₂.1 : ℝ)) =
        (m : ℝ) * (2 * Real.pi) * (n : ℝ) :=
      (div_eq_iff hnR.ne').mp h1
    nlinarith
  have hj1 : (j₁.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j₁.2
  have hj2 : (j₂.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j₂.2
  have hj1_0 : (0 : ℝ) ≤ (j₁.1 : ℝ) := Nat.cast_nonneg _
  have hj2_0 : (0 : ℝ) ≤ (j₂.1 : ℝ) := Nat.cast_nonneg _
  have hm0 : m = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have habs : |(j₁.1 : ℝ) - (j₂.1 : ℝ)| = |(m : ℝ)| * (n : ℝ) := by
      rw [hdiff, abs_mul, abs_of_pos hnR]
    have hlt : |(j₁.1 : ℝ) - (j₂.1 : ℝ)| < (n : ℝ) := by
      rw [abs_lt]; constructor <;> linarith
    nlinarith
  rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at hdiff
  exact Fin.ext (Nat.cast_injective hdiff)

/-- Explicit formula for `sectorMap k j` when `k = 0`. -/
theorem sectorMap_of_k_eq_zero {k : ℕ} (hk : k = 0) (j : Fin (k + 2)) (w : ℂ) :
    sectorMap k j w = if j.1 = 0 then w else -w := by
  subst hk
  fin_cases j
  · simpa using sectorMap_zero_idx0 w
  · simpa using sectorMap_zero_idx1 w

/-- Explicit formula for `CriticalChart.ray` when `C.k = 0`. -/
theorem CriticalChart.ray_of_k_eq_zero {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} {D : StrebelAtlas q P L}
    {x₀ : OnePoint ℂ} (C : CriticalChart D x₀) (hk : C.k = 0)
    (j : Fin (C.k + 2)) (t : ℝ) :
    C.ray j t = if j.1 = 0 then (t : ℂ) else -(t : ℂ) := by
  rw [C.ray_def]
  have hlt : j.1 < 2 := by omega
  by_cases hj : j.1 = 0
  · simp [hj]
  · have hj1 : j.1 = 1 := by omega
    simp only [hj, ↓reduceIte]
    rw [hj1, hk]
    simp only [Nat.cast_one, zero_add, Nat.cast_ofNat]
    have hpi : (2 * Real.pi * 1 / 2 : ℝ) = Real.pi := by ring
    rw [hpi, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, mul_neg_one]

/-- In a `CriticalChart`, two positive points on canonical rays coincide iff they have the same
ray index and radius. -/
theorem CriticalChart.ray_eq_iff {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} {D : StrebelAtlas q P L}
    {x₀ : OnePoint ℂ} (C : CriticalChart D x₀) {j₁ j₂ : Fin (C.k + 2)}
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    C.ray j₁ t₁ = C.ray j₂ t₂ ↔ j₁ = j₂ ∧ t₁ = t₂ := by
  constructor
  · intro h
    have hnorm := congrArg norm h
    simp only [CriticalChart.ray_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht₁, abs_of_pos ht₂, norm_exp_I_mul_ofReal, mul_one] at hnorm
    subst hnorm
    simp only [CriticalChart.ray_def] at h
    have hexp := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht₁.ne') h
    exact ⟨exp_two_pi_div_inj (by omega) hexp, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Boundary parametrization across the full real diameter `(-C.ρ, C.ρ)` of a `CriticalChart`. -/
theorem StrebelAtlas.extφ_criticalChart_real_interval
    {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) {x₀ : OnePoint ℂ}
    (C : CriticalChart D x₀) (j : Fin (C.k + 2)) {s : ℝ} (hs : |s| < C.ρ) :
    D.extφ (C.pole j) (Complex.exp (Complex.I * (C.angle j : ℂ)) *
      Complex.exp (Complex.I * ((2 * Real.pi / L (C.pole j).1 * s : ℝ) : ℂ))) =
    C.γ (sectorMap C.k j (s : ℂ)) := by
  let p := C.pole j
  let u : ℂ := Complex.exp (Complex.I * (C.angle j : ℂ)) *
    Complex.exp (Complex.I * ((2 * Real.pi / L p.1 * s : ℝ) : ℂ))
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_mul, norm_exp_I_mul_ofReal, mul_one]
  let c : ℝ := 2 * Real.pi / L p.1
  have hc_pos : 0 < c := div_pos (by positivity) (D.L_pos p)
  let w : ℝ → ℂ := fun y ↦ (s : ℂ) + Complex.I * (y : ℂ)
  let z : ℝ → ℂ := fun y ↦
    Complex.exp (Complex.I * (C.angle j : ℂ) + Complex.I * (c : ℂ) * w y)
  have hz_eq : ∀ y : ℝ, z y = ((Real.exp (-c * y) : ℝ) : ℂ) * u := by
    intro y
    simp only [z, w, u, c, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hδ_pos : 0 < C.ρ - |s| := sub_pos.mpr hs
  have hev_eq : ∀ᶠ y in 𝓝[>] (0 : ℝ), D.φ p (z y) = C.γ (sectorMap C.k j (w y)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with y hy
    have hw_ball : w y ∈ ball (0 : ℂ) C.ρ := by
      rw [mem_ball_zero_iff]
      calc ‖(s : ℂ) + Complex.I * (y : ℂ)‖
          ≤ ‖(s : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
        _ = |s| + y := by
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy.1]
        _ < C.ρ := by linarith [hy.2]
    have hw_im : 0 < (w y).im := by simp [w, hy.1]
    have hsf := C.sector_formula j (w y) hw_ball hw_im
    have hψ : D.ψ p (C.γ (sectorMap C.k j (w y))) = z y := hsf.2
    rw [← hψ, D.rightInvOn p hsf.1]
  have hz_tend : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝[ball (0 : ℂ) 1] u) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc0 : ContinuousAt z 0 := by
        have hw_c : Continuous w :=
          continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
        exact ((continuous_const.add (continuous_const.mul hw_c)).cexp).continuousAt
      have hz0 : z 0 = u := by rw [hz_eq]; simp
      exact (hc0.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hz0])
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [mem_ball_zero_iff, hz_eq, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      have hy0 : 0 < y := hy
      nlinarith
  have hlim_L : Tendsto (fun y ↦ D.φ p (z y)) (𝓝[>] (0 : ℝ)) (𝓝 (D.extφ p u)) :=
    (D.tendsto_φ_extφ p hu).comp hz_tend
  have hw_tend : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝[{ζ : ℂ | 0 ≤ ζ.im}] (s : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hw_c : Continuous w :=
        continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
      have hw0 : w 0 = (s : ℂ) := by simp [w]
      exact (hw_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hw0])
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy0 : 0 < y := hy
      simp [w, hy0.le]
  have hsec_tend : Tendsto (fun y ↦ sectorMap C.k j (w y)) (𝓝[>] (0 : ℝ))
      (𝓝 (sectorMap C.k j (s : ℂ))) :=
    ((continuousOn_sectorMap C.k j (s : ℂ) (by simp)).tendsto).comp hw_tend
  have hs_ball : (s : ℂ) ∈ ball (0 : ℂ) C.ρ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hs
  have hγ_cont : ContinuousAt C.γ (sectorMap C.k j (s : ℂ)) :=
    C.mdiff_γ.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (sectorMap_mapsTo_ball j C.hR C.hρ hs_ball))
  have hlim_R : Tendsto (fun y ↦ C.γ (sectorMap C.k j (w y))) (𝓝[>] (0 : ℝ))
      (𝓝 (C.γ (sectorMap C.k j (s : ℂ)))) :=
    hγ_cont.tendsto.comp hsec_tend
  exact tendsto_nhds_unique hlim_L (hlim_R.congr' (hev_eq.mono fun _ h ↦ h.symm))

/-- Distinct sectors of a `CriticalChart` give distinct pairs `(pole j, exp (I * angle j))`. -/
theorem CriticalChart.sector_pair_ne {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} {D : StrebelAtlas q P L}
    {x₀ : OnePoint ℂ} (C : CriticalChart D x₀) {j₁ j₂ : Fin (C.k + 2)}
    (hne : j₁ ≠ j₂) :
    (C.pole j₁, Complex.exp (Complex.I * (C.angle j₁ : ℂ))) ≠
      (C.pole j₂, Complex.exp (Complex.I * (C.angle j₂ : ℂ))) := by
  intro heq
  have hp : C.pole j₁ = C.pole j₂ := congrArg Prod.fst heq
  have ha : Complex.exp (Complex.I * (C.angle j₁ : ℂ)) =
      Complex.exp (Complex.I * (C.angle j₂ : ℂ)) := congrArg Prod.snd heq
  let s : ℝ := C.ρ / 2
  have hs_pos : 0 < s := half_pos C.hρ_pos
  have hs_lt : |s| < C.ρ := by rw [abs_of_pos hs_pos]; dsimp only [s]; linarith [C.hρ_pos]
  have hs_ball : (s : ℂ) ∈ ball (0 : ℂ) C.ρ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hs_lt
  have h1 := D.extφ_criticalChart_real_interval C j₁ hs_lt
  have h2 := D.extφ_criticalChart_real_interval C j₂ hs_lt
  rw [hp, ha] at h1
  have hγ_eq : C.γ (sectorMap C.k j₁ (s : ℂ)) = C.γ (sectorMap C.k j₂ (s : ℂ)) :=
    h1.symm.trans h2
  have hm1 := sectorMap_mapsTo_ball j₁ C.hR C.hρ hs_ball
  have hm2 := sectorMap_mapsTo_ball j₂ C.hR C.hρ hs_ball
  have hsec_eq : sectorMap C.k j₁ (s : ℂ) = sectorMap C.k j₂ (s : ℂ) := by
    rw [← C.leftInvOn hm1, ← C.leftInvOn hm2, hγ_eq]
  rw [sectorMap_ofReal_pos C.k j₁ hs_pos, sectorMap_ofReal_pos C.k j₂ hs_pos] at hsec_eq
  let r : ℝ := ((((C.k + 2 : ℕ) : ℝ) / 2) * s) ^ (2 / ((C.k + 2 : ℕ) : ℝ))
  have hr_pos : 0 < r := by positivity
  have hray_eq : C.ray j₁ r = C.ray j₂ r := by simpa [CriticalChart.ray_def, r] using hsec_eq
  exact hne ((C.ray_eq_iff hr_pos hr_pos).mp hray_eq).1

/-! ### 2. Boundary Zeros: Finiteness and Nonemptiness -/

/-- Boundary points `u ∈ sphere 0 1` of the `p`-th ring domain mapped by `D.extφ p` into the
zero set `D.zeroSet`. -/
def StrebelAtlas.boundaryZeros {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (p : P) :
    Set ℂ :=
  {u : ℂ | ‖u‖ = 1 ∧ D.extφ p u ∈ D.zeroSet}

/-- Definitional characterization of `StrebelAtlas.boundaryZeros`. -/
theorem StrebelAtlas.mem_boundaryZeros_iff {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    (p : P) {u : ℂ} :
    u ∈ D.boundaryZeros p ↔ ‖u‖ = 1 ∧ D.extφ p u ∈ D.zeroSet := Iff.rfl

/-- Each ring-domain boundary contains only finitely many preimages of zeros of `q`. -/
theorem StrebelAtlas.finite_boundaryZeros {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (p : P) :
    (D.boundaryZeros p).Finite := by
  have hlocal :
      ∀ u ∈ sphere (0 : ℂ) 1, ∃ δ > 0, ball u δ ∩ D.boundaryZeros p ⊆ {u} := by
    intro u hu
    rw [mem_sphere_zero_iff_norm] at hu
    obtain ⟨C⟩ := D.exists_criticalChart (D.extφ_mem_critGraph p hu)
    obtain ⟨j, δ, _, _, hδ_pos, _, hprops⟩ := D.extφ_criticalChart_eq p hu C
    refine ⟨δ, hδ_pos, fun z ⟨hz_ball, hz_bz⟩ ↦ ?_⟩
    have hz_cl : z ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, hz_bz.1]
    have hp := hprops z ⟨hz_ball, hz_cl⟩
    let sc : ℂ := (-Complex.I) * (((L p.1 / (2 * Real.pi) : ℝ) : ℂ)) * Complex.log (z / u)
    have hzero : C.γ (sectorMap C.k j sc) ∈ D.zeroSet := by
      rw [← hp.2.2]; exact hz_bz.2
    have hsec0 : sectorMap C.k j sc = 0 :=
      ((C.mem_zeroSet_iff (sectorMap_mapsTo_ball j C.hR C.hρ hp.1)).mp hzero).2
    have hsc0 : sc = 0 := by
      by_contra hne
      have hn := norm_sectorMap C.k j sc
      rw [hsec0, norm_zero] at hn
      have hpos : 0 < (((((C.k + 2 : ℕ) : ℝ) / 2) * ‖sc‖) ^
          (2 / ((C.k + 2 : ℕ) : ℝ))) := by
        have : 0 < ‖sc‖ := norm_pos_iff.mpr hne
        positivity
      linarith
    have hlog0 : Complex.log (z / u) = 0 := by
      have hc0 : -Complex.I * (((L p.1 / (2 * Real.pi) : ℝ) : ℂ)) ≠ 0 := by
        have hLp : L p.1 / (2 * Real.pi) ≠ 0 :=
          div_ne_zero (D.L_pos p).ne' (by positivity)
        exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hLp)
      exact (mul_eq_zero.mp hsc0).resolve_left hc0
    have hzu_ne : z / u ≠ 0 := by
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_bz.1]; exact one_ne_zero)
      have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
      exact div_ne_zero hz0 hu0
    have hzu1 : z / u = 1 := by
      calc z / u = Complex.exp (Complex.log (z / u)) := (Complex.exp_log hzu_ne).symm
        _ = Complex.exp 0 := by rw [hlog0]
        _ = 1 := Complex.exp_zero
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    exact mem_singleton_iff.mpr ((div_eq_one_iff_eq hu0).mp hzu1)
  have hcomp : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  choose δ hδ_pos hδ_sub using fun u : sphere (0 : ℂ) 1 ↦ hlocal u.1 u.2
  have hcov : sphere (0 : ℂ) 1 ⊆ ⋃ u : sphere (0 : ℂ) 1, ball u.1 (δ u) := fun u hu ↦
    mem_iUnion.mpr ⟨⟨u, hu⟩, mem_ball_self (hδ_pos ⟨u, hu⟩)⟩
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun u : sphere (0 : ℂ) 1 ↦ ball u.1 (δ u))
    (fun _ ↦ isOpen_ball) hcov
  refine (s.image Subtype.val).finite_toSet.subset fun z hz ↦ ?_
  have hz_sp : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hz.1
  obtain ⟨u, hu_s, hz_ball⟩ := mem_iUnion₂.mp (hs hz_sp)
  have hzu : z = u.1 := mem_singleton_iff.mp (hδ_sub u ⟨hz_ball, hz⟩)
  rw [hzu]
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu_s)

private theorem isConnected_extφ_sphere {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (p : P) :
    IsConnected (D.extφ p '' sphere (0 : ℂ) 1) := by
  let g : ℝ → OnePoint ℂ := fun θ ↦ D.extφ p (Complex.exp (Complex.I * (θ : ℂ)))
  have hg_eq : D.extφ p '' sphere (0 : ℂ) 1 = g '' univ := by
    ext x
    simp only [mem_image, mem_sphere_zero_iff_norm, mem_univ, true_and, g]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Complex.arg u, ?_⟩
      have h1 : Complex.exp (Complex.I * (Complex.arg u : ℂ)) = u := by
        have := Complex.norm_mul_exp_arg_mul_I u
        rw [hu, Complex.ofReal_one, one_mul, mul_comm (Complex.arg u : ℂ) Complex.I] at this
        exact this
      rw [h1]
    · rintro ⟨θ, rfl⟩
      exact ⟨Complex.exp (Complex.I * (θ : ℂ)), norm_exp_I_mul_ofReal θ, rfl⟩
  rw [hg_eq]
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
      (continuous_const.mul Complex.continuous_ofReal).cexp
    have hmaps : ∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) ∈ closedBall (0 : ℂ) 1 :=
      fun θ ↦ by rw [mem_closedBall_zero_iff, norm_exp_I_mul_ofReal]
    exact (D.continuousOn_extφ p).comp_continuous h1 hmaps
  exact isConnected_univ.image g hg_cont.continuousOn

private theorem regular_chart_local_nbhd {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    {p : P} (hempty : D.boundaryZeros p = ∅) {x : OnePoint ℂ}
    (hx : x ∈ D.extφ p '' sphere (0 : ℂ) 1) :
    ∃ (p₁ p₂ : P) (W : Set (OnePoint ℂ)),
      IsOpen W ∧ x ∈ W ∧
      W ∩ D.critGraph ⊆ D.extφ p '' sphere (0 : ℂ) 1 ∧
      W ⊆ D.U p₁ ∪ D.U p₂ ∪ D.extφ p '' sphere (0 : ℂ) 1 ∧
      ∀ y ∈ W ∩ (D.extφ p '' sphere (0 : ℂ) 1), ∀ q' : P,
        y ∈ closure (D.U q') ↔ q' = p₁ ∨ q' = p₂ := by
  let K : Set (OnePoint ℂ) := D.extφ p '' sphere (0 : ℂ) 1
  obtain ⟨u, hu_sp, rfl⟩ := hx
  have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sp
  have hcrit : D.extφ p u ∈ D.critGraph := D.extφ_mem_critGraph p hu
  obtain ⟨C⟩ := D.exists_criticalChart hcrit
  have hk0 : C.k = 0 := by
    by_contra hne
    have hpos : 0 < C.k := Nat.pos_of_ne_zero hne
    have hz : D.extφ p u ∈ D.zeroSet := by
      rw [← C.γ_zero]
      exact (C.mem_zeroSet_iff (mem_ball_self C.hR)).mpr ⟨hpos, rfl⟩
    have : u ∈ D.boundaryZeros p := ⟨hu, hz⟩
    rw [hempty] at this
    exact this
  have hρR : C.ρ = C.R := by rw [C.hρ, hk0]; norm_num
  let j0 : Fin (C.k + 2) := ⟨0, by omega⟩
  let j1 : Fin (C.k + 2) := ⟨1, by omega⟩
  obtain ⟨jp, _, hjp_pole, hjp_ang, _, _, _⟩ := D.extφ_criticalChart_circle p hu C
  let W : Set (OnePoint ℂ) := C.V
  have hW_crit : W ∩ D.critGraph ⊆ K := by
    intro y ⟨hyV, hy_crit⟩
    let ζ : ℂ := C.ζInv y
    have hζ_ball : ζ ∈ ball (0 : ℂ) C.R := C.mapsTo_inv hyV
    have hγζ : C.γ ζ = y := C.rightInvOn hyV
    obtain ⟨j, t, ht0, htR, hζ_ray⟩ :=
      (C.mem_critGraph_iff hcrit hζ_ball).mp (hγζ.symm ▸ hy_crit)
    have hray_eq := C.ray_of_k_eq_zero hk0 j t
    let s0 : ℝ := if j.1 = 0 then t else -t
    have hζ_s0 : ζ = (s0 : ℂ) := by
      rw [hζ_ray, hray_eq]
      by_cases hj0 : j.1 = 0 <;> simp [s0, hj0]
    let s : ℝ := if jp.1 = 0 then s0 else -s0
    have hs_lt : |s| < C.ρ := by
      rw [hρR]
      have : |s| = t := by
        simp only [s, s0]
        split_ifs <;> simp [abs_of_nonneg ht0]
      rwa [this]
    have hsec_s : sectorMap C.k jp (s : ℂ) = ζ := by
      rw [sectorMap_of_k_eq_zero hk0 jp, hζ_s0]
      by_cases hjp0 : jp.1 = 0 <;> simp [s, hjp0]
    have hreal := D.extφ_criticalChart_real_interval C jp hs_lt
    rw [hjp_pole, hjp_ang, hsec_s, hγζ] at hreal
    exact ⟨u * Complex.exp (Complex.I * ((2 * Real.pi / L p.1 * s : ℝ) : ℂ)),
      by rw [mem_sphere_zero_iff_norm, norm_mul, hu, one_mul, norm_exp_I_mul_ofReal], hreal⟩
  have hW_sub : W ⊆ D.U (C.pole j0) ∪ D.U (C.pole j1) ∪ K := by
    intro y hyV
    by_cases hyc : y ∈ D.critGraph
    · exact Or.inr (hW_crit ⟨hyV, hyc⟩)
    · left
      let ζ : ℂ := C.ζInv y
      have hζ_ball : ζ ∈ ball (0 : ℂ) C.R := C.mapsTo_inv hyV
      have hγζ : C.γ ζ = y := C.rightInvOn hyV
      rcases mem_ball_eq_ray_or_sectorMap C.hR C.hρ hζ_ball with
          ⟨j, t, ht0, htR, hray⟩ | ⟨j, w, hw_ball, hw_im, hsec⟩
      · exfalso
        exact hyc (hγζ ▸ (C.mem_critGraph_iff hcrit hζ_ball).mpr ⟨j, t, ht0, htR, hray⟩)
      · have hyU : y ∈ D.U (C.pole j) := by
          rw [← hγζ, ← hsec]; exact (C.sector_formula j w hw_ball hw_im).1
        have hj : j = j0 ∨ j = j1 := by
          have : j.1 < 2 := by omega
          by_cases h0 : j.1 = 0
          · left; exact Fin.ext h0
          · right; exact Fin.ext (show j.1 = 1 by omega)
        rcases hj with rfl | rfl
        · exact Or.inl hyU
        · exact Or.inr hyU
  refine ⟨C.pole j0, C.pole j1, W, C.isOpen_V, C.mem_V, hW_crit, hW_sub, ?_⟩
  intro y ⟨hyV, hyK⟩ q'
  constructor
  · intro hcl
    obtain ⟨z, hzW, hzU⟩ := _root_.mem_closure_iff.mp hcl W C.isOpen_V hyV
    have hzc : z ∉ K := fun hzK ↦ by
      obtain ⟨v, hv, rfl⟩ := hzK
      exact D.extφ_mem_critGraph p (mem_sphere_zero_iff_norm.mp hv) (mem_iUnion.mpr ⟨q', hzU⟩)
    rcases hW_sub hzW with (hz0 | hz1) | hzK
    · left
      by_contra hne
      exact Set.disjoint_left.mp (D.pairwise_disjoint hne) hzU hz0
    · right
      by_contra hne
      exact Set.disjoint_left.mp (D.pairwise_disjoint hne) hzU hz1
    · exact absurd hzK hzc
  · intro hq
    let ζ : ℂ := C.ζInv y
    have hζ_ball : ζ ∈ ball (0 : ℂ) C.R := C.mapsTo_inv hyV
    have hγζ : C.γ ζ = y := C.rightInvOn hyV
    have hy_crit : y ∈ D.critGraph := by
      obtain ⟨v, hv, rfl⟩ := hyK
      exact D.extφ_mem_critGraph p (mem_sphere_zero_iff_norm.mp hv)
    obtain ⟨j, t, ht0, htR, hray⟩ :=
      (C.mem_critGraph_iff hcrit hζ_ball).mp (hγζ.symm ▸ hy_crit)
    let s : ℝ := if j.1 = 0 then t else -t
    have hζ_s : ζ = (s : ℂ) := by
      rw [hray, C.ray_of_k_eq_zero hk0 j t]; by_cases hj0 : j.1 = 0 <;> simp [s, hj0]
    have hs_lt : |s| < C.ρ := by
      rw [hρR]; simp only [s]; split_ifs <;> simp [abs_of_nonneg ht0, htR]
    have hγ_cont : ContinuousAt C.γ (s : ℂ) :=
      C.mdiff_γ.continuousOn.continuousAt (isOpen_ball.mem_nhds (hζ_s ▸ hζ_ball))
    rw [_root_.mem_closure_iff]
    intro U hU hyU
    have hU_pre : C.γ ⁻¹' U ∈ 𝓝 (s : ℂ) :=
      hγ_cont.preimage_mem_nhds (by rw [← hζ_s, hγζ]; exact hU.mem_nhds hyU)
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hU_pre
    let δ : ℝ := min (ε / 2) ((C.ρ - |s|) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr hs_lt))
    rcases hq with rfl | rfl
    · let w : ℂ := (s : ℂ) + Complex.I * (δ : ℂ)
      have hw_ball : w ∈ ball (0 : ℂ) C.ρ := by
        rw [mem_ball_zero_iff]
        calc ‖(s : ℂ) + Complex.I * (δ : ℂ)‖
            ≤ ‖(s : ℂ)‖ + ‖Complex.I * (δ : ℂ)‖ := norm_add_le _ _
          _ = |s| + δ := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
          _ < C.ρ := by linarith [min_le_right (ε / 2) ((C.ρ - |s|) / 2)]
      have hw_im : 0 < w.im := by simp [w, hδ_pos]
      have hsec : sectorMap C.k j0 w = w := by simp [sectorMap_of_k_eq_zero hk0, j0]
      have hzU : C.γ w ∈ D.U (C.pole j0) := hsec ▸ (C.sector_formula j0 w hw_ball hw_im).1
      have hz_in : C.γ w ∈ U := hε_sub (by
        rw [mem_ball, dist_eq_norm]
        have : w - (s : ℂ) = Complex.I * (δ : ℂ) := by simp [w]
        rw [this, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hδ_pos]
        linarith [min_le_left (ε / 2) ((C.ρ - |s|) / 2)])
      exact ⟨C.γ w, hz_in, hzU⟩
    · let w : ℂ := (-s : ℂ) + Complex.I * (δ : ℂ)
      have hw_ball : w ∈ ball (0 : ℂ) C.ρ := by
        rw [mem_ball_zero_iff]
        calc ‖(-s : ℂ) + Complex.I * (δ : ℂ)‖
            ≤ ‖(-s : ℂ)‖ + ‖Complex.I * (δ : ℂ)‖ := norm_add_le _ _
          _ = |s| + δ := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
          _ < C.ρ := by linarith [min_le_right (ε / 2) ((C.ρ - |s|) / 2)]
      have hw_im : 0 < w.im := by simp [w, hδ_pos]
      have hsec : sectorMap C.k j1 w = -w := by simp [sectorMap_of_k_eq_zero hk0, j1]
      have hzU : C.γ (-w) ∈ D.U (C.pole j1) := hsec ▸ (C.sector_formula j1 w hw_ball hw_im).1
      have hz_in : C.γ (-w) ∈ U := hε_sub (by
        rw [mem_ball, dist_eq_norm]
        have : -w - (s : ℂ) = -(Complex.I * (δ : ℂ)) := by simp [w]
        rw [this, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hδ_pos]
        linarith [min_le_left (ε / 2) ((C.ρ - |s|) / 2)])
      exact ⟨C.γ (-w), hz_in, hzU⟩

/-- When `3 ≤ P.card`, every ring-domain boundary hits at least one zero of `q`. -/
theorem StrebelAtlas.nonempty_boundaryZeros {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    (hcard : 3 ≤ P.card) (p : P) : (D.boundaryZeros p).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  let K : Set (OnePoint ℂ) := D.extφ p '' sphere (0 : ℂ) 1
  have hK_conn : IsConnected K := isConnected_extφ_sphere D p
  have hK_sub_crit : K ⊆ D.critGraph := by
    rintro _ ⟨u, hu, rfl⟩; exact D.extφ_mem_critGraph p (mem_sphere_zero_iff_norm.mp hu)
  have hK_comp : IsCompact K :=
    (isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
      ((D.continuousOn_extφ p).mono sphere_subset_closedBall)
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hx0_mem : D.extφ p 1 ∈ K := ⟨1, by simp, rfl⟩
  obtain ⟨p₁, p₂, W₀, _, hx0_W₀, _, _, hW₀_cl⟩ :=
    regular_chart_local_nbhd D hempty hx0_mem
  let prop : OnePoint ℂ → Prop := fun y ↦
    ∀ q' : P, y ∈ closure (D.U q') ↔ q' = p₁ ∨ q' = p₂
  have hK_all : ∀ y ∈ K, prop y := by
    let U1 : Set (OnePoint ℂ) :=
      ⋃ (y : OnePoint ℂ) (hy : y ∈ K) (_ : prop y),
        (regular_chart_local_nbhd D hempty hy).choose_spec.choose_spec.choose
    let U2 : Set (OnePoint ℂ) :=
      ⋃ (y : OnePoint ℂ) (hy : y ∈ K) (_ : ¬ prop y),
        (regular_chart_local_nbhd D hempty hy).choose_spec.choose_spec.choose
    have hU1_open : IsOpen U1 :=
      isOpen_iUnion fun y ↦ isOpen_iUnion fun hy ↦ isOpen_iUnion fun _ ↦
        (regular_chart_local_nbhd D hempty hy).choose_spec.choose_spec.choose_spec.1
    have hU2_open : IsOpen U2 :=
      isOpen_iUnion fun y ↦ isOpen_iUnion fun hy ↦ isOpen_iUnion fun _ ↦
        (regular_chart_local_nbhd D hempty hy).choose_spec.choose_spec.choose_spec.1
    have hU1_prop : ∀ z ∈ K ∩ U1, prop z := by
      intro z ⟨hzK, hzU1⟩
      simp only [U1, mem_iUnion] at hzU1
      obtain ⟨y, hyK, hyP, hzW⟩ := hzU1
      have hspec := (regular_chart_local_nbhd D hempty hyK).choose_spec.choose_spec.choose_spec
      intro q'
      rw [hspec.2.2.2.2 z ⟨hzW, hzK⟩ q', ← hspec.2.2.2.2 y ⟨hspec.2.1, hyK⟩ q']
      exact hyP q'
    have hU2_nprop : ∀ z ∈ K ∩ U2, ¬ prop z := by
      intro z ⟨hzK, hzU2⟩ hzp
      simp only [U2, mem_iUnion] at hzU2
      obtain ⟨y, hyK, hyNP, hzW⟩ := hzU2
      have hspec := (regular_chart_local_nbhd D hempty hyK).choose_spec.choose_spec.choose_spec
      apply hyNP
      intro q'
      rw [hspec.2.2.2.2 y ⟨hspec.2.1, hyK⟩ q', ← hspec.2.2.2.2 z ⟨hzW, hzK⟩ q']
      exact hzp q'
    have hcov : K ⊆ U1 ∪ U2 := fun y hyK ↦ by
      have hmem := (regular_chart_local_nbhd D hempty hyK).choose_spec.choose_spec.choose_spec.2.1
      by_cases hp : prop y
      · exact Or.inl (mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hyK,
          mem_iUnion.mpr ⟨hp, hmem⟩⟩⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hyK,
          mem_iUnion.mpr ⟨hp, hmem⟩⟩⟩)
    have hdisj : K ∩ (U1 ∩ U2) = ∅ := by
      ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hzK, hz1, hz2⟩
      exact hU2_nprop z ⟨hzK, hz2⟩ (hU1_prop z ⟨hzK, hz1⟩)
    have hne1 : (K ∩ U1).Nonempty := by
      refine ⟨D.extφ p 1, hx0_mem, ?_⟩
      have hp0 : prop (D.extφ p 1) := hW₀_cl (D.extφ p 1) ⟨hx0_W₀, hx0_mem⟩
      exact mem_iUnion.mpr ⟨D.extφ p 1, mem_iUnion.mpr ⟨hx0_mem, mem_iUnion.mpr ⟨hp0,
        (regular_chart_local_nbhd D hempty hx0_mem).choose_spec.choose_spec.choose_spec.2.1⟩⟩⟩
    have hKU2_empty : K ∩ U2 = ∅ := by
      by_contra hne2
      have hne2' : (K ∩ U2).Nonempty := Set.nonempty_iff_ne_empty.mpr hne2
      have := hK_conn.2 U1 U2 hU1_open hU2_open hcov hne1 hne2'
      exact this.ne_empty hdisj
    intro y hyK
    rcases hcov hyK with hy1 | hy2
    · exact hU1_prop y ⟨hyK, hy1⟩
    · exfalso; exact (Set.eq_empty_iff_forall_notMem.mp hKU2_empty y) ⟨hyK, hy2⟩
  let W_all : Set (OnePoint ℂ) :=
    ⋃ (y : OnePoint ℂ) (hy : y ∈ K),
      (regular_chart_local_nbhd D hempty hy).choose_spec.choose_spec.choose
  have hW_all_open : IsOpen W_all :=
    isOpen_iUnion fun y ↦ isOpen_iUnion fun hy ↦
      (regular_chart_local_nbhd D hempty hy).choose_spec.choose_spec.choose_spec.1
  have hK_sub_W : K ⊆ W_all := fun y hy ↦
    mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy,
      (regular_chart_local_nbhd D hempty hy).choose_spec.choose_spec.choose_spec.2.1⟩⟩
  have hW_crit : W_all ∩ D.critGraph ⊆ K := by
    intro z ⟨hzW, hzc⟩
    simp only [W_all, mem_iUnion] at hzW
    obtain ⟨y, hyK, hzWy⟩ := hzW
    exact (regular_chart_local_nbhd D hempty hyK).choose_spec.choose_spec.choose_spec.2.2.1
      ⟨hzWy, hzc⟩
  have hW_sub_Ω : W_all ⊆ D.U p₁ ∪ D.U p₂ ∪ K := by
    intro z hzW
    simp only [W_all, mem_iUnion] at hzW
    obtain ⟨y, hyK, hzWy⟩ := hzW
    let hspec := (regular_chart_local_nbhd D hempty hyK).choose_spec.choose_spec.choose_spec
    let q1 := (regular_chart_local_nbhd D hempty hyK).choose
    let q2 := (regular_chart_local_nbhd D hempty hyK).choose_spec.choose
    have hq12 : ∀ q' : P, (q' = q1 ∨ q' = q2) ↔ (q' = p₁ ∨ q' = p₂) := fun q' ↦ by
      rw [← hspec.2.2.2.2 y ⟨hspec.2.1, hyK⟩ q']
      exact hK_all y hyK q'
    rcases hspec.2.2.2.1 hzWy with (hz1 | hz2) | hzK
    · rcases (hq12 q1).mp (Or.inl rfl) with h1 | h1
      · exact Or.inl (Or.inl (h1 ▸ hz1))
      · exact Or.inl (Or.inr (h1 ▸ hz1))
    · rcases (hq12 q2).mp (Or.inr rfl) with h2 | h2
      · exact Or.inl (Or.inl (h2 ▸ hz2))
      · exact Or.inl (Or.inr (h2 ▸ hz2))
    · exact Or.inr hzK
  have hKi_sub :
      ∀ pi : P, pi = p₁ ∨ pi = p₂ → D.extφ pi '' sphere (0 : ℂ) 1 ⊆ K := by
    intro pi hpi
    let Ki := D.extφ pi '' sphere (0 : ℂ) 1
    have hKi_conn : IsConnected Ki := isConnected_extφ_sphere D pi
    have hKi_crit : Ki ⊆ D.critGraph := by
      rintro _ ⟨u, hu, rfl⟩; exact D.extφ_mem_critGraph pi (mem_sphere_zero_iff_norm.mp hu)
    have hKi_hit : (Ki ∩ W_all).Nonempty := by
      have hx0_cl : D.extφ p 1 ∈ closure (D.U pi) := (hK_all _ hx0_mem pi).mpr hpi
      have hcl_sub : closure (D.U pi) ⊆ D.extφ pi '' closedBall (0 : ℂ) 1 := by
        have hcomp_i : IsCompact (D.extφ pi '' closedBall (0 : ℂ) 1) :=
          (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (D.continuousOn_extφ pi)
        refine hcomp_i.isClosed.closure_subset_iff.mpr fun x hxU ↦ ?_
        exact ⟨D.ψ pi x, ball_subset_closedBall (D.mapsTo_ψ pi hxU), by
          rw [D.extφ_of_mem_ball pi (D.mapsTo_ψ pi hxU), D.rightInvOn pi hxU]⟩
      obtain ⟨v, hv_cl, hv_eq⟩ := hcl_sub hx0_cl
      have hv_sp : v ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        by_contra hne
        have hlt : ‖v‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hv_cl) hne
        have hU : D.extφ p 1 ∈ D.U pi := by
          rw [← hv_eq, D.extφ_of_mem_ball pi (mem_ball_zero_iff.mpr hlt)]
          exact D.mapsTo_φ pi (mem_ball_zero_iff.mpr hlt)
        exact hK_sub_crit hx0_mem (mem_iUnion.mpr ⟨pi, hU⟩)
      exact ⟨D.extφ p 1, ⟨v, hv_sp, hv_eq⟩, hK_sub_W hx0_mem⟩
    have hcov_i : Ki ⊆ W_all ∪ Kᶜ := fun z hz ↦ by
      by_cases hzk : z ∈ K
      · exact Or.inl (hK_sub_W hzk)
      · exact Or.inr hzk
    have hdisj_i : Ki ∩ (W_all ∩ Kᶜ) = ∅ := by
      ext z; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hzi, hzW, hznk⟩
      exact hznk (hW_crit ⟨hzW, hKi_crit hzi⟩)
    have hKi_compl_empty : Ki ∩ Kᶜ = ∅ := by
      by_contra hne2
      have hne2' : (Ki ∩ Kᶜ).Nonempty := Set.nonempty_iff_ne_empty.mpr hne2
      have := hKi_conn.2 W_all Kᶜ hW_all_open hK_closed.isOpen_compl hcov_i hKi_hit hne2'
      exact this.ne_empty hdisj_i
    intro z hzi
    by_contra hznk
    exact (Set.eq_empty_iff_forall_notMem.mp hKi_compl_empty z) ⟨hzi, hznk⟩
  let Ω : Set (OnePoint ℂ) := D.U p₁ ∪ D.U p₂ ∪ K
  have hΩ_open : IsOpen Ω := by
    have hEq : Ω = D.U p₁ ∪ D.U p₂ ∪ W_all :=
      Subset.antisymm (union_subset_union_right _ hK_sub_W)
        (union_subset subset_union_left hW_sub_Ω)
    rw [hEq]
    exact ((D.isOpen_U p₁).union (D.isOpen_U p₂)).union hW_all_open
  have hΩ_closed : IsClosed Ω := by
    have hEq : Ω = (D.extφ p₁ '' closedBall (0 : ℂ) 1) ∪
        (D.extφ p₂ '' closedBall (0 : ℂ) 1) ∪ K := by
      refine Subset.antisymm ?_ ?_
      · refine union_subset (union_subset ?_ ?_) subset_union_right
        · intro x hx
          exact Or.inl (Or.inl ⟨D.ψ p₁ x, ball_subset_closedBall (D.mapsTo_ψ p₁ hx), by
            rw [D.extφ_of_mem_ball p₁ (D.mapsTo_ψ p₁ hx), D.rightInvOn p₁ hx]⟩)
        · intro x hx
          exact Or.inl (Or.inr ⟨D.ψ p₂ x, ball_subset_closedBall (D.mapsTo_ψ p₂ hx), by
            rw [D.extφ_of_mem_ball p₂ (D.mapsTo_ψ p₂ hx), D.rightInvOn p₂ hx]⟩)
      · refine union_subset (union_subset ?_ ?_) subset_union_right
        · rintro _ ⟨v, hv, rfl⟩
          by_cases hlt : ‖v‖ < 1
          · exact Or.inl (Or.inl (by
              rw [D.extφ_of_mem_ball p₁ (mem_ball_zero_iff.mpr hlt)]
              exact D.mapsTo_φ p₁ (mem_ball_zero_iff.mpr hlt)))
          · have h1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hv) (not_lt.mp hlt)
            exact Or.inr (hKi_sub p₁ (Or.inl rfl) ⟨v, mem_sphere_zero_iff_norm.mpr h1, rfl⟩)
        · rintro _ ⟨v, hv, rfl⟩
          by_cases hlt : ‖v‖ < 1
          · exact Or.inl (Or.inr (by
              rw [D.extφ_of_mem_ball p₂ (mem_ball_zero_iff.mpr hlt)]
              exact D.mapsTo_φ p₂ (mem_ball_zero_iff.mpr hlt)))
          · have h1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hv) (not_lt.mp hlt)
            exact Or.inr (hKi_sub p₂ (Or.inr rfl) ⟨v, mem_sphere_zero_iff_norm.mpr h1, rfl⟩)
    rw [hEq]
    have hc1 : IsCompact (D.extφ p₁ '' closedBall (0 : ℂ) 1) :=
      (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (D.continuousOn_extφ p₁)
    have hc2 : IsCompact (D.extφ p₂ '' closedBall (0 : ℂ) 1) :=
      (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (D.continuousOn_extφ p₂)
    exact ((hc1.union hc2).union hK_comp).isClosed
  have hΩ_ne : Ω.Nonempty := ⟨p₁.1, Or.inl (Or.inl (D.mem_U p₁))⟩
  have hΩ_univ : Ω = univ :=
    (isClopen_iff.mp ⟨hΩ_closed, hΩ_open⟩).resolve_left hΩ_ne.ne_empty
  classical
  have hsub_lt : ({p₁.1, p₂.1} : Finset (OnePoint ℂ)).card < P.card := by
    have hle : ({p₁.1, p₂.1} : Finset (OnePoint ℂ)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨x₃, hx₃P, hx₃_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub_lt
  let p₃ : P := ⟨x₃, hx₃P⟩
  have hp3_ne1 : p₃ ≠ p₁ := fun h ↦ hx₃_not (by
    have hx : x₃ = p₁.1 := congrArg Subtype.val h
    simp [hx])
  have hp3_ne2 : p₃ ≠ p₂ := fun h ↦ hx₃_not (by
    have hx : x₃ = p₂.1 := congrArg Subtype.val h
    simp [hx])
  have hx3_Ω : p₃.1 ∈ Ω := hΩ_univ ▸ mem_univ _
  rcases hx3_Ω with (h1 | h2) | hK
  · exact Set.disjoint_left.mp (D.pairwise_disjoint hp3_ne1) (D.mem_U p₃) h1
  · exact Set.disjoint_left.mp (D.pairwise_disjoint hp3_ne2) (D.mem_U p₃) h2
  · exact hK_sub_crit hK (mem_iUnion.mpr ⟨p₃, D.mem_U p₃⟩)

end TauCeti.RiemannSurface
