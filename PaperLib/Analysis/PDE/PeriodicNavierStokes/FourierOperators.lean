module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic

/-!
# Periodic Three-Dimensional Navier--Stokes Fourier Operators

Reusable Fourier-analytic infrastructure on `𝕋³ = (ℝ / 2πℤ)³` built on
`PeriodicBox.PeriodicBoxSobolev`: vector Sobolev spaces, canonical real-valued / mean-zero /
divergence-free subspaces, spectral `∇`, `curl`, `-Δ`, Biot--Savart recovery, Leray projection,
and concrete witnesses.

## Main declarations

* Torus and vector Sobolev spaces: `PeriodicNavierStokes.torusSides`,
  `PeriodicNavierStokes.VecSobolev`, `PeriodicNavierStokes.vecCoeff`,
  `PeriodicNavierStokes.ofComponents`, `PeriodicNavierStokes.vecSingle`,
  `PeriodicNavierStokes.hasSum_vecSobolev_norm_sq`,
  `PeriodicNavierStokes.vecSobolev_norm_sq_eq_tsum`,
  `PeriodicNavierStokes.hasSum_vecSobolev_inner`, `PeriodicNavierStokes.vecInclusion`,
  `PeriodicNavierStokes.vecSobolev_interpolation`, `PeriodicNavierStokes.IsRealValued`,
  `PeriodicNavierStokes.IsMeanZero`, `PeriodicNavierStokes.IsDivFree`.
* Spectral operators, negative Laplacian, and Biot--Savart: `PeriodicNavierStokes.spectralGrad`,
  `PeriodicNavierStokes.spectralCurl`, `PeriodicNavierStokes.spectralBiotSavart`,
  `PeriodicNavierStokes.vecNegLaplacian`,
  `PeriodicNavierStokes.norm_sq_spectralCurl_eq_sum_spectralGrad`,
  `PeriodicNavierStokes.norm_sq_le_two_mul_norm_sq_spectralCurl`,
  `PeriodicNavierStokes.spectralCurl_spectralCurl_coeff`,
  `PeriodicNavierStokes.spectralCurl_spectralBiotSavart`,
  `PeriodicNavierStokes.spectralBiotSavart_spectralCurl`,
  `PeriodicNavierStokes.vecNegLaplacian_coeff_eq_spectralCurl_spectralCurl`,
  `PeriodicNavierStokes.norm_sq_vecSobolev_le_four_mul_norm_sq_vecNegLaplacian`,
  `PeriodicNavierStokes.norm_sq_spectralCurl_eq_re_inner_vecNegLaplacian`.
* Leray projection: `PeriodicNavierStokes.lerayProj`, `PeriodicNavierStokes.norm_lerayProj_le`,
  `PeriodicNavierStokes.isMeanZero_lerayProj`, `PeriodicNavierStokes.isDivFree_lerayProj`,
  `PeriodicNavierStokes.isRealValued_lerayProj`, `PeriodicNavierStokes.lerayProj_eq_self`,
  `PeriodicNavierStokes.lerayProj_idem`, `PeriodicNavierStokes.inner_lerayProj_eq_left`,
  `PeriodicNavierStokes.inner_lerayProj_eq_right`.
* Concrete witnesses: `PeriodicNavierStokes.taylorGreenField`,
  `PeriodicNavierStokes.nonDivFreeField`, `PeriodicNavierStokes.nonzeroMeanField`,
  `PeriodicNavierStokes.nonRealField`.
-/

public section

noncomputable section

open PeriodicBox
open scoped InnerProductSpace

namespace PeriodicNavierStokes

/-! ### 1. Canonical 3D Torus Parameters and Vector Sobolev Spaces -/

section TorusAndVecSobolev

/-- Side lengths `2π` of the standard three-dimensional torus `𝕋³ = (ℝ / 2πℤ)³`. -/
def torusSides : Fin 3 → ℝ := fun _ ↦ 2 * Real.pi

theorem torusSides_def : torusSides = fun _ ↦ 2 * Real.pi := by rfl

@[simp, grind =] theorem torusSides_apply (j : Fin 3) : torusSides j = 2 * Real.pi := by rfl

/-- Each side length of the standard 3D torus is strictly positive. -/
theorem torusSides_pos (j : Fin 3) : 0 < torusSides j := by rw [torusSides_apply]; positivity

/-- The volume of the standard 3D torus `(0, 2π)³` is `(2π)³`. -/
theorem boxVol_torusSides : boxVol torusSides = (2 * Real.pi) ^ 3 := by
  rw [boxVol_eq_prod torusSides_pos]; simp [torusSides_apply, pow_three]

/-- Angular frequencies on `𝕋³ = (ℝ / 2πℤ)³` coincide with integer wavevector components. -/
@[simp, grind =] theorem freq_torusSides (k : Fin 3 → ℤ) (j : Fin 3) :
    freq torusSides k j = (k j : ℝ) := by
  rw [freq_of_pos (torusSides_pos j), torusSides_apply]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

/-- Squared Euclidean frequency on `𝕋³` equals `∑ j, (k j) ^ 2`. -/
theorem freqSq_torusSides (k : Fin 3 → ℤ) :
    freqSq torusSides k = ∑ j : Fin 3, (k j : ℝ) ^ 2 := by
  rw [freqSq_def]; exact Finset.sum_congr rfl fun j _ ↦ by rw [freq_torusSides]

/-- Every nonzero integer wavevector on `𝕋³` has `freqSq torusSides k ≥ 1`. -/
theorem one_le_freqSq_torusSides {k : Fin 3 → ℤ} (hk : k ≠ 0) : 1 ≤ freqSq torusSides k := by
  have hex : ∃ j : Fin 3, k j ≠ 0 := by
    by_contra hall; push Not at hall; exact hk (funext hall)
  obtain ⟨j, hj⟩ := hex
  have h1 : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by
    have hreal : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    nlinarith [sq_abs (k j : ℝ)]
  rw [freqSq_torusSides]
  exact h1.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (k i : ℝ)) (Finset.mem_univ j))

/-- For any nonzero mode `k` on `𝕋³`, `1 + |k|² ≤ 2 |k|²`. -/
theorem one_add_freqSq_le_two_mul {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    1 + freqSq torusSides k ≤ 2 * freqSq torusSides k := by linarith [one_le_freqSq_torusSides hk]

/-- The 3D complex vector periodic Sobolev Hilbert space `Hˢ(𝕋³; ℂ³)` with Euclidean `ℓ²` product
norm `‖u‖² = ∑ i, ‖u i‖²`. -/
abbrev VecSobolev (s : ℝ) : Type :=
  PiLp 2 (fun _ : Fin 3 ↦ PeriodicBoxSobolev torusSides s)

variable {s : ℝ}

/-- The `(k, i)`-th Fourier coefficient of a vector field `u : VecSobolev s`. -/
def vecCoeff (u : VecSobolev s) (k : Fin 3 → ℤ) (i : Fin 3) : ℂ := (u i).coeff k

theorem vecCoeff_def (u : VecSobolev s) (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff u k i = (u i).coeff k := by rfl

/-- Extensionality for `VecSobolev s` in terms of Fourier coefficients `vecCoeff`. -/
theorem vecSobolev_ext {u v : VecSobolev s}
    (h : ∀ k i, vecCoeff u k i = vecCoeff v k i) : u = v := by ext i k; exact h k i

@[simp, grind =] theorem vecCoeff_zero (s : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (0 : VecSobolev s) k i = 0 := by rfl

@[simp, grind =] theorem vecCoeff_add (u v : VecSobolev s) (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (u + v) k i = vecCoeff u k i + vecCoeff v k i := by rfl

@[simp, grind =] theorem vecCoeff_neg (u : VecSobolev s) (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (-u) k i = -vecCoeff u k i := by rfl

@[simp, grind =] theorem vecCoeff_sub (u v : VecSobolev s) (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (u - v) k i = vecCoeff u k i - vecCoeff v k i := by rfl

@[simp, grind =] theorem vecCoeff_smul (c : ℂ) (u : VecSobolev s) (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (c • u) k i = c * vecCoeff u k i := by rfl

@[simp, grind =] theorem vecCoeff_real_smul (r : ℝ) (u : VecSobolev s) (k : Fin 3 → ℤ)
    (i : Fin 3) : vecCoeff (r • u) k i = (r : ℂ) * vecCoeff u k i := by
  rw [vecCoeff_def]; exact real_smul_coeff r (u i) k

/-- Construct an element of `VecSobolev s` from component functions in
`PeriodicBoxSobolev torusSides s`. -/
def ofComponents (f : Fin 3 → PeriodicBoxSobolev torusSides s) : VecSobolev s :=
  (WithLp.equiv 2 (∀ _ : Fin 3, PeriodicBoxSobolev torusSides s)).symm f

theorem ofComponents_def (f : Fin 3 → PeriodicBoxSobolev torusSides s) :
    ofComponents f = (WithLp.equiv 2 (∀ _ : Fin 3, PeriodicBoxSobolev torusSides s)).symm f := by
  rfl

@[simp, grind =] theorem ofComponents_apply (f : Fin 3 → PeriodicBoxSobolev torusSides s)
    (i : Fin 3) : ofComponents f i = f i := by rfl

@[simp, grind =] theorem vecCoeff_ofComponents (f : Fin 3 → PeriodicBoxSobolev torusSides s)
    (k : Fin 3 → ℤ) (i : Fin 3) : vecCoeff (ofComponents f) k i = (f i).coeff k := by rfl

/-- Squared norm of a vector Sobolev field decomposes as the sum of squared component norms. -/
theorem vecSobolev_norm_sq_eq_sum (u : VecSobolev s) : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 ↦ PeriodicBoxSobolev torusSides s) u

/-- Single-mode vector Fourier monomial at mode `k` with vector amplitude `v : Fin 3 → ℂ`. -/
def vecSingle (s : ℝ) (k : Fin 3 → ℤ) (v : Fin 3 → ℂ) : VecSobolev s :=
  ofComponents fun i ↦ single torusSides s k (v i)

theorem vecSingle_def (s : ℝ) (k : Fin 3 → ℤ) (v : Fin 3 → ℂ) :
    vecSingle s k v = ofComponents fun i ↦ single torusSides s k (v i) := by rfl

@[simp, grind =] theorem vecCoeff_vecSingle (s : ℝ) (k : Fin 3 → ℤ) (v : Fin 3 → ℂ)
    (m : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (vecSingle s k v) m i = if m = k then v i else 0 := by simp [vecSingle_def]

/-- Squared Sobolev norm of the single-mode vector Fourier monomial `vecSingle s k v`. -/
theorem norm_sq_vecSingle (s : ℝ) (k : Fin 3 → ℤ) (v : Fin 3 → ℂ) :
    ‖vecSingle s k v‖ ^ 2 =
      (2 * Real.pi) ^ 3 * (1 + freqSq torusSides k) ^ s * ∑ i : Fin 3, ‖v i‖ ^ 2 := by
  rw [vecSobolev_norm_sq_eq_sum]
  simp only [vecSingle_def, ofComponents_apply, norm_single, mul_pow, normWeight_sq,
    boxVol_torusSides, Finset.mul_sum]

/-- Parseval identity for `VecSobolev s`:
`HasSum (fun k ↦ (2π)³ * (1 + |k|²) ^ s * ∑ i, ‖vecCoeff u k i‖²) (‖u‖²)`. -/
theorem hasSum_vecSobolev_norm_sq (u : VecSobolev s) :
    HasSum (fun k : Fin 3 → ℤ ↦
      (2 * Real.pi) ^ 3 * (1 + freqSq torusSides k) ^ s * ∑ i : Fin 3, ‖vecCoeff u k i‖ ^ 2)
      (‖u‖ ^ 2) := by
  rw [vecSobolev_norm_sq_eq_sum]
  refine (hasSum_sum (s := Finset.univ) fun i : Fin 3 ↦ fun _ ↦
    hasSum_norm_sq (u i)).congr_fun fun k ↦ ?_
  rw [boxVol_torusSides, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Parseval `tsum` formula for `VecSobolev s`. -/
theorem vecSobolev_norm_sq_eq_tsum (u : VecSobolev s) :
    ‖u‖ ^ 2 = ∑' k : Fin 3 → ℤ,
      (2 * Real.pi) ^ 3 * (1 + freqSq torusSides k) ^ s * ∑ i : Fin 3, ‖vecCoeff u k i‖ ^ 2 :=
  (hasSum_vecSobolev_norm_sq u).tsum_eq.symm

/-- Parseval inner-product identity for `VecSobolev s`:
`HasSum (fun k ↦ ((2π)³ * (1 + |k|²) ^ s : ℂ) * ∑ i, conj(û(k)_i) * v̂(k)_i) ⟪u, v⟫_ℂ`. -/
theorem hasSum_vecSobolev_inner (u v : VecSobolev s) :
    HasSum (fun k : Fin 3 → ℤ ↦
      (((2 * Real.pi) ^ 3 * (1 + freqSq torusSides k) ^ s : ℝ) : ℂ) *
        ∑ i : Fin 3, starRingEnd ℂ (vecCoeff u k i) * vecCoeff v k i)
      ⟪u, v⟫_ℂ := by
  rw [PiLp.inner_apply]
  refine (hasSum_sum (s := Finset.univ) fun i : Fin 3 ↦ fun _ ↦
    hasSum_inner (u i) (v i)).congr_fun fun k ↦ ?_
  rw [boxVol_torusSides, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [vecCoeff_def, vecCoeff_def, mul_assoc]

private theorem norm_ofComponents_le {r : ℝ} {f : Fin 3 → PeriodicBoxSobolev torusSides r}
    {u : VecSobolev s} (h : ∀ i, ‖f i‖ ≤ ‖u i‖) : ‖ofComponents f‖ ≤ ‖u‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [vecSobolev_norm_sq_eq_sum, vecSobolev_norm_sq_eq_sum]
    exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) 2

/-- Continuous inclusion `VecSobolev s →L[ℂ] VecSobolev r` for `r ≤ s`, acting componentwise. -/
def vecInclusion {r : ℝ} (hrs : r ≤ s) : VecSobolev s →L[ℂ] VecSobolev r :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ofComponents fun i ↦ inclusion hrs (u i)
      map_add' := fun u v ↦ vecSobolev_ext fun k i ↦ by simp [vecCoeff_def]
      map_smul' := fun c u ↦ vecSobolev_ext fun k i ↦ by simp [vecCoeff_def] }
    1 fun u ↦ by rw [one_mul]; exact norm_ofComponents_le fun i ↦ norm_inclusion_le hrs (u i)

theorem vecInclusion_def {r : ℝ} (hrs : r ≤ s) (u : VecSobolev s) :
    vecInclusion hrs u = ofComponents fun i ↦ inclusion hrs (u i) := by rfl

@[simp, grind =] theorem vecInclusion_apply {r : ℝ} (hrs : r ≤ s) (u : VecSobolev s) (i : Fin 3) :
    vecInclusion hrs u i = inclusion hrs (u i) := by rfl

@[simp, grind =] theorem vecInclusion_coeff {r : ℝ} (hrs : r ≤ s) (u : VecSobolev s)
    (k : Fin 3 → ℤ) (i : Fin 3) : vecCoeff (vecInclusion hrs u) k i = vecCoeff u k i := by
  simp [vecCoeff_def]

/-- The vector Sobolev inclusion `Hˢ → Hʳ` (`r ≤ s`) is a contraction. -/
theorem norm_vecInclusion_le {r : ℝ} (hrs : r ≤ s) (u : VecSobolev s) :
    ‖vecInclusion hrs u‖ ≤ ‖u‖ := norm_ofComponents_le fun i ↦ norm_inclusion_le hrs (u i)

@[simp] theorem vecInclusion_comp {q r : ℝ} (hqr : q ≤ r) (hrs : r ≤ s) (u : VecSobolev s) :
    vecInclusion hqr (vecInclusion hrs u) = vecInclusion (hqr.trans hrs) u :=
  vecSobolev_ext fun _ _ ↦ by simp

@[simp] theorem vecInclusion_rfl (u : VecSobolev s) : vecInclusion le_rfl u = u :=
  vecSobolev_ext fun _ _ ↦ by simp

private theorem rpow_sq_mul_rpow_sq {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ p * b ^ q) ^ 2 = (a ^ 2) ^ p * (b ^ 2) ^ q := by
  rw [mul_pow, ← Real.rpow_natCast (a ^ p) 2, ← Real.rpow_natCast (b ^ q) 2,
    ← Real.rpow_mul ha, ← Real.rpow_mul hb, ← Real.rpow_natCast a 2, ← Real.rpow_natCast b 2,
    ← Real.rpow_mul ha, ← Real.rpow_mul hb]
  simp [mul_comm]

/-- **Vector Sobolev interpolation inequality**: for `r ≤ t ≤ s` and `θ ∈ [0, 1]` with
`t = (1 - θ) r + θ s`, `‖u‖_{Hᵗ} ≤ ‖u‖_{Hʳ} ^ (1 - θ) * ‖u‖_{Hˢ} ^ θ`. -/
theorem vecSobolev_interpolation {r t θ : ℝ} (hrt : r ≤ t) (hts : t ≤ s)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : t = (1 - θ) * r + θ * s) (u : VecSobolev s) :
    ‖vecInclusion hts u‖ ≤ ‖vecInclusion (hrt.trans hts) u‖ ^ (1 - θ) * ‖u‖ ^ θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ0'
  · have htr : t = r := by linarith
    subst htr; simp
  rcases eq_or_lt_of_le hθ1 with rfl | hθ1'
  · have hts_eq : t = s := by linarith
    subst hts_eq; simp
  have hpq : (1 - θ)⁻¹.HolderConjugate θ⁻¹ :=
    Real.holderConjugate_iff.2 ⟨one_lt_inv_iff₀.2 ⟨by linarith, by linarith⟩, by
      rw [inv_inv, inv_inv]; ring⟩
  have hsum : ‖vecInclusion hts u‖ ^ 2 ≤
      (∑ i : Fin 3, ((‖inclusion (hrt.trans hts) (u i)‖ ^ 2) ^ (1 - θ)) ^ (1 - θ)⁻¹) ^ (1 - θ) *
      (∑ i : Fin 3, ((‖u i‖ ^ 2) ^ θ) ^ θ⁻¹) ^ θ := by
    rw [vecSobolev_norm_sq_eq_sum]
    have h2 := Real.inner_le_Lp_mul_Lq Finset.univ
      (fun i : Fin 3 ↦ (‖inclusion (hrt.trans hts) (u i)‖ ^ 2) ^ (1 - θ))
      (fun i : Fin 3 ↦ (‖u i‖ ^ 2) ^ θ) hpq
    simp only [abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _), one_div, inv_inv] at h2
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans h2
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (norm_interpolation hθ0 hθ1 ht (u i) (hrt.trans hts) hts) 2).trans_eq
      (rpow_sq_mul_rpow_sq (norm_nonneg _) (norm_nonneg _))
  have h1 (i : Fin 3) : ((‖inclusion (hrt.trans hts) (u i)‖ ^ 2) ^ (1 - θ)) ^ (1 - θ)⁻¹ =
      ‖inclusion (hrt.trans hts) (u i)‖ ^ 2 := by
    rw [← Real.rpow_mul (sq_nonneg _), mul_inv_cancel₀ (by linarith), Real.rpow_one]
  have h2 (i : Fin 3) : ((‖u i‖ ^ 2) ^ θ) ^ θ⁻¹ = ‖u i‖ ^ 2 := by
    rw [← Real.rpow_mul (sq_nonneg _), mul_inv_cancel₀ hθ0'.ne', Real.rpow_one]
  simp_rw [h1, h2, ← vecInclusion_apply (hrt.trans hts) u] at hsum
  rw [← vecSobolev_norm_sq_eq_sum (vecInclusion (hrt.trans hts) u),
    ← vecSobolev_norm_sq_eq_sum u, ← rpow_sq_mul_rpow_sq (norm_nonneg _) (norm_nonneg _)] at hsum
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsum

/-- A vector Sobolev field `u` is real-valued if `û(-k) = conj(û(k))` for all `k`. -/
def IsRealValued (u : VecSobolev s) : Prop :=
  ∀ k i, vecCoeff u (-k) i = starRingEnd ℂ (vecCoeff u k i)

theorem isRealValued_def (u : VecSobolev s) :
    IsRealValued u ↔ ∀ k i, vecCoeff u (-k) i = starRingEnd ℂ (vecCoeff u k i) := by rfl

@[simp, grind =] theorem isRealValued_iff (u : VecSobolev s) :
    IsRealValued u ↔ ∀ k i, vecCoeff u (-k) i = starRingEnd ℂ (vecCoeff u k i) := by rfl

/-- A vector Sobolev field `u` has mean zero if its zero-frequency mode vanishes. -/
def IsMeanZero (u : VecSobolev s) : Prop := ∀ i, vecCoeff u 0 i = 0

theorem isMeanZero_def (u : VecSobolev s) : IsMeanZero u ↔ ∀ i, vecCoeff u 0 i = 0 := by rfl

@[simp, grind =] theorem isMeanZero_iff (u : VecSobolev s) :
    IsMeanZero u ↔ ∀ i, vecCoeff u 0 i = 0 := by rfl

/-- A vector Sobolev field `u` is divergence-free if `k · û(k) = 0` for every mode `k ∈ ℤ³`. -/
def IsDivFree (u : VecSobolev s) : Prop :=
  ∀ k : Fin 3 → ℤ, ∑ j : Fin 3, ((k j : ℝ) : ℂ) * vecCoeff u k j = 0

theorem isDivFree_def (u : VecSobolev s) :
    IsDivFree u ↔ ∀ k : Fin 3 → ℤ, ∑ j : Fin 3, ((k j : ℝ) : ℂ) * vecCoeff u k j = 0 := by rfl

@[simp, grind =] theorem isDivFree_iff (u : VecSobolev s) :
    IsDivFree u ↔ ∀ k : Fin 3 → ℤ, ∑ j : Fin 3, ((k j : ℝ) : ℂ) * vecCoeff u k j = 0 := by rfl

theorem isRealValued_zero (s : ℝ) : IsRealValued (0 : VecSobolev s) := fun _ _ ↦ by simp

theorem IsRealValued.add {u v : VecSobolev s} (hu : IsRealValued u) (hv : IsRealValued v) :
    IsRealValued (u + v) := fun k i ↦ by simp [hu k i, hv k i]

theorem IsRealValued.neg {u : VecSobolev s} (hu : IsRealValued u) :
    IsRealValued (-u) := fun k i ↦ by simp [hu k i]

theorem IsRealValued.sub {u v : VecSobolev s} (hu : IsRealValued u) (hv : IsRealValued v) :
    IsRealValued (u - v) := fun k i ↦ by simp [hu k i, hv k i]

theorem IsRealValued.real_smul {u : VecSobolev s} (r : ℝ) (hu : IsRealValued u) :
    IsRealValued (r • u) := fun k i ↦ by simp [hu k i]

theorem IsRealValued.vecInclusion {r : ℝ} (hrs : r ≤ s) {u : VecSobolev s} (hu : IsRealValued u) :
    IsRealValued (vecInclusion hrs u) := fun k i ↦ by simp [hu k i]

theorem isMeanZero_zero (s : ℝ) : IsMeanZero (0 : VecSobolev s) := fun _ ↦ rfl

theorem IsMeanZero.add {u v : VecSobolev s} (hu : IsMeanZero u) (hv : IsMeanZero v) :
    IsMeanZero (u + v) := fun i ↦ by simp [hu i, hv i]

theorem IsMeanZero.neg {u : VecSobolev s} (hu : IsMeanZero u) :
    IsMeanZero (-u) := fun i ↦ by simp [hu i]

theorem IsMeanZero.sub {u v : VecSobolev s} (hu : IsMeanZero u) (hv : IsMeanZero v) :
    IsMeanZero (u - v) := fun i ↦ by simp [hu i, hv i]

theorem IsMeanZero.smul {u : VecSobolev s} (c : ℂ) (hu : IsMeanZero u) :
    IsMeanZero (c • u) := fun i ↦ by simp [hu i]

theorem IsMeanZero.real_smul {u : VecSobolev s} (r : ℝ) (hu : IsMeanZero u) :
    IsMeanZero (r • u) := fun i ↦ by simp [hu i]

theorem IsMeanZero.vecInclusion {r : ℝ} (hrs : r ≤ s) {u : VecSobolev s} (hu : IsMeanZero u) :
    IsMeanZero (vecInclusion hrs u) := fun i ↦ by simp [hu i]

theorem isDivFree_zero (s : ℝ) : IsDivFree (0 : VecSobolev s) := fun _ ↦ by simp

theorem IsDivFree.add {u v : VecSobolev s} (hu : IsDivFree u) (hv : IsDivFree v) :
    IsDivFree (u + v) := fun k ↦ by
  simp only [vecCoeff_add, mul_add, Finset.sum_add_distrib, hu k, hv k, add_zero]

theorem IsDivFree.neg {u : VecSobolev s} (hu : IsDivFree u) : IsDivFree (-u) := fun k ↦ by
  simp only [vecCoeff_neg, mul_neg, Finset.sum_neg_distrib, hu k, neg_zero]

theorem IsDivFree.sub {u v : VecSobolev s} (hu : IsDivFree u) (hv : IsDivFree v) :
    IsDivFree (u - v) := fun k ↦ by
  simp only [vecCoeff_sub, mul_sub, Finset.sum_sub_distrib, hu k, hv k, sub_zero]

private theorem sum_mul_const_mid (c : ℂ) (f g : Fin 3 → ℂ) :
    (∑ j : Fin 3, f j * (c * g j)) = c * ∑ j : Fin 3, f j * g j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem IsDivFree.smul {u : VecSobolev s} (c : ℂ) (hu : IsDivFree u) : IsDivFree (c • u) :=
  fun k ↦ by simp only [vecCoeff_smul, sum_mul_const_mid, hu k, mul_zero]

theorem IsDivFree.real_smul {u : VecSobolev s} (r : ℝ) (hu : IsDivFree u) :
    IsDivFree (r • u) :=
  fun k ↦ by simp only [vecCoeff_real_smul, sum_mul_const_mid, hu k, mul_zero]

theorem IsDivFree.vecInclusion {r : ℝ} (hrs : r ≤ s) {u : VecSobolev s} (hu : IsDivFree u) :
    IsDivFree (vecInclusion hrs u) := fun k ↦ by simp only [vecInclusion_coeff]; exact hu k

end TorusAndVecSobolev

/-! ### 2. Spectral Differential Operators, Negative Laplacian, Biot--Savart, and Leray -/

section SpectralOperators

variable {s : ℝ}

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private theorem freqSq_torusSides_ne_zero_complex {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    (freqSq torusSides k : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (lt_of_lt_of_le zero_lt_one (one_le_freqSq_torusSides hk)).ne'

private theorem rpow_sub_one_mul_freqSq_le (s : ℝ) (k : Fin 3 → ℤ) :
    (1 + freqSq torusSides k) ^ (s - 1) * freqSq torusSides k ≤ (1 + freqSq torusSides k) ^ s := by
  have hpos : 0 < 1 + freqSq torusSides k := by linarith [freqSq_nonneg torusSides k]
  conv_rhs => rw [show s = (s - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg hpos.le _)

private theorem rpow_add_one_le_two_mul_freqSq (s : ℝ) {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    (1 + freqSq torusSides k) ^ (s + 1) ≤
      2 * freqSq torusSides k * (1 + freqSq torusSides k) ^ s := by
  have hpos : 0 < 1 + freqSq torusSides k := by linarith [freqSq_nonneg torusSides k]
  rw [Real.rpow_add hpos, Real.rpow_one, mul_comm ((1 + freqSq torusSides k) ^ s)]
  exact mul_le_mul_of_nonneg_right (one_add_freqSq_le_two_mul hk) (Real.rpow_nonneg hpos.le _)

private theorem vecSobolev_norm_sq_le_of_modewise {t C : ℝ} {u : VecSobolev s} {v : VecSobolev t}
    (h : ∀ k, (1 + freqSq torusSides k) ^ t * ∑ i : Fin 3, ‖vecCoeff v k i‖ ^ 2 ≤
      C * ((1 + freqSq torusSides k) ^ s * ∑ i : Fin 3, ‖vecCoeff u k i‖ ^ 2)) :
    ‖v‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
  refine hasSum_le (fun k ↦ ?_) (hasSum_vecSobolev_norm_sq v)
    ((hasSum_vecSobolev_norm_sq u).mul_left C)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h k) (by positivity)).trans_eq (by ring)

private def mkFourierOp {t C : ℝ} (M : (Fin 3 → ℤ) → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (hadd : ∀ k v w i, M k (fun j ↦ v j + w j) i = M k v i + M k w i)
    (hsmul : ∀ k (c : ℂ) v i, M k (fun j ↦ c * v j) i = c * M k v i)
    (hC : 0 ≤ C)
    (hbound : ∀ k (v : Fin 3 → ℂ),
      (1 + freqSq torusSides k) ^ t * ∑ i : Fin 3, ‖M k v i‖ ^ 2 ≤
        C ^ 2 * ((1 + freqSq torusSides k) ^ s * ∑ i : Fin 3, ‖v i‖ ^ 2)) :
    VecSobolev s →L[ℂ] VecSobolev t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ofComponents fun i ↦
        { coeff := fun k ↦ M k (vecCoeff u k) i
          memℓp := by
            rw [memℓp_gen_iff (by norm_num)]
            refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
              ((hasSum_vecSobolev_norm_sq u).mul_left (C ^ 2)).summable
            simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
              Real.norm_of_nonneg (normWeight_nonneg _ _ _)]
            rw [mul_pow, normWeight_sq, boxVol_torusSides, mul_assoc]
            have hle := (mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun j ↦ ‖M k (vecCoeff u k) j‖ ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
              (Real.rpow_nonneg (by linarith [freqSq_nonneg torusSides k]) t)).trans
              (hbound k (vecCoeff u k))
            have hpi : (0 : ℝ) ≤ (2 * Real.pi) ^ 3 := by positivity
            exact (mul_le_mul_of_nonneg_left hle hpi).trans_eq (by ring) }
      map_add' := fun u v ↦ vecSobolev_ext fun k i ↦ hadd k (vecCoeff u k) (vecCoeff v k) i
      map_smul' := fun c u ↦ vecSobolev_ext fun k i ↦ hsmul k c (vecCoeff u k) i }
    C fun u ↦ (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 <|
      (vecSobolev_norm_sq_le_of_modewise fun k ↦ hbound k (vecCoeff u k)).trans_eq
        (mul_pow C ‖u‖ 2).symm

private theorem norm_mkFourierOp_le {t C : ℝ} {M : (Fin 3 → ℤ) → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {hadd : ∀ k v w i, M k (fun j ↦ v j + w j) i = M k v i + M k w i}
    {hsmul : ∀ k (c : ℂ) v i, M k (fun j ↦ c * v j) i = c * M k v i} {hC : 0 ≤ C}
    {hbound : ∀ k (v : Fin 3 → ℂ),
      (1 + freqSq torusSides k) ^ t * ∑ i : Fin 3, ‖M k v i‖ ^ 2 ≤
        C ^ 2 * ((1 + freqSq torusSides k) ^ s * ∑ i : Fin 3, ‖v i‖ ^ 2)}
    (u : VecSobolev s) : ‖mkFourierOp M hadd hsmul hC hbound u‖ ≤ C * ‖u‖ :=
  ((mkFourierOp M hadd hsmul hC hbound).le_opNorm u).trans <|
    mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hC _) (norm_nonneg u)

/-- The `j`-th spectral partial derivative `∂_j : VecSobolev s →L[ℂ] VecSobolev (s - 1)`,
multiplying mode `k` by `i k_j`. -/
def spectralGrad (j : Fin 3) : VecSobolev s →L[ℂ] VecSobolev (s - 1) :=
  mkFourierOp (fun k v i ↦ Complex.I * ((k j : ℝ) : ℂ) * v i)
    (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring) zero_le_one fun k v ↦ by
      rw [one_pow, one_mul]
      have hkj : (k j : ℝ) ^ 2 ≤ freqSq torusSides k := by
        rw [freqSq_torusSides]
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (k i : ℝ)) (Finset.mem_univ j)
      have hsum : (∑ i : Fin 3, ‖Complex.I * ((k j : ℝ) : ℂ) * v i‖ ^ 2) =
          (k j : ℝ) ^ 2 * ∑ i : Fin 3, ‖v i‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs]
      rw [hsum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hkj
        (Real.rpow_nonneg (by linarith [freqSq_nonneg torusSides k]) _)).trans
        (rpow_sub_one_mul_freqSq_le s k)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem spectralGrad_def (j : Fin 3) (u : VecSobolev s) (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (spectralGrad j u) k i = Complex.I * ((k j : ℝ) : ℂ) * vecCoeff u k i := by rfl

@[simp, grind =] theorem vecCoeff_spectralGrad (j : Fin 3) (u : VecSobolev s) (k : Fin 3 → ℤ)
    (i : Fin 3) :
    vecCoeff (spectralGrad j u) k i = Complex.I * ((k j : ℝ) : ℂ) * vecCoeff u k i := by rfl

/-- Each spectral partial derivative is a contraction `Hˢ → Hˢ⁻¹`. -/
theorem norm_spectralGrad_le (j : Fin 3) (u : VecSobolev s) : ‖spectralGrad j u‖ ≤ ‖u‖ :=
  (norm_mkFourierOp_le u).trans_eq (one_mul _)

theorem isRealValued_spectralGrad (j : Fin 3) {u : VecSobolev s} (hu : IsRealValued u) :
    IsRealValued (spectralGrad j u) := fun k i ↦ by simp [hu k i]

theorem isMeanZero_spectralGrad (j : Fin 3) (u : VecSobolev s) :
    IsMeanZero (spectralGrad j u) := fun i ↦ by simp

theorem isDivFree_spectralGrad (j : Fin 3) {u : VecSobolev s} (hu : IsDivFree u) :
    IsDivFree (spectralGrad j u) :=
  fun k ↦ by simp only [vecCoeff_spectralGrad, sum_mul_const_mid, hu k, mul_zero]

private def cross3 (a b : Fin 3 → ℂ) : Fin 3 → ℂ
  | ⟨0, _⟩ => a 1 * b 2 - a 2 * b 1
  | ⟨1, _⟩ => a 2 * b 0 - a 0 * b 2
  | ⟨2, _⟩ => a 0 * b 1 - a 1 * b 0

private theorem sum_norm_sq_cross3_real (k : Fin 3 → ℝ) (v : Fin 3 → ℂ) :
    (∑ i : Fin 3, ‖cross3 (fun j ↦ (k j : ℂ)) v i‖ ^ 2) +
      ‖∑ j : Fin 3, (k j : ℂ) * v j‖ ^ 2 =
    (∑ j : Fin 3, k j ^ 2) * ∑ j : Fin 3, ‖v j‖ ^ 2 := by
  simp only [Fin.sum_univ_three, cross3, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem sum_norm_sq_cross3_le (k : Fin 3 → ℝ) (v : Fin 3 → ℂ) :
    ∑ i : Fin 3, ‖cross3 (fun j ↦ (k j : ℂ)) v i‖ ^ 2 ≤
      (∑ j : Fin 3, k j ^ 2) * ∑ j : Fin 3, ‖v j‖ ^ 2 := by
  linarith [sum_norm_sq_cross3_real k v, sq_nonneg ‖∑ j : Fin 3, (k j : ℂ) * v j‖]

/-- The spectral curl operator `curl : VecSobolev s →L[ℂ] VecSobolev (s - 1)`, mapping mode `k`
to `i (k × û(k))`. -/
def spectralCurl : VecSobolev s →L[ℂ] VecSobolev (s - 1) :=
  mkFourierOp (fun k v i ↦ Complex.I * cross3 (fun j ↦ ((k j : ℝ) : ℂ)) v i)
    (fun _ _ _ i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> simp only [cross3] <;> ring)
    (fun _ _ _ i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> simp only [cross3] <;> ring)
    zero_le_one fun k v ↦ by
      rw [one_pow, one_mul]
      have hsum : (∑ i : Fin 3, ‖Complex.I * cross3 (fun j ↦ ((k j : ℝ) : ℂ)) v i‖ ^ 2) ≤
          freqSq torusSides k * ∑ j : Fin 3, ‖v j‖ ^ 2 := by
        rw [freqSq_torusSides]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by
          rw [norm_mul, Complex.norm_I, one_mul])) (sum_norm_sq_cross3_le (fun j ↦ (k j : ℝ)) v)
      exact ((mul_le_mul_of_nonneg_left hsum
        (Real.rpow_nonneg (by linarith [freqSq_nonneg torusSides k]) _)).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_right (rpow_sub_one_mul_freqSq_le s k)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem spectralCurl_def (u : VecSobolev s) (k : Fin 3 → ℤ) :
    vecCoeff (spectralCurl u) k 0 =
        Complex.I * (((k 1 : ℝ) : ℂ) * vecCoeff u k 2 - ((k 2 : ℝ) : ℂ) * vecCoeff u k 1) ∧
    vecCoeff (spectralCurl u) k 1 =
        Complex.I * (((k 2 : ℝ) : ℂ) * vecCoeff u k 0 - ((k 0 : ℝ) : ℂ) * vecCoeff u k 2) ∧
    vecCoeff (spectralCurl u) k 2 =
        Complex.I * (((k 0 : ℝ) : ℂ) * vecCoeff u k 1 - ((k 1 : ℝ) : ℂ) * vecCoeff u k 0) :=
  ⟨rfl, rfl, rfl⟩

@[simp, grind =] theorem vecCoeff_spectralCurl_zero (u : VecSobolev s) (k : Fin 3 → ℤ) :
    vecCoeff (spectralCurl u) k 0 =
      Complex.I * (((k 1 : ℝ) : ℂ) * vecCoeff u k 2 - ((k 2 : ℝ) : ℂ) * vecCoeff u k 1) :=
  (spectralCurl_def u k).1

@[simp, grind =] theorem vecCoeff_spectralCurl_one (u : VecSobolev s) (k : Fin 3 → ℤ) :
    vecCoeff (spectralCurl u) k 1 =
      Complex.I * (((k 2 : ℝ) : ℂ) * vecCoeff u k 0 - ((k 0 : ℝ) : ℂ) * vecCoeff u k 2) :=
  (spectralCurl_def u k).2.1

@[simp, grind =] theorem vecCoeff_spectralCurl_two (u : VecSobolev s) (k : Fin 3 → ℤ) :
    vecCoeff (spectralCurl u) k 2 =
      Complex.I * (((k 0 : ℝ) : ℂ) * vecCoeff u k 1 - ((k 1 : ℝ) : ℂ) * vecCoeff u k 0) :=
  (spectralCurl_def u k).2.2

/-- The spectral curl is a contraction `Hˢ → Hˢ⁻¹`. -/
theorem norm_spectralCurl_le (u : VecSobolev s) : ‖spectralCurl u‖ ≤ ‖u‖ :=
  (norm_mkFourierOp_le u).trans_eq (one_mul _)

/-- The spectral curl always has mean zero. -/
theorem isMeanZero_spectralCurl (u : VecSobolev s) : IsMeanZero (spectralCurl u) := fun i ↦ by
  rcases fin3_cases i with rfl | rfl | rfl <;> simp

/-- The spectral curl is always divergence-free (`div curl u = 0`). -/
theorem isDivFree_spectralCurl (u : VecSobolev s) : IsDivFree (spectralCurl u) := fun k ↦ by
  simp only [Fin.sum_univ_three, vecCoeff_spectralCurl_zero, vecCoeff_spectralCurl_one,
    vecCoeff_spectralCurl_two]; ring

/-- The spectral curl preserves real-valued vector fields. -/
theorem isRealValued_spectralCurl {u : VecSobolev s} (hu : IsRealValued u) :
    IsRealValued (spectralCurl u) := fun k i ↦ by
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [hu k 0, hu k 1, hu k 2] <;> ring

/-- Modewise Parseval identity for the curl of a divergence-free field:
`∑ i, ‖(curl u)̂(k)_i‖² = |k|² ∑ i, ‖û(k)_i‖²`. -/
theorem sum_norm_sq_vecCoeff_spectralCurl {u : VecSobolev s} (hu : IsDivFree u) (k : Fin 3 → ℤ) :
    ∑ i : Fin 3, ‖vecCoeff (spectralCurl u) k i‖ ^ 2 =
      freqSq torusSides k * ∑ i : Fin 3, ‖vecCoeff u k i‖ ^ 2 := by
  have h := sum_norm_sq_cross3_real (fun j ↦ (k j : ℝ)) (vecCoeff u k)
  rw [hu k, norm_zero, zero_pow two_ne_zero, add_zero, ← freqSq_torusSides] at h
  rw [← h]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖Complex.I * cross3 (fun j ↦ ((k j : ℝ) : ℂ)) (vecCoeff u k) i‖ ^ 2 = _
  rw [norm_mul, Complex.norm_I, one_mul]

/-- For a divergence-free field `u ∈ Hˢ`, `‖curl u‖_{Hˢ⁻¹}² = ∑ j, ‖∂_j u‖_{Hˢ⁻¹}²`. -/
theorem norm_sq_spectralCurl_eq_sum_spectralGrad {u : VecSobolev s} (hu : IsDivFree u) :
    ‖spectralCurl u‖ ^ 2 = ∑ j : Fin 3, ‖spectralGrad j u‖ ^ 2 := by
  refine (hasSum_vecSobolev_norm_sq (spectralCurl u)).unique <|
    (hasSum_sum (s := Finset.univ) fun j : Fin 3 ↦ fun _ ↦
      hasSum_vecSobolev_norm_sq (spectralGrad j u)).congr_fun fun k ↦ ?_
  rw [sum_norm_sq_vecCoeff_spectralCurl hu k, freqSq_torusSides, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : (∑ i : Fin 3, ‖vecCoeff (spectralGrad j u) k i‖ ^ 2) =
      (k j : ℝ) ^ 2 * ∑ i : Fin 3, ‖vecCoeff u k i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [vecCoeff_spectralGrad, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hinner]

/-- **Curl--Sobolev norm equivalence (lower bound)**: for any divergence-free, mean-zero field
`u ∈ Hˢ`, `‖u‖_{Hˢ}² ≤ 2 ‖curl u‖_{Hˢ⁻¹}²`. -/
theorem norm_sq_le_two_mul_norm_sq_spectralCurl {u : VecSobolev s}
    (hdiv : IsDivFree u) (hmean : IsMeanZero u) : ‖u‖ ^ 2 ≤ 2 * ‖spectralCurl u‖ ^ 2 :=
  vecSobolev_norm_sq_le_of_modewise fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Finset.sum_eq_zero fun i _ ↦ by simp [hmean i], mul_zero]
      simp only [freqSq_zero, add_zero, Real.one_rpow, one_mul]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · rw [sum_norm_sq_vecCoeff_spectralCurl hdiv k]
      have hpos : 0 < 1 + freqSq torusSides k := by linarith [freqSq_nonneg torusSides k]
      have hfac : (1 + freqSq torusSides k) ^ s ≤
          2 * ((1 + freqSq torusSides k) ^ (s - 1) * freqSq torusSides k) := by
        rw [show s = (s - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one, add_sub_cancel_right]
        exact (mul_le_mul_of_nonneg_left (one_add_freqSq_le_two_mul hk)
          (Real.rpow_nonneg hpos.le _)).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_right hfac (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq
        (by ring)

/-- Vector identity `curl (curl u) = -Δ u` in Fourier coordinates for divergence-free fields. -/
theorem spectralCurl_spectralCurl_coeff {u : VecSobolev s} (hdiv : IsDivFree u)
    (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (spectralCurl (spectralCurl u)) k i = (freqSq torusSides k : ℂ) * vecCoeff u k i := by
  have hk := hdiv k; simp only [Fin.sum_univ_three] at hk
  rw [freqSq_torusSides, Fin.sum_univ_three]; push_cast
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [vecCoeff_spectralCurl_zero, vecCoeff_spectralCurl_one, vecCoeff_spectralCurl_two] <;>
    ring_nf <;> simp only [Complex.I_sq]
  · linear_combination -((k 0 : ℝ) : ℂ) * hk
  · linear_combination -((k 1 : ℝ) : ℂ) * hk
  · linear_combination -((k 2 : ℝ) : ℂ) * hk

/-- The periodic Biot--Savart operator `K : VecSobolev s →L[ℂ] VecSobolev (s + 1)` recovering a
mean-zero divergence-free velocity from vorticity via mode `k ↦ i (k × ω̂(k)) / |k|²` (`k ≠ 0`). -/
def spectralBiotSavart : VecSobolev s →L[ℂ] VecSobolev (s + 1) :=
  mkFourierOp
    (fun k v i ↦ if k = 0 then 0
      else Complex.I * cross3 (fun j ↦ ((k j : ℝ) : ℂ)) v i / (freqSq torusSides k : ℂ))
    (fun k _ _ i ↦ by
      by_cases hk : k = 0
      · simp [hk]
      · rcases fin3_cases i with rfl | rfl | rfl <;> simp only [hk, ↓reduceIte, cross3] <;> ring)
    (fun k _ _ i ↦ by
      by_cases hk : k = 0
      · simp [hk]
      · rcases fin3_cases i with rfl | rfl | rfl <;> simp only [hk, ↓reduceIte, cross3] <;> ring)
    (Real.sqrt_nonneg 2) fun k v ↦ by
      rw [Real.sq_sqrt zero_le_two]; by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero,
          mul_zero, freqSq_zero, add_zero, Real.one_rpow, one_mul]
        exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      · have hfk : 0 < freqSq torusSides k :=
          lt_of_lt_of_le zero_lt_one (one_le_freqSq_torusSides hk)
        have hsum : (∑ i : Fin 3, ‖if k = 0 then 0 else Complex.I *
              cross3 (fun j ↦ ((k j : ℝ) : ℂ)) v i / (freqSq torusSides k : ℂ)‖ ^ 2) ≤
            (∑ j : Fin 3, ‖v j‖ ^ 2) / freqSq torusSides k := by
          have heq : (∑ i : Fin 3, ‖if k = 0 then 0 else Complex.I *
                cross3 (fun j ↦ ((k j : ℝ) : ℂ)) v i / (freqSq torusSides k : ℂ)‖ ^ 2) =
              (∑ i : Fin 3, ‖cross3 (fun j ↦ ((k j : ℝ) : ℂ)) v i‖ ^ 2) /
                freqSq torusSides k ^ 2 := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
            simp only [hk, ↓reduceIte, norm_div, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_of_nonneg (freqSq_nonneg torusSides k), div_pow]
          rw [heq, div_le_div_iff₀ (sq_pos_of_pos hfk) hfk]
          have hle := sum_norm_sq_cross3_le (fun j ↦ (k j : ℝ)) v
          rw [← freqSq_torusSides] at hle; nlinarith [hle, hfk]
        exact ((mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by linarith) _)).trans
          (mul_le_mul_of_nonneg_right (rpow_add_one_le_two_mul_freqSq s hk)
            (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hfk.le))).trans_eq
          (by field_simp [hfk.ne'])

theorem spectralBiotSavart_def (ω : VecSobolev s) (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (spectralBiotSavart ω) k i =
      if k = 0 then 0
      else vecCoeff (spectralCurl ω) k i / (freqSq torusSides k : ℂ) := by rfl

@[simp, grind =] theorem vecCoeff_spectralBiotSavart_zero_mode (ω : VecSobolev s) (i : Fin 3) :
    vecCoeff (spectralBiotSavart ω) 0 i = 0 := by simp [spectralBiotSavart_def]

theorem vecCoeff_spectralBiotSavart_eq (ω : VecSobolev s) {k : Fin 3 → ℤ} (hk : k ≠ 0)
    (i : Fin 3) :
    vecCoeff (spectralBiotSavart ω) k i =
      vecCoeff (spectralCurl ω) k i / (freqSq torusSides k : ℂ) := by
  simp [spectralBiotSavart_def, hk]

/-- The Biot--Savart operator satisfies `‖K ω‖_{Hˢ⁺¹} ≤ √2 ‖ω‖_{Hˢ}`. -/
theorem norm_spectralBiotSavart_le (ω : VecSobolev s) :
    ‖spectralBiotSavart ω‖ ≤ Real.sqrt 2 * ‖ω‖ := norm_mkFourierOp_le ω

theorem isMeanZero_spectralBiotSavart (ω : VecSobolev s) :
    IsMeanZero (spectralBiotSavart ω) := fun i ↦ vecCoeff_spectralBiotSavart_zero_mode ω i

theorem isDivFree_spectralBiotSavart (ω : VecSobolev s) : IsDivFree (spectralBiotSavart ω) := by
  intro k; by_cases hk : k = 0
  · subst hk; simp
  · simp_rw [vecCoeff_spectralBiotSavart_eq ω hk, mul_div_assoc', ← Finset.sum_div,
      isDivFree_spectralCurl ω k, zero_div]

theorem isRealValued_spectralBiotSavart {ω : VecSobolev s} (hω : IsRealValued ω) :
    IsRealValued (spectralBiotSavart ω) := by
  intro k i; by_cases hk : k = 0
  · subst hk; simp
  · rw [vecCoeff_spectralBiotSavart_eq ω (neg_ne_zero.2 hk) i,
      vecCoeff_spectralBiotSavart_eq ω hk i, map_div₀, Complex.conj_ofReal, freqSq_neg,
      isRealValued_spectralCurl hω k i]

/-- Left inverse identity: `curl (K ω) = ω` in Fourier coordinates for mean-zero, divergence-free
vorticity `ω`. -/
theorem spectralCurl_spectralBiotSavart_coeff {ω : VecSobolev s}
    (hmean : IsMeanZero ω) (hdiv : IsDivFree ω) (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (spectralCurl (spectralBiotSavart ω)) k i = vecCoeff ω k i := by
  by_cases hk : k = 0
  · subst hk; rw [isMeanZero_spectralCurl _ i, hmean i]
  · have hcurl : vecCoeff (spectralCurl (spectralBiotSavart ω)) k i =
        vecCoeff (spectralCurl (spectralCurl ω)) k i / (freqSq torusSides k : ℂ) := by
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp only [vecCoeff_spectralCurl_zero, vecCoeff_spectralCurl_one, vecCoeff_spectralCurl_two,
          vecCoeff_spectralBiotSavart_eq ω hk] <;> ring
    rw [hcurl, spectralCurl_spectralCurl_coeff hdiv k i,
      mul_div_cancel_left₀ _ (freqSq_torusSides_ne_zero_complex hk)]

/-- Right inverse identity: `K (curl u) = u` in Fourier coordinates for mean-zero, divergence-free
velocity `u`. -/
theorem spectralBiotSavart_spectralCurl_coeff {u : VecSobolev s}
    (hmean : IsMeanZero u) (hdiv : IsDivFree u) (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (spectralBiotSavart (spectralCurl u)) k i = vecCoeff u k i := by
  by_cases hk : k = 0
  · subst hk; rw [vecCoeff_spectralBiotSavart_zero_mode, hmean i]
  · rw [vecCoeff_spectralBiotSavart_eq _ hk i, spectralCurl_spectralCurl_coeff hdiv k i,
      mul_div_cancel_left₀ _ (freqSq_torusSides_ne_zero_complex hk)]

/-- `curl (K ω) = ω` as an equality in `VecSobolev s` (via `s + 1 - 1 = s`). -/
theorem spectralCurl_spectralBiotSavart {ω : VecSobolev s}
    (hmean : IsMeanZero ω) (hdiv : IsDivFree ω) :
    vecInclusion (by linarith : s ≤ s + 1 - 1) (spectralCurl (spectralBiotSavart ω)) = ω :=
  vecSobolev_ext fun k i ↦ by
    rw [vecInclusion_coeff]; exact spectralCurl_spectralBiotSavart_coeff hmean hdiv k i

/-- `K (curl u) = u` as an equality in `VecSobolev s` (via `s - 1 + 1 = s`). -/
theorem spectralBiotSavart_spectralCurl {u : VecSobolev s}
    (hmean : IsMeanZero u) (hdiv : IsDivFree u) :
    vecInclusion (by linarith : s ≤ s - 1 + 1) (spectralBiotSavart (spectralCurl u)) = u :=
  vecSobolev_ext fun k i ↦ by
    rw [vecInclusion_coeff]; exact spectralBiotSavart_spectralCurl_coeff hmean hdiv k i

/-- Componentwise negative periodic Laplacian `-Δ : VecSobolev (s + 2) →L[ℂ] VecSobolev s`,
multiplying mode `k` by `freqSq torusSides k`. -/
def vecNegLaplacian : VecSobolev (s + 2) →L[ℂ] VecSobolev s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ofComponents fun i ↦ negLaplacian torusSides s (u i)
      map_add' := fun u v ↦ vecSobolev_ext fun k i ↦ by simp [vecCoeff_def]
      map_smul' := fun c u ↦ vecSobolev_ext fun k i ↦ by simp [vecCoeff_def] }
    1 fun u ↦ by
      rw [one_mul]; exact norm_ofComponents_le fun i ↦ norm_negLaplacian_le torusSides s (u i)

theorem vecNegLaplacian_def (u : VecSobolev (s + 2)) :
    vecNegLaplacian u = ofComponents fun i ↦ negLaplacian torusSides s (u i) := by rfl

@[simp, grind =] theorem vecCoeff_vecNegLaplacian (u : VecSobolev (s + 2)) (k : Fin 3 → ℤ)
    (i : Fin 3) : vecCoeff (vecNegLaplacian u) k i = (freqSq torusSides k : ℂ) * vecCoeff u k i :=
  by simp [vecNegLaplacian_def, vecCoeff_def]

/-- The negative periodic vector Laplacian `-Δ : Hˢ⁺² → Hˢ` is a contraction. -/
theorem norm_vecNegLaplacian_le (u : VecSobolev (s + 2)) : ‖vecNegLaplacian u‖ ≤ ‖u‖ :=
  norm_ofComponents_le fun i ↦ norm_negLaplacian_le torusSides s (u i)

theorem isRealValued_vecNegLaplacian {u : VecSobolev (s + 2)} (hu : IsRealValued u) :
    IsRealValued (vecNegLaplacian u) := fun k i ↦ by simp [hu k i]

theorem isMeanZero_vecNegLaplacian (u : VecSobolev (s + 2)) :
    IsMeanZero (vecNegLaplacian u) := fun i ↦ by simp

theorem isDivFree_vecNegLaplacian {u : VecSobolev (s + 2)} (hu : IsDivFree u) :
    IsDivFree (vecNegLaplacian u) :=
  fun k ↦ by simp only [vecCoeff_vecNegLaplacian, sum_mul_const_mid, hu k, mul_zero]

/-- For a divergence-free field `u : VecSobolev (s + 2)`, `-Δ u` and `curl (curl u)` have
identical Fourier coefficients. -/
theorem vecNegLaplacian_coeff_eq_spectralCurl_spectralCurl {u : VecSobolev (s + 2)}
    (hdiv : IsDivFree u) (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (vecNegLaplacian u) k i = vecCoeff (spectralCurl (spectralCurl u)) k i := by
  rw [vecCoeff_vecNegLaplacian, spectralCurl_spectralCurl_coeff hdiv k i]

/-- Coercivity of `-Δ` on mean-zero fields: `‖u‖² ≤ 4 ‖-Δ u‖²` for `u : VecSobolev (s + 2)`. -/
theorem norm_sq_vecSobolev_le_four_mul_norm_sq_vecNegLaplacian {u : VecSobolev (s + 2)}
    (hmean : IsMeanZero u) : ‖u‖ ^ 2 ≤ 4 * ‖vecNegLaplacian u‖ ^ 2 :=
  vecSobolev_norm_sq_le_of_modewise fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Finset.sum_eq_zero fun i _ ↦ by simp [hmean i], mul_zero]
      simp only [freqSq_zero, add_zero, Real.one_rpow, one_mul]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · have hpos : 0 < 1 + freqSq torusSides k := by linarith [freqSq_nonneg torusSides k]
      have hfac : (1 + freqSq torusSides k) ^ (s + 2) ≤
          4 * ((1 + freqSq torusSides k) ^ s * freqSq torusSides k ^ 2) := by
        rw [Real.rpow_add hpos, Real.rpow_two]
        have hsq : (1 + freqSq torusSides k) ^ 2 ≤ 4 * freqSq torusSides k ^ 2 := by
          nlinarith [one_add_freqSq_le_two_mul hk, freqSq_nonneg torusSides k]
        exact (mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hpos.le _)).trans_eq (by ring)
      have hsum : (∑ i : Fin 3, ‖vecCoeff (vecNegLaplacian u) k i‖ ^ 2) =
          freqSq torusSides k ^ 2 * ∑ i : Fin 3, ‖vecCoeff u k i‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [vecCoeff_vecNegLaplacian, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (freqSq_nonneg torusSides k), mul_pow]
      rw [hsum]
      exact (mul_le_mul_of_nonneg_right hfac (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq
        (by ring)

/-- Integration by parts for curl and `-Δ`: for any divergence-free `u : VecSobolev (s + 2)`,
`‖curl u‖_{Hˢ}² = Re ⟪u, -Δ u⟫_{Hˢ}`. -/
theorem norm_sq_spectralCurl_eq_re_inner_vecNegLaplacian {u : VecSobolev (s + 2)}
    (hdiv : IsDivFree u) :
    ‖spectralCurl (vecInclusion (by linarith : s + 1 ≤ s + 2) u)‖ ^ 2 =
      (⟪vecInclusion (by linarith : s ≤ s + 2) u, vecNegLaplacian u⟫_ℂ).re := by
  refine (hasSum_vecSobolev_norm_sq
    (spectralCurl (vecInclusion (by linarith : s + 1 ≤ s + 2) u))).unique <|
    (Complex.reCLM.hasSum (hasSum_vecSobolev_inner (vecInclusion (by linarith : s ≤ s + 2) u)
      (vecNegLaplacian u))).congr_fun fun k ↦ ?_
  symm
  change ((((2 * Real.pi) ^ 3 * (1 + freqSq torusSides k) ^ s : ℝ) : ℂ) *
      ∑ i : Fin 3, starRingEnd ℂ (vecCoeff (vecInclusion (by linarith : s ≤ s + 2) u) k i) *
        vecCoeff (vecNegLaplacian u) k i).re = _
  rw [Complex.re_ofReal_mul, Complex.re_sum,
    sum_norm_sq_vecCoeff_spectralCurl (hdiv.vecInclusion _) k, add_sub_cancel_right]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [vecInclusion_coeff, vecCoeff_vecNegLaplacian, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

private def lerayMode (k : Fin 3 → ℤ) (v : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  if k = 0 then 0
  else v i - ((∑ j : Fin 3, ((k j : ℝ) : ℂ) * v j) / (freqSq torusSides k : ℂ)) *
    ((k i : ℝ) : ℂ)

private theorem sum_norm_sq_lerayMode_le (k : Fin 3 → ℤ) (v : Fin 3 → ℂ) :
    ∑ i : Fin 3, ‖lerayMode k v i‖ ^ 2 ≤ ∑ i : Fin 3, ‖v i‖ ^ 2 := by
  by_cases hk : k = 0
  · simp only [lerayMode, hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · set r : ℝ := freqSq torusSides k
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (one_le_freqSq_torusSides hk)
    set c : ℂ := (∑ j : Fin 3, ((k j : ℝ) : ℂ) * v j) / (r : ℂ)
    have hcr : c * (r : ℂ) = ∑ j : Fin 3, ((k j : ℝ) : ℂ) * v j :=
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hr_pos.ne')
    have hre : c.re * r = (k 0 : ℝ) * (v 0).re + (k 1 : ℝ) * (v 1).re + (k 2 : ℝ) * (v 2).re := by
      simpa [Fin.sum_univ_three] using congrArg Complex.re hcr
    have him : c.im * r = (k 0 : ℝ) * (v 0).im + (k 1 : ℝ) * (v 1).im + (k 2 : ℝ) * (v 2).im := by
      simpa [Fin.sum_univ_three] using congrArg Complex.im hcr
    have hr : r = (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2 := by
      rw [show r = freqSq torusSides k from rfl, freqSq_torusSides, Fin.sum_univ_three]
    have hpyth : (∑ i : Fin 3, ‖lerayMode k v i‖ ^ 2) + r * ‖c‖ ^ 2 = ∑ i : Fin 3, ‖v i‖ ^ 2 := by
      simp_rw [show ∀ i, lerayMode k v i = v i - c * ((k i : ℝ) : ℂ) from fun i ↦ by
        simp only [lerayMode, hk, ↓reduceIte, c, r]]
      simp only [Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      linear_combination 2 * c.re * hre + 2 * c.im * him - (c.re ^ 2 + c.im ^ 2) * hr
    nlinarith [sq_nonneg ‖c‖]

/-- The periodic Leray projection `ℙ : VecSobolev s →L[ℂ] VecSobolev s`, projecting orthogonally
onto mean-zero divergence-free fields via `0 ↦ 0` and
`k ↦ v̂(k) - ((k · v̂(k)) / |k|²) k` for `k ≠ 0`. -/
def lerayProj : VecSobolev s →L[ℂ] VecSobolev s :=
  mkFourierOp lerayMode
    (fun k _ _ i ↦ by
      by_cases hk : k = 0
      · simp [lerayMode, hk]
      · simp only [lerayMode, hk, ↓reduceIte, mul_add, Finset.sum_add_distrib, add_div, add_mul]
        ring)
    (fun k c v i ↦ by
      by_cases hk : k = 0
      · simp [lerayMode, hk]
      · simp only [lerayMode, hk, ↓reduceIte, sum_mul_const_mid]; ring)
    zero_le_one fun k v ↦ by
      rw [one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left (sum_norm_sq_lerayMode_le k v)
        (Real.rpow_nonneg (by linarith [freqSq_nonneg torusSides k]) _)

theorem lerayProj_def (u : VecSobolev s) (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (lerayProj u) k i =
      if k = 0 then 0
      else vecCoeff u k i -
        ((∑ j : Fin 3, ((k j : ℝ) : ℂ) * vecCoeff u k j) / (freqSq torusSides k : ℂ)) *
          ((k i : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem vecCoeff_lerayProj_zero_mode (u : VecSobolev s) (i : Fin 3) :
    vecCoeff (lerayProj u) 0 i = 0 := by simp [lerayProj_def]

theorem vecCoeff_lerayProj_of_ne_zero (u : VecSobolev s) {k : Fin 3 → ℤ} (hk : k ≠ 0) (i : Fin 3) :
    vecCoeff (lerayProj u) k i =
      vecCoeff u k i -
        ((∑ j : Fin 3, ((k j : ℝ) : ℂ) * vecCoeff u k j) / (freqSq torusSides k : ℂ)) *
          ((k i : ℝ) : ℂ) := by simp [lerayProj_def, hk]

/-- The Leray projection is a contraction on `VecSobolev s`. -/
theorem norm_lerayProj_le (u : VecSobolev s) : ‖lerayProj u‖ ≤ ‖u‖ :=
  (norm_mkFourierOp_le u).trans_eq (one_mul _)

/-- The Leray projection always outputs a mean-zero vector field. -/
theorem isMeanZero_lerayProj (u : VecSobolev s) : IsMeanZero (lerayProj u) :=
  fun i ↦ vecCoeff_lerayProj_zero_mode u i

/-- The Leray projection always outputs a divergence-free vector field. -/
theorem isDivFree_lerayProj (u : VecSobolev s) : IsDivFree (lerayProj u) := by
  intro k; by_cases hk : k = 0
  · subst hk; simp
  · have hsq : (∑ j : Fin 3, ((k j : ℝ) : ℂ) * ((k j : ℝ) : ℂ)) = (freqSq torusSides k : ℂ) := by
      rw [freqSq_torusSides]; push_cast; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [vecCoeff_lerayProj_of_ne_zero u hk, mul_sub, Finset.sum_sub_distrib,
      sum_mul_const_mid, hsq, div_mul_cancel₀ _ (freqSq_torusSides_ne_zero_complex hk), sub_self]

/-- The Leray projection preserves real-valued vector fields. -/
theorem isRealValued_lerayProj {u : VecSobolev s} (hu : IsRealValued u) :
    IsRealValued (lerayProj u) := by
  intro k i; by_cases hk : k = 0
  · subst hk; simp
  · rw [vecCoeff_lerayProj_of_ne_zero u (neg_ne_zero.2 hk) i,
      vecCoeff_lerayProj_of_ne_zero u hk i, map_sub, map_mul, map_div₀, map_sum,
      Complex.conj_ofReal, Complex.conj_ofReal, freqSq_neg, hu k i]
    have hsum : (∑ j : Fin 3, (((-k) j : ℝ) : ℂ) * vecCoeff u (-k) j) =
        -(∑ j : Fin 3, starRingEnd ℂ (((k j : ℝ) : ℂ) * vecCoeff u k j)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by simp [hu k j]
    rw [hsum]; simp [neg_div]

/-- The Leray projection fixes every mean-zero, divergence-free vector field. -/
theorem lerayProj_eq_self {u : VecSobolev s} (hmean : IsMeanZero u) (hdiv : IsDivFree u) :
    lerayProj u = u := vecSobolev_ext fun k i ↦ by
  by_cases hk : k = 0
  · subst hk; rw [vecCoeff_lerayProj_zero_mode, hmean i]
  · rw [vecCoeff_lerayProj_of_ne_zero u hk i, hdiv k, zero_div, zero_mul, sub_zero]

/-- The Leray projection is idempotent: `ℙ (ℙ u) = ℙ u`. -/
@[simp] theorem lerayProj_idem (u : VecSobolev s) : lerayProj (lerayProj u) = lerayProj u :=
  lerayProj_eq_self (isMeanZero_lerayProj u) (isDivFree_lerayProj u)

/-- Orthogonality of the Leray projection on the right: if `u` is mean-zero and divergence-free,
then `⟪u, ℙ v⟫_ℂ = ⟪u, v⟫_ℂ`. -/
theorem inner_lerayProj_eq_right {u : VecSobolev s} (hmean : IsMeanZero u) (hdiv : IsDivFree u)
    (v : VecSobolev s) : ⟪u, lerayProj v⟫_ℂ = ⟪u, v⟫_ℂ := by
  refine (hasSum_vecSobolev_inner u (lerayProj v)).unique
    ((hasSum_vecSobolev_inner u v).congr_fun fun k ↦ ?_)
  congr 1; by_cases hk : k = 0
  · subst hk; simp only [vecCoeff_lerayProj_zero_mode, mul_zero, Finset.sum_const_zero]
    exact (Finset.sum_eq_zero fun i _ ↦ by simp [hmean i]).symm
  · have hperp : (∑ i : Fin 3, starRingEnd ℂ (vecCoeff u k i) * ((k i : ℝ) : ℂ)) = 0 := by
      have hconj := congrArg (starRingEnd ℂ) (hdiv k)
      rw [map_sum, map_zero] at hconj
      exact (Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, Complex.conj_ofReal, mul_comm]).trans
        hconj
    simp only [vecCoeff_lerayProj_of_ne_zero v hk, mul_sub, Finset.sum_sub_distrib,
      sum_mul_const_mid, hperp, mul_zero, sub_zero]

/-- Orthogonality of the Leray projection on the left: if `u` is mean-zero and divergence-free,
then `⟪ℙ v, u⟫_ℂ = ⟪v, u⟫_ℂ`. -/
theorem inner_lerayProj_eq_left {u : VecSobolev s} (hmean : IsMeanZero u) (hdiv : IsDivFree u)
    (v : VecSobolev s) : ⟪lerayProj v, u⟫_ℂ = ⟪v, u⟫_ℂ := by
  rw [← inner_conj_symm (lerayProj v) u, inner_lerayProj_eq_right hmean hdiv v, inner_conj_symm]

/-! ### 3. Concrete Non-Vacuity and Counterexample Witnesses -/

private theorem isRealValued_symmPair (s : ℝ) {k : Fin 3 → ℤ} {v : Fin 3 → ℂ}
    (hv : ∀ i, starRingEnd ℂ (v i) = v i) :
    IsRealValued (vecSingle s k v + vecSingle s (-k) v) := fun m i ↦ by
  simp only [vecCoeff_add, vecCoeff_vecSingle, map_add, apply_ite (starRingEnd ℂ), map_zero, hv i,
    neg_eq_iff_eq_neg, neg_neg]
  exact add_comm _ _

private theorem isMeanZero_symmPair (s : ℝ) {k : Fin 3 → ℤ} (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    IsMeanZero (vecSingle s k v + vecSingle s (-k) v) := fun i ↦ by
  simp [hk.symm, (neg_ne_zero.2 hk).symm]

/-- Concrete nonzero, real-valued, mean-zero, divergence-free Taylor--Green shear mode
`2 cos(x₁ + x₂) (1, -1, 0)` in `VecSobolev s`. -/
def taylorGreenField (s : ℝ) : VecSobolev s :=
  vecSingle s ![1, 1, 0] ![1, -1, 0] + vecSingle s (-(![1, 1, 0] : Fin 3 → ℤ)) ![1, -1, 0]

theorem taylorGreenField_def (s : ℝ) : taylorGreenField s =
    vecSingle s ![1, 1, 0] ![1, -1, 0] + vecSingle s (-(![1, 1, 0] : Fin 3 → ℤ)) ![1, -1, 0] :=
  by rfl

theorem taylorGreenField_ne_zero (s : ℝ) : taylorGreenField s ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun u : VecSobolev s ↦ vecCoeff u ![1, 1, 0] 0) h
  simp [taylorGreenField_def] at h0

theorem isRealValued_taylorGreenField (s : ℝ) : IsRealValued (taylorGreenField s) :=
  isRealValued_symmPair s fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> simp

theorem isMeanZero_taylorGreenField (s : ℝ) : IsMeanZero (taylorGreenField s) :=
  isMeanZero_symmPair s (fun h ↦ by simpa using congrFun h 0) _

theorem isDivFree_taylorGreenField (s : ℝ) : IsDivFree (taylorGreenField s) := fun k ↦ by
  simp only [taylorGreenField_def, vecCoeff_add, vecCoeff_vecSingle, Fin.sum_univ_three]
  by_cases h1 : k = ![1, 1, 0]
  · subst h1; simp
  · by_cases h2 : k = -![1, 1, 0]
    · subst h2; simp
    · simp only [h1, h2, ↓reduceIte, add_zero, mul_zero]

/-- Concrete nonzero, real-valued, mean-zero gradient field `2 cos(x₁) (1, 0, 0)` in
`VecSobolev s` that is not divergence-free. -/
def nonDivFreeField (s : ℝ) : VecSobolev s :=
  vecSingle s ![1, 0, 0] ![1, 0, 0] + vecSingle s (-(![1, 0, 0] : Fin 3 → ℤ)) ![1, 0, 0]

theorem nonDivFreeField_def (s : ℝ) : nonDivFreeField s =
    vecSingle s ![1, 0, 0] ![1, 0, 0] + vecSingle s (-(![1, 0, 0] : Fin 3 → ℤ)) ![1, 0, 0] := by rfl

theorem nonDivFreeField_ne_zero (s : ℝ) : nonDivFreeField s ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun u : VecSobolev s ↦ vecCoeff u ![1, 0, 0] 0) h
  simp [nonDivFreeField_def] at h0

theorem isRealValued_nonDivFreeField (s : ℝ) : IsRealValued (nonDivFreeField s) :=
  isRealValued_symmPair s fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> simp

theorem isMeanZero_nonDivFreeField (s : ℝ) : IsMeanZero (nonDivFreeField s) :=
  isMeanZero_symmPair s (fun h ↦ by simpa using congrFun h 0) _

theorem not_isDivFree_nonDivFreeField (s : ℝ) : ¬ IsDivFree (nonDivFreeField s) := fun h ↦ by
  have h0 := h ![1, 0, 0]; simp [nonDivFreeField_def, Fin.sum_univ_three] at h0

/-- Concrete nonzero, real-valued constant field `(1, 0, 0)` in `VecSobolev s` with nonzero mean. -/
def nonzeroMeanField (s : ℝ) : VecSobolev s := vecSingle s 0 ![1, 0, 0]

theorem nonzeroMeanField_def (s : ℝ) : nonzeroMeanField s = vecSingle s 0 ![1, 0, 0] := by rfl

theorem nonzeroMeanField_ne_zero (s : ℝ) : nonzeroMeanField s ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun u : VecSobolev s ↦ vecCoeff u 0 0) h
  simp [nonzeroMeanField_def] at h0

theorem isRealValued_nonzeroMeanField (s : ℝ) : IsRealValued (nonzeroMeanField s) := fun k i ↦ by
  have hreal : starRingEnd ℂ ((![1, 0, 0] : Fin 3 → ℂ) i) = (![1, 0, 0] : Fin 3 → ℂ) i := by
    rcases fin3_cases i with rfl | rfl | rfl <;> simp
  simp [nonzeroMeanField_def, apply_ite (starRingEnd ℂ), hreal]

theorem not_isMeanZero_nonzeroMeanField (s : ℝ) : ¬ IsMeanZero (nonzeroMeanField s) := fun h ↦ by
  have h0 := h 0; simp [nonzeroMeanField_def] at h0

/-- Concrete purely imaginary constant field `(i, 0, 0)` in `VecSobolev s`, not real-valued. -/
def nonRealField (s : ℝ) : VecSobolev s := vecSingle s 0 ![Complex.I, 0, 0]

theorem nonRealField_def (s : ℝ) : nonRealField s = vecSingle s 0 ![Complex.I, 0, 0] := by rfl

theorem nonRealField_ne_zero (s : ℝ) : nonRealField s ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun u : VecSobolev s ↦ vecCoeff u 0 0) h
  simp [nonRealField_def] at h0

theorem not_isRealValued_nonRealField (s : ℝ) : ¬ IsRealValued (nonRealField s) := fun h ↦ by
  have h0 := congrArg Complex.im (h 0 0); simp [nonRealField_def] at h0; norm_num at h0

end SpectralOperators

end PeriodicNavierStokes
