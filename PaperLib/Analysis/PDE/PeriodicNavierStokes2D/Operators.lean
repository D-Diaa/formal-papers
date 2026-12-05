module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic
public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding

/-!
# Spectral Operators on Periodic Rectangular 2D Boxes

Foundational linear spectral operators for the two-dimensional incompressible Navier--Stokes
equations on an arbitrary periodic rectangular box `Ω = ∏_{j=0}^1 (0, L_j)` (`L : Fin 2 → ℝ`,
`∀ j, 0 < L j`), built on `PeriodicBox.PeriodicBoxSobolev` and `PeriodicBox.Embedding`. All
results are proved under standard Lean axioms.

## Main declarations

* Vector fields, spectral derivatives, and solenoidal predicates: `PeriodicVecField2D`,
  `vecField2D_ext`, `hasSum_vec2D_norm_sq`, `hasSum_vec2D_inner`, `inclusionVec2D`,
  `partialDeriv2D`, `conj_partialDeriv2D`, `IsRealVec2D`, `IsZeroMeanVec2D`,
  `IsDivFreeCoeff2D`, `IsSolenoidal2D`.
* Spectral Leray projector: `lerayProj2D` (`norm_lerayProj2D_le`, `lerayProj2D_idem`,
  `inner_lerayProj2D_left`, `isSolenoidal2D_lerayProj2D`, `lerayProj2D_eq_self`,
  `inclusionVec_lerayProj2D`, `re_inner_lerayProj2D_eq`).
* Stokes operators, Poincaré inequalities, and regularity lifts: `vecNegLaplacian2D`,
  `vecGradNormSq2D`, `norm_sq_h1_eq_l2_add_grad`, `re_inner_vecNegLaplacian2D_eq_gradNormSq`,
  `stokesLambdaOne2D`, `poincare_l2_le_grad2D`, `poincare_grad_le_laplacian2D`,
  `norm_sq_h2_le_l2_add_laplacian`, `norm_sq_h2_le_of_isZeroMeanVec2D`, `HasH2Reg2D`, `toH2`,
  `HasH1Reg2D`, `toH1`.
* Galerkin projections and lifts: `galerkinProj2D`, `galerkinLiftBound`, `galerkinLift2D`,
  `tendsto_galerkinProj2D`, `norm_sub_galerkinProj2D_le_tail`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology PeriodicBox
open scoped ENNReal InnerProductSpace

namespace PeriodicNavierStokes2D

/-! ### 1. 2D Vector Fields, Spectral Derivatives, and Solenoidal Predicates -/

section VectorFields
variable {L : Fin 2 → ℝ} {s t : ℝ}

/-- 2D Hilbert periodic Sobolev vector fields `Hˢ(Ω)² = WithLp 2 (Fin 2 → PeriodicBoxSobolev L s)`.
-/
abbrev PeriodicVecField2D (L : Fin 2 → ℝ) (s : ℝ) : Type _ :=
  WithLp 2 (Fin 2 → PeriodicBoxSobolev L s)

/-- Extensionality for `PeriodicVecField2D` by componentwise Fourier coefficients. -/
theorem vecField2D_ext {u v : PeriodicVecField2D L s}
    (h : ∀ i : Fin 2, ∀ k : Fin 2 → ℤ, (u i).coeff k = (v i).coeff k) : u = v := by
  ext i k; exact h i k

/-- Parseval series representation of `‖u‖²` on `PeriodicVecField2D L s`. -/
theorem hasSum_vec2D_norm_sq (u : PeriodicVecField2D L s) :
    HasSum (fun k : Fin 2 → ℤ ↦
      boxVol L * (1 + freqSq L k) ^ s * (‖(u 0).coeff k‖ ^ 2 + ‖(u 1).coeff k‖ ^ 2))
      (‖u‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  exact ((hasSum_norm_sq (u 0)).add (hasSum_norm_sq (u 1))).congr_fun fun _ ↦ by ring

/-- Parseval series representation of `⟪u, v⟫_ℂ` on `PeriodicVecField2D L s`. -/
theorem hasSum_vec2D_inner (u v : PeriodicVecField2D L s) :
    HasSum (fun k : Fin 2 → ℤ ↦
      ((boxVol L * (1 + freqSq L k) ^ s : ℝ) : ℂ) *
        (starRingEnd ℂ ((u 0).coeff k) * (v 0).coeff k +
          starRingEnd ℂ ((u 1).coeff k) * (v 1).coeff k))
      ⟪u, v⟫_ℂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  exact ((hasSum_inner (u 0) (v 0)).add (hasSum_inner (u 1) (v 1))).congr_fun fun _ ↦ by ring

/-- Componentwise Sobolev inclusion `Hˢ(Ω)² →L[ℂ] Hᵗ(Ω)²` for `t ≤ s`. -/
def inclusionVec2D {L : Fin 2 → ℝ} {t s : ℝ} (h : t ≤ s) :
    PeriodicVecField2D L s →L[ℂ] PeriodicVecField2D L t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ PeriodicBox.inclusion h (u i)
      map_add' := fun _ _ ↦ vecField2D_ext fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ vecField2D_ext fun _ _ ↦ by simp }
    1 fun u ↦ by
      rw [one_mul]; refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_inclusion_le h (u 0)) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_inclusion_le h (u 1)) 2)

theorem inclusionVec2D_def (h : t ≤ s) (u : PeriodicVecField2D L s) :
    inclusionVec2D h u = WithLp.toLp 2 fun i ↦ PeriodicBox.inclusion h (u i) := by rfl

@[simp] theorem inclusionVec2D_apply (h : t ≤ s) (u : PeriodicVecField2D L s) (i : Fin 2) :
    inclusionVec2D h u i = PeriodicBox.inclusion h (u i) := by rfl

theorem norm_inclusionVec2D_le (h : t ≤ s) (u : PeriodicVecField2D L s) :
    ‖inclusionVec2D h u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (inclusionVec2D h).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) u

theorem inclusionVec2D_injective (h : t ≤ s) : Function.Injective (inclusionVec2D (L := L) h) :=
  fun _ _ huv ↦ vecField2D_ext fun i k ↦ by
    simpa only [inclusionVec2D_apply, inclusion_coeff] using
      congrArg (fun w : PeriodicVecField2D L t ↦ (w i).coeff k) huv

theorem inclusionVec2D_comp {r : ℝ} (h₁ : r ≤ t) (h₂ : t ≤ s) (u : PeriodicVecField2D L s) :
    inclusionVec2D h₁ (inclusionVec2D h₂ u) = inclusionVec2D (h₁.trans h₂) u :=
  vecField2D_ext fun _ _ ↦ by simp

@[simp] theorem inclusionVec2D_refl (u : PeriodicVecField2D L s) :
    inclusionVec2D (L := L) (s := s) le_rfl u = u := vecField2D_ext fun _ _ ↦ by simp

private lemma partialDeriv2D_term_le (L : Fin 2 → ℝ) (j : Fin 2) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) (k : Fin 2 → ℤ) :
    boxVol L * (1 + freqSq L k) ^ s * ‖Complex.I * (freq L k j : ℂ) * u.coeff k‖ ^ 2 ≤
      boxVol L * (1 + freqSq L k) ^ (s + 1) * ‖u.coeff k‖ ^ 2 := by
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs]
  have h1 : freq L k j ^ 2 ≤ 1 + freqSq L k := by
    rw [freqSq_def]; exact (Finset.single_le_sum (fun i _ ↦ sq_nonneg (freq L k i))
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have h2 : (1 + freqSq L k) ^ (s + 1) = (1 + freqSq L k) ^ s * (1 + freqSq L k) := by
    rw [Real.rpow_add (by linarith [freqSq_nonneg L k]), Real.rpow_one]
  have hw : 0 ≤ boxVol L * (1 + freqSq L k) ^ s :=
    mul_nonneg (boxVol_pos L).le (Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) s)
  calc boxVol L * (1 + freqSq L k) ^ s * (freq L k j ^ 2 * ‖u.coeff k‖ ^ 2)
    _ ≤ boxVol L * (1 + freqSq L k) ^ s * ((1 + freqSq L k) * ‖u.coeff k‖ ^ 2) := by gcongr
    _ = boxVol L * (1 + freqSq L k) ^ (s + 1) * ‖u.coeff k‖ ^ 2 := by rw [h2]; ring

/-- Directional spectral partial derivative `∂_j : H^{s+1}(Ω) →L[ℂ] Hˢ(Ω)`. -/
def partialDeriv2D (L : Fin 2 → ℝ) (j : Fin 2) (s : ℝ) :
    PeriodicBoxSobolev L (s + 1) →L[ℂ] PeriodicBoxSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ Complex.I * (freq L k j : ℂ) * u.coeff k, by
        rw [memℓp_gen_iff (by norm_num)]
        refine (hasSum_norm_sq u).summable.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
          Real.norm_of_nonneg (normWeight_nonneg L s k), mul_pow, normWeight_sq] using
          partialDeriv2D_term_le L j s u k⟩
      map_add' := fun _ _ ↦ by ext k; simp; ring
      map_smul' := fun _ _ ↦ by ext k; simp; ring }
    1 fun u ↦ by
      rw [one_mul]; refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq _) (hasSum_norm_sq u)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; exact partialDeriv2D_term_le L j s u k

theorem partialDeriv2D_def (L : Fin 2 → ℝ) (j : Fin 2) (s : ℝ) (u : PeriodicBoxSobolev L (s + 1)) :
    (partialDeriv2D L j s u).coeff = fun k ↦ Complex.I * (freq L k j : ℂ) * u.coeff k := by rfl

@[simp, grind =] theorem partialDeriv2D_coeff (L : Fin 2 → ℝ) (j : Fin 2) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) (k : Fin 2 → ℤ) :
    (partialDeriv2D L j s u).coeff k = Complex.I * (freq L k j : ℂ) * u.coeff k := by rfl

theorem norm_partialDeriv2D_le (L : Fin 2 → ℝ) (j : Fin 2) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) : ‖partialDeriv2D L j s u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (partialDeriv2D L j s).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) u

/-- Complex conjugation commutes with the spectral partial derivative `partialDeriv2D`. -/
theorem conj_partialDeriv2D (L : Fin 2 → ℝ) (j : Fin 2) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) :
    PeriodicBox.conj (partialDeriv2D L j s u) = partialDeriv2D L j s (PeriodicBox.conj u) := by
  ext k; simp [conj_coeff, freq_neg]

/-- Reality symmetry for a 2D periodic vector field: `conj (u i) = u i` for `i : Fin 2`. -/
def IsRealVec2D (u : PeriodicVecField2D L s) : Prop := ∀ i : Fin 2, PeriodicBox.conj (u i) = u i

theorem isRealVec2D_iff_conj (u : PeriodicVecField2D L s) :
    IsRealVec2D u ↔ ∀ i : Fin 2, PeriodicBox.conj (u i) = u i := by rfl

@[simp, grind =] theorem isRealVec2D_iff (u : PeriodicVecField2D L s) :
    IsRealVec2D u ↔ ∀ i : Fin 2, ∀ k : Fin 2 → ℤ,
      (u i).coeff (-k) = starRingEnd ℂ ((u i).coeff k) :=
  forall_congr' fun i ↦ by
    rw [PeriodicBoxSobolev.ext_iff, funext_iff]; refine forall_congr' fun k ↦ ?_
    rw [conj_coeff]; exact ⟨fun h ↦ by simpa using congrArg (starRingEnd ℂ) h,
      fun h ↦ by simpa using congrArg (starRingEnd ℂ) h⟩

theorem isRealVec2D_zero : IsRealVec2D (0 : PeriodicVecField2D L s) :=
  (isRealVec2D_iff _).2 fun _ _ ↦ by simp

theorem IsRealVec2D.add {u v : PeriodicVecField2D L s} (hu : IsRealVec2D u) (hv : IsRealVec2D v) :
    IsRealVec2D (u + v) := fun i ↦ by rw [PiLp.add_apply, conj_add, hu i, hv i]

theorem IsRealVec2D.neg {u : PeriodicVecField2D L s} (hu : IsRealVec2D u) : IsRealVec2D (-u) :=
  (isRealVec2D_iff _).2 fun i k ↦ by simp [(isRealVec2D_iff _).1 hu i k]

theorem IsRealVec2D.sub {u v : PeriodicVecField2D L s} (hu : IsRealVec2D u) (hv : IsRealVec2D v) :
    IsRealVec2D (u - v) := by simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem IsRealVec2D.smul_real {u : PeriodicVecField2D L s} (hu : IsRealVec2D u) (c : ℝ) :
    IsRealVec2D (c • u) := (isRealVec2D_iff _).2 fun i k ↦ by simp [(isRealVec2D_iff _).1 hu i k]

theorem IsRealVec2D.inclusionVec {u : PeriodicVecField2D L s} (hu : IsRealVec2D u) (h : t ≤ s) :
    IsRealVec2D (inclusionVec2D h u) :=
  (isRealVec2D_iff _).2 fun i k ↦ by simpa using (isRealVec2D_iff _).1 hu i k

/-- Zero spatial mean for a 2D periodic vector field: `(u 0).coeff 0 = 0 ∧ (u 1).coeff 0 = 0`. -/
def IsZeroMeanVec2D (u : PeriodicVecField2D L s) : Prop := (u 0).coeff 0 = 0 ∧ (u 1).coeff 0 = 0

@[simp, grind =] theorem isZeroMeanVec2D_iff (u : PeriodicVecField2D L s) :
    IsZeroMeanVec2D u ↔ (u 0).coeff 0 = 0 ∧ (u 1).coeff 0 = 0 := by rfl

theorem isZeroMeanVec2D_zero : IsZeroMeanVec2D (0 : PeriodicVecField2D L s) := ⟨by simp, by simp⟩

theorem IsZeroMeanVec2D.add {u v : PeriodicVecField2D L s}
    (hu : IsZeroMeanVec2D u) (hv : IsZeroMeanVec2D v) : IsZeroMeanVec2D (u + v) :=
  ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩

theorem IsZeroMeanVec2D.neg {u : PeriodicVecField2D L s} (hu : IsZeroMeanVec2D u) :
    IsZeroMeanVec2D (-u) := ⟨by simp [hu.1], by simp [hu.2]⟩

theorem IsZeroMeanVec2D.sub {u v : PeriodicVecField2D L s}
    (hu : IsZeroMeanVec2D u) (hv : IsZeroMeanVec2D v) : IsZeroMeanVec2D (u - v) :=
  ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩

theorem IsZeroMeanVec2D.smul {u : PeriodicVecField2D L s} (hu : IsZeroMeanVec2D u) (c : ℂ) :
    IsZeroMeanVec2D (c • u) := ⟨by simp [hu.1], by simp [hu.2]⟩

theorem IsZeroMeanVec2D.smul_real {u : PeriodicVecField2D L s} (hu : IsZeroMeanVec2D u) (c : ℝ) :
    IsZeroMeanVec2D (c • u) := by rw [show c • u = (c : ℂ) • u from rfl]; exact hu.smul c

theorem IsZeroMeanVec2D.inclusionVec {u : PeriodicVecField2D L s} (hu : IsZeroMeanVec2D u)
    (h : t ≤ s) : IsZeroMeanVec2D (inclusionVec2D h u) := ⟨by simpa using hu.1, by simpa using hu.2⟩

/-- Weak (Fourier-mode) divergence-free condition at arbitrary Sobolev regularity `s : ℝ`. -/
def IsDivFreeCoeff2D (u : PeriodicVecField2D L s) : Prop :=
  ∀ k : Fin 2 → ℤ, (freq L k 0 : ℂ) * (u 0).coeff k + (freq L k 1 : ℂ) * (u 1).coeff k = 0

@[simp, grind =] theorem isDivFreeCoeff2D_iff (u : PeriodicVecField2D L s) :
    IsDivFreeCoeff2D u ↔ ∀ k : Fin 2 → ℤ,
      (freq L k 0 : ℂ) * (u 0).coeff k + (freq L k 1 : ℂ) * (u 1).coeff k = 0 := by rfl

/-- At regularity `s + 1`, `IsDivFreeCoeff2D u` is equivalent to `∂₀ u₀ + ∂₁ u₁ = 0`. -/
theorem isDivFreeCoeff2D_iff_sum_partialDeriv (u : PeriodicVecField2D L (s + 1)) :
    IsDivFreeCoeff2D u ↔ partialDeriv2D L 0 s (u 0) + partialDeriv2D L 1 s (u 1) = 0 := by
  rw [PeriodicBoxSobolev.ext_iff, funext_iff]; refine forall_congr' fun k ↦ ?_
  simp only [add_coeff, partialDeriv2D_coeff, zero_coeff]
  rw [show Complex.I * (freq L k 0 : ℂ) * (u 0).coeff k +
      Complex.I * (freq L k 1 : ℂ) * (u 1).coeff k =
      Complex.I * ((freq L k 0 : ℂ) * (u 0).coeff k + (freq L k 1 : ℂ) * (u 1).coeff k) by ring,
    mul_eq_zero, or_iff_right Complex.I_ne_zero]

theorem isDivFreeCoeff2D_zero : IsDivFreeCoeff2D (0 : PeriodicVecField2D L s) := fun _ ↦ by simp

theorem IsDivFreeCoeff2D.add {u v : PeriodicVecField2D L s}
    (hu : IsDivFreeCoeff2D u) (hv : IsDivFreeCoeff2D v) : IsDivFreeCoeff2D (u + v) := fun k ↦ by
  simp only [PiLp.add_apply, add_coeff]; linear_combination hu k + hv k

theorem IsDivFreeCoeff2D.neg {u : PeriodicVecField2D L s} (hu : IsDivFreeCoeff2D u) :
    IsDivFreeCoeff2D (-u) := fun k ↦ by
  simp only [PiLp.neg_apply, neg_coeff]; linear_combination -hu k

theorem IsDivFreeCoeff2D.sub {u v : PeriodicVecField2D L s}
    (hu : IsDivFreeCoeff2D u) (hv : IsDivFreeCoeff2D v) : IsDivFreeCoeff2D (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem IsDivFreeCoeff2D.smul {u : PeriodicVecField2D L s} (hu : IsDivFreeCoeff2D u) (c : ℂ) :
    IsDivFreeCoeff2D (c • u) := fun k ↦ by
  simp only [PiLp.smul_apply, smul_coeff]; linear_combination c * hu k

theorem IsDivFreeCoeff2D.smul_real {u : PeriodicVecField2D L s} (hu : IsDivFreeCoeff2D u) (c : ℝ) :
    IsDivFreeCoeff2D (c • u) := by rw [show c • u = (c : ℂ) • u from rfl]; exact hu.smul c

theorem IsDivFreeCoeff2D.inclusionVec {u : PeriodicVecField2D L s}
    (hu : IsDivFreeCoeff2D u) (h : t ≤ s) : IsDivFreeCoeff2D (inclusionVec2D h u) :=
  fun k ↦ by simpa using hu k

/-- Solenoidal 2D periodic vector field: real-valued, zero spatial mean, and divergence-free. -/
def IsSolenoidal2D (u : PeriodicVecField2D L s) : Prop :=
  IsRealVec2D u ∧ IsZeroMeanVec2D u ∧ IsDivFreeCoeff2D u

@[simp, grind =] theorem isSolenoidal2D_iff (u : PeriodicVecField2D L s) :
    IsSolenoidal2D u ↔ IsRealVec2D u ∧ IsZeroMeanVec2D u ∧ IsDivFreeCoeff2D u := by rfl

theorem isSolenoidal2D_zero : IsSolenoidal2D (0 : PeriodicVecField2D L s) :=
  ⟨isRealVec2D_zero, isZeroMeanVec2D_zero, isDivFreeCoeff2D_zero⟩

theorem IsSolenoidal2D.add {u v : PeriodicVecField2D L s}
    (hu : IsSolenoidal2D u) (hv : IsSolenoidal2D v) : IsSolenoidal2D (u + v) :=
  ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, hu.2.2.add hv.2.2⟩

theorem IsSolenoidal2D.neg {u : PeriodicVecField2D L s} (hu : IsSolenoidal2D u) :
    IsSolenoidal2D (-u) := ⟨hu.1.neg, hu.2.1.neg, hu.2.2.neg⟩

theorem IsSolenoidal2D.sub {u v : PeriodicVecField2D L s}
    (hu : IsSolenoidal2D u) (hv : IsSolenoidal2D v) : IsSolenoidal2D (u - v) :=
  ⟨hu.1.sub hv.1, hu.2.1.sub hv.2.1, hu.2.2.sub hv.2.2⟩

theorem IsSolenoidal2D.smul_real {u : PeriodicVecField2D L s} (hu : IsSolenoidal2D u) (c : ℝ) :
    IsSolenoidal2D (c • u) := ⟨hu.1.smul_real c, hu.2.1.smul_real c, hu.2.2.smul_real c⟩

theorem IsSolenoidal2D.inclusionVec {u : PeriodicVecField2D L s}
    (hu : IsSolenoidal2D u) (h : t ≤ s) : IsSolenoidal2D (inclusionVec2D h u) :=
  ⟨hu.1.inclusionVec h, hu.2.1.inclusionVec h, hu.2.2.inclusionVec h⟩

end VectorFields

/-! ### 2. Spectral Leray Projector (`lerayProj2D`) -/

section LerayProjector
variable (L : Fin 2 → ℝ) (s : ℝ)

private lemma freqSq_pos_of_ne_zero_2d {k : Fin 2 → ℤ} (hk : k ≠ 0) : 0 < freqSq L k := by
  have hex : ∃ j : Fin 2, k j ≠ 0 := by by_contra h; push Not at h; exact hk (funext h)
  obtain ⟨j, hj⟩ := hex
  have hfj : freq L k j ≠ 0 := by
    rw [freq_def]
    exact div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.2 hj)) (safeLen_pos (L j)).ne'
  rw [freqSq_def]
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hfj)
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (freq L k i)) (Finset.mem_univ j))

private def lerayMode2D (k : Fin 2 → ℤ) (v : Fin 2 → ℂ) (i : Fin 2) : ℂ :=
  if k = 0 then 0 else v i - ((freq L k i / freqSq L k : ℝ) : ℂ) *
    ((freq L k 0 : ℂ) * v 0 + (freq L k 1 : ℂ) * v 1)

private lemma lerayMode2D_norm_sq_sum_le (k : Fin 2 → ℤ) (v : Fin 2 → ℂ) :
    ‖lerayMode2D L k v 0‖ ^ 2 + ‖lerayMode2D L k v 1‖ ^ 2 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  by_cases hk : k = 0
  · simp only [lerayMode2D, hk, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]; positivity
  · have hr_pos := freqSq_pos_of_ne_zero_2d L hk
    have hr_eq : freqSq L k = freq L k 0 ^ 2 + freq L k 1 ^ 2 := by
      rw [freqSq_def, Fin.sum_univ_two]
    set ξ₀ := freq L k 0; set ξ₁ := freq L k 1; set r := freqSq L k
    set d : ℂ := (ξ₀ : ℂ) * v 0 + (ξ₁ : ℂ) * v 1
    have hd_re : d.re = ξ₀ * (v 0).re + ξ₁ * (v 1).re := by simp [d]
    have hd_im : d.im = ξ₀ * (v 0).im + ξ₁ * (v 1).im := by simp [d]
    have hpyth : (‖lerayMode2D L k v 0‖ ^ 2 + ‖lerayMode2D L k v 1‖ ^ 2) +
        ‖d‖ ^ 2 / r = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      simp only [lerayMode2D, hk, ↓reduceIte, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, MulZeroClass.zero_mul, sub_zero, add_zero]
      change (((v 0).re - ξ₀ / r * d.re) * ((v 0).re - ξ₀ / r * d.re) +
          ((v 0).im - ξ₀ / r * d.im) * ((v 0).im - ξ₀ / r * d.im)) +
        (((v 1).re - ξ₁ / r * d.re) * ((v 1).re - ξ₁ / r * d.re) +
          ((v 1).im - ξ₁ / r * d.im) * ((v 1).im - ξ₁ / r * d.im)) +
        (d.re * d.re + d.im * d.im) / r =
        ((v 0).re * (v 0).re + (v 0).im * (v 0).im) + ((v 1).re * (v 1).re + (v 1).im * (v 1).im)
      field_simp [hr_pos.ne']; rw [hd_re, hd_im, hr_eq]; ring
    linarith [div_nonneg (sq_nonneg ‖d‖) hr_pos.le]

/-- Spectral Leray projector `ℙ : PeriodicVecField2D L s →L[ℂ] PeriodicVecField2D L s`. -/
def lerayProj2D : PeriodicVecField2D L s →L[ℂ] PeriodicVecField2D L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦
        ⟨fun k ↦ lerayMode2D L k (fun j ↦ (u j).coeff k) i, by
          rw [memℓp_gen_iff (by norm_num)]
          refine (hasSum_vec2D_norm_sq u).summable.of_nonneg_of_le
            (fun _ ↦ by positivity) fun k ↦ ?_
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
            Real.norm_of_nonneg (normWeight_nonneg L s k), mul_pow, normWeight_sq]
          have hle : ‖lerayMode2D L k (fun j ↦ (u j).coeff k) i‖ ^ 2 ≤
              ‖(u 0).coeff k‖ ^ 2 + ‖(u 1).coeff k‖ ^ 2 := by
            fin_cases i
            · exact (le_add_of_nonneg_right (sq_nonneg _)).trans (lerayMode2D_norm_sq_sum_le L k _)
            · exact (le_add_of_nonneg_left (sq_nonneg _)).trans (lerayMode2D_norm_sq_sum_le L k _)
          exact mul_le_mul_of_nonneg_left hle
            (mul_nonneg (boxVol_pos L).le (Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) s))⟩
      map_add' := fun _ _ ↦ vecField2D_ext fun _ _ ↦ by
        simp only [PiLp.add_apply, add_coeff, lerayMode2D]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ vecField2D_ext fun _ _ ↦ by
        simp only [PiLp.smul_apply, smul_coeff, RingHom.id_apply, lerayMode2D]; split_ifs <;> ring }
    1 fun u ↦ by
      rw [one_mul]; refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      refine hasSum_le (fun k ↦ ?_) (hasSum_vec2D_norm_sq _) (hasSum_vec2D_norm_sq u)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact mul_le_mul_of_nonneg_left (lerayMode2D_norm_sq_sum_le L k _)
        (mul_nonneg (boxVol_pos L).le (Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) s))

@[simp, grind =] theorem lerayProj2D_coeff (u : PeriodicVecField2D L s) (i : Fin 2)
    (k : Fin 2 → ℤ) :
    ((lerayProj2D L s u) i).coeff k = if k = 0 then 0 else (u i).coeff k -
      ((freq L k i / freqSq L k : ℝ) : ℂ) *
        ((freq L k 0 : ℂ) * (u 0).coeff k + (freq L k 1 : ℂ) * (u 1).coeff k) := by rfl

theorem norm_lerayProj2D_le (u : PeriodicVecField2D L s) : ‖lerayProj2D L s u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (lerayProj2D L s).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) u

theorem isZeroMeanVec_lerayProj2D (u : PeriodicVecField2D L s) :
    IsZeroMeanVec2D (lerayProj2D L s u) := ⟨by simp, by simp⟩

theorem isDivFreeCoeff_lerayProj2D (u : PeriodicVecField2D L s) :
    IsDivFreeCoeff2D (lerayProj2D L s u) := fun k ↦ by
  by_cases hk : k = 0
  · subst hk; simp
  · have hr_ne : (freqSq L k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (freqSq_pos_of_ne_zero_2d L hk).ne'
    have hr_eq : (freqSq L k : ℂ) = (freq L k 0 : ℂ) ^ 2 + (freq L k 1 : ℂ) ^ 2 := by
      rw [freqSq_def, Fin.sum_univ_two]; push_cast; rfl
    simp only [lerayProj2D_coeff, hk, ↓reduceIte, Complex.ofReal_div]
    field_simp [hr_ne]; rw [hr_eq]; ring

theorem isRealVec_lerayProj2D {u : PeriodicVecField2D L s} (hu : IsRealVec2D u) :
    IsRealVec2D (lerayProj2D L s u) := (isRealVec2D_iff _).2 fun i k ↦ by
  by_cases hk : k = 0
  · subst hk; simp
  · have hu' := (isRealVec2D_iff _).1 hu
    simp only [lerayProj2D_coeff, hk, neg_ne_zero.2 hk, ↓reduceIte, freq_neg, freqSq_neg,
      hu' 0 k, hu' 1 k, hu' i k, map_sub, map_add, map_mul, Complex.conj_ofReal,
      Complex.ofReal_neg, neg_div]; ring

theorem isSolenoidal2D_lerayProj2D {u : PeriodicVecField2D L s} (hu : IsRealVec2D u) :
    IsSolenoidal2D (lerayProj2D L s u) :=
  ⟨isRealVec_lerayProj2D L s hu, isZeroMeanVec_lerayProj2D L s u, isDivFreeCoeff_lerayProj2D L s u⟩

theorem lerayProj2D_eq_self {u : PeriodicVecField2D L s}
    (hmean : IsZeroMeanVec2D u) (hdiv : IsDivFreeCoeff2D u) : lerayProj2D L s u = u :=
  vecField2D_ext fun i k ↦ by
    by_cases hk : k = 0
    · subst hk; fin_cases i <;> simp [hmean.1, hmean.2]
    · simp [lerayProj2D_coeff, hk, hdiv k]

@[simp] theorem lerayProj2D_idem (u : PeriodicVecField2D L s) :
    lerayProj2D L s (lerayProj2D L s u) = lerayProj2D L s u :=
  lerayProj2D_eq_self L s (isZeroMeanVec_lerayProj2D L s u) (isDivFreeCoeff_lerayProj2D L s u)

theorem inner_lerayProj2D_left (u v : PeriodicVecField2D L s) :
    ⟪lerayProj2D L s u, v⟫_ℂ = ⟪u, lerayProj2D L s v⟫_ℂ :=
  (hasSum_vec2D_inner _ _).unique <| (hasSum_vec2D_inner _ _).congr_fun fun k ↦ by
    congr 1; by_cases hk : k = 0
    · subst hk; simp
    · have hr_ne : (freqSq L k : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (freqSq_pos_of_ne_zero_2d L hk).ne'
      simp only [lerayProj2D_coeff, hk, ↓reduceIte, map_sub, map_add, map_mul, Complex.conj_ofReal]
      simp only [Complex.ofReal_div]; field_simp [hr_ne]; ring

theorem inclusionVec_lerayProj2D {t s : ℝ} (h : t ≤ s) (u : PeriodicVecField2D L s) :
    inclusionVec2D h (lerayProj2D L s u) = lerayProj2D L t (inclusionVec2D h u) :=
  vecField2D_ext fun _ _ ↦ by simp

theorem re_inner_lerayProj2D_eq (u : PeriodicVecField2D L s) {v : PeriodicVecField2D L s}
    (hmean : IsZeroMeanVec2D v) (hdiv : IsDivFreeCoeff2D v) :
    (⟪lerayProj2D L s u, v⟫_ℂ).re = (⟪u, v⟫_ℂ).re := by
  rw [inner_lerayProj2D_left, lerayProj2D_eq_self L s hmean hdiv]

end LerayProjector

/-! ### 3. Vector Negative Laplacian, Gradient Norm, Stokes Poincaré, and Regularity Lifts -/

section StokesOperators
variable (L : Fin 2 → ℝ)

/-- Componentwise negative Laplacian `-Δ : H^{s+2}(Ω)² →L[ℂ] Hˢ(Ω)²`. -/
def vecNegLaplacian2D (s : ℝ) : PeriodicVecField2D L (s + 2) →L[ℂ] PeriodicVecField2D L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ PeriodicBox.negLaplacian L s (u i)
      map_add' := fun _ _ ↦ vecField2D_ext fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ vecField2D_ext fun _ _ ↦ by simp }
    1 fun u ↦ by
      rw [one_mul]; refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_negLaplacian_le L s (u 0)) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_negLaplacian_le L s (u 1)) 2)

theorem vecNegLaplacian2D_def (s : ℝ) (u : PeriodicVecField2D L (s + 2)) :
    vecNegLaplacian2D L s u = WithLp.toLp 2 fun i ↦ PeriodicBox.negLaplacian L s (u i) := by rfl

@[simp] theorem vecNegLaplacian2D_apply (s : ℝ) (u : PeriodicVecField2D L (s + 2)) (i : Fin 2) :
    vecNegLaplacian2D L s u i = PeriodicBox.negLaplacian L s (u i) := by rfl

@[grind =] theorem vecNegLaplacian2D_coeff (s : ℝ) (u : PeriodicVecField2D L (s + 2))
    (i : Fin 2) (k : Fin 2 → ℤ) :
    ((vecNegLaplacian2D L s u) i).coeff k = (freqSq L k : ℂ) * (u i).coeff k := by
  simp [vecNegLaplacian2D_apply]

theorem norm_vecNegLaplacian2D_le (s : ℝ) (u : PeriodicVecField2D L (s + 2)) :
    ‖vecNegLaplacian2D L s u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (vecNegLaplacian2D L s).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) u

theorem isRealVec_vecNegLaplacian2D (s : ℝ) {u : PeriodicVecField2D L (s + 2)}
    (hu : IsRealVec2D u) : IsRealVec2D (vecNegLaplacian2D L s u) :=
  (isRealVec2D_iff _).2 fun i k ↦ by simp [freqSq_neg, (isRealVec2D_iff _).1 hu i k]

theorem isZeroMeanVec_vecNegLaplacian2D (s : ℝ) (u : PeriodicVecField2D L (s + 2)) :
    IsZeroMeanVec2D (vecNegLaplacian2D L s u) := ⟨by simp, by simp⟩

theorem isDivFreeCoeff_vecNegLaplacian2D (s : ℝ) {u : PeriodicVecField2D L (s + 2)}
    (hu : IsDivFreeCoeff2D u) : IsDivFreeCoeff2D (vecNegLaplacian2D L s u) := fun k ↦ by
  simp only [vecNegLaplacian2D_coeff]; linear_combination (freqSq L k : ℂ) * hu k

theorem inclusionVec_vecNegLaplacian2D {t s : ℝ} (h : t ≤ s) (u : PeriodicVecField2D L (s + 2)) :
    inclusionVec2D h (vecNegLaplacian2D L s u) =
      vecNegLaplacian2D L t (inclusionVec2D (by linarith : t + 2 ≤ s + 2) u) :=
  vecField2D_ext fun _ _ ↦ by simp

/-- Squared `L²` gradient norm `‖∇u‖_{L²}² = ∑_{i,j} ‖∂_j u_i‖_{L²}²` for `u ∈ H¹(Ω)²`. -/
def vecGradNormSq2D {L : Fin 2 → ℝ} (u : PeriodicVecField2D L 1) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    ‖partialDeriv2D L j 0 (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (u i))‖ ^ 2

theorem vecGradNormSq2D_def {L : Fin 2 → ℝ} (u : PeriodicVecField2D L 1) :
    vecGradNormSq2D u = ∑ i : Fin 2, ∑ j : Fin 2,
      ‖partialDeriv2D L j 0 (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (u i))‖ ^ 2 :=
  by rfl

theorem vecGradNormSq2D_nonneg {L : Fin 2 → ℝ} (u : PeriodicVecField2D L 1) :
    0 ≤ vecGradNormSq2D u := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma hasSum_vecGradNormSq2D {L : Fin 2 → ℝ} (u : PeriodicVecField2D L 1) :
    HasSum (fun k : Fin 2 → ℤ ↦
      boxVol L * freqSq L k * (‖(u 0).coeff k‖ ^ 2 + ‖(u 1).coeff k‖ ^ 2)) (vecGradNormSq2D u) := by
  have hc (i j : Fin 2) : HasSum (fun k : Fin 2 →
    ℤ ↦ boxVol L * freq L k j ^ 2 * ‖(u i).coeff k‖ ^ 2)
      (‖partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (u i))‖ ^ 2) :=
    (hasSum_norm_sq _).congr_fun fun k ↦ by
      simp only [Real.rpow_zero, mul_one, partialDeriv2D_coeff, inclusion_coeff, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [vecGradNormSq2D_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  exact (((hc 0 0).add (hc 0 1)).add ((hc 1 0).add (hc 1 1))).congr_fun fun k ↦ by
    rw [freqSq_def, Fin.sum_univ_two]; ring

/-- Exact spectral decomposition `‖u‖_{H¹}² = ‖u‖_{L²}² + ‖∇u‖_{L²}²`. -/
theorem norm_sq_h1_eq_l2_add_grad {L : Fin 2 → ℝ} (u : PeriodicVecField2D L 1) :
    ‖u‖ ^ 2 = ‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 + vecGradNormSq2D u :=
  (hasSum_vec2D_norm_sq u).unique <|
    ((hasSum_vec2D_norm_sq (inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) u)).add
      (hasSum_vecGradNormSq2D u)).congr_fun fun _ ↦ by
    simp only [Real.rpow_one, Real.rpow_zero, mul_one, inclusionVec2D_apply, inclusion_coeff]; ring

/-- Integration by parts: `Re ⟪-Δu, u⟫_{L²} = ‖∇u‖_{L²}²`. -/
theorem re_inner_vecNegLaplacian2D_eq_gradNormSq (u : PeriodicVecField2D L 2) :
    (⟪vecNegLaplacian2D L 0 (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2) u),
        inclusionVec2D (by norm_num : (0 : ℝ) ≤ 2) u⟫_ℂ).re =
      vecGradNormSq2D (inclusionVec2D (by norm_num : (1 : ℝ) ≤ 2) u) := by
  refine (Complex.reCLM.hasSum (hasSum_vec2D_inner _ _)).unique <|
    (hasSum_vecGradNormSq2D _).congr_fun fun k ↦ ?_
  simp only [Complex.reCLM_apply, Real.rpow_zero, mul_one, vecNegLaplacian2D_coeff,
    inclusionVec2D_apply, inclusion_coeff, map_mul, Complex.conj_ofReal]
  have hsq (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp
  rw [show (boxVol L : ℂ) * ((freqSq L k : ℂ) * starRingEnd ℂ ((u 0).coeff k) * (u 0).coeff k +
      (freqSq L k : ℂ) * starRingEnd ℂ ((u 1).coeff k) * (u 1).coeff k) =
      ((boxVol L * freqSq L k : ℝ) : ℂ) *
        (starRingEnd ℂ ((u 0).coeff k) * (u 0).coeff k +
          starRingEnd ℂ ((u 1).coeff k) * (u 1).coeff k) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.add_re, hsq, hsq]

/-- Principal Stokes eigenvalue `λ₁(L) = 4π² / max_j L_j²` on the periodic box `∏ (0, L_j)`. -/
def stokesLambdaOne2D : ℝ := 4 * Real.pi ^ 2 / (PeriodicBox.maxLen L) ^ 2

theorem stokesLambdaOne2D_def :
    stokesLambdaOne2D L = 4 * Real.pi ^ 2 / (PeriodicBox.maxLen L) ^ 2 := by rfl

theorem stokesLambdaOne2D_pos : 0 < stokesLambdaOne2D L := by
  rw [stokesLambdaOne2D_def]; have := PeriodicBox.maxLen_pos L (by norm_num); positivity

private lemma stokesLambdaOne2D_le_freqSq {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    stokesLambdaOne2D L ≤ freqSq L k := by
  have hex : ∃ j : Fin 2, k j ≠ 0 := by by_contra h; push Not at h; exact hk (funext h)
  obtain ⟨j, hj⟩ := hex
  have hkj_sq : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ |(k j : ℝ)| := by
      simpa [Int.cast_abs] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs hj)
    nlinarith [sq_abs (k j : ℝ)]
  have hsl := safeLen_pos (L j)
  have hfreq_sq : stokesLambdaOne2D L ≤ freq L k j ^ 2 := by
    rw [stokesLambdaOne2D_def, freq_def]
    refine (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hsl)
      (pow_le_pow_left₀ hsl.le (le_maxLen L j) 2)).trans ?_
    rw [show (2 * Real.pi * (k j : ℝ) / safeLen (L j)) ^ 2 =
        (4 * Real.pi ^ 2 / safeLen (L j) ^ 2) * (k j : ℝ) ^ 2 by ring]
    exact le_mul_of_one_le_right (by positivity) hkj_sq
  rw [freqSq_def]
  exact hfreq_sq.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (freq L k i)) (Finset.mem_univ j))

/-- **2D Stokes Poincaré inequality**: `λ₁(L) ‖u‖_{L²}² ≤ ‖∇u‖_{L²}²` for mean-zero `u ∈ H¹(Ω)²`. -/
theorem poincare_l2_le_grad2D {L : Fin 2 → ℝ} {u : PeriodicVecField2D L 1}
    (hmean : IsZeroMeanVec2D u) :
    stokesLambdaOne2D L * ‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 ≤
      vecGradNormSq2D u := by
  refine hasSum_le (fun k ↦ ?_) ((hasSum_vec2D_norm_sq _).mul_left _) (hasSum_vecGradNormSq2D u)
  simp only [Real.rpow_zero, mul_one, inclusionVec2D_apply, inclusion_coeff]
  by_cases hk : k = 0
  · subst hk; rw [hmean.1, hmean.2]; simp
  · have hnn : 0 ≤ boxVol L * (‖(u 0).coeff k‖ ^ 2 + ‖(u 1).coeff k‖ ^ 2) :=
      mul_nonneg (boxVol_pos L).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_right (stokesLambdaOne2D_le_freqSq L hk) hnn).trans_eq (by ring)

/-- **2D Higher Stokes Poincaré inequality**: `λ₁(L) ‖∇u‖_{L²}² ≤ ‖-Δu‖_{L²}²`. -/
theorem poincare_grad_le_laplacian2D (u : PeriodicVecField2D L 2) :
    stokesLambdaOne2D L * vecGradNormSq2D (inclusionVec2D (by norm_num : (1 : ℝ) ≤ 2) u) ≤
      ‖vecNegLaplacian2D L 0 (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2) u)‖ ^ 2 := by
  refine hasSum_le (fun k ↦ ?_) ((hasSum_vecGradNormSq2D _).mul_left _) (hasSum_vec2D_norm_sq _)
  simp only [Real.rpow_zero, mul_one, vecNegLaplacian2D_coeff, inclusionVec2D_apply,
    inclusion_coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases hk : k = 0
  · subst hk; simp [freqSq_zero]
  · have := boxVol_pos L; have := freqSq_nonneg L k
    exact (mul_le_mul_of_nonneg_right (stokesLambdaOne2D_le_freqSq L hk) (by positivity)).trans_eq
      (by ring)

/-- Elliptic `H²` norm control: `‖u‖_{H²}² ≤ 2 (‖u‖_{L²}² + ‖-Δu‖_{L²}²)`. -/
theorem norm_sq_h2_le_l2_add_laplacian (u : PeriodicVecField2D L 2) :
    ‖u‖ ^ 2 ≤ 2 * (‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 2) u‖ ^ 2 +
      ‖vecNegLaplacian2D L 0 (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2) u)‖ ^ 2) := by
  refine hasSum_le (fun k ↦ ?_) (hasSum_vec2D_norm_sq u)
    (((hasSum_vec2D_norm_sq _).add (hasSum_vec2D_norm_sq _)).mul_left 2)
  simp only [Real.rpow_two, Real.rpow_zero, mul_one, vecNegLaplacian2D_coeff, inclusionVec2D_apply,
    inclusion_coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnn : 0 ≤ boxVol L * (‖(u 0).coeff k‖ ^ 2 + ‖(u 1).coeff k‖ ^ 2) :=
    mul_nonneg (boxVol_pos L).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_right
    (show (1 + freqSq L k) ^ 2 ≤ 2 * (1 + freqSq L k ^ 2) by nlinarith [sq_nonneg (1 - freqSq L k)])
    hnn]

/-- Mean-zero elliptic `H²` norm control: `‖u‖_{H²}² ≤ (1 + λ₁(L)⁻¹)² ‖-Δu‖_{L²}²`. -/
theorem norm_sq_h2_le_of_isZeroMeanVec2D {L : Fin 2 → ℝ} {u : PeriodicVecField2D L 2}
    (hmean : IsZeroMeanVec2D u) :
    ‖u‖ ^ 2 ≤ (1 + (stokesLambdaOne2D L)⁻¹) ^ 2 *
      ‖vecNegLaplacian2D L 0 (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2) u)‖ ^ 2 := by
  refine hasSum_le (fun k ↦ ?_) (hasSum_vec2D_norm_sq u) ((hasSum_vec2D_norm_sq _).mul_left _)
  simp only [Real.rpow_two, Real.rpow_zero, mul_one, vecNegLaplacian2D_coeff, inclusionVec2D_apply,
    inclusion_coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases hk : k = 0
  · subst hk; rw [hmean.1, hmean.2]; simp
  · have h1 : 1 ≤ (stokesLambdaOne2D L)⁻¹ * freqSq L k := by
      rw [inv_mul_eq_div, one_le_div (stokesLambdaOne2D_pos L)]
      exact stokesLambdaOne2D_le_freqSq L hk
    have hbase : 1 + freqSq L k ≤ (1 + (stokesLambdaOne2D L)⁻¹) * freqSq L k := by linarith
    have hsq : (1 + freqSq L k) ^ 2 ≤ (1 + (stokesLambdaOne2D L)⁻¹) ^ 2 * freqSq L k ^ 2 :=
      (pow_le_pow_left₀ (by linarith [freqSq_nonneg L k]) hbase 2).trans_eq (by ring)
    have hnn : 0 ≤ boxVol L * (‖(u 0).coeff k‖ ^ 2 + ‖(u 1).coeff k‖ ^ 2) :=
      mul_nonneg (boxVol_pos L).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_right hsq hnn]

private def HasReg2D {L : Fin 2 → ℝ} {r s : ℝ} (hrs : r ≤ s) (u : PeriodicVecField2D L r) : Prop :=
  ∃ v : PeriodicVecField2D L s, inclusionVec2D hrs v = u

private def toReg2D {L : Fin 2 → ℝ} {r s : ℝ} (hrs : r ≤ s) (u : PeriodicVecField2D L r) :
    PeriodicVecField2D L s :=
  @dite _ (HasReg2D hrs u) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

private lemma toReg2D_of_not {L : Fin 2 → ℝ} {r s : ℝ} {hrs : r ≤ s} {u : PeriodicVecField2D L r}
    (h : ¬ HasReg2D hrs u) : toReg2D hrs u = 0 := by
  unfold toReg2D; cases Classical.propDecidable (HasReg2D hrs u) with
  | isTrue h' => exact absurd h' h | isFalse _ => rfl

private lemma inclusionVec_toReg2D {L : Fin 2 → ℝ} {r s : ℝ} {hrs : r ≤ s}
    {u : PeriodicVecField2D L r} (h : HasReg2D hrs u) : inclusionVec2D hrs (toReg2D hrs u) = u := by
  unfold toReg2D; cases Classical.propDecidable (HasReg2D hrs u) with
  | isTrue h' => exact h'.choose_spec | isFalse h' => exact absurd h h'

private lemma toReg2D_inclusionVec {L : Fin 2 → ℝ} {r s : ℝ} (hrs : r ≤ s)
    (v : PeriodicVecField2D L s) : toReg2D hrs (inclusionVec2D hrs v) = v :=
  inclusionVec2D_injective hrs (inclusionVec_toReg2D ⟨v, rfl⟩)

private lemma toReg2D_coeff {L : Fin 2 → ℝ} {r s : ℝ} {hrs : r ≤ s}
    {u : PeriodicVecField2D L r} (h : HasReg2D hrs u) (i : Fin 2) (k : Fin 2 → ℤ) :
    ((toReg2D hrs u) i).coeff k = (u i).coeff k := by
  simpa only [inclusionVec2D_apply, inclusion_coeff] using
    congrArg (fun w : PeriodicVecField2D L r ↦ (w i).coeff k) (inclusionVec_toReg2D h)

private lemma isSolenoidal_toReg2D {L : Fin 2 → ℝ} {r s : ℝ} {hrs : r ≤ s}
    {u : PeriodicVecField2D L r} (h : HasReg2D hrs u) (hu : IsSolenoidal2D u) :
    IsSolenoidal2D (toReg2D hrs u) :=
  ⟨(isRealVec2D_iff _).2 fun i k ↦ by
      simpa only [toReg2D_coeff h] using (isRealVec2D_iff _).1 hu.1 i k,
    ⟨by simpa only [toReg2D_coeff h] using hu.2.1.1,
      by simpa only [toReg2D_coeff h] using hu.2.1.2⟩,
    fun k ↦ by simpa only [toReg2D_coeff h] using hu.2.2 k⟩

/-- Predicate asserting that `u : PeriodicVecField2D L 1` lies in the image of `H² ↪ H¹`. -/
def HasH2Reg2D {L : Fin 2 → ℝ} (u : PeriodicVecField2D L 1) : Prop :=
  HasReg2D (by norm_num : (1 : ℝ) ≤ 2) u

@[simp, grind =] theorem hasH2Reg2D_iff {L : Fin 2 → ℝ} (u : PeriodicVecField2D L 1) :
    HasH2Reg2D u ↔ ∃ v : PeriodicVecField2D L 2, inclusionVec2D (by norm_num : (1 : ℝ) ≤ 2) v = u :=
  by rfl

/-- Canonical lift `H¹ → H²`, returning the unique `H²` preimage when `HasH2Reg2D u` holds. -/
def toH2 {L : Fin 2 → ℝ} (u : PeriodicVecField2D L 1) : PeriodicVecField2D L 2 :=
  toReg2D (by norm_num : (1 : ℝ) ≤ 2) u

theorem toH2_of_not_hasH2Reg2D {L : Fin 2 → ℝ} {u : PeriodicVecField2D L 1}
    (h : ¬ HasH2Reg2D u) : toH2 u = 0 := toReg2D_of_not h

theorem inclusionVec_toH2 {L : Fin 2 → ℝ} {u : PeriodicVecField2D L 1} (h : HasH2Reg2D u) :
    inclusionVec2D (by norm_num : (1 : ℝ) ≤ 2) (toH2 u) = u := inclusionVec_toReg2D h

@[simp] theorem toH2_inclusionVec {L : Fin 2 → ℝ} (v : PeriodicVecField2D L 2) :
    toH2 (inclusionVec2D (by norm_num : (1 : ℝ) ≤ 2) v) = v := toReg2D_inclusionVec _ v

theorem toH2_coeff {L : Fin 2 → ℝ} {u : PeriodicVecField2D L 1} (h : HasH2Reg2D u)
    (i : Fin 2) (k : Fin 2 → ℤ) : ((toH2 u) i).coeff k = (u i).coeff k := toReg2D_coeff h i k

theorem isSolenoidal2D_toH2 {L : Fin 2 → ℝ} {u : PeriodicVecField2D L 1} (h : HasH2Reg2D u)
    (hu : IsSolenoidal2D u) : IsSolenoidal2D (toH2 u) := isSolenoidal_toReg2D h hu

theorem hasH2Reg2D_zero {L : Fin 2 → ℝ} : HasH2Reg2D (0 : PeriodicVecField2D L 1) := ⟨0, map_zero _⟩

@[simp] theorem toH2_zero {L : Fin 2 → ℝ} : toH2 (0 : PeriodicVecField2D L 1) = 0 := by
  simpa only [map_zero] using toH2_inclusionVec (0 : PeriodicVecField2D L 2)

theorem HasH2Reg2D.add {L : Fin 2 → ℝ} {u v : PeriodicVecField2D L 1}
    (hu : HasH2Reg2D u) (hv : HasH2Reg2D v) : HasH2Reg2D (u + v) :=
  ⟨toH2 u + toH2 v, by rw [map_add, inclusionVec_toH2 hu, inclusionVec_toH2 hv]⟩

theorem HasH2Reg2D.sub {L : Fin 2 → ℝ} {u v : PeriodicVecField2D L 1}
    (hu : HasH2Reg2D u) (hv : HasH2Reg2D v) : HasH2Reg2D (u - v) :=
  ⟨toH2 u - toH2 v, by rw [map_sub, inclusionVec_toH2 hu, inclusionVec_toH2 hv]⟩

theorem toH2_add {L : Fin 2 → ℝ} {u v : PeriodicVecField2D L 1}
    (hu : HasH2Reg2D u) (hv : HasH2Reg2D v) : toH2 (u + v) = toH2 u + toH2 v :=
  inclusionVec2D_injective (by norm_num : (1 : ℝ) ≤ 2) <| by
    rw [inclusionVec_toH2 (hu.add hv), map_add, inclusionVec_toH2 hu, inclusionVec_toH2 hv]

theorem toH2_sub {L : Fin 2 → ℝ} {u v : PeriodicVecField2D L 1}
    (hu : HasH2Reg2D u) (hv : HasH2Reg2D v) : toH2 (u - v) = toH2 u - toH2 v :=
  inclusionVec2D_injective (by norm_num : (1 : ℝ) ≤ 2) <| by
    rw [inclusionVec_toH2 (hu.sub hv), map_sub, inclusionVec_toH2 hu, inclusionVec_toH2 hv]

/-- Predicate asserting that `u : PeriodicVecField2D L 0` lies in the image of `H¹ ↪ L²`. -/
def HasH1Reg2D {L : Fin 2 → ℝ} (u : PeriodicVecField2D L 0) : Prop :=
  HasReg2D (by norm_num : (0 : ℝ) ≤ 1) u

@[simp, grind =] theorem hasH1Reg2D_iff {L : Fin 2 → ℝ} (u : PeriodicVecField2D L 0) :
    HasH1Reg2D u ↔ ∃ v : PeriodicVecField2D L 1, inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) v = u :=
  by rfl

/-- Canonical lift `L² → H¹`, returning the unique `H¹` preimage when `HasH1Reg2D u` holds. -/
def toH1 {L : Fin 2 → ℝ} (u : PeriodicVecField2D L 0) : PeriodicVecField2D L 1 :=
  toReg2D (by norm_num : (0 : ℝ) ≤ 1) u

theorem toH1_of_not_hasH1Reg2D {L : Fin 2 → ℝ} {u : PeriodicVecField2D L 0}
    (h : ¬ HasH1Reg2D u) : toH1 u = 0 := toReg2D_of_not h

theorem inclusionVec_toH1 {L : Fin 2 → ℝ} {u : PeriodicVecField2D L 0} (h : HasH1Reg2D u) :
    inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (toH1 u) = u := inclusionVec_toReg2D h

@[simp] theorem toH1_inclusionVec {L : Fin 2 → ℝ} (v : PeriodicVecField2D L 1) :
    toH1 (inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) v) = v := toReg2D_inclusionVec _ v

theorem toH1_coeff {L : Fin 2 → ℝ} {u : PeriodicVecField2D L 0} (h : HasH1Reg2D u)
    (i : Fin 2) (k : Fin 2 → ℤ) : ((toH1 u) i).coeff k = (u i).coeff k := toReg2D_coeff h i k

theorem isSolenoidal2D_toH1 {L : Fin 2 → ℝ} {u : PeriodicVecField2D L 0} (h : HasH1Reg2D u)
    (hu : IsSolenoidal2D u) : IsSolenoidal2D (toH1 u) := isSolenoidal_toReg2D h hu

theorem hasH1Reg2D_zero {L : Fin 2 → ℝ} : HasH1Reg2D (0 : PeriodicVecField2D L 0) := ⟨0, map_zero _⟩

@[simp] theorem toH1_zero {L : Fin 2 → ℝ} : toH1 (0 : PeriodicVecField2D L 0) = 0 := by
  simpa only [map_zero] using toH1_inclusionVec (0 : PeriodicVecField2D L 1)

theorem HasH1Reg2D.add {L : Fin 2 → ℝ} {u v : PeriodicVecField2D L 0}
    (hu : HasH1Reg2D u) (hv : HasH1Reg2D v) : HasH1Reg2D (u + v) :=
  ⟨toH1 u + toH1 v, by rw [map_add, inclusionVec_toH1 hu, inclusionVec_toH1 hv]⟩

theorem HasH1Reg2D.sub {L : Fin 2 → ℝ} {u v : PeriodicVecField2D L 0}
    (hu : HasH1Reg2D u) (hv : HasH1Reg2D v) : HasH1Reg2D (u - v) :=
  ⟨toH1 u - toH1 v, by rw [map_sub, inclusionVec_toH1 hu, inclusionVec_toH1 hv]⟩

theorem toH1_add {L : Fin 2 → ℝ} {u v : PeriodicVecField2D L 0}
    (hu : HasH1Reg2D u) (hv : HasH1Reg2D v) : toH1 (u + v) = toH1 u + toH1 v :=
  inclusionVec2D_injective (by norm_num : (0 : ℝ) ≤ 1) <| by
    rw [inclusionVec_toH1 (hu.add hv), map_add, inclusionVec_toH1 hu, inclusionVec_toH1 hv]

theorem toH1_sub {L : Fin 2 → ℝ} {u v : PeriodicVecField2D L 0}
    (hu : HasH1Reg2D u) (hv : HasH1Reg2D v) : toH1 (u - v) = toH1 u - toH1 v :=
  inclusionVec2D_injective (by norm_num : (0 : ℝ) ≤ 1) <| by
    rw [inclusionVec_toH1 (hu.sub hv), map_sub, inclusionVec_toH1 hu, inclusionVec_toH1 hv]

end StokesOperators

/-! ### 4. Galerkin Projections and Regularity Lifts (`galerkinProj2D`, `galerkinLift2D`) -/

section GalerkinOperators
variable (L : Fin 2 → ℝ)

/-- Componentwise Fourier-box Galerkin projection `P_N : Hˢ(Ω)² →L[ℂ] Hˢ(Ω)²`. -/
def galerkinProj2D (s : ℝ) (N : ℕ) : PeriodicVecField2D L s →L[ℂ] PeriodicVecField2D L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ PeriodicBox.proj L s N (u i)
      map_add' := fun _ _ ↦ vecField2D_ext fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ vecField2D_ext fun _ _ ↦ by simp }
    1 fun u ↦ by
      rw [one_mul]; refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_proj_le L s N (u 0)) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_proj_le L s N (u 1)) 2)

theorem galerkinProj2D_def (s : ℝ) (N : ℕ) (u : PeriodicVecField2D L s) :
    galerkinProj2D L s N u = WithLp.toLp 2 fun i ↦ PeriodicBox.proj L s N (u i) := by rfl

@[simp] theorem galerkinProj2D_apply (s : ℝ) (N : ℕ) (u : PeriodicVecField2D L s) (i : Fin 2) :
    galerkinProj2D L s N u i = PeriodicBox.proj L s N (u i) := by rfl

@[grind =] theorem galerkinProj2D_coeff (s : ℝ) (N : ℕ) (u : PeriodicVecField2D L s)
    (i : Fin 2) (k : Fin 2 → ℤ) :
    ((galerkinProj2D L s N u) i).coeff k = if k ∈ modeBox 2 N then (u i).coeff k else 0 :=
  proj_coeff L s N (u i) k

@[simp] theorem galerkinProj2D_idem (s : ℝ) (N : ℕ) (u : PeriodicVecField2D L s) :
    galerkinProj2D L s N (galerkinProj2D L s N u) = galerkinProj2D L s N u :=
  vecField2D_ext fun _ _ ↦ by simp

theorem norm_galerkinProj2D_le (s : ℝ) (N : ℕ) (u : PeriodicVecField2D L s) :
    ‖galerkinProj2D L s N u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (galerkinProj2D L s N).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) u

theorem inner_galerkinProj2D_left (s : ℝ) (N : ℕ) (u v : PeriodicVecField2D L s) :
    ⟪galerkinProj2D L s N u, v⟫_ℂ = ⟪u, galerkinProj2D L s N v⟫_ℂ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, galerkinProj2D_apply, inner_proj_left]

theorem isRealVec_galerkinProj2D (s : ℝ) (N : ℕ) {u : PeriodicVecField2D L s}
    (hu : IsRealVec2D u) : IsRealVec2D (galerkinProj2D L s N u) :=
  fun i ↦ by rw [galerkinProj2D_apply, ← proj_conj, hu i]

theorem isZeroMeanVec_galerkinProj2D (s : ℝ) (N : ℕ) {u : PeriodicVecField2D L s}
    (hu : IsZeroMeanVec2D u) : IsZeroMeanVec2D (galerkinProj2D L s N u) :=
  ⟨by simp [hu.1], by simp [hu.2]⟩

theorem isDivFreeCoeff_galerkinProj2D (s : ℝ) (N : ℕ) {u : PeriodicVecField2D L s}
    (hu : IsDivFreeCoeff2D u) : IsDivFreeCoeff2D (galerkinProj2D L s N u) := fun k ↦ by
  by_cases hk : k ∈ modeBox 2 N <;> simp [hk, hu k]

theorem isSolenoidal2D_galerkinProj2D (s : ℝ) (N : ℕ) {u : PeriodicVecField2D L s}
    (hu : IsSolenoidal2D u) : IsSolenoidal2D (galerkinProj2D L s N u) :=
  ⟨isRealVec_galerkinProj2D L s N hu.1, isZeroMeanVec_galerkinProj2D L s N hu.2.1,
    isDivFreeCoeff_galerkinProj2D L s N hu.2.2⟩

theorem galerkinProj2D_lerayProj2D (s : ℝ) (N : ℕ) (u : PeriodicVecField2D L s) :
    galerkinProj2D L s N (lerayProj2D L s u) = lerayProj2D L s (galerkinProj2D L s N u) :=
  vecField2D_ext fun _ k ↦ by by_cases hk : k ∈ modeBox 2 N <;> simp [hk]

theorem galerkinProj2D_vecNegLaplacian2D (s : ℝ) (N : ℕ) (u : PeriodicVecField2D L (s + 2)) :
    galerkinProj2D L s N (vecNegLaplacian2D L s u) =
      vecNegLaplacian2D L s (galerkinProj2D L (s + 2) N u) :=
  vecField2D_ext fun _ _ ↦ by
    simp only [galerkinProj2D_coeff, vecNegLaplacian2D_coeff]; split_ifs <;> simp

theorem inclusionVec_galerkinProj2D {t s : ℝ} (h : t ≤ s) (N : ℕ) (u : PeriodicVecField2D L s) :
    inclusionVec2D h (galerkinProj2D L s N u) = galerkinProj2D L t N (inclusionVec2D h u) :=
  vecField2D_ext fun _ _ ↦ by simp

/-- Strong convergence `P_N u → u` in `PeriodicVecField2D L s` as `N → ∞`. -/
theorem tendsto_galerkinProj2D (s : ℝ) (u : PeriodicVecField2D L s) :
    Tendsto (fun N ↦ galerkinProj2D L s N u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ :=
    Metric.tendsto_atTop.1 (tendsto_proj L s (u 0)) (ε / Real.sqrt 2) (by positivity)
  obtain ⟨N₁, hN₁⟩ :=
    Metric.tendsto_atTop.1 (tendsto_proj L s (u 1)) (ε / Real.sqrt 2) (by positivity)
  refine ⟨max N₀ N₁, fun N hN ↦ ?_⟩
  have d0 := hN₀ N ((le_max_left N₀ N₁).trans hN); have d1 := hN₁ N ((le_max_right N₀ N₁).trans hN)
  rw [dist_eq_norm] at d0 d1 ⊢
  refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [PiLp.sub_apply, galerkinProj2D_apply]
  have hsum : (ε / Real.sqrt 2) ^ 2 + (ε / Real.sqrt 2) ^ 2 = ε ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; ring
  linarith [pow_lt_pow_left₀ d0 (norm_nonneg _) two_ne_zero,
    pow_lt_pow_left₀ d1 (norm_nonneg _) two_ne_zero]

/-- Spectral tail bound `‖u - P_N u‖_{Hʳ} ≤ (maxLen L / π)^{s - r} N^{-(s - r)} ‖u‖_{Hˢ}`. -/
theorem norm_sub_galerkinProj2D_le_tail {L : Fin 2 → ℝ} {r s : ℝ} (hrs : r ≤ s)
    {N : ℕ} (hN : 1 ≤ N) (u : PeriodicVecField2D L s) :
    ‖inclusionVec2D hrs (u - galerkinProj2D L s N u)‖ ≤
      (maxLen L / Real.pi) ^ (s - r) * (N : ℝ) ^ (-(s - r)) * ‖u‖ := by
  set C := (maxLen L / Real.pi) ^ (s - r) * (N : ℝ) ^ (-(s - r))
  have hC : 0 ≤ C := by have := maxLen_nonneg L; positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
  have hi (i : Fin 2) : ‖inclusion hrs (u i - proj L s N (u i))‖ ^ 2 ≤ C ^ 2 * ‖u i‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inclusion_sub_proj_le hrs hN (u i)) 2
  simp only [inclusionVec2D_apply, PiLp.sub_apply, galerkinProj2D_apply]; linarith [hi 0, hi 1]

/-- Operator norm bound for `galerkinLift2D L r s N`. -/
def galerkinLiftBound (r s : ℝ) (N : ℕ) : ℝ :=
  if r ≤ s then (1 + ∑ j : Fin 2,
    (2 * Real.pi * ((N / 2 : ℕ) : ℝ) / safeLen (L j)) ^ 2) ^ ((s - r) / 2) else 1

theorem galerkinLiftBound_nonneg (r s : ℝ) (N : ℕ) : 0 ≤ galerkinLiftBound L r s N := by
  unfold galerkinLiftBound; split_ifs
  · exact Real.rpow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) _
  · exact zero_le_one

private lemma rpow_le_galerkinLiftBound_sq (r s : ℝ) {N : ℕ} {k : Fin 2 → ℤ}
    (hk : k ∈ modeBox 2 N) :
    (1 + freqSq L k) ^ s ≤ galerkinLiftBound L r s N ^ 2 * (1 + freqSq L k) ^ r := by
  have hp : 0 < 1 + freqSq L k := by linarith [freqSq_nonneg L k]
  unfold galerkinLiftBound; split_ifs with hrs
  · have hsum_nn : 0 ≤ ∑ j : Fin 2, (2 * Real.pi * ((N / 2 : ℕ) : ℝ) / safeLen (L j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hfs : freqSq L k ≤
        ∑ j : Fin 2, (2 * Real.pi * ((N / 2 : ℕ) : ℝ) / safeLen (L j)) ^ 2 := by
      rw [freqSq_def]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [freq_def, ← sq_abs (2 * Real.pi * (k j : ℝ) / safeLen (L j))]
      have hkj : |(k j : ℝ)| ≤ ((N / 2 : ℕ) : ℝ) := by
        simpa [Int.cast_abs, ← Int.natCast_ediv] using
          (Int.cast_le (R := ℝ)).2 ((mem_modeBox.1 hk) j)
      have hsl := safeLen_pos (L j)
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_div, abs_mul, abs_of_pos hsl, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkj (by positivity)) hsl.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((s - r) / 2) * ((2 : ℕ) : ℝ) = s - r by push_cast; ring,
      show (1 + freqSq L k) ^ s = (1 + freqSq L k) ^ (s - r) * (1 + freqSq L k) ^ r by
        rw [← Real.rpow_add hp, sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hp.le (by linarith) (sub_nonneg.2 hrs)) (Real.rpow_nonneg hp.le r)
  · rw [one_pow, one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [freqSq_nonneg L k]) (le_of_not_ge hrs)

/-- Continuous Galerkin Fourier-box truncation and Sobolev lift `Hʳ(Ω)² →L[ℂ] Hˢ(Ω)²`. -/
def galerkinLift2D (r s : ℝ) (N : ℕ) : PeriodicVecField2D L r →L[ℂ] PeriodicVecField2D L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ projLift L r s N (u i)
      map_add' := fun _ _ ↦ vecField2D_ext fun _ _ ↦ by
        simp only [PiLp.add_apply, projLift_coeff, add_coeff]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ vecField2D_ext fun _ _ ↦ by
        simp only [PiLp.smul_apply, projLift_coeff, smul_coeff, RingHom.id_apply]
        split_ifs <;> simp }
    (galerkinLiftBound L r s N) fun u ↦ by
      have hC := galerkinLiftBound_nonneg L r s N
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 ?_
      rw [mul_pow]; refine hasSum_le (fun k ↦ ?_) (hasSum_vec2D_norm_sq _)
        ((hasSum_vec2D_norm_sq u).mul_left _)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; simp only [projLift_coeff]
      by_cases hk : k ∈ modeBox 2 N
      · simp only [hk, ↓reduceIte]
        have hnn : 0 ≤ boxVol L * (‖(u 0).coeff k‖ ^ 2 + ‖(u 1).coeff k‖ ^ 2) :=
          mul_nonneg (boxVol_pos L).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
        nlinarith [mul_le_mul_of_nonneg_right (rpow_le_galerkinLiftBound_sq L r s hk) hnn]
      · simp only [hk, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, MulZeroClass.mul_zero]
        have := boxVol_pos L
        have := Real.rpow_nonneg (by linarith [freqSq_nonneg L k] : (0 : ℝ) ≤ 1 + freqSq L k) r
        positivity

theorem galerkinLift2D_def (r s : ℝ) (N : ℕ) (u : PeriodicVecField2D L r) :
    galerkinLift2D L r s N u = WithLp.toLp 2 fun i ↦ projLift L r s N (u i) := by rfl

@[simp] theorem galerkinLift2D_apply (r s : ℝ) (N : ℕ) (u : PeriodicVecField2D L r) (i : Fin 2) :
    galerkinLift2D L r s N u i = projLift L r s N (u i) := by rfl

@[grind =] theorem galerkinLift2D_coeff (r s : ℝ) (N : ℕ) (u : PeriodicVecField2D L r)
    (i : Fin 2) (k : Fin 2 → ℤ) :
    ((galerkinLift2D L r s N u) i).coeff k = if k ∈ modeBox 2 N then (u i).coeff k else 0 :=
  projLift_coeff L r s N (u i) k

theorem galerkinLift2D_same (s : ℝ) (N : ℕ) (u : PeriodicVecField2D L s) :
    galerkinLift2D L s s N u = galerkinProj2D L s N u := vecField2D_ext fun _ _ ↦ by simp

theorem inclusionVec_galerkinLift2D {r s t : ℝ} (h : t ≤ s) (N : ℕ) (u : PeriodicVecField2D L r) :
    inclusionVec2D h (galerkinLift2D L r s N u) = galerkinLift2D L r t N u :=
  vecField2D_ext fun _ _ ↦ by simp

theorem norm_galerkinLift2D_le (r s : ℝ) (N : ℕ) (u : PeriodicVecField2D L r) :
    ‖galerkinLift2D L r s N u‖ ≤ galerkinLiftBound L r s N * ‖u‖ :=
  (galerkinLift2D L r s N).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (galerkinLiftBound_nonneg L r s N) _) u

theorem isRealVec_galerkinLift2D (r s : ℝ) (N : ℕ) {u : PeriodicVecField2D L r}
    (hu : IsRealVec2D u) : IsRealVec2D (galerkinLift2D L r s N u) :=
  fun i ↦ by rw [galerkinLift2D_apply, ← projLift_conj, hu i]

theorem isZeroMeanVec_galerkinLift2D (r s : ℝ) (N : ℕ) {u : PeriodicVecField2D L r}
    (hu : IsZeroMeanVec2D u) : IsZeroMeanVec2D (galerkinLift2D L r s N u) :=
  ⟨by simp [hu.1], by simp [hu.2]⟩

theorem isDivFreeCoeff_galerkinLift2D (r s : ℝ) (N : ℕ) {u : PeriodicVecField2D L r}
    (hu : IsDivFreeCoeff2D u) : IsDivFreeCoeff2D (galerkinLift2D L r s N u) := fun k ↦ by
  by_cases hk : k ∈ modeBox 2 N <;> simp [hk, hu k]

theorem isSolenoidal2D_galerkinLift2D (r s : ℝ) (N : ℕ) {u : PeriodicVecField2D L r}
    (hu : IsSolenoidal2D u) : IsSolenoidal2D (galerkinLift2D L r s N u) :=
  ⟨isRealVec_galerkinLift2D L r s N hu.1, isZeroMeanVec_galerkinLift2D L r s N hu.2.1,
    isDivFreeCoeff_galerkinLift2D L r s N hu.2.2⟩

theorem lerayProj2D_galerkinLift2D (r s : ℝ) (N : ℕ) (u : PeriodicVecField2D L r) :
    lerayProj2D L s (galerkinLift2D L r s N u) = galerkinLift2D L r s N (lerayProj2D L r u) :=
  vecField2D_ext fun _ k ↦ by by_cases hk : k ∈ modeBox 2 N <;> simp [hk]

end GalerkinOperators

end PeriodicNavierStokes2D
