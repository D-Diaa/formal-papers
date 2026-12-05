module

public import PaperLib.Analysis.PDE.PeriodicNavierStokes.Convection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Spectral Strong `H¹` Navier--Stokes Solutions, `H²` Lifting, and Galerkin Projections

Reusable Fourier-space infrastructure for strong `H¹` solutions of 3D incompressible
Navier--Stokes on `𝕋³ = (ℝ / 2πℤ)³`: `H²` regularity predicate and canonical lift `toH2`,
bilinear `H¹ × H² → L²` convection `vecConvectH1`, Fourier-box Galerkin truncations
`galerkinLift` and `galerkinProj` with orthogonality and tail-decay estimates, the globally
`2`-Lipschitz radial clamp `clampBall`, and the spectral integral formulation `StrongNSSol` with
restriction monotonicity and the zero-solution witness.

## Main declarations

* `PeriodicNavierStokes.HasH2Reg`, `PeriodicNavierStokes.toH2`,
  `PeriodicNavierStokes.vecConvectH1`, `PeriodicNavierStokes.fourierBox`,
  `PeriodicNavierStokes.galerkinLift`, `PeriodicNavierStokes.galerkinProj`,
  `PeriodicNavierStokes.clampBall`.
* `PeriodicNavierStokes.StrongNSSol`, `PeriodicNavierStokes.StrongNSSol.mono`,
  `PeriodicNavierStokes.strongNSSol_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open PeriodicBox hiding mul mul_comm mul_assoc add_mul mul_add sub_mul mul_sub smul_mul mul_smul
  zero_mul mul_zero
open scoped ENNReal InnerProductSpace

namespace PeriodicNavierStokes

/-! ### 1. `H²` Regularity Lift, `H¹` Convection, Galerkin Projection, and Clamping -/

section RegularityAndOperators

private abbrev incl01 : VecSobolev 1 →L[ℂ] VecSobolev 0 := vecInclusion (by norm_num)

private abbrev incl12 : VecSobolev 2 →L[ℂ] VecSobolev 1 := vecInclusion (by norm_num)

private abbrev incl02 : VecSobolev 2 →L[ℂ] VecSobolev 0 := vecInclusion (by norm_num)

private abbrev lap0CLM : VecSobolev 2 →L[ℂ] VecSobolev 0 :=
  vecNegLaplacian.comp (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2))

private theorem mode_nn (s : ℝ) {r : ℝ} (u : VecSobolev r) (k : Fin 3 → ℤ) :
    0 ≤ (2 * Real.pi) ^ 3 * (1 + freqSq torusSides k) ^ s *
      ∑ i : Fin 3, ‖vecCoeff u k i‖ ^ 2 :=
  mul_nonneg (mul_nonneg (by positivity)
    (Real.rpow_nonneg (by linarith [freqSq_nonneg torusSides k]) s))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem vecCoeff_sum {ι : Type*} {s : ℝ} (S : Finset ι) (f : ι → VecSobolev s)
    (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (∑ x ∈ S, f x) k i = ∑ x ∈ S, vecCoeff (f x) k i := by
  have h1 : ∀ (c : ℂ) (x : ι),
      ((coeffCLM torusSides s k).comp
        (PiLp.proj 2 (fun _ : Fin 3 ↦ PeriodicBoxSobolev torusSides s) i)) (f x) =
      vecCoeff (f x) k i := fun _ _ ↦ by simp [vecCoeff_def]
  have hL := map_sum ((coeffCLM torusSides s k).comp
    (PiLp.proj 2 (fun _ : Fin 3 ↦ PeriodicBoxSobolev torusSides s) i)) f S
  simpa only [ContinuousLinearMap.comp_apply, coeffCLM_apply, PiLp.proj_apply, vecCoeff_def]
    using hL

theorem vecInclusion_injective {r s : ℝ} (hrs : r ≤ s) :
    Function.Injective (vecInclusion (s := s) hrs) := fun _ _ h ↦ vecSobolev_ext fun k i ↦ by
  simpa only [vecInclusion_coeff] using congrArg (fun w : VecSobolev r ↦ vecCoeff w k i) h

theorem norm_vecInclusion_of_eq {r s : ℝ} (h : r = s) (u : VecSobolev s) :
    ‖vecInclusion h.le u‖ = ‖u‖ := by subst h; simp

/-- Continuous linear functional extracting the `(k, i)`-th Fourier coefficient of
`u : VecSobolev s`. -/
def vecCoeffCLM (s : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) : VecSobolev s →L[ℂ] ℂ :=
  (coeffCLM torusSides s k).comp
    (PiLp.proj 2 (fun _ : Fin 3 ↦ PeriodicBoxSobolev torusSides s) i)

@[simp] theorem vecCoeffCLM_apply (s : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) (u : VecSobolev s) :
    vecCoeffCLM s k i u = vecCoeff u k i := by simp [vecCoeffCLM, vecCoeff_def]

theorem norm_vecCoeff_div (s : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) (u : VecSobolev s) :
    ‖vecCoeff u k i‖ ≤ (normWeight torusSides s k)⁻¹ * ‖u‖ :=
  (le_inv_mul_iff₀ (normWeight_pos torusSides s k)).2 <| by
    rw [vecCoeff_def]
    exact (norm_coeff_le (u i) k).trans <| (pow_le_pow_iff_left₀ (norm_nonneg _)
      (norm_nonneg _) two_ne_zero).1 <| by
        rw [vecSobolev_norm_sq_eq_sum]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (Finset.mem_univ i)

theorem aestronglyMeasurable_vecCoeff {s : ℝ} {μ : Measure ℝ} {v : ℝ → VecSobolev s}
    (hv : AEStronglyMeasurable v μ) (k : Fin 3 → ℤ) (i : Fin 3) :
    AEStronglyMeasurable (fun t ↦ vecCoeff (v t) k i) μ :=
  ((vecCoeffCLM s k i).continuous.comp_aestronglyMeasurable hv).congr
    (Eventually.of_forall fun _ ↦ vecCoeffCLM_apply _ _ _ _)

theorem integrableOn_vecCoeff {s : ℝ} {S : Set ℝ} {v : ℝ → VecSobolev s}
    (hv : IntegrableOn v S volume) (k : Fin 3 → ℤ) (i : Fin 3) :
    IntegrableOn (fun t ↦ vecCoeff (v t) k i) S volume :=
  ((vecCoeffCLM s k i).integrable_comp hv).congr
    (Eventually.of_forall fun _ ↦ vecCoeffCLM_apply _ _ _ _)

/-- Predicate asserting that `u : VecSobolev 1` lies in the image of `H² ↪ H¹`. -/
def HasH2Reg (u : VecSobolev 1) : Prop :=
  ∃ v : VecSobolev 2, vecInclusion (by norm_num : (1 : ℝ) ≤ 2) v = u

@[simp, grind =] theorem hasH2Reg_iff (u : VecSobolev 1) :
    HasH2Reg u ↔ ∃ v : VecSobolev 2, vecInclusion (by norm_num : (1 : ℝ) ≤ 2) v = u := Iff.rfl

/-- Canonical lift `VecSobolev 1 → VecSobolev 2` returning the unique `H²` preimage when
`HasH2Reg u` holds, and `0` otherwise. -/
def toH2 (u : VecSobolev 1) : VecSobolev 2 :=
  @dite _ (HasH2Reg u) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

theorem toH2_of_not_hasH2Reg {u : VecSobolev 1} (h : ¬ HasH2Reg u) : toH2 u = 0 := by
  unfold toH2; cases Classical.propDecidable (HasH2Reg u) with
  | isTrue h' => exact absurd h' h | isFalse _ => rfl

theorem vecInclusion_toH2 {u : VecSobolev 1} (h : HasH2Reg u) :
    vecInclusion (by norm_num : (1 : ℝ) ≤ 2) (toH2 u) = u := by
  unfold toH2; cases Classical.propDecidable (HasH2Reg u) with
  | isTrue h' => exact h'.choose_spec | isFalse h' => exact absurd h h'

@[simp] theorem toH2_vecInclusion (v : VecSobolev 2) :
    toH2 (vecInclusion (by norm_num : (1 : ℝ) ≤ 2) v) = v :=
  vecInclusion_injective (by norm_num : (1 : ℝ) ≤ 2) (vecInclusion_toH2 ⟨v, rfl⟩)

theorem vecCoeff_toH2 {u : VecSobolev 1} (h : HasH2Reg u) (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (toH2 u) k i = vecCoeff u k i := by
  rw [← vecInclusion_coeff (by norm_num : (1 : ℝ) ≤ 2), vecInclusion_toH2 h]

theorem vecInclusion_toH2_zero {u : VecSobolev 1} (h : HasH2Reg u) :
    vecInclusion (by norm_num : (0 : ℝ) ≤ 1) u =
      vecInclusion (by norm_num : (0 : ℝ) ≤ 2) (toH2 u) :=
  vecSobolev_ext fun _ _ ↦ by simp [vecCoeff_toH2 h]

theorem isRealValued_toH2 {u : VecSobolev 1} (h : HasH2Reg u) (hu : IsRealValued u) :
    IsRealValued (toH2 u) := (isRealValued_iff _).2 fun k i ↦ by
  simpa only [vecCoeff_toH2 h] using (isRealValued_iff _).1 hu k i

theorem isMeanZero_toH2 {u : VecSobolev 1} (h : HasH2Reg u) (hu : IsMeanZero u) :
    IsMeanZero (toH2 u) := (isMeanZero_iff _).2 fun i ↦ by
  simpa only [vecCoeff_toH2 h] using (isMeanZero_iff _).1 hu i

theorem isDivFree_toH2 {u : VecSobolev 1} (h : HasH2Reg u) (hu : IsDivFree u) :
    IsDivFree (toH2 u) := (isDivFree_iff _).2 fun k ↦ by
  simpa only [vecCoeff_toH2 h] using (isDivFree_iff _).1 hu k

theorem hasH2Reg_zero : HasH2Reg (0 : VecSobolev 1) := ⟨0, map_zero _⟩

@[simp] theorem toH2_zero : toH2 (0 : VecSobolev 1) = 0 := by
  simpa only [map_zero] using toH2_vecInclusion 0

theorem HasH2Reg.add {u v : VecSobolev 1} (hu : HasH2Reg u) (hv : HasH2Reg v) :
    HasH2Reg (u + v) :=
  ⟨toH2 u + toH2 v, by rw [map_add, vecInclusion_toH2 hu, vecInclusion_toH2 hv]⟩

theorem HasH2Reg.sub {u v : VecSobolev 1} (hu : HasH2Reg u) (hv : HasH2Reg v) :
    HasH2Reg (u - v) :=
  ⟨toH2 u - toH2 v, by rw [map_sub, vecInclusion_toH2 hu, vecInclusion_toH2 hv]⟩

theorem toH2_add {u v : VecSobolev 1} (hu : HasH2Reg u) (hv : HasH2Reg v) :
    toH2 (u + v) = toH2 u + toH2 v := vecInclusion_injective (by norm_num : (1 : ℝ) ≤ 2) <| by
  rw [vecInclusion_toH2 (hu.add hv), map_add, vecInclusion_toH2 hu, vecInclusion_toH2 hv]

theorem toH2_sub {u v : VecSobolev 1} (hu : HasH2Reg u) (hv : HasH2Reg v) :
    toH2 (u - v) = toH2 u - toH2 v := vecInclusion_injective (by norm_num : (1 : ℝ) ≤ 2) <| by
  rw [vecInclusion_toH2 (hu.sub hv), map_sub, vecInclusion_toH2 hu, vecInclusion_toH2 hv]

/-- Directional vector convection `(u · ∇) v : VecSobolev 1 → VecSobolev 2 → VecSobolev 0`. -/
def vecConvectH1 (u : VecSobolev 1) (v : VecSobolev 2) : VecSobolev 0 :=
  vecConvect (by norm_num : (3 : ℝ) / 4 < 1) u (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) v)

theorem vecConvectH1_def (u : VecSobolev 1) (v : VecSobolev 2) :
    vecConvectH1 u v = vecConvect (by norm_num : (3 : ℝ) / 4 < 1) u
      (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) v) := by rfl

@[simp, grind =] theorem vecCoeff_vecConvectH1 (u : VecSobolev 1) (v : VecSobolev 2)
    (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (vecConvectH1 u v) k i = ∑ j : Fin 3, ∑' m : Fin 3 → ℤ,
      vecCoeff u m j * (Complex.I * (((k - m) j : ℝ) : ℂ) * vecCoeff v (k - m) i) := by
  simp [vecConvectH1_def]

theorem norm_vecConvectH1_le (u : VecSobolev 1) (v : VecSobolev 2) :
    ‖vecConvectH1 u v‖ ≤ 3 * prodConst 1 * ‖u‖ * ‖v‖ := by
  rw [vecConvectH1_def]
  simpa only [norm_vecInclusion_of_eq (by norm_num : (1 : ℝ) + 1 = 2)] using
    norm_vecConvect_le (by norm_num : (3 : ℝ) / 4 < 1) u
      (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) v)

theorem vecConvectH1_add_left (u₁ u₂ : VecSobolev 1) (v : VecSobolev 2) :
    vecConvectH1 (u₁ + u₂) v = vecConvectH1 u₁ v + vecConvectH1 u₂ v :=
  vecConvect_add_left _ _ _ _

theorem vecConvectH1_add_right (u : VecSobolev 1) (v₁ v₂ : VecSobolev 2) :
    vecConvectH1 u (v₁ + v₂) = vecConvectH1 u v₁ + vecConvectH1 u v₂ := by
  simp only [vecConvectH1_def, map_add, vecConvect_add_right]

theorem vecConvectH1_sub_left (u₁ u₂ : VecSobolev 1) (v : VecSobolev 2) :
    vecConvectH1 (u₁ - u₂) v = vecConvectH1 u₁ v - vecConvectH1 u₂ v :=
  vecConvect_sub_left _ _ _ _

theorem vecConvectH1_sub_right (u : VecSobolev 1) (v₁ v₂ : VecSobolev 2) :
    vecConvectH1 u (v₁ - v₂) = vecConvectH1 u v₁ - vecConvectH1 u v₂ := by
  simp only [vecConvectH1_def, map_sub, vecConvect_sub_right]

theorem vecConvectH1_smul_left (c : ℂ) (u : VecSobolev 1) (v : VecSobolev 2) :
    vecConvectH1 (c • u) v = c • vecConvectH1 u v := vecConvect_smul_left _ _ _ _

theorem vecConvectH1_smul_right (c : ℂ) (u : VecSobolev 1) (v : VecSobolev 2) :
    vecConvectH1 u (c • v) = c • vecConvectH1 u v := by
  simp only [vecConvectH1_def, map_smul, vecConvect_smul_right]

@[simp] theorem vecConvectH1_zero_left (v : VecSobolev 2) : vecConvectH1 0 v = 0 :=
  vecConvect_zero_left _ _

@[simp] theorem vecConvectH1_zero_right (u : VecSobolev 1) : vecConvectH1 u 0 = 0 := by
  simp [vecConvectH1_def]

theorem isRealValued_vecConvectH1 {u : VecSobolev 1} {v : VecSobolev 2}
    (hu : IsRealValued u) (hv : IsRealValued v) : IsRealValued (vecConvectH1 u v) :=
  isRealValued_vecConvect _ hu (hv.vecInclusion _)

theorem re_inner_vecConvectH1_self {u : VecSobolev 1} (hu : IsRealValued u)
    (hdiv : IsDivFree u) (v : VecSobolev 2) :
    (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 2) v, vecConvectH1 u v⟫_ℂ).re = 0 := by
  have h := re_inner_vecConvect_self (by norm_num : (3 : ℝ) / 4 < 1) hu hdiv
    (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) v)
  rwa [vecInclusion_comp] at h

theorem re_inner_vecNegLaplacian_vecConvectH1_eq {u : VecSobolev 2}
    (hu : IsRealValued u) (hdiv : IsDivFree u) :
    (⟪vecNegLaplacian (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) u),
        vecConvectH1 (vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u) u⟫_ℂ).re =
      -(⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (spectralCurl u),
          vecConvectH1 (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl u))
            u⟫_ℂ).re :=
  re_inner_vecNegLaplacian_vecConvect_eq hu hdiv

theorem exists_norm_re_inner_vecNegLaplacian_vecConvectH1_le :
    ∃ C₀ > 0, ∀ u : VecSobolev 2, IsRealValued u → IsDivFree u →
      |(⟪vecNegLaplacian (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) u),
          vecConvectH1 (vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u) u⟫_ℂ).re| ≤
        C₀ * ‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ ^ ((7 : ℝ) / 5) *
          ‖u‖ ^ ((8 : ℝ) / 5) := exists_norm_re_inner_vecNegLaplacian_vecConvect_le

theorem continuous_vecConvectH1 :
    Continuous (fun p : VecSobolev 1 × VecSobolev 2 ↦ vecConvectH1 p.1 p.2) :=
  (LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ vecConvectH1 vecConvectH1_add_left
    vecConvectH1_smul_left vecConvectH1_add_right vecConvectH1_smul_right)
    (3 * prodConst 1) norm_vecConvectH1_le).continuous₂

theorem vecConvectH1_eq_lInfConvect (u v : VecSobolev 2) :
    vecConvectH1 (vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u) v =
      lInfConvect (by norm_num : (3 : ℝ) / 2 < 2) u
        (vecInclusion (by norm_num : (1 : ℝ) ≤ 2) v) :=
  vecSobolev_ext fun _ _ ↦ by simp

/-- Finite symmetric Fourier box `[-N, N]³ ⊂ ℤ³` retaining modes with `|k_j| ≤ N`. -/
def fourierBox (N : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

theorem fourierBox_def (N : ℕ) :
    fourierBox N = Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(N : ℤ)) (N : ℤ) := by rfl

@[simp] theorem mem_fourierBox {N : ℕ} {k : Fin 3 → ℤ} :
    k ∈ fourierBox N ↔ ∀ j : Fin 3, (k j).natAbs ≤ N := by
  simp only [fourierBox_def, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun _ ↦ by omega

theorem fourierBox_mono {N M : ℕ} (h : N ≤ M) : fourierBox N ⊆ fourierBox M :=
  fun _ hk ↦ mem_fourierBox.2 fun j ↦ (mem_fourierBox.1 hk j).trans h

theorem box_sup_subset (S : Finset (Fin 3 → ℤ)) :
    S ⊆ fourierBox (S.sup fun k ↦ Finset.univ.sup fun j : Fin 3 ↦ (k j).natAbs) :=
  fun k hk ↦ mem_fourierBox.2 fun j ↦
    (Finset.le_sup (f := fun j : Fin 3 ↦ (k j).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun k ↦ Finset.univ.sup fun j : Fin 3 ↦ (k j).natAbs) hk)

/-- Continuous Galerkin Fourier-box truncation and Sobolev lift
`P_N : VecSobolev r →L[ℂ] VecSobolev s` (`r ≤ s`) retaining modes with `∀ j, (k j).natAbs ≤ N`. -/
def galerkinLift {r s : ℝ} (N : ℕ) (hrs : r ≤ s) : VecSobolev r →L[ℂ] VecSobolev s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ofComponents fun i ↦
        { coeff := fun k ↦ if ∀ j : Fin 3, (k j).natAbs ≤ N then vecCoeff u k i else 0
          memℓp := by
            rw [memℓp_gen_iff (by norm_num)]; simp only [ENNReal.toReal_ofNat]
            exact summable_of_ne_finset_zero (s := fourierBox N) fun k hk ↦ by
              simp [show ¬ ∀ j : Fin 3, (k j).natAbs ≤ N from
                fun h ↦ hk (mem_fourierBox.2 h)] }
      map_add' := fun _ _ ↦ vecSobolev_ext fun _ _ ↦ by simp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ vecSobolev_ext fun _ _ ↦ by simp }
    ((1 + 3 * (N : ℝ) ^ 2) ^ ((s - r) / 2)) fun u ↦ by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, show ((1 + 3 * (N : ℝ) ^ 2) ^ ((s - r) / 2)) ^ 2 =
          (1 + 3 * (N : ℝ) ^ 2) ^ (s - r) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf]
      refine hasSum_le (fun k ↦ ?_) (hasSum_vecSobolev_norm_sq _)
        ((hasSum_vecSobolev_norm_sq u).mul_left _)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, vecCoeff_ofComponents]
      by_cases hk : ∀ j : Fin 3, (k j).natAbs ≤ N
      · have hp : 0 < 1 + freqSq torusSides k := by linarith [freqSq_nonneg torusSides k]
        have hf : freqSq torusSides k ≤ 3 * (N : ℝ) ^ 2 := by
          rw [freqSq_torusSides, Fin.sum_univ_three]
          have hj (j : Fin 3) : (k j : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
            have : |(k j : ℝ)| ≤ (N : ℝ) := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hk j
            nlinarith [sq_abs (k j : ℝ), abs_nonneg (k j : ℝ)]
          linarith [hj 0, hj 1, hj 2]
        have hpow : (1 + freqSq torusSides k) ^ s ≤
            (1 + 3 * (N : ℝ) ^ 2) ^ (s - r) * (1 + freqSq torusSides k) ^ r := by
          rw [← sub_add_cancel s r, Real.rpow_add hp, sub_add_cancel]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hp.le (by linarith) (sub_nonneg.2 hrs))
            (Real.rpow_nonneg hp.le _)
        simp_rw [ite_eq_left hk]
        nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
          (show (0 : ℝ) ≤ (2 * Real.pi) ^ 3 by positivity))
          (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖vecCoeff u k i‖)]
      · simp_rw [ite_eq_right hk]; simpa using mul_nonneg (by positivity) (mode_nn r u k)

@[simp, grind =] theorem vecCoeff_galerkinLift {r s : ℝ} (N : ℕ) (hrs : r ≤ s) (u : VecSobolev r)
    (k : Fin 3 → ℤ) (i : Fin 3) : vecCoeff (galerkinLift N hrs u) k i =
      if ∀ j : Fin 3, (k j).natAbs ≤ N then vecCoeff u k i else 0 := by simp [galerkinLift]

theorem norm_galerkinLift_le {r s : ℝ} (N : ℕ) (hrs : r ≤ s) (u : VecSobolev r) :
    ‖galerkinLift N hrs u‖ ≤ (1 + 3 * (N : ℝ) ^ 2) ^ ((s - r) / 2) * ‖u‖ :=
  ((galerkinLift N hrs).le_opNorm u).trans <|
    mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg u)

theorem vecInclusion_galerkinLift {r s : ℝ} (N : ℕ) (hrs : r ≤ s) (u : VecSobolev r) :
    vecInclusion hrs (galerkinLift N hrs u) = galerkinLift N le_rfl u :=
  vecSobolev_ext fun _ _ ↦ by simp [vecCoeff_galerkinLift]

theorem isRealValued_galerkinLift {r s : ℝ} (N : ℕ) (hrs : r ≤ s) {u : VecSobolev r}
    (hu : IsRealValued u) : IsRealValued (galerkinLift N hrs u) :=
  (isRealValued_iff _).2 fun k i ↦ by
    simp only [vecCoeff_galerkinLift, Pi.neg_apply, Int.natAbs_neg, (isRealValued_iff _).1 hu k i]
    split_ifs <;> simp

theorem isMeanZero_galerkinLift {r s : ℝ} (N : ℕ) (hrs : r ≤ s) {u : VecSobolev r}
    (hu : IsMeanZero u) : IsMeanZero (galerkinLift N hrs u) :=
  (isMeanZero_iff _).2 fun i ↦ by
    simp only [vecCoeff_galerkinLift, (isMeanZero_iff _).1 hu i, ite_self]

theorem isDivFree_galerkinLift {r s : ℝ} (N : ℕ) (hrs : r ≤ s) {u : VecSobolev r}
    (hu : IsDivFree u) : IsDivFree (galerkinLift N hrs u) := (isDivFree_iff _).2 fun k ↦ by
  by_cases hk : ∀ j : Fin 3, (k j).natAbs ≤ N
  · simp_rw [vecCoeff_galerkinLift, ite_eq_left hk]; exact (isDivFree_iff _).1 hu k
  · simp_rw [vecCoeff_galerkinLift, ite_eq_right hk]; simp

/-- Galerkin Fourier-box truncation `P_N : VecSobolev s →L[ℂ] VecSobolev s`, retaining modes
with `∀ j, (k j).natAbs ≤ N`. -/
def galerkinProj {s : ℝ} (N : ℕ) : VecSobolev s →L[ℂ] VecSobolev s := galerkinLift N le_rfl

theorem galerkinProj_def {s : ℝ} (N : ℕ) :
    galerkinProj (s := s) N = galerkinLift N le_rfl := by rfl

@[simp, grind =] theorem vecCoeff_galerkinProj {s : ℝ} (N : ℕ) (u : VecSobolev s)
    (k : Fin 3 → ℤ) (i : Fin 3) : vecCoeff (galerkinProj N u) k i =
      if ∀ j : Fin 3, (k j).natAbs ≤ N then vecCoeff u k i else 0 :=
  vecCoeff_galerkinLift N le_rfl u k i

theorem norm_galerkinProj_le {s : ℝ} (N : ℕ) (u : VecSobolev s) : ‖galerkinProj N u‖ ≤ ‖u‖ := by
  rw [galerkinProj_def]; simpa using norm_galerkinLift_le N (le_refl s) u

theorem galerkinProj_comp_of_le {s : ℝ} {N M : ℕ} (h : N ≤ M) (u : VecSobolev s) :
    galerkinProj N (galerkinProj M u) = galerkinProj N u := vecSobolev_ext fun k _ ↦ by
  simp only [vecCoeff_galerkinProj]; by_cases hN : ∀ j : Fin 3, (k j).natAbs ≤ N
  · simp [ite_eq_left hN, ite_eq_left fun j ↦ (hN j).trans h]
  · simp [ite_eq_right hN]

theorem galerkinProj_comp_of_ge {s : ℝ} {N M : ℕ} (h : N ≤ M) (u : VecSobolev s) :
    galerkinProj M (galerkinProj N u) = galerkinProj N u := vecSobolev_ext fun k _ ↦ by
  simp only [vecCoeff_galerkinProj]; by_cases hN : ∀ j : Fin 3, (k j).natAbs ≤ N
  · simp [ite_eq_left hN, ite_eq_left fun j ↦ (hN j).trans h]
  · simp [ite_eq_right hN]

@[simp] theorem galerkinProj_idem {s : ℝ} (N : ℕ) (u : VecSobolev s) :
    galerkinProj N (galerkinProj N u) = galerkinProj N u := galerkinProj_comp_of_le le_rfl u

theorem isRealValued_galerkinProj {s : ℝ} (N : ℕ) {u : VecSobolev s} (hu : IsRealValued u) :
    IsRealValued (galerkinProj N u) := isRealValued_galerkinLift N le_rfl hu

theorem isMeanZero_galerkinProj {s : ℝ} (N : ℕ) {u : VecSobolev s} (hu : IsMeanZero u) :
    IsMeanZero (galerkinProj N u) := isMeanZero_galerkinLift N le_rfl hu

theorem isDivFree_galerkinProj {s : ℝ} (N : ℕ) {u : VecSobolev s} (hu : IsDivFree u) :
    IsDivFree (galerkinProj N u) := isDivFree_galerkinLift N le_rfl hu

theorem inner_galerkinProj_symm {s : ℝ} (N : ℕ) (u v : VecSobolev s) :
    ⟪galerkinProj N u, v⟫_ℂ = ⟪u, galerkinProj N v⟫_ℂ :=
  (hasSum_vecSobolev_inner _ _).unique <| (hasSum_vecSobolev_inner _ _).congr_fun fun _ ↦
    congrArg _ <| Finset.sum_congr rfl fun _ _ ↦ by
      simp only [vecCoeff_galerkinProj]; split_ifs <;> simp

theorem norm_sq_galerkinProj {s : ℝ} (N : ℕ) (u : VecSobolev s) :
    ‖galerkinProj N u‖ ^ 2 = ∑ k ∈ fourierBox N,
      (2 * Real.pi) ^ 3 * (1 + freqSq torusSides k) ^ s * ∑ i : Fin 3, ‖vecCoeff u k i‖ ^ 2 := by
  rw [(hasSum_vecSobolev_norm_sq (galerkinProj N u)).unique <|
    hasSum_sum_of_ne_finset_zero (s := fourierBox N) fun k hk ↦ by
      simp [show ¬ ∀ j : Fin 3, (k j).natAbs ≤ N from fun h ↦ hk (mem_fourierBox.2 h)]]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [mem_fourierBox.1 hk]

theorem norm_sq_sub_galerkinProj {s : ℝ} (N : ℕ) (u : VecSobolev s) :
    ‖u - galerkinProj N u‖ ^ 2 = ‖u‖ ^ 2 - ‖galerkinProj N u‖ ^ 2 := by
  have h := norm_add_sq (𝕜 := ℂ) (u - galerkinProj N u) (galerkinProj N u)
  rw [sub_add_cancel, inner_sub_left, inner_galerkinProj_symm, galerkinProj_idem,
    ← inner_galerkinProj_symm, sub_self, map_zero] at h; linarith

theorem norm_sq_galerkinProj_sub_le {s : ℝ} {N M : ℕ} (h : N ≤ M) (u : VecSobolev s) :
    ‖galerkinProj M u - galerkinProj N u‖ ^ 2 = ‖galerkinProj M u‖ ^ 2 - ‖galerkinProj N u‖ ^ 2 ∧
    ‖galerkinProj M u - galerkinProj N u‖ ^ 2 ≤ ‖u - galerkinProj N u‖ ^ 2 := by
  have h1 : ‖galerkinProj M u - galerkinProj N u‖ ^ 2 =
      ‖galerkinProj M u‖ ^ 2 - ‖galerkinProj N u‖ ^ 2 := by
    have he := norm_add_sq (𝕜 := ℂ) (galerkinProj M u - galerkinProj N u) (galerkinProj N u)
    rw [sub_add_cancel, inner_sub_left, ← inner_galerkinProj_symm, galerkinProj_comp_of_le h,
      ← inner_galerkinProj_symm, galerkinProj_idem, sub_self, map_zero] at he; linarith
  exact ⟨h1, by
    rw [h1, norm_sq_sub_galerkinProj]
    have := norm_galerkinProj_le M u; nlinarith [norm_nonneg (galerkinProj M u)]⟩

theorem norm_sq_sub_galerkinProj_le_tail {r s : ℝ} (hrs : r ≤ s) (N : ℕ)
    (u : VecSobolev s) : ‖vecInclusion hrs (u - galerkinProj N u)‖ ^ 2 ≤
      (1 + (N : ℝ) ^ 2) ^ (r - s) * ‖u - galerkinProj N u‖ ^ 2 := by
  refine hasSum_le (fun k ↦ ?_) (hasSum_vecSobolev_norm_sq _)
    ((hasSum_vecSobolev_norm_sq _).mul_left _)
  by_cases hk : k ∈ fourierBox N
  · simp [vecInclusion_coeff, mem_fourierBox.1 hk]
  · obtain ⟨j, hj⟩ := not_forall.1 (mt mem_fourierBox.2 hk)
    have hkj : (N : ℝ) ^ 2 ≤ freqSq torusSides k := by
      have h1 : (N : ℝ) ≤ |(k j : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast le_of_not_ge hj
      rw [freqSq_torusSides]
      exact ((pow_le_pow_left₀ (Nat.cast_nonneg N) h1 2).trans_eq (sq_abs _)).trans
        (Finset.single_le_sum (fun m _ ↦ sq_nonneg (k m : ℝ)) (Finset.mem_univ j))
    have hp : 0 < 1 + freqSq torusSides k := by linarith [freqSq_nonneg torusSides k]
    have hpow : (1 + freqSq torusSides k) ^ r ≤
        (1 + (N : ℝ) ^ 2) ^ (r - s) * (1 + freqSq torusSides k) ^ s := by
      rw [← sub_add_cancel r s, Real.rpow_add hp, sub_add_cancel]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith) (sub_nonpos.2 hrs)) (Real.rpow_nonneg hp.le _)
    simp only [vecInclusion_coeff]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
      (show (0 : ℝ) ≤ (2 * Real.pi) ^ 3 by positivity))
      (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
        sq_nonneg ‖vecCoeff (u - galerkinProj N u) k i‖)]

theorem tendsto_galerkinProj {s : ℝ} (u : VecSobolev s) :
    Tendsto (fun N ↦ galerkinProj N u) atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun N ↦ ‖galerkinProj N u - u‖ ^ 2) atTop (𝓝 0) :=
    Metric.tendsto_atTop.2 fun ε hε ↦ by
      obtain ⟨S, hS⟩ := Filter.mem_atTop_sets.1
        ((hasSum_vecSobolev_norm_sq u) (Metric.ball_mem_nhds (‖u‖ ^ 2) hε))
      refine ⟨S.sup fun k ↦ Finset.univ.sup fun j : Fin 3 ↦ (k j).natAbs, fun N hN ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), norm_sub_rev,
        norm_sq_sub_galerkinProj, ← abs_of_nonneg (sub_nonneg.2 (by
          have := norm_galerkinProj_le N u; nlinarith [norm_nonneg (galerkinProj N u)])),
        abs_sub_comm, ← Real.dist_eq, norm_sq_galerkinProj]
      exact hS (fourierBox N) ((box_sup_subset S).trans (fourierBox_mono hN))
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

theorem tendsto_sub_galerkinProj_sq {s : ℝ} (u : VecSobolev s) :
    Tendsto (fun N ↦ ‖u - galerkinProj N u‖ ^ 2) atTop (𝓝 0) := by
  simpa only [zero_pow two_ne_zero] using ((tendsto_iff_norm_sub_tendsto_zero.1
    (tendsto_galerkinProj u)).congr fun _ ↦ norm_sub_rev _ _).pow 2

theorem galerkinProj_eq_basis_sum {s : ℝ} (N : ℕ) (u : VecSobolev s) :
    galerkinProj N u = ∑ k ∈ fourierBox N, ∑ i : Fin 3,
      vecCoeff u k i • vecSingle s k (Pi.single i 1) := vecSobolev_ext fun m j ↦ by
  rw [vecCoeff_galerkinProj, vecCoeff_sum]; by_cases hm : ∀ r : Fin 3, (m r).natAbs ≤ N
  · rw [ite_eq_left hm, Finset.sum_eq_single m (fun k _ hkm ↦ by
      rw [vecCoeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hkm])
      (fun h ↦ absurd (mem_fourierBox.2 hm) h), vecCoeff_sum]; simp [Pi.single_apply]
  · rw [ite_eq_right hm]; exact (Finset.sum_eq_zero fun k hk ↦ by
      rw [vecCoeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
        simp [show m ≠ k from fun h ↦ hm (mem_fourierBox.1 (h ▸ hk))]).symm

theorem aestronglyMeasurable_of_vecCoeff {s : ℝ} {μ : Measure ℝ} {v : ℝ → VecSobolev s}
    (h : ∀ k i, AEStronglyMeasurable (fun t ↦ vecCoeff (v t) k i) μ) :
    AEStronglyMeasurable v μ :=
  aestronglyMeasurable_of_tendsto_ae atTop (f := fun N t ↦ galerkinProj N (v t))
    (fun N ↦ by
      simp_rw [galerkinProj_eq_basis_sum]
      exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (h k i).smul_const _)
    (Eventually.of_forall fun t ↦ tendsto_galerkinProj (v t))

/-- Globally `2`-Lipschitz radial clamp onto the closed ball of radius `max R 0` in
`VecSobolev 1`. -/
def clampBall (R : ℝ) (v : VecSobolev 1) : VecSobolev 1 :=
  if R ≤ 0 then 0 else (R / max R ‖v‖) • v

theorem clampBall_def (R : ℝ) (v : VecSobolev 1) :
    clampBall R v = if R ≤ 0 then 0 else (R / max R ‖v‖) • v := by rfl

theorem clampBall_eq_self {R : ℝ} {v : VecSobolev 1} (hR : 0 < R) (hv : ‖v‖ ≤ R) :
    clampBall R v = v := by
  rw [clampBall_def, ite_eq_right (not_le.2 hR), max_eq_left hv, div_self hR.ne', one_smul]

theorem norm_clampBall_le {R : ℝ} (hR : 0 ≤ R) (v : VecSobolev 1) : ‖clampBall R v‖ ≤ R := by
  rw [clampBall_def]; split_ifs with h1
  · simpa using hR
  · push Not at h1; rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
    exact (div_le_iff₀ (h1.trans_le (le_max_left _ _))).2
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hR)

theorem norm_clampBall_sub_le (R : ℝ) (u v : VecSobolev 1) :
    ‖clampBall R u - clampBall R v‖ ≤ 2 * ‖u - v‖ := by
  by_cases hR : R ≤ 0
  · simp [clampBall_def, hR]
  push Not at hR; set a := max R ‖u‖; set b := max R ‖v‖
  have ha : 0 < a := hR.trans_le (le_max_left _ _)
  have hb : 0 < b := hR.trans_le (le_max_left _ _)
  rw [clampBall_def, clampBall_def, ite_eq_right (not_le.2 hR), ite_eq_right (not_le.2 hR),
    show (R / a) • u - (R / b) • v = (R / a) • (u - v) + (R * (b - a) / (a * b)) • v by
      symm; rw [smul_sub, sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul,
        show -(R / a) + R * (b - a) / (a * b) = -(R / b) by field_simp [ha.ne', hb.ne']; ring,
        neg_smul, ← sub_eq_add_neg]]
  have h1 := norm_add_le ((R / a) • (u - v)) ((R * (b - a) / (a * b)) • v)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le ha.le), Real.norm_eq_abs,
    abs_div, abs_mul, abs_mul, abs_of_pos hR, abs_of_pos ha, abs_of_pos hb,
    show R * |b - a| / (a * b) * ‖v‖ = (R / a) * (‖v‖ / b) * |b - a| by ring] at h1
  have hab := abs_le.1 (abs_norm_sub_norm_le u v)
  have hba : |b - a| ≤ ‖u - v‖ := abs_le.2 ⟨by
      have : a - b ≤ ‖u - v‖ := sub_le_iff_le_add.2 (max_le
        (by linarith [le_max_left R ‖v‖, norm_nonneg (u - v)])
        (by linarith [le_max_right R ‖v‖, hab.2])); linarith,
    sub_le_iff_le_add.2 (max_le (by linarith [le_max_left R ‖u‖, norm_nonneg (u - v)])
      (by linarith [le_max_right R ‖u‖, hab.1]))⟩
  have hprod : (R / a) * (‖v‖ / b) ≤ 1 := by
    nlinarith [(div_le_one ha).2 (le_max_left R ‖u‖), (div_le_one hb).2 (le_max_right R ‖v‖),
      div_nonneg hR.le ha.le, div_nonneg (norm_nonneg v) hb.le]
  nlinarith [(div_le_one ha).2 (le_max_left R ‖u‖), norm_nonneg (u - v), abs_nonneg (b - a)]

theorem continuous_clampBall (R : ℝ) : Continuous (clampBall R) :=
  (LipschitzWith.of_dist_le_mul (f := clampBall R) (K := 2) fun x y ↦ by
    simpa [dist_eq_norm] using norm_clampBall_sub_le R x y).continuous

theorem norm_vecConvectH1_sub_le (u₁ u₂ : VecSobolev 1) (v₁ v₂ : VecSobolev 2)
    (h1 : vecInclusion (by norm_num : (1 : ℝ) ≤ 2) v₁ = u₁)
    (h2 : vecInclusion (by norm_num : (1 : ℝ) ≤ 2) v₂ = u₂) :
    ‖vecConvectH1 u₁ v₁ - vecConvectH1 u₂ v₂‖ ≤
      2 * max (3 * prodConst 1) (3 * embeddingConst torusSides 2) *
        Real.sqrt ‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) (u₁ - u₂)‖ *
        (1 + ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by
  set C := max (3 * prodConst 1) (3 * embeddingConst torusSides 2)
  have hC : 0 ≤ C := (mul_nonneg (by norm_num) (prodConst_nonneg 1)).trans (le_max_left _ _)
  have hsp : vecConvectH1 u₁ v₁ - vecConvectH1 u₂ v₂ =
      vecConvectH1 (u₁ - u₂) v₁ + lInfConvect (by norm_num : (3 : ℝ) / 2 < 2) v₂ (u₁ - u₂) := by
    have hl : vecConvectH1 u₂ (v₁ - v₂) =
        lInfConvect (by norm_num : (3 : ℝ) / 2 < 2) v₂ (u₁ - u₂) := by
      rw [show vecConvectH1 u₂ (v₁ - v₂) = vecConvectH1 (incl12 v₂) (v₁ - v₂) by rw [h2],
        vecConvectH1_eq_lInfConvect, map_sub, h1, h2]
    rw [← hl, vecConvectH1_sub_left, vecConvectH1_sub_right]; abel
  have hbil : ‖vecConvectH1 u₁ v₁ - vecConvectH1 u₂ v₂‖ ≤ C * (‖u₁ - u₂‖ * (‖v₁‖ + ‖v₂‖)) := by
    rw [hsp, mul_add, mul_add]
    refine (norm_add_le _ _).trans (add_le_add
      ((norm_vecConvectH1_le _ _).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      ((norm_lInfConvect_le (by norm_num : (3 : ℝ) / 2 < 2) v₂ _).trans (by
        rw [mul_assoc, mul_comm ‖v₂‖]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))
  have hi := vecSobolev_interpolation (r := 0) (t := 1) (θ := 1 / 2)
    (by norm_num) (by norm_num : (1 : ℝ) ≤ 2) (by norm_num) (by norm_num) (by norm_num) (v₁ - v₂)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, map_sub, h1, h2,
    show incl02 (v₁ - v₂) = incl01 (u₁ - u₂) by
      rw [← vecInclusion_comp (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2),
        map_sub, h1, h2], ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hi
  set c := ‖v₁‖ + ‖v₂‖; set r := Real.sqrt c
  have hc0 : 0 ≤ c := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hr2 : r ^ 2 = c := Real.sq_sqrt hc0
  have hr3 : r * c ≤ 2 * (1 + ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by
    have hle : r * r ^ 2 ≤ 1 + (r ^ 2) ^ 2 := by
      rcases le_or_gt r 1 with h | h <;> nlinarith [Real.sqrt_nonneg c]
    have hsq : c ^ 2 ≤ 2 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by
      dsimp only [c]; nlinarith [sq_nonneg (‖v₁‖ - ‖v₂‖)]
    rw [hr2] at hle; linarith
  have hu : ‖u₁ - u₂‖ * c ≤ Real.sqrt ‖incl01 (u₁ - u₂)‖ * (r * c) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hi.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (norm_sub_le v₁ v₂))
        (Real.sqrt_nonneg _))) hc0
  have hfin := hbil.trans (mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_left hr3 (Real.sqrt_nonneg _))) hC)
  change ‖vecConvectH1 u₁ v₁ - vecConvectH1 u₂ v₂‖ ≤
    2 * C * Real.sqrt ‖incl01 (u₁ - u₂)‖ * (1 + ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2)
  linarith

theorem exists_vecSobolev_of_box_bound {s : ℝ} (hs : 0 ≤ s) (w : VecSobolev 0)
    {B : ℝ} (hB : ∀ K : ℕ, ∑ k ∈ fourierBox K, (2 * Real.pi) ^ 3 *
      (1 + freqSq torusSides k) ^ s * ∑ i : Fin 3, ‖vecCoeff w k i‖ ^ 2 ≤ B) :
    ∃ v : VecSobolev s, vecInclusion hs v = w ∧ ‖v‖ ^ 2 ≤ B := by
  have hmem (i : Fin 3) : Memℓp (fun k ↦ normWeight torusSides s k • (w i).coeff k) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    exact (summable_of_sum_le (f := fun k ↦ (normWeight torusSides s k * ‖vecCoeff w k i‖) ^ 2)
      (c := B) (fun _ ↦ sq_nonneg _) fun S ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (box_sup_subset S) fun _ _ _ ↦ sq_nonneg _).trans <|
        (Finset.sum_le_sum fun k _ ↦ by
          rw [mul_pow, normWeight_sq, boxVol_torusSides]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
            (f := fun j : Fin 3 ↦ ‖vecCoeff w k j‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
            (mul_nonneg (by positivity)
              (Real.rpow_nonneg (by linarith [freqSq_nonneg torusSides k]) s))).trans (hB _)).congr
      fun k ↦ by simp only [ENNReal.toReal_ofNat, norm_smul,
        Real.norm_of_nonneg (normWeight_nonneg _ _ _), vecCoeff_def, Real.rpow_two]
  let v : VecSobolev s := ofComponents fun i ↦ ⟨(w i).coeff, hmem i⟩
  refine ⟨v, vecSobolev_ext fun _ _ ↦ by simp [v, vecCoeff_def],
    le_of_tendsto ((tendsto_galerkinProj v).norm.pow 2) (Eventually.of_forall fun K ↦ ?_)⟩
  rw [norm_sq_galerkinProj]; simpa only [v, vecCoeff_ofComponents, ← vecCoeff_def] using hB K

end RegularityAndOperators

/-! ### 2. Spectral Strong `H¹` Navier--Stokes Solutions -/

section StrongSolution

/-- A curve `u : ℝ → VecSobolev 1` is a **spectral strong `H¹` Navier--Stokes solution** on
`[0, T]` with viscosity `ν`, initial datum `u₀`, and forcing `f : ℝ → VecSobolev 0` if `0 ≤ T`,
`u 0 = u₀`, `u t` is real-valued, mean-zero, and divergence-free on `[0, T]`,
`u ∈ C([0, T]; H¹) ∩ L²(0, T; H²)`, and every Fourier mode satisfies the projected
Navier--Stokes integral equation on `[0, T]`. -/
def StrongNSSol (ν T : ℝ) (u₀ : VecSobolev 1) (f : ℝ → VecSobolev 0)
    (u : ℝ → VecSobolev 1) : Prop :=
  0 ≤ T ∧ u 0 = u₀ ∧
  (∀ t ∈ Icc 0 T, IsRealValued (u t) ∧ IsMeanZero (u t) ∧ IsDivFree (u t)) ∧
  ContinuousOn u (Icc 0 T) ∧ (∀ᵐ t ∂volume.restrict (Icc 0 T), HasH2Reg (u t)) ∧
  AEStronglyMeasurable (fun t ↦ toH2 (u t)) (volume.restrict (Icc 0 T)) ∧
  IntegrableOn (fun t ↦ ‖toH2 (u t)‖ ^ 2) (Icc 0 T) volume ∧
  ∀ (k : Fin 3 → ℤ) (i : Fin 3), ∀ t ∈ Icc 0 T,
    vecCoeff (u t) k i = vecCoeff u₀ k i +
      ∫ s in (0 : ℝ)..t, (-(ν : ℂ) * (freqSq torusSides k : ℂ) * vecCoeff (u s) k i -
        vecCoeff (lerayProj (vecConvectH1 (u s) (toH2 (u s)))) k i +
        vecCoeff (lerayProj (f s)) k i)

theorem strongNSSol_def (ν T : ℝ) (u₀ : VecSobolev 1) (f : ℝ → VecSobolev 0)
    (u : ℝ → VecSobolev 1) : StrongNSSol ν T u₀ f u = (0 ≤ T ∧ u 0 = u₀ ∧
      (∀ t ∈ Icc 0 T, IsRealValued (u t) ∧ IsMeanZero (u t) ∧ IsDivFree (u t)) ∧
      ContinuousOn u (Icc 0 T) ∧ (∀ᵐ t ∂volume.restrict (Icc 0 T), HasH2Reg (u t)) ∧
      AEStronglyMeasurable (fun t ↦ toH2 (u t)) (volume.restrict (Icc 0 T)) ∧
      IntegrableOn (fun t ↦ ‖toH2 (u t)‖ ^ 2) (Icc 0 T) volume ∧
      ∀ (k : Fin 3 → ℤ) (i : Fin 3), ∀ t ∈ Icc 0 T, vecCoeff (u t) k i = vecCoeff u₀ k i +
        ∫ s in (0 : ℝ)..t, (-(ν : ℂ) * (freqSq torusSides k : ℂ) * vecCoeff (u s) k i -
          vecCoeff (lerayProj (vecConvectH1 (u s) (toH2 (u s)))) k i +
          vecCoeff (lerayProj (f s)) k i)) := by rfl

@[simp, grind =] theorem strongNSSol_iff (ν T : ℝ) (u₀ : VecSobolev 1) (f : ℝ → VecSobolev 0)
    (u : ℝ → VecSobolev 1) : StrongNSSol ν T u₀ f u ↔ 0 ≤ T ∧ u 0 = u₀ ∧
      (∀ t ∈ Icc 0 T, IsRealValued (u t) ∧ IsMeanZero (u t) ∧ IsDivFree (u t)) ∧
      ContinuousOn u (Icc 0 T) ∧ (∀ᵐ t ∂volume.restrict (Icc 0 T), HasH2Reg (u t)) ∧
      AEStronglyMeasurable (fun t ↦ toH2 (u t)) (volume.restrict (Icc 0 T)) ∧
      IntegrableOn (fun t ↦ ‖toH2 (u t)‖ ^ 2) (Icc 0 T) volume ∧
      ∀ (k : Fin 3 → ℤ) (i : Fin 3), ∀ t ∈ Icc 0 T, vecCoeff (u t) k i = vecCoeff u₀ k i +
        ∫ s in (0 : ℝ)..t, (-(ν : ℂ) * (freqSq torusSides k : ℂ) * vecCoeff (u s) k i -
          vecCoeff (lerayProj (vecConvectH1 (u s) (toH2 (u s)))) k i +
          vecCoeff (lerayProj (f s)) k i) := Iff.rfl

/-- Restricting a strong `H¹` Navier--Stokes solution from `[0, T]` to `[0, T']` (`0 ≤ T' ≤ T`). -/
theorem StrongNSSol.mono {ν T T' : ℝ} {u₀ : VecSobolev 1} {f : ℝ → VecSobolev 0}
    {u : ℝ → VecSobolev 1} (h : StrongNSSol ν T u₀ f u) (h0 : 0 ≤ T') (hT' : T' ≤ T) :
    StrongNSSol ν T' u₀ f u :=
  have hsub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT'
  ⟨h0, h.2.1, fun t ht ↦ h.2.2.1 t (hsub ht), h.2.2.2.1.mono hsub,
    ae_restrict_of_ae_restrict_of_subset hsub h.2.2.2.2.1,
    h.2.2.2.2.2.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    h.2.2.2.2.2.2.1.mono_set hsub, fun k i t ht ↦ h.2.2.2.2.2.2.2 k i t (hsub ht)⟩

/-- The identically zero curve is a strong `H¹` Navier--Stokes solution with zero data and zero
forcing on `[0, T]` for every `T ≥ 0`. -/
theorem strongNSSol_zero {ν T : ℝ} (hT : 0 ≤ T) : StrongNSSol ν T 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨hT, rfl, fun _ _ ↦ ⟨isRealValued_zero 1, isMeanZero_zero 1, isDivFree_zero 1⟩,
    continuousOn_const, Eventually.of_forall fun _ ↦ hasH2Reg_zero, aestronglyMeasurable_const,
    by simp, fun _ _ _ _ ↦ by simp⟩

end StrongSolution

end PeriodicNavierStokes
