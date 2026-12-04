module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Tactic
public import PaperLib.Analysis.BanachLocalTheory.TypeCotype
public import PaperLib.Analysis.BooleanFunction.BanachCube
public import PaperLib.Analysis.BooleanFunction.PisierAnalyticity
public import PaperLib.Analysis.BooleanFunction.SpectralCalculus

/-!
# Rademacher Projection and K-Convexity on Banach Spaces

This module develops the foundational theory of the Rademacher projection `R₁` on
`L²({-1, 1}^n; E)` for a real normed space `E`, Walsh-Fourier expansions, K-convexity,
and its relationship with Rademacher type and cotype.

## Main results

* `rademacherProjB_add`, `rademacherProjB_smul`, `rademacherProjB_idempotent`,
  `rademacherProjB_comp_clm`: algebraic and projection properties of `R₁`.
* `hasRademacherKConvexity_comp_continuousLinearEquiv`,
  `hasRademacherKConvexity_of_linearIsometry`: Banach-Mazur and isometric invariance
  of K-convexity.
* `sqrt_div_three_le_of_hasRademacherKConvexity_piLp_one` and
  `not_isRademacherKConvex_lp_one`: quantitative lower bound `K₂(ℓ₁^{2^n}) ≥ √(n / 3)`
  and failure of K-convexity for `ℓ₁`.
* `hasType_of_strongDual_hasCotype_of_hasRademacherKConvexity` and
  `hasType_iff_strongDual_hasCotype_of_isRademacherKConvex`: duality between Rademacher
  type `p` of `E` and cotype `q` of `E*` under K-convexity.
* `isRademacherKConvex_of_finiteDimensional` and `hasType_two_of_finiteDimensional`:
  unconditional K-convexity and Rademacher type `2` for finite-dimensional real normed
  spaces.
* `HasTypeTwoFactor`, `hasTypeTwoFactor_mul`, and
  `exists_hasTypeTwoFactor_lt_sqrt_of_hasRademacherKConvexity`: submultiplicativity of
  the Euclidean Rademacher factor and the unconditional `ℓ₁`-obstruction for K-convex
  spaces.
-/

@[expose] public section

namespace PaperLib.Analysis.Normed.PisierProjectionFdn.RademacherKConvexity

open scoped BigOperators ENNReal NNReal
open BooleanFunction TauCeti

section ProjectionAlgebra

variable {ι : Type*} [Fintype ι]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Additivity of vector-valued Walsh-Fourier coefficients on the discrete cube. -/
lemma fourierCoeffB_add (f g : (ι → Bool) → E) (S : Finset ι) :
    fourierCoeffB (fun x ↦ f x + g x) S = fourierCoeffB f S + fourierCoeffB g S
        := BooleanFunction.fourierCoeffB_add f g S

/-- Scalar homogeneity of vector-valued Walsh-Fourier coefficients. -/
lemma fourierCoeffB_smul (c : ℝ) (f : (ι → Bool) → E) (S : Finset ι) :
    fourierCoeffB (fun x ↦ c • f x) S = c • fourierCoeffB f S := by
  exact BooleanFunction.fourierCoeffB_smul c f S

/-- A continuous linear map commutes with vector-valued Walsh-Fourier coefficients. -/
lemma fourierCoeffB_comp_clm (T : E →L[ℝ] F) (f : (ι → Bool) → E) (S : Finset ι) :
    fourierCoeffB (fun x ↦ T (f x)) S = T (fourierCoeffB f S) := by
  simp only [fourierCoeffB_def, cubeExpectB_def, map_smul, map_sum]

/-- Additivity of the Rademacher projection `R₁` on `L²({-1, 1}^ι; E)`. -/
theorem rademacherProjB_add (f g : (ι → Bool) → E) (x : ι → Bool) :
    rademacherProjB (fun y ↦ f y + g y) x = rademacherProjB f x + rademacherProjB g x := by
  simp only [rademacherProjB_def, fourierCoeffB_add, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of the Rademacher projection `R₁` on `L²({-1, 1}^ι; E)`. -/
theorem rademacherProjB_smul (c : ℝ) (f : (ι → Bool) → E) (x : ι → Bool) :
    rademacherProjB (fun y ↦ c • f y) x = c • rademacherProjB f x := by
  rw [rademacherProjB_def, rademacherProjB_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fourierCoeffB_smul, smul_comm]

/-- Idempotence of the Rademacher projection: `R₁ (R₁ f) = R₁ f`. -/
theorem rademacherProjB_idempotent (f : (ι → Bool) → E) :
    rademacherProjB (rademacherProjB f) = rademacherProjB f := by
  funext x
  simp [rademacherProjB_def, fourierCoeffB_rademacherProjB]

/-- A continuous linear map commutes with the Rademacher projection `R₁`. -/
theorem rademacherProjB_comp_clm (T : E →L[ℝ] F) (f : (ι → Bool) → E) (x : ι → Bool) :
    rademacherProjB (fun y ↦ T (f y)) x = T (rademacherProjB f x) := by
  simp only [rademacherProjB_def, fourierCoeffB_comp_clm, map_sum, map_smul]

/-- Pointwise operator-norm bound for `cubeLpNormB 2` under a continuous linear map. -/
lemma cubeLpNormB_two_comp_clm_le (T : E →L[ℝ] F) (f : (ι → Bool) → E) :
    cubeLpNormB 2 (fun x ↦ T (f x)) ≤ ‖T‖ * cubeLpNormB 2 f := by
  unfold cubeLpNormB cubeLpNorm
  simp only [abs_norm, one_div]
  have hA : 0 ≤ cubeExpect (fun x ↦ ‖T (f x)‖ ^ (2 : ℝ)) := by
    unfold cubeExpect
    positivity
  have hB : 0 ≤ cubeExpect (fun x ↦ ‖f x‖ ^ (2 : ℝ)) := by
    unfold cubeExpect
    positivity
  have hle : cubeExpect (fun x ↦ ‖T (f x)‖ ^ (2 : ℝ)) ≤
      ‖T‖ ^ (2 : ℝ) * cubeExpect (fun x ↦ ‖f x‖ ^ (2 : ℝ)) := by
    calc
      cubeExpect (fun x ↦ ‖T (f x)‖ ^ (2 : ℝ))
          ≤ cubeExpect (fun x ↦ ‖T‖ ^ (2 : ℝ) * ‖f x‖ ^ (2 : ℝ)) := by
            unfold cubeExpect
            gcongr with x
            dsimp only
            rw [← Real.mul_rpow (norm_nonneg T) (norm_nonneg (f x))]
            exact Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm (f x)) (by norm_num)
      _ = ‖T‖ ^ (2 : ℝ) * cubeExpect (fun x ↦ ‖f x‖ ^ (2 : ℝ)) := by
            unfold cubeExpect
            rw [← Finset.mul_sum]
            ring
  calc
    (cubeExpect (fun x ↦ ‖T (f x)‖ ^ (2 : ℝ))) ^ (2 : ℝ)⁻¹
        ≤ (‖T‖ ^ (2 : ℝ) * cubeExpect (fun x ↦ ‖f x‖ ^ (2 : ℝ))) ^ (2 : ℝ)⁻¹ :=
          Real.rpow_le_rpow hA hle (by norm_num)
    _ = (‖T‖ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ * (cubeExpect (fun x ↦ ‖f x‖ ^ (2 : ℝ))) ^ (2 : ℝ)⁻¹ :=
          Real.mul_rpow (by positivity) hB
    _ = ‖T‖ * (cubeExpect (fun x ↦ ‖f x‖ ^ (2 : ℝ))) ^ (2 : ℝ)⁻¹ := by
          rw [← Real.rpow_mul (norm_nonneg T), mul_inv_cancel₀ (by norm_num), Real.rpow_one]

/-- A linear isometry preserves `cubeLpNormB 2`. -/
lemma cubeLpNormB_two_comp_linearIsometry (T : E →ₗᵢ[ℝ] F) (f : (ι → Bool) → E) :
    cubeLpNormB 2 (fun x ↦ T (f x)) = cubeLpNormB 2 f := by
  simp only [cubeLpNormB_def, T.norm_map]

end ProjectionAlgebra

section Invariance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- K-convexity is inherited under a linear isometry with the same constant. -/
theorem hasRademacherKConvexity_of_linearIsometry (T : E →ₗᵢ[ℝ] F) {K : ℝ}
    (hK : HasRademacherKConvexity F K) : HasRademacherKConvexity E K := by
  rw [hasRademacherKConvexity_iff] at hK ⊢
  refine ⟨hK.1, fun n f ↦ ?_⟩
  have h := hK.2 n (fun x ↦ T (f x))
  have hproj : rademacherProjB (fun x ↦ T (f x)) = fun x ↦ T (rademacherProjB f x) :=
    funext fun x ↦ rademacherProjB_comp_clm T.toContinuousLinearMap f x
  rw [hproj, cubeLpNormB_two_comp_linearIsometry, cubeLpNormB_two_comp_linearIsometry] at h
  exact h

/-- Banach-Mazur invariance of K-convexity under continuous linear equivalences. -/
theorem hasRademacherKConvexity_comp_continuousLinearEquiv (e : E ≃L[ℝ] F) {K : ℝ}
    (hK : HasRademacherKConvexity F K) :
    HasRademacherKConvexity E (‖(e : E →L[ℝ] F)‖ * ‖(e.symm : F →L[ℝ] E)‖ * K) := by
  rw [hasRademacherKConvexity_iff] at hK ⊢
  rcases hK with ⟨hK0, hK⟩
  refine ⟨by positivity, fun n f ↦ ?_⟩
  have hrew : rademacherProjB f =
      fun x ↦ (e.symm : F →L[ℝ] E) (rademacherProjB (fun y ↦ (e : E →L[ℝ] F) (f y)) x) := by
    funext x
    rw [rademacherProjB_comp_clm (e : E →L[ℝ] F) f x]
    exact (e.symm_apply_apply _).symm
  rw [hrew]
  calc
    cubeLpNormB 2
        (fun x ↦ (e.symm : F →L[ℝ] E) (rademacherProjB (fun y ↦ (e : E →L[ℝ] F) (f y)) x))
      ≤ ‖(e.symm : F →L[ℝ] E)‖ *
          cubeLpNormB 2 (rademacherProjB (fun y ↦ (e : E →L[ℝ] F) (f y))) :=
        cubeLpNormB_two_comp_clm_le (e.symm : F →L[ℝ] E) _
    _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * (K * cubeLpNormB 2 (fun y ↦ (e : E →L[ℝ] F) (f y))) := by
        gcongr
        exact hK n (fun y ↦ (e : E →L[ℝ] F) (f y))
    _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * (K * (‖(e : E →L[ℝ] F)‖ * cubeLpNormB 2 f)) := by
        gcongr
        exact cubeLpNormB_two_comp_clm_le (e : E →L[ℝ] F) f
    _ = ‖(e : E →L[ℝ] F)‖ * ‖(e.symm : F →L[ℝ] E)‖ * K * cubeLpNormB 2 f := by
        ring

/-- Qualitative K-convexity is preserved by continuous linear equivalences. -/
theorem isRademacherKConvex_of_continuousLinearEquiv (e : E ≃L[ℝ] F)
    (hK : IsRademacherKConvex F) : IsRademacherKConvex E := by
  rcases hK with ⟨K, hK⟩
  exact ⟨_, hasRademacherKConvexity_comp_continuousLinearEquiv e hK⟩

end Invariance

section L1LowerBound

/-- The finite-dimensional `ℓ₁`-space indexed by the `n`-dimensional Boolean cube. -/
abbrev CubeL1 (n : ℕ) : Type := PiLp 1 (fun _ : Fin n → Bool ↦ ℝ)

/-- The real sequence space `ℓ₁(ℕ)`. -/
abbrev SeqL1 : Type := lp (fun _ : ℕ ↦ ℝ) 1

/-- Khintchine `L¹` lower bound for a balanced Rademacher sum of `n` signs:
`E |∑ i, w_{i}(x)| ≥ √(n / 3)`. -/
lemma sqrt_div_three_le_cubeExpect_abs_rademacherSum (n : ℕ) :
    Real.sqrt ((n : ℝ) / 3) ≤
      cubeExpect (fun x : Fin n → Bool ↦ |∑ i : Fin n, walshChar {i} x|) := by
  classical
  set S : (Fin n → Bool) → ℝ := fun x ↦ ∑ i : Fin n, walshChar {i} x
  have hE1_nonneg : 0 ≤ cubeExpect (fun x ↦ |S x|) :=
    cubeExpect_nonneg fun x ↦ abs_nonneg _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hS_eq : ∀ x, S x = 0 + ∑ i : Fin n, (1 : ℝ) * CommunicationComplexity.boolSign (x i) := by
    intro x
    simp [S, walshChar_singleton]
  have hE2 : cubeExpect (fun x ↦ S x ^ 2) = (n : ℝ) := by
    have h := cubeExpect_affine_sq (0 : ℝ) (fun _ : Fin n ↦ (1 : ℝ))
    have hfun : (fun x ↦ S x ^ 2) =
        fun x ↦ (0 + ∑ i : Fin n, (1 : ℝ) * CommunicationComplexity.boolSign (x i)) ^ 2 := by
      funext x; rw [hS_eq]
    rw [hfun, h]
    simp
  have hE4 : cubeExpect (fun x ↦ S x ^ 4) ≤ 3 * (n : ℝ) ^ 2 := by
    have h := cubeExpect_affine_pow_four_le (0 : ℝ) (fun _ : Fin n ↦ (1 : ℝ))
    have hfun4 : (fun x ↦ S x ^ 4) =
        fun x ↦ (0 + ∑ i : Fin n, (1 : ℝ) * CommunicationComplexity.boolSign (x i)) ^ 4 := by
      funext x; rw [hS_eq]
    have hfun2 : (fun x ↦ S x ^ 2) =
        fun x ↦ (0 + ∑ i : Fin n, (1 : ℝ) * CommunicationComplexity.boolSign (x i)) ^ 2 := by
      funext x; rw [hS_eq]
    rw [hfun4]
    exact h.trans_eq (by rw [← hfun2, hE2])
  have hCS : ∀ f g : (Fin n → Bool) → ℝ,
      (cubeExpect (fun x ↦ f x * g x)) ^ 2 ≤
        cubeExpect (fun x ↦ f x ^ 2) * cubeExpect (fun x ↦ g x ^ 2) := by
    intro f g
    simp only [cubeExpect_def]
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right
      (Finset.sum_mul_sq_le_sq_mul_sq _ f g) (sq_nonneg _)
  have h1 : (cubeExpect (fun x ↦ S x ^ 2)) ^ 2 ≤
      cubeExpect (fun x ↦ |S x|) * cubeExpect (fun x ↦ |S x| ^ 3) := by
    have h := hCS (fun x ↦ Real.sqrt |S x|) (fun x ↦ |S x| * Real.sqrt |S x|)
    have hL : (fun x ↦ Real.sqrt |S x| * (|S x| * Real.sqrt |S x|)) = fun x ↦ S x ^ 2 := by
      funext x
      calc Real.sqrt |S x| * (|S x| * Real.sqrt |S x|)
          = |S x| * (Real.sqrt |S x| * Real.sqrt |S x|) := by ring
        _ = |S x| * |S x| := by rw [Real.mul_self_sqrt (abs_nonneg _)]
        _ = S x ^ 2 := by rw [← sq, sq_abs]
    have hR1 : (fun x ↦ Real.sqrt |S x| ^ 2) = fun x ↦ |S x| := by
      funext x; exact Real.sq_sqrt (abs_nonneg _)
    have hR2 : (fun x ↦ (|S x| * Real.sqrt |S x|) ^ 2) = fun x ↦ |S x| ^ 3 := by
      funext x
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    rwa [hL, hR1, hR2] at h
  have h2 : (cubeExpect (fun x ↦ |S x| ^ 3)) ^ 2 ≤
      cubeExpect (fun x ↦ S x ^ 2) * cubeExpect (fun x ↦ S x ^ 4) := by
    have h := hCS (fun x ↦ |S x|) (fun x ↦ S x ^ 2)
    have hL : (fun x ↦ |S x| * S x ^ 2) = fun x ↦ |S x| ^ 3 := by
      funext x; rw [← sq_abs]; ring
    have hR1 : (fun x ↦ |S x| ^ 2) = fun x ↦ S x ^ 2 := by
      funext x; exact sq_abs _
    have hR2 : (fun x ↦ (S x ^ 2) ^ 2) = fun x ↦ S x ^ 4 := by
      funext x; ring
    rwa [hL, hR1, hR2] at h
  have hE1_sq : (n : ℝ) / 3 ≤ cubeExpect (fun x ↦ |S x|) ^ 2 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hE2_sq_nonneg : 0 ≤ (cubeExpect (fun x ↦ S x ^ 2)) ^ 2 := sq_nonneg _
    have hstep1 : ((cubeExpect (fun x ↦ S x ^ 2)) ^ 2) ^ 2 ≤
        (cubeExpect (fun x ↦ |S x|) * cubeExpect (fun x ↦ |S x| ^ 3)) ^ 2 :=
      pow_le_pow_left₀ hE2_sq_nonneg h1 2
    have hstep2 : (cubeExpect (fun x ↦ |S x|) * cubeExpect (fun x ↦ |S x| ^ 3)) ^ 2 ≤
        cubeExpect (fun x ↦ |S x|) ^ 2 *
          (cubeExpect (fun x ↦ S x ^ 2) * cubeExpect (fun x ↦ S x ^ 4)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have hcomb : (n : ℝ) ^ 4 ≤
        cubeExpect (fun x ↦ |S x|) ^ 2 * ((n : ℝ) * (3 * (n : ℝ) ^ 2)) := by
      have hcomb0 := hstep1.trans hstep2
      rw [hE2] at hcomb0
      have hcomb1 : (n : ℝ) ^ 4 ≤
          cubeExpect (fun x ↦ |S x|) ^ 2 * ((n : ℝ) * cubeExpect (fun x ↦ S x ^ 4)) := by
        linarith [show ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 by ring]
      exact hcomb1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hE4 hn_pos.le) (sq_nonneg _))
    have h3n3 : (0 : ℝ) < 3 * (n : ℝ) ^ 3 := by positivity
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨hE1_nonneg, hE1_sq⟩

/-- On `ℓ₁({-1, 1}^n)`, the standard point-mass function `x ↦ e_x` has `L²`-norm `1`, while its
Rademacher projection has pointwise `ℓ₁`-norm equal to `E |∑ i, w_{i}(z)|`. -/
lemma norm_rademacherProjB_pointMass_piLp_one (n : ℕ) (x : Fin n → Bool) :
    ‖rademacherProjB
      (fun y : Fin n → Bool ↦ WithLp.toLp (1 : ℝ≥0∞) (Pi.single y (1 : ℝ))) x‖ =
      cubeExpect (fun z : Fin n → Bool ↦ |∑ i : Fin n, walshChar {i} z|) := by
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one, Real.norm_eq_abs,
    rademacherProjB_def, fourierCoeffB, cubeExpectB, cubeExpect, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hmul : ∀ y : Fin n → Bool,
      |∑ i : Fin n, walshChar {i} x * (((2 : ℝ) ^ Fintype.card (Fin n))⁻¹ * walshChar {i} y)| =
        |∑ i : Fin n, walshChar {i} x * walshChar {i} y| / (2 : ℝ) ^ Fintype.card (Fin n) := by
    intro y
    rw [show (∑ i : Fin n,
        walshChar {i} x * (((2 : ℝ) ^ Fintype.card (Fin n))⁻¹ * walshChar {i} y)) =
        (∑ i : Fin n, walshChar {i} x * walshChar {i} y) / (2 : ℝ) ^ Fintype.card (Fin n) by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ ↦ by ring)]
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ Fintype.card (Fin n))]
  simp_rw [hmul, ← Finset.sum_div]
  congr 1
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun y j ↦ xor (x j) (y j)
      invFun := fun z j ↦ xor (x j) (z j)
      left_inv := fun y ↦ by ext j; dsimp only; cases x j <;> cases y j <;> rfl
      right_inv := fun z ↦ by ext j; dsimp only; cases x j <;> cases z j <;> rfl }
  refine Finset.sum_equiv e (by simp) (fun y _ ↦ ?_)
  congr 1
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  cases hxi : x i <;> cases hyi : y i <;> simp [e, walshChar, hxi, hyi]

/-- Quantitative lower bound `√(n / 3) ≤ K` on the K-convexity constant of `ℓ₁^{2^n}`. -/
theorem sqrt_div_three_le_of_hasRademacherKConvexity_piLp_one (n : ℕ) {K : ℝ}
    (hK : HasRademacherKConvexity (CubeL1 n) K) :
    Real.sqrt ((n : ℝ) / 3) ≤ K := by
  let f : (Fin n → Bool) → CubeL1 n :=
    fun y ↦ WithLp.toLp (1 : ℝ≥0∞) (Pi.single y (1 : ℝ))
  let c : ℝ := cubeExpect (fun z : Fin n → Bool ↦ |∑ i : Fin n, walshChar {i} z|)
  have hc_ge : Real.sqrt ((n : ℝ) / 3) ≤ c :=
    sqrt_div_three_le_cubeExpect_abs_rademacherSum n
  have hc_nonneg : 0 ≤ c := le_trans (Real.sqrt_nonneg _) hc_ge
  have hf_norm : ∀ y : Fin n → Bool, ‖f y‖ = 1 := by
    intro y
    rw [PiLp.norm_eq_sum (by norm_num)]
    simp [f, Pi.single_apply, apply_ite abs]
  have hR_norm : ∀ x : Fin n → Bool, ‖rademacherProjB f x‖ = c :=
    norm_rademacherProjB_pointMass_piLp_one n
  have hf_lp : cubeLpNormB 2 f = 1 := by
    simp [cubeLpNormB, hf_norm]
  have hR_lp : cubeLpNormB 2 (rademacherProjB f) = c := by
    simp only [cubeLpNormB, hR_norm, Nat.ofNat_pos, cubeLpNorm_const, abs_eq_self]
    exact hc_nonneg
  have hbound := hK.cubeLpNormB_rademacherProjB_le f
  rw [hR_lp, hf_lp, mul_one] at hbound
  exact le_trans hc_ge hbound

/-- For every `n`, `ℓ₁^{2^n}` embeds isometrically into `ℓ₁(ℕ)`. -/
lemma exists_linearIsometry_piLp_one_lp_one (n : ℕ) :
    Nonempty (CubeL1 n →ₗᵢ[ℝ] SeqL1) := by
  let e : (Fin n → Bool) ≃ Fin (Fintype.card (Fin n → Bool)) := Fintype.equivFin (Fin n → Bool)
  let N : ℕ := Fintype.card (Fin n → Bool)
  let f (x : CubeL1 n) : ℕ → ℝ := fun k ↦ if h : k < N then x (e.symm ⟨k, h⟩) else 0
  have hf : ∀ x : CubeL1 n, Memℓp (f x) 1 := by
    intro x
    rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
    refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_
    have hlt : ¬ k < N := by simpa [Finset.mem_range] using hk
    simp [f, hlt]
  refine ⟨{
    toFun := fun x ↦ ⟨f x, hf x⟩
    map_add' := fun x y ↦ by
      ext k
      simp only [lp.coeFn_add, Pi.add_apply, f]
      split_ifs <;> simp
    map_smul' := fun c x ↦ by
      ext k
      simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, f]
      split_ifs <;> simp
    norm_map' := fun x ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal),
        PiLp.norm_eq_sum (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
      rw [tsum_eq_sum (s := Finset.range N)]
      · rw [← Equiv.sum_comp e.symm (fun y ↦ ‖x y‖), Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < N := Finset.mem_range.mp hk
        have hlt' : k < 2 ^ n := by simpa [N] using hlt
        simp [f, hlt, hlt']
      · intro k hk
        have hlt : ¬ k < N := by simpa [Finset.mem_range] using hk
        simp [f, hlt]
  }⟩

/-- The sequence space `ℓ₁(ℕ)` is not K-convex. -/
theorem not_isRademacherKConvex_lp_one : ¬ IsRademacherKConvex SeqL1 := by
  rintro ⟨K, hK⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * K ^ 2)
  obtain ⟨T⟩ := exists_linearIsometry_piLp_one_lp_one n
  have hKn : HasRademacherKConvexity (CubeL1 n) K :=
    hasRademacherKConvexity_of_linearIsometry T hK
  have hle : Real.sqrt ((n : ℝ) / 3) ≤ K :=
    sqrt_div_three_le_of_hasRademacherKConvexity_piLp_one n hKn
  nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) / 3),
    Real.sqrt_nonneg ((n : ℝ) / 3)]

end L1LowerBound

section Duality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Duality pairing between a Rademacher sum `∑ i, w_{i}(x) • v i` and an arbitrary dual-valued
function `g : (Fin n → Bool) → StrongDual ℝ E`. -/
lemma cubeExpect_dual_rademacherSum {n : ℕ} (v : Fin n → E)
    (g : (Fin n → Bool) → StrongDual ℝ E) :
    cubeExpect (fun x ↦ g x (∑ i : Fin n, walshChar {i} x • v i)) =
      ∑ i : Fin n, (fourierCoeffB g {i}) (v i) := by
  simp only [cubeExpect, walshChar_singleton, map_sum, map_smul, smul_eq_mul, Fintype.card_fin,
      div_eq_inv_mul, Finset.mul_sum, fourierCoeffB, cubeExpectB, smul_apply, sum_apply]
  rw [Finset.sum_comm]

/-- Pisier's K-convexity duality theorem: if `E` has K-convexity constant `K` and `E*` has
Rademacher cotype `q` with constant `C`, then `E` has Rademacher type `p` with constant
`K * C` (for Hölder conjugates `p, q` with `1 < p ≤ 2`). -/
theorem hasType_of_strongDual_hasCotype_of_hasRademacherKConvexity
    {p q : ℝ≥0∞} [p.HolderConjugate q] {K : ℝ} {C : ℝ≥0}
    (hp₁ : 1 < p) (hp_top : p ≠ ∞)
    (hK : HasRademacherKConvexity E K) (hC : HasCotype (StrongDual ℝ E) q C) :
    HasType E p (Real.toNNReal K * C) := by
  have hK0 : 0 ≤ K := (hasRademacherKConvexity_iff.mp hK).1
  have hK_dual : HasRademacherKConvexity (StrongDual ℝ E) K := hK.dual
  have hp0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp₁)
  have hq_top : q ≠ ∞ := by
    intro hq
    have h := ‹p.HolderConjugate q›.inv_add_inv_eq_one
    simp only [hq, ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at h
    exact hp₁.ne' h
  have hq0 : q ≠ 0 := by
    intro hq
    have h := ‹p.HolderConjugate q›.inv_add_inv_eq_one
    simp [hq] at h
  have hp₁_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hp_top hp₁
  have hpq : p.toReal.HolderConjugate q.toReal := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp₁_real, ?_⟩
    have h := congr_arg ENNReal.toReal ‹p.HolderConjugate q›.inv_add_inv_eq_one
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h
    simpa [one_div] using h
  have hp_pos : 0 < p.toReal := lt_trans zero_lt_one hp₁_real
  have hq_pos : 0 < q.toReal := hpq.symm.pos
  rw [hasType_iff]
  intro n v
  have hv_nonneg : 0 ≤ ‖WithLp.toLp p v‖ := by
    rw [PiLp.norm_eq_sum hp_pos]
    positivity
  let S : (Fin n → Bool) → E := fun x ↦ ∑ i : Fin n, walshChar {i} x • v i
  have hS_fourier : ∀ i : Fin n, fourierCoeffB S {i} = v i := by
    intro i
    change fourierCoeffB (fun x ↦ ∑ j : Fin n, walshChar {j} x • v j) {i} = v i
    rw [fourierCoeffB_sum]
    simp_rw [fourierCoeffB_walshChar_smul]
    simp
  have hS_proj : rademacherProjB S = S := by
    ext x
    rw [rademacherProjB_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hS_fourier]
  have hM_eq : rademacherSecondMoment v = cubeLpNormB 2 S := by
    rw [← rademacherMoment_two_eq_rademacherSecondMoment v,
      ← show (fun i : Fin n ↦ fourierCoeffB S {i}) = v from funext hS_fourier,
      ← cubeLpNormB_rademacherProjB_eq_rademacherMoment (p := 2) S, hS_proj]
  have hM_nonneg : 0 ≤ cubeLpNormB 2 S := cubeLpNormB_nonneg 2 S
  by_cases hM0 : cubeLpNormB 2 S = 0
  · rw [hM_eq, hM0]
    exact mul_nonneg (NNReal.coe_nonneg _) hv_nonneg
  have hM_pos : 0 < cubeLpNormB 2 S := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
  have hg_ex : ∀ x : Fin n → Bool, ∃ φ : StrongDual ℝ E, ‖φ‖ = ‖S x‖ ∧ φ (S x) = ‖S x‖ ^ 2 := by
    intro x
    by_cases hx : S x = 0
    · refine ⟨0, ?_, ?_⟩ <;> simp [hx]
    · obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector ℝ (S x) (norm_ne_zero_iff.mpr hx)
      refine ⟨‖S x‖ • φ, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hφ_norm, mul_one]
      · simp [hφ_val, sq]
  choose g hg_norm hg_val using hg_ex
  have hg_lp : cubeLpNormB 2 g = cubeLpNormB 2 S := by
    simp only [cubeLpNormB_def, hg_norm]
  have hM_sq : (cubeLpNormB 2 S) ^ 2 = ∑ i : Fin n, (fourierCoeffB g {i}) (v i) := by
    rw [cubeLpNormB_two_sq, ← cubeExpect_dual_rademacherSum v g]
    congr 1
    ext x
    exact (hg_val x).symm
  have h_le_inner :
      (cubeLpNormB 2 S) ^ 2 ≤ ∑ i : Fin n, ‖v i‖ * ‖fourierCoeffB g {i}‖ := by
    rw [hM_sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      (fourierCoeffB g {i}) (v i) ≤ ‖(fourierCoeffB g {i}) (v i)‖ := le_abs_self _
      _ ≤ ‖fourierCoeffB g {i}‖ * ‖v i‖ := (fourierCoeffB g {i}).le_opNorm (v i)
      _ = ‖v i‖ * ‖fourierCoeffB g {i}‖ := mul_comm _ _
  have h_holder :
      ∑ i : Fin n, ‖v i‖ * ‖fourierCoeffB g {i}‖ ≤
        ‖WithLp.toLp p v‖ * ‖WithLp.toLp q (fun i : Fin n ↦ fourierCoeffB g {i})‖ := by
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hq_pos]
    simpa [abs_of_nonneg (norm_nonneg _)] using
      Real.inner_le_Lp_mul_Lq Finset.univ (fun i ↦ ‖v i‖) (fun i ↦ ‖fourierCoeffB g {i}‖) hpq
  have h_cotype :
      ‖WithLp.toLp q (fun i : Fin n ↦ fourierCoeffB g {i})‖ ≤
        (C : ℝ) * cubeLpNormB 2 (rademacherProjB g) := by
    rw [cubeLpNormB_rademacherProjB_eq_rademacherMoment (p := 2) g,
      rademacherMoment_two_eq_rademacherSecondMoment]
    exact hasCotype_iff.mp hC n (fun i ↦ fourierCoeffB g {i})
  have h_kconv : cubeLpNormB 2 (rademacherProjB g) ≤ K * cubeLpNormB 2 S := by
    rw [← hg_lp]
    exact hK_dual.cubeLpNormB_rademacherProjB_le g
  have h_sq_le :
      cubeLpNormB 2 S * cubeLpNormB 2 S ≤
        (K * (C : ℝ) * ‖WithLp.toLp p v‖) * cubeLpNormB 2 S := by
    calc
      cubeLpNormB 2 S * cubeLpNormB 2 S = (cubeLpNormB 2 S) ^ 2 := (sq _).symm
      _ ≤ ∑ i : Fin n, ‖v i‖ * ‖fourierCoeffB g {i}‖ := h_le_inner
      _ ≤ ‖WithLp.toLp p v‖ * ‖WithLp.toLp q (fun i : Fin n ↦ fourierCoeffB g {i})‖ := h_holder
      _ ≤ ‖WithLp.toLp p v‖ * ((C : ℝ) * cubeLpNormB 2 (rademacherProjB g)) :=
        mul_le_mul_of_nonneg_left h_cotype hv_nonneg
      _ ≤ ‖WithLp.toLp p v‖ * ((C : ℝ) * (K * cubeLpNormB 2 S)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h_kconv (NNReal.coe_nonneg C)) hv_nonneg
      _ = (K * (C : ℝ) * ‖WithLp.toLp p v‖) * cubeLpNormB 2 S := by ring
  have h_final : cubeLpNormB 2 S ≤ K * (C : ℝ) * ‖WithLp.toLp p v‖ :=
    le_of_mul_le_mul_right h_sq_le hM_pos
  rw [hM_eq]
  simpa [NNReal.coe_mul, Real.coe_toNNReal K hK0] using h_final

/-- For a K-convex Banach space `E` and Hölder conjugates `1 < p ≤ 2`, `q`, `E` has Rademacher
type `p` if and only if its strong dual `E*` has Rademacher cotype `q`. -/
theorem hasType_iff_strongDual_hasCotype_of_isRademacherKConvex
    {p q : ℝ≥0∞} [p.HolderConjugate q] (hp₁ : 1 < p) (hp_top : p ≠ ∞)
    (hK : IsRademacherKConvex E) :
    (∃ C : ℝ≥0, HasType E p C) ↔ (∃ C : ℝ≥0, HasCotype (StrongDual ℝ E) q C) := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, hC.strongDual_hasCotype hp₁ hp_top⟩
  · rintro ⟨C, hC⟩
    rcases hK with ⟨K, hK⟩
    exact ⟨Real.toNNReal K * C,
      hasType_of_strongDual_hasCotype_of_hasRademacherKConvexity hp₁ hp_top hK hC⟩

end Duality

section FiniteDimensional

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Nontrivial Rademacher type: `E` has Rademacher type `p` for some `1 < p ≤ 2`. -/
def HasNontrivialRademacherType (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∃ (p : ℝ≥0∞) (C : ℝ≥0), 1 < p ∧ p ≤ 2 ∧ HasType E p C

/-- Rademacher type is preserved by continuous linear equivalences. -/
lemma hasType_comp_continuousLinearEquiv (e : E ≃L[ℝ] F) {p : ℝ≥0∞} {C : ℝ≥0}
    (hC : HasType F p C) :
    HasType E p (‖(e : E →L[ℝ] F)‖₊ * ‖(e.symm : F →L[ℝ] E)‖₊ * C) := by
  rw [hasType_iff] at hC ⊢
  intro n y
  rcases eq_or_ne p 0 with rfl | hp0
  · by_cases hE : ∀ x : E, x = 0
    · have hy : y = 0 := funext fun i ↦ hE (y i)
      rw [hy, rademacherSecondMoment_zero]
      simp [PiLp.norm_eq_card]
    · push Not at hE
      rcases hE with ⟨v, hv⟩
      have hev : ‖e v‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        intro h
        exact hv (by simpa using congrArg e.symm h)
      have hev_pos : 0 < ‖e v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hev)
      set t : ℝ := ((C : ℝ) + 1) / ‖e v‖
      have ht_pos : 0 < t := div_pos (by positivity) hev_pos
      have h1 := hC 1 (fun _ : Fin 1 ↦ t • e v)
      rw [rademacherSecondMoment_const] at h1
      simp only [Fintype.card_fin, Nat.cast_one, Real.sqrt_one, one_mul, norm_smul,
        Real.norm_of_nonneg ht_pos.le] at h1
      have h2 : ‖WithLp.toLp (0 : ℝ≥0∞) (fun _ : Fin 1 ↦ t • e v)‖ ≤ 1 := by
        rw [PiLp.norm_eq_card]
        exact_mod_cast Finset.card_le_univ _
      have h3 : t * ‖e v‖ = (C : ℝ) + 1 := div_mul_cancel₀ _ hev
      nlinarith [NNReal.coe_nonneg C]
  · have h_rad : rademacherSecondMoment y ≤
        ‖(e.symm : F →L[ℝ] E)‖ * rademacherSecondMoment (fun i ↦ e (y i)) := by
      simpa using rademacherSecondMoment_map_le (e.symm : F →L[ℝ] E)
        (fun z ↦ (e.symm : F →L[ℝ] E).le_opNorm z) (fun i ↦ e (y i))
    have h_lp : ‖WithLp.toLp p (fun i ↦ e (y i))‖ ≤
        ‖(e : E →L[ℝ] F)‖ * ‖WithLp.toLp p y‖ := by
      rcases eq_or_ne p ⊤ with rfl | hp_top
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [PiLp.norm_eq_ciSup]
        · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
          rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
          refine ciSup_le fun i ↦ ?_
          calc ‖e (y i)‖ ≤ ‖(e : E →L[ℝ] F)‖ * ‖y i‖ := (e : E →L[ℝ] F).le_opNorm (y i)
            _ ≤ ‖(e : E →L[ℝ] F)‖ * ⨆ j, ‖y j‖ :=
              mul_le_mul_of_nonneg_left
                (le_ciSup (f := fun j ↦ ‖y j‖) (Finite.bddAbove_range _) i) (norm_nonneg _)
      · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
        rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
        calc (∑ i : Fin n, ‖e (y i)‖ ^ p.toReal) ^ (1 / p.toReal)
            ≤ (∑ i : Fin n, (‖(e : E →L[ℝ] F)‖ * ‖y i‖) ^ p.toReal) ^ (1 / p.toReal) := by
              gcongr with i
              exact (e : E →L[ℝ] F).le_opNorm (y i)
          _ = (‖(e : E →L[ℝ] F)‖ ^ p.toReal * ∑ i : Fin n, ‖y i‖ ^ p.toReal) ^ (1 / p.toReal) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          _ = ‖(e : E →L[ℝ] F)‖ * (∑ i : Fin n, ‖y i‖ ^ p.toReal) ^ (1 / p.toReal) := by
              rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
                (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
                ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have h_F := hC n (fun i ↦ e (y i))
    have h_mul :
        ‖(e.symm : F →L[ℝ] E)‖ * ((C : ℝ) * (‖(e : E →L[ℝ] F)‖ * ‖WithLp.toLp p y‖)) =
        ↑(‖(e : E →L[ℝ] F)‖₊ * ‖(e.symm : F →L[ℝ] E)‖₊ * C) * ‖WithLp.toLp p y‖ := by
      push_cast
      ring
    calc rademacherSecondMoment y
        ≤ ‖(e.symm : F →L[ℝ] E)‖ * rademacherSecondMoment (fun i ↦ e (y i)) := h_rad
      _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ((C : ℝ) * ‖WithLp.toLp p (fun i ↦ e (y i))‖) :=
          mul_le_mul_of_nonneg_left h_F (norm_nonneg _)
      _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ((C : ℝ) * (‖(e : E →L[ℝ] F)‖ * ‖WithLp.toLp p y‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_lp (NNReal.coe_nonneg C))
            (norm_nonneg _)
      _ = ↑(‖(e : E →L[ℝ] F)‖₊ * ‖(e.symm : F →L[ℝ] E)‖₊ * C) * ‖WithLp.toLp p y‖ := h_mul

/-- Every finite-dimensional real normed space is K-convex. -/
theorem isRademacherKConvex_of_finiteDimensional [FiniteDimensional ℝ E] :
    IsRademacherKConvex E := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (LinearEquiv.ofFinrankEq E (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (by simp)).toContinuousLinearEquiv
  exact isRademacherKConvex_of_continuousLinearEquiv e
    ⟨1, innerProductSpace_hasRademacherKConvexity _⟩

/-- Every finite-dimensional real normed space has Rademacher type `2`. -/
theorem hasType_two_of_finiteDimensional [FiniteDimensional ℝ E] :
    ∃ C : ℝ≥0, HasType E 2 C := by
  let b := Module.finBasis ℝ E
  let e : E ≃L[ℝ] PiLp 2 (fun _ : Fin (Module.finrank ℝ E) ↦ ℝ) :=
    (b.equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm).toContinuousLinearEquiv
  exact ⟨_, hasType_comp_continuousLinearEquiv e
    (hasType_piLp (𝕜 := ℝ) (κ := Fin (Module.finrank ℝ E)) (r := 2) le_rfl)⟩

/-- Every finite-dimensional real normed space has nontrivial Rademacher type. -/
theorem hasNontrivialRademacherType_of_finiteDimensional [FiniteDimensional ℝ E] :
    HasNontrivialRademacherType E := by
  rcases hasType_two_of_finiteDimensional (E := E) with ⟨C, hC⟩
  exact ⟨2, C, by norm_num, le_rfl, hC⟩

end FiniteDimensional

section TypeTwoFactor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `HasTypeTwoFactor E n c` asserts that the `n`-term Rademacher `L²`-average is bounded by
`c` times the Euclidean `ℓ₂`-norm of the norms of the vectors. -/
def HasTypeTwoFactor (E : Type*) [NormedAddCommGroup E] (n : ℕ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ x : Fin n → E,
    rademacherSecondMoment x ≤ c * Real.sqrt (∑ i : Fin n, ‖x i‖ ^ 2)

omit [NormedSpace ℝ E] in
/-- Every normed space satisfies the trivial Cauchy-Schwarz bound `cₙ(E) ≤ √n`. -/
lemma hasTypeTwoFactor_sqrt (n : ℕ) : HasTypeTwoFactor E n (Real.sqrt n) := by
  refine ⟨Real.sqrt_nonneg _, fun x ↦ ?_⟩
  have hcs : (∑ i : Fin n, ‖x i‖) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖x i‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖x i‖)
    simpa using h
  calc rademacherSecondMoment x
      ≤ ∑ i : Fin n, ‖x i‖ := rademacherSecondMoment_le_sum_norm x
    _ = Real.sqrt ((∑ i : Fin n, ‖x i‖) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)).symm
    _ ≤ Real.sqrt ((n : ℝ) * ∑ i : Fin n, ‖x i‖ ^ 2) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt n * Real.sqrt (∑ i : Fin n, ‖x i‖ ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg n) _

omit [NormedSpace ℝ E] in
/-- Submultiplicativity of the Euclidean Rademacher factor: `c_{m n}(E) ≤ cₘ(E) · cₙ(E)`. -/
theorem hasTypeTwoFactor_mul {m n : ℕ} {c₁ c₂ : ℝ}
    (h₁ : HasTypeTwoFactor E m c₁) (h₂ : HasTypeTwoFactor E n c₂) :
    HasTypeTwoFactor E (m * n) (c₁ * c₂) := by
  refine ⟨mul_nonneg h₁.1 h₂.1, fun x ↦ ?_⟩
  have hrhs_nonneg : 0 ≤ c₁ * c₂ * Real.sqrt (∑ k : Fin (m * n), ‖x k‖ ^ 2) :=
    mul_nonneg (mul_nonneg h₁.1 h₂.1) (Real.sqrt_nonneg _)
  rw [← sq_le_sq₀ (rademacherSecondMoment_nonneg x) hrhs_nonneg]
  let y : Fin m → Fin n → E := fun i j ↦ x (finProdFinEquiv (i, j))
  have hsum_norm : ∑ k : Fin (m * n), ‖x k‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, ‖y i j‖ ^ 2 := by
    rw [← finProdFinEquiv.sum_comp (fun k ↦ ‖x k‖ ^ 2), Fintype.sum_prod_type]
  rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hsum_norm]
  rw [rademacherSecondMoment_sq]
  let e_cube : (Fin (m * n) → ℤˣ) ≃ (Fin m → Fin n → ℤˣ) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl ℤˣ)).trans
      (Equiv.curry (Fin m) (Fin n) ℤˣ)
  let z : (Fin m → Fin n → ℤˣ) → Fin m → E :=
    fun η i ↦ ∑ j : Fin n, η i j • y i j
  have hreindex :
      (Finset.univ.expect fun ε : Fin (m * n) → ℤˣ ↦ ‖∑ k, ε k • x k‖ ^ 2) =
        Finset.univ.expect fun η : Fin m → Fin n → ℤˣ ↦ ‖∑ i, z η i‖ ^ 2 := by
    refine Fintype.expect_equiv e_cube _ _ fun ε ↦ ?_
    congr 2
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [e_cube, y]
  have hflip : ∀ σ : Fin m → ℤˣ,
      (Finset.univ.expect fun η : Fin m → Fin n → ℤˣ ↦ ‖∑ i, σ i • z η i‖ ^ 2) =
        Finset.univ.expect fun η : Fin m → Fin n → ℤˣ ↦ ‖∑ i, z η i‖ ^ 2 := by
    intro σ
    let f : (Fin m → Fin n → ℤˣ) ≃ (Fin m → Fin n → ℤˣ) :=
      Equiv.piCongrRight fun i ↦ Equiv.piCongrRight fun _ ↦ Equiv.mulLeft (σ i)
    refine Fintype.expect_equiv f _ _ fun η ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [z, f, Finset.smul_sum, mul_smul]
  have havg :
      (Finset.univ.expect fun η : Fin m → Fin n → ℤˣ ↦ ‖∑ i, z η i‖ ^ 2) =
        Finset.univ.expect fun η : Fin m → Fin n → ℤˣ ↦
          Finset.univ.expect fun σ : Fin m → ℤˣ ↦ ‖∑ i, σ i • z η i‖ ^ 2 := by
    rw [← Fintype.expect_const (ι := Fin m → ℤˣ)
      (Finset.univ.expect fun η : Fin m → Fin n → ℤˣ ↦ ‖∑ i, z η i‖ ^ 2)]
    trans Finset.univ.expect fun σ : Fin m → ℤˣ ↦
      Finset.univ.expect fun η : Fin m → Fin n → ℤˣ ↦ ‖∑ i, σ i • z η i‖ ^ 2
    · exact Finset.expect_congr rfl fun σ _ ↦ (hflip σ).symm
    · rw [Finset.expect_comm]
  have hbound₁ : ∀ η : Fin m → Fin n → ℤˣ,
      (Finset.univ.expect fun σ : Fin m → ℤˣ ↦ ‖∑ i, σ i • z η i‖ ^ 2) ≤
        c₁ ^ 2 * ∑ i : Fin m, ‖z η i‖ ^ 2 := by
    intro η
    rw [← rademacherSecondMoment_sq]
    have hη := h₁.2 (z η)
    have hsq := (sq_le_sq₀ (rademacherSecondMoment_nonneg _)
      (mul_nonneg h₁.1 (Real.sqrt_nonneg _))).2 hη
    rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  have hcoord : ∀ i : Fin m,
      (Finset.univ.expect fun η : Fin m → Fin n → ℤˣ ↦ ‖z η i‖ ^ 2) =
        rademacherSecondMoment (y i) ^ 2 := by
    intro i
    rw [rademacherSecondMoment_sq]
    let e := Equiv.piSplitAt i (fun _ : Fin m ↦ Fin n → ℤˣ)
    rw [Fintype.expect_equiv e (fun η ↦ ‖z η i‖ ^ 2)
      (fun p ↦ ‖∑ j : Fin n, p.1 j • y i j‖ ^ 2) (fun _ ↦ rfl)]
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simp
  have hbound₂ : ∀ i : Fin m,
      rademacherSecondMoment (y i) ^ 2 ≤ c₂ ^ 2 * ∑ j : Fin n, ‖y i j‖ ^ 2 := by
    intro i
    have hi := h₂.2 (y i)
    have hsq := (sq_le_sq₀ (rademacherSecondMoment_nonneg _)
      (mul_nonneg h₂.1 (Real.sqrt_nonneg _))).2 hi
    rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  calc
    (Finset.univ.expect fun ε : Fin (m * n) → ℤˣ ↦ ‖∑ k, ε k • x k‖ ^ 2)
      = Finset.univ.expect fun η : Fin m → Fin n → ℤˣ ↦
          Finset.univ.expect fun σ : Fin m → ℤˣ ↦ ‖∑ i, σ i • z η i‖ ^ 2 := by
        rw [hreindex, havg]
    _ ≤ Finset.univ.expect fun η : Fin m → Fin n → ℤˣ ↦
          c₁ ^ 2 * ∑ i : Fin m, ‖z η i‖ ^ 2 :=
        Finset.expect_le_expect fun η _ ↦ hbound₁ η
    _ = c₁ ^ 2 * ∑ i : Fin m, Finset.univ.expect fun η : Fin m → Fin n → ℤˣ ↦ ‖z η i‖ ^ 2 := by
        rw [← Finset.mul_expect, Finset.expect_sum_comm]
    _ = c₁ ^ 2 * ∑ i : Fin m, rademacherSecondMoment (y i) ^ 2 := by
        simp_rw [hcoord]
    _ ≤ c₁ ^ 2 * ∑ i : Fin m, (c₂ ^ 2 * ∑ j : Fin n, ‖y i j‖ ^ 2) := by
        gcongr with i _
        exact hbound₂ i
    _ = c₁ ^ 2 * c₂ ^ 2 * ∑ i : Fin m, ∑ j : Fin n, ‖y i j‖ ^ 2 := by
        rw [← Finset.mul_sum, mul_assoc]

omit [NormedSpace ℝ E] in
/-- Power bound for the Euclidean Rademacher factor: `c_{n^k}(E) ≤ cₙ(E)^k`. -/
theorem hasTypeTwoFactor_pow {n : ℕ} {c : ℝ} (h : HasTypeTwoFactor E n c) (k : ℕ) :
    HasTypeTwoFactor E (n ^ k) (c ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    simpa only [Nat.cast_one, Real.sqrt_one] using hasTypeTwoFactor_sqrt (E := E) 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact hasTypeTwoFactor_mul ih h

/-- Almost-`ℓ₁` lower bound: if `x : ι → E` satisfies `∑ ‖x i‖² = N` and has Rademacher `L²`-norm
at least `(1 - δ) * N`, then linear combinations `∑ a i • x i` nearly preserve the `ℓ₁`-norm. -/
lemma sum_abs_sub_le_norm_sum_of_rademacherSecondMoment_ge
    {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 ≤ δ) (x : ι → E)
    (hnorm : ∑ i : ι, ‖x i‖ ^ 2 = (Fintype.card ι : ℝ))
    (hrad : (1 - δ) * (Fintype.card ι : ℝ) ≤
      cubeLpNormB 2 (fun u : ι → Bool ↦ ∑ i : ι, walshChar {i} u • x i))
    (a : ι → ℝ) (M : ℝ) (hM : ∀ i, |a i| ≤ M) :
    ∑ i : ι, |a i| -
      M * ((2 : ℝ) ^ Fintype.card ι * (2 * δ * (Fintype.card ι : ℝ)) +
        Real.sqrt (2 * δ) * (Fintype.card ι : ℝ)) ≤
      ‖∑ i : ι, a i • x i‖ := by
  classical
  by_cases hι : IsEmpty ι
  · simp [Fintype.card_eq_zero]
  have : Nonempty ι := not_isEmpty_iff.mp hι
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_nonneg : 0 ≤ N := hN_pos.le
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact le_trans (abs_nonneg (a i₀)) (hM i₀)
  by_cases hδ1 : 1 < δ
  · have hsum_a : ∑ i : ι, |a i| ≤ M * N := by
      calc
        ∑ i : ι, |a i| ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ ↦ hM i
        _ = N * M := by simp [N]
        _ = M * N := mul_comm _ _
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι :=
      one_le_pow₀ (by norm_num)
    have hsqrt_nonneg : 0 ≤ Real.sqrt (2 * δ) * N :=
      mul_nonneg (Real.sqrt_nonneg _) hN_nonneg
    have h2δN : N ≤ 2 * δ * N := by nlinarith
    have hbig : N ≤ (2 : ℝ) ^ Fintype.card ι * (2 * δ * N) + Real.sqrt (2 * δ) * N := by
      calc
        N ≤ 1 * (2 * δ * N) := by linarith
        _ ≤ (2 : ℝ) ^ Fintype.card ι * (2 * δ * N) :=
          mul_le_mul_of_nonneg_right hpow (by linarith)
        _ ≤ (2 : ℝ) ^ Fintype.card ι * (2 * δ * N) + Real.sqrt (2 * δ) * N :=
          le_add_of_nonneg_right hsqrt_nonneg
    have hle0 :
        ∑ i : ι, |a i| -
          M * ((2 : ℝ) ^ Fintype.card ι * (2 * δ * N) + Real.sqrt (2 * δ) * N) ≤ 0 := by
      nlinarith
    exact le_trans hle0 (norm_nonneg _)
  have hδ_le : δ ≤ 1 := not_lt.mp hδ1
  let S : (ι → Bool) → E := fun u ↦ ∑ i : ι, walshChar {i} u • x i
  have hsum_norm_nonneg : 0 ≤ ∑ i : ι, ‖x i‖ :=
    Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i)
  have hsum_norm_le : ∑ i : ι, ‖x i‖ ≤ N := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ ‖x i‖)
    have hsq : (∑ i : ι, ‖x i‖) ^ 2 ≤ N * N := by
      simpa [N, hnorm] using hcs
    nlinarith
  have hS_le_sum : ∀ u : ι → Bool, ‖S u‖ ≤ ∑ i : ι, ‖x i‖ := fun u ↦ by
    calc
      ‖S u‖ ≤ ∑ i : ι, ‖walshChar {i} u • x i‖ := norm_sum_le _ _
      _ = ∑ i : ι, ‖x i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_walshChar, one_mul]
  have hS_le_N : ∀ u : ι → Bool, ‖S u‖ ≤ N := fun u ↦ (hS_le_sum u).trans hsum_norm_le
  have hE_sq_ge : ((1 - δ) * N) ^ 2 ≤ cubeExpect (fun u ↦ ‖S u‖ ^ 2) := by
    rw [← cubeLpNormB_two_sq]
    exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hδ_le) hN_nonneg) hrad 2
  have hsum_norm_ge : (1 - δ) * N ≤ ∑ i : ι, ‖x i‖ := by
    have hE_le : cubeExpect (fun u ↦ ‖S u‖ ^ 2) ≤ (∑ i : ι, ‖x i‖) ^ 2 := by
      calc
        cubeExpect (fun u ↦ ‖S u‖ ^ 2)
            ≤ cubeExpect (fun _ : ι → Bool ↦ (∑ i : ι, ‖x i‖) ^ 2) :=
          cubeExpect_mono fun u ↦ pow_le_pow_left₀ (norm_nonneg _) (hS_le_sum u) 2
        _ = (∑ i : ι, ‖x i‖) ^ 2 := cubeExpect_const _
    have hsq : ((1 - δ) * N) ^ 2 ≤ (∑ i : ι, ‖x i‖) ^ 2 := hE_sq_ge.trans hE_le
    nlinarith
  have hsum_abs_sub : ∑ i : ι, |‖x i‖ - 1| ≤ Real.sqrt (2 * δ) * N := by
    have hsq_sum : ∑ i : ι, (‖x i‖ - 1) ^ 2 ≤ 2 * δ * N := by
      have hexp :
          ∑ i : ι, (‖x i‖ - 1) ^ 2 = (∑ i : ι, ‖x i‖ ^ 2) - 2 * (∑ i : ι, ‖x i‖) + N := by
        calc
          ∑ i : ι, (‖x i‖ - 1) ^ 2
              = ∑ i : ι, (‖x i‖ ^ 2 - 2 * ‖x i‖ + 1) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (∑ i : ι, (‖x i‖ ^ 2 - 2 * ‖x i‖)) + ∑ _i : ι, (1 : ℝ) :=
            Finset.sum_add_distrib
          _ = (∑ i : ι, ‖x i‖ ^ 2) - ∑ i : ι, (2 * ‖x i‖) + N := by
            rw [Finset.sum_sub_distrib]
            simp [N]
          _ = (∑ i : ι, ‖x i‖ ^ 2) - 2 * (∑ i : ι, ‖x i‖) + N := by
            rw [Finset.mul_sum]
      rw [hexp, hnorm]
      nlinarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ |‖x i‖ - 1|)
    have hsq1 : (∑ i : ι, |‖x i‖ - 1|) ^ 2 ≤ N * (2 * δ * N) := by
      calc
        (∑ i : ι, |‖x i‖ - 1|) ^ 2
            ≤ N * ∑ i : ι, (‖x i‖ - 1) ^ 2 := by
          simpa [N, sq_abs] using hcs
        _ ≤ N * (2 * δ * N) := mul_le_mul_of_nonneg_left hsq_sum hN_nonneg
    have hsq2 : (Real.sqrt (2 * δ) * N) ^ 2 = N * (2 * δ * N) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring
    have hnonneg1 : 0 ≤ ∑ i : ι, |‖x i‖ - 1| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hnonneg2 : 0 ≤ Real.sqrt (2 * δ) * N := mul_nonneg (Real.sqrt_nonneg _) hN_nonneg
    nlinarith
  have hE_norm_ge : (1 - 2 * δ) * N ≤ cubeExpect (fun u ↦ ‖S u‖) := by
    have hE_le : cubeExpect (fun u ↦ ‖S u‖ ^ 2) ≤ N * cubeExpect (fun u ↦ ‖S u‖) := by
      calc
        cubeExpect (fun u ↦ ‖S u‖ ^ 2)
            ≤ cubeExpect (fun u ↦ N * ‖S u‖) :=
          cubeExpect_mono fun u ↦ by
            have h1 := hS_le_N u
            have h2 := norm_nonneg (S u)
            nlinarith
        _ = N * cubeExpect (fun u ↦ ‖S u‖) := cubeExpect_smul N _
    have hsq_ge : (1 - 2 * δ) * N ^ 2 ≤ ((1 - δ) * N) ^ 2 := by nlinarith
    have hmul : (1 - 2 * δ) * N ^ 2 ≤ N * cubeExpect (fun u ↦ ‖S u‖) :=
      hsq_ge.trans (hE_sq_ge.trans hE_le)
    nlinarith
  have hN_sub_S_le : ∀ u : ι → Bool, N - ‖S u‖ ≤ (2 : ℝ) ^ Fintype.card ι * (2 * δ * N) := by
    intro u₀
    have hsingle : N - ‖S u₀‖ ≤ ∑ u : ι → Bool, (N - ‖S u‖) :=
      Finset.single_le_sum (f := fun u : ι → Bool ↦ N - ‖S u‖)
        (fun u _ ↦ sub_nonneg.mpr (hS_le_N u)) (Finset.mem_univ u₀)
    have hsum_eq :
        ∑ u : ι → Bool, (N - ‖S u‖) =
          (2 : ℝ) ^ Fintype.card ι * cubeExpect (fun u ↦ N - ‖S u‖) := by
      have hpow_ne : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
      rw [cubeExpect_def]
      convert (mul_div_cancel₀ _ hpow_ne).symm
    have hE_sub : cubeExpect (fun u ↦ N - ‖S u‖) ≤ 2 * δ * N := by
      rw [cubeExpect_sub, cubeExpect_const]
      linarith
    calc
      N - ‖S u₀‖ ≤ (2 : ℝ) ^ Fintype.card ι * cubeExpect (fun u ↦ N - ‖S u‖) :=
        hsingle.trans_eq hsum_eq
      _ ≤ (2 : ℝ) ^ Fintype.card ι * (2 * δ * N) :=
        mul_le_mul_of_nonneg_left hE_sub (by positivity)
  let u₀ : ι → Bool := fun i ↦ decide (a i < 0)
  have hu₀ : ∀ i : ι, walshChar {i} u₀ * |a i| = a i := fun i ↦ by
    rw [walshChar_singleton, CommunicationComplexity.boolSign_def]
    by_cases ha : a i < 0
    · simp [u₀, ha, abs_of_neg ha]
    · have ha' : 0 ≤ a i := not_lt.mp ha
      simp [u₀, ha, abs_of_nonneg ha']
  have hdiff_eq :
      M • S u₀ - ∑ i : ι, a i • x i =
        ∑ i : ι, (walshChar {i} u₀ * (M - |a i|)) • x i := by
    simp only [S, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← sub_smul]
    congr 1
    have := hu₀ i
    linarith
  have hdiff_norm :
      ‖M • S u₀ - ∑ i : ι, a i • x i‖ ≤ ∑ i : ι, (M - |a i|) * ‖x i‖ := by
    rw [hdiff_eq]
    calc
      ‖∑ i : ι, (walshChar {i} u₀ * (M - |a i|)) • x i‖
          ≤ ∑ i : ι, ‖(walshChar {i} u₀ * (M - |a i|)) • x i‖ := norm_sum_le _ _
      _ = ∑ i : ι, (M - |a i|) * ‖x i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_walshChar, one_mul,
          abs_of_nonneg (sub_nonneg.mpr (hM i))]
  have htri : M * ‖S u₀‖ - ∑ i : ι, (M - |a i|) * ‖x i‖ ≤ ‖∑ i : ι, a i • x i‖ := by
    have h1 : ‖M • S u₀‖ ≤ ‖M • S u₀ - ∑ i : ι, a i • x i‖ + ‖∑ i : ι, a i • x i‖ := by
      simpa using norm_add_le (M • S u₀ - ∑ i : ι, a i • x i) (∑ i : ι, a i • x i)
    have h2 : ‖M • S u₀‖ = M * ‖S u₀‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM_nonneg]
    linarith
  have hsum_err :
      ∑ i : ι, (M - |a i|) * ‖x i‖ ≤
        M * N - ∑ i : ι, |a i| + M * (Real.sqrt (2 * δ) * N) := by
    have hsplit :
        ∑ i : ι, (M - |a i|) * ‖x i‖ =
          (M * N - ∑ i : ι, |a i|) + ∑ i : ι, (M - |a i|) * (‖x i‖ - 1) := by
      have h1 : ∑ i : ι, (M - |a i|) = M * N - ∑ i : ι, |a i| := by
        rw [Finset.sum_sub_distrib]
        simp [N, mul_comm]
      rw [← h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hterm :
        ∑ i : ι, (M - |a i|) * (‖x i‖ - 1) ≤ M * (Real.sqrt (2 * δ) * N) := by
      calc
        ∑ i : ι, (M - |a i|) * (‖x i‖ - 1)
            ≤ ∑ i : ι, M * |‖x i‖ - 1| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : 0 ≤ M - |a i| := sub_nonneg.mpr (hM i)
          have h2 : M - |a i| ≤ M := by linarith [abs_nonneg (a i)]
          have h3 : ‖x i‖ - 1 ≤ |‖x i‖ - 1| := le_abs_self _
          calc
            (M - |a i|) * (‖x i‖ - 1) ≤ (M - |a i|) * |‖x i‖ - 1| :=
              mul_le_mul_of_nonneg_left h3 h1
            _ ≤ M * |‖x i‖ - 1| :=
              mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        _ = M * ∑ i : ι, |‖x i‖ - 1| := by rw [← Finset.mul_sum]
        _ ≤ M * (Real.sqrt (2 * δ) * N) := mul_le_mul_of_nonneg_left hsum_abs_sub hM_nonneg
    linarith
  have hS0 : M * (N - ‖S u₀‖) ≤ M * ((2 : ℝ) ^ Fintype.card ι * (2 * δ * N)) :=
    mul_le_mul_of_nonneg_left (hN_sub_S_le u₀) hM_nonneg
  linarith

/-- Every K-convex Banach space satisfies `cₙ(E) < √n` for some `n ≥ 2` (it cannot contain
`ℓ₁ⁿ` uniformly). -/
theorem exists_hasTypeTwoFactor_lt_sqrt_of_hasRademacherKConvexity {K : ℝ}
    (hK : HasRademacherKConvexity E K) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ c : ℝ, c < Real.sqrt n ∧ HasTypeTwoFactor E n c := by
  have hK0 : 0 ≤ K := (hasRademacherKConvexity_iff.mp hK).1
  let m : ℕ := Nat.floor (3 * (K + 1) ^ 2) + 1
  have hm_pos : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_gt : 3 * (K + 1) ^ 2 < (m : ℝ) := by
    simpa [m] using Nat.lt_floor_add_one (3 * (K + 1) ^ 2)
  have hm_sqrt : K + 1 < Real.sqrt ((m : ℝ) / 3) := by
    have hsq : (K + 1) ^ 2 < (m : ℝ) / 3 := by linarith
    calc
      K + 1 = Real.sqrt ((K + 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt ((m : ℝ) / 3) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  let n : ℕ := 2 ^ m
  have hn2 : 2 ≤ n := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let B : ℝ := (m : ℝ) * (2 : ℝ) ^ n * (n : ℝ) + (m : ℝ) * (n : ℝ) + 1
  have hB1 : 1 ≤ B := by
    have : 0 ≤ (m : ℝ) * (2 : ℝ) ^ n * (n : ℝ) + (m : ℝ) * (n : ℝ) := by positivity
    linarith
  have hB_pos : 0 < B := by linarith
  let δ : ℝ := 1 / (2 * B ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by
    have hB2 : 1 ≤ B ^ 2 := by nlinarith
    have : 1 < 2 * B ^ 2 := by linarith
    exact (div_lt_one (by positivity)).mpr this
  have h2δ : 2 * δ = 1 / B ^ 2 := by
    dsimp [δ]
    field_simp
  have hsqrt_2δ : Real.sqrt (2 * δ) = 1 / B := by
    rw [h2δ, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq hB_pos.le]
  have h2δ_le : 2 * δ ≤ 1 / B := by
    rw [h2δ]
    exact one_div_le_one_div_of_le hB_pos (by nlinarith)
  have herr :
      (m : ℝ) * ((2 : ℝ) ^ n * (2 * δ * (n : ℝ)) + Real.sqrt (2 * δ) * (n : ℝ)) ≤ 1 := by
    calc
      (m : ℝ) * ((2 : ℝ) ^ n * (2 * δ * (n : ℝ)) + Real.sqrt (2 * δ) * (n : ℝ))
          ≤ (m : ℝ) * ((2 : ℝ) ^ n * ((1 / B) * (n : ℝ)) + (1 / B) * (n : ℝ)) := by
            rw [hsqrt_2δ]
            gcongr
      _ = ((m : ℝ) * (2 : ℝ) ^ n * (n : ℝ) + (m : ℝ) * (n : ℝ)) / B := by ring
      _ ≤ B / B := by
            apply div_le_div_of_nonneg_right _ hB_pos.le
            dsimp [B]
            linarith
      _ = 1 := div_self hB_pos.ne'
  refine ⟨n, hn2, (1 - δ) * Real.sqrt n, ?_, ?_⟩
  · nlinarith
  · by_contra hnot
    have hc_nonneg : 0 ≤ (1 - δ) * Real.sqrt n := by
      exact mul_nonneg (by linarith) hsqrt_n_pos.le
    have hx_exists : ∃ x₀ : Fin n → E,
        (1 - δ) * Real.sqrt n * Real.sqrt (∑ i : Fin n, ‖x₀ i‖ ^ 2) <
          rademacherSecondMoment x₀ := by
      unfold HasTypeTwoFactor at hnot
      push Not at hnot
      exact hnot hc_nonneg
    rcases hx_exists with ⟨x₀, hx₀⟩
    set S : ℝ := Real.sqrt (∑ i : Fin n, ‖x₀ i‖ ^ 2) with hS_def
    have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
    have hS_pos : 0 < S := by
      by_contra hS0
      have hSeq0 : S = 0 := le_antisymm (not_lt.mp hS0) hS_nonneg
      have hsum_nonneg : 0 ≤ ∑ i : Fin n, ‖x₀ i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hsum0 : ∑ i : Fin n, ‖x₀ i‖ ^ 2 = 0 := by
        simpa [S, hsum_nonneg] using (Real.sqrt_eq_zero hsum_nonneg).mp hSeq0
      have hx0_zero : x₀ = 0 := by
        ext i
        have hi : ‖x₀ i‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
      rw [hx0_zero, rademacherSecondMoment_zero] at hx₀
      have : 0 ≤ (1 - δ) * Real.sqrt n * S := mul_nonneg hc_nonneg hS_nonneg
      linarith
    have hcard : Fintype.card (Fin m → Bool) = n := by
      simp [n]
    let e : (Fin m → Bool) ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let f : (Fin m → Bool) → E := fun y ↦ (Real.sqrt n / S) • x₀ (e y)
    have hf_norm : ∑ y : Fin m → Bool, ‖f y‖ ^ 2 = (Fintype.card (Fin m → Bool) : ℝ) := by
      have hscale_nonneg : 0 ≤ Real.sqrt n / S := div_nonneg hsqrt_n_pos.le hS_pos.le
      have hS_sq : S ^ 2 = ∑ i : Fin n, ‖x₀ i‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      calc
        ∑ y : Fin m → Bool, ‖f y‖ ^ 2
            = ∑ y : Fin m → Bool, ((Real.sqrt n / S) ^ 2 * ‖x₀ (e y)‖ ^ 2) := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                simp [f, norm_smul, Real.norm_of_nonneg hscale_nonneg, mul_pow]
        _ = (Real.sqrt n / S) ^ 2 * ∑ y : Fin m → Bool, ‖x₀ (e y)‖ ^ 2 := by
                rw [← Finset.mul_sum]
        _ = (Real.sqrt n / S) ^ 2 * ∑ i : Fin n, ‖x₀ i‖ ^ 2 := by
                rw [Equiv.sum_comp e (fun i ↦ ‖x₀ i‖ ^ 2)]
        _ = ((n : ℝ) / S ^ 2) * S ^ 2 := by
                rw [div_pow, Real.sq_sqrt hn_pos.le, hS_sq]
        _ = (n : ℝ) := div_mul_cancel₀ (n : ℝ) (pow_ne_zero 2 hS_pos.ne')
        _ = (Fintype.card (Fin m → Bool) : ℝ) := by exact_mod_cast hcard.symm
    have hf_L2 : cubeLpNormB 2 f = 1 := by
      have hsq : cubeLpNormB 2 f ^ 2 = 1 := by
        rw [cubeLpNormB_two_sq, cubeExpect_def, Fintype.card_fin]
        calc
          _ = (∑ y : Fin m → Bool, ‖f y‖ ^ 2) / (2 : ℝ) ^ m := by congr!
          _ = (Fintype.card (Fin m → Bool) : ℝ) / (2 : ℝ) ^ m := by rw [hf_norm]
          _ = 1 := by rw [hcard]; simp [n]
      have hnn : 0 ≤ cubeLpNormB 2 f := cubeLpNormB_nonneg 2 f
      nlinarith
    have hf_rad_eq :
        cubeLpNormB 2 (fun u : (Fin m → Bool) → Bool ↦
            ∑ y : Fin m → Bool, walshChar {y} u • f y) =
          rademacherSecondMoment f := by
      let g : ((Fin m → Bool) → Bool) → E := fun u ↦ ∑ y : Fin m → Bool, walshChar {y} u • f y
      have hfc : ∀ y : Fin m → Bool, fourierCoeffB g {y} = f y := by
        intro y
        change fourierCoeffB (fun u ↦ ∑ z : Fin m → Bool, walshChar {z} u • f z) {y} = f y
        rw [BooleanFunction.fourierCoeffB_sum]
        simp only [BooleanFunction.fourierCoeffB_walshChar_smul, Finset.singleton_inj,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hproj_g : rademacherProjB g = g := by
        ext u
        rw [rademacherProjB_def]
        simp only [hfc]
        rfl
      calc
        cubeLpNormB 2 g = cubeLpNormB 2 (rademacherProjB g) := by rw [hproj_g]
        _ = TauCeti.rademacherMomentKhintchine 2 (fun y : Fin m → Bool ↦ fourierCoeffB g {y}) :=
            cubeLpNormB_rademacherProjB_eq_rademacherMoment g
        _ = TauCeti.rademacherMomentKhintchine 2 f := by simp [hfc]
        _ = rademacherSecondMoment f := rademacherMoment_two_eq_rademacherSecondMoment f
    have hf_rad :
        (1 - δ) * (Fintype.card (Fin m → Bool) : ℝ) ≤
          cubeLpNormB 2 (fun u : (Fin m → Bool) → Bool ↦
            ∑ y : Fin m → Bool, walshChar {y} u • f y) := by
      rw [hf_rad_eq]
      have hscale_nonneg : 0 ≤ Real.sqrt n / S := div_nonneg hsqrt_n_pos.le hS_pos.le
      have hrm : rademacherSecondMoment f = (Real.sqrt n / S) * rademacherSecondMoment x₀ := by
        have h1 : f = fun y ↦ (Real.sqrt n / S) • (x₀ ∘ e) y := rfl
        rw [h1, rademacherSecondMoment_smul, Real.norm_of_nonneg hscale_nonneg,
          rademacherSecondMoment_comp_equiv]
      rw [hrm, hcard]
      have hlt :
          (Real.sqrt n / S) * ((1 - δ) * Real.sqrt n * S) <
            (Real.sqrt n / S) * rademacherSecondMoment x₀ :=
        mul_lt_mul_of_pos_left hx₀ (div_pos hsqrt_n_pos hS_pos)
      have hlhs : (Real.sqrt n / S) * ((1 - δ) * Real.sqrt n * S) = (1 - δ) * (n : ℝ) := by
        have hS_ne : S ≠ 0 := hS_pos.ne'
        calc
          (Real.sqrt n / S) * ((1 - δ) * Real.sqrt n * S)
              = (1 - δ) * (Real.sqrt n * Real.sqrt n) * (S / S) := by ring
          _ = (1 - δ) * (n : ℝ) * 1 := by rw [Real.mul_self_sqrt hn_pos.le, div_self hS_ne]
          _ = (1 - δ) * (n : ℝ) := by ring
      linarith
    have hpoint : ∀ x : Fin m → Bool,
        Real.sqrt ((m : ℝ) / 3) - 1 ≤ ‖rademacherProjB f x‖ := by
      intro x
      let a : (Fin m → Bool) → ℝ :=
        fun y ↦ (∑ j : Fin m, walshChar {j} x * walshChar {j} y) / (2 : ℝ) ^ m
      have hproj_x : rademacherProjB f x = ∑ y : Fin m → Bool, a y • f y := by
        rw [rademacherProjB_def]
        have h1 : ∀ j : Fin m,
            walshChar {j} x • fourierCoeffB f {j} =
              ∑ y : Fin m → Bool, ((walshChar {j} x * walshChar {j} y) / (2 : ℝ) ^ m) • f y := by
          intro j
          rw [fourierCoeffB_def, cubeExpectB_def]
          simp only [Fintype.card_fin, Finset.smul_sum, smul_smul, div_eq_mul_inv]
          refine Finset.sum_congr (by convert rfl) fun y _ ↦ ?_
          congr 1
          ring
        calc
          ∑ j : Fin m, walshChar {j} x • fourierCoeffB f {j}
              = ∑ j : Fin m, ∑ y : Fin m → Bool,
                  ((walshChar {j} x * walshChar {j} y) / (2 : ℝ) ^ m) • f y :=
                Finset.sum_congr rfl fun j _ ↦ h1 j
          _ = ∑ y : Fin m → Bool, ∑ j : Fin m,
                  ((walshChar {j} x * walshChar {j} y) / (2 : ℝ) ^ m) • f y :=
                Finset.sum_comm
          _ = ∑ y : Fin m → Bool, a y • f y := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [← Finset.sum_smul, ← Finset.sum_div]
      have ha_bound : ∀ y : Fin m → Bool, |a y| ≤ (m : ℝ) := by
        intro y
        have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hsum_le : |∑ j : Fin m, walshChar {j} x * walshChar {j} y| ≤ (m : ℝ) := by
          calc
            |∑ j : Fin m, walshChar {j} x * walshChar {j} y|
                ≤ ∑ j : Fin m, |walshChar {j} x * walshChar {j} y| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ = ∑ _j : Fin m, (1 : ℝ) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [abs_mul, abs_walshChar, abs_walshChar, mul_one]
            _ = (m : ℝ) := by simp
        calc
          |a y| = |∑ j : Fin m, walshChar {j} x * walshChar {j} y| / (2 : ℝ) ^ m := by
              rw [abs_div, abs_of_pos h2m_pos]
          _ ≤ (m : ℝ) / (2 : ℝ) ^ m := div_le_div_of_nonneg_right hsum_le h2m_pos.le
          _ ≤ (m : ℝ) / 1 := div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num) h2m_ge1
          _ = (m : ℝ) := div_one _
      have ha_sum :
          ∑ y : Fin m → Bool, |a y| =
            cubeExpect (fun z : Fin m → Bool ↦ |∑ j : Fin m, walshChar {j} z|) := by
        let ex : (Fin m → Bool) ≃ (Fin m → Bool) :=
          { toFun := fun y j ↦ bne (x j) (y j)
            invFun := fun y j ↦ bne (x j) (y j)
            left_inv := fun y ↦ by ext j; dsimp; cases x j <;> cases y j <;> rfl
            right_inv := fun y ↦ by ext j; dsimp; cases x j <;> cases y j <;> rfl }
        have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        rw [cubeExpect_def, Fintype.card_fin]
        calc
          ∑ y : Fin m → Bool, |a y|
              = ∑ y : Fin m → Bool,
                  (|∑ j : Fin m, walshChar {j} x * walshChar {j} y| / (2 : ℝ) ^ m) := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [abs_div, abs_of_pos h2m_pos]
          _ = (∑ y : Fin m → Bool, |∑ j : Fin m, walshChar {j} x * walshChar {j} y|) /
                (2 : ℝ) ^ m := by rw [← Finset.sum_div]
          _ = (∑ y : Fin m → Bool, |∑ j : Fin m, walshChar {j} (ex y)|) / (2 : ℝ) ^ m := by
                congr 1
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                congr 1
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [ex, Equiv.coe_fn_mk, walshChar_singleton,
                  CommunicationComplexity.boolSign_bne]
          _ = (∑ z : Fin m → Bool, |∑ j : Fin m, walshChar {j} z|) / (2 : ℝ) ^ m := by
                rw [Equiv.sum_comp ex (fun z ↦ |∑ j : Fin m, walshChar {j} z|)]
          _ = _ := by congr!
      have hlower :=
        sum_abs_sub_le_norm_sum_of_rademacherSecondMoment_ge hδ_pos.le f hf_norm hf_rad a
          (m : ℝ) ha_bound
      rw [← hproj_x, ha_sum, hcard] at hlower
      have hkhin := sqrt_div_three_le_cubeExpect_abs_rademacherSum m
      linarith
    have hK_lt : K < Real.sqrt ((m : ℝ) / 3) - 1 := by linarith
    have hrad_sq :
        (Real.sqrt ((m : ℝ) / 3) - 1) ^ 2 ≤ cubeLpNormB 2 (rademacherProjB f) ^ 2 := by
      rw [cubeLpNormB_two_sq]
      calc
        (Real.sqrt ((m : ℝ) / 3) - 1) ^ 2
            = cubeExpect (fun _ : Fin m → Bool ↦ (Real.sqrt ((m : ℝ) / 3) - 1) ^ 2) :=
              (cubeExpect_const _).symm
        _ ≤ cubeExpect (fun x : Fin m → Bool ↦ ‖rademacherProjB f x‖ ^ 2) := by
              refine cubeExpect_mono fun x ↦ ?_
              have hx := hpoint x
              nlinarith
    have hK_upper : cubeLpNormB 2 (rademacherProjB f) ≤ K := by
      have h := (hasRademacherKConvexity_iff.mp hK).2 m f
      rwa [hf_L2, mul_one] at h
    have hnn_rad : 0 ≤ cubeLpNormB 2 (rademacherProjB f) := cubeLpNormB_nonneg 2 _
    nlinarith

end TypeTwoFactor

end PaperLib.Analysis.Normed.PisierProjectionFdn.RademacherKConvexity
