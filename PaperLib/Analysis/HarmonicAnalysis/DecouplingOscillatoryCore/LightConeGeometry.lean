module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidDecoupling
public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.FubiniSlicing
public import PaperLib.Analysis.HarmonicAnalysis.FourierLocalization

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Light-Cone Coordinates, Lorentz Shear Symmetry, Null-Rotation, and Narrow-Slab Decoupling

Geometric, algebraic, and single-step decoupling infrastructure for the truncated light cone in
$\mathbb{R}^{d+2}$ ($d \ge 1$, spatial dimension $n = d + 1 \ge 2$) under standard Lean axioms.

## Main definitions

* `lightConeCriticalExp`, `lightConeCriticalENNReal`, `nullConeU`, `nullConeV`, `nullConeW`,
  `nullConeVec`, `coneGridCenter`, `nullConeSectorNbhd`, `lightConeFreqMap`, `lightConeFreqCLE`,
  `lightConeLorentzCLE`, `euclidSpatial`, `euclidTime`, `euclidVec`, `euclidConeNbhd`,
  `euclidConeSectorNbhd`, `unitVectorIsometryCLE`, `nullRotationCLE`, `euclidToNullConeCLE`.

## Main results

* `lightConeCriticalENNReal_eq_paraboloidCriticalExponent`, `coneGridCenter_refine`,
  `abs_det_lightConeLorentzCLE`, `hasLpDecoupling_of_lightConeLorentzMap`,
  `nullRotation_cone_identity`, `euclidConeNbhd_subset_iUnion_rotated_nullConeSectorNbhd`,
  `hasLpDecoupling_nullConeSlab_of_paraboloid`, `hasLpDecoupling_nullConeSlab`.

## References

* J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Ann. Math. **182**.
* M. Pramanik and A. Seeger, *$L^p$ regularity of averages over curves*, Amer. J. Math. **129**.
-/

open Set Function Finset Filter PaperLib.MeasureTheory
open scoped BigOperators ENNReal NNReal FourierTransform RealInnerProductSpace

public section

namespace PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

/-! ### Section 1: Critical Exponent and Null-Cone Coordinates -/

section CriticalAndCoordinates

/-- Critical Bourgain–Demeter `ℓ^2` decoupling exponent `2(d + 2) / d` for the light cone in
`ℝ^{d + 2}` (spatial dimension `d + 1 ≥ 2`). -/
noncomputable def lightConeCriticalExp (d : ℕ) : ℝ := (2 * ((d : ℝ) + 2)) / (d : ℝ)

/-- Extended nonnegative critical light-cone decoupling exponent `ENNReal.ofReal (2(d + 2)/d)`. -/
noncomputable def lightConeCriticalENNReal (d : ℕ) : ℝ≥0∞ := ENNReal.ofReal (lightConeCriticalExp d)

lemma two_lt_lightConeCriticalExp {d : ℕ} (hd : 1 ≤ d) : 2 < lightConeCriticalExp d := by
  dsimp only [lightConeCriticalExp]; rw [lt_div_iff₀ (Nat.cast_pos.2 hd)]; linarith

/-- For `1 ≤ d`, `lightConeCriticalENNReal d` equals `paraboloidCriticalExponent d`. -/
theorem lightConeCriticalENNReal_eq_paraboloidCriticalExponent {d : ℕ} (hd : 1 ≤ d) :
    lightConeCriticalENNReal d = MeasureTheory.paraboloidCriticalExponent d := by
  dsimp only [lightConeCriticalENNReal, lightConeCriticalExp]
  rw [← MeasureTheory.paraboloidCriticalExponent_toReal,
    ENNReal.ofReal_toReal (MeasureTheory.paraboloidCriticalExponent_ne_top hd)]

/-- First `d` null-cone coordinates `u ∈ ℝ^d` of `ζ ∈ ℝ^{d + 2}`. -/
noncomputable def nullConeU (d : ℕ) (ζ : EuclideanSpace ℝ (Fin (d + 2))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ ζ (Fin.castSucc (Fin.castSucc i)))

/-- Null-cone coordinate `v = ζ_d` of `ζ ∈ ℝ^{d + 2}`. -/
def nullConeV (d : ℕ) (ζ : EuclideanSpace ℝ (Fin (d + 2))) : ℝ := ζ (Fin.castSucc (Fin.last d))

/-- Null-cone coordinate `w = ζ_{d + 1}` of `ζ ∈ ℝ^{d + 2}`. -/
def nullConeW (d : ℕ) (ζ : EuclideanSpace ℝ (Fin (d + 2))) : ℝ := ζ (Fin.last (d + 1))

/-- Assemble `(u, v, w) ∈ ℝ^d × ℝ × ℝ` into `EuclideanSpace ℝ (Fin (d + 2))`. -/
noncomputable def nullConeVec (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (v w : ℝ) :
    EuclideanSpace ℝ (Fin (d + 2)) :=
  WithLp.toLp 2 (Fin.lastCases w (Fin.lastCases v (fun i : Fin d ↦ u i)))

lemma nullConeU_apply (d : ℕ) (ζ : EuclideanSpace ℝ (Fin (d + 2))) (i : Fin d) :
    nullConeU d ζ i = ζ (Fin.castSucc (Fin.castSucc i)) := by rfl
lemma nullConeV_apply (d : ℕ) (ζ : EuclideanSpace ℝ (Fin (d + 2))) :
    nullConeV d ζ = ζ (Fin.castSucc (Fin.last d)) := by rfl
lemma nullConeW_apply (d : ℕ) (ζ : EuclideanSpace ℝ (Fin (d + 2))) :
    nullConeW d ζ = ζ (Fin.last (d + 1)) := by rfl

@[simp] lemma nullConeU_nullConeVec (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (v w : ℝ) :
    nullConeU d (nullConeVec d u v w) = u := by ext i; simp [nullConeU_apply, nullConeVec]
@[simp] lemma nullConeV_nullConeVec (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (v w : ℝ) :
    nullConeV d (nullConeVec d u v w) = v := by simp [nullConeV_apply, nullConeVec]
@[simp] lemma nullConeW_nullConeVec (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (v w : ℝ) :
    nullConeW d (nullConeVec d u v w) = w := by simp [nullConeW_apply, nullConeVec]

@[simp] lemma nullConeVec_eta (d : ℕ) (ζ : EuclideanSpace ℝ (Fin (d + 2))) :
    nullConeVec d (nullConeU d ζ) (nullConeV d ζ) (nullConeW d ζ) = ζ := by
  ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i ↦ ?_)) k <;>
    simp [nullConeVec, nullConeU_apply, nullConeV_apply, nullConeW_apply]

@[fun_prop] lemma continuous_nullConeU (d : ℕ) : Continuous (nullConeU d) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (Fin.castSucc (Fin.castSucc i)))
@[fun_prop] lemma continuous_nullConeV (d : ℕ) : Continuous (nullConeV d) :=
  PiLp.continuous_apply 2 _ _
@[fun_prop] lemma continuous_nullConeW (d : ℕ) : Continuous (nullConeW d) :=
  PiLp.continuous_apply 2 _ _

lemma inner_nullConeVec (d : ℕ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) (v₁ v₂ w₁ w₂ : ℝ) :
    ⟪nullConeVec d u₁ v₁ w₁, nullConeVec d u₂ v₂ w₂⟫ = ⟪u₁, u₂⟫ + v₁ * v₂ + w₁ * w₂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_castSucc, nullConeVec, Fin.lastCases_last, Fin.lastCases_castSucc]; ring

lemma inner_eq_nullCone (d : ℕ) (ζ₁ ζ₂ : EuclideanSpace ℝ (Fin (d + 2))) :
    ⟪ζ₁, ζ₂⟫ = ⟪nullConeU d ζ₁, nullConeU d ζ₂⟫ + nullConeV d ζ₁ * nullConeV d ζ₂ +
      nullConeW d ζ₁ * nullConeW d ζ₂ := by
  conv_lhs => rw [← nullConeVec_eta d ζ₁, ← nullConeVec_eta d ζ₂]
  exact inner_nullConeVec d _ _ _ _ _ _

/-- Uniform slope-grid center `-1 + (2 k_i + 1) / N` in `[-1, 1]^d`. -/
noncomputable def coneGridCenter (d N : ℕ) (k : Fin d → Fin N) : Fin d → ℝ :=
  fun i ↦ -1 + (2 * ((k i : ℕ) : ℝ) + 1) / (N : ℝ)

lemma coneGridCenter_def (d N : ℕ) (k : Fin d → Fin N) :
    coneGridCenter d N k = fun i ↦ -1 + (2 * ((k i : ℕ) : ℝ) + 1) / (N : ℝ) := by rfl

/-- Every coordinate of `coneGridCenter d N k` lies in `[-1, 1]` when `1 ≤ N`. -/
theorem abs_coneGridCenter_le_one {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → Fin N) (i : Fin d) :
    |coneGridCenter d N k i| ≤ 1 := by
  rw [coneGridCenter_def, abs_le]
  have hk_le : ((k i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (k i).isLt
  have hlo : 0 ≤ (2 * ((k i : ℕ) : ℝ) + 1) / (N : ℝ) := by positivity
  have hhi : (2 * ((k i : ℕ) : ℝ) + 1) / (N : ℝ) ≤ 2 :=
    (div_le_iff₀ (Nat.cast_pos.2 hN)).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Exact nested refinement identity: `s_{K, a i} + K⁻¹ * s_{M, b i} = s_{K * M, a i * M + b i}`. -/
theorem coneGridCenter_refine {d K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (a : Fin d → Fin K) (b : Fin d → Fin M) (i : Fin d) :
    coneGridCenter d K a i + (K : ℝ)⁻¹ * coneGridCenter d M b i =
      coneGridCenter d (K * M) (fun j ↦ ⟨(a j).1 * M + (b j).1, by
        calc (a j).1 * M + (b j).1 < (a j).1 * M + M := Nat.add_lt_add_left (b j).isLt _
          _ = ((a j).1 + 1) * M := by ring
          _ ≤ K * M := Nat.mul_le_mul_right M (a j).isLt⟩) i := by
  simp only [coneGridCenter_def, Nat.cast_mul, Nat.cast_add]
  field_simp [(Nat.cast_pos.2 hK : (0 : ℝ) < K).ne', (Nat.cast_pos.2 hM : (0 : ℝ) < M).ne']; ring

/-- The `Aδ`-neighborhood of a slope-`σ` sector around slope `s : Fin d → ℝ` on the truncated
light cone `w = ‖u‖² / (2 v)` with radial band `v ∈ [1/4, 4]`. -/
def nullConeSectorNbhd (d : ℕ) (s : Fin d → ℝ) (σ δ A : ℝ) : Set (EuclideanSpace ℝ (Fin (d + 2))) :=
  {ζ | nullConeV d ζ ∈ Set.Icc (1 / 4 : ℝ) 4 ∧
    (∀ i : Fin d, |nullConeU d ζ i / nullConeV d ζ - s i| ≤ σ) ∧
    |nullConeW d ζ - ‖nullConeU d ζ‖ ^ 2 / (2 * nullConeV d ζ)| ≤ A * δ}

/-- Membership characterization for `nullConeSectorNbhd`. -/
@[grind =]
theorem mem_nullConeSectorNbhd_iff {d : ℕ} {s : Fin d → ℝ} {σ δ A : ℝ}
    {ζ : EuclideanSpace ℝ (Fin (d + 2))} : ζ ∈ nullConeSectorNbhd d s σ δ A ↔
      nullConeV d ζ ∈ Set.Icc (1 / 4 : ℝ) 4 ∧
        (∀ i : Fin d, |nullConeU d ζ i / nullConeV d ζ - s i| ≤ σ) ∧
        |nullConeW d ζ - ‖nullConeU d ζ‖ ^ 2 / (2 * nullConeV d ζ)| ≤ A * δ := by rfl

/-- Every `nullConeSectorNbhd` with `0 ≤ σ`, `0 ≤ δ`, `0 ≤ A` is nonempty. -/
theorem nullConeSectorNbhd_nonempty (d : ℕ) (s : Fin d → ℝ) {σ δ A : ℝ}
    (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (hA : 0 ≤ A) : (nullConeSectorNbhd d s σ δ A).Nonempty := by
  let u₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 s
  exact ⟨nullConeVec d u₀ 1 (‖u₀‖ ^ 2 / 2), mem_nullConeSectorNbhd_iff.2
    ⟨⟨by norm_num, by norm_num⟩, fun i ↦ by simp [u₀, hσ], by simp [mul_nonneg hA hδ]⟩⟩

/-- Every `nullConeSectorNbhd` is bounded in `EuclideanSpace ℝ (Fin (d + 2))`. -/
theorem isBounded_nullConeSectorNbhd (d : ℕ) (s : Fin d → ℝ) (σ δ A : ℝ) :
    Bornology.IsBounded (nullConeSectorNbhd d s σ δ A) := by
  let S : ℝ := ∑ i : Fin d, |s i|
  have hS : ∀ i : Fin d, |s i| ≤ S := fun i ↦
    Finset.single_le_sum (f := fun j : Fin d ↦ |s j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have _hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let M_u : ℝ := 4 * (|σ| + S + 1); have hM_u_nn : 0 ≤ M_u := by positivity
  let M_w : ℝ := (d : ℝ) * M_u ^ 2 / (1 / 2) + |A * δ| + 1; let B : ℝ := max 4 (max M_u M_w)
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (d + 2))))
    (r := Real.sqrt ((d + 2 : ℕ) : ℝ) * B)).subset fun ζ hζ ↦ ?_
  rw [mem_nullConeSectorNbhd_iff] at hζ; rcases hζ with ⟨⟨_, hv_hi⟩, hslope, hvert⟩
  have hv_pos : 0 < nullConeV d ζ := by linarith
  have hu_le : ∀ i : Fin d, |nullConeU d ζ i| ≤ M_u := fun i ↦ by
    have h1 : |nullConeU d ζ i / nullConeV d ζ| ≤ |σ| + S + 1 := by
      have := abs_add_le (nullConeU d ζ i / nullConeV d ζ - s i) (s i)
      simp only [sub_add_cancel] at this; linarith [hS i, (hslope i).trans (le_abs_self σ)]
    rw [show |nullConeU d ζ i| = |nullConeU d ζ i / nullConeV d ζ| * nullConeV d ζ by
      rw [abs_div, abs_of_pos hv_pos, div_mul_cancel₀ _ hv_pos.ne']]
    nlinarith [abs_nonneg (nullConeU d ζ i / nullConeV d ζ)]
  have hu_sq : ‖nullConeU d ζ‖ ^ 2 ≤ (d : ℝ) * M_u ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_le_sum (g := fun _ : Fin d ↦ M_u ^ 2) fun i _ ↦ by
      rw [Real.norm_eq_abs, sq_abs, ← sq_abs (nullConeU d ζ i)]
      exact sq_le_sq' (by linarith [abs_nonneg (nullConeU d ζ i)]) (hu_le i)).trans_eq (by simp)
  have hw_le : |nullConeW d ζ| ≤ M_w := by
    have htri := abs_add_le (nullConeW d ζ - ‖nullConeU d ζ‖ ^ 2 / (2 * nullConeV d ζ))
      (‖nullConeU d ζ‖ ^ 2 / (2 * nullConeV d ζ)); simp only [sub_add_cancel] at htri
    have hq : |‖nullConeU d ζ‖ ^ 2 / (2 * nullConeV d ζ)| ≤ (d : ℝ) * M_u ^ 2 / (1 / 2) := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
      exact div_le_div₀ (by positivity) hu_sq (by norm_num) (by linarith)
    dsimp only [M_w]; linarith [le_abs_self (A * δ)]
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
    Real.sqrt_le_left (by positivity)]
  have hcoord : ∀ j : Fin (d + 2), ‖ζ j‖ ≤ B := by
    intro j; refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i ↦ ?_)) j
    · rw [Real.norm_eq_abs, ← nullConeW_apply]
      exact hw_le.trans (le_trans (le_max_right _ _) (le_max_right _ _))
    · rw [Real.norm_eq_abs, ← nullConeV_apply,
      abs_of_pos hv_pos]; exact hv_hi.trans (le_max_left _ _)
    · rw [Real.norm_eq_abs, ← nullConeU_apply]
      exact (hu_le i).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have hB_nn : 0 ≤ B := le_trans (by norm_num) (le_max_left _ _)
  exact (Finset.sum_le_sum (g := fun _ : Fin (d + 2) ↦ B ^ 2) fun j _ ↦
    sq_le_sq' (by linarith [norm_nonneg (ζ j), hB_nn]) (hcoord j)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)])

end CriticalAndCoordinates

/-! ### Section 2: Exact Lorentz Parabolic Shear and Anisotropic Rescaling Symmetry -/

section LorentzSymmetry

/-- Frequency-side Lorentz parabolic shear and anisotropic rescaling map
`(u, v, w) ↦ (σ⁻¹ (u - v s₀), v, (σ²)⁻¹ (w - ⟨s₀, u⟩ + (1/2) ‖s₀‖² v))`. -/
noncomputable def lightConeFreqMap (d : ℕ) (s₀ : Fin d → ℝ) (σ : ℝ)
    (ζ : EuclideanSpace ℝ (Fin (d + 2))) : EuclideanSpace ℝ (Fin (d + 2)) :=
  let s₀Vec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 s₀
  nullConeVec d (σ⁻¹ • (nullConeU d ζ - nullConeV d ζ • s₀Vec)) (nullConeV d ζ)
    ((σ ^ 2)⁻¹ * (nullConeW d ζ - ⟪s₀Vec, nullConeU d ζ⟫ +
      (1 / 2 : ℝ) * ‖s₀Vec‖ ^ 2 * nullConeV d ζ))

@[simp] lemma nullConeU_lightConeFreqMap (d : ℕ) (s₀ : Fin d → ℝ) (σ : ℝ)
    (ζ : EuclideanSpace ℝ (Fin (d + 2))) (i : Fin d) :
    nullConeU d (lightConeFreqMap d s₀ σ ζ) i = σ⁻¹ * (nullConeU d ζ i - nullConeV d ζ * s₀ i) := by
  simp [lightConeFreqMap]
@[simp] lemma nullConeV_lightConeFreqMap (d : ℕ) (s₀ : Fin d → ℝ) (σ : ℝ)
    (ζ : EuclideanSpace ℝ (Fin (d + 2))) :
    nullConeV d (lightConeFreqMap d s₀ σ ζ) = nullConeV d ζ := by simp [lightConeFreqMap]
lemma nullConeW_lightConeFreqMap (d : ℕ) (s₀ : Fin d → ℝ) (σ : ℝ)
    (ζ : EuclideanSpace ℝ (Fin (d + 2))) :
    nullConeW d (lightConeFreqMap d s₀ σ ζ) =
      (σ ^ 2)⁻¹ * (nullConeW d ζ - ⟪WithLp.toLp 2 s₀, nullConeU d ζ⟫ +
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 s₀‖ ^ 2 * nullConeV d ζ) := by simp [lightConeFreqMap]

/-- Frequency-side Lorentz parabolic shear and anisotropic rescaling equivalence for `σ ≠ 0`. -/
noncomputable def lightConeFreqCLE (d : ℕ) (s₀ : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    EuclideanSpace ℝ (Fin (d + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  let s₀Vec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 s₀
  LinearEquiv.toContinuousLinearEquiv
    { toFun := lightConeFreqMap d s₀ σ,
      invFun := fun ζ' ↦ nullConeVec d (σ • nullConeU d ζ' + nullConeV d ζ' • s₀Vec)
        (nullConeV d ζ') (σ ^ 2 * nullConeW d ζ' + σ * ⟪s₀Vec, nullConeU d ζ'⟫ +
          (1 / 2 : ℝ) * ‖s₀Vec‖ ^ 2 * nullConeV d ζ'),
      map_add' := fun x y ↦ by
        ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i ↦ ?_)) k
        · change nullConeW d (lightConeFreqMap d s₀ σ (x + y)) =
            nullConeW d (lightConeFreqMap d s₀ σ x) + nullConeW d (lightConeFreqMap d s₀ σ y)
          rw [nullConeW_lightConeFreqMap, nullConeW_lightConeFreqMap, nullConeW_lightConeFreqMap,
            show nullConeW d (x + y) = nullConeW d x + nullConeW d y from rfl,
            show nullConeV d (x + y) = nullConeV d x + nullConeV d y from rfl,
            show nullConeU d (x + y) = nullConeU d x + nullConeU d y from by
              ext i; simp [nullConeU_apply], inner_add_right]; ring
        · change nullConeV d (lightConeFreqMap d s₀ σ (x + y)) =
            nullConeV d (lightConeFreqMap d s₀ σ x) + nullConeV d (lightConeFreqMap d s₀ σ y)
          simp only [nullConeV_lightConeFreqMap]; rfl
        · change nullConeU d (lightConeFreqMap d s₀ σ (x + y)) i =
            nullConeU d (lightConeFreqMap d s₀ σ x) i + nullConeU d (lightConeFreqMap d s₀ σ y) i
          simp only [nullConeU_lightConeFreqMap, show nullConeU d (x + y) i =
            nullConeU d x i + nullConeU d y i from rfl, show nullConeV d (x + y) =
            nullConeV d x + nullConeV d y from rfl]; ring,
      map_smul' := fun c x ↦ by
        ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i ↦ ?_)) k
        · change nullConeW d (lightConeFreqMap d s₀ σ (c • x)) =
            c * nullConeW d (lightConeFreqMap d s₀ σ x)
          rw [nullConeW_lightConeFreqMap, nullConeW_lightConeFreqMap,
            show nullConeW d (c • x) = c * nullConeW d x from rfl,
            show nullConeV d (c • x) = c * nullConeV d x from rfl,
            show nullConeU d (c • x) = c • nullConeU d x from by
              ext i; simp [nullConeU_apply], inner_smul_right]; ring
        · change nullConeV d (lightConeFreqMap d s₀ σ (c • x)) =
            c * nullConeV d (lightConeFreqMap d s₀ σ x)
          simp only [nullConeV_lightConeFreqMap]; rfl
        · change nullConeU d (lightConeFreqMap d s₀ σ (c • x)) i =
            c * nullConeU d (lightConeFreqMap d s₀ σ x) i
          simp only [nullConeU_lightConeFreqMap, show nullConeU d (c • x) i =
            c * nullConeU d x i from rfl, show nullConeV d (c • x) =
            c * nullConeV d x from rfl]; ring,
      left_inv := fun ζ ↦ by
        ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i ↦ ?_)) k
        · simp only [← nullConeW_apply, nullConeW_nullConeVec, nullConeW_lightConeFreqMap,
            nullConeV_lightConeFreqMap, show nullConeU d (lightConeFreqMap d s₀ σ ζ) =
              σ⁻¹ • (nullConeU d ζ - nullConeV d ζ • s₀Vec) from by ext i; simp [s₀Vec]]
          rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
          dsimp only [s₀Vec]; field_simp [hσ, pow_ne_zero 2 hσ]; ring
        · rw [← nullConeV_apply, nullConeV_nullConeVec, nullConeV_lightConeFreqMap]; rfl
        · simp only [← nullConeU_apply, nullConeU_nullConeVec, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, nullConeU_lightConeFreqMap, nullConeV_lightConeFreqMap]
          change σ * (σ⁻¹ * (nullConeU d ζ i - nullConeV d ζ * s₀ i)) +
            nullConeV d ζ * s₀ i = nullConeU d ζ i; field_simp [hσ]; ring,
      right_inv := fun ζ' ↦ by
        ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i ↦ ?_)) k
        · simp only [← nullConeW_apply, nullConeW_lightConeFreqMap, nullConeU_nullConeVec,
            nullConeV_nullConeVec, nullConeW_nullConeVec]
          rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
          dsimp only [s₀Vec]; field_simp [hσ, pow_ne_zero 2 hσ]; ring
        · rw [← nullConeV_apply, nullConeV_lightConeFreqMap, nullConeV_nullConeVec]; rfl
        · simp only [← nullConeU_apply, nullConeU_lightConeFreqMap, nullConeU_nullConeVec,
            nullConeV_nullConeVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change σ⁻¹ * (σ * nullConeU d ζ' i + nullConeV d ζ' * s₀ i -
            nullConeV d ζ' * s₀ i) = nullConeU d ζ' i; field_simp [hσ]; ring }

lemma lightConeFreqCLE_apply (d : ℕ) (s₀ : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (ζ : EuclideanSpace ℝ (Fin (d + 2))) :
    lightConeFreqCLE d s₀ hσ ζ = lightConeFreqMap d s₀ σ ζ := by rfl

@[simp] lemma nullConeU_lightConeFreqCLE_symm (d : ℕ) (s₀ : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (ζ' : EuclideanSpace ℝ (Fin (d + 2))) (i : Fin d) :
    nullConeU d ((lightConeFreqCLE d s₀ hσ).symm ζ') i =
      σ * nullConeU d ζ' i + nullConeV d ζ' * s₀ i := by
  change (nullConeU d (nullConeVec d _ _ _)) i = _; simp

@[simp] lemma nullConeV_lightConeFreqCLE_symm (d : ℕ) (s₀ : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (ζ' : EuclideanSpace ℝ (Fin (d + 2))) :
    nullConeV d ((lightConeFreqCLE d s₀ hσ).symm ζ') = nullConeV d ζ' := by
  change nullConeV d (nullConeVec d _ _ _) = _; simp

lemma nullConeW_lightConeFreqCLE_symm (d : ℕ) (s₀ : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (ζ' : EuclideanSpace ℝ (Fin (d + 2))) :
    nullConeW d ((lightConeFreqCLE d s₀ hσ).symm ζ') =
      σ ^ 2 * nullConeW d ζ' + σ * ⟪WithLp.toLp 2 s₀, nullConeU d ζ'⟫ +
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 s₀‖ ^ 2 * nullConeV d ζ' := by
  change nullConeW d (nullConeVec d _ _ _) = _; simp

/-- Exact slope transformation identity: `u / v - (s₀ + σ s₁) = σ (u' / v' - s₁)`. -/
theorem lightConeFreqCLE_symm_slope_sub (d : ℕ) (s₀ s₁ : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {ζ' : EuclideanSpace ℝ (Fin (d + 2))} (hv : nullConeV d ζ' ≠ 0) (i : Fin d) :
    nullConeU d ((lightConeFreqCLE d s₀ hσ).symm ζ') i /
        nullConeV d ((lightConeFreqCLE d s₀ hσ).symm ζ') - (s₀ i + σ * s₁ i) =
      σ * (nullConeU d ζ' i / nullConeV d ζ' - s₁ i) := by
  simp only [nullConeU_lightConeFreqCLE_symm, nullConeV_lightConeFreqCLE_symm]
  field_simp [hv]; ring

/-- Exact cone-height transformation identity: `w - ‖u‖² / (2 v) = σ² (w' - ‖u'‖² / (2 v'))`. -/
theorem lightConeFreqCLE_symm_height (d : ℕ) (s₀ : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {ζ' : EuclideanSpace ℝ (Fin (d + 2))} (hv : nullConeV d ζ' ≠ 0) :
    nullConeW d ((lightConeFreqCLE d s₀ hσ).symm ζ') -
        ‖nullConeU d ((lightConeFreqCLE d s₀ hσ).symm ζ')‖ ^ 2 /
          (2 * nullConeV d ((lightConeFreqCLE d s₀ hσ).symm ζ')) =
      σ ^ 2 * (nullConeW d ζ' - ‖nullConeU d ζ'‖ ^ 2 / (2 * nullConeV d ζ')) := by
  let s₀Vec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 s₀
  rw [nullConeW_lightConeFreqCLE_symm, nullConeV_lightConeFreqCLE_symm,
    show nullConeU d ((lightConeFreqCLE d s₀ hσ).symm ζ') =
      σ • nullConeU d ζ' + nullConeV d ζ' • s₀Vec from by ext i; simp [s₀Vec],
    norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    real_inner_comm (nullConeU d ζ') s₀Vec]
  dsimp only [s₀Vec]; field_simp [hv]; ring

/-- Exact slope transformation identity under `lightConeFreqMap`:
`u' / v' - s₁ = σ⁻¹ (u / v - (s₀ + σ s₁))`. -/
theorem lightConeFreqMap_slope_sub (d : ℕ) (s₀ s₁ : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {ζ : EuclideanSpace ℝ (Fin (d + 2))} (hv : nullConeV d ζ ≠ 0) (i : Fin d) :
    nullConeU d (lightConeFreqMap d s₀ σ ζ) i / nullConeV d (lightConeFreqMap d s₀ σ ζ) - s₁ i =
      σ⁻¹ * (nullConeU d ζ i / nullConeV d ζ - (s₀ i + σ * s₁ i)) := by
  simp only [nullConeU_lightConeFreqMap, nullConeV_lightConeFreqMap]; field_simp [hσ, hv]; ring

/-- Exact cone-height transformation identity under `lightConeFreqMap`:
`w' - ‖u'‖² / (2 v') = (σ²)⁻¹ (w - ‖u‖² / (2 v))`. -/
theorem lightConeFreqMap_height (d : ℕ) (s₀ : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {ζ : EuclideanSpace ℝ (Fin (d + 2))} (hv : nullConeV d ζ ≠ 0) :
    nullConeW d (lightConeFreqMap d s₀ σ ζ) -
        ‖nullConeU d (lightConeFreqMap d s₀ σ ζ)‖ ^ 2 /
          (2 * nullConeV d (lightConeFreqMap d s₀ σ ζ)) =
      (σ ^ 2)⁻¹ * (nullConeW d ζ - ‖nullConeU d ζ‖ ^ 2 / (2 * nullConeV d ζ)) := by
  have h := lightConeFreqCLE_symm_height d s₀ hσ (ζ' :=
    lightConeFreqMap d s₀ σ ζ) (by simpa using hv)
  rw [← lightConeFreqCLE_apply d s₀ hσ, ContinuousLinearEquiv.symm_apply_apply,
    lightConeFreqCLE_apply] at h; rw [h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hσ), one_mul]

/-- Sector-neighborhood equivalence under `lightConeFreqCLE.symm` for `0 < σ`. -/
theorem lightConeFreqCLE_symm_mem_nullConeSectorNbhd_iff (d : ℕ) (s₀ s₁ : Fin d → ℝ)
    {σ σ₁ δ₁ A : ℝ} (hσ : 0 < σ) {ζ' : EuclideanSpace ℝ (Fin (d + 2))} :
    (lightConeFreqCLE d s₀ hσ.ne').symm ζ' ∈
        nullConeSectorNbhd d (fun i ↦ s₀ i + σ * s₁ i) (σ * σ₁) (σ ^ 2 * δ₁) A ↔
      ζ' ∈ nullConeSectorNbhd d s₁ σ₁ δ₁ A := by
  rw [mem_nullConeSectorNbhd_iff, mem_nullConeSectorNbhd_iff]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  refine ⟨fun ⟨hv, h1, h2⟩ ↦ ?_, fun ⟨hv, h1, h2⟩ ↦ ?_⟩
  · rw [nullConeV_lightConeFreqCLE_symm] at hv
    have hv_ne : nullConeV d ζ' ≠ 0 := (by linarith [hv.1] : 0 < nullConeV d ζ').ne'
    refine ⟨hv, fun i ↦ le_of_mul_le_mul_left ?_ hσ, le_of_mul_le_mul_left ?_ hσ2⟩
    · have hi := h1 i
      rwa [lightConeFreqCLE_symm_slope_sub d s₀ s₁ hσ.ne' hv_ne i, abs_mul, abs_of_pos hσ] at hi
    · rw [lightConeFreqCLE_symm_height d s₀ hσ.ne' hv_ne, abs_mul, abs_of_pos hσ2] at h2; linarith
  · have hv_ne : nullConeV d ζ' ≠ 0 := (by linarith [hv.1] : 0 < nullConeV d ζ').ne'
    refine ⟨by rwa [nullConeV_lightConeFreqCLE_symm], fun i ↦ ?_, ?_⟩
    · rw [lightConeFreqCLE_symm_slope_sub d s₀ s₁ hσ.ne' hv_ne i, abs_mul, abs_of_pos hσ]
      exact mul_le_mul_of_nonneg_left (h1 i) hσ.le
    · rw [lightConeFreqCLE_symm_height d s₀ hσ.ne' hv_ne, abs_mul, abs_of_pos hσ2]
      linarith [mul_le_mul_of_nonneg_left h2 hσ2.le]

/-- Spatial Lorentz parabolic shear and anisotropic rescaling equivalence on
`EuclideanSpace ℝ (Fin (d + 2))`. -/
noncomputable def lightConeLorentzCLE (d : ℕ) (s₀ : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    EuclideanSpace ℝ (Fin (d + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  (PaperLib.MeasureTheory.adjointCLE (lightConeFreqCLE d s₀ hσ)).symm

/-- Explicit coordinate formula for `lightConeLorentzCLE`. -/
theorem lightConeLorentzCLE_apply (d : ℕ) (s₀ : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin (d + 2))) :
    lightConeLorentzCLE d s₀ hσ x = let s₀Vec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 s₀
      nullConeVec d (σ • nullConeU d x + (σ * nullConeW d x) • s₀Vec) (nullConeV d x +
        ⟪s₀Vec, nullConeU d x⟫ +
          (1 / 2 : ℝ) * ‖s₀Vec‖ ^ 2 * nullConeW d x) (σ ^ 2 * nullConeW d x) := by
  let s₀Vec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 s₀; refine ext_inner_right ℝ fun y ↦ ?_
  change ⟪ContinuousLinearMap.adjoint ((lightConeFreqCLE d s₀ hσ).symm.toContinuousLinearMap) x,
    y⟫ = _
  rw [ContinuousLinearMap.adjoint_inner_left]; change ⟪x, (lightConeFreqCLE d s₀ hσ).symm y⟫ = _
  rw [inner_eq_nullCone d x ((lightConeFreqCLE d s₀ hσ).symm y), nullConeV_lightConeFreqCLE_symm,
    nullConeW_lightConeFreqCLE_symm, show nullConeU d ((lightConeFreqCLE d s₀ hσ).symm y) =
      σ • nullConeU d y + nullConeV d y • s₀Vec from by ext i; simp [s₀Vec]]
  conv_rhs => rw [← nullConeVec_eta d y]
  dsimp only; rw [inner_nullConeVec, inner_add_right, inner_smul_right, inner_smul_right,
    inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
    starRingEnd_apply, star_trivial, real_inner_comm (nullConeU d x) s₀Vec,
    real_inner_comm (nullConeU d y) s₀Vec]; dsimp only [s₀Vec]; ring

/-- Determinant of `lightConeLorentzCLE d s₀ hσ` equals `σ ^ (d + 2)`. -/
theorem det_lightConeLorentzCLE (d : ℕ) (s₀ : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    (lightConeLorentzCLE d s₀ hσ).toLinearEquiv.toLinearMap.det = σ ^ (d + 2) := by
  rw [show (lightConeLorentzCLE d s₀ hσ).toLinearEquiv.toLinearMap.det =
      (lightConeFreqCLE d s₀ hσ).symm.toLinearEquiv.toLinearMap.det from by
    change LinearMap.det (ContinuousLinearMap.adjoint
      ((lightConeFreqCLE d s₀ hσ).symm.toContinuousLinearMap)).toLinearMap = _
    exact PaperLib.MeasureTheory.det_adjoint_eq _]
  let b := (EuclideanSpace.basisFun (Fin (d + 2)) ℝ).toBasis; rw [← LinearMap.det_toMatrix b]
  let diag : Fin (d + 2) → ℝ := Fin.lastCases (σ ^ 2) (Fin.lastCases 1 fun _ : Fin d ↦ σ)
  let s₀Vec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 s₀
  let s₀Ext : Fin (d + 2) → ℝ := Fin.lastCases 0 (Fin.lastCases 0 s₀)
  let ML : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ := Matrix.of fun i j ↦
    if i = Fin.last (d + 1) then if j = Fin.last (d + 1) then 1
      else if j = Fin.castSucc (Fin.last d) then -(1 / 2 : ℝ) * ‖s₀Vec‖ ^ 2 else s₀Ext j
    else if i = j then 1 else 0
  let MU : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ := Matrix.of fun i j ↦
    if i = j then 1 else if j = Fin.castSucc (Fin.last d) then s₀Ext i else 0
  have hML_det : ML.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular (M := ML) (fun i j hij ↦ Fin.lastCases
      (fun h ↦ absurd h (not_lt_of_ge (Fin.le_last j))) (Fin.lastCases (fun h ↦ by
        simp [ML, h.ne, (Fin.castSucc_lt_last (Fin.last d)).ne]) (fun _ h ↦ by
        simp [ML, h.ne, (Fin.castSucc_lt_last _).ne])) i (show i < j from hij)),
      Finset.prod_eq_one fun i _ ↦ Fin.lastCases (by simp [ML]) (Fin.lastCases
        (by simp [ML, (Fin.castSucc_lt_last _).ne]) (fun _ ↦ by
          simp [ML, (Fin.castSucc_lt_last _).ne])) i]
  have hMU_det : MU.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (M := MU) (fun i j hij ↦ Fin.lastCases
      (fun h ↦ by simp [MU, h.ne', s₀Ext]) (Fin.lastCases (fun h ↦ by simp [MU, h.ne', h.ne])
        (fun i' h ↦ by simp [MU, h.ne', (h.trans (Fin.castSucc_lt_castSucc_iff.mpr
          (Fin.castSucc_lt_last i'))).ne])) i (show j < i from hij)),
      Finset.prod_eq_one fun _ _ ↦ by simp [MU]]
  have hs₀_dot : ∑ k : Fin d, s₀ k ^ 2 = ‖s₀Vec‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [s₀Vec, Real.norm_eq_abs, sq_abs]
  have hlt_last : ∀ k : Fin d, Fin.castSucc (Fin.castSucc k) < Fin.last (d + 1) := fun k ↦
    (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last k)).trans
      (Fin.castSucc_lt_last (Fin.last d))
  have hfac : LinearMap.toMatrix b b ((lightConeFreqCLE d s₀ hσ).symm.toLinearEquiv.toLinearMap) =
      ML * (MU * Matrix.diagonal diag) := by
    ext i j; simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero]
    have hML_col : ∀ k r : Fin (d + 2), r ≠ Fin.last (d + 1) → ML r k = if r = k then 1 else 0 :=
      fun k r hr ↦ by simp [ML, hr]
    have hu_last : nullConeU d (EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ)) = 0 := by
      ext r; simp [nullConeU_apply]
    have hu_d : nullConeU d (EuclideanSpace.single (Fin.castSucc (Fin.last d)) (1 : ℝ)) = 0 := by
      ext r; simp [nullConeU_apply]
    refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i' ↦ ?_)) i
    · change nullConeW d ((lightConeFreqCLE d s₀ hσ).symm (EuclideanSpace.single j (1 : ℝ))) = _
      rw [nullConeW_lightConeFreqCLE_symm]
      refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun j' ↦ ?_)) j
      · simp [hu_last, show nullConeV d (EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ)) = 0 from
          by simp [nullConeV_apply], nullConeW_apply, ML, MU, diag, s₀Ext,
            (Fin.castSucc_lt_last _).ne']
      · simp only [hu_d,
        show nullConeW d (EuclideanSpace.single (Fin.castSucc (Fin.last d)) (1 : ℝ))
          = 0 from by simp [nullConeW_apply], nullConeV_apply, PiLp.single_apply, ↓reduceIte,
          inner_zero_right, mul_zero, zero_add, mul_one, Fin.sum_univ_castSucc, ML, MU, diag, s₀Ext,
          Fin.lastCases_castSucc, Fin.lastCases_last, (Fin.castSucc_lt_last _).ne,
          (Fin.castSucc_lt_last _).ne', Fin.castSucc_inj, one_div, neg_mul, Matrix.of_apply,
          Finset.sum_const_zero, add_zero, mul_ite]
        simp_rw [← sq]; rw [hs₀_dot]; dsimp only [s₀Vec]; ring
      · have hin : ⟪WithLp.toLp 2 s₀, nullConeU d (EuclideanSpace.single
            (Fin.castSucc (Fin.castSucc j')) (1 : ℝ))⟫ = s₀ j' := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          simp [nullConeU_apply, PiLp.single_apply, Fin.castSucc_inj]
        simp [show nullConeV d (EuclideanSpace.single (Fin.castSucc (Fin.castSucc j')) (1 : ℝ)) = 0
          from by simp [nullConeV_apply], show nullConeW d (EuclideanSpace.single (Fin.castSucc
          (Fin.castSucc j')) (1 : ℝ)) = 0 from by simp [nullConeW_apply], hin, ML, MU, diag, s₀Ext,
          Fin.castSucc_inj]; ring
    · change nullConeV d ((lightConeFreqCLE d s₀ hσ).symm (EuclideanSpace.single j (1 : ℝ))) = _
      rw [nullConeV_lightConeFreqCLE_symm, nullConeV_apply, PiLp.single_apply]
      simp only [fun k ↦ hML_col k _ (Fin.castSucc_lt_last (Fin.last d)).ne, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun j' ↦ ?_)) j <;>
        simp [MU, diag, s₀Ext, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne',
          Fin.castSucc_inj]
    · change nullConeU d ((lightConeFreqCLE d s₀ hσ).symm (EuclideanSpace.single j (1 : ℝ))) i' = _
      rw [nullConeU_lightConeFreqCLE_symm, nullConeU_apply, nullConeV_apply, PiLp.single_apply,
        PiLp.single_apply]
      simp only [fun k ↦ hML_col k _ (hlt_last i').ne, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun j' ↦ ?_)) j <;>
        simp [MU, diag, s₀Ext, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne',
          Fin.castSucc_inj]
  rw [hfac, Matrix.det_mul, Matrix.det_mul, hML_det, hMU_det, Matrix.det_diagonal, one_mul, one_mul,
    Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [diag, Fin.lastCases_last, Fin.lastCases_castSucc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]; ring

/-- Absolute determinant of `lightConeLorentzCLE d s₀ hσ` equals `|σ| ^ (d + 2)`. -/
theorem abs_det_lightConeLorentzCLE (d : ℕ) (s₀ : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    |(lightConeLorentzCLE d s₀ hσ).toLinearEquiv.toLinearMap.det| = |σ| ^ (d + 2) := by
  rw [det_lightConeLorentzCLE, abs_pow]

private lemma map_cle_volume_dim {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.Measure.map B.toHomeomorph.toMeasurableEquiv
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal |B.toLinearEquiv.toLinearMap.det|⁻¹ • MeasureTheory.volume := by
  simpa using MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
    B.toLinearEquiv.isUnit_det'.ne_zero

private lemma comp_adjointCLE_symm_mem_fourierSupportedIn {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {S T : Set (EuclideanSpace ℝ (Fin n))} (hmap : ∀ ζ ∈ S, M ζ ∈ T)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : g ∈ MeasureTheory.fourierSupportedIn S) :
    (g ∘ ((adjointCLE M).symm).symm) ∈ MeasureTheory.fourierSupportedIn T := by
  set L := (adjointCLE M).symm
  have hint : MeasureTheory.Integrable (g ∘ L.symm) MeasureTheory.volume := by
    rw [← MeasureTheory.memLp_one_iff_integrable]
    exact (MeasureTheory.memLp_comp_measurableEquiv_iff_of_map_eq_smul
      L.toHomeomorph.toMeasurableEquiv (ENNReal.ofReal_pos.2 (inv_pos.2 (abs_pos.2
        L.toLinearEquiv.isUnit_det'.ne_zero))).ne' ENNReal.ofReal_ne_top
      (map_cle_volume_dim L)).1 (by
      rw [show ((g ∘ L.symm) ∘ L.toHomeomorph.toMeasurableEquiv) = g from by ext x; simp]
      exact MeasureTheory.memLp_one_iff_integrable.2 hg.1)
  refine ⟨hint, fun η hη ↦ ?_⟩
  have hadj : ContinuousLinearMap.adjoint L.symm.symm.toContinuousLinearMap η = M.symm η :=
    ext_inner_left ℝ fun x ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right]
      calc ⟪L.toContinuousLinearMap x, η⟫
          = ⟪L.toContinuousLinearMap x, M.toContinuousLinearMap (M.symm η)⟫ := by simp
        _ = ⟪(ContinuousLinearMap.adjoint M.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint
            M.symm.toContinuousLinearMap) x, M.symm η⟫ := by
            rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]; rfl
        _ = ⟪x, M.symm η⟫ := by rw [← ContinuousLinearMap.adjoint_comp, show
            M.symm.toContinuousLinearMap ∘L M.toContinuousLinearMap = ContinuousLinearMap.id ℝ _
            from by ext y; simp, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  rw [L.symm.fourier_comp g η, hadj,
    hg.2 (M.symm η) (fun hS ↦ hη (by simpa using hmap (M.symm η) hS)), smul_zero]

/-- General `(ℓ^q, L^p)` decoupling invariance under any continuous linear automorphism
`M : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)` in frequency space. -/
theorem hasLpDecoupling_of_freqCLE {n : ℕ} {ι₁ ι₂ : Type*} {s₁ : Finset ι₁} {s₂ : Finset ι₂}
    {S : ι₁ → Set (EuclideanSpace ℝ (Fin n))} {T : ι₂ → Set (EuclideanSpace ℝ (Fin n))}
    (M : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (e : ι₁ → ι₂) (he_inj : Set.InjOn e s₁) (he_mem : ∀ i ∈ s₁, e i ∈ s₂)
    (hmap : ∀ i ∈ s₁, ∀ ζ ∈ S i, M ζ ∈ T (e i)) {q p D : ℝ≥0∞} (hq0 : q ≠ 0)
    (hdec : MeasureTheory.HasLpDecoupling s₂
      (fun j ↦ MeasureTheory.fourierSupportedIn (T j)) q p D MeasureTheory.volume) :
    MeasureTheory.HasLpDecoupling s₁
      (fun i ↦ MeasureTheory.fourierSupportedIn (S i)) q p D MeasureTheory.volume := by
  classical
  let L := (PaperLib.MeasureTheory.adjointCLE M).symm
  have hL_dec := (MeasureTheory.hasLpDecoupling_comp_measurableEquiv_iff_of_map_eq_smul
    L.toHomeomorph.toMeasurableEquiv
    (ENNReal.ofReal_pos.2 (inv_pos.2 (abs_pos.2 L.toLinearEquiv.isUnit_det'.ne_zero))).ne'
    ENNReal.ofReal_ne_top (map_cle_volume_dim L)
    s₂ (fun j ↦ MeasureTheory.fourierSupportedIn (T j)) hq0 p D).2 hdec
  intro g hgLp hgS
  let f : ι₂ → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun j ↦ if h : ∃ i ∈ s₁, e i = j then g h.choose else 0
  have hf_eq : ∀ i ∈ s₁, f (e i) = g i := fun i hi ↦ by
    have hex : ∃ i' ∈ s₁, e i' = e i := ⟨i, hi, rfl⟩
    simp only [f, hex, ↓reduceDIte]; rw [he_inj hex.choose_spec.1 hi hex.choose_spec.2]
  have hf_zero : ∀ j ∈ s₂, j ∉ s₁.image e → f j = 0 := fun j _ hj ↦ by
    simp [f, show ¬ ∃ i ∈ s₁, e i = j from fun ⟨i, hi, hij⟩ ↦ hj (Finset.mem_image.2 ⟨i, hi, hij⟩)]
  rw [← show ∑ j ∈ s₂, f j = ∑ i ∈ s₁, g i from by
      rw [← Finset.sum_subset (Finset.image_subset_iff.2 he_mem) hf_zero,
        Finset.sum_image (fun a ha b hb hab ↦ he_inj ha hb hab)]
      exact Finset.sum_congr rfl fun i hi ↦ hf_eq i hi,
    ← show MeasureTheory.finsetLpMixedNorm s₂ q p f MeasureTheory.volume =
        MeasureTheory.finsetLpMixedNorm s₁ q p g MeasureTheory.volume from by
      rcases eq_or_ne q ∞ with rfl | hqtop
      · simp only [MeasureTheory.finsetLpMixedNorm_top_left]
        rw [show s₂.sup (fun j ↦ MeasureTheory.eLpNorm (f j) p MeasureTheory.volume) =
            (s₁.image e).sup (fun j ↦ MeasureTheory.eLpNorm (f j) p MeasureTheory.volume) from
          le_antisymm (Finset.sup_le fun j hj ↦ by
            by_cases hm : j ∈ s₁.image e
            · exact Finset.le_sup (f :=
              fun j ↦ MeasureTheory.eLpNorm (f j) p MeasureTheory.volume) hm
            · rw [hf_zero j hj hm, MeasureTheory.eLpNorm_zero]; exact bot_le)
            (Finset.sup_mono (Finset.image_subset_iff.2 he_mem)), Finset.sup_image]
        exact Finset.sup_congr rfl fun i hi ↦ by dsimp only [Function.comp_apply]; rw [hf_eq i hi]
      · rw [MeasureTheory.finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hqtop,
          MeasureTheory.finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hqtop,
          ← Finset.sum_subset (Finset.image_subset_iff.2 he_mem) (fun j hj hnot ↦ by
            rw [hf_zero j hj hnot, MeasureTheory.eLpNorm_zero,
              ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hq0 hqtop)]),
          Finset.sum_image (fun a ha b hb hab ↦ he_inj ha hb hab)]
        congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [hf_eq i hi]]
  refine hL_dec f (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · by_cases hex : ∃ i ∈ s₁, e i = j
    · simp only [f, hex, ↓reduceDIte]; exact hgLp hex.choose hex.choose_spec.1
    · simp [f, hex, MeasureTheory.MemLp.zero]
  · by_cases hex : ∃ i ∈ s₁, e i = j
    · obtain ⟨i, hi, rfl⟩ := hex; rw [hf_eq i hi]
      exact ⟨g i ∘ L.symm, comp_adjointCLE_symm_mem_fourierSupportedIn M (hmap i hi) (hgS i hi),
        by ext x; change g i (L.symm (L x)) = g i x; rw [L.symm_apply_apply]⟩
    · exact ⟨0, MeasureTheory.zero_mem_fourierSupportedIn (T j), by ext x; simp [f, hex]⟩

/-- Exact `(ℓ^q, L^p)` decoupling invariance under `lightConeFreqMap d s₀ σ` (`σ ≠ 0`). -/
theorem hasLpDecoupling_of_lightConeLorentzMap {d : ℕ} {ι₁ ι₂ : Type*}
    {s₁ : Finset ι₁} {s₂ : Finset ι₂}
    {S : ι₁ → Set (EuclideanSpace ℝ (Fin (d + 2)))}
    {T : ι₂ → Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (s₀ : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (e : ι₁ → ι₂) (he_inj : Set.InjOn e s₁) (he_mem : ∀ i ∈ s₁, e i ∈ s₂)
    (hmap : ∀ i ∈ s₁, ∀ ζ ∈ S i, lightConeFreqMap d s₀ σ ζ ∈ T (e i))
    {q p D : ℝ≥0∞} (hq0 : q ≠ 0)
    (hdec : MeasureTheory.HasLpDecoupling s₂
      (fun j ↦ MeasureTheory.fourierSupportedIn (T j)) q p D MeasureTheory.volume) :
    MeasureTheory.HasLpDecoupling s₁
      (fun i ↦ MeasureTheory.fourierSupportedIn (S i)) q p D MeasureTheory.volume :=
  hasLpDecoupling_of_freqCLE (lightConeFreqCLE d s₀ hσ) e he_inj he_mem
    (fun i hi ζ hζ ↦ by rw [lightConeFreqCLE_apply]; exact hmap i hi ζ hζ) hq0 hdec

end LorentzSymmetry

/-! ### Section 3: Euclidean Light-Cone Coordinates, Null-Rotation, and Finite Sector Cover -/

section EuclideanAndNullRotation

/-- Spatial component `ξ' ∈ ℝ^{d + 1}` of `ξ = (ξ', τ) ∈ ℝ^{d + 2}`. -/
noncomputable def euclidSpatial (d : ℕ) (ξ : EuclideanSpace ℝ (Fin (d + 2))) :
    EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun i : Fin (d + 1) ↦ ξ (Fin.castSucc i))

/-- Time component `τ = ξ_{d + 1}` of `ξ = (ξ', τ) ∈ ℝ^{d + 2}`. -/
def euclidTime (d : ℕ) (ξ : EuclideanSpace ℝ (Fin (d + 2))) : ℝ := ξ (Fin.last (d + 1))

/-- Assemble `(ξ', τ) ∈ ℝ^{d + 1} × ℝ` into `EuclideanSpace ℝ (Fin (d + 2))`. -/
noncomputable def euclidVec (d : ℕ) (ξ' : EuclideanSpace ℝ (Fin (d + 1))) (τ : ℝ) :
    EuclideanSpace ℝ (Fin (d + 2)) := WithLp.toLp 2 (Fin.lastCases τ (fun i : Fin (d + 1) ↦ ξ' i))

lemma euclidSpatial_apply (d : ℕ) (ξ : EuclideanSpace ℝ (Fin (d + 2))) (i : Fin (d + 1)) :
    euclidSpatial d ξ i = ξ (Fin.castSucc i) := by rfl
lemma euclidTime_apply (d : ℕ) (ξ : EuclideanSpace ℝ (Fin (d + 2))) :
    euclidTime d ξ = ξ (Fin.last (d + 1)) := by rfl

@[simp] lemma euclidSpatial_euclidVec (d : ℕ) (ξ' : EuclideanSpace ℝ (Fin (d + 1))) (τ : ℝ) :
    euclidSpatial d (euclidVec d ξ' τ) = ξ' := by ext i; simp [euclidSpatial_apply, euclidVec]
@[simp] lemma euclidTime_euclidVec (d : ℕ) (ξ' : EuclideanSpace ℝ (Fin (d + 1))) (τ : ℝ) :
    euclidTime d (euclidVec d ξ' τ) = τ := by simp [euclidTime_apply, euclidVec]
@[simp] lemma euclidVec_eta (d : ℕ) (ξ : EuclideanSpace ℝ (Fin (d + 2))) :
    euclidVec d (euclidSpatial d ξ) (euclidTime d ξ) = ξ := by
  ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [euclidVec, euclidSpatial_apply,
    euclidTime_apply]

@[fun_prop] lemma continuous_euclidSpatial (d : ℕ) : Continuous (euclidSpatial d) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (Fin.castSucc i))
@[fun_prop] lemma continuous_euclidTime (d : ℕ) : Continuous (euclidTime d) :=
  PiLp.continuous_apply 2 _ _

/-- Truncated Euclidean light-cone `δ`-neighborhood
`{(ξ', τ) : ‖ξ'‖ ∈ [1/2, 2], |τ - ‖ξ'‖| ≤ δ}` in `ℝ^{d + 2}`. -/
def euclidConeNbhd (d : ℕ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin (d + 2))) :=
  {ξ | ‖euclidSpatial d ξ‖ ∈ Set.Icc (1 / 2 : ℝ) 2 ∧ |euclidTime d ξ - ‖euclidSpatial d ξ‖| ≤ δ}

/-- Membership characterization for `euclidConeNbhd`. -/
@[grind =]
theorem mem_euclidConeNbhd_iff {d : ℕ} {δ : ℝ} {ξ : EuclideanSpace ℝ (Fin (d + 2))} :
    ξ ∈ euclidConeNbhd d δ ↔ ‖euclidSpatial d ξ‖ ∈ Set.Icc (1 / 2 : ℝ) 2 ∧
      |euclidTime d ξ - ‖euclidSpatial d ξ‖| ≤ δ := by rfl

/-- Angular sector of `euclidConeNbhd d δ` around unit direction
`θ : EuclideanSpace ℝ (Fin (d + 1))` of spherical-cap radius `σ`. -/
def euclidConeSectorNbhd (d : ℕ) (θ : EuclideanSpace ℝ (Fin (d + 1))) (σ δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 2))) :=
  {ξ | ‖euclidSpatial d ξ‖ ∈ Set.Icc (1 / 2 : ℝ) 2 ∧ ‖(‖euclidSpatial d ξ‖)⁻¹ •
    euclidSpatial d ξ - θ‖ ≤ σ ∧ |euclidTime d ξ - ‖euclidSpatial d ξ‖| ≤ δ}

/-- Membership characterization for `euclidConeSectorNbhd`. -/
@[grind =]
theorem mem_euclidConeSectorNbhd_iff {d : ℕ} {θ : EuclideanSpace ℝ (Fin (d + 1))} {σ δ : ℝ}
    {ξ : EuclideanSpace ℝ (Fin (d + 2))} : ξ ∈ euclidConeSectorNbhd d θ σ δ ↔
      ‖euclidSpatial d ξ‖ ∈ Set.Icc (1 / 2 : ℝ) 2 ∧ ‖(‖euclidSpatial d ξ‖)⁻¹ •
        euclidSpatial d ξ - θ‖ ≤ σ ∧ |euclidTime d ξ - ‖euclidSpatial d ξ‖| ≤ δ := by rfl

lemma euclidConeSectorNbhd_subset_euclidConeNbhd (d : ℕ) (θ : EuclideanSpace ℝ (Fin (d + 1)))
    (σ δ : ℝ) : euclidConeSectorNbhd d θ σ δ ⊆ euclidConeNbhd d δ := fun _ hξ ↦ ⟨hξ.1, hξ.2.2⟩

/-- Every `euclidConeSectorNbhd` around a unit vector `θ` with `0 ≤ σ`, `0 ≤ δ` is nonempty. -/
theorem euclidConeSectorNbhd_nonempty (d : ℕ) {θ : EuclideanSpace ℝ (Fin (d + 1))}
    (hθ : θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {σ δ : ℝ}
    (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) : (euclidConeSectorNbhd d θ σ δ).Nonempty := by
  have hθ1 : ‖θ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hθ
  exact ⟨euclidVec d θ 1, mem_euclidConeSectorNbhd_iff.2
    ⟨⟨by norm_num [hθ1], by norm_num [hθ1]⟩, by simpa [hθ1] using hσ, by simpa [hθ1] using hδ⟩⟩

private noncomputable def householderReflLM (d : ℕ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearMap.id - (2 / ‖v‖ ^ 2) • (innerSL ℝ v).toLinearMap.smulRight v

private lemma householderReflLM_apply (d : ℕ) (v x : EuclideanSpace ℝ (Fin (d + 1))) :
    householderReflLM d v x = x - (2 / ‖v‖ ^ 2 * ⟪v, x⟫) • v := by
  simp only [householderReflLM, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_smul]

private lemma householderReflLM_invol (d : ℕ) {v : EuclideanSpace ℝ (Fin (d + 1))} (hv : v ≠ 0)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : householderReflLM d v (householderReflLM d v x) = x := by
  rw [householderReflLM_apply, householderReflLM_apply, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, show 2 / ‖v‖ ^ 2 * (⟪v, x⟫ - 2 / ‖v‖ ^ 2 * ⟪v, x⟫ * ‖v‖ ^ 2) =
      -(2 / ‖v‖ ^ 2 * ⟪v, x⟫) by field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)]; ring,
    neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma householderReflLM_norm (d : ℕ) {v : EuclideanSpace ℝ (Fin (d + 1))} (hv : v ≠ 0)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : ‖householderReflLM d v x‖ = ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (householderReflLM d v x)), ← Real.sqrt_sq (norm_nonneg x)]
  congr 1; rw [householderReflLM_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, inner_smul_right,
      real_inner_comm v x]; field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)]; ring

/-- Explicit Householder orthogonal reflection sending a unit vector
`θ₀ ∈ Metric.sphere 0 1` to the last standard basis vector `e_last` in `ℝ^{d + 1}`. -/
noncomputable def unitVectorIsometryCLE (d : ℕ) (θ₀ : EuclideanSpace ℝ (Fin (d + 1)))
    (_ : θ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  let eLast : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single (Fin.last d) 1
  if h : θ₀ = eLast then LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (d + 1)))
  else let v : EuclideanSpace ℝ (Fin (d + 1)) := θ₀ - eLast
    { toFun := householderReflLM d v, invFun := householderReflLM d v,
      map_add' := (householderReflLM d v).map_add, map_smul' := (householderReflLM d v).map_smul,
      left_inv := householderReflLM_invol d (sub_ne_zero.mpr h),
      right_inv := householderReflLM_invol d (sub_ne_zero.mpr h),
      norm_map' := householderReflLM_norm d (sub_ne_zero.mpr h) }

/-- `unitVectorIsometryCLE` sends `θ₀` to `EuclideanSpace.single (Fin.last d) 1`. -/
theorem unitVectorIsometryCLE_apply_self (d : ℕ) (θ₀ : EuclideanSpace ℝ (Fin (d + 1)))
    (hθ₀ : θ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    unitVectorIsometryCLE d θ₀ hθ₀ θ₀ = EuclideanSpace.single (Fin.last d) 1 := by
  let eLast : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single (Fin.last d) 1
  have heLast : ‖eLast‖ = 1 := by simp [eLast]
  have hθ_norm : ‖θ₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hθ₀
  dsimp only [unitVectorIsometryCLE]; split_ifs with h
  · exact h
  · change householderReflLM d (θ₀ - eLast) θ₀ = eLast; rw [householderReflLM_apply]
    let v : EuclideanSpace ℝ (Fin (d + 1)) := θ₀ - eLast
    have hv_sq : ‖v‖ ^ 2 = 2 - 2 * ⟪θ₀, eLast⟫ := by
      rw [show v = θ₀ - eLast from rfl, norm_sub_sq_real, hθ_norm, heLast]; ring
    have hv_θ : ⟪v, θ₀⟫ = 1 - ⟪θ₀, eLast⟫ := by
      rw [show v = θ₀ - eLast from rfl, inner_sub_left, real_inner_self_eq_norm_sq,
        hθ_norm, real_inner_comm eLast θ₀]; ring
    have hden : 1 - ⟪θ₀, eLast⟫ ≠ 0 := fun h0 ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)) (by rw [hv_sq]; linarith)
    change θ₀ - (2 / ‖v‖ ^ 2 * ⟪v, θ₀⟫) • v = eLast
    rw [show 2 / ‖v‖ ^ 2 * ⟪v, θ₀⟫ = 1 from by rw [hv_sq, hv_θ]; field_simp [hden], one_smul]
    change θ₀ - (θ₀ - eLast) = eLast; abel

/-- The last coordinate of `unitVectorIsometryCLE d θ₀ hθ₀ x` equals `⟪x, θ₀⟫`. -/
theorem unitVectorIsometryCLE_apply_last (d : ℕ) (θ₀ : EuclideanSpace ℝ (Fin (d + 1)))
    (hθ₀ : θ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : unitVectorIsometryCLE d θ₀ hθ₀ x (Fin.last d) =
      ⟪x, θ₀⟫ := by
  rw [show unitVectorIsometryCLE d θ₀ hθ₀ x (Fin.last d) =
      ⟪unitVectorIsometryCLE d θ₀ hθ₀ x, EuclideanSpace.single (Fin.last d) 1⟫ from by
    rw [EuclideanSpace.inner_single_right]; simp,
    ← unitVectorIsometryCLE_apply_self d θ₀ hθ₀, LinearIsometryEquiv.inner_map_map]

/-- Null-rotation equivalence `(u, y_d, τ) ↦ (u, (y_d + τ) / 2, τ - y_d)` on
`EuclideanSpace ℝ (Fin (d + 2))`. -/
noncomputable def nullRotationCLE (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ ↦ let y' := euclidSpatial d ξ; nullConeVec d (WithLp.toLp 2 fun i : Fin d ↦
        y' (Fin.castSucc i)) ((y' (Fin.last d) +
          euclidTime d ξ) / 2) (euclidTime d ξ - y' (Fin.last d)),
      invFun := fun ζ ↦ euclidVec d (WithLp.toLp 2 (Fin.lastCases (nullConeV d ζ -
        nullConeW d ζ / 2)
        (fun i : Fin d ↦ nullConeU d ζ i))) (nullConeV d ζ + nullConeW d ζ / 2),
      map_add' := fun x y ↦ by ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i ↦ ?_)) k <;>
        simp [nullConeVec, euclidSpatial_apply, euclidTime_apply] <;> ring,
      map_smul' := fun c x ↦ by ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i ↦ ?_)) k <;>
        simp [nullConeVec, euclidSpatial_apply, euclidTime_apply] <;> ring,
      left_inv := fun ξ ↦ by ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i ↦ ?_)) k <;>
        simp [euclidVec, nullConeVec, euclidSpatial_apply, euclidTime_apply, nullConeU_apply,
          nullConeV_apply, nullConeW_apply] <;> ring,
      right_inv := fun ζ ↦ by ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i ↦ ?_)) k <;>
        simp [euclidVec, nullConeVec, euclidSpatial_apply, euclidTime_apply, nullConeU_apply,
          nullConeV_apply, nullConeW_apply] }

@[simp] lemma nullConeU_nullRotationCLE (d : ℕ) (ξ : EuclideanSpace ℝ (Fin (d + 2))) (i : Fin d) :
    nullConeU d (nullRotationCLE d ξ) i = ξ (Fin.castSucc (Fin.castSucc i)) := by
  change (nullConeU d (nullConeVec d _ _ _)) i = _; simp [euclidSpatial_apply]
@[simp] lemma nullConeV_nullRotationCLE (d : ℕ) (ξ : EuclideanSpace ℝ (Fin (d + 2))) :
    nullConeV d (nullRotationCLE d ξ) =
      (ξ (Fin.castSucc (Fin.last d)) + ξ (Fin.last (d + 1))) / 2 := by
  change nullConeV d (nullConeVec d _ _ _) = _; simp [euclidSpatial_apply, euclidTime_apply]
@[simp] lemma nullConeW_nullRotationCLE (d : ℕ) (ξ : EuclideanSpace ℝ (Fin (d + 2))) :
    nullConeW d (nullRotationCLE d ξ) = ξ (Fin.last (d + 1)) - ξ (Fin.castSucc (Fin.last d)) := by
  change nullConeW d (nullConeVec d _ _ _) = _; simp [euclidSpatial_apply, euclidTime_apply]

/-- Exact algebraic null-rotation cone identity:
`τ - y_d - ‖u‖² / (τ + y_d) = (τ² - ‖ξ'‖²) / (τ + y_d)`. -/
theorem nullRotation_cone_identity (d : ℕ) (ξ' : EuclideanSpace ℝ (Fin (d + 1))) (τ : ℝ)
    (hden : τ + ξ' (Fin.last d) ≠ 0) :
    τ - ξ' (Fin.last d) - ‖WithLp.toLp 2 (fun i : Fin d ↦ ξ' (Fin.castSucc i))‖ ^ 2 /
        (τ + ξ' (Fin.last d)) = (τ ^ 2 - ‖ξ'‖ ^ 2) / (τ + ξ' (Fin.last d)) := by
  have hnorm : ‖ξ'‖ ^ 2 =
      ‖WithLp.toLp 2 (fun i : Fin d ↦ ξ' (Fin.castSucc i))‖ ^ 2 + (ξ' (Fin.last d)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]; field_simp [hden]; ring

/-- Composed orthogonal rotation + null-rotation mapping `euclidConeSectorNbhd d θ₀` into
`nullConeSectorNbhd d 0`. -/
noncomputable def euclidToNullConeCLE (d : ℕ) (θ₀ : EuclideanSpace ℝ (Fin (d + 1)))
    (hθ₀ : θ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    EuclideanSpace ℝ (Fin (d + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  ((MeasureTheory.splitEuclideanCLE (d + 1) 1).trans
    (((unitVectorIsometryCLE d θ₀ hθ₀).toContinuousLinearEquiv.prodCongr
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)))).trans
      (MeasureTheory.splitEuclideanCLE (d + 1) 1).symm)).trans (nullRotationCLE d)

private lemma euclidToNullConeCLE_coords (d : ℕ) (θ₀ : EuclideanSpace ℝ (Fin (d + 1)))
    (hθ₀ : θ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (ξ : EuclideanSpace ℝ (Fin (d + 2))) :
    let y' := unitVectorIsometryCLE d θ₀ hθ₀ (euclidSpatial d ξ)
    nullConeU d (euclidToNullConeCLE d θ₀ hθ₀ ξ) =
        WithLp.toLp 2 (fun i : Fin d ↦ y' (Fin.castSucc i)) ∧
      nullConeV d (euclidToNullConeCLE d θ₀ hθ₀ ξ) =
        (⟪euclidSpatial d ξ, θ₀⟫ + euclidTime d ξ) / 2 ∧
      nullConeW d (euclidToNullConeCLE d θ₀ hθ₀ ξ) = euclidTime d ξ - ⟪euclidSpatial d ξ, θ₀⟫ := by
  dsimp only [euclidToNullConeCLE, ContinuousLinearEquiv.trans_apply]
  let p := ((unitVectorIsometryCLE d θ₀ hθ₀).toContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))))
    (MeasureTheory.splitEuclideanCLE (d + 1) 1 ξ)
  have hp1 : p.1 = unitVectorIsometryCLE d θ₀ hθ₀ (euclidSpatial d ξ) := by
    simp [p, show (MeasureTheory.splitEuclideanCLE (d + 1) 1 ξ).1 = euclidSpatial d ξ from by
      ext j; exact MeasureTheory.splitEuclideanCLE_apply_fst (n₁ := d + 1) (n₂ := 1) ξ j]
  have hcast : ∀ i : Fin (d + 1), (MeasureTheory.splitEuclideanCLE (d + 1) 1).symm p
      (Fin.castSucc i) = unitVectorIsometryCLE d θ₀ hθ₀ (euclidSpatial d ξ) i := fun i ↦ by
    rw [← hp1]; exact MeasureTheory.splitEuclideanCLE_symm_castAdd (n₁ := d + 1) (n₂ := 1) _ _ i
  have hlast : (MeasureTheory.splitEuclideanCLE (d + 1) 1).symm p (Fin.last (d + 1)) =
      euclidTime d ξ := by
    change (MeasureTheory.splitEuclideanCLE (d + 1) 1).symm p (Fin.natAdd (d + 1) 0) = _
    rw [MeasureTheory.splitEuclideanCLE_symm_natAdd]; simp only [euclidTime_apply]; rfl
  refine ⟨by ext i; rw [nullConeU_nullRotationCLE, hcast (Fin.castSucc i)],
    by rw [nullConeV_nullRotationCLE, hcast (Fin.last d), hlast, unitVectorIsometryCLE_apply_last],
    by rw [nullConeW_nullRotationCLE, hcast (Fin.last d), hlast, unitVectorIsometryCLE_apply_last]⟩

/-- `euclidToNullConeCLE d θ₀ hθ₀` maps `euclidConeSectorNbhd d θ₀ σ₀ δ` into
`nullConeSectorNbhd d 0 1 δ 9` whenever `0 ≤ σ₀ ≤ 1 / 4` and `0 ≤ δ ≤ 1 / 4`. -/
theorem euclidToNullConeCLE_mem_nullConeSectorNbhd (d : ℕ) (θ₀ : EuclideanSpace ℝ (Fin (d + 1)))
    (hθ₀ : θ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {σ₀ δ : ℝ} (_ : 0 ≤ σ₀) (hσ₀_le : σ₀ ≤ 1 / 4) (_ : 0 ≤ δ) (hδ_le : δ ≤ 1 / 4)
    {ξ : EuclideanSpace ℝ (Fin (d + 2))} (hξ : ξ ∈ euclidConeSectorNbhd d θ₀ σ₀ δ) :
    euclidToNullConeCLE d θ₀ hθ₀ ξ ∈ nullConeSectorNbhd d 0 1 δ 9 := by
  rw [mem_euclidConeSectorNbhd_iff] at hξ; rcases hξ with ⟨⟨hr_lo, hr_hi⟩, hcap, hcone⟩
  have hθ_norm : ‖θ₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hθ₀
  set ξ' := euclidSpatial d ξ; set τ := euclidTime d ξ; set r := ‖ξ'‖
  have hr_pos : 0 < r := by linarith
  set y' := unitVectorIsometryCLE d θ₀ hθ₀ ξ'
  obtain ⟨hu_eq, hv_eq, hw_eq⟩ := euclidToNullConeCLE_coords d θ₀ hθ₀ ξ
  have hy_norm : ‖y'‖ = r := (unitVectorIsometryCLE d θ₀ hθ₀).norm_map ξ'
  have hy_last : y' (Fin.last d) = ⟪ξ', θ₀⟫ := unitVectorIsometryCLE_apply_last d θ₀ hθ₀ ξ'
  have hcos_ge : 31 / 32 ≤ ⟪r⁻¹ • ξ', θ₀⟫ := by
    have hid : ‖r⁻¹ • ξ' - θ₀‖ ^ 2 = 2 - 2 * ⟪r⁻¹ • ξ', θ₀⟫ := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr_pos),
        inv_mul_cancel₀ hr_pos.ne', hθ_norm]; ring
    nlinarith [sq_le_sq' (by linarith [norm_nonneg (r⁻¹ • ξ' - θ₀)]) hcap]
  have hyd_ge : (31 / 32 : ℝ) * r ≤ ⟪ξ', θ₀⟫ := by
    have hm := mul_le_mul_of_nonneg_left hcos_ge hr_pos.le
    rw [← real_inner_smul_left, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul] at hm; linarith
  have hyd_le : ⟪ξ', θ₀⟫ ≤ r :=
    (le_abs_self _).trans (by simpa [hθ_norm] using abs_real_inner_le_norm ξ' θ₀)
  have hτ_lo : r - δ ≤ τ := by linarith [(abs_le.1 hcone).1]
  have hτ_hi : τ ≤ r + δ := by linarith [(abs_le.1 hcone).2]
  have hv_pos : 0 < (⟪ξ', θ₀⟫ + τ) / 2 := by linarith
  have hu_norm_le : ‖nullConeU d (euclidToNullConeCLE d θ₀ hθ₀ ξ)‖ ≤ r / 2 := by
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_; rw [← sq, hu_eq]
    have hsq : ‖y'‖ ^ 2 = ‖WithLp.toLp 2 (fun i : Fin d ↦ y' (Fin.castSucc i))‖ ^ 2 +
        (y' (Fin.last d)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hy_norm, hy_last] at hsq; nlinarith [sq_le_sq' (by linarith) hyd_ge]
  rw [mem_nullConeSectorNbhd_iff]; refine ⟨⟨by linarith, by linarith⟩, fun i ↦ ?_, ?_⟩
  · rw [hv_eq, Pi.zero_apply, sub_zero, abs_div, abs_of_pos hv_pos, div_le_one hv_pos]
    have hi : |nullConeU d (euclidToNullConeCLE d θ₀ hθ₀ ξ) i| ≤
        ‖nullConeU d (euclidToNullConeCLE d θ₀ hθ₀ ξ)‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
    linarith
  · rw [hv_eq, hw_eq, hu_eq, show 2 * ((⟪ξ', θ₀⟫ + τ) / 2) = τ + y' (Fin.last d) by
        rw [hy_last]; ring,
      show τ - ⟪ξ', θ₀⟫ = τ - y' (Fin.last d) by rw [hy_last],
      nullRotation_cone_identity d y' τ (by rw [hy_last]; linarith), hy_norm,
      abs_div, abs_of_pos (by rw [hy_last]; linarith : 0 < τ + y' (Fin.last d)),
      show τ ^ 2 - r ^ 2 = (τ - r) * (τ + r) by ring, abs_mul]
    have hden_ge : (1 / 2 : ℝ) ≤ τ + y' (Fin.last d) := by rw [hy_last]; linarith
    have hsum_le : |τ + r| ≤ 9 / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact (div_le_div₀ (by positivity) (mul_le_mul hcone hsum_le (abs_nonneg _) (by linarith))
      (by norm_num) hden_ge).trans_eq (by ring)

/-- For any `σ₀ > 0`, the unit sphere `Metric.sphere 0 1 ⊆ ℝ^{d + 1}` is covered by finitely many
closed balls of radius `σ₀` centered at points of the sphere. -/
theorem exists_finset_sphere_cover (d : ℕ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ∃ Θ : Finset (EuclideanSpace ℝ (Fin (d + 1))),
      (∀ θ ∈ Θ, θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ⊆ ⋃ θ ∈ Θ, Metric.closedBall θ σ₀ := by
  classical
  obtain ⟨t, ht_sub, ht_cov⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (d + 1)))
    1).elim_nhds_subcover (fun θ ↦ Metric.ball θ σ₀) fun θ _ ↦ Metric.ball_mem_nhds θ hσ₀
  exact ⟨t, fun θ hθ ↦ ht_sub θ hθ, fun θ hθ ↦ let ⟨θ₀, hθ₀, hmem⟩ := Set.mem_iUnion₂.1 (ht_cov hθ)
    Set.mem_iUnion₂.2 ⟨θ₀, hθ₀, Metric.ball_subset_closedBall hmem⟩⟩

/-- Every `euclidConeNbhd d δ` is covered by finitely many sectors `euclidConeSectorNbhd d θ σ₀ δ`
for any `0 < σ₀`. -/
theorem euclidConeNbhd_subset_iUnion_euclidConeSectorNbhd (d : ℕ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (δ : ℝ) :
    ∃ Θ : Finset (EuclideanSpace ℝ (Fin (d + 1))),
      (∀ θ ∈ Θ, θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
      euclidConeNbhd d δ ⊆ ⋃ θ ∈ Θ, euclidConeSectorNbhd d θ σ₀ δ := by
  obtain ⟨Θ, hΘ_sph, hΘ_cov⟩ := exists_finset_sphere_cover d hσ₀
  refine ⟨Θ, hΘ_sph, fun ξ hξ ↦ ?_⟩; rw [mem_euclidConeNbhd_iff] at hξ
  have hr_pos : 0 < ‖euclidSpatial d ξ‖ := by linarith [hξ.1.1]
  obtain ⟨θ, hθ, hball⟩ := Set.mem_iUnion₂.1 (hΘ_cov (show (‖euclidSpatial d ξ‖)⁻¹ •
      euclidSpatial d ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 from by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr_pos), inv_mul_cancel₀ hr_pos.ne']))
  rw [Metric.mem_closedBall, dist_eq_norm] at hball; exact Set.mem_iUnion₂.2 ⟨θ, hθ, hξ.1, hball,
    hξ.2⟩

/-- For `0 ≤ δ ≤ 1 / 4`, every `euclidConeNbhd d δ` is covered by finitely many rotated
null-cone sectors `(euclidToNullConeCLE d θ hθ) ⁻¹' nullConeSectorNbhd d 0 1 δ 9`. -/
theorem euclidConeNbhd_subset_iUnion_rotated_nullConeSectorNbhd (d : ℕ) {δ : ℝ}
    (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ 1 / 4) :
    ∃ Θ : Finset (EuclideanSpace ℝ (Fin (d + 1))),
      ∃ hΘ : ∀ θ ∈ Θ, θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, euclidConeNbhd d δ ⊆
        ⋃ (θ : Θ), (euclidToNullConeCLE d θ.1 (hΘ θ.1 θ.2)) ⁻¹' nullConeSectorNbhd d 0 1 δ 9 := by
  obtain ⟨Θ, hΘ_sph, hcov⟩ := euclidConeNbhd_subset_iUnion_euclidConeSectorNbhd d
    (by norm_num : (0 : ℝ) < 1 / 4) δ
  exact ⟨Θ, hΘ_sph, fun ξ hξ ↦ let ⟨θ, hθ, hsec⟩ := Set.mem_iUnion₂.1 (hcov hξ)
    Set.mem_iUnion.2 ⟨⟨θ, hθ⟩, euclidToNullConeCLE_mem_nullConeSectorNbhd d θ (hΘ_sph θ hθ)
      (by norm_num) le_rfl hδ_nn hδ_le hsec⟩⟩

end EuclideanAndNullRotation

/-! ### Section 4: Single-Step Narrow-$v$-Slab Decoupling -/

section SingleStepSlabDecoupling

open _root_.MeasureTheory

private lemma lintegral_slice_rpow {n₁ n₂ : ℕ} (h : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℂ)
    (hc : Continuous h) {p : ℝ} (hp : 0 < p) :
    eLpNorm h (ENNReal.ofReal p) volume ^ p = ∫⁻ x₂ : EuclideanSpace ℝ (Fin n₂),
      eLpNorm (fun x₁ ↦ h ((splitEuclideanCLE n₁ n₂).symm (x₁, x₂)))
        (ENNReal.ofReal p) volume ^ p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hmp : MeasurePreserving (splitEuclideanCLE n₁ n₂).symm (volume.prod volume) volume :=
    (measurePreserving_splitEuclideanCLE n₁ n₂).symm
      (splitEuclideanCLE n₁ n₂).toHomeomorph.toMeasurableEquiv
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hc.aestronglyMeasurable,
    hto, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
    ← hmp.lintegral_comp_emb (splitEuclideanCLE n₁ n₂).symm.toHomeomorph.measurableEmbedding
      (fun x ↦ ‖h x‖ₑ ^ p), lintegral_prod_symm
      (fun z ↦ ‖h ((splitEuclideanCLE n₁ n₂).symm z)‖ₑ ^ p)
      ((hc.eNorm.measurable.pow_const p).comp
        (splitEuclideanCLE n₁ n₂).symm.continuous.measurable).aemeasurable]
  refine lintegral_congr fun x₂ ↦ ?_
  have hcs : Continuous (fun x₁ ↦ h ((splitEuclideanCLE n₁ n₂).symm (x₁, x₂))) :=
    hc.comp ((splitEuclideanCLE n₁ n₂).symm.continuous.comp (continuous_id.prodMk continuous_const))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hcs.aestronglyMeasurable,
    hto, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

private lemma slice_fourierSupportedIn {n₁ n₂ : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n₁ + n₂)))} {T : Set (EuclideanSpace ℝ (Fin n₁))}
    (hS_bdd : Bornology.IsBounded S) (hproj : ∀ ξ ∈ S, (splitEuclideanCLE n₁ n₂ ξ).1 ∈ T)
    {g : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℂ} (hg : g ∈ fourierSupportedIn S)
    (x₂ : EuclideanSpace ℝ (Fin n₂)) (hint : Integrable
      (fun x₁ ↦ (𝓕⁻ (𝓕 g)) ((splitEuclideanCLE n₁ n₂).symm (x₁, x₂))) volume) :
    (fun x₁ ↦ (𝓕⁻ (𝓕 g)) ((splitEuclideanCLE n₁ n₂).symm (x₁, x₂))) ∈
      fourierSupportedIn T := by
  have hmp : MeasurePreserving (splitEuclideanCLE n₁ n₂).symm (volume.prod volume) volume :=
    (measurePreserving_splitEuclideanCLE n₁ n₂).symm
      (splitEuclideanCLE n₁ n₂).toHomeomorph.toMeasurableEquiv
  let slice : EuclideanSpace ℝ (Fin n₁) → ℂ :=
    fun x₁ ↦ (𝓕⁻ (𝓕 g)) ((splitEuclideanCLE n₁ n₂).symm (x₁, x₂))
  let G : EuclideanSpace ℝ (Fin n₁) → ℂ := fun ζ₁ ↦ ∫ ζ₂ : EuclideanSpace ℝ (Fin n₂),
    𝐞 ⟪ζ₂, x₂⟫ • 𝓕 g ((splitEuclideanCLE n₁ n₂).symm (ζ₁, ζ₂))
  have hFg_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      𝓕 g ((splitEuclideanCLE n₁ n₂).symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb (splitEuclideanCLE n₁ n₂).symm.toHomeomorph.measurableEmbedding).mpr
      (integrable_fourier_of_fourierSupportedIn_bounded hS_bdd hg)
  have hG_int : Integrable G volume := (hFg_prod.norm.mono ((Real.continuous_fourierChar.comp
    (continuous_snd.inner continuous_const)).smul ((Integrable.continuous_fourier hg.1).comp
      (splitEuclideanCLE n₁ n₂).symm.continuous)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ by simp [Circle.norm_smul]) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      𝐞 ⟪p.2, x₂⟫ • 𝓕 g ((splitEuclideanCLE n₁ n₂).symm p)) (volume.prod volume)).integral_prod_left
  have hG_cont : Continuous G := by
    obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall 0; let R₀ := max R 0
    have hR₀ := hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n₁ + n₂)))
      R₀).exists_bound_of_continuousOn (Integrable.continuous_fourier hg.1).continuousOn
    refine continuous_of_dominated (bound := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n₂))
      R₀).indicator (fun _ ↦ max M 0)) (fun _ ↦ ((Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const)).smul ((Integrable.continuous_fourier hg.1).comp
      ((splitEuclideanCLE n₁ n₂).symm.continuous.comp (continuous_const.prodMk
      continuous_id)))).aestronglyMeasurable) (fun ζ₁ ↦ Filter.Eventually.of_forall fun ζ₂ ↦ ?_)
      ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (C := max M 0)
        (isCompact_closedBall _ _).measure_lt_top.ne (by simp))) (Filter.Eventually.of_forall
      fun _ ↦ (Real.continuous_fourierChar.comp continuous_const).smul
        ((Integrable.continuous_fourier hg.1).comp ((splitEuclideanCLE n₁ n₂).symm.continuous.comp
          (continuous_id.prodMk continuous_const))))
    rw [Circle.norm_smul]; by_cases hζ₂ : ζ₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n₂)) R₀
    · simp only [Set.indicator_of_mem hζ₂]
      by_cases hm : (splitEuclideanCLE n₁ n₂).symm (ζ₁, ζ₂) ∈ Metric.closedBall 0 R₀
      · exact (hM _ hm).trans (le_max_left M 0)
      · simp [hg.2 _ fun hS ↦ hm (hR₀ hS)]
    · simp only [Set.indicator_of_notMem hζ₂]; rw [Metric.mem_closedBall, dist_zero_right,
        not_le] at hζ₂
      simp [hg.2 _ fun hS ↦ not_le.2 hζ₂ (nonneg_le_nonneg_of_sq_le_sq (by positivity) (by
        have hmem := Metric.mem_closedBall.1 (hR₀ hS); rw [dist_zero_right,
          ← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_splitEuclideanCLE_symm] at hmem
        nlinarith [sq_nonneg ‖ζ₁‖]))]
  have hfinv_G : 𝓕⁻ G = slice := by
    ext x₁; rw [Real.fourierInv_eq]
    simp_rw [show ∀ ζ₁ : EuclideanSpace ℝ (Fin n₁), 𝐞 ⟪ζ₁, x₁⟫ • G ζ₁ =
        ∫ ζ₂ : EuclideanSpace ℝ (Fin n₂), 𝐞 ⟪ζ₁, x₁⟫ • (𝐞 ⟪ζ₂, x₂⟫ •
          𝓕 g ((splitEuclideanCLE n₁ n₂).symm (ζ₁, ζ₂))) from fun ζ₁ ↦ by
      simp only [Circle.smul_def, smul_eq_mul]
      exact (integral_const_mul ((𝐞 ⟪ζ₁, x₁⟫ : Circle) : ℂ) _).symm]
    rw [← integral_prod (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        𝐞 ⟪p.1, x₁⟫ • (𝐞 ⟪p.2, x₂⟫ • 𝓕 g ((splitEuclideanCLE n₁ n₂).symm p)))
      (hFg_prod.norm.mono ((Real.continuous_fourierChar.comp
        (continuous_fst.inner continuous_const)).smul ((Real.continuous_fourierChar.comp
          (continuous_snd.inner continuous_const)).smul ((Integrable.continuous_fourier hg.1).comp
            (splitEuclideanCLE n₁ n₂).symm.continuous))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by simp [Circle.norm_smul]))]
    simp_rw [show ∀ p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂),
        𝐞 ⟪p.1, x₁⟫ • (𝐞 ⟪p.2, x₂⟫ • 𝓕 g ((splitEuclideanCLE n₁ n₂).symm p)) =
          𝐞 ⟪(splitEuclideanCLE n₁ n₂).symm p, (splitEuclideanCLE n₁ n₂).symm (x₁, x₂)⟫ •
            𝓕 g ((splitEuclideanCLE n₁ n₂).symm p) from fun p ↦ by
      rw [inner_splitEuclideanCLE_symm, Circle.smul_def, Circle.smul_def, Circle.smul_def,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.fourierChar_apply, Real.fourierChar_apply,
        Real.fourierChar_apply, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring]
    rw [hmp.integral_comp (splitEuclideanCLE n₁ n₂).symm.toHomeomorph.measurableEmbedding
      (fun ξ ↦ 𝐞 ⟪ξ, (splitEuclideanCLE n₁ n₂).symm (x₁, x₂)⟫ • 𝓕 g ξ), ← Real.fourierInv_eq]
  refine ⟨hint, fun ξ₁ hξ₁ ↦ ?_⟩
  rw [show 𝓕 slice ξ₁ = G ξ₁ from congrFun (hfinv_G ▸ hG_cont.fourier_fourierInv_eq hG_int (by
    rw [show 𝓕 G = fun y ↦ slice (-y) from funext fun y ↦ by
      rw [Real.fourier_eq, ← hfinv_G, Real.fourierInv_eq]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ζ₁ ↦ by simp only [inner_neg_right])]
    exact hint.comp_neg)) ξ₁]
  exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ξ₂ ↦ by
    simp [hg.2 _ fun hmem ↦ hξ₁ (by
      have h := hproj ((splitEuclideanCLE n₁ n₂).symm (ξ₁, ξ₂)) hmem
      rw [ContinuousLinearEquiv.apply_symm_apply] at h; exact h)])

/-- Slice Fubini–Minkowski transfer of `(ℓ^2, L^p)` decoupling (`2 ≤ p`) from `ℝ^{n₁}` to
`ℝ^{n₁ + n₂}` for bounded frequency supports projecting into `T i`. -/
theorem hasLpDecoupling_slice_of_bounded {ι : Type*} {n₁ n₂ : ℕ} (s : Finset ι)
    {S : ι → Set (EuclideanSpace ℝ (Fin (n₁ + n₂)))} {T : ι → Set (EuclideanSpace ℝ (Fin n₁))}
    (hS_bdd : ∀ i ∈ s, Bornology.IsBounded (S i))
    (hproj : ∀ i ∈ s, ∀ ξ ∈ S i, (splitEuclideanCLE n₁ n₂ ξ).1 ∈ T i)
    {p C : ℝ} (hp : 2 ≤ p) (_ : 0 ≤ C)
    (hdec : HasLpDecoupling s (fun i ↦ fourierSupportedIn (T i))
      2 (ENNReal.ofReal p) (ENNReal.ofReal C) volume) :
    HasLpDecoupling s (fun i ↦ fourierSupportedIn (S i))
      2 (ENNReal.ofReal p) (ENNReal.ofReal C) volume := by
  classical
  intro g hgLp hgS
  have hp_pos : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hmp : MeasurePreserving (splitEuclideanCLE n₁ n₂).symm (volume.prod volume) volume :=
    (measurePreserving_splitEuclideanCLE n₁ n₂).symm
      (splitEuclideanCLE n₁ n₂).toHomeomorph.toMeasurableEquiv
  let gtilde : ι → EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℂ := fun i ↦ 𝓕⁻ (𝓕 (g i))
  have hgt_ae : ∀ i ∈ s, g i =ᵐ[volume] gtilde i :=
    fun i hi ↦ ae_eq_fourierInv_fourier_of_bounded (hS_bdd i hi) (hgS i hi)
  have hgt_cont : ∀ i ∈ s, Continuous (gtilde i) := fun i hi ↦ Integrable.continuous_fourierInv
    (integrable_fourier_of_fourierSupportedIn_bounded (hS_bdd i hi) (hgS i hi))
  let slice : ι → EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₁) → ℂ :=
    fun i x₂ x₁ ↦ gtilde i ((splitEuclideanCLE n₁ n₂).symm (x₁, x₂))
  have hslice_rpow : ∀ i ∈ s, ∀ x₂, eLpNorm (slice i x₂) (ENNReal.ofReal p) volume ^ p =
      ∫⁻ x₁, ‖gtilde i ((splitEuclideanCLE n₁ n₂).symm (x₁, x₂))‖ₑ ^ p := fun i hi x₂ ↦ by
    have hcs : Continuous (slice i x₂) := (hgt_cont i hi).comp
      ((splitEuclideanCLE n₁ n₂).symm.continuous.comp (continuous_id.prodMk continuous_const))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      hcs.aestronglyMeasurable, htoReal, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
      ENNReal.rpow_one]
  have hslice_int : ∀ᵐ x₂ ∂(volume : Measure _), ∀ i ∈ s, Integrable (slice i x₂) volume :=
    (ae_ball_iff s.countable_toSet).2 fun i hi ↦ by
      have hm : Measurable (fun z : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
          ‖gtilde i ((splitEuclideanCLE n₁ n₂).symm z)‖ₑ) :=
        ((hgt_cont i hi).comp (splitEuclideanCLE n₁ n₂).symm.continuous).eNorm.measurable
      have hlt : ∫⁻ x₂, ∫⁻ x₁, ‖slice i x₂ x₁‖ₑ < ⊤ := by
        rw [← lintegral_prod_symm _ hm.aemeasurable, hmp.lintegral_comp_emb
          (splitEuclideanCLE n₁ n₂).symm.toHomeomorph.measurableEmbedding (fun x ↦ ‖gtilde i x‖ₑ)]
        exact ((hgS i hi).1.congr (hgt_ae i hi)).2
      filter_upwards [ae_lt_top hm.lintegral_prod_left' hlt.ne] with x₂ hx₂
      exact ⟨((hgt_cont i hi).comp ((splitEuclideanCLE n₁ n₂).symm.continuous.comp
        (continuous_id.prodMk continuous_const))).aestronglyMeasurable, hx₂⟩
  have hslice_memLp : ∀ᵐ x₂ ∂(volume : Measure _),
      ∀ i ∈ s, MemLp (slice i x₂) (ENNReal.ofReal p) volume :=
    (ae_ball_iff s.countable_toSet).2 fun i hi ↦ by
      have hm : Measurable (fun z : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
          ‖gtilde i ((splitEuclideanCLE n₁ n₂).symm z)‖ₑ ^ p) :=
        (((hgt_cont i hi).comp
          (splitEuclideanCLE n₁ n₂).symm.continuous).eNorm.measurable).pow_const p
      have hlt : ∫⁻ x₂, ∫⁻ x₁, ‖slice i x₂ x₁‖ₑ ^ p < ⊤ := by
        rw [← lintegral_prod_symm _ hm.aemeasurable, hmp.lintegral_comp_emb
          (splitEuclideanCLE n₁ n₂).symm.toHomeomorph.measurableEmbedding
          (fun x ↦ ‖gtilde i x‖ₑ ^ p)]
        have he := ((hgLp i hi).ae_eq (hgt_ae i hi)).eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
          (hgt_cont i hi).aestronglyMeasurable, htoReal] at he
        have hp' := ENNReal.rpow_lt_top_of_nonneg hp_pos.le he.ne
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hp'
      filter_upwards [ae_lt_top hm.lintegral_prod_left' hlt.ne] with x₂ hx₂
      rw [MemLp, ← ENNReal.rpow_one (eLpNorm (slice i x₂) (ENNReal.ofReal p) volume),
        ← mul_one_div_cancel hp_pos.ne', ENNReal.rpow_mul, hslice_rpow i hi x₂]
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_pos.2 hp_pos).le hx₂.ne
  let G : ι → EuclideanSpace ℝ (Fin n₂) → ℝ := fun i x₂ ↦
    if i ∈ s then ((eLpNorm (slice i x₂) (ENNReal.ofReal p) volume).toReal) ^ 2 else 0
  have hG_meas : ∀ i, Measurable (G i) := fun i ↦ by
    by_cases hi : i ∈ s
    · simp only [G, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      have hp_meas : Measurable fun x₂ ↦ eLpNorm (slice i x₂) (ENNReal.ofReal p) volume ^ p := by
        simp_rw [hslice_rpow i hi]; exact (((hgt_cont i hi).comp
          (splitEuclideanCLE n₁ n₂).symm.continuous).eNorm.measurable.pow_const
          p).lintegral_prod_left'
      exact (ENNReal.measurable_toReal.comp ((show (fun x₂ ↦ eLpNorm (slice i x₂)
        (ENNReal.ofReal p) volume) = fun x₂ ↦ (eLpNorm (slice i x₂) (ENNReal.ofReal p) volume ^
          p) ^ (1 / p) from funext fun _ ↦ by rw [← ENNReal.rpow_mul, mul_one_div_cancel
        hp_pos.ne', ENNReal.rpow_one]) ▸ hp_meas.pow_const (1 / p))).pow_const 2
    · simp only [G, ite_eq_right_iff.mpr fun h ↦ absurd h hi]; exact measurable_const
  have hG_eNorm : ∀ i ∈ s, ∀ᵐ x₂ ∂(volume : Measure _),
      ‖G i x₂‖ₑ = eLpNorm (slice i x₂) (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun i hi ↦ by
    filter_upwards [hslice_memLp] with x₂ hmem_x₂; dsimp only [G]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, Real.eNorm_eq_ofReal (sq_nonneg _),
      ENNReal.ofReal_pow
      ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hmem_x₂ i hi).eLpNorm_lt_top.ne,
        ENNReal.rpow_two]
  have hp2_ne0 : ENNReal.ofReal (p / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have htoReal2 : (ENNReal.ofReal (p / 2)).toReal = p / 2 := ENNReal.toReal_ofReal (by linarith)
  have hpow : eLpNorm (∑ i ∈ s, g i) (ENNReal.ofReal p) volume ^ p ≤
      ENNReal.ofReal C ^ p * ∫⁻ x₂, ‖(∑ i ∈ s, G i) x₂‖ₑ ^ (p / 2) := by
    rw [eLpNorm_congr_ae (by
        filter_upwards [(ae_ball_iff s.countable_toSet).2 hgt_ae] with x hx
        simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun i hi ↦ hx i hi :
        (∑ i ∈ s, g i) =ᵐ[volume] ∑ i ∈ s, gtilde i),
      lintegral_slice_rpow _ (Finset.sum_induction gtilde (fun f ↦ Continuous f)
        (fun _ _ ha hb ↦ ha.add hb) continuous_const fun i hi ↦ hgt_cont i hi) hp_pos,
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)]
    refine lintegral_mono_ae ?_
    filter_upwards [hslice_int, hslice_memLp, (ae_ball_iff s.countable_toSet).2 hG_eNorm] with
      x₂ hint_x₂ hmem_x₂ hGx₂
    have hbound := hdec (fun i ↦ slice i x₂) hmem_x₂ (fun i hi ↦
      slice_fourierSupportedIn (hS_bdd i hi) (hproj i hi) (hgS i hi) x₂ (hint_x₂ i hi))
    rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
      show (2 : ℝ≥0∞).toReal = 2 by simp] at hbound
    have hnn : ∀ i ∈ s, 0 ≤ G i x₂ := fun i hi ↦ by
      dsimp only [G]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]; positivity
    rw [show (fun x₁ ↦ (∑ i ∈ s, gtilde i) ((splitEuclideanCLE n₁ n₂).symm (x₁, x₂))) =
        ∑ i ∈ s, slice i x₂ by ext x₁; simp [slice], Finset.sum_apply,
      Real.eNorm_eq_ofReal (Finset.sum_nonneg hnn), ENNReal.ofReal_sum_of_nonneg hnn]
    exact ((ENNReal.rpow_le_rpow hbound hp_pos.le).trans_eq (by rw [ENNReal.mul_rpow_of_nonneg
      _ _ hp_pos.le, ← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * p = p / 2 by ring])).trans_eq (by
      congr 2; exact Finset.sum_congr rfl fun i hi ↦ (hGx₂ i hi).symm.trans
        (Real.eNorm_eq_ofReal (hnn i hi)))
  have hroot := ENNReal.rpow_le_rpow hpow (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg
    _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne',
      ENNReal.rpow_one] at hroot
  have htri := eLpNorm_sum_le (s := s) (f := G) (μ := volume) (p := ENNReal.ofReal (p / 2))
    (ENNReal.one_le_ofReal.mpr (by linarith))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp2_ne0 ENNReal.ofReal_ne_top
    (Finset.aestronglyMeasurable_sum s fun i _ ↦ (hG_meas i).aestronglyMeasurable),
      htoReal2] at htri
  refine hroot.trans (mul_le_mul_right (by
    calc (∫⁻ x₂, ‖(∑ i ∈ s, G i) x₂‖ₑ ^ (p / 2)) ^ (1 / p)
        = ((∫⁻ x₂, ‖(∑ i ∈ s, G i) x₂‖ₑ ^ (p / 2)) ^ (1 / (p / 2))) ^ (1 / (2 : ℝ)) := by
          rw [← ENNReal.rpow_mul, show (1 / (p / 2)) * (1 / (2 : ℝ)) =
            1 / p by field_simp [hp_pos.ne']]
      _ ≤ (∑ i ∈ s, eLpNorm (G i) (ENNReal.ofReal (p / 2)) volume) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow htri (by norm_num)
      _ = finsetLpMixedNorm s 2 (ENNReal.ofReal p) g volume := by
          rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
            show (2 : ℝ≥0∞).toReal = 2 by simp]
          refine congr_arg (· ^ (1 / (2 : ℝ))) (Finset.sum_congr rfl fun i hi ↦ ?_)
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp2_ne0 ENNReal.ofReal_ne_top
              (hG_meas i).aestronglyMeasurable, htoReal2, lintegral_congr_ae (by
              filter_upwards [hG_eNorm i hi] with x₂ hx₂
              rw [hx₂, ← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring] : (fun x₂ ↦
              ‖G i x₂‖ₑ ^ (p / 2)) =ᵐ[volume] fun x₂ ↦ eLpNorm (slice i x₂) (ENNReal.ofReal p)
                volume ^ p), ← lintegral_slice_rpow (gtilde i) (hgt_cont i hi) hp_pos,
            eLpNorm_congr_ae (hgt_ae i hi), ← ENNReal.rpow_mul,
            show p * (1 / (p / 2)) = 2 by field_simp [hp_pos.ne']]) (ENNReal.ofReal C))

private noncomputable def coneSlabParaboloidCLE (d : ℕ) (v₀ : ℝ) (hv₀ : 0 < v₀) :
    EuclideanSpace ℝ (Fin (d + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ζ ↦ nullConeVec d ((1 / 16 : ℝ) • nullConeU d ζ)
        ((v₀ / 128) * nullConeW d ζ) (nullConeV d ζ),
      invFun := fun η ↦ nullConeVec d ((16 : ℝ) • nullConeU d η)
        (nullConeW d η) ((128 / v₀) * nullConeV d η),
      map_add' := fun x y ↦ by
        ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i ↦ ?_)) k <;>
          simp [nullConeVec, nullConeU_apply, nullConeV_apply, nullConeW_apply] <;> ring,
      map_smul' := fun c x ↦ by
        ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i ↦ ?_)) k <;>
          simp [nullConeVec, nullConeU_apply, nullConeV_apply, nullConeW_apply] <;> ring,
      left_inv := fun ζ ↦ by
        ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i ↦ ?_)) k <;>
          simp [nullConeVec, nullConeU_apply, nullConeV_apply, nullConeW_apply]
        field_simp [hv₀.ne'],
      right_inv := fun η ↦ by
        ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i ↦ ?_)) k <;>
          simp [nullConeVec, nullConeU_apply, nullConeV_apply, nullConeW_apply]
        field_simp [hv₀.ne'] }

private lemma coneSlabParaboloidCLE_split_castSucc (d : ℕ) (v₀ : ℝ) (hv₀ : 0 < v₀)
    (ζ : EuclideanSpace ℝ (Fin (d + 2))) (i : Fin d) :
    (splitEuclideanCLE (d + 1) 1 (coneSlabParaboloidCLE d v₀ hv₀ ζ)).1 (Fin.castSucc i) =
      (1 / 16 : ℝ) * nullConeU d ζ i := by
  rw [splitEuclideanCLE_apply_fst (n₁ := d + 1) (n₂ := 1)]
  change (nullConeU d (coneSlabParaboloidCLE d v₀ hv₀ ζ)) i = _; simp [coneSlabParaboloidCLE]

private lemma coneSlabParaboloidCLE_split_last (d : ℕ) (v₀ : ℝ) (hv₀ : 0 < v₀)
    (ζ : EuclideanSpace ℝ (Fin (d + 2))) :
    (splitEuclideanCLE (d + 1) 1 (coneSlabParaboloidCLE d v₀ hv₀ ζ)).1 (Fin.last d) =
      (v₀ / 128) * nullConeW d ζ := by
  rw [splitEuclideanCLE_apply_fst (n₁ := d + 1) (n₂ := 1)]
  change nullConeV d (coneSlabParaboloidCLE d v₀ hv₀ ζ) = _; simp [coneSlabParaboloidCLE]

private lemma cone_slab_paraboloid_support {d K : ℕ} (_ : 1 ≤ d) (hK : 100 ≤ K) {A v₀ : ℝ}
    (_ : 1 ≤ A) (hv₀ : v₀ ∈ Set.Icc (1 / 8 : ℝ) 5) (a tile : Fin d → Fin K)
    (htile : ∀ i : Fin d, ((tile i : ℕ) : ℝ) / (K : ℝ) ≤
        (v₀ / 16) * coneGridCenter d K a i + 1 / 2 ∧
      (v₀ / 16) * coneGridCenter d K a i + 1 / 2 < (((tile i : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ))
    {ζ : EuclideanSpace ℝ (Fin (d + 2))}
    (hζ_cone : ζ ∈ nullConeSectorNbhd d (coneGridCenter d K a) (3 / (K : ℝ)) (((K : ℝ)⁻¹) ^ 2) A)
    (hζ_slab : |nullConeV d ζ - v₀| ≤ ((K : ℝ)⁻¹) ^ 2) :
    paraboloidFreqMap (fun _ ↦ -(1 / 2 : ℝ)) 1
        (splitEuclideanCLE (d + 1) 1 (coneSlabParaboloidCLE d v₀ (by linarith [hv₀.1]) ζ)).1 ∈
      paraboloidCapTol d K 1 (A + (d : ℝ)) tile := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  rw [mem_nullConeSectorNbhd_iff] at hζ_cone; rcases hζ_cone with ⟨⟨hv_lo, hv_hi⟩, hslope, hvert⟩
  have hv_pos : 0 < nullConeV d ζ := by linarith
  have hu_le : ∀ i : Fin d, |nullConeU d ζ i| ≤ 8 := fun i ↦ by
    have hs := abs_coneGridCenter_le_one (by omega) a i
    have htri := abs_add_le (nullConeU d ζ i / nullConeV d ζ - coneGridCenter d K a i)
      (coneGridCenter d K a i); simp only [sub_add_cancel] at htri
    have h3K : 3 / (K : ℝ) ≤ 1 := (div_le_one hKpos).mpr (by exact_mod_cast (by omega : 3 ≤ K))
    rw [show |nullConeU d ζ i| = |nullConeU d ζ i / nullConeV d ζ| * nullConeV d ζ by
      rw [abs_div, abs_of_pos hv_pos, div_mul_cancel₀ _ hv_pos.ne']] at *; nlinarith [hslope i]
  rw [mem_paraboloidCapTol_iff]; refine ⟨fun i ↦ ?_, ?_⟩
  · rw [paraboloidFreqMap_castSucc, coneSlabParaboloidCLE_split_castSucc]
    have hinv_le : ((K : ℝ)⁻¹) ^ 2 ≤ 1 / (K : ℝ) := by
      rw [one_div, sq]; nlinarith [inv_nonneg.2 hKpos.le,
        inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ K) : (1 : ℝ) ≤ (K : ℝ))]
    have hclose : |(1 / 16 : ℝ) * nullConeU d ζ i + 1 / 2 -
        ((v₀ / 16) * coneGridCenter d K a i + 1 / 2)| ≤ 1 / (K : ℝ) := by
      rw [show (1 / 16 : ℝ) * nullConeU d ζ i + 1 / 2 - ((v₀ / 16) * coneGridCenter d K a i + 1 / 2)
          = (nullConeV d ζ * (nullConeU d ζ i / nullConeV d ζ - coneGridCenter d K a i) +
            (nullConeV d ζ - v₀) * coneGridCenter d K a i) / 16 by field_simp [hv_pos.ne']; ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      have htri := abs_add_le (nullConeV d ζ * (nullConeU d ζ i / nullConeV d ζ -
        coneGridCenter d K a i)) ((nullConeV d ζ - v₀) * coneGridCenter d K a i)
      rw [abs_mul, abs_mul, abs_of_pos hv_pos] at htri
      have hb1 : nullConeV d ζ * |nullConeU d ζ i / nullConeV d ζ - coneGridCenter d K a i| ≤
          12 / (K : ℝ) := by
        have hm := mul_le_mul hv_hi (hslope i) (abs_nonneg _) (by norm_num)
        linarith [show 4 * (3 / (K : ℝ)) = 12 / (K : ℝ) by ring]
      have hb2 : |nullConeV d ζ - v₀| * |coneGridCenter d K a i| ≤ 1 / (K : ℝ) :=
        (mul_le_mul hζ_slab (abs_coneGridCenter_le_one (by omega) a i)
          (abs_nonneg _) (by positivity)).trans (by linarith)
      have h13 : (12 : ℝ) / (K : ℝ) + 1 / (K : ℝ) ≤ 16 / (K : ℝ) := by
        rw [show (12 : ℝ) / (K : ℝ) + 1 / (K : ℝ) = 13 / (K : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hKpos.le
      have hnum : |nullConeV d ζ * (nullConeU d ζ i / nullConeV d ζ - coneGridCenter d K a i) +
          (nullConeV d ζ - v₀) * coneGridCenter d K a i| ≤ 16 / (K : ℝ) := by linarith
      linarith [div_le_div_of_nonneg_right hnum (by norm_num : (0 : ℝ) ≤ 16),
        show (16 / (K : ℝ)) / 16 = 1 / (K : ℝ) by ring]
    have hsub := abs_le.1 hclose; have ht1 := (htile i).1; have ht2 := (htile i).2
    rw [show (1 : ℝ)⁻¹ * ((1 / 16 : ℝ) * nullConeU d ζ i - -(1 / 2 : ℝ)) =
        (1 / 16 : ℝ) * nullConeU d ζ i + 1 / 2 by ring]; exact ⟨by linarith, by linarith⟩
  · rw [paraboloidFreqMap_height, one_pow, inv_one, one_mul, coneSlabParaboloidCLE_split_last]
    simp_rw [coneSlabParaboloidCLE_split_castSucc]
    rw [show ∑ i : Fin d, ((1 / 16 : ℝ) * nullConeU d ζ i) ^ 2 = ‖nullConeU d ζ‖ ^ 2 / 256 from by
        rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs, mul_pow,
          ← Finset.mul_sum]; ring,
      show (v₀ / 128) * nullConeW d ζ - ‖nullConeU d ζ‖ ^ 2 / 256 = (v₀ / 128) *
        (nullConeW d ζ - ‖nullConeU d ζ‖ ^ 2 / (2 * nullConeV d ζ)) +
          ‖nullConeU d ζ‖ ^ 2 * (v₀ - nullConeV d ζ) / (256 * nullConeV d ζ) by
        field_simp [hv_pos.ne']; ring]
    have ht1 : |(v₀ / 128) * (nullConeW d ζ - ‖nullConeU d ζ‖ ^ 2 / (2 * nullConeV d ζ))| ≤
        A * ((K : ℝ)⁻¹) ^ 2 := by
      rw [abs_mul, abs_of_pos (div_pos (by linarith [hv₀.1]) (by norm_num))]
      exact (mul_le_mul (by linarith [hv₀.2] : v₀ / 128 ≤ 1) hvert (abs_nonneg _)
        zero_le_one).trans (by rw [one_mul])
    have hu_sq : ‖nullConeU d ζ‖ ^ 2 ≤ (d : ℝ) * 64 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact (Finset.sum_le_sum (g := fun _ : Fin d ↦ (8 : ℝ) ^ 2) fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_abs, ← sq_abs (nullConeU d ζ i)]
        exact sq_le_sq' (by linarith [abs_nonneg (nullConeU d ζ i)]) (hu_le i)).trans_eq
        (by simp; norm_num)
    have ht2 : |‖nullConeU d ζ‖ ^ 2 * (v₀ - nullConeV d ζ) / (256 * nullConeV d ζ)| ≤
        (d : ℝ) * ((K : ℝ)⁻¹) ^ 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (by positivity : 0 < 256 * nullConeV d ζ), abs_sub_comm]
      exact (div_le_div₀ (by positivity) (mul_le_mul hu_sq hζ_slab (abs_nonneg _) (by positivity))
        (by norm_num : (0 : ℝ) < 64) (by linarith)).trans_eq (by ring)
    linarith [abs_add_le ((v₀ / 128) * (nullConeW d ζ - ‖nullConeU d ζ‖ ^ 2 / (2 * nullConeV d ζ)))
      (‖nullConeU d ζ‖ ^ 2 * (v₀ - nullConeV d ζ) / (256 * nullConeV d ζ)), ht1, ht2,
      add_mul A (d : ℝ) (((K : ℝ)⁻¹) ^ 2)]

private lemma card_univ_rpow_two (d N : ℕ) (hN : 0 < N) :
    ((Finset.univ : Finset (Fin d → Fin N)).card : ℝ≥0∞) ^ (1 - 1 / (2 : ℝ≥0∞).toReal) =
      ENNReal.ofReal ((N : ℝ) ^ ((d : ℝ) / 2)) := by
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    show (2 : ℝ≥0∞).toReal = 2 by simp]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    mul_one_div, ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (Nat.cast_pos.2 hN)]

/-- **Single-step narrow-`v`-slab decoupling (`100 ≤ K`)**: Bourgain–Demeter paraboloid decoupling
implies `(ℓ^2, L^p)` decoupling for `K^d` sectors on any narrow `v`-slab `|v - v₀| ≤ K⁻²`
(`v₀ ∈ [1/8, 5]`) for all `1 ≤ d`, `2 ≤ p ≤ 2(d + 2)/d`, `ε > 0`, and `A ≥ 1`. -/
theorem hasLpDecoupling_nullConeSlab_of_paraboloid {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp₂ : 2 ≤ p) (hpp : p ≤ lightConeCriticalExp d) {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    ∃ C_step : ℝ, 0 < C_step ∧ ∀ (K : ℕ), 100 ≤ K →
      ∀ v₀ ∈ Set.Icc (1 / 8 : ℝ) 5,
      HasLpDecoupling Finset.univ
        (fun a : Fin d → Fin K ↦ fourierSupportedIn
          (nullConeSectorNbhd d (coneGridCenter d K a) (3 / (K : ℝ)) (((K : ℝ)⁻¹) ^ 2) A ∩
            {ζ | |nullConeV d ζ - v₀| ≤ ((K : ℝ)⁻¹) ^ 2}))
        2 (ENNReal.ofReal p) (ENNReal.ofReal (C_step * (K : ℝ) ^ ε)) volume := by
  obtain ⟨C_dec, hC_dec⟩ := bourgainDemeter_paraboloid_decoupling_real hd hp₂
    (by simpa [lightConeCriticalExp, Nat.cast_add] using hpp) (half_pos hε)
  let L_tol : ℕ := Nat.ceil (2 * (1 : ℝ) + 2) + Nat.ceil (Real.sqrt (A + (d : ℝ))) + 2
  let C_tol : ℝ := (L_tol : ℝ) ^ ((d : ℝ) / 2) * max (C_dec : ℝ) 1
  refine ⟨(65 : ℝ) ^ ((d : ℝ) / 2) * C_tol, by positivity, fun K hK v₀ hv₀ ↦ ?_⟩
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK1
  have htol' : HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin K ↦ fourierSupportedIn (paraboloidCapTol d K 1 (A + (d : ℝ)) k))
      2 (ENNReal.ofReal p) (ENNReal.ofReal (C_tol * (K : ℝ) ^ ε)) volume := by
    refine (hasLpDecoupling_paraboloidCapTol hK1 (a := 1) (b := A + (d : ℝ)) zero_le_one
      (by linarith [show (1 : ℝ) ≤ (d : ℝ) from by exact_mod_cast hd])
      (ENNReal.one_le_ofReal.mpr (by linarith)) (hC_dec K hK1)).mono_const ?_
    rw [show (K : ℝ) ^ (2 * (ε / 2)) = (K : ℝ) ^ ε by congr 1; ring,
      show (L_tol : ℝ≥0∞) ^ ((d : ℝ) / 2) = ENNReal.ofReal ((L_tol : ℝ) ^ ((d : ℝ) / 2)) from by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (by positivity)],
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact mul_le_mul_right (mul_le_mul_left (by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)) _) _
  have hbnd : ∀ a i, (v₀ / 16) * coneGridCenter d K a i + 1 / 2 ∈ Set.Ico (0 : ℝ) 1 := fun a i ↦ by
    have hs := abs_le.1 (abs_coneGridCenter_le_one hK1 a i)
    exact ⟨by nlinarith [hv₀.1, hv₀.2, hs.1, hs.2], by nlinarith [hv₀.1, hv₀.2, hs.1, hs.2]⟩
  let tileOf : (Fin d → Fin K) → (Fin d → Fin K) := fun a i ↦
    ⟨Nat.floor ((K : ℝ) * ((v₀ / 16) * coneGridCenter d K a i + 1 / 2)),
      (Nat.floor_lt (mul_nonneg hKpos.le (hbnd a i).1)).mpr
        ((mul_lt_iff_lt_one_right hKpos).mpr (hbnd a i).2)⟩
  have htile : ∀ a i, ((tileOf a i : ℕ) : ℝ) / (K : ℝ) ≤
      (v₀ / 16) * coneGridCenter d K a i + 1 / 2 ∧
      (v₀ / 16) * coneGridCenter d K a i + 1 / 2 < (((tileOf a i : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ) :=
    fun a i ↦ ⟨(div_le_iff₀ hKpos).mpr (by
        rw [mul_comm]; exact Nat.floor_le (mul_nonneg hKpos.le (hbnd a i).1)),
      (lt_div_iff₀ hKpos).mpr (by rw [mul_comm]; push_cast; exact Nat.lt_floor_add_one _)⟩
  let Sclass : (Fin d → Fin 65) → Finset (Fin d → Fin K) :=
    fun r ↦ Finset.univ.filter fun a ↦ (fun i ↦ ⟨(a i).1 % 65, Nat.mod_lt _ (by omega)⟩) = r
  let L := coneSlabParaboloidCLE d v₀ (by linarith [hv₀.1])
  let S_cone : (Fin d → Fin K) → Set (EuclideanSpace ℝ (Fin (d + 2))) := fun a ↦
    nullConeSectorNbhd d (coneGridCenter d K a) (3 / (K : ℝ)) (((K : ℝ)⁻¹) ^ 2) A ∩
      {ζ | |nullConeV d ζ - v₀| ≤ ((K : ℝ)⁻¹) ^ 2}
  have hclass : ∀ r : Fin d → Fin 65, HasLpDecoupling (Sclass r)
      (fun a ↦ fourierSupportedIn (S_cone a)) 2 (ENNReal.ofReal p)
      (ENNReal.ofReal (C_tol * (K : ℝ) ^ ε)) volume := fun r ↦ by
    have hinj : Set.InjOn tileOf (Sclass r) := fun a₁ ha₁ a₂ ha₂ heq ↦ by
      have hr₁ := (Finset.mem_filter.1 ha₁).2; have hr₂ := (Finset.mem_filter.1 ha₂).2
      ext i; have h1 := htile a₁ i; have h2 := htile a₂ i; rw [congrFun heq i] at h1
      have hdiff : |(v₀ / 16) * (coneGridCenter d K a₁ i - coneGridCenter d K a₂ i)| ≤
          1 / (K : ℝ) := by
        rw [abs_le, show (v₀ / 16) * (coneGridCenter d K a₁ i - coneGridCenter d K a₂ i) =
            ((v₀ / 16) * coneGridCenter d K a₁ i + 1 / 2) -
              ((v₀ / 16) * coneGridCenter d K a₂ i + 1 / 2) by ring]
        exact ⟨by linarith [show ((tileOf a₂ i : ℕ) : ℝ) / (K : ℝ) - (((tileOf a₂ i : ℕ) + 1 : ℕ) :
            ℝ) / (K : ℝ) = -(1 / (K : ℝ)) by push_cast; ring],
          by linarith [show (((tileOf a₂ i : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ) - ((tileOf a₂ i : ℕ) : ℝ) /
            (K : ℝ) = 1 / (K : ℝ) by push_cast; ring]⟩
      rw [show coneGridCenter d K a₁ i - coneGridCenter d K a₂ i =
          2 * (((a₁ i : ℕ) : ℝ) - ((a₂ i : ℕ) : ℝ)) / (K : ℝ) by simp [coneGridCenter_def]; ring,
        abs_mul, abs_of_pos (div_pos (by linarith [hv₀.1]) (by norm_num)), abs_div, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hKpos] at hdiff
      have hm := mul_le_mul_of_nonneg_right hdiff hKpos.le; field_simp [hKpos.ne'] at hm
      have hdr := abs_le.1 (by nlinarith [hv₀.1] : |((a₁ i : ℕ) : ℝ) - ((a₂ i : ℕ) : ℝ)| ≤ 64)
      have hz1 : ((a₁ i : ℕ) : ℤ) - ((a₂ i : ℕ) : ℤ) ≤ 64 := by exact_mod_cast hdr.2
      have hz2 : -64 ≤ ((a₁ i : ℕ) : ℤ) - ((a₂ i : ℕ) : ℤ) := by exact_mod_cast hdr.1
      have hm1 : (a₁ i).1 % 65 = (r i).1 := congrArg Fin.val (congrFun hr₁ i)
      have hm2 : (a₂ i).1 % 65 = (r i).1 := congrArg Fin.val (congrFun hr₂ i); omega
    exact hasLpDecoupling_of_freqCLE L id (fun _ _ _ _ h ↦ h) (fun _ ha ↦ ha)
      (T := fun a ↦ L '' S_cone a) (fun _ _ ζ hζ ↦ ⟨ζ, hζ, rfl⟩) two_ne_zero
      (hasLpDecoupling_slice_of_bounded (n₁ := d + 1) (n₂ := 1) (Sclass r)
        (S := fun a ↦ L '' S_cone a) (T := fun a ↦ {ξ' | paraboloidFreqMap (fun _ ↦ -(1 / 2 : ℝ))
          1 ξ' ∈ paraboloidCapTol d K 1 (A + (d : ℝ)) (tileOf a)})
        (fun a _ ↦ L.toContinuousLinearMap.lipschitzWith.isBounded_image
          ((isBounded_nullConeSectorNbhd d _ _ _ _).subset Set.inter_subset_left))
        (by rintro a _ η ⟨ζ, hζ, rfl⟩
            exact cone_slab_paraboloid_support hd hK hA hv₀ a (tileOf a) (htile a) hζ.1 hζ.2)
        hp₂ (C := C_tol * (K : ℝ) ^ ε) (by positivity)
        (hasLpDecoupling_of_paraboloidFreqMap (fun _ ↦ -(1 / 2 : ℝ)) one_ne_zero tileOf hinj
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ hξ' ↦ hξ') two_ne_zero htol'))
  intro g hgLp hgS
  let mod65 : (Fin d → Fin K) → (Fin d → Fin 65) :=
    fun a i ↦ ⟨(a i).1 % 65, Nat.mod_lt _ (by omega)⟩
  let F : (Fin d → Fin 65) → EuclideanSpace ℝ (Fin (d + 2)) → ℂ := fun r ↦ ∑ a ∈ Sclass r, g a
  have htr := eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm
    (s := (Finset.univ : Finset (Fin d → Fin 65))) (p := ENNReal.ofReal p)
    (ENNReal.one_le_ofReal.mpr (by linarith)) one_le_two ENNReal.ofNat_ne_top F volume
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := mod65)
    (fun _ _ ↦ Finset.mem_univ _) g, card_univ_rpow_two d 65 (by omega)] at htr
  refine htr.trans ((mul_le_mul_right (by
    rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
      finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
      show (2 : ℝ≥0∞).toReal = 2 by simp, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.univ) (g := mod65) (fun _ _ ↦ Finset.mem_univ _)
        (fun a ↦ eLpNorm (g a) (ENNReal.ofReal p) volume ^ (2 : ℝ))]
    calc (∑ r, eLpNorm (F r) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (∑ r, (ENNReal.ofReal (C_tol * (K : ℝ) ^ ε) * finsetLpMixedNorm (Sclass r) 2
            (ENNReal.ofReal p) g volume) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow (Finset.sum_le_sum fun r _ ↦ ENNReal.rpow_le_rpow (hclass r g
            (fun a _ ↦ hgLp a (Finset.mem_univ a)) (fun a _ ↦ hgS a (Finset.mem_univ a)))
            (by norm_num)) (by norm_num)
      _ = ENNReal.ofReal (C_tol * (K : ℝ) ^ ε) * (∑ r, ∑ a ∈ Sclass r,
            eLpNorm (g a) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          rw [show (∑ r, (ENNReal.ofReal (C_tol * (K : ℝ) ^ ε) * finsetLpMixedNorm (Sclass r) 2
              (ENNReal.ofReal p) g volume) ^ (2 : ℝ)) = ∑ r, ENNReal.ofReal (C_tol * (K : ℝ) ^ ε)
              ^ (2 : ℝ) * ∑ a ∈ Sclass r, eLpNorm (g a) (ENNReal.ofReal p) volume ^ (2 : ℝ) from
            Finset.sum_congr rfl fun r _ ↦ by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
              show (2 : ℝ≥0∞).toReal = 2 by simp, ← ENNReal.rpow_mul,
              one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one],
            ← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            mul_one_div_cancel (two_ne_zero' ℝ), ENNReal.rpow_one] :
    finsetLpMixedNorm Finset.univ 2 (ENNReal.ofReal p) F volume ≤
      ENNReal.ofReal (C_tol * (K : ℝ) ^ ε) *
        finsetLpMixedNorm Finset.univ 2 (ENNReal.ofReal p) g volume) _).trans_eq
    (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; dsimp [C_tol]; congr 1; ring_nf))

/-- **Single-step narrow-`v`-slab decoupling (`1 ≤ K`)**: extension of
`hasLpDecoupling_nullConeSlab_of_paraboloid` to all `1 ≤ K` via Cauchy–Schwarz for `K < 100`. -/
theorem hasLpDecoupling_nullConeSlab {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp₂ : 2 ≤ p)
    (hpp : p ≤ lightConeCriticalExp d) {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    ∃ C_step : ℝ, 0 < C_step ∧ ∀ (K : ℕ), 1 ≤ K → ∀ v₀ ∈ Set.Icc (1 / 8 : ℝ) 5,
      HasLpDecoupling Finset.univ (fun a : Fin d → Fin K ↦ fourierSupportedIn
        (nullConeSectorNbhd d (coneGridCenter d K a) (3 / (K : ℝ)) (((K : ℝ)⁻¹) ^ 2) A ∩
          {ζ | |nullConeV d ζ - v₀| ≤ ((K : ℝ)⁻¹) ^ 2}))
        2 (ENNReal.ofReal p) (ENNReal.ofReal (C_step * (K : ℝ) ^ ε)) volume := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hasLpDecoupling_nullConeSlab_of_paraboloid hd hp₂ hpp hε hA
  refine ⟨max C₀ ((100 : ℝ) ^ ((d : ℝ) / 2)), lt_of_lt_of_le hC₀_pos (le_max_left _ _),
    fun K hK v₀ hv₀ ↦ ?_⟩
  by_cases h100 : 100 ≤ K
  · exact (hC₀ K h100 v₀ hv₀).mono_const (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · intro g _ _
    refine (eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm
      (s := (Finset.univ : Finset (Fin d → Fin K))) (p := ENNReal.ofReal p)
      (ENNReal.one_le_ofReal.mpr (by linarith)) one_le_two ENNReal.ofNat_ne_top g volume).trans ?_
    rw [card_univ_rpow_two d K hK]; refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h1 := Real.rpow_le_rpow (Nat.cast_pos.2 hK).le
      (by exact_mod_cast (by omega : K ≤ 100) : (K : ℝ) ≤ 100) (by positivity : 0 ≤ (d : ℝ) / 2)
    have h2 : (1 : ℝ) ≤ (K : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hK) hε.le
    nlinarith [le_max_right C₀ ((100 : ℝ) ^ ((d : ℝ) / 2)),
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 100) ((d : ℝ) / 2)]

end SingleStepSlabDecoupling

end PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore
