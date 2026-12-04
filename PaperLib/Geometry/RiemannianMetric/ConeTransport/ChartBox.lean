module

public import PaperLib.Geometry.RiemannianMetric.ConeTransport.BiLipAction
public import PaperLib.Geometry.RiemannianMetric.ConeTransport.DiffeoToolkit

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Positive-Determinant Local Linearization, Coordinate Boxes, and Multi-Box Matching

Reusable Layer 3 differential-topology and Riemannian-chart box infrastructure supporting smooth
realization on manifolds with or without boundary:

1. **`GL⁺(E)` local linearization germs (`RealizableGerm`, `realizableGerm_of_det_pos`)**:
   every orientation-preserving linear automorphism `L : E ≃L[ℝ] E` (`0 < L.toLinearMap.det`) is
   realizable as the local germ around any point `c₀ : E` of an orientation-preserving `C^n`
   diffeomorphism supported in an arbitrary ball `ball c₀ R`, proved by factoring through
   `SL(d, ℝ)` via `SpecialLinearGroup.diagonal_transvection_induction'`, $N$-th roots of
   transvections and positive scalings, and planar rotations.
2. **Coordinate box contraction diffeomorphisms (`exists_diffeomorph_real_scale_compact`,
   `coordBox`, `closedCoordBox`, `exists_diffeomorph_box_contract`)**:
   1D and $d$-dimensional smooth diffeomorphisms compactly supported in open coordinate boxes that
   contract prescribed inner boxes linearly onto uniform cubes.

## Main declarations

- `Diffeomorph.RealizableGerm`, `Diffeomorph.realizableGerm_of_det_pos`
- `Diffeomorph.exists_diffeomorph_real_scale_compact`
- `MeasureTheory.coordBox`, `MeasureTheory.closedCoordBox`
- `Diffeomorph.exists_diffeomorph_box_contract`
-/

@[expose] public section

open Bundle Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold Matrix NNReal

noncomputable section

/-! ### 1. Positive-Determinant Local Linearization Germs (`GL⁺(E)`) -/

namespace Diffeomorph

section PositiveDetGerms

/-- `L : E ≃L[ℝ] E` is a realizable `C^n` diffeomorphism germ if near every `c₀ : E`, inside
any ball `ball c₀ R`, there is an orientation-preserving `C^n` diffeomorphism supported in
`ball c₀ R` that equals `c₀ + L (x - c₀)` on a smaller ball `ball c₀ r`. -/
def RealizableGerm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ∞) (L : E ≃L[ℝ] E) : Prop :=
  ∀ (c₀ : E) {R : ℝ}, 0 < R →
    ∃ (r : ℝ) (Φ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E), 0 < r ∧
      (∀ x ∈ ball c₀ r, Φ x = c₀ + L (x - c₀)) ∧ (∀ x ∉ ball c₀ R, Φ x = x) ∧
      ∀ {κ : Type} [Fintype κ] (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) E κ),
        Φ.IsOrientationPreserving o o

private theorem realizableGerm_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ∞} : RealizableGerm E n 1 := fun c₀ R hR ↦
  ⟨R, Diffeomorph.refl 𝓘(ℝ, E) E n, hR, fun x _ ↦ by change x = c₀ + (x - c₀); abel,
    fun _ _ ↦ rfl, fun o ↦ IsOrientationPreserving.refl o⟩

private theorem realizableGerm_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ∞} {L₁ L₂ : E ≃L[ℝ] E}
    (h₁ : RealizableGerm E n L₁) (h₂ : RealizableGerm E n L₂) :
    RealizableGerm E n (L₁ * L₂) := by
  intro c₀ R hR
  obtain ⟨r₁, Φ₁, hr₁, h₁_in, h₁_out, ho₁⟩ := h₁ c₀ hR
  obtain ⟨r₂, Φ₂, hr₂, h₂_in, h₂_out, ho₂⟩ := h₂ c₀ hR
  let M : ℝ := ‖L₂.toContinuousLinearMap‖ + 1; have hM : 0 < M := by positivity
  refine ⟨min r₂ (r₁ / M), Φ₂.trans Φ₁, lt_min hr₂ (div_pos hr₁ hM),
    fun x hx ↦ ?_, fun x hx ↦ by change Φ₁ (Φ₂ x) = x; rw [h₂_out x hx, h₁_out x hx],
    fun o ↦ (ho₂ o).trans (ho₁ o)⟩
  have hΦ₂x := h₂_in x <| mem_ball_iff_norm.mpr <|
    (mem_ball_iff_norm.mp hx).trans_le (min_le_left _ _)
  have hmem₁ : Φ₂ x ∈ ball c₀ r₁ := by
    rw [hΦ₂x, mem_ball_iff_norm, add_sub_cancel_left]
    have hxM : ‖x - c₀‖ < r₁ / M := (mem_ball_iff_norm.mp hx).trans_le (min_le_right _ _)
    calc ‖L₂ (x - c₀)‖ ≤ ‖L₂.toContinuousLinearMap‖ * ‖x - c₀‖ :=
        L₂.toContinuousLinearMap.le_opNorm _
      _ ≤ M * ‖x - c₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < M * (r₁ / M) := mul_lt_mul_of_pos_left hxM hM
      _ = r₁ := mul_div_cancel₀ r₁ hM.ne'
  change Φ₁ (Φ₂ x) = c₀ + (L₁ * L₂) (x - c₀)
  rw [h₁_in (Φ₂ x) hmem₁, hΦ₂x, add_sub_cancel_left]; rfl

private theorem realizableGerm_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ∞} {L : E ≃L[ℝ] E}
    (hL : RealizableGerm E n L) (k : ℕ) :
    RealizableGerm E n (L ^ k) := by
  induction k with
  | zero => simpa using realizableGerm_one
  | succ k ih => rw [pow_succ']; exact realizableGerm_mul hL ih

private theorem exists_linearGerm_near_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ∞} (hn : 1 ≤ n) :
    ∃ δ > 0, ∀ (T : E ≃L[ℝ] E),
      ‖T.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ < δ →
      RealizableGerm E n T := by
  let ρ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by positivity, by norm_num⟩
  obtain ⟨Lρ, hLρ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ρ.hasCompactSupport
    (ρ.contDiff (n := 1)) one_ne_zero
  let δ : ℝ := 1 / (2 * ((Lρ : ℝ) + 1))
  refine ⟨δ, by positivity, fun T hT c₀ R hR ↦ ?_⟩
  let A : E →L[ℝ] E := T.toContinuousLinearMap - ContinuousLinearMap.id ℝ E
  let u : E → E := fun x ↦ ρ x • A x
  have hlip_bound : ∀ x y : E, dist (u x) (u y) ≤ ((Lρ + 1) * ‖A‖) * dist x y := by
    have hstep (x y : E) (hx1 : ‖x‖ ≤ 1) :
        dist (u x) (u y) ≤ ((Lρ + 1) * ‖A‖) * dist x y := by
      have heq : u x - u y = (ρ x - ρ y) • A x + ρ y • A (x - y) := by
        simp only [u, sub_smul, smul_sub, map_sub]; abel
      rw [dist_eq_norm, heq]
      calc ‖(ρ x - ρ y) • A x + ρ y • A (x - y)‖
          ≤ ‖(ρ x - ρ y) • A x‖ + ‖ρ y • A (x - y)‖ := norm_add_le _ _
        _ = |ρ x - ρ y| * ‖A x‖ + |ρ y| * ‖A (x - y)‖ := by simp [norm_smul]
        _ ≤ ((Lρ : ℝ) * dist x y) * ‖A‖ + 1 * (‖A‖ * dist x y) := add_le_add
            (mul_le_mul (by simpa [Real.dist_eq] using hLρ.dist_le_mul x y)
              (by simpa using (A.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx1
                (norm_nonneg _))) (norm_nonneg _) (by positivity))
            (by rw [abs_of_nonneg ρ.nonneg, dist_eq_norm]
                exact mul_le_mul ρ.le_one (A.le_opNorm _) (norm_nonneg _) zero_le_one)
        _ = ((Lρ + 1) * ‖A‖) * dist x y := by ring
    intro x y
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · exact hstep x y hx
    · rcases le_or_gt ‖y‖ 1 with hy | hy
      · rw [dist_comm, dist_comm x y]; exact hstep y x hy
      · have h0 (z : E) (hz : 1 < ‖z‖) : u z = 0 := by
          dsimp [u]; rw [ρ.zero_of_le_dist (by simpa using hz.le), zero_smul]
        rw [h0 x hx, h0 y hy, dist_self]; positivity
  let K : ℝ≥0 := (Lρ + 1) * ‖A‖₊
  have hK : K < 1 := by
    rw [← NNReal.coe_lt_coe]
    calc (K : ℝ) = ((Lρ : ℝ) + 1) * ‖A‖ := by simp [K]
      _ < ((Lρ : ℝ) + 1) * δ := mul_lt_mul_of_pos_left hT (by positivity)
      _ = 1 / 2 := by dsimp [δ]; field_simp
      _ < 1 := by norm_num
  obtain ⟨Φ₀, hΦ₀⟩ := ContDiff.exists_diffeomorph_apply_eq_add_of_lipschitzWith
    ((ρ.contDiff (n := n)).smul (A.contDiff.of_le (by exact_mod_cast le_top)))
    (by exact_mod_cast hn)
    (LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [K, NNReal.coe_mul] using hlip_bound x y) hK
  let Φ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    { toFun := fun x ↦ c₀ + R • Φ₀ (R⁻¹ • (x - c₀))
      invFun := fun y ↦ c₀ + R • Φ₀.symm (R⁻¹ • (y - c₀))
      left_inv := fun x ↦ by simp [smul_smul, hR.ne']
      right_inv := fun y ↦ by simp [smul_smul, hR.ne']
      contMDiff_toFun := contMDiff_iff_contDiff.mpr <| contDiff_const.add (contDiff_const.smul
        ((contMDiff_iff_contDiff.mp Φ₀.contMDiff).comp
          (contDiff_const.smul (contDiff_id.sub contDiff_const))))
      contMDiff_invFun := contMDiff_iff_contDiff.mpr <| contDiff_const.add (contDiff_const.smul
        ((contMDiff_iff_contDiff.mp Φ₀.symm.contMDiff).comp
          (contDiff_const.smul (contDiff_id.sub contDiff_const)))) }
  have hΦ_out : ∀ x ∉ ball c₀ R, Φ x = x := fun x hx ↦ by
    have hnorm : 1 ≤ dist (R⁻¹ • (x - c₀)) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
        ← div_eq_inv_mul, le_div_iff₀ hR, one_mul]; simpa [mem_ball, dist_eq_norm] using hx
    change c₀ + R • Φ₀ (R⁻¹ • (x - c₀)) = x
    rw [hΦ₀]; dsimp [u]
    rw [ρ.zero_of_le_dist hnorm, zero_smul, add_zero, smul_smul, mul_inv_cancel₀ hR.ne',
      one_smul, add_sub_cancel]
  refine ⟨R / 2, Φ, half_pos hR, fun x hx ↦ ?_, hΦ_out,
    fun o ↦ isOrientationPreserving_of_eqOn_compl_ball hn hΦ_out o⟩
  have hmem : R⁻¹ • (x - c₀) ∈ closedBall (0 : E) (1 / 2) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      ← div_eq_inv_mul, div_le_iff₀ hR]; linarith [mem_ball_iff_norm.mp hx]
  have hΦ₀x : Φ₀ (R⁻¹ • (x - c₀)) = T (R⁻¹ • (x - c₀)) := by
    rw [hΦ₀]; dsimp [u]; rw [ρ.one_of_mem_closedBall hmem, one_smul]
    change _ + (T (R⁻¹ • (x - c₀)) - R⁻¹ • (x - c₀)) = _; abel
  change c₀ + R • Φ₀ (R⁻¹ • (x - c₀)) = c₀ + T (x - c₀)
  rw [hΦ₀x, ← map_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

private def cleOfMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (b : Module.Basis (Fin d) ℝ E)
    (A : Matrix.SpecialLinearGroup (Fin d) ℝ) : E ≃L[ℝ] E :=
  ({ toFun := fun v ↦ b.equivFunL.symm (A.1 *ᵥ b.equivFunL v)
     invFun := fun v ↦ b.equivFunL.symm (A⁻¹.1 *ᵥ b.equivFunL v)
     left_inv := fun v ↦ by
       simp only [b.equivFunL.apply_symm_apply, Matrix.mulVec_mulVec,
         show A⁻¹.1 * A.1 = 1 from congrArg Subtype.val (inv_mul_cancel A),
         Matrix.one_mulVec, b.equivFunL.symm_apply_apply]
     right_inv := fun v ↦ by
       simp only [b.equivFunL.apply_symm_apply, Matrix.mulVec_mulVec,
         show A.1 * A⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel A),
         Matrix.one_mulVec, b.equivFunL.symm_apply_apply]
     map_add' := fun u v ↦ by rw [map_add, Matrix.mulVec_add, map_add]
     map_smul' := fun c v ↦ by rw [map_smul, Matrix.mulVec_smul, map_smul, RingHom.id_apply] } :
      E ≃ₗ[ℝ] E).toContinuousLinearEquiv

private lemma cleOfMatrix_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (b : Module.Basis (Fin d) ℝ E) :
    cleOfMatrix b 1 = 1 := by
  ext v; change b.equivFunL.symm ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ b.equivFunL v) = v
  rw [Matrix.one_mulVec, b.equivFunL.symm_apply_apply]

private lemma cleOfMatrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (b : Module.Basis (Fin d) ℝ E)
    (A B : Matrix.SpecialLinearGroup (Fin d) ℝ) :
    cleOfMatrix b (A * B) = cleOfMatrix b A * cleOfMatrix b B := by
  ext v; change b.equivFunL.symm ((A * B).1 *ᵥ b.equivFunL v) =
    b.equivFunL.symm (A.1 *ᵥ b.equivFunL (b.equivFunL.symm (B.1 *ᵥ b.equivFunL v)))
  rw [b.equivFunL.apply_symm_apply, show (A * B).1 = A.1 * B.1 from rfl, Matrix.mulVec_mulVec]

private lemma cleOfMatrix_opNorm_sub_one_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (b : Module.Basis (Fin d) ℝ E)
    (A : Matrix.SpecialLinearGroup (Fin d) ℝ) :
    ‖(cleOfMatrix b A).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤
      ‖b.equivFunL.symm.toContinuousLinearMap‖ * ‖b.equivFunL.toContinuousLinearMap‖ *
        (d : ℝ) *
        ∑ i : Fin d, ∑ j : Fin d, |A.1 i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hsub : ((cleOfMatrix b A).toContinuousLinearMap - ContinuousLinearMap.id ℝ E) v =
      b.equivFunL.symm ((A.1 - 1) *ᵥ b.equivFunL v) := by
    simp only [cleOfMatrix, sub_apply, ContinuousLinearMap.id_apply]
    change b.equivFunL.symm (A.1 *ᵥ b.equivFunL v) - v =
      b.equivFunL.symm ((A.1 - 1) *ᵥ b.equivFunL v)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, map_sub, b.equivFunL.symm_apply_apply]
  rw [hsub]
  have h1 : ‖b.equivFunL.symm ((A.1 - 1) *ᵥ b.equivFunL v)‖ ≤
      ‖b.equivFunL.symm.toContinuousLinearMap‖ * ‖(A.1 - 1) *ᵥ b.equivFunL v‖ :=
    b.equivFunL.symm.toContinuousLinearMap.le_opNorm _
  have h2 : ‖(A.1 - 1) *ᵥ b.equivFunL v‖ ≤
      ((d : ℝ) * ∑ i : Fin d, ∑ j : Fin d, |A.1 i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j|) *
        ‖b.equivFunL.toContinuousLinearMap‖ * ‖v‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hi : |((A.1 - 1) *ᵥ b.equivFunL v) i| ≤
        (∑ j : Fin d, |A.1 i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j|) *
          ‖b.equivFunL v‖ := by
      rw [Matrix.mulVec, dotProduct]
      calc |∑ j : Fin d, (A.1 - 1) i j * b.equivFunL v j|
          ≤ ∑ j : Fin d, |(A.1 - 1) i j * b.equivFunL v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d,
              |A.1 i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| * |b.equivFunL v j| := by
            simp [abs_mul]
        _ ≤ ∑ j : Fin d,
              |A.1 i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| * ‖b.equivFunL v‖ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              ((norm_le_pi_norm (b.equivFunL v) j : |b.equivFunL v j| ≤ _)) (abs_nonneg _)
        _ = (∑ j : Fin d,
              |A.1 i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j|) * ‖b.equivFunL v‖ := by
            rw [← Finset.sum_mul]
    have hsum_le : ∑ j : Fin d, |A.1 i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤
        ∑ k : Fin d, ∑ j : Fin d, |A.1 k j - (1 : Matrix (Fin d) (Fin d) ℝ) k j| :=
      Finset.single_le_sum (f := fun k ↦ ∑ j : Fin d, |A.1 k j - (1 : Matrix _ _ ℝ) k j|)
        (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hbv : ‖b.equivFunL v‖ ≤ ‖b.equivFunL.toContinuousLinearMap‖ * ‖v‖ :=
      b.equivFunL.toContinuousLinearMap.le_opNorm v
    have hd1 : (1 : ℝ) ≤ d := by
      have : 0 < d := i.isLt.trans_le' (Nat.zero_le _)
      exact_mod_cast this
    calc ‖((A.1 - 1) *ᵥ b.equivFunL v) i‖
        = |((A.1 - 1) *ᵥ b.equivFunL v) i| := Real.norm_eq_abs _
      _ ≤ (∑ j : Fin d, |A.1 i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j|) *
            (‖b.equivFunL.toContinuousLinearMap‖ * ‖v‖) :=
          hi.trans (mul_le_mul_of_nonneg_left hbv (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      _ ≤ (∑ k : Fin d, ∑ j : Fin d, |A.1 k j - (1 : Matrix (Fin d) (Fin d) ℝ) k j|) *
            (‖b.equivFunL.toContinuousLinearMap‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = 1 * ((∑ k : Fin d, ∑ j : Fin d, |A.1 k j - (1 : Matrix (Fin d) (Fin d) ℝ) k j|) *
            (‖b.equivFunL.toContinuousLinearMap‖ * ‖v‖)) := (one_mul _).symm
      _ ≤ (d : ℝ) * ((∑ k : Fin d, ∑ j : Fin d,
              |A.1 k j - (1 : Matrix (Fin d) (Fin d) ℝ) k j|) *
            (‖b.equivFunL.toContinuousLinearMap‖ * ‖v‖)) :=
          mul_le_mul_of_nonneg_right hd1 (by positivity)
      _ = _ := by ring
  calc ‖b.equivFunL.symm ((A.1 - 1) *ᵥ b.equivFunL v)‖
      ≤ ‖b.equivFunL.symm.toContinuousLinearMap‖ *
          (((d : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
            |A.1 i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j|) *
            ‖b.equivFunL.toContinuousLinearMap‖ * ‖v‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ = _ := by ring

private noncomputable def rot2Mat {d : ℕ} (i j : Fin d) (θ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun r s ↦
    if r = i ∧ s = i then Real.cos θ
    else if r = j ∧ s = j then Real.cos θ
    else if r = i ∧ s = j then -Real.sin θ
    else if r = j ∧ s = i then Real.sin θ
    else if r = s then 1 else 0

private lemma rot2Mat_zero {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    rot2Mat i j 0 = 1 := by
  ext r s
  by_cases hri : r = i <;> by_cases hrj : r = j <;>
    by_cases hsi : s = i <;> by_cases hsj : s = j <;>
    simp [rot2Mat, hij, hij.symm, hri, hrj, hsi, hsj, Matrix.one_apply]

private lemma rot2Mat_add {d : ℕ} {i j : Fin d} (hij : i ≠ j) (θ₁ θ₂ : ℝ) :
    rot2Mat i j (θ₁ + θ₂) = rot2Mat i j θ₁ * rot2Mat i j θ₂ := by
  ext r s
  rw [Matrix.mul_apply]
  by_cases hri : r = i
  · rw [hri, Finset.sum_eq_add i j hij
      (fun k _ hk ↦ by simp [rot2Mat, hij, hk.1, hk.2, hk.1.symm]) (by simp) (by simp)]
    by_cases hsi : s = i <;> by_cases hsj : s = j <;>
      simp [rot2Mat, hij, hij.symm, hsi, hsj, Ne.symm, Real.cos_add, Real.sin_add] <;> ring
  · by_cases hrj : r = j
    · rw [hrj, Finset.sum_eq_add i j hij
        (fun k _ hk ↦ by simp [rot2Mat, hij.symm, hk.1, hk.2, hk.2.symm]) (by simp) (by simp)]
      by_cases hsi : s = i <;> by_cases hsj : s = j <;>
        simp [rot2Mat, hij, hij.symm, hsi, hsj, Ne.symm, Real.cos_add, Real.sin_add]; ring
    · rw [Finset.sum_eq_single r _ (fun hr ↦ absurd (Finset.mem_univ r) hr)]
      · by_cases hrs : r = s
        · subst hrs; simp [rot2Mat, hri, hrj]
        · simp [rot2Mat, hri, hrj, hrs]
      · intro k _ hkr
        simp [rot2Mat, hri, hrj, hkr.symm]

private lemma rot2Mat_det {d : ℕ} {i j : Fin d} (hij : i ≠ j) (θ : ℝ) :
    (rot2Mat i j θ).det = 1 := by
  have htr : (rot2Mat i j θ)ᵀ = rot2Mat i j (-θ) := by
    ext r s
    simp only [Matrix.transpose_apply, rot2Mat, Real.cos_neg, Real.sin_neg, neg_neg]
    split_ifs <;> grind
  have hsq : (rot2Mat i j θ).det ^ 2 = 1 := by
    calc (rot2Mat i j θ).det ^ 2 = (rot2Mat i j θ).det * (rot2Mat i j θ)ᵀ.det := by
          rw [Matrix.det_transpose, sq]
      _ = (rot2Mat i j θ * rot2Mat i j (-θ)).det := by rw [← Matrix.det_mul, htr]
      _ = 1 := by
          rw [← rot2Mat_add hij θ (-θ), add_neg_cancel, rot2Mat_zero hij, Matrix.det_one]
  have hcont : Continuous fun t : ℝ ↦ (rot2Mat i j t).det := by
    refine Continuous.matrix_det (continuous_matrix fun r s ↦ ?_)
    dsimp [rot2Mat]
    split_ifs <;> [exact Real.continuous_cos; exact Real.continuous_cos;
      exact Real.continuous_sin.neg; exact Real.continuous_sin; exact continuous_const;
      exact continuous_const]
  have hne : ∀ t : ℝ, (rot2Mat i j t).det ≠ 0 := fun t ht ↦ by
    have hmul' := congrArg Matrix.det
      (by rw [← rot2Mat_add hij t (-t), add_neg_cancel, rot2Mat_zero hij] :
        rot2Mat i j t * rot2Mat i j (-t) = 1)
    rw [Matrix.det_mul, Matrix.det_one, ht, zero_mul] at hmul'
    exact zero_ne_one hmul'
  have hpos : ∀ t : ℝ, 0 < (rot2Mat i j t).det := fun t ↦ by
    by_contra hle; push Not at hle
    have hlt : (rot2Mat i j t).det < 0 := lt_of_le_of_ne hle (hne t)
    have h0 : (rot2Mat i j 0).det = 1 := by rw [rot2Mat_zero hij, Matrix.det_one]
    have hmem : (0 : ℝ) ∈ Set.uIcc ((rot2Mat i j 0).det) ((rot2Mat i j t).det) :=
      Set.mem_uIcc.2 (Or.inr ⟨hlt.le, by linarith⟩)
    obtain ⟨c, -, hc⟩ := intermediate_value_uIcc hcont.continuousOn hmem
    exact hne c hc
  rcases sq_eq_one_iff.1 hsq with h | h
  · exact h
  · linarith [hpos θ]

private noncomputable def rot2SL {d : ℕ} {i j : Fin d} (hij : i ≠ j) (θ : ℝ) :
    Matrix.SpecialLinearGroup (Fin d) ℝ :=
  ⟨rot2Mat i j θ, rot2Mat_det hij θ⟩

private lemma rot2SL_pi {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    rot2SL hij Real.pi = Matrix.SpecialLinearGroup.diag2n hij (-1 : ℝ) (by norm_num) := by
  apply Subtype.ext; ext r s
  simp only [rot2SL, rot2Mat, Real.cos_pi, Real.sin_pi, neg_zero,
    Matrix.SpecialLinearGroup.diag2n_coe, Matrix.diagonal_apply]
  split_ifs <;> grind

private lemma realizableGerm_cleOfMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ∞} (hn : 1 ≤ n) {d : ℕ} [Nontrivial (Fin d)]
    (b : Module.Basis (Fin d) ℝ E) (S : Matrix.SpecialLinearGroup (Fin d) ℝ) :
    RealizableGerm E n (cleOfMatrix b S) := by
  obtain ⟨δ, hδ, hnear⟩ := exists_linearGerm_near_one (E := E) hn
  let C : ℝ := ‖b.equivFunL.symm.toContinuousLinearMap‖ *
    ‖b.equivFunL.toContinuousLinearMap‖ * d
  have hC : 0 ≤ C := by positivity
  have hnear_sl (A : Matrix.SpecialLinearGroup (Fin d) ℝ)
      (hA : C * ∑ i : Fin d, ∑ j : Fin d,
        |A.1 i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| < δ) :
      RealizableGerm E n (cleOfMatrix b A) :=
    hnear (cleOfMatrix b A) ((cleOfMatrix_opNorm_sub_one_le b A).trans_lt hA)
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction'
    (fun A ↦ RealizableGerm E n (cleOfMatrix b A)) S ?_ ?_ fun A B hA hB ↦ ?_
  · intro i j hij c hc
    have hpos (t : ℝ) (ht : 0 < t) :
        RealizableGerm E n (cleOfMatrix b (Matrix.SpecialLinearGroup.diag2n hij t ht.ne')) := by
      have htend : Filter.Tendsto (fun N : ℕ ↦ t ^ (1 / (N : ℝ))) Filter.atTop (𝓝 1) := by
        simpa [Function.comp_def] using ((continuousAt_const.rpow continuousAt_id
          (Or.inl ht.ne')).tendsto.comp tendsto_one_div_atTop_nhds_zero_nat)
      have hdiff : Filter.Tendsto
          (fun N : ℕ ↦ C * (|t ^ (1 / (N : ℝ)) - 1| + |(t ^ (1 / (N : ℝ)))⁻¹ - 1|))
          Filter.atTop (𝓝 0) := by
        have hinv : Filter.Tendsto (fun N : ℕ ↦ (t ^ (1 / (N : ℝ)))⁻¹)
            Filter.atTop (𝓝 (1 : ℝ)) := by
          simpa using htend.inv₀ one_ne_zero
        have h1 : Filter.Tendsto (fun N : ℕ ↦ |t ^ (1 / (N : ℝ)) - 1|)
            Filter.atTop (𝓝 (0 : ℝ)) := by
          simpa [sub_self, abs_zero] using (htend.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
        have h2 : Filter.Tendsto (fun N : ℕ ↦ |(t ^ (1 / (N : ℝ)))⁻¹ - 1|)
            Filter.atTop (𝓝 (0 : ℝ)) := by
          simpa [sub_self, abs_zero] using (hinv.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
        simpa [add_zero, mul_zero] using
          ((tendsto_const_nhds (x := C)).mul (h1.add h2))
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hdiff δ hδ
      let N : ℕ := max N₀ 1
      have hN1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      let tN : ℝ := t ^ (1 / (N : ℝ))
      have htN : 0 < tN := Real.rpow_pos_of_pos ht _
      let D := Matrix.SpecialLinearGroup.diag2n hij tN htN.ne'
      have hpow : D ^ N = Matrix.SpecialLinearGroup.diag2n hij t ht.ne' := by
        ext r s
        have hpow_diag : ∀ k : ℕ, (D ^ k).1 =
            Matrix.diagonal
              (fun u ↦ (if u = i then tN else if u = j then tN⁻¹ else 1) ^ k) := by
          intro k; induction k with
          | zero => simp [Matrix.diagonal_one]
          | succ k ih =>
            change (D ^ k).1 * D.1 = _
            rw [ih, Matrix.SpecialLinearGroup.diag2n_coe, Matrix.diagonal_mul_diagonal]
            simp_rw [pow_succ]
        rw [hpow_diag N, Matrix.SpecialLinearGroup.diag2n_coe]
        congr 1; funext u
        have htpow : tN ^ N = t := by
          dsimp [tN]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, one_div_mul_cancel hN1,
            Real.rpow_one]
        split_ifs
        · exact htpow
        · rw [inv_pow, htpow]
        · exact one_pow N
      have hbound : C * ∑ r : Fin d, ∑ s : Fin d,
          |D.1 r s - (1 : Matrix (Fin d) (Fin d) ℝ) r s| < δ := by
        have hsum_eq : ∑ r : Fin d, ∑ s : Fin d,
            |D.1 r s - (1 : Matrix (Fin d) (Fin d) ℝ) r s| = |tN - 1| + |tN⁻¹ - 1| := by
          dsimp only [D]
          simp_rw [Matrix.SpecialLinearGroup.diag2n_coe, Matrix.diagonal_apply,
            Matrix.one_apply]
          have hrow (r : Fin d) : (∑ s : Fin d,
              |(if r = s then (if r = i then tN else if r = j then tN⁻¹ else 1) else 0) -
                (if r = s then (1 : ℝ) else 0)|) =
              if r = i then |tN - 1| else if r = j then |tN⁻¹ - 1| else 0 := by
            rw [Finset.sum_eq_single r]
            · by_cases hri : r = i
              · subst hri; simp
              · by_cases hrj : r = j
                · subst hrj; simp [hij.symm]
                · simp [hri, hrj]
            · intro s _ hsr; simp [hsr.symm]
            · intro hr; exact absurd (Finset.mem_univ r) hr
          simp_rw [hrow]
          rw [Finset.sum_eq_add i j hij (fun k _ hk ↦ by simp [hk.1, hk.2]) (by simp) (by simp)]
          simp [hij.symm]
        rw [hsum_eq]
        have hN := hN₀ N (le_max_left N₀ 1)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
      have hpow_cle : cleOfMatrix b (D ^ N) = cleOfMatrix b D ^ N := by
        clear hbound hpow
        induction N with
        | zero => simp [cleOfMatrix_one]
        | succ k ih => rw [pow_succ, pow_succ, cleOfMatrix_mul, ih]
      rw [← hpow, hpow_cle]
      exact realizableGerm_pow (hnear_sl D hbound) N
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have hrot : RealizableGerm E n (cleOfMatrix b (rot2SL hij Real.pi)) := by
        have hlim : Filter.Tendsto
            (fun N : ℕ ↦ C * (2 * |Real.cos (Real.pi / N) - 1| + 2 * |Real.sin (Real.pi / N)|))
            Filter.atTop (𝓝 0) := by
          have ht : Filter.Tendsto (fun N : ℕ ↦ Real.pi / (N : ℝ)) Filter.atTop (𝓝 0) := by
            simpa [div_eq_mul_inv, mul_zero] using
              ((tendsto_const_nhds (x := Real.pi)).mul tendsto_one_div_atTop_nhds_zero_nat)
          have hcos : Filter.Tendsto (fun N : ℕ ↦ |Real.cos (Real.pi / N) - 1|)
              Filter.atTop (𝓝 (0 : ℝ)) := by
            simpa [Real.cos_zero, sub_self, abs_zero] using
              (((Real.continuous_cos.tendsto 0).comp ht).sub
                (tendsto_const_nhds (x := (1 : ℝ)))).abs
          have hsin : Filter.Tendsto (fun N : ℕ ↦ |Real.sin (Real.pi / N)|)
              Filter.atTop (𝓝 (0 : ℝ)) := by
            simpa [Real.sin_zero, abs_zero] using ((Real.continuous_sin.tendsto 0).comp ht).abs
          simpa [mul_zero, add_zero] using
            ((tendsto_const_nhds (x := C)).mul
              (((tendsto_const_nhds (x := (2 : ℝ))).mul hcos).add
                ((tendsto_const_nhds (x := (2 : ℝ))).mul hsin)))
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim δ hδ
        let N : ℕ := max N₀ 1
        have hN1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        let R := rot2SL hij (Real.pi / N)
        have hpow : R ^ N = rot2SL hij Real.pi := by
          have hk (k : ℕ) : R ^ k = rot2SL hij (k * (Real.pi / N)) := by
            induction k with
            | zero => ext r s; simp [rot2SL, rot2Mat_zero hij]
            | succ k ih =>
              apply Subtype.ext
              have ih' : (R ^ k : Matrix (Fin d) (Fin d) ℝ) = rot2Mat i j (k * (Real.pi / N)) :=
                congrArg Subtype.val ih
              change (R ^ k : Matrix (Fin d) (Fin d) ℝ) * (R : Matrix (Fin d) (Fin d) ℝ) = _
              rw [ih']
              change rot2Mat i j (k * (Real.pi / N)) * rot2Mat i j (Real.pi / N) =
                rot2Mat i j (((k + 1 : ℕ) : ℝ) * (Real.pi / N))
              rw [← rot2Mat_add hij, Nat.cast_succ, add_mul, one_mul]
          rw [hk N, mul_div_cancel₀ _ hN1]
        have hbound : C * ∑ r : Fin d, ∑ s : Fin d,
            |R.1 r s - (1 : Matrix (Fin d) (Fin d) ℝ) r s| < δ := by
          have hsum_eq : ∑ r : Fin d, ∑ s : Fin d,
              |R.1 r s - (1 : Matrix (Fin d) (Fin d) ℝ) r s| =
              2 * |Real.cos (Real.pi / N) - 1| + 2 * |Real.sin (Real.pi / N)| := by
            have hrow (r : Fin d) : (∑ s : Fin d,
                |R.1 r s - (1 : Matrix (Fin d) (Fin d) ℝ) r s|) =
                if r = i ∨ r = j then
                  |Real.cos (Real.pi / N) - 1| + |Real.sin (Real.pi / N)|
                else 0 := by
              by_cases hri : r = i
              · rw [hri, Finset.sum_eq_add i j hij
                  (fun k _ hk ↦ by simp [R, rot2SL, rot2Mat, hk.1, hk.2, hk.1.symm])
                  (by simp) (by simp)]
                simp [R, rot2SL, rot2Mat, hij, hij.symm]
              · by_cases hrj : r = j
                · rw [hrj, Finset.sum_eq_add i j hij
                    (fun k _ hk ↦ by simp [R, rot2SL, rot2Mat, hk.1, hk.2, hk.2.symm])
                    (by simp) (by simp)]
                  simp [R, rot2SL, rot2Mat, hij, hij.symm, add_comm]
                · rw [Finset.sum_eq_zero fun s _ ↦ ?_]
                  · simp [hri, hrj]
                  · by_cases hrs : r = s
                    · subst hrs; simp [R, rot2SL, rot2Mat, hri, hrj]
                    · simp [R, rot2SL, rot2Mat, hri, hrj, hrs]
            simp_rw [hrow]
            rw [Finset.sum_eq_add i j hij (fun k _ hk ↦ by simp [hk.1, hk.2])
              (by simp) (by simp)]
            simp; ring
          rw [hsum_eq]
          have hN := hN₀ N (le_max_left N₀ 1)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
        have hpow_cle : cleOfMatrix b (R ^ N) = cleOfMatrix b R ^ N := by
          clear hbound hpow
          induction N with
          | zero => simp [cleOfMatrix_one]
          | succ k ih => rw [pow_succ, pow_succ, cleOfMatrix_mul, ih]
        rw [← hpow, hpow_cle]
        exact realizableGerm_pow (hnear_sl R hbound) N
      have hfac : Matrix.SpecialLinearGroup.diag2n hij c hc =
          Matrix.SpecialLinearGroup.diag2n hij (-1) (by norm_num) *
            Matrix.SpecialLinearGroup.diag2n hij (-c) (by linarith) := by
        ext r s
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.diag2n_coe,
          Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        split_ifs <;> simp [inv_neg]
      rw [hfac, cleOfMatrix_mul, ← rot2SL_pi hij]
      exact realizableGerm_mul hrot (hpos (-c) (by linarith))
    · exact hpos c hc_pos
  · intro i j hij a
    have hlim : Filter.Tendsto (fun N : ℕ ↦ C * |a / (N : ℝ)|) Filter.atTop (𝓝 0) := by
      have ht : Filter.Tendsto (fun N : ℕ ↦ a / (N : ℝ)) Filter.atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_zero] using
          ((tendsto_const_nhds (x := a)).mul tendsto_one_div_atTop_nhds_zero_nat)
      simpa [abs_zero, mul_zero] using ((tendsto_const_nhds (x := C)).mul ht.abs)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim δ hδ
    let N : ℕ := max N₀ 1
    have hN1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let T := Matrix.SpecialLinearGroup.transvection hij (a / N)
    have hpow : T ^ N = Matrix.SpecialLinearGroup.transvection hij a := by
      have hk (k : ℕ) : T ^ k = Matrix.SpecialLinearGroup.transvection hij (k * (a / N)) := by
        induction k with
        | zero =>
          ext r s; simp [Matrix.SpecialLinearGroup.transvection_coeff_zero]
        | succ k ih =>
          rw [pow_succ, ih, ← Matrix.SpecialLinearGroup.transvection_add, Nat.cast_succ,
            add_mul, one_mul]
      rw [hk N, mul_div_cancel₀ _ hN1]
    have hbound : C * ∑ r : Fin d, ∑ s : Fin d,
        |T.1 r s - (1 : Matrix (Fin d) (Fin d) ℝ) r s| < δ := by
      have hsum_eq : ∑ r : Fin d, ∑ s : Fin d,
          |T.1 r s - (1 : Matrix (Fin d) (Fin d) ℝ) r s| = |a / N| := by
        dsimp only [T]
        simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply,
          add_sub_cancel_left]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro s _ hsj; simp [hsj.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro r _ hri
          rw [Finset.sum_eq_zero fun s _ ↦ by simp [hri.symm]]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum_eq]
      have hN := hN₀ N (le_max_left N₀ 1)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
    have hpow_cle : cleOfMatrix b (T ^ N) = cleOfMatrix b T ^ N := by
      clear hbound hpow
      induction N with
      | zero => simp [cleOfMatrix_one]
      | succ k ih => rw [pow_succ, pow_succ, cleOfMatrix_mul, ih]
    rw [← hpow, hpow_cle]
    exact realizableGerm_pow (hnear_sl T hbound) N
  · rw [cleOfMatrix_mul]; exact realizableGerm_mul hA hB

/-- Every orientation-preserving continuous linear automorphism `L : E ≃L[ℝ] E` (`0 < det L`) is
realizable as the local germ around any point `c₀ : E` of an orientation-preserving `C^n`
diffeomorphism supported in any given ball `ball c₀ R`. -/
theorem realizableGerm_of_det_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ∞} (hn : 1 ≤ n) (L : E ≃L[ℝ] E)
    (hL : 0 < L.toLinearMap.det) : RealizableGerm E n L := by
  let d : ℕ := Module.finrank ℝ E
  rcases Nat.lt_trichotomy d 1 with hd0 | hd1 | hd2
  · have hd_eq0 : d = 0 := by omega
    have : Subsingleton E := (Module.finrank_eq_zero_iff_of_free ℝ E).1 hd_eq0
    have hL1 : L = 1 := by ext v; exact Subsingleton.elim _ _
    rw [hL1]; exact realizableGerm_one
  · have hd_eq1 : d = 1 := hd1
    let b := Module.finBasis ℝ E
    let i₀ : Fin d := ⟨0, by omega⟩
    have hi₀_uniq : ∀ j : Fin d, j = i₀ := fun j ↦ Fin.ext (by omega)
    let c : ℝ := L.toLinearMap.det
    have hc : 0 < c := hL
    have hL_smul : ∀ v : E, L v = c • v := fun v ↦ by
      have hv_eq : v = (b.repr v i₀) • b i₀ := by
        conv_lhs => rw [← b.sum_repr v]
        rw [Finset.sum_eq_single i₀]
        · intro j _ hj; exact absurd (hi₀_uniq j) hj
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      have hLv_eq : L (b i₀) = c • b i₀ := by
        have hmat : c = (LinearMap.toMatrix b b L.toLinearMap) i₀ i₀ := by
          dsimp [c]
          rw [← LinearMap.det_toMatrix b L.toLinearMap, Matrix.det_apply']
          have hperm : ∀ σ : Equiv.Perm (Fin d), σ = 1 := fun σ ↦
            Equiv.ext fun j ↦ (hi₀_uniq (σ j)).trans (hi₀_uniq j).symm
          rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
          · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one,
              Equiv.Perm.coe_one, id_eq]
            rw [one_mul]
            exact Finset.prod_eq_single i₀ (fun j _ hj ↦ absurd (hi₀_uniq j) hj)
              (fun hi ↦ absurd (Finset.mem_univ i₀) hi)
          · intro σ _ hσ; exact absurd (hperm σ) hσ
          · intro h1; exact absurd (Finset.mem_univ _) h1
        rw [hmat]
        conv_lhs => rw [← b.sum_repr (L (b i₀))]
        rw [Finset.sum_eq_single i₀]
        · simp [LinearMap.toMatrix_apply]
        · intro j _ hj; exact absurd (hi₀_uniq j) hj
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      conv_lhs => rw [hv_eq, map_smul, hLv_eq, smul_comm]
      rw [← hv_eq]
    intro c₀ R hR
    obtain ⟨r, Φ, hr, hΦ_in, hΦ_out, hΦ_o⟩ := exists_localScale_normedSpace c₀ hR hc hn
    refine ⟨r, Φ, hr, fun x hx ↦ ?_, hΦ_out, hΦ_o⟩
    rw [hΦ_in x hx, hL_smul (x - c₀)]
  · have : Nontrivial (Fin d) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    let b := Module.finBasis ℝ E
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    let α : ℝ := L.toLinearMap.det ^ (1 / (d : ℝ))
    have hα : 0 < α := Real.rpow_pos_of_pos hL _
    let S_mat : Matrix (Fin d) (Fin d) ℝ := α⁻¹ • LinearMap.toMatrix b b L.toLinearMap
    have hS_det : S_mat.det = 1 := by
      dsimp [S_mat]
      rw [Matrix.det_smul, Fintype.card_fin, LinearMap.det_toMatrix]
      have hαd : α ^ d = L.toLinearMap.det := by
        dsimp [α]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, one_div_mul_cancel hd_pos.ne',
          Real.rpow_one]
      rw [inv_pow, hαd, inv_mul_cancel₀ hL.ne']
    let S : Matrix.SpecialLinearGroup (Fin d) ℝ := ⟨S_mat, hS_det⟩
    let sc : E ≃L[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E α hα.ne').toContinuousLinearEquiv
    have hL_eq : L = sc * cleOfMatrix b S := by
      ext v
      have hsc_apply : (sc * cleOfMatrix b S) v =
          α • b.equivFunL.symm (S.1 *ᵥ b.equivFunL v) := rfl
      rw [hsc_apply]
      have hmulv : S.1 *ᵥ b.equivFunL v = α⁻¹ • (LinearMap.toMatrix b b L.toLinearMap *ᵥ
          b.equivFunL v) := by
        dsimp [S, S_mat]; rw [Matrix.smul_mulVec]
      rw [hmulv, map_smul, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
      change L v = b.equivFunL.symm (LinearMap.toMatrix b b L.toLinearMap *ᵥ b.repr v)
      rw [LinearMap.toMatrix_mulVec_repr]
      exact (b.equivFunL.symm_apply_apply (L v)).symm
    have hsc : RealizableGerm E n sc := fun c₀ R hR ↦ by
      obtain ⟨r, Φ, hr, hΦ_in, hΦ_out, hΦ_o⟩ := exists_localScale_normedSpace c₀ hR hα hn
      exact ⟨r, Φ, hr, fun x hx ↦ hΦ_in x hx, hΦ_out, hΦ_o⟩
    rw [hL_eq]
    exact realizableGerm_mul hsc (realizableGerm_cleOfMatrix hn b S)

end PositiveDetGerms

end Diffeomorph

/-! ### 2. 1D and `d`-Dimensional Smooth Coordinate-Box Contractions -/

namespace MeasureTheory

section CoordBox

/-- Open coordinate box centered at `c : E` with half-widths `w : Fin d → ℝ` relative to basis
`b : Module.Basis (Fin d) ℝ E`. -/
def coordBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (c : E) (w : Fin d → ℝ) : Set E :=
  {p : E | ∀ i, |b.equivFun (p - c) i| < w i}

/-- Closed coordinate box centered at `c : E` with half-widths `w : Fin d → ℝ` relative to basis
`b : Module.Basis (Fin d) ℝ E`. -/
def closedCoordBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (c : E) (w : Fin d → ℝ) : Set E :=
  {p : E | ∀ i, |b.equivFun (p - c) i| ≤ w i}

@[simp, grind =]
lemma mem_coordBox_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {b : Module.Basis (Fin d) ℝ E} {c p : E} {w : Fin d → ℝ} :
    p ∈ coordBox b c w ↔ ∀ i, |b.equivFun (p - c) i| < w i := Iff.rfl

@[simp, grind =]
lemma mem_closedCoordBox_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {b : Module.Basis (Fin d) ℝ E} {c p : E} {w : Fin d → ℝ} :
    p ∈ closedCoordBox b c w ↔ ∀ i, |b.equivFun (p - c) i| ≤ w i := Iff.rfl

lemma coordBox_subset_closedCoordBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (c : E) (w : Fin d → ℝ) :
    coordBox b c w ⊆ closedCoordBox b c w := fun _ hp i ↦ (hp i).le

lemma closedCoordBox_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (c : E) {w₁ w₂ : Fin d → ℝ}
    (hw : ∀ i, w₁ i ≤ w₂ i) :
    closedCoordBox b c w₁ ⊆ closedCoordBox b c w₂ := fun _ hp i ↦ (hp i).trans (hw i)

lemma isOpen_coordBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (c : E)
    (w : Fin d → ℝ) : IsOpen (coordBox b c w) := by
  have heq : coordBox b c w =
      ⋂ i : Fin d, (fun p : E ↦ |b.equivFun (p - c) i|) ⁻¹' Iio (w i) := by
    ext p; simp
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hcont : Continuous fun p : E ↦ |b.equivFun (p - c) i| :=
    ((continuous_apply i).comp
      (b.equivFunL.continuous.comp (continuous_id.sub continuous_const))).abs
  exact isOpen_Iio.preimage hcont

lemma isCompact_closedCoordBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (c : E)
    (w : Fin d → ℝ) :
    IsCompact (closedCoordBox b c w) := by
  let Q : Set (Fin d → ℝ) := Set.pi univ fun i ↦ Icc (-w i) (w i)
  have hQc : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : closedCoordBox b c w = (fun t : Fin d → ℝ ↦ c + b.equivFunL.symm t) '' Q := by
    ext p; constructor
    · intro hp
      refine ⟨b.equivFunL (p - c), fun i _ ↦ abs_le.1 (hp i), ?_⟩
      dsimp only; rw [b.equivFunL.symm_apply_apply, add_sub_cancel]
    · rintro ⟨t, ht, rfl⟩ i
      have h1 : b.equivFun (c + b.equivFunL.symm t - c) i = t i := by
        rw [add_sub_cancel_left]; exact congrArg (· i) (b.equivFunL.apply_symm_apply t)
      rw [h1]
      exact abs_le.2 (ht i (mem_univ i))
  rw [heq]
  exact hQc.image (continuous_const.add b.equivFunL.symm.continuous)

lemma closedCoordBox_subset_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (c : E) (w : Fin d → ℝ)
    {R : ℝ} (hR : ∑ i : Fin d, max (w i) 0 * ‖b i‖ ≤ R) :
    closedCoordBox b c w ⊆ closedBall c R := fun p hp ↦ by
  rw [mem_closedBall_iff_norm]
  have hrepr : p - c = ∑ i : Fin d, b.equivFun (p - c) i • b i := (b.sum_equivFun (p - c)).symm
  calc ‖p - c‖ = ‖∑ i : Fin d, b.equivFun (p - c) i • b i‖ := congrArg norm hrepr
    _ ≤ ∑ i : Fin d, ‖b.equivFun (p - c) i • b i‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, |b.equivFun (p - c) i| * ‖b i‖ := by simp [norm_smul]
    _ ≤ ∑ i : Fin d, max (w i) 0 * ‖b i‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right ((hp i).trans (le_max_left _ _)) (norm_nonneg _)
    _ ≤ R := hR

private lemma map_equivFunL_symm_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) :
    Measure.map b.equivFunL.symm (volume : Measure (Fin d → ℝ)) = b.addHaar := by
  rw [← Module.Basis.addHaar_basisFun (Fin d), Module.Basis.map_addHaar]
  congr 1; ext i
  simp only [Module.Basis.map_apply, Pi.basisFun_apply]
  change b.equivFun.symm (Pi.single i 1) = b i
  rw [b.equivFun_symm_apply]; simp

lemma addHaar_coordBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (c : E) (w : Fin d → ℝ) :
    b.addHaar (coordBox b c w) = ∏ i : Fin d, ENNReal.ofReal (2 * w i) := by
  let Q : Set (Fin d → ℝ) :=
    Set.pi univ fun i ↦ Ioo (b.equivFun c i - w i) (b.equivFun c i + w i)
  have heq : coordBox b c w = b.equivFunL.symm '' Q := by
    ext p; constructor
    · intro hp; refine ⟨b.equivFunL p, fun i _ ↦ ?_, b.equivFunL.symm_apply_apply p⟩
      have h1 := abs_lt.1 (hp i); rw [map_sub, Pi.sub_apply] at h1
      constructor <;> linarith [show b.equivFunL p i = b.equivFun p i from rfl]
    · rintro ⟨t, ht, rfl⟩ i
      have h1 : b.equivFun (b.equivFunL.symm t - c) i = t i - b.equivFun c i := by
        rw [map_sub, Pi.sub_apply]; congr 1
        exact congrArg (· i) (b.equivFunL.apply_symm_apply t)
      rw [h1, abs_lt]
      have hti : t i ∈ Ioo (b.equivFun c i - w i) (b.equivFun c i + w i) := ht i (mem_univ i)
      constructor <;> linarith [hti.1, hti.2]
  have hQmeas : MeasurableSet (b.equivFunL.symm '' Q) :=
    heq ▸ (isOpen_coordBox b c w).measurableSet
  rw [← map_equivFunL_symm_volume b, heq,
    Measure.map_apply b.equivFunL.symm.continuous.measurable (heq ▸ hQmeas),
    b.equivFunL.symm.injective.preimage_image Q, Real.volume_pi_Ioo]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show b.equivFun c i + w i - (b.equivFun c i - w i) = 2 * w i by ring]

lemma addHaar_closedCoordBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (c : E) (w : Fin d → ℝ) :
    b.addHaar (closedCoordBox b c w) = ∏ i : Fin d, ENNReal.ofReal (2 * w i) := by
  let Q : Set (Fin d → ℝ) :=
    Set.pi univ fun i ↦ Icc (b.equivFun c i - w i) (b.equivFun c i + w i)
  have heq : closedCoordBox b c w = b.equivFunL.symm '' Q := by
    ext p; constructor
    · intro hp; refine ⟨b.equivFunL p, fun i _ ↦ ?_, b.equivFunL.symm_apply_apply p⟩
      have h1 := abs_le.1 (hp i); rw [map_sub, Pi.sub_apply] at h1
      constructor <;> linarith [show b.equivFunL p i = b.equivFun p i from rfl]
    · rintro ⟨t, ht, rfl⟩ i
      have h1 : b.equivFun (b.equivFunL.symm t - c) i = t i - b.equivFun c i := by
        rw [map_sub, Pi.sub_apply]; congr 1
        exact congrArg (· i) (b.equivFunL.apply_symm_apply t)
      rw [h1, abs_le]
      have hti : t i ∈ Icc (b.equivFun c i - w i) (b.equivFun c i + w i) := ht i (mem_univ i)
      constructor <;> linarith [hti.1, hti.2]
  have hQmeas : MeasurableSet (b.equivFunL.symm '' Q) :=
    heq ▸ (isCompact_closedCoordBox b c w).measurableSet
  have hQeq : Q = Icc (fun i ↦ b.equivFun c i - w i) (fun i ↦ b.equivFun c i + w i) := by
    ext t; simp [Q, Set.pi_def, Pi.le_def, forall_and]
  rw [← map_equivFunL_symm_volume b, heq,
    Measure.map_apply b.equivFunL.symm.continuous.measurable (heq ▸ hQmeas),
    b.equivFunL.symm.injective.preimage_image Q, hQeq, Real.volume_Icc_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show b.equivFun c i + w i - (b.equivFun c i - w i) = 2 * w i by ring]

end CoordBox

end MeasureTheory

namespace Diffeomorph

section BoxContraction

private lemma contDiff_of_hasDerivAt {g f : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hf : ∀ t, HasDerivAt f (g t) t) : ContDiff ℝ ∞ f :=
  contDiff_infty_iff_deriv.2
    ⟨fun t ↦ (hf t).differentiableAt, (funext fun t ↦ (hf t).deriv) ▸ hg⟩

/-- Given `0 < r < a < b`, constructs a smooth `C^∞` diffeomorphism `ψ` equal to linear scaling
`t ↦ (r / a) * t` on `[-a, a]`, equal to the identity for `|t| ≥ b`, and having derivative
bounded below by `r / a` everywhere. -/
theorem exists_diffeomorph_real_scale_compact {r a b : ℝ} (hr : 0 < r) (hra : r < a)
    (hab : a < b) :
    ∃ ψ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ,
      (∀ t ∈ Icc (-a) a, ψ t = (r / a) * t) ∧
      (∀ t, b ≤ |t| → ψ t = t) ∧
      (∀ t, r / a ≤ deriv ψ t) := by
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  let c₁ : ℝ := (2 * m + b) / 3
  let c₂ : ℝ := (m + 2 * b) / 3
  have hmc₁ : m < c₁ := by dsimp [c₁]; linarith
  have hc₁c₂ : c₁ < c₂ := by dsimp [c₁, c₂]; linarith
  have hc₂b : c₂ < b := by dsimp [c₂]; linarith
  let u₁ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((m ^ 2 - t ^ 2) / (m ^ 2 - a ^ 2))
  let η : ℝ → ℝ := fun t ↦
    Real.smoothTransition ((t - m) / (c₁ - m)) * Real.smoothTransition ((b - t) / (b - c₂))
  let u₂ : ℝ → ℝ := fun t ↦ η t + η (-t)
  have hu₁_cd : ContDiff ℝ ∞ u₁ :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.sub (contDiff_id.pow 2)).div_const (m ^ 2 - a ^ 2))
  have hη_cd : ContDiff ℝ ∞ η :=
    ((Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_id.sub contDiff_const).div_const _)).mul
      ((Real.smoothTransition.contDiff (n := ⊤)).comp
        ((contDiff_const.sub contDiff_id).div_const _))
  have hu₂_cd : ContDiff ℝ ∞ u₂ := hη_cd.add (hη_cd.comp contDiff_neg)
  have hu₁_bd (t : ℝ) : 0 ≤ u₁ t ∧ u₁ t ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hu₁_one {t : ℝ} (ht : |t| ≤ a) : u₁ t = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have hma : 0 < m ^ 2 - a ^ 2 := by nlinarith
    rw [one_le_div hma]
    have hsq : t ^ 2 ≤ a ^ 2 := by nlinarith [abs_le.1 ht]
    linarith
  have hu₁_zero {t : ℝ} (ht : m ≤ |t|) : u₁ t = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have hma : 0 < m ^ 2 - a ^ 2 := by nlinarith
    apply div_nonpos_of_nonpos_of_nonneg _ hma.le
    have hsq : m ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]; exact sq_le_sq' (by linarith) ht
    linarith
  have hu₂_nonneg (t : ℝ) : 0 ≤ u₂ t :=
    add_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
  have hu₂_zero_in {t : ℝ} (ht : |t| ≤ m) : u₂ t = 0 := by
    have h1 : η t = 0 := by
      have ht_le : t ≤ m := (abs_le.1 ht).2
      dsimp [η]
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
    have h2 : η (-t) = 0 := by
      have hnt_le : -t ≤ m := by linarith [(abs_le.1 ht).1]
      dsimp [η]
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
    dsimp [u₂]; rw [h1, h2, add_zero]
  have hu₂_zero_out {t : ℝ} (ht : b ≤ |t|) : u₂ t = 0 := by
    rcases le_or_gt 0 t with ht0 | ht0
    · have htb : b ≤ t := by rwa [abs_of_nonneg ht0] at ht
      have h1 : η t = 0 := by
        dsimp [η]
        rw [Real.smoothTransition.zero_of_nonpos
          (show (b - t) / (b - c₂) ≤ 0 from
            div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]
      have h2 : η (-t) = 0 := by
        dsimp [η]
        rw [Real.smoothTransition.zero_of_nonpos
          (show (-t - m) / (c₁ - m) ≤ 0 from
            div_nonpos_of_nonpos_of_nonneg (by linarith [hr, hra, hab]) (by linarith)), zero_mul]
      dsimp [u₂]; rw [h1, h2, add_zero]
    · have htb : b ≤ -t := by rwa [abs_of_neg ht0] at ht
      have h1 : η t = 0 := by
        dsimp [η]
        rw [Real.smoothTransition.zero_of_nonpos
          (show (t - m) / (c₁ - m) ≤ 0 from
            div_nonpos_of_nonpos_of_nonneg (by linarith [hr, hra, hab]) (by linarith)), zero_mul]
      have h2 : η (-t) = 0 := by
        dsimp [η]
        rw [Real.smoothTransition.zero_of_nonpos
          (show (b - -t) / (b - c₂) ≤ 0 from
            div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]
      dsimp [u₂]; rw [h1, h2, add_zero]
  have hu₂_ge_one {t : ℝ} (ht : t ∈ Icc c₁ c₂) : 1 ≤ u₂ t := by
    have h1 : Real.smoothTransition ((t - m) / (c₁ - m)) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith [ht.1]))
    have h2 : Real.smoothTransition ((b - t) / (b - c₂)) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith [ht.2]))
    have hη1 : η t = 1 := by dsimp [η]; rw [h1, h2, mul_one]
    have hη2 : 0 ≤ η (-t) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    dsimp [u₂]; linarith
  let c₀ : ℝ := r / a
  have hc₀ : 0 < c₀ := div_pos hr (hr.trans hra)
  have hc₀_lt : c₀ < 1 := (div_lt_one (hr.trans hra)).2 hra
  let f₁ : ℝ → ℝ := fun t ↦ 1 + (c₀ - 1) * u₁ t
  have hf₁_cont : Continuous f₁ :=
    continuous_const.add (continuous_const.mul hu₁_cd.continuous)
  have hf₁_int_lt : ∫ t in (0 : ℝ)..b, f₁ t < b := by
    have hsplit : ∫ t in (0 : ℝ)..b, f₁ t =
        (∫ t in (0 : ℝ)..a, f₁ t) + ∫ t in a..b, f₁ t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf₁_cont.intervalIntegrable 0 a) (hf₁_cont.intervalIntegrable a b)).symm
    have h0a : ∫ t in (0 : ℝ)..a, f₁ t = r := by
      have heq : EqOn f₁ (fun _ ↦ c₀) (uIcc 0 a) := fun t ht ↦ by
        rw [uIcc_of_le (hr.trans hra).le] at ht
        have hu : u₁ t = 1 := hu₁_one (abs_le.2 ⟨by linarith [ht.1, hr.le, hra.le], ht.2⟩)
        dsimp [f₁]; rw [hu]; ring
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_comm, div_mul_cancel₀ _ (hr.trans hra).ne']
    have hab_le : ∫ t in a..b, f₁ t ≤ b - a := by
      have hle : ∀ t ∈ Icc a b, f₁ t ≤ 1 := fun t _ ↦ by
        dsimp [f₁]; nlinarith [(hu₁_bd t).1]
      calc ∫ t in a..b, f₁ t
          ≤ ∫ _ in a..b, (1 : ℝ) := intervalIntegral.integral_mono_on hab.le
            (hf₁_cont.intervalIntegrable a b) _root_.intervalIntegrable_const hle
        _ = b - a := by simp
    linarith
  have hu₂_int_pos : 0 < ∫ t in (0 : ℝ)..b, u₂ t := by
    have hsplit1 : ∫ t in (0 : ℝ)..b, u₂ t =
        (∫ t in (0 : ℝ)..c₁, u₂ t) + ∫ t in c₁..b, u₂ t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hu₂_cd.continuous.intervalIntegrable 0 c₁)
        (hu₂_cd.continuous.intervalIntegrable c₁ b)).symm
    have hsplit2 : ∫ t in c₁..b, u₂ t =
        (∫ t in c₁..c₂, u₂ t) + ∫ t in c₂..b, u₂ t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hu₂_cd.continuous.intervalIntegrable c₁ c₂)
        (hu₂_cd.continuous.intervalIntegrable c₂ b)).symm
    have h0c₁ : 0 ≤ ∫ t in (0 : ℝ)..c₁, u₂ t :=
      intervalIntegral.integral_nonneg (by linarith [hr.le, hra.le, ham.le, hmc₁.le])
        fun t _ ↦ hu₂_nonneg t
    have hc₂b_nn : 0 ≤ ∫ t in c₂..b, u₂ t :=
      intervalIntegral.integral_nonneg hc₂b.le fun t _ ↦ hu₂_nonneg t
    have hc₁c₂_pos : c₂ - c₁ ≤ ∫ t in c₁..c₂, u₂ t := by
      calc c₂ - c₁ = ∫ _ in c₁..c₂, (1 : ℝ) := by simp
        _ ≤ ∫ t in c₁..c₂, u₂ t := intervalIntegral.integral_mono_on hc₁c₂.le
            _root_.intervalIntegrable_const
            (hu₂_cd.continuous.intervalIntegrable c₁ c₂)
            fun t ht ↦ hu₂_ge_one (uIcc_of_le hc₁c₂.le ▸ ht)
    linarith
  let lam : ℝ := (b - ∫ t in (0 : ℝ)..b, f₁ t) / ∫ t in (0 : ℝ)..b, u₂ t
  have hlam : 0 < lam := div_pos (by linarith) hu₂_int_pos
  let g : ℝ → ℝ := fun t ↦ f₁ t + lam * u₂ t
  have hg_cd : ContDiff ℝ ∞ g :=
    (contDiff_const.add (contDiff_const.mul hu₁_cd)).add (contDiff_const.mul hu₂_cd)
  have hg_even (t : ℝ) : g (-t) = g t := by
    have hu₁e : u₁ (-t) = u₁ t := by dsimp [u₁]; rw [neg_sq]
    have hu₂e : u₂ (-t) = u₂ t := by dsimp [u₂]; rw [neg_neg, add_comm]
    dsimp [g, f₁]; rw [hu₁e, hu₂e]
  have hg_ge (t : ℝ) : c₀ ≤ g t := by
    have h1 : c₀ ≤ f₁ t := by dsimp [f₁]; nlinarith [(hu₁_bd t).2]
    have h2 : 0 ≤ lam * u₂ t := mul_nonneg hlam.le (hu₂_nonneg t)
    dsimp [g]; linarith
  have hg_in {t : ℝ} (ht : |t| ≤ a) : g t = c₀ := by
    have h1 : u₁ t = 1 := hu₁_one ht
    have h2 : u₂ t = 0 := hu₂_zero_in (ht.trans ham.le)
    dsimp [g, f₁]; rw [h1, h2]; ring
  have hg_out {t : ℝ} (ht : b ≤ |t|) : g t = 1 := by
    have h1 : u₁ t = 0 := hu₁_zero (hmb.le.trans ht)
    have h2 : u₂ t = 0 := hu₂_zero_out ht
    dsimp [g, f₁]; rw [h1, h2]; ring
  have hg_int_b : ∫ t in (0 : ℝ)..b, g t = b := by
    have heq : ∫ t in (0 : ℝ)..b, g t =
        (∫ t in (0 : ℝ)..b, f₁ t) + lam * ∫ t in (0 : ℝ)..b, u₂ t := by
      rw [intervalIntegral.integral_add (hf₁_cont.intervalIntegrable 0 b)
        ((hu₂_cd.continuous.const_mul lam).intervalIntegrable 0 b),
        intervalIntegral.integral_const_mul]
    rw [heq]; dsimp [lam]; rw [div_mul_cancel₀ _ hu₂_int_pos.ne']; ring
  let ψ₀ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hψ₀_deriv (t : ℝ) : HasDerivAt ψ₀ (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cd.continuous.intervalIntegrable 0 t)
      (hg_cd.continuous.stronglyMeasurableAtFilter _ _) hg_cd.continuous.continuousAt
  have hψ₀_cd : ContDiff ℝ ∞ ψ₀ := contDiff_of_hasDerivAt hg_cd hψ₀_deriv
  have hψ₀_odd (t : ℝ) : ψ₀ (-t) = -ψ₀ t := by
    dsimp [ψ₀]
    rw [← neg_zero (G := ℝ), ← intervalIntegral.integral_comp_neg (f := g), neg_zero]
    simp_rw [hg_even]
    exact intervalIntegral.integral_symm 0 t
  have hψ₀_in {t : ℝ} (ht : t ∈ Icc (-a) a) : ψ₀ t = c₀ * t := by
    have hsub : uIcc 0 t ⊆ Icc (-a) a := by
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [uIcc_of_le ht0]; exact Icc_subset_Icc (by linarith [hr, hra]) ht.2
      · rw [uIcc_of_ge ht0.le]; exact Icc_subset_Icc ht.1 (by linarith [hr, hra])
    have heq : EqOn g (fun _ ↦ c₀) (uIcc 0 t) := fun s hs ↦ hg_in (abs_le.2 (hsub hs))
    dsimp [ψ₀]; rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_comm]
  have hψ₀_out {t : ℝ} (ht : b ≤ |t|) : ψ₀ t = t := by
    rcases le_or_gt 0 t with ht0 | ht0
    · have htb : b ≤ t := by rwa [abs_of_nonneg ht0] at ht
      have hsplit : ψ₀ t = (∫ s in (0 : ℝ)..b, g s) + ∫ s in b..t, g s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hg_cd.continuous.intervalIntegrable 0 b) (hg_cd.continuous.intervalIntegrable b t)).symm
      have heq : EqOn g (fun _ ↦ (1 : ℝ)) (uIcc b t) := fun s hs ↦ by
        rw [uIcc_of_le htb] at hs
        exact hg_out (le_trans hs.1 (le_abs_self s))
      rw [hsplit, hg_int_b, intervalIntegral.integral_congr heq,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    · have htb : b ≤ -t := by rwa [abs_of_neg ht0] at ht
      have hpos : ψ₀ (-t) = -t := by
        have hsplit : ψ₀ (-t) = (∫ s in (0 : ℝ)..b, g s) + ∫ s in b..(-t), g s :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hg_cd.continuous.intervalIntegrable 0 b)
            (hg_cd.continuous.intervalIntegrable b (-t))).symm
        have heq : EqOn g (fun _ ↦ (1 : ℝ)) (uIcc b (-t)) := fun s hs ↦ by
          rw [uIcc_of_le htb] at hs
          exact hg_out (le_trans hs.1 (le_abs_self s))
        rw [hsplit, hg_int_b, intervalIntegral.integral_congr heq,
          intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
      linarith [hψ₀_odd t]
  have hψ₀_mono : StrictMono ψ₀ :=
    strictMono_of_deriv_pos fun t ↦ by rw [(hψ₀_deriv t).deriv]; exact hc₀.trans_le (hg_ge t)
  have hψ₀_surj : Function.Surjective ψ₀ := fun y ↦ by
    let M : ℝ := max |y| b
    have hMb : b ≤ M := le_max_right _ _
    have hneg : ψ₀ (-M) = -M := hψ₀_out
      (by rw [abs_neg, abs_of_nonneg (by linarith [hMb, hr, hra, hab])]; exact hMb)
    have hpos : ψ₀ M = M := hψ₀_out
      (by rw [abs_of_nonneg (by linarith [hMb, hr, hra, hab])]; exact hMb)
    have hiv := intermediate_value_Icc (by linarith [hMb, hr, hra, hab] : -M ≤ M)
      hψ₀_cd.continuous.continuousOn
      (show y ∈ Icc (ψ₀ (-M)) (ψ₀ M) from
        ⟨by linarith [neg_le_abs y, le_max_left |y| b],
          by linarith [le_abs_self y, le_max_left |y| b]⟩)
    obtain ⟨t, -, ht⟩ := hiv
    exact ⟨t, ht⟩
  let iso : ℝ ≃o ℝ := hψ₀_mono.orderIsoOfSurjective ψ₀ hψ₀_surj
  let H : ℝ ≃ₜ ℝ := iso.toHomeomorph
  have hH_cd : ContDiff ℝ ∞ (⇑H) := by simpa [H, iso] using hψ₀_cd
  have hH_deriv (t : ℝ) : HasFDerivAt (⇑H)
      ((LinearEquiv.smulOfNeZero ℝ ℝ (g t)
        (hc₀.trans_le (hg_ge t)).ne').toContinuousLinearEquiv : ℝ →L[ℝ] ℝ) t := by
    refine ((hψ₀_deriv t).hasFDerivAt).congr_fderiv ?_
    ext; simp [mul_comm]
  let ψ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
    { toEquiv := H.toEquiv
      contMDiff_toFun := contMDiff_iff_contDiff.2 hH_cd
      contMDiff_invFun := contMDiff_iff_contDiff.2 (H.contDiff_symm hH_deriv hH_cd) }
  refine ⟨ψ, fun t ht ↦ hψ₀_in ht, fun t ht ↦ hψ₀_out ht, fun t ↦ ?_⟩
  change c₀ ≤ deriv ψ₀ t
  rw [(hψ₀_deriv t).deriv]
  exact hg_ge t

private lemma contDiff_smoothBoxFactor {a b : ℝ} :
    ContDiff ℝ ∞ (fun s : ℝ ↦ Real.smoothTransition ((b ^ 2 - s ^ 2) / (b ^ 2 - a ^ 2))) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

/-- Given a basis `b : Module.Basis (Fin d) ℝ E`, center `c : E`, and box radii
`0 < r < a i < w i`, constructs an orientation-preserving `C^∞` diffeomorphism
`φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E` compactly supported in `closedCoordBox b c w`
that maps `closedCoordBox b c a` linearly onto `closedCoordBox b c (fun _ ↦ r)` by rescaling
coordinate `i` by `r / a i`. -/
theorem exists_diffeomorph_box_contract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (c : E)
    {r : ℝ} (hr : 0 < r) {a w : Fin d → ℝ} (ha : ∀ i, r < a i) (haw : ∀ i, a i < w i) :
    ∃ φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (∀ p ∉ closedCoordBox b c w, φ p = p) ∧
      (∀ p ∈ closedCoordBox b c a,
        φ p = c + b.equivFunL.symm (fun i ↦ (r / a i) * b.equivFun (p - c) i)) ∧
      ∀ {κ : Type} [Fintype κ] (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) E κ),
        φ.IsOrientationPreserving o o := by
  have hψ_ex (i : Fin d) := exists_diffeomorph_real_scale_compact hr (ha i) (haw i)
  let ψ : Fin d → ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ := fun i ↦ (hψ_ex i).choose
  have hψ_in (i : Fin d) {t : ℝ} (ht : t ∈ Icc (-a i) (a i)) : ψ i t = (r / a i) * t :=
    (hψ_ex i).choose_spec.1 t ht
  have hψ_out (i : Fin d) {t : ℝ} (ht : w i ≤ |t|) : ψ i t = t :=
    (hψ_ex i).choose_spec.2.1 t ht
  have hψ_deriv (i : Fin d) (t : ℝ) : r / a i ≤ deriv (ψ i) t :=
    (hψ_ex i).choose_spec.2.2 t
  let χ : Fin d → (Fin d → ℝ) → ℝ := fun i t ↦
    ∏ j ∈ Finset.univ.erase i,
      Real.smoothTransition ((w j ^ 2 - t j ^ 2) / (w j ^ 2 - a j ^ 2))
  have hχ_cd (i : Fin d) : ContDiff ℝ ∞ (χ i) :=
    contDiff_prod fun j _ ↦
      contDiff_smoothBoxFactor.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j)
  have hχ_bd (i : Fin d) (t : Fin d → ℝ) : 0 ≤ χ i t ∧ χ i t ≤ 1 := by
    refine ⟨Finset.prod_nonneg fun j _ ↦ Real.smoothTransition.nonneg _,
      Finset.prod_le_one₀ (fun j _ ↦ Real.smoothTransition.nonneg _)
        (fun j _ ↦ Real.smoothTransition.le_one _)⟩
  have hχ_one (i : Fin d) {t : Fin d → ℝ} (ht : ∀ j, j ≠ i → |t j| ≤ a j) :
      χ i t = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ Real.smoothTransition.one_of_one_le ?_
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have hwaj : 0 < w j ^ 2 - a j ^ 2 := by nlinarith [hr, ha j, haw j]
    rw [one_le_div hwaj]
    have hsq : t j ^ 2 ≤ a j ^ 2 := by nlinarith [abs_le.1 (ht j hji)]
    linarith
  have hχ_zero (i : Fin d) {t : Fin d → ℝ} {k : Fin d} (hki : k ≠ i) (hk : w k ≤ |t k|) :
      χ i t = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩) ?_
    refine Real.smoothTransition.zero_of_nonpos ?_
    have hwaj : 0 < w k ^ 2 - a k ^ 2 := by nlinarith [hr, ha k, haw k]
    apply div_nonpos_of_nonpos_of_nonneg _ hwaj.le
    have hsq : w k ^ 2 ≤ t k ^ 2 := by
      rw [← sq_abs (t k)]; exact sq_le_sq' (by linarith [hr, ha k, haw k]) hk
    linarith
  have hstep (i : Fin d) :
      ∃ Φᵢ : (Fin d → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin d → ℝ)⟯
        (Fin d → ℝ),
      ∀ t : Fin d → ℝ,
        Φᵢ t = Function.update t i (t i + χ i t * (ψ i (t i) - t i)) := by
    let F : (Fin d → ℝ) → (Fin d → ℝ) := fun t ↦
      Function.update t i (t i + χ i t * (ψ i (t i) - t i))
    have hF_coord (t : Fin d → ℝ) (j : Fin d) :
        F t j = if j = i then t i + χ i t * (ψ i (t i) - t i) else t j := by
      by_cases hji : j = i
      · subst hji; simp [F]
      · simp [F, hji]
    have hF_cd : ContDiff ℝ ∞ F := by
      rw [contDiff_pi]; intro j
      by_cases hji : j = i
      · subst hji
        simp only [hF_coord, ↓reduceIte]
        have hψcd : ContDiff ℝ ∞ (fun t : Fin d → ℝ ↦ ψ j (t j)) :=
          (contMDiff_iff_contDiff.1 (ψ j).contMDiff).comp
            (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j)
        exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).add
          ((hχ_cd j).mul (hψcd.sub (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j)))
      · simp only [hF_coord, hji, ↓reduceIte]
        exact contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j
    have hχ_indep (t : Fin d → ℝ) (s : ℝ) : χ i (Function.update t i s) = χ i t := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      rw [Function.update_of_ne hji]
    let g₁ (lam s : ℝ) : ℝ := s + lam * (ψ i s - s)
    have hg₁_deriv (lam : ℝ) (_ : lam ∈ Icc 0 1) (s : ℝ) :
        HasDerivAt (g₁ lam) (1 + lam * (deriv (ψ i) s - 1)) s := by
      have hψd : HasDerivAt (ψ i) (deriv (ψ i) s) s :=
        ((contMDiff_iff_contDiff.1 (ψ i).contMDiff).differentiable (by simp) s).hasDerivAt
      convert (hasDerivAt_id s).add ((hψd.sub (hasDerivAt_id s)).const_mul lam) using 1
      funext y; rfl
    have hg₁_mono (lam : ℝ) (hlam : lam ∈ Icc 0 1) : StrictMono (g₁ lam) := by
      refine strictMono_of_deriv_pos fun s ↦ ?_
      rw [(hg₁_deriv lam hlam s).deriv]
      have hmin : r / a i ≤ 1 := (div_le_one (hr.trans (ha i))).2 (ha i).le
      have hpos : 0 < r / a i := div_pos hr (hr.trans (ha i))
      nlinarith [hlam.1, hlam.2, hψ_deriv i s]
    have hg₁_surj (lam : ℝ) (hlam : lam ∈ Icc 0 1) :
        Function.Surjective (g₁ lam) := fun y ↦ by
      let M : ℝ := max |y| (w i)
      have hMw : w i ≤ M := le_max_right _ _
      have hM0 : 0 ≤ M := (hr.trans (ha i) |>.trans (haw i)).le.trans hMw
      have hneg : g₁ lam (-M) = -M := by
        dsimp [g₁]; rw [hψ_out i (by rw [abs_neg, abs_of_nonneg hM0]; exact hMw)]; ring
      have hpos : g₁ lam M = M := by
        dsimp [g₁]; rw [hψ_out i (by rw [abs_of_nonneg hM0]; exact hMw)]; ring
      have hcont : Continuous (g₁ lam) :=
        continuous_iff_continuousAt.2 fun s ↦ (hg₁_deriv lam hlam s).continuousAt
      have hiv := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn
        (show y ∈ Icc (g₁ lam (-M)) (g₁ lam M) from
          ⟨by linarith [neg_le_abs y, le_max_left |y| (w i)],
            by linarith [le_abs_self y, le_max_left |y| (w i)]⟩)
      obtain ⟨s, -, hs⟩ := hiv
      exact ⟨s, hs⟩
    have hF_inj : Function.Injective F := fun t₁ t₂ heq ↦ by
      have hcoord (j : Fin d) (hji : j ≠ i) : t₁ j = t₂ j := by
        simpa [hF_coord, hji] using congrArg (· j) heq
      have hχeq : χ i t₁ = χ i t₂ :=
        Finset.prod_congr rfl fun j hj ↦ by rw [hcoord j (Finset.mem_erase.1 hj).1]
      have h_i := congrArg (· i) heq
      simp only [hF_coord, ↓reduceIte] at h_i
      have heqs : t₁ i = t₂ i := (hg₁_mono (χ i t₁) (hχ_bd i t₁)).injective (by
        dsimp [g₁]; rwa [← hχeq] at h_i)
      ext j
      by_cases hji : j = i
      · exact hji ▸ heqs
      · exact hcoord j hji
    have hF_surj : Function.Surjective F := fun y ↦ by
      obtain ⟨s, hs⟩ := hg₁_surj (χ i y) (hχ_bd i y) (y i)
      refine ⟨Function.update y i s, ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp only [hF_coord, ↓reduceIte, Function.update_self, hχ_indep]; exact hs
      · simp [hF_coord, hji]
    let eF : (Fin d → ℝ) ≃ (Fin d → ℝ) := Equiv.ofBijective F ⟨hF_inj, hF_surj⟩
    let W₀ : ℝ := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ w + 1
    have hW₀ : 0 < W₀ := by
      have := Finset.le_sup' w (Finset.mem_univ i); linarith [hr, ha i, haw i]
    have hF_out {t : Fin d → ℝ} (ht : t ∉ ball 0 W₀) : F t = t := by
      have hnorm : W₀ ≤ ‖t‖ := by simpa [mem_ball_zero_iff, not_lt] using ht
      have hlt : ∃ k : Fin d, w k ≤ |t k| := by
        by_contra hall; push Not at hall
        let m : ℝ := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ w
        have hm0 : 0 ≤ m := (hr.trans (ha i) |>.trans (haw i)).le.trans
          (Finset.le_sup' w (Finset.mem_univ i))
        have hle : ‖t‖ ≤ m := (pi_norm_le_iff_of_nonneg hm0).2 fun k ↦
          (hall k).le.trans (Finset.le_sup' w (Finset.mem_univ k))
        linarith
      obtain ⟨k, hk⟩ := hlt
      ext j
      by_cases hji : j = i
      · subst hji; simp only [hF_coord, ↓reduceIte]
        by_cases hkj : k = j
        · subst hkj; rw [hψ_out k hk]; ring
        · rw [hχ_zero j hkj hk, zero_mul, add_zero]
      · simp [hF_coord, hji]
    have heF_out {y : Fin d → ℝ} (hy : y ∉ ball 0 W₀) : eF.symm y = y := by
      apply eF.injective; rw [eF.apply_symm_apply]; exact (hF_out hy).symm
    have heF_symm_cont : Continuous eF.symm := by
      let K : Set (Fin d → ℝ) := closedBall 0 (W₀ + 1)
      have hKc : IsCompact K := isCompact_closedBall 0 (W₀ + 1)
      have hnotball {z : Fin d → ℝ} (hz : z ∉ K) : z ∉ ball 0 W₀ := fun hb ↦
        hz (ball_subset_closedBall (ball_subset_ball (by linarith) hb))
      have heF_in : MapsTo eF.symm K K := fun y hy ↦ by
        by_contra hnot
        have h1 : y = eF.symm y := (eF.apply_symm_apply y).symm.trans (hF_out (hnotball hnot))
        exact hnot (h1 ▸ hy)
      have hF_maps : MapsTo F K K := fun t ht ↦ by
        by_cases hball : t ∈ ball 0 W₀
        · by_contra hnot
          have ht_eq : t = F t := (eF.symm_apply_apply t).symm.trans (heF_out (hnotball hnot))
          exact hnot (ht_eq ▸ ht)
        · rw [hF_out hball]; exact ht
      let eK : K ≃ K :=
        { toFun := fun t ↦ ⟨F t.1, hF_maps t.2⟩
          invFun := fun y ↦ ⟨eF.symm y.1, heF_in y.2⟩
          left_inv := fun t ↦ Subtype.ext (eF.symm_apply_apply t.1)
          right_inv := fun y ↦ Subtype.ext (eF.apply_symm_apply y.1) }
      have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
      have heK_symm_cont : Continuous eK.symm :=
        ((hF_cd.continuous.comp continuous_subtype_val).subtype_mk
          _).continuous_symm_of_equiv_compact_to_t2
      rw [continuous_iff_continuousAt]; intro y
      rcases em (y ∈ ball 0 (W₀ + 1)) with hyb | hyb
      · have hsub : ball (0 : Fin d → ℝ) (W₀ + 1) ⊆ K := ball_subset_closedBall
        have hcontOn : ContinuousOn eF.symm K := fun z hz ↦ by
          rw [continuousWithinAt_iff_continuousAt_domRestrict _ hz]
          exact (continuous_subtype_val.comp heK_symm_cont).continuousAt (x := (⟨z, hz⟩ : K))
        exact hcontOn.continuousAt (mem_nhds_iff.2 ⟨ball 0 (W₀ + 1), hsub, isOpen_ball, hyb⟩)
      · have hyc : y ∉ closedBall (0 : Fin d → ℝ) W₀ := fun hc ↦
          hyb (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hc).trans_lt (by linarith)))
        refine continuousAt_id.congr ?_
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hyc] with z hz
        exact (heF_out fun hb ↦ hz (ball_subset_closedBall hb)).symm
    let H : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
      { toEquiv := eF, continuous_toFun := hF_cd.continuous, continuous_invFun := heF_symm_cont }
    have hH_cd : ContDiff ℝ ∞ (⇑H) := hF_cd
    have hH_deriv (t : (Fin d → ℝ)) : ∃ L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ),
        HasFDerivAt (⇑H) (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) t := by
      let proj (k : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
      let g_χ : (Fin d → ℝ) →L[ℝ] ℝ := fderiv ℝ (χ i) t
      have hg_χ : HasFDerivAt (χ i) g_χ t :=
        ((hχ_cd i).differentiable (by simp) t).hasFDerivAt
      have hψd : HasDerivAt (ψ i) (deriv (ψ i) (t i)) (t i) :=
        ((contMDiff_iff_contDiff.mp (ψ i).contMDiff).differentiable (by simp) (t i)).hasDerivAt
      have hψf : HasFDerivAt (fun x : Fin d → ℝ ↦ ψ i (x i))
          ((deriv (ψ i) (t i)) • proj i) t :=
        hψd.comp_hasFDerivAt t (proj i).hasFDerivAt
      let α : ℝ := 1 + χ i t * (deriv (ψ i) (t i) - 1)
      have hα_pos : 0 < α := by
        have hmin : r / a i ≤ 1 := (div_le_one (hr.trans (ha i))).2 (ha i).le
        have hpos : 0 < r / a i := div_pos hr (hr.trans (ha i))
        have hbd := hχ_bd i t; nlinarith [hψ_deriv i (t i)]
      have hg_χ_single : g_χ (Pi.single i 1) = 0 := by
        have hconst : (fun s : ℝ ↦ χ i (t + s • Pi.single i 1)) = fun _ ↦ χ i t := by
          funext s
          have heq : t + s • Pi.single i 1 = Function.update t i (t i + s) := by
            ext j; by_cases hji : j = i <;> simp [hji]
          rw [heq, hχ_indep]
        have hd1 : HasDerivAt (fun s : ℝ ↦ χ i (t + s • Pi.single i 1))
            (g_χ (Pi.single i 1)) 0 := by
          have hlin : HasDerivAt (fun s : ℝ ↦ t + s • Pi.single i 1) (Pi.single i 1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add t
          have hg_χ₀ : HasFDerivAt (χ i) g_χ (t + (0 : ℝ) • Pi.single i 1) := by
            simpa using hg_χ
          exact hg_χ₀.comp_hasDerivAt 0 hlin
        rw [hconst] at hd1
        exact hd1.unique (hasDerivAt_const 0 _)
      let upd₀ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
        ContinuousLinearMap.id ℝ (Fin d → ℝ) - (proj i).smulRight (Pi.single i 1)
      have hupd₀_eq (v : Fin d → ℝ) : upd₀ v = Function.update v i 0 := by
        ext j; by_cases hji : j = i <;> simp [upd₀, proj, hji]
      have hg_χ_upd (v : Fin d → ℝ) : g_χ v = g_χ (upd₀ v) := by
        have hv : v = v i • Pi.single i 1 + upd₀ v := by
          ext j; by_cases hji : j = i <;> simp [upd₀, proj, hji]
        conv_lhs => rw [hv, map_add, map_smul, hg_χ_single, smul_zero, zero_add]
      let c_diff : ℝ := ψ i (t i) - t i
      let L_fun : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
        ContinuousLinearMap.id ℝ (Fin d → ℝ) +
          ((α - 1) • proj i + c_diff • (g_χ.comp upd₀)).smulRight (Pi.single i 1)
      let L_inv_fun : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
        ContinuousLinearMap.id ℝ (Fin d → ℝ) +
          ((α⁻¹ - 1) • proj i - (α⁻¹ * c_diff) • (g_χ.comp upd₀)).smulRight
            (Pi.single i 1)
      have hL_apply (v : Fin d → ℝ) (j : Fin d) :
          L_fun v j = if j = i then α * v i + c_diff * g_χ (upd₀ v) else v j := by
        by_cases hji : j = i
        · subst hji; simp [L_fun, proj]; ring
        · simp [L_fun, hji]
      have hL_inv_apply (w : Fin d → ℝ) (j : Fin d) :
          L_inv_fun w j =
            if j = i then α⁻¹ * (w i - c_diff * g_χ (upd₀ w)) else w j := by
        by_cases hji : j = i
        · subst hji; simp [L_inv_fun, proj]; ring
        · simp [L_inv_fun, hji]
      have hupd_L (v : Fin d → ℝ) : upd₀ (L_fun v) = upd₀ v := by
        ext j; rw [hupd₀_eq, hupd₀_eq]; by_cases hji : j = i
        · simp [hji]
        · simp [hji, hL_apply v j]
      have hupd_Linv (w : Fin d → ℝ) : upd₀ (L_inv_fun w) = upd₀ w := by
        ext j; rw [hupd₀_eq, hupd₀_eq]; by_cases hji : j = i
        · simp [hji]
        · simp [hji, hL_inv_apply w j]
      let L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
        { toLinearEquiv :=
            { toFun := L_fun, invFun := L_inv_fun
              left_inv := fun v ↦ by
                ext j; by_cases hji : j = i
                · subst hji
                  simp only [hL_inv_apply, ↓reduceIte, hupd_L, hL_apply, add_sub_cancel_right]
                  exact inv_mul_cancel_left₀ hα_pos.ne' (v j)
                · simp only [hL_inv_apply, hji, ↓reduceIte, hL_apply]
              right_inv := fun w ↦ by
                ext j; by_cases hji : j = i
                · subst hji
                  simp only [hL_apply, ↓reduceIte, hupd_Linv, hL_inv_apply]
                  rw [mul_inv_cancel_left₀ hα_pos.ne']; ring
                · simp only [hL_apply, hji, ↓reduceIte, hL_inv_apply]
              map_add' := L_fun.map_add, map_smul' := L_fun.map_smul }
          continuous_toFun := L_fun.continuous, continuous_invFun := L_inv_fun.continuous }
      refine ⟨L, ?_⟩
      have hpi : HasFDerivAt (fun x j ↦ H x j)
          (ContinuousLinearMap.pi fun j ↦
            (proj j).comp (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) t := by
        rw [hasFDerivAt_pi]; intro j
        by_cases hji : j = i
        · subst hji
          have hcoord_eq : (fun x ↦ H x j) =
              fun x ↦ x j + χ j x * (ψ j (x j) - x j) := funext fun x ↦ by
            change F x j = _; simp [hF_coord]
          rw [hcoord_eq]
          have hd_mul : HasFDerivAt (fun x ↦ χ j x * (ψ j (x j) - x j))
              (χ j t • ((deriv (ψ j) (t j) • proj j) - proj j) +
                (ψ j (t j) - t j) • g_χ) t :=
            hg_χ.mul (hψf.sub (proj j).hasFDerivAt)
          refine ((proj j).hasFDerivAt.add hd_mul).congr_fderiv ?_
          ext v
          change v j + (χ j t * (deriv (ψ j) (t j) * v j - v j) + c_diff * g_χ v) =
            proj j (L v)
          rw [ContinuousLinearMap.proj_apply]
          change _ = L_fun v j
          simp only [hL_apply, ↓reduceIte, ← hg_χ_upd v]; dsimp [α]; ring
        · have hcoord_eq : (fun x ↦ H x j) = fun x ↦ x j := funext fun x ↦ by
            change F x j = _; simp [hF_coord, hji]
          rw [hcoord_eq]
          refine (proj j).hasFDerivAt.congr_fderiv ?_
          ext v; rw [ContinuousLinearMap.proj_apply]
          change proj j v = L_fun v j
          simp only [hL_apply, hji, ↓reduceIte]; rfl
      exact hpi.congr_fderiv (by ext v j; rfl)
    choose L_fn hL_fn using hH_deriv
    let Φᵢ : (Fin d → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin d → ℝ)⟯
        (Fin d → ℝ) :=
      { toEquiv := H.toEquiv
        contMDiff_toFun := contMDiff_iff_contDiff.2 hH_cd
        contMDiff_invFun := contMDiff_iff_contDiff.2 (H.contDiff_symm hL_fn hH_cd) }
    exact ⟨Φᵢ, fun _ ↦ rfl⟩
  choose Φi hΦi using hstep
  let foldC : List (Fin d) →
      (Fin d → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin d → ℝ)⟯
        (Fin d → ℝ) :=
    fun l ↦ l.foldr (fun i acc ↦ (Φi i).trans acc)
      (Diffeomorph.refl 𝓘(ℝ, Fin d → ℝ) _ ∞)
  let G_coord := foldC (List.finRange d)
  let Φ_E : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    { toFun := fun p ↦ c + b.equivFunL.symm (G_coord (b.equivFunL (p - c)))
      invFun := fun p ↦ c + b.equivFunL.symm (G_coord.symm (b.equivFunL (p - c)))
      left_inv := fun p ↦ by
        dsimp only; rw [add_sub_cancel_left, b.equivFunL.apply_symm_apply, G_coord.symm_apply_apply,
          b.equivFunL.symm_apply_apply, add_sub_cancel]
      right_inv := fun p ↦ by
        dsimp only; rw [add_sub_cancel_left, b.equivFunL.apply_symm_apply, G_coord.apply_symm_apply,
          b.equivFunL.symm_apply_apply, add_sub_cancel]
      contMDiff_toFun := contMDiff_iff_contDiff.2 <|
        contDiff_const.add (b.equivFunL.symm.contDiff.comp
          ((contMDiff_iff_contDiff.mp G_coord.contMDiff).comp
            (b.equivFunL.contDiff.comp (contDiff_id.sub contDiff_const))))
      contMDiff_invFun := contMDiff_iff_contDiff.2 <|
        contDiff_const.add (b.equivFunL.symm.contDiff.comp
          ((contMDiff_iff_contDiff.mp G_coord.symm.contMDiff).comp
            (b.equivFunL.contDiff.comp (contDiff_id.sub contDiff_const)))) }
  have hΦi_out (i : Fin d) {t : Fin d → ℝ} (ht : ∃ k : Fin d, w k ≤ |t k|) :
      Φi i t = t := by
    rw [hΦi i t]; obtain ⟨k, hk⟩ := ht
    by_cases hki : k = i
    · subst hki; rw [hψ_out k hk, sub_self, mul_zero, add_zero, Function.update_eq_self]
    · rw [hχ_zero i hki hk, zero_mul, add_zero, Function.update_eq_self]
  have hfold_out (l : List (Fin d)) {t : Fin d → ℝ} (ht : ∃ k : Fin d, w k ≤ |t k|) :
      foldC l t = t := by
    induction l with
    | nil => rfl
    | cons i is ih => change foldC is (Φi i t) = t; rw [hΦi_out i ht, ih]
  have hΦi_in (i : Fin d) {t : Fin d → ℝ} (ht : ∀ j, |t j| ≤ a j) :
      Φi i t = Function.update t i ((r / a i) * t i) := by
    rw [hΦi i t, hχ_one i (fun j _ ↦ ht j), one_mul, hψ_in i (abs_le.1 (ht i)),
      add_sub_cancel]
  have hfold_in (l : List (Fin d)) (hl : l.Nodup) {t : Fin d → ℝ}
      (ht : ∀ j, |t j| ≤ a j) :
      foldC l t = fun j ↦ if j ∈ l then (r / a j) * t j else t j := by
    induction l generalizing t with
    | nil => simp [foldC]
    | cons i is ih =>
      rw [List.nodup_cons] at hl
      change foldC is (Φi i t) = _
      have ht' : ∀ j, |Φi i t j| ≤ a j := fun j ↦ by
        rw [hΦi_in i ht]
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self, abs_mul, abs_of_pos (div_pos hr (hr.trans (ha j)))]
          have hle1 : r / a j ≤ 1 := (div_le_one (hr.trans (ha j))).2 (ha j).le
          nlinarith [ht j, abs_nonneg (t j)]
        · rw [Function.update_of_ne hji]; exact ht j
      rw [ih hl.2 ht']; ext j; rw [hΦi_in i ht]
      by_cases hji : j = i
      · subst hji; simp [hl.1]
      · simp [hji]
  have hΦ_E_out : ∀ p ∉ closedCoordBox b c w, Φ_E p = p := fun p hp ↦ by
    have hnot : ∃ k : Fin d, w k ≤ |b.equivFun (p - c) k| := by
      by_contra hall; push Not at hall; exact hp fun i ↦ (hall i).le
    have heq : G_coord (b.equivFunL (p - c)) = b.equivFunL (p - c) :=
      hfold_out (List.finRange d) hnot
    change c + b.equivFunL.symm (G_coord (b.equivFunL (p - c))) = p
    rw [heq, b.equivFunL.symm_apply_apply, add_sub_cancel]
  have hΦ_E_in : ∀ p ∈ closedCoordBox b c a,
      Φ_E p = c + b.equivFunL.symm (fun i ↦ (r / a i) * b.equivFun (p - c) i) := fun p hp ↦ by
    have heq := hfold_in (List.finRange d) (List.nodup_finRange d) hp
    change c + b.equivFunL.symm ((foldC (List.finRange d)) (b.equivFun (p - c))) = _
    rw [heq]; congr 2; ext i; simp [List.mem_finRange]
  let R : ℝ := ∑ i : Fin d, max (w i) 0 * ‖b i‖ + 1
  have hR_out : ∀ p ∉ ball c R, Φ_E p = p := fun p hp ↦ by
    apply hΦ_E_out; intro hmem
    exact hp (mem_ball_iff_norm.2 <| (mem_closedBall_iff_norm.1
      (closedCoordBox_subset_closedBall b c w le_rfl hmem)).trans_lt (by linarith))
  exact ⟨Φ_E, hΦ_E_out, hΦ_E_in,
    fun o ↦ isOrientationPreserving_of_eqOn_compl_ball le_top hR_out o⟩

end BoxContraction

end Diffeomorph
