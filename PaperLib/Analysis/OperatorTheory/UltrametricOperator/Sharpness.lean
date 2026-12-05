/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorTheory.UltrametricOperator.Resolvent
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Topology.MetricSpace.Ultra.Pi

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Sharpness Counterexamples for Ultrametric Contraction Semigroups

Characterization of discrete contraction semigroups: necessity of every hypothesis in
`PaperLib.ContinuousLinearMap.opNorm_pow_le_one_iff_ball_invResolvent`:

- Trivially normed field counterexample on `WithAbs (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ)`
  and a weighted plane `ℚ × ℚ`.
- Boundary failure at `‖μ‖ = 1` over `ℂ_[p]` (`A = 1`, `μ = 1` and `μ = 1 + p`).
- Exterior failure at `‖μ‖ > 1` on `Fin 3 → ℂ_[p]` via the `3 × 3` nilpotent Jordan block.
- Non-contractive spectral-radius-`1` failure on `Fin 2 → ℂ_[p]` (`A ^ 2 = 1`, `‖A‖ = p > 1`,
  `gelfandRadius A = 1`).
- Archimedean failure over `ℂ` (`A = 1`).

## Main results

- `PaperLib.ContinuousLinearMap.exists_triviallyNormed_resolvent_bound_and_not_contraction`
- `PaperLib.ContinuousLinearMap.padic_boundary_invResolvent_failure`
- `PaperLib.ContinuousLinearMap.padic_jordan3_exterior_failure`
- `PaperLib.ContinuousLinearMap.padic_reflection_spectral_radius_one_failure`
- `PaperLib.ContinuousLinearMap.complex_archimedean_resolvent_failure`

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS 12 (1962), 69–85. DOI: `10.1007/BF02684276`.
* A. W. Ingleton, *The Hahn-Banach theorem for non-Archimedean-valued fields*,
  Proc. Cambridge Philos. Soc. 48 (1952), 41–45. DOI: `10.1017/S0305004100027353`.
* W. H. Schikhof, *Ultrametric Calculus*, Cambridge University Press, 1985.
  DOI: `10.1017/CBO9780511623844`.
* A. M. Robert, *A Course in p-adic Analysis*, Springer, 2000.
  DOI: `10.1007/978-1-4757-3254-2`.
-/

public section

open ContinuousLinearMap Filter Metric Topology

namespace PaperLib.ContinuousLinearMap

section TrivialNormCounterexample

/-- Auxiliary scalar type `ℚ` equipped with the trivial absolute value. -/
private abbrev TrivialRat : Type :=
  WithAbs (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ)

private lemma trivialRat_norm_zero_iff (q : TrivialRat) :
    ‖q‖ = @ite _ (q = 0) (Classical.propDecidable _) 0 1 := by
  classical
  change AbsoluteValue.trivial (WithAbs.equiv _ q) = _
  by_cases hq : q = 0
  · subst hq
    simp
  · have hq' : WithAbs.equiv (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ) q ≠ 0 := by
      simpa using hq
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq]
    exact AbsoluteValue.trivial_apply hq'

private lemma trivialRat_norm_eq_one {q : TrivialRat} (hq : q ≠ 0) : ‖q‖ = 1 := by
  classical
  rw [trivialRat_norm_zero_iff q]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hq

private instance instIsUltrametricDistTrivialRat : IsUltrametricDist TrivialRat := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y ↦ ?_
  by_cases hx : x = 0
  · subst hx; simp [norm_nonneg]
  · by_cases hy : y = 0
    · subst hy; simp [norm_nonneg]
    · by_cases hxy : x + y = 0
      · rw [hxy, norm_zero, trivialRat_norm_eq_one hx]
        exact le_max_of_le_left zero_le_one
      · rw [trivialRat_norm_eq_one hxy, trivialRat_norm_eq_one hx, trivialRat_norm_eq_one hy,
          max_self]

private lemma completeSpace_of_dist_ge_one {α : Type} [MetricSpace α]
    (hsep : ∀ x y : α, x ≠ y → 1 ≤ dist x y) :
    CompleteSpace α := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  refine ⟨u N, tendsto_atTop_nhds.mpr fun U hU _ ↦ ?_⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  have hlt : dist (u k) (u N) < 1 := hN k hk N le_rfl
  have heq : u k = u N := by
    by_contra hne
    exact not_lt_of_ge (hsep (u k) (u N) hne) hlt
  rwa [heq]

private instance instCompleteSpaceTrivialRat : CompleteSpace TrivialRat := by
  refine completeSpace_of_dist_ge_one fun x y hxy ↦ ?_
  rw [dist_eq_norm, trivialRat_norm_eq_one (sub_ne_zero.mpr hxy)]

/-- Auxiliary carrier for the trivially-valued counterexample: `TrivialRat × TrivialRat` equipped
with the weighted ultrametric norm `‖(x₁, x₂)‖ = max |x₁| (2 * |x₂|)`. -/
@[ext]
private structure TrivialWeightedPlane where
  fst : TrivialRat
  snd : TrivialRat

private instance instZeroTrivialWeightedPlane : Zero TrivialWeightedPlane := ⟨⟨0, 0⟩⟩

private instance instAddTrivialWeightedPlane : Add TrivialWeightedPlane :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

private instance instNegTrivialWeightedPlane : Neg TrivialWeightedPlane :=
  ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

private instance instSubTrivialWeightedPlane : Sub TrivialWeightedPlane :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

private lemma trivialWeightedPlane_zero_fst : (0 : TrivialWeightedPlane).fst = 0 := rfl

private lemma trivialWeightedPlane_zero_snd : (0 : TrivialWeightedPlane).snd = 0 := rfl

private lemma trivialWeightedPlane_add_fst (x y : TrivialWeightedPlane) :
    (x + y).fst = x.fst + y.fst := rfl

private lemma trivialWeightedPlane_add_snd (x y : TrivialWeightedPlane) :
    (x + y).snd = x.snd + y.snd := rfl

private lemma trivialWeightedPlane_neg_fst (x : TrivialWeightedPlane) : (-x).fst = -x.fst := rfl

private lemma trivialWeightedPlane_neg_snd (x : TrivialWeightedPlane) : (-x).snd = -x.snd := rfl

private lemma trivialWeightedPlane_sub_fst (x y : TrivialWeightedPlane) :
    (x - y).fst = x.fst - y.fst := rfl

private lemma trivialWeightedPlane_sub_snd (x y : TrivialWeightedPlane) :
    (x - y).snd = x.snd - y.snd := rfl

private instance instAddCommGroupTrivialWeightedPlane : AddCommGroup TrivialWeightedPlane where
  add_assoc x y z := by
    ext <;> simp only [trivialWeightedPlane_add_fst, trivialWeightedPlane_add_snd, add_assoc]
  zero_add x := by
    ext <;> simp only [trivialWeightedPlane_add_fst, trivialWeightedPlane_add_snd,
      trivialWeightedPlane_zero_fst, trivialWeightedPlane_zero_snd, zero_add]
  add_zero x := by
    ext <;> simp only [trivialWeightedPlane_add_fst, trivialWeightedPlane_add_snd,
      trivialWeightedPlane_zero_fst, trivialWeightedPlane_zero_snd, add_zero]
  add_comm x y := by
    ext <;> simp only [trivialWeightedPlane_add_fst, trivialWeightedPlane_add_snd, add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by
    ext <;> simp only [trivialWeightedPlane_add_fst, trivialWeightedPlane_add_snd,
      trivialWeightedPlane_neg_fst, trivialWeightedPlane_neg_snd,
      trivialWeightedPlane_zero_fst, trivialWeightedPlane_zero_snd, neg_add_cancel]
  sub_eq_add_neg x y := by
    ext <;> simp only [trivialWeightedPlane_sub_fst, trivialWeightedPlane_sub_snd,
      trivialWeightedPlane_add_fst, trivialWeightedPlane_add_snd,
      trivialWeightedPlane_neg_fst, trivialWeightedPlane_neg_snd, sub_eq_add_neg]

private instance instSMulTrivialWeightedPlane : SMul TrivialRat TrivialWeightedPlane :=
  ⟨fun c x ↦ ⟨c * x.fst, c * x.snd⟩⟩

private lemma trivialWeightedPlane_smul_fst (c : TrivialRat) (x : TrivialWeightedPlane) :
    (c • x).fst = c * x.fst := rfl

private lemma trivialWeightedPlane_smul_snd (c : TrivialRat) (x : TrivialWeightedPlane) :
    (c • x).snd = c * x.snd := rfl

private instance instModuleTrivialWeightedPlane : Module TrivialRat TrivialWeightedPlane where
  one_smul x := by
    ext <;> simp only [trivialWeightedPlane_smul_fst, trivialWeightedPlane_smul_snd, one_mul]
  mul_smul c d x := by
    ext <;> simp only [trivialWeightedPlane_smul_fst, trivialWeightedPlane_smul_snd, mul_assoc]
  smul_zero c := by
    ext <;> simp only [trivialWeightedPlane_smul_fst, trivialWeightedPlane_smul_snd,
      trivialWeightedPlane_zero_fst, trivialWeightedPlane_zero_snd, mul_zero]
  smul_add c x y := by
    ext <;> simp only [trivialWeightedPlane_smul_fst, trivialWeightedPlane_smul_snd,
      trivialWeightedPlane_add_fst, trivialWeightedPlane_add_snd, mul_add]
  add_smul c d x := by
    ext <;> simp only [trivialWeightedPlane_smul_fst, trivialWeightedPlane_smul_snd,
      trivialWeightedPlane_add_fst, trivialWeightedPlane_add_snd, add_mul]
  zero_smul x := by
    ext <;> simp only [trivialWeightedPlane_smul_fst, trivialWeightedPlane_smul_snd,
      trivialWeightedPlane_zero_fst, trivialWeightedPlane_zero_snd, zero_mul]

private noncomputable instance instNormTrivialWeightedPlane : Norm TrivialWeightedPlane where
  norm x := max ‖x.fst‖ (2 * ‖x.snd‖)

private lemma trivialWeightedPlane_norm_eq (x : TrivialWeightedPlane) :
    ‖x‖ = max ‖x.fst‖ (2 * ‖x.snd‖) :=
  rfl

private theorem trivialWeightedPlaneCore :
    NormedSpace.Core TrivialRat TrivialWeightedPlane where
  norm_nonneg x := by
    rw [trivialWeightedPlane_norm_eq]
    exact le_max_of_le_left (norm_nonneg _)
  norm_smul c x := by
    rw [trivialWeightedPlane_norm_eq, trivialWeightedPlane_norm_eq, trivialWeightedPlane_smul_fst,
      trivialWeightedPlane_smul_snd, norm_mul, norm_mul, ← mul_assoc, mul_comm 2 ‖c‖, mul_assoc,
      ← mul_max_of_nonneg _ _ (norm_nonneg c)]
  norm_triangle x y := by
    rw [trivialWeightedPlane_norm_eq, trivialWeightedPlane_norm_eq, trivialWeightedPlane_norm_eq,
      trivialWeightedPlane_add_fst, trivialWeightedPlane_add_snd]
    exact max_le
      ((norm_add_le x.fst y.fst).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (by
        calc
          2 * ‖x.snd + y.snd‖ ≤ 2 * (‖x.snd‖ + ‖y.snd‖) := by
            gcongr; exact norm_add_le _ _
          _ = 2 * ‖x.snd‖ + 2 * ‖y.snd‖ := mul_add 2 _ _
          _ ≤ max ‖x.fst‖ (2 * ‖x.snd‖) + max ‖y.fst‖ (2 * ‖y.snd‖) :=
            add_le_add (le_max_right _ _) (le_max_right _ _))
  norm_eq_zero_iff x := by
    rw [trivialWeightedPlane_norm_eq]
    constructor
    · intro h
      have h1 : ‖x.fst‖ ≤ 0 := h ▸ le_max_left _ _
      have h2 : 2 * ‖x.snd‖ ≤ 0 := h ▸ le_max_right _ _
      ext
      · exact norm_le_zero_iff.mp h1
      · exact norm_le_zero_iff.mp (by linarith)
    · intro h
      subst h
      simp [trivialWeightedPlane_zero_fst, trivialWeightedPlane_zero_snd]

private noncomputable instance instNormedAddCommGroupTrivialWeightedPlane :
    NormedAddCommGroup TrivialWeightedPlane :=
  NormedAddCommGroup.ofCore trivialWeightedPlaneCore

private noncomputable instance instNormedSpaceTrivialWeightedPlane :
    NormedSpace TrivialRat TrivialWeightedPlane :=
  NormedSpace.ofCore trivialWeightedPlaneCore

private instance instIsUltrametricDistTrivialWeightedPlane :
    IsUltrametricDist TrivialWeightedPlane := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y ↦ ?_
  rw [trivialWeightedPlane_norm_eq, trivialWeightedPlane_norm_eq, trivialWeightedPlane_norm_eq,
    trivialWeightedPlane_add_fst, trivialWeightedPlane_add_snd]
  refine max_le ?_ ?_
  · exact (IsUltrametricDist.norm_add_le_max x.fst y.fst).trans
      (max_le_max (le_max_left _ _) (le_max_left _ _))
  · calc
      2 * ‖x.snd + y.snd‖ ≤ 2 * max ‖x.snd‖ ‖y.snd‖ := by
        gcongr; exact IsUltrametricDist.norm_add_le_max _ _
      _ = max (2 * ‖x.snd‖) (2 * ‖y.snd‖) := mul_max_of_nonneg _ _ (by norm_num)
      _ ≤ max (max ‖x.fst‖ (2 * ‖x.snd‖)) (max ‖y.fst‖ (2 * ‖y.snd‖)) :=
        max_le_max (le_max_right _ _) (le_max_right _ _)

private instance instCompleteSpaceTrivialWeightedPlane : CompleteSpace TrivialWeightedPlane := by
  refine completeSpace_of_dist_ge_one fun x y hxy ↦ ?_
  rw [dist_eq_norm, trivialWeightedPlane_norm_eq, trivialWeightedPlane_sub_fst,
    trivialWeightedPlane_sub_snd]
  by_cases h1 : x.fst - y.fst = 0
  · have h2 : x.snd - y.snd ≠ 0 := fun h2z ↦ by
      apply hxy
      ext
      · exact sub_eq_zero.mp h1
      · exact sub_eq_zero.mp h2z
    rw [trivialRat_norm_eq_one h2]
    exact le_max_of_le_right (by norm_num)
  · rw [trivialRat_norm_eq_one h1]
    exact le_max_of_le_left le_rfl

/-- **Necessity of nontrivial valuation**: over a complete trivially normed ultrametric field `K`
(`TrivialRat`), there exist a complete ultrametric Banach space `E` and a continuous linear map
`A : E →L[K] E` such that for every `0 < r ≤ 1` and every `μ ∈ Metric.ball 0 r`, `1 - μ • A` is
invertible with `(Ring.inverse (1 - μ • A) - 1) ^ k` bounded by `‖μ‖ ^ k` (`‖·‖ ≤ ‖μ‖ ^ k * ‖x‖`)
for all `k ≥ 1`, yet the operator-norm infimum `sInf {C : ℝ | 0 ≤ C ∧ ∀ x, ‖A x‖ ≤ C * ‖x‖}`
equals `2 > 1`. -/
theorem exists_triviallyNormed_resolvent_bound_and_not_contraction :
    ∃ (K : Type) (_ : NormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace K E)
      (_ : CompleteSpace E) (_ : IsUltrametricDist E) (A : E →L[K] E),
      (∀ r : ℝ, 0 < r → r ≤ 1 →
        ∀ μ ∈ Metric.ball (0 : K) r,
          IsUnit (1 - μ • A) ∧
            ∀ k : ℕ, 1 ≤ k →
              ∀ x : E, ‖((Ring.inverse (1 - μ • A) - 1) ^ k) x‖ ≤ ‖μ‖ ^ k * ‖x‖) ∧
      sInf {C : ℝ | 0 ≤ C ∧ ∀ x : E, ‖A x‖ ≤ C * ‖x‖} = 2 := by
  let A_lin : TrivialWeightedPlane →ₗ[TrivialRat] TrivialWeightedPlane :=
    { toFun := fun x ↦ ⟨0, x.fst⟩
      map_add' := fun x y ↦ by
        ext
        · simp [trivialWeightedPlane_add_fst]
        · simp [trivialWeightedPlane_add_snd, trivialWeightedPlane_add_fst]
      map_smul' := fun c x ↦ by
        ext
        · simp [trivialWeightedPlane_smul_fst]
        · simp [trivialWeightedPlane_smul_snd, trivialWeightedPlane_smul_fst] }
  have hA_bound : ∀ x : TrivialWeightedPlane, ‖A_lin x‖ ≤ 2 * ‖x‖ := by
    intro x
    change max ‖(0 : TrivialRat)‖ (2 * ‖x.fst‖) ≤ 2 * max ‖x.fst‖ (2 * ‖x.snd‖)
    rw [norm_zero, max_eq_right (mul_nonneg (by norm_num) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  let A : TrivialWeightedPlane →L[TrivialRat] TrivialWeightedPlane :=
    A_lin.mkContinuous 2 hA_bound
  refine ⟨TrivialRat, inferInstance, inferInstance, inferInstance, TrivialWeightedPlane,
    inferInstance, inferInstance, inferInstance, inferInstance, A, ?_, ?_⟩
  · intro r _ _ μ hμ
    rw [Metric.mem_ball, dist_zero_right] at hμ
    have hμ0 : μ = 0 := by
      by_contra hne
      rw [trivialRat_norm_eq_one hne] at hμ
      linarith
    subst hμ0
    refine ⟨by simp, fun k hk x ↦ ?_⟩
    have hzero : (Ring.inverse (1 - (0 : TrivialRat) • A) - 1) ^ k = 0 := by
      rw [zero_smul, sub_zero, Ring.inverse_one, sub_self, zero_pow (by omega : k ≠ 0)]
    rw [hzero, zero_apply, norm_zero]
    positivity
  · refine le_antisymm (csInf_le ⟨0, fun _ hC ↦ hC.1⟩ ⟨by norm_num, hA_bound⟩) ?_
    refine le_csInf ⟨2, by norm_num, hA_bound⟩ fun C ⟨_, hCx⟩ ↦ ?_
    have h := hCx ⟨1, 0⟩
    have hL : ‖A ⟨1, 0⟩‖ = 2 := by
      change max ‖(0 : TrivialRat)‖ (2 * ‖(1 : TrivialRat)‖) = 2
      rw [norm_zero, norm_one, mul_one]
      norm_num
    have hR : ‖(⟨1, 0⟩ : TrivialWeightedPlane)‖ = 1 := by
      change max ‖(1 : TrivialRat)‖ (2 * ‖(0 : TrivialRat)‖) = 1
      rw [norm_one, norm_zero, mul_zero]
      norm_num
    rw [hL, hR, mul_one] at h
    exact h

end TrivialNormCounterexample

section PadicAndComplexSharpness

open scoped Matrix

private noncomputable def finMatOp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {d : ℕ} (M : Matrix (Fin d) (Fin d) 𝕜) : (Fin d → 𝕜) →L[𝕜] (Fin d → 𝕜) :=
  (Matrix.toLin' M).toContinuousLinearMap

private theorem finMatOp_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {d : ℕ} (M : Matrix (Fin d) (Fin d) 𝕜) (x : Fin d → 𝕜) :
    finMatOp M x = M *ᵥ x :=
  LinearMap.coe_toContinuousLinearMap' (Matrix.toLin' M) ▸ rfl

@[simp]
private theorem finMatOp_one {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {d : ℕ} :
    finMatOp (1 : Matrix (Fin d) (Fin d) 𝕜) = 1 := by
  ext x i
  simp [finMatOp_apply]

@[simp]
private theorem finMatOp_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {d : ℕ} :
    finMatOp (0 : Matrix (Fin d) (Fin d) 𝕜) = 0 := by
  ext x i
  simp [finMatOp_apply]

private theorem finMatOp_add {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {d : ℕ} (M N : Matrix (Fin d) (Fin d) 𝕜) :
    finMatOp (M + N) = finMatOp M + finMatOp N := by
  ext x i
  simp [finMatOp_apply, Matrix.add_mulVec]

private theorem finMatOp_sub {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {d : ℕ} (M N : Matrix (Fin d) (Fin d) 𝕜) :
    finMatOp (M - N) = finMatOp M - finMatOp N := by
  ext x i
  simp [finMatOp_apply, Matrix.sub_mulVec]

private theorem finMatOp_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {d : ℕ} (c : 𝕜) (M : Matrix (Fin d) (Fin d) 𝕜) :
    finMatOp (c • M) = c • finMatOp M := by
  ext x i
  simp [finMatOp_apply, Matrix.smul_mulVec]

private theorem finMatOp_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {d : ℕ} (M N : Matrix (Fin d) (Fin d) 𝕜) :
    finMatOp (M * N) = finMatOp M * finMatOp N := by
  ext x i
  simp [finMatOp_apply, Matrix.mulVec_mulVec]

private theorem finMatOp_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {d : ℕ} (M : Matrix (Fin d) (Fin d) 𝕜) (k : ℕ) :
    finMatOp M ^ k = finMatOp (M ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ, ← finMatOp_mul]

private theorem opNorm_finMatOp_eq_sup {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsUltrametricDist 𝕜] [CompleteSpace 𝕜] {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) 𝕜) :
    ‖finMatOp M‖ =
      Finset.sup' Finset.univ (Finset.univ_nonempty (α := Fin d × Fin d))
        fun p ↦ ‖M p.1 p.2‖ := by
  let S : ℝ := Finset.sup' Finset.univ (Finset.univ_nonempty (α := Fin d × Fin d))
    fun p ↦ ‖M p.1 p.2‖
  have hS : 0 ≤ S :=
    (norm_nonneg (M 0 0)).trans (Finset.le_sup' (fun p : Fin d × Fin d ↦ ‖M p.1 p.2‖)
      (Finset.mem_univ (0, 0)))
  refine opNorm_eq_of_bounds hS (fun x ↦ ?_) fun N _ hNx ↦ ?_
  · have hmul_nn : 0 ≤ S * ‖x‖ := mul_nonneg hS (norm_nonneg x)
    have hsup : Finset.univ.sup (fun i : Fin d ↦ ‖finMatOp M x i‖₊) ≤ ⟨S * ‖x‖, hmul_nn⟩ := by
      refine Finset.sup_le fun i _ ↦ ?_
      change ‖finMatOp M x i‖ ≤ S * ‖x‖
      rw [finMatOp_apply, Matrix.mulVec, dotProduct]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hmul_nn fun j _ ↦ ?_
      rw [norm_mul]
      exact mul_le_mul
        (Finset.le_sup' (fun p : Fin d × Fin d ↦ ‖M p.1 p.2‖) (Finset.mem_univ (i, j)))
        (norm_le_pi_norm x j) (norm_nonneg _) hS
    rw [Pi.norm_def]
    exact NNReal.coe_le_coe.mpr hsup
  · refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
    let e : Fin d → 𝕜 := Pi.single p.2 1
    have he : ‖e‖ = 1 := by
      rw [Pi.norm_def]
      have hsup : (Finset.univ.sup fun i : Fin d ↦ ‖e i‖₊) = 1 := by
        refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
        · by_cases hi : i = p.2 <;> simp [e, hi]
        · exact le_trans (by simp [e])
            (Finset.le_sup (f := fun i : Fin d ↦ ‖e i‖₊) (Finset.mem_univ p.2))
      exact congrArg ((↑) : NNReal → ℝ) hsup
    have hcomp : ‖M p.1 p.2‖ ≤ ‖finMatOp M e‖ := by
      have hval : finMatOp M e p.1 = M p.1 p.2 := by
        rw [finMatOp_apply, Matrix.mulVec, dotProduct]
        simp [e, Pi.single_apply]
      rw [← hval]
      exact norm_le_pi_norm (finMatOp M e) p.1
    exact hcomp.trans <| (hNx e).trans_eq (by rw [he, mul_one])

private lemma norm_padicComplex_p (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have hp : ((p : ℚ_[p]) : ℂ_[p]) = (p : ℂ_[p]) := by simp
  rw [← hp, PadicComplex.norm_extends', Padic.norm_p]

/-- **Boundary failure at `‖μ‖ = 1` over `ℂ_[p]`**: for `A = 1` on `ℂ_[p]`, `‖A ^ m‖ = 1` for
all `m ≥ 1`, yet `1 ∉ invResolventDomain (1 : ℂ_[p] →L[ℂ_[p]] ℂ_[p])` (with `‖(1 : ℂ_[p])‖ = 1`),
and at `μ = 1 + p` (also satisfying `‖μ‖ = 1`) `1 - μ • 1` is invertible with
`‖invResolvent 1 μ - 1‖ = p > 1`. -/
theorem padic_boundary_invResolvent_failure (p : ℕ) [Fact p.Prime] :
    let A : ℂ_[p] →L[ℂ_[p]] ℂ_[p] := 1
    (∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ = 1) ∧
      ‖(1 : ℂ_[p])‖ = 1 ∧ (1 : ℂ_[p]) ∉ invResolventDomain A ∧
      ‖(1 + p : ℂ_[p])‖ = 1 ∧ (1 + p : ℂ_[p]) ∈ invResolventDomain A ∧
        ‖invResolvent A (1 + p) - 1‖ = (p : ℝ) ∧ 1 < ‖invResolvent A (1 + p) - 1‖ := by
  intro A
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := norm_padicComplex_p p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : ‖(p : ℂ_[p])‖ < ‖(1 : ℂ_[p])‖ := by
    rw [hp_norm, norm_one]
    exact inv_lt_one_of_one_lt₀ hp1
  have h1p_norm : ‖(1 + p : ℂ_[p])‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne']
    simpa [norm_one] using hlt.le
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hsub_eq : 1 - (1 + p : ℂ_[p]) • A = (-(p : ℂ_[p])) • (1 : ℂ_[p] →L[ℂ_[p]] ℂ_[p]) := by
    dsimp [A]
    refine ContinuousLinearMap.ext fun y ↦ ?_
    change y - (1 + p : ℂ_[p]) * y = -(p : ℂ_[p]) * y
    ring
  have hmul : (1 - (1 + p : ℂ_[p]) • A) *
      ((-(p : ℂ_[p])⁻¹) • (1 : ℂ_[p] →L[ℂ_[p]] ℂ_[p])) = 1 := by
    rw [hsub_eq]
    refine ContinuousLinearMap.ext fun y ↦ ?_
    change -(p : ℂ_[p]) * (-(p : ℂ_[p])⁻¹ * y) = y
    calc
      -(p : ℂ_[p]) * (-(p : ℂ_[p])⁻¹ * y) = (-(p : ℂ_[p]) * -(p : ℂ_[p])⁻¹) * y := by ring
      _ = y := by rw [neg_mul_neg, mul_inv_cancel₀ hp_ne, one_mul]
  have hmul_r : ((-(p : ℂ_[p])⁻¹) • (1 : ℂ_[p] →L[ℂ_[p]] ℂ_[p])) *
      (1 - (1 + p : ℂ_[p]) • A) = 1 := by
    rw [hsub_eq]
    refine ContinuousLinearMap.ext fun y ↦ ?_
    change -(p : ℂ_[p])⁻¹ * (-(p : ℂ_[p]) * y) = y
    calc
      -(p : ℂ_[p])⁻¹ * (-(p : ℂ_[p]) * y) = (-(p : ℂ_[p])⁻¹ * -(p : ℂ_[p])) * y := by ring
      _ = y := by rw [neg_mul_neg, inv_mul_cancel₀ hp_ne, one_mul]
  have hmem : (1 + p : ℂ_[p]) ∈ invResolventDomain A := by
    rw [mem_invResolventDomain_iff]
    exact ⟨⟨1 - (1 + p : ℂ_[p]) • A, (-(p : ℂ_[p])⁻¹) • 1, hmul, hmul_r⟩, rfl⟩
  have hR : invResolvent A (1 + p) = (-(p : ℂ_[p])⁻¹) • (1 : ℂ_[p] →L[ℂ_[p]] ℂ_[p]) := by
    calc
      invResolvent A (1 + p)
        = invResolvent A (1 + p) * ((1 - (1 + p : ℂ_[p]) • A) *
            ((-(p : ℂ_[p])⁻¹) • (1 : ℂ_[p] →L[ℂ_[p]] ℂ_[p]))) := by rw [hmul, mul_one]
      _ = (invResolvent A (1 + p) * (1 - (1 + p : ℂ_[p]) • A)) *
            ((-(p : ℂ_[p])⁻¹) • (1 : ℂ_[p] →L[ℂ_[p]] ℂ_[p])) := by rw [mul_assoc]
      _ = (-(p : ℂ_[p])⁻¹) • (1 : ℂ_[p] →L[ℂ_[p]] ℂ_[p]) := by
          rw [invResolvent_mul_one_sub_smul hmem, one_mul]
  have hRsub : invResolvent A (1 + p) - 1 =
      (-(1 + p : ℂ_[p]) / (p : ℂ_[p])) • (1 : ℂ_[p] →L[ℂ_[p]] ℂ_[p]) := by
    rw [hR]
    refine ContinuousLinearMap.ext fun y ↦ ?_
    change -(p : ℂ_[p])⁻¹ * y - y = (-(1 + p : ℂ_[p]) / (p : ℂ_[p])) * y
    field_simp [hp_ne]
    ring
  have hnorm_sub : ‖invResolvent A (1 + p) - 1‖ = (p : ℝ) := by
    rw [hRsub, norm_smul, norm_div, norm_neg, h1p_norm, hp_norm, one_div, inv_inv,
      one_def, norm_id, mul_one]
  refine ⟨fun m _ ↦ ?_, norm_one, ?_, h1p_norm, hmem, hnorm_sub, ?_⟩
  · have hpow1 : (1 : ℂ_[p] →L[ℂ_[p]] ℂ_[p]) ^ m = 1 := one_pow m
    change ‖(1 : ℂ_[p] →L[ℂ_[p]] ℂ_[p]) ^ m‖ = 1
    rw [hpow1, one_def, norm_id]
  · rw [mem_invResolventDomain_iff, one_smul, sub_self]
    exact not_isUnit_zero
  · rw [hnorm_sub]
    exact hp1

/-- **Exterior failure at `‖μ‖ > 1` on `Fin 3 → ℂ_[p]`**: the `3 × 3` nilpotent Jordan shift `N`
satisfies `N ^ 3 = 0` and `‖N ^ m‖ ≤ 1` for all `m ≥ 1`, and `μ ∈ invResolventDomain N` for every
`μ : ℂ_[p]` with `invResolvent N μ = 1 + μ • N + μ ^ 2 • N ^ 2`, yet at `μ = (p : ℂ_[p])⁻¹`
(`‖μ‖ = p > 1`) one has `‖invResolvent N μ - 1‖ = p ^ 2 > p = ‖μ‖`. -/
theorem padic_jordan3_exterior_failure (p : ℕ) [Fact p.Prime] :
    let M : Matrix (Fin 3) (Fin 3) ℂ_[p] :=
      Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0
    let N : (Fin 3 → ℂ_[p]) →L[ℂ_[p]] (Fin 3 → ℂ_[p]) := (Matrix.toLin' M).toContinuousLinearMap
    ‖N‖ = 1 ∧ ‖N ^ 2‖ = 1 ∧ (∀ m : ℕ, 3 ≤ m → N ^ m = 0) ∧
      (∀ m : ℕ, 1 ≤ m → ‖N ^ m‖ ≤ 1) ∧
      (∀ μ : ℂ_[p], μ ∈ invResolventDomain N ∧
        invResolvent N μ = 1 + μ • N + μ ^ 2 • N ^ 2) ∧
      let μ : ℂ_[p] := (p : ℂ_[p])⁻¹
      1 < ‖μ‖ ∧ ‖invResolvent N μ - 1‖ = (p : ℝ) ^ 2 ∧ ‖μ‖ < ‖invResolvent N μ - 1‖ := by
  intro M
  let N : (Fin 3 → ℂ_[p]) →L[ℂ_[p]] (Fin 3 → ℂ_[p]) := finMatOp M
  change ‖N‖ = 1 ∧ ‖N ^ 2‖ = 1 ∧ (∀ m : ℕ, 3 ≤ m → N ^ m = 0) ∧
    (∀ m : ℕ, 1 ≤ m → ‖N ^ m‖ ≤ 1) ∧
    (∀ μ : ℂ_[p], μ ∈ invResolventDomain N ∧
      invResolvent N μ = 1 + μ • N + μ ^ 2 • N ^ 2) ∧
    let μ : ℂ_[p] := (p : ℂ_[p])⁻¹
    1 < ‖μ‖ ∧ ‖invResolvent N μ - 1‖ = (p : ℝ) ^ 2 ∧ ‖μ‖ < ‖invResolvent N μ - 1‖
  have hM2 : M ^ 2 = Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 2 then 1 else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  have hM3 : M ^ 3 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, pow_succ, hM2, Matrix.mul_apply, Fin.sum_univ_three]
  have hN1 : ‖N‖ = 1 := by
    dsimp [N]
    rw [opNorm_finMatOp_eq_sup]
    refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) ?_
    · simp only [M, Matrix.of_apply]
      split_ifs <;> simp
    · exact le_trans (by simp [M])
        (Finset.le_sup' (fun q : Fin 3 × Fin 3 ↦ ‖M q.1 q.2‖)
          (Finset.mem_univ ((0 : Fin 3), (1 : Fin 3))))
  have hN2 : ‖N ^ 2‖ = 1 := by
    dsimp [N]
    rw [finMatOp_pow, opNorm_finMatOp_eq_sup]
    refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) ?_
    · rw [hM2, Matrix.of_apply]
      split_ifs <;> simp
    · exact le_trans (by simp [hM2])
        (Finset.le_sup' (fun q : Fin 3 × Fin 3 ↦ ‖(M ^ 2) q.1 q.2‖)
          (Finset.mem_univ ((0 : Fin 3), (2 : Fin 3))))
  have hN3 : ∀ m : ℕ, 3 ≤ m → N ^ m = 0 := by
    intro m hm
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 3 := ⟨m - 3, by omega⟩
    rw [pow_add]
    dsimp [N]
    rw [finMatOp_pow M 3, hM3, finMatOp_zero, mul_zero]
  have hNpow : ∀ m : ℕ, 1 ≤ m → ‖N ^ m‖ ≤ 1 := by
    intro m hm
    rcases Nat.lt_trichotomy m 2 with hm1 | rfl | hm2
    · have : m = 1 := by omega
      subst this
      simpa [pow_one] using hN1.le
    · exact hN2.le
    · rw [hN3 m hm2, norm_zero]
      exact zero_le_one
  have hInv : ∀ μ : ℂ_[p], μ ∈ invResolventDomain N ∧
      invResolvent N μ = 1 + μ • N + μ ^ 2 • N ^ 2 := by
    intro μ
    have hM_mul_l : (1 - μ • M) * (1 + μ • M + μ ^ 2 • M ^ 2) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, hM2, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
      ring
    have hM_mul_r : (1 + μ • M + μ ^ 2 • M ^ 2) * (1 - μ • M) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, hM2, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
      ring
    have hmul_left : (1 - μ • N) * (1 + μ • N + μ ^ 2 • N ^ 2) = 1 := by
      dsimp [N]
      rw [finMatOp_pow M 2, ← finMatOp_one (𝕜 := ℂ_[p]) (d := 3), ← finMatOp_smul μ M,
        ← finMatOp_smul (μ ^ 2) (M ^ 2), ← finMatOp_sub, ← finMatOp_add, ← finMatOp_add,
        ← finMatOp_mul, hM_mul_l]
    have hmul_right : (1 + μ • N + μ ^ 2 • N ^ 2) * (1 - μ • N) = 1 := by
      dsimp [N]
      rw [finMatOp_pow M 2, ← finMatOp_one (𝕜 := ℂ_[p]) (d := 3), ← finMatOp_smul μ M,
        ← finMatOp_smul (μ ^ 2) (M ^ 2), ← finMatOp_sub, ← finMatOp_add, ← finMatOp_add,
        ← finMatOp_mul, hM_mul_r]
    have hmem : μ ∈ invResolventDomain N := by
      rw [mem_invResolventDomain_iff]
      exact ⟨⟨1 - μ • N, 1 + μ • N + μ ^ 2 • N ^ 2, hmul_left, hmul_right⟩, rfl⟩
    have hR : invResolvent N μ = 1 + μ • N + μ ^ 2 • N ^ 2 := by
      calc
        invResolvent N μ
          = invResolvent N μ * ((1 - μ • N) * (1 + μ • N + μ ^ 2 • N ^ 2)) := by
            rw [hmul_left, mul_one]
        _ = (invResolvent N μ * (1 - μ • N)) * (1 + μ • N + μ ^ 2 • N ^ 2) := by rw [mul_assoc]
        _ = 1 + μ • N + μ ^ 2 • N ^ 2 := by
            rw [invResolvent_mul_one_sub_smul hmem, one_mul]
    exact ⟨hmem, hR⟩
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := norm_padicComplex_p p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let μ : ℂ_[p] := (p : ℂ_[p])⁻¹
  have hμ_norm : ‖μ‖ = (p : ℝ) := by
    simp [μ, hp_norm]
  have hRμ_sub : invResolvent N μ - 1 = μ • N + μ ^ 2 • N ^ 2 := by
    rw [(hInv μ).2]
    abel
  have hRμ_mat : invResolvent N μ - 1 = finMatOp (μ • M + μ ^ 2 • M ^ 2) := by
    rw [hRμ_sub]
    dsimp [N]
    rw [finMatOp_add, finMatOp_smul, finMatOp_pow, finMatOp_smul]
  have hRμ_norm : ‖invResolvent N μ - 1‖ = (p : ℝ) ^ 2 := by
    rw [hRμ_mat, opNorm_finMatOp_eq_sup]
    have hle_p2 : (p : ℝ) ≤ (p : ℝ) ^ 2 :=
      (le_mul_of_one_le_left (by positivity) hp1.le).trans_eq (sq (p : ℝ)).symm
    refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) ?_
    · rcases q with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [M, hM2, norm_pow, hμ_norm, hle_p2]
    · have h02 : (μ • M + μ ^ 2 • M ^ 2) 0 2 = μ ^ 2 := by
        simp [M, hM2]
      have hle := Finset.le_sup'
        (fun q : Fin 3 × Fin 3 ↦ ‖(μ • M + μ ^ 2 • M ^ 2) q.1 q.2‖)
        (Finset.mem_univ ((0 : Fin 3), (2 : Fin 3)))
      change (p : ℝ) ^ 2 ≤ Finset.univ.sup' _ _
      exact le_trans (by rw [h02, norm_pow, hμ_norm]) hle
  refine ⟨hN1, hN2, hN3, hNpow, hInv, ?_, hRμ_norm, ?_⟩
  · rw [hμ_norm]; exact hp1
  · rw [hμ_norm, hRμ_norm]
    exact lt_self_pow₀ hp1 (by norm_num)

/-- **Non-contractive spectral-radius-1 failure on `Fin 2 → ℂ_[p]`**: the reflection matrix
`A = [[0, p], [p⁻¹, 0]]` satisfies `A ^ 2 = 1`, `‖A‖ = p > 1`, and `gelfandRadius A = 1`, and
every `μ ∈ Metric.ball (0 : ℂ_[p]) 1` lies in `invResolventDomain A`, yet for every nonzero
`μ ∈ Metric.ball (0 : ℂ_[p]) 1` one has `‖invResolvent A μ - 1‖ = p * ‖μ‖ > ‖μ‖`. -/
theorem padic_reflection_spectral_radius_one_failure (p : ℕ) [Fact p.Prime] :
    let M : Matrix (Fin 2) (Fin 2) ℂ_[p] := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then (p : ℂ_[p]) else if i = 1 ∧ j = 0 then (p : ℂ_[p])⁻¹ else 0
    let A : (Fin 2 → ℂ_[p]) →L[ℂ_[p]] (Fin 2 → ℂ_[p]) := (Matrix.toLin' M).toContinuousLinearMap
    A ^ 2 = 1 ∧ ‖A‖ = (p : ℝ) ∧ 1 < ‖A‖ ∧ gelfandRadius A = 1 ∧
      (∀ μ ∈ Metric.ball (0 : ℂ_[p]) 1, μ ∈ invResolventDomain A ∧
        (μ ≠ 0 → ‖invResolvent A μ - 1‖ = (p : ℝ) * ‖μ‖ ∧
          ‖μ‖ < ‖invResolvent A μ - 1‖)) := by
  intro M
  let A : (Fin 2 → ℂ_[p]) →L[ℂ_[p]] (Fin 2 → ℂ_[p]) := finMatOp M
  change A ^ 2 = 1 ∧ ‖A‖ = (p : ℝ) ∧ 1 < ‖A‖ ∧ gelfandRadius A = 1 ∧
    (∀ μ ∈ Metric.ball (0 : ℂ_[p]) 1, μ ∈ invResolventDomain A ∧
      (μ ≠ 0 → ‖invResolvent A μ - 1‖ = (p : ℝ) * ‖μ‖ ∧
        ‖μ‖ < ‖invResolvent A μ - 1‖))
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := norm_padicComplex_p p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_inv_norm : ‖(p : ℂ_[p])⁻¹‖ = (p : ℝ) := by simp [hp_norm]
  have hM2 : M ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, pow_two, Matrix.mul_apply, hp_ne]
  have hA2 : A ^ 2 = 1 := by
    dsimp [A]
    rw [finMatOp_pow, hM2, finMatOp_one]
  have hAnorm : ‖A‖ = (p : ℝ) := by
    dsimp [A]
    rw [opNorm_finMatOp_eq_sup]
    refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) ?_
    · rcases q with ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · simp [M]
      · simpa [M, hp_norm] using (inv_le_one_of_one_le₀ hp1.le).trans hp1.le
      · simp [M, hp_inv_norm]
      · simp [M]
    · have h10 : M 1 0 = (p : ℂ_[p])⁻¹ := by simp [M]
      have hle := Finset.le_sup' (fun q : Fin 2 × Fin 2 ↦ ‖M q.1 q.2‖)
        (Finset.mem_univ ((1 : Fin 2), (0 : Fin 2)))
      change (p : ℝ) ≤ Finset.univ.sup' _ _
      exact le_trans (by rw [h10, hp_inv_norm]) hle
  have hA_even : ∀ n : ℕ, A ^ (2 * n) = 1 := fun n ↦ by
    rw [pow_mul, hA2, one_pow]
  have hA_gelfand : gelfandRadius A = 1 := by
    have hsub := tendsto_gelfandRadius A
    have hcomp := hsub.comp (strictMono_mul_left_of_pos (by norm_num : 0 < 2)).tendsto_atTop
    have heven : Tendsto (fun n : ℕ ↦ ‖A ^ (2 * n)‖ ^ ((2 * n : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
      have hfn : (fun n : ℕ ↦ ‖A ^ (2 * n)‖ ^ ((2 * n : ℕ) : ℝ)⁻¹) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n _
        rw [hA_even n, one_def, norm_id, Real.one_rpow]
      exact tendsto_const_nhds.congr' hfn.symm
    exact tendsto_nhds_unique hcomp heven
  have hball : ∀ μ ∈ Metric.ball (0 : ℂ_[p]) 1, μ ∈ invResolventDomain A ∧
      (μ ≠ 0 → ‖invResolvent A μ - 1‖ = (p : ℝ) * ‖μ‖ ∧
        ‖μ‖ < ‖invResolvent A μ - 1‖) := by
    intro μ hμ
    rw [Metric.mem_ball, dist_zero_right] at hμ
    have h1m_norm : ‖(1 - μ ^ 2 : ℂ_[p])‖ = 1 := by
      have hne : ‖(-μ ^ 2 : ℂ_[p])‖ ≠ ‖(1 : ℂ_[p])‖ := by
        rw [norm_neg, norm_pow, norm_one]
        exact (pow_lt_one₀ (norm_nonneg μ) hμ (by norm_num : 2 ≠ 0)).ne
      rw [sub_eq_add_neg, add_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne,
        norm_one, norm_neg, norm_pow]
      exact max_eq_right (pow_le_one₀ (norm_nonneg μ) hμ.le)
    have h1m_ne : (1 - μ ^ 2 : ℂ_[p]) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [h1m_norm]; exact one_ne_zero)
    have hM_mul_l : (1 - μ • M) * ((1 - μ ^ 2)⁻¹ • (1 + μ • M)) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Matrix.one_apply] <;>
        field_simp [h1m_ne, hp_ne] <;> ring
    have hM_mul_r : ((1 - μ ^ 2)⁻¹ • (1 + μ • M)) * (1 - μ • M) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Matrix.one_apply] <;>
        field_simp [h1m_ne, hp_ne] <;> ring
    have hprod_l : (1 - μ • A) * ((1 - μ ^ 2)⁻¹ • (1 + μ • A)) = 1 := by
      dsimp [A]
      rw [← finMatOp_one (𝕜 := ℂ_[p]) (d := 2), ← finMatOp_smul μ M, ← finMatOp_sub,
        ← finMatOp_add, ← finMatOp_smul (1 - μ ^ 2)⁻¹, ← finMatOp_mul, hM_mul_l]
    have hprod_r : ((1 - μ ^ 2)⁻¹ • (1 + μ • A)) * (1 - μ • A) = 1 := by
      dsimp [A]
      rw [← finMatOp_one (𝕜 := ℂ_[p]) (d := 2), ← finMatOp_smul μ M, ← finMatOp_sub,
        ← finMatOp_add, ← finMatOp_smul (1 - μ ^ 2)⁻¹, ← finMatOp_mul, hM_mul_r]
    have hmem : μ ∈ invResolventDomain A := by
      rw [mem_invResolventDomain_iff]
      exact ⟨⟨1 - μ • A, (1 - μ ^ 2)⁻¹ • (1 + μ • A), hprod_l, hprod_r⟩, rfl⟩
    have hR : invResolvent A μ = (1 - μ ^ 2)⁻¹ • (1 + μ • A) := by
      calc
        invResolvent A μ
          = invResolvent A μ * ((1 - μ • A) * ((1 - μ ^ 2)⁻¹ • (1 + μ • A))) := by
            rw [hprod_l, mul_one]
        _ = (invResolvent A μ * (1 - μ • A)) * ((1 - μ ^ 2)⁻¹ • (1 + μ • A)) := by rw [mul_assoc]
        _ = (1 - μ ^ 2)⁻¹ • (1 + μ • A) := by rw [invResolvent_mul_one_sub_smul hmem, one_mul]
    refine ⟨hmem, fun hμ0 ↦ ?_⟩
    have hRsub_mat : invResolvent A μ - 1 =
        finMatOp ((1 - μ ^ 2)⁻¹ • (μ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ_[p]) + μ • M)) := by
      rw [hR]
      dsimp [A]
      rw [← finMatOp_one (𝕜 := ℂ_[p]) (d := 2), ← finMatOp_smul μ M, ← finMatOp_add,
        ← finMatOp_smul (1 - μ ^ 2)⁻¹, ← finMatOp_sub]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M] <;> field_simp [h1m_ne] <;> ring
    have hRsub_norm : ‖invResolvent A μ - 1‖ = (p : ℝ) * ‖μ‖ := by
      rw [hRsub_mat, opNorm_finMatOp_eq_sup]
      have hinv1m : ‖(1 - μ ^ 2 : ℂ_[p])⁻¹‖ = 1 := by simp [h1m_norm]
      have hμ2_le : ‖μ‖ ^ 2 ≤ (p : ℝ) * ‖μ‖ := by
        calc
          ‖μ‖ ^ 2 = ‖μ‖ * ‖μ‖ := sq ‖μ‖
          _ ≤ 1 * ‖μ‖ := mul_le_mul_of_nonneg_right hμ.le (norm_nonneg _)
          _ ≤ (p : ℝ) * ‖μ‖ := mul_le_mul_of_nonneg_right hp1.le (norm_nonneg _)
      have hp_inv_le : (p : ℝ)⁻¹ * ‖μ‖ ≤ (p : ℝ) * ‖μ‖ :=
        mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ hp1.le).trans hp1.le) (norm_nonneg _)
      refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) ?_
      · rcases q with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, M, Matrix.of_apply,
            smul_eq_mul, Fin.isValue, ↓reduceIte, mul_one, norm_mul, hinv1m, one_mul]
        · simpa [norm_pow] using hμ2_le
        · simp [hp_norm, mul_comm, hp_inv_le]
        · simp [hp_inv_norm, mul_comm]
        · simpa [norm_pow] using hμ2_le
      · have h10 : ((1 - μ ^ 2)⁻¹ • (μ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ_[p]) + μ • M)) 1 0 =
            (1 - μ ^ 2)⁻¹ * (μ * (p : ℂ_[p])⁻¹) := by
          simp [M]
        have hle := Finset.le_sup' (fun q : Fin 2 × Fin 2 ↦
            ‖((1 - μ ^ 2)⁻¹ • (μ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ_[p]) + μ • M)) q.1 q.2‖)
          (Finset.mem_univ ((1 : Fin 2), (0 : Fin 2)))
        change (p : ℝ) * ‖μ‖ ≤ Finset.univ.sup' _ _
        exact le_trans (by rw [h10, norm_mul, norm_mul, hinv1m, one_mul, hp_inv_norm, mul_comm]) hle
    refine ⟨hRsub_norm, ?_⟩
    rw [hRsub_norm]
    exact lt_mul_of_one_lt_left (norm_pos_iff.mpr hμ0) hp1
  refine ⟨hA2, hAnorm, ?_, hA_gelfand, hball⟩
  rw [hAnorm]
  exact hp1

/-- **Archimedean failure over `ℂ`**: on `E = ℂ` over `ℂ`, `A = 1` satisfies `‖A ^ m‖ = 1` for all
`m ≥ 1`, yet at `μ = 1 / 2 ∈ Metric.ball 0 1` one has `‖invResolvent 1 (1 / 2) - 1‖ = 1 > 1 / 2`,
and for any `0 < r ≤ 1` the point `μ = (r / 2 : ℂ) ∈ Metric.ball 0 r` satisfies
`‖μ‖ ^ k < ‖(invResolvent 1 μ - 1) ^ k‖` for all `k ≥ 1`. -/
theorem complex_archimedean_resolvent_failure :
    let A : ℂ →L[ℂ] ℂ := 1
    (∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ = 1) ∧
      ((1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧ (1 / 2 : ℂ) ∈ invResolventDomain A ∧
        ‖invResolvent A (1 / 2) - 1‖ = 1 ∧ ‖(1 / 2 : ℂ)‖ < ‖invResolvent A (1 / 2) - 1‖) ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 →
        let μ : ℂ := ((r / 2 : ℝ) : ℂ)
        μ ∈ Metric.ball (0 : ℂ) r ∧ μ ∈ invResolventDomain A ∧
          ∀ k : ℕ, 1 ≤ k → ‖μ‖ ^ k < ‖(invResolvent A μ - 1) ^ k‖) := by
  intro A
  have hpow : ∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ = 1 := fun m _ ↦ by
    change ‖(1 : ℂ →L[ℂ] ℂ) ^ m‖ = 1
    rw [one_pow, one_def, norm_id]
  have h1m : ∀ μ : ℂ, μ ≠ 1 →
      μ ∈ invResolventDomain A ∧ invResolvent A μ = (1 - μ)⁻¹ • (1 : ℂ →L[ℂ] ℂ) := by
    intro μ hμ1
    have hne : (1 - μ : ℂ) ≠ 0 := sub_ne_zero.mpr hμ1.symm
    have hsub : 1 - μ • A = (1 - μ) • (1 : ℂ →L[ℂ] ℂ) := by
      dsimp [A]
      refine ContinuousLinearMap.ext fun y ↦ ?_
      change y - μ * y = (1 - μ) * y
      ring
    have hmul : (1 - μ • A) * ((1 - μ)⁻¹ • (1 : ℂ →L[ℂ] ℂ)) = 1 := by
      rw [hsub]
      refine ContinuousLinearMap.ext fun y ↦ ?_
      change (1 - μ) * ((1 - μ)⁻¹ * y) = y
      calc
        (1 - μ) * ((1 - μ)⁻¹ * y) = ((1 - μ) * (1 - μ)⁻¹) * y := by ring
        _ = y := by rw [mul_inv_cancel₀ hne, one_mul]
    have hmul_r : ((1 - μ)⁻¹ • (1 : ℂ →L[ℂ] ℂ)) * (1 - μ • A) = 1 := by
      rw [hsub]
      refine ContinuousLinearMap.ext fun y ↦ ?_
      change (1 - μ)⁻¹ * ((1 - μ) * y) = y
      calc
        (1 - μ)⁻¹ * ((1 - μ) * y) = ((1 - μ)⁻¹ * (1 - μ)) * y := by ring
        _ = y := by rw [inv_mul_cancel₀ hne, one_mul]
    have hmem : μ ∈ invResolventDomain A := by
      rw [mem_invResolventDomain_iff]
      exact ⟨⟨1 - μ • A, (1 - μ)⁻¹ • 1, hmul, hmul_r⟩, rfl⟩
    have hR : invResolvent A μ = (1 - μ)⁻¹ • (1 : ℂ →L[ℂ] ℂ) := by
      calc
        invResolvent A μ = invResolvent A μ * ((1 - μ • A) * ((1 - μ)⁻¹ • 1)) := by
          rw [hmul, mul_one]
        _ = (invResolvent A μ * (1 - μ • A)) * ((1 - μ)⁻¹ • 1) := by rw [mul_assoc]
        _ = (1 - μ)⁻¹ • 1 := by rw [invResolvent_mul_one_sub_smul hmem, one_mul]
    exact ⟨hmem, hR⟩
  have hhalf := h1m (1 / 2) (by norm_num)
  have hhalf_norm : ‖invResolvent A (1 / 2) - 1‖ = 1 := by
    rw [hhalf.2]
    nth_rw 2 [← one_smul ℂ (1 : ℂ →L[ℂ] ℂ)]
    rw [← sub_smul]
    have hcoeff : (1 - (1 / 2 : ℂ))⁻¹ - 1 = 1 := by norm_num
    rw [hcoeff, one_smul, one_def, norm_id]
  refine ⟨hpow, ⟨by simp [Metric.mem_ball]; norm_num, hhalf.1, hhalf_norm, ?_⟩, ?_⟩
  · rw [hhalf_norm]; norm_num
  · intro r hr0 hr1 μ
    have hr2_pos : 0 < r / 2 := by linarith
    have hμ_ne1 : μ ≠ 1 := by
      intro heq
      have h1 : r / 2 = 1 := by
        have hre := congrArg Complex.re heq
        simpa [μ] using hre
      linarith
    have hnorm_μ : ‖μ‖ = r / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr2_pos.le]
    have hμ_ball : μ ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, hnorm_μ]
      linarith
    have hμ_dom := h1m μ hμ_ne1
    refine ⟨hμ_ball, hμ_dom.1, fun k hk ↦ ?_⟩
    have hRsub : invResolvent A μ - 1 = (μ / (1 - μ)) • (1 : ℂ →L[ℂ] ℂ) := by
      rw [hμ_dom.2]
      nth_rw 2 [← one_smul ℂ (1 : ℂ →L[ℂ] ℂ)]
      rw [← sub_smul]
      congr 1
      have hne : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ_ne1.symm
      field_simp [hne]
      ring
    have hnorm_1m : ‖1 - μ‖ = 1 - r / 2 := by
      have heq : (1 - μ : ℂ) = ((1 - r / 2 : ℝ) : ℂ) := by simp [μ]
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hpow_norm : ‖(invResolvent A μ - 1) ^ k‖ = ((r / 2) / (1 - r / 2)) ^ k := by
      rw [hRsub, smul_pow, one_pow, norm_smul, norm_pow, norm_div, hnorm_μ, hnorm_1m,
        one_def, norm_id, mul_one]
    rw [hnorm_μ, hpow_norm]
    refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
    exact lt_div_iff₀ (by linarith) |>.mpr (mul_lt_of_lt_one_right hr2_pos (by linarith))

end PadicAndComplexSharpness

end PaperLib.ContinuousLinearMap
