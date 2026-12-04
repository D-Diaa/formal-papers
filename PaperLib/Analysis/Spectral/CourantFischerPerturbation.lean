/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.CompactSingularPerturbation
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Topology.Order.DecreasingRearrangement

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Courant–Fischer Variational Eigenvalues, Top Eigenvectors, and Perturbation

Courant–Fischer minimax top eigenvalues, Lipschitz/Weyl stability, singular-value identification on
compact positive operators, inductive orthonormal top eigenvector selections for compact
self-adjoint operators on real Hilbert spaces, and sharp `(2√2 / δ_j) ‖A - B‖` perturbation
inequalities against both variational and arbitrary unit target eigenvectors, all proved under
standard Lean axioms.

## Main declarations

- **Courant–Fischer variational top eigenvalues** (`ContinuousLinearMap`):
  `variationalEigenvalue`, `variationalEigenvalue_def`, `variationalEigenvalue_nonneg`,
  `topEigenvalue_le_norm`, `topEigenvalue_zero_op`, `antitone_topEigenvalue`,
  `abs_topEigenvalue_sub_le`, `lipschitzWith_topEigenvalue`, `continuous_topEigenvalue`,
  `topEigenvalue_eq_decreasingRearrangement`, `topEigenvalue_eq_singularValue`.
- **General top eigenvector selection and perturbation** (`ContinuousLinearMap`):
  `topEigenvector`, `topEigenvector_def`, `topEigenvector_eq_zero_of_subsingleton`,
  `norm_topEigenvector_le_one`, `exists_unit_eigenvector_mem_orthogonal_topEigenvalue`,
  `norm_topEigenvector_eq_one`, `apply_topEigenvector_eq_smul`, `inner_topEigenvector_eq_zero`,
  `norm_sign_smul_sub_eigenvector_le_of_eigen`,
  `norm_sign_smul_topEigenvector_sub_eigenvector_le`,
  `norm_topEigenvector_sub_sign_smul_eigenvector_le`,
  `norm_sign_smul_topEigenvector_sub_le`, `norm_topEigenvector_sub_sign_smul_le`.
- **Concrete non-vacuity and sharpness witnesses** (`ContinuousLinearMap`):
  `topEigenvalue_diag_fin2_witness`, `exists_sharpness_zero_spectralGap_fin2`.
-/

public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped NNReal InnerProductSpace RealInnerProductSpace

namespace ContinuousLinearMap

/-! ### 1. Courant–Fischer Variational Top Eigenvalues -/

section TopEigenvalue

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def rayleighBallSup (A : H →L[ℝ] H) (W : Submodule ℝ H) : ℝ :=
  sSup {q : ℝ | ∃ x ∈ Wᗮ, ‖x‖ ≤ 1 ∧ q = ⟪A x, x⟫_ℝ}

private theorem rayleighBallSet_nonempty (A : H →L[ℝ] H) (W : Submodule ℝ H) :
    {q : ℝ | ∃ x ∈ Wᗮ, ‖x‖ ≤ 1 ∧ q = ⟪A x, x⟫_ℝ}.Nonempty :=
  ⟨0, 0, Wᗮ.zero_mem, by simp, by simp⟩

private theorem inner_apply_self_le_opNorm (A : H →L[ℝ] H) {x : H} (hx : ‖x‖ ≤ 1) :
    ⟪A x, x⟫_ℝ ≤ ‖A‖ := by
  calc ⟪A x, x⟫_ℝ ≤ |⟪A x, x⟫_ℝ| := le_abs_self _
    _ ≤ ‖A x‖ * ‖x‖ := abs_real_inner_le_norm (A x) x
    _ ≤ (‖A‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg x)
    _ ≤ (‖A‖ * 1) * 1 := by gcongr
    _ = ‖A‖ := by ring

private theorem rayleighBallSet_bddAbove (A : H →L[ℝ] H) (W : Submodule ℝ H) :
    BddAbove {q : ℝ | ∃ x ∈ Wᗮ, ‖x‖ ≤ 1 ∧ q = ⟪A x, x⟫_ℝ} :=
  ⟨‖A‖, by rintro _ ⟨x, _, hx, rfl⟩; exact inner_apply_self_le_opNorm A hx⟩

private theorem rayleighBallSup_nonneg (A : H →L[ℝ] H) (W : Submodule ℝ H) :
    0 ≤ rayleighBallSup A W :=
  le_csSup (rayleighBallSet_bddAbove A W) ⟨0, Wᗮ.zero_mem, by simp, by simp⟩

private theorem rayleighBallSup_le_norm (A : H →L[ℝ] H) (W : Submodule ℝ H) :
    rayleighBallSup A W ≤ ‖A‖ :=
  csSup_le (rayleighBallSet_nonempty A W) (by
    rintro _ ⟨x, _, hx, rfl⟩; exact inner_apply_self_le_opNorm A hx)

private theorem rayleighBallSup_sub_le (A B : H →L[ℝ] H) (W : Submodule ℝ H) :
    rayleighBallSup A W ≤ rayleighBallSup B W + ‖A - B‖ := by
  refine csSup_le (rayleighBallSet_nonempty A W) ?_
  rintro _ ⟨x, hxW, hx, rfl⟩
  have hsplit : ⟪A x, x⟫_ℝ = ⟪B x, x⟫_ℝ + ⟪(A - B) x, x⟫_ℝ := by
    simp only [sub_apply, inner_sub_left]; ring
  rw [hsplit]
  exact add_le_add
    (le_csSup (rayleighBallSet_bddAbove B W) ⟨x, hxW, hx, rfl⟩)
    (inner_apply_self_le_opNorm (A - B) hx)

/-- **Courant–Fischer `j`-th variational top eigenvalue** of a bounded operator `A : H →L[ℝ] H`:
the infimum over finite-dimensional subspaces `W` of dimension at most `j` of
`sup {⟪A x, x⟫ | x ∈ Wᗮ, ‖x‖ ≤ 1}`. -/
def variationalEigenvalue (A : H →L[ℝ] H) (j : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ W : Submodule ℝ H, FiniteDimensional ℝ W ∧ Module.finrank ℝ W ≤ j ∧
    r = sSup {q : ℝ | ∃ x ∈ Wᗮ, ‖x‖ ≤ 1 ∧ q = ⟪A x, x⟫_ℝ}}

/-- Unfolded variational characterization of `variationalEigenvalue`. -/
theorem variationalEigenvalue_def (A : H →L[ℝ] H) (j : ℕ) :
    A.variationalEigenvalue j =
      sInf {r : ℝ | ∃ W : Submodule ℝ H, FiniteDimensional ℝ W ∧ Module.finrank ℝ W ≤ j ∧
        r = sSup {q : ℝ | ∃ x ∈ Wᗮ, ‖x‖ ≤ 1 ∧ q = ⟪A x, x⟫_ℝ}} := by
  rfl

private theorem topEigenvalue_eq_sInf_rayleighBallSup (A : H →L[ℝ] H) (j : ℕ) :
    A.variationalEigenvalue j =
      sInf {r : ℝ | ∃ W : Submodule ℝ H, FiniteDimensional ℝ W ∧ Module.finrank ℝ W ≤ j ∧
        r = rayleighBallSup A W} := by
  rfl

private theorem topEigenvalueSet_nonempty (A : H →L[ℝ] H) (j : ℕ) :
    {r : ℝ | ∃ W : Submodule ℝ H, FiniteDimensional ℝ W ∧ Module.finrank ℝ W ≤ j ∧
      r = rayleighBallSup A W}.Nonempty :=
  ⟨rayleighBallSup A ⊥, ⊥, inferInstance, by simp, rfl⟩

private theorem topEigenvalueSet_bddBelow (A : H →L[ℝ] H) (j : ℕ) :
    BddBelow {r : ℝ | ∃ W : Submodule ℝ H, FiniteDimensional ℝ W ∧ Module.finrank ℝ W ≤ j ∧
      r = rayleighBallSup A W} :=
  ⟨0, by rintro _ ⟨W, _, _, rfl⟩; exact rayleighBallSup_nonneg A W⟩

/-- Every variational top eigenvalue is nonnegative. -/
theorem variationalEigenvalue_nonneg (A : H →L[ℝ] H) (j : ℕ) : 0 ≤ A.variationalEigenvalue j := by
  rw [topEigenvalue_eq_sInf_rayleighBallSup]
  exact le_csInf (topEigenvalueSet_nonempty A j) (by
    rintro _ ⟨W, _, _, rfl⟩; exact rayleighBallSup_nonneg A W)

/-- Every variational top eigenvalue is bounded above by the operator norm `‖A‖`. -/
theorem topEigenvalue_le_norm (A : H →L[ℝ] H) (j : ℕ) : A.variationalEigenvalue j ≤ ‖A‖ := by
  rw [topEigenvalue_eq_sInf_rayleighBallSup]
  exact (csInf_le (topEigenvalueSet_bddBelow A j) ⟨⊥, inferInstance, by simp, rfl⟩).trans
    (rayleighBallSup_le_norm A ⊥)

/-- Every variational top eigenvalue of the zero operator is `0`. -/
@[simp, grind =]
theorem topEigenvalue_zero_op (j : ℕ) : (0 : H →L[ℝ] H).variationalEigenvalue j = 0 :=
  le_antisymm ((topEigenvalue_le_norm (0 : H →L[ℝ] H) j).trans_eq norm_zero)
    (variationalEigenvalue_nonneg 0 j)

/-- The sequence of variational top eigenvalues is antitone. -/
theorem antitone_topEigenvalue (A : H →L[ℝ] H) : Antitone A.variationalEigenvalue :=
    fun _ _ hle ↦ by
  rw [topEigenvalue_eq_sInf_rayleighBallSup, topEigenvalue_eq_sInf_rayleighBallSup]
  exact csInf_le_csInf (topEigenvalueSet_bddBelow A _) (topEigenvalueSet_nonempty A _)
    fun _ ⟨W, hfin, hdim, hr⟩ ↦ ⟨W, hfin, hdim.trans hle, hr⟩

/-- **Weyl stability of Courant–Fischer top eigenvalues**: for any bounded operators
`A, B : H →L[ℝ] H` and `j : ℕ`, `|A.variationalEigenvalue j - B.variationalEigenvalue j| ≤
  ‖A - B‖`. -/
theorem abs_topEigenvalue_sub_le (A B : H →L[ℝ] H) (j : ℕ) :
    |A.variationalEigenvalue j - B.variationalEigenvalue j| ≤ ‖A - B‖ := by
  have hle : ∀ X Y : H →L[ℝ] H, X.variationalEigenvalue j - Y.variationalEigenvalue j ≤ ‖X - Y‖ :=
    fun X Y ↦ by
    have hinf : X.variationalEigenvalue j - ‖X - Y‖ ≤ Y.variationalEigenvalue j := by
      rw [topEigenvalue_eq_sInf_rayleighBallSup Y j]
      refine le_csInf (topEigenvalueSet_nonempty Y j) ?_
      rintro _ ⟨W, hfin, hdim, rfl⟩
      have hX : X.variationalEigenvalue j ≤ rayleighBallSup X W := by
        rw [topEigenvalue_eq_sInf_rayleighBallSup X j]
        exact csInf_le (topEigenvalueSet_bddBelow X j) ⟨W, hfin, hdim, rfl⟩
      linarith [rayleighBallSup_sub_le X Y W]
    linarith
  exact abs_sub_le_iff.2 ⟨hle A B, by rw [norm_sub_rev]; exact hle B A⟩

/-- For each `j : ℕ`, `A ↦ A.variationalEigenvalue j` is `1`-Lipschitz in the operator norm. -/
theorem lipschitzWith_topEigenvalue (j : ℕ) :
    LipschitzWith 1 (fun A : H →L[ℝ] H ↦ A.variationalEigenvalue j) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_topEigenvalue_sub_le A B j

/-- For each `j : ℕ`, `A ↦ A.variationalEigenvalue j` is continuous on `H →L[ℝ] H`. -/
theorem continuous_topEigenvalue (j : ℕ) :
    Continuous (fun A : H →L[ℝ] H ↦ A.variationalEigenvalue j) :=
  (lipschitzWith_topEigenvalue j).continuous

variable [CompleteSpace H]

omit [CompleteSpace H] in
private theorem hasSum_eigenvalue_mul_inner_sq {ι : Type*} {A : H →L[ℝ] H}
    (b : HilbertBasis ι ℝ H) {nu : ι → ℝ} (hb : ∀ i, A (b i) = nu i • b i) (x : H) :
    HasSum (fun i ↦ nu i * ⟪b i, x⟫_ℝ ^ 2) ⟪A x, x⟫_ℝ := by
  have h := (b.hasSum_inner_smul_apply A x).mapL (innerSL ℝ x)
  rw [innerSL_apply_apply, real_inner_comm] at h
  refine h.congr_fun fun i ↦ ?_
  simp only [innerSL_apply_apply, hb i, inner_smul_right, real_inner_comm x (b i)]
  ring

omit [CompleteSpace H] in
private theorem exists_unit_mem_inter_orthogonal {U W : Submodule ℝ H}
    [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ W < Module.finrank ℝ U) :
    ∃ x : H, x ∈ U ∧ x ∈ Wᗮ ∧ ‖x‖ = 1 := by
  let pW : H →ₗ[ℝ] W := W.starProjection.toLinearMap.codRestrict W fun x ↦
    W.starProjection_apply_mem x
  let f : U →ₗ[ℝ] W := pW.comp U.subtype
  have hnotinj : ¬ Function.Injective f := fun hinj ↦
    hdim.not_ge (LinearMap.finrank_le_finrank_of_injective hinj)
  have hker : LinearMap.ker f ≠ ⊥ := fun hbot ↦ hnotinj (LinearMap.ker_eq_bot.1 hbot)
  obtain ⟨y, hyker, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hy_ne : (y : H) ≠ 0 := fun h ↦ hy0 (Subtype.ext h)
  have hyW : (y : H) ∈ Wᗮ := by
    have hproj : W.starProjection (y : H) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.1 hyker)
    exact (W.starProjection_apply_eq_zero_iff).1 hproj
  refine ⟨‖(y : H)‖⁻¹ • (y : H), U.smul_mem _ y.2, Wᗮ.smul_mem _ hyW, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy_ne)]

omit [CompleteSpace H] in
/-- For any bounded operator `A : H →L[ℝ] H` diagonalized in a Hilbert basis `b` with eigenvalues
`nu`, the Courant–Fischer variational eigenvalue `A.variationalEigenvalue j` equals the `j`-th
decreasing rearrangement `TauCeti.decreasingRearrangement nu j`. -/
theorem topEigenvalue_eq_decreasingRearrangement {ι : Type*} {A : H →L[ℝ] H}
    (b : HilbertBasis ι ℝ H) {nu : ι → ℝ} (hb : ∀ i, A (b i) = nu i • b i) (j : ℕ) :
    A.variationalEigenvalue j = TauCeti.decreasingRearrangement nu j := by
  classical
  have hbdd : BddAbove (Set.range nu) := ⟨‖A‖, by
    rintro _ ⟨i, rfl⟩
    have hle : |nu i| ≤ ‖A‖ := by
      have h1 := A.le_opNorm (b i)
      rw [hb i, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one, mul_one] at h1
      exact h1
    exact (le_abs_self _).trans hle⟩
  set c := TauCeti.decreasingRearrangement nu j
  have hc0 : 0 ≤ c := TauCeti.decreasingRearrangement_nonneg j
  refine le_antisymm ?_ ?_
  · have hfinS : {i : ι | c < nu i}.Finite :=
      TauCeti.finite_setOf_decreasingRearrangement_lt hbdd j
    set S : Finset ι := hfinS.toFinset
    have hScard : S.card ≤ j :=
      TauCeti.card_le_of_forall_decreasingRearrangement_lt hbdd fun i hi ↦
        (Set.Finite.mem_toFinset hfinS).1 hi
    set W : Submodule ℝ H := Submodule.span ℝ (Set.range fun i : S ↦ b i.1)
    have hWfin : FiniteDimensional ℝ W :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hWdim : Module.finrank ℝ W ≤ j :=
      (finrank_range_le_card fun i : S ↦ b i.1).trans (by simpa [Fintype.card_coe] using hScard)
    rw [topEigenvalue_eq_sInf_rayleighBallSup]
    refine (csInf_le (topEigenvalueSet_bddBelow A j) ⟨W, hWfin, hWdim, rfl⟩).trans ?_
    refine csSup_le (rayleighBallSet_nonempty A W) ?_
    rintro _ ⟨x, hxW, hx1, rfl⟩
    have hparse : HasSum (fun i ↦ c * ⟪b i, x⟫_ℝ ^ 2) (c * ‖x‖ ^ 2) := by
      simpa only [Real.norm_eq_abs, sq_abs] using (b.hasSum_norm_sq_inner x).mul_left c
    have hle_sum : ⟪A x, x⟫_ℝ ≤ c * ‖x‖ ^ 2 :=
      hasSum_le (fun i ↦ by
        by_cases hi : i ∈ S
        · have h0 : ⟪b i, x⟫_ℝ = 0 :=
            (Submodule.mem_orthogonal W x).1 hxW (b i)
              (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
          simp [h0]
        · have hnu : nu i ≤ c := not_lt.1 fun hlt ↦ hi ((Set.Finite.mem_toFinset hfinS).2 hlt)
          exact mul_le_mul_of_nonneg_right hnu (sq_nonneg _))
        (hasSum_eigenvalue_mul_inner_sq b hb x) hparse
    have hxsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    exact hle_sum.trans (by nlinarith)
  · rcases eq_or_lt_of_le hc0 with hc_zero | hc_pos
    · rw [← hc_zero]; exact variationalEigenvalue_nonneg A j
    · refine le_of_forall_lt_imp_le_of_dense fun a hac ↦ ?_
      rcases le_or_gt a 0 with ha0 | ha_pos
      · exact ha0.trans (variationalEigenvalue_nonneg A j)
      · obtain ⟨t, ht_card, ht_gt⟩ :=
          (TauCeti.lt_decreasingRearrangement_iff hbdd ha_pos.le j).1 hac
        set U : Submodule ℝ H := Submodule.span ℝ (Set.range fun i : t ↦ b i.1)
        have hUfin : FiniteDimensional ℝ U :=
          FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
        have hUlin : LinearIndependent ℝ (fun i : t ↦ b i.1) :=
          b.orthonormal.linearIndependent.comp _ Subtype.val_injective
        have hUdim : Module.finrank ℝ U = j + 1 := by
          rw [finrank_span_eq_card hUlin, Fintype.card_coe, ht_card]
        rw [topEigenvalue_eq_sInf_rayleighBallSup]
        refine le_csInf (topEigenvalueSet_nonempty A j) ?_
        rintro _ ⟨W, hWfin, hWdim, rfl⟩
        have hlt_dim : Module.finrank ℝ W < Module.finrank ℝ U := by omega
        obtain ⟨x, hxU, hxW, hx1⟩ := exists_unit_mem_inter_orthogonal hlt_dim
        have hx_out : ∀ i ∉ t, ⟪b i, x⟫_ℝ = 0 := fun i hi ↦ by
          have hle_ker : U ≤ LinearMap.ker (innerSL ℝ (b i)).toLinearMap :=
            Submodule.span_le.2 <| by
              rintro _ ⟨k, rfl⟩
              rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
                innerSL_apply_apply]
              exact b.orthonormal.2 fun heq ↦ hi (heq ▸ k.2)
          simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] using
            hle_ker hxU
        have hparse : HasSum (fun i ↦ a * ⟪b i, x⟫_ℝ ^ 2) a := by
          simpa only [Real.norm_eq_abs, sq_abs, hx1, one_pow, mul_one] using
            (b.hasSum_norm_sq_inner x).mul_left a
        have ha_le : a ≤ ⟪A x, x⟫_ℝ :=
          hasSum_le (fun i ↦ by
            by_cases hi : i ∈ t
            · exact mul_le_mul_of_nonneg_right (ht_gt i hi).le (sq_nonneg _)
            · simp [hx_out i hi]) hparse (hasSum_eigenvalue_mul_inner_sq b hb x)
        exact ha_le.trans (le_csSup (rayleighBallSet_bddAbove A W) ⟨x, hxW, hx1.le, rfl⟩)

/-- **Variational top eigenvalues coincide with singular values for compact positive operators**:
if `B : H →L[ℝ] H` is compact and positive, then
`B.variationalEigenvalue j = (B.singularValue j : ℝ)` for all `j : ℕ`. -/
theorem topEigenvalue_eq_singularValue {B : H →L[ℝ] H} (hBc : IsCompactOperator B)
    (hBpos : B.IsPositive) (j : ℕ) :
    B.variationalEigenvalue j = (B.singularValue j : ℝ) := by
  obtain ⟨s, b, nu, hb_coe, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hBc hBpos.isSymmetric
  have hb : ∀ i : s, B (b i) = nu i • b i := fun i ↦ by
    rw [hb_coe]; exact (hev i).apply_eq_smul
  have hnu_nn : ∀ i : s, 0 ≤ nu i := fun i ↦ by
    have h0 := hBpos.inner_nonneg_left (b i)
    rw [hb i, inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
      mul_one] at h0
    simpa using h0
  have hnorm : ∀ i : s, ‖B (b i)‖ = nu i := fun i ↦ by
    rw [hb i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnu_nn i), b.orthonormal.1 i, mul_one]
  have hpair : Pairwise fun i₁ i₂ : s ↦ ⟪B (b i₁), B (b i₂)⟫_ℝ = 0 := fun i₁ i₂ hne ↦ by
    dsimp only
    rw [hb i₁, hb i₂, inner_smul_left, inner_smul_right, b.orthonormal.2 hne, mul_zero, mul_zero]
  rw [topEigenvalue_eq_decreasingRearrangement b hb j,
    b.singularValue_eq_decreasingRearrangement hpair j]
  simp only [hnorm]

end TopEigenvalue

/-! ### 2. General Courant–Fischer Top Eigenvectors and Factored Perturbation -/

section TopEigenvector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem sq_le_eight_div_sq {α d δ : ℝ} (hα : 0 < α) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (h : α ^ 2 * d ^ 2 ≤ 8 * δ ^ 2) :
    d ≤ (2 * √2 / α) * δ := by
  have hrhs_nn : 0 ≤ (2 * √2 / α) * δ := by positivity
  have hsq : d ^ 2 ≤ ((2 * √2 / α) * δ) ^ 2 := by
    rw [div_mul_eq_mul_div, div_pow, le_div_iff₀ (sq_pos_of_pos hα)]
    have h8 : (2 * √2 * δ) ^ 2 = 8 * δ ^ 2 := by
      calc (2 * √2 * δ) ^ 2 = 4 * (√2 ^ 2) * δ ^ 2 := by ring
        _ = 8 * δ ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
    rw [h8]; linarith
  exact (sq_le_sq₀ hd hrhs_nn).1 hsq

/-- **Inductive Courant–Fischer `j`-th top eigenvector** of `A : H →L[ℝ] H`: at step `j`, picks a
unit eigenvector `u` with eigenvalue `A.variationalEigenvalue j` orthogonal to the span of
`topEigenvector A 0, ..., topEigenvector A (j - 1)` whenever one exists, and `0` otherwise. -/
def topEigenvector (A : H →L[ℝ] H) : ℕ → H :=
  WellFounded.fix Nat.lt_wfRel.wf fun n ih ↦
    let W : Submodule ℝ H := Submodule.span ℝ (Set.range fun k : Fin n ↦ ih k.1 k.2)
    @dite H (∃ u ∈ Wᗮ, ‖u‖ = 1 ∧ A u = A.variationalEigenvalue n • u) (Classical.propDecidable _)
      (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Unfolded recursive characterization of `topEigenvector`. -/
theorem topEigenvector_def (A : H →L[ℝ] H) (j : ℕ) :
    A.topEigenvector j =
      @dite H
        (∃ u ∈ (Submodule.span ℝ (Set.range fun k : Fin j ↦ A.topEigenvector k.1))ᗮ,
          ‖u‖ = 1 ∧ A u = A.variationalEigenvalue j • u)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf _ j

/-- On a `Subsingleton` space, every `topEigenvector` is `0`. -/
@[simp]
theorem topEigenvector_eq_zero_of_subsingleton [Subsingleton H] (A : H →L[ℝ] H) (j : ℕ) :
    A.topEigenvector j = 0 :=
  Subsingleton.elim _ _

/-- Every Courant–Fischer top eigenvector has norm at most `1`. -/
theorem norm_topEigenvector_le_one (A : H →L[ℝ] H) (j : ℕ) :
    ‖A.topEigenvector j‖ ≤ 1 := by
  classical
  rw [topEigenvector_def]
  split_ifs with h
  · exact (Classical.choose_spec h).2.1.le
  · simp

variable [CompleteSpace H]

private theorem exists_eigenvector_topEigenvalue_zero {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] {T : K →L[ℝ] K} (hTc : IsCompactOperator T)
    (hTsa : IsSelfAdjoint T) (hpos : 0 < T.variationalEigenvalue 0) :
    ∃ u : K, ‖u‖ = 1 ∧ T u = T.variationalEigenvalue 0 • u := by
  obtain ⟨s, b, nu, hb_coe, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hTc hTsa.isSymmetric
  have hb : ∀ i : s, T (b i) = nu i • b i := fun i ↦ by
    rw [hb_coe]; exact (hev i).apply_eq_smul
  have heq : T.variationalEigenvalue 0 = TauCeti.decreasingRearrangement nu 0 :=
    topEigenvalue_eq_decreasingRearrangement b hb 0
  have htend : Tendsto nu cofinite (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm := b.orthonormal.tendsto_norm_apply_cofinite hTc
    refine hnorm.congr fun i ↦ ?_
    rw [hb i, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one]
  obtain ⟨i₀, hi₀⟩ := TauCeti.exists_eq_decreasingRearrangement htend (heq ▸ hpos)
  exact ⟨b i₀, b.orthonormal.1 i₀, by rw [hb i₀, hi₀, ← heq]⟩

private theorem restrict_orth_compact_selfAdjoint {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hAsa : IsSelfAdjoint A) {W : Submodule ℝ H} (hW : ∀ w ∈ W, A w ∈ W) :
    ∃ A_res : Wᗮ →L[ℝ] Wᗮ,
      (∀ x : Wᗮ, (A_res x : H) = A x) ∧
      IsCompactOperator A_res ∧ IsSelfAdjoint A_res ∧
      A_res.variationalEigenvalue 0 = rayleighBallSup A W := by
  have hW_orth : ∀ x ∈ Wᗮ, A x ∈ Wᗮ := fun x hx w hw ↦ by
    have hsym : ⟪w, A x⟫_ℝ = ⟪A w, x⟫_ℝ := (hAsa.isSymmetric w x).symm
    rw [hsym]
    exact (Submodule.mem_orthogonal W x).1 hx (A w) (hW w hw)
  let A_lin : Wᗮ →ₗ[ℝ] Wᗮ := (A : H →ₗ[ℝ] H).restrict hW_orth
  let A_res : Wᗮ →L[ℝ] Wᗮ :=
    LinearMap.mkContinuous A_lin ‖A‖ fun x ↦ by
      change ‖A (x : H)‖ ≤ ‖A‖ * ‖(x : H)‖
      exact A.le_opNorm (x : H)
  have hval : ∀ x : Wᗮ, (A_res x : H) = A x := fun _ ↦ rfl
  have hcomp : IsCompactOperator A_res := by
    let J : Wᗮ →ₗᵢ[ℝ] H := Wᗮ.subtypeₗᵢ
    obtain ⟨K, hKc, hKmem⟩ := hAc.comp_clm J.toContinuousLinearMap
    have hclosed : Topology.IsClosedEmbedding J :=
      ⟨J.isometry.isEmbedding, J.isometry.isUniformInducing.isComplete_range.isClosed⟩
    refine ⟨J ⁻¹' K, hclosed.isCompact_preimage hKc, Filter.mem_of_superset hKmem fun x hx ↦ ?_⟩
    simpa [J, hval x] using hx
  have hsa : IsSelfAdjoint A_res := by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y ↦ ?_
    change ⟪A (x : H), (y : H)⟫_ℝ = ⟪(x : H), A (y : H)⟫_ℝ
    exact hAsa.isSymmetric (x : H) (y : H)
  have htop0 : A_res.variationalEigenvalue 0 = rayleighBallSup A W := by
    have hset : {r : ℝ | ∃ U : Submodule ℝ Wᗮ, FiniteDimensional ℝ U ∧
        Module.finrank ℝ U ≤ 0 ∧ r = rayleighBallSup A_res U} = {rayleighBallSup A_res ⊥} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨?_, fun hr ↦ ⟨⊥, inferInstance, by simp, hr⟩⟩
      rintro ⟨U, _, hUdim, rfl⟩
      have hUbot : U = ⊥ := Submodule.finrank_eq_zero.1 (Nat.eq_zero_of_le_zero hUdim)
      rw [hUbot]
    have hinner : rayleighBallSup A_res ⊥ = rayleighBallSup A W := by
      unfold rayleighBallSup
      congr 1; ext q; simp only [Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, _, hx1, rfl⟩
        exact ⟨(x : H), x.2, hx1, rfl⟩
      · rintro ⟨x, hxW, hx1, rfl⟩
        exact ⟨⟨x, hxW⟩, by simp, hx1, rfl⟩
    rw [topEigenvalue_eq_sInf_rayleighBallSup, hset, csInf_singleton, hinner]
  exact ⟨A_res, hval, hcomp, hsa, htop0⟩

/-- **Inductive Courant–Fischer step**: given `m` orthonormal eigenvectors `v : Fin m → H` of a
compact self-adjoint operator `A` attaining the first `m` variational Rayleigh suprema, if
`0 < A.variationalEigenvalue m`, then the Rayleigh supremum on `(span (range v))ᗮ` equals
`A.variationalEigenvalue m` and is attained by a unit eigenvector orthogonal to `span (range v)`. -/
theorem exists_unit_eigenvector_mem_orthogonal_topEigenvalue {A : H →L[ℝ] H}
    (hAc : IsCompactOperator A) (hAsa : IsSelfAdjoint A) {m : ℕ}
    {v : Fin m → H} (hv_ortho : Orthonormal ℝ v)
    (hv_eig : ∀ k : Fin m, A (v k) = A.variationalEigenvalue k.1 • v k)
    (hv_ray : ∀ k : Fin m,
      sSup {q : ℝ |
        ∃ x ∈ (Submodule.span ℝ (Set.range fun i : Fin k.1 ↦ v ⟨i.1, i.2.trans k.2⟩))ᗮ,
          ‖x‖ ≤ 1 ∧ q = ⟪A x, x⟫_ℝ} =
        A.variationalEigenvalue k.1)
    (hpos : 0 < A.variationalEigenvalue m) :
    let W := Submodule.span ℝ (Set.range v)
    sSup {q : ℝ | ∃ x ∈ Wᗮ, ‖x‖ ≤ 1 ∧ q = ⟪A x, x⟫_ℝ} = A.variationalEigenvalue m ∧
      ∃ u ∈ Wᗮ, ‖u‖ = 1 ∧ A u = A.variationalEigenvalue m • u := by
  intro W
  have hW_inv : ∀ w ∈ W, A w ∈ W := by
    intro w hw
    refine Submodule.span_induction (p := fun z _ ↦ A z ∈ W) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact W.add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact W.smul_mem c hx) hw
    rintro _ ⟨k, rfl⟩
    rw [hv_eig k]
    exact W.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨A_res, hval, hcomp, hsa, htop0⟩ := restrict_orth_compact_selfAdjoint hAc hAsa hW_inv
  have hWfin : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hWdim : Module.finrank ℝ W ≤ m :=
    (finrank_range_le_card v).trans_eq (Fintype.card_fin m)
  have hle_ray : A.variationalEigenvalue m ≤ rayleighBallSup A W := by
    rw [topEigenvalue_eq_sInf_rayleighBallSup]
    exact csInf_le (topEigenvalueSet_bddBelow A m) ⟨W, hWfin, hWdim, rfl⟩
  have hray_eq : rayleighBallSup A W = A.variationalEigenvalue m := by
    refine le_antisymm ?_ hle_ray
    by_contra hlt
    push Not at hlt
    set μ₀ := rayleighBallSup A W
    have hμ₀_pos : 0 < μ₀ := hpos.trans hlt
    obtain ⟨u₀, hu₀_norm, hu₀_eig⟩ :=
      exists_eigenvector_topEigenvalue_zero hcomp hsa (htop0.symm ▸ hμ₀_pos)
    have hu₀_H : A (u₀ : H) = μ₀ • (u₀ : H) := by
      have h1 : (A_res u₀ : H) = ((A_res.variationalEigenvalue 0 • u₀ : Wᗮ) : H) :=
        congrArg Subtype.val hu₀_eig
      simpa [hval u₀, htop0, μ₀] using h1
    have hμ₀_le_prev : ∀ k : Fin m, μ₀ ≤ A.variationalEigenvalue k.1 := fun k ↦ by
      set Wk : Submodule ℝ H :=
        Submodule.span ℝ (Set.range fun i : Fin k.1 ↦ v ⟨i.1, i.2.trans k.2⟩)
      have hWk_le : Wk ≤ W := Submodule.span_mono <| by
        rintro _ ⟨i, rfl⟩; exact ⟨⟨i.1, i.2.trans k.2⟩, rfl⟩
      have hu₀_Wk : (u₀ : H) ∈ Wkᗮ := Submodule.orthogonal_le hWk_le u₀.2
      have hinner_u₀ : ⟪A (u₀ : H), (u₀ : H)⟫_ℝ = μ₀ := by
        rw [hu₀_H, inner_smul_left, real_inner_self_eq_norm_sq,
          show ‖(u₀ : H)‖ = 1 from hu₀_norm, one_pow, mul_one]; simp
      calc μ₀ = ⟪A (u₀ : H), (u₀ : H)⟫_ℝ := hinner_u₀.symm
        _ ≤ rayleighBallSup A Wk :=
            le_csSup (rayleighBallSet_bddAbove A Wk) ⟨(u₀ : H), hu₀_Wk, hu₀_norm.le, rfl⟩
        _ = A.variationalEigenvalue k.1 := hv_ray k
    let fam : Fin (m + 1) → H := Fin.snoc v (u₀ : H)
    have hfam_ortho : Orthonormal ℝ fam := by
      refine ⟨Fin.lastCases (by simpa [fam] using hu₀_norm)
        (fun k ↦ by simpa [fam] using hv_ortho.1 k), ?_⟩
      have horth_pairs : ∀ i₁ i₂ : Fin (m + 1), i₁ ≠ i₂ → ⟪fam i₁, fam i₂⟫_ℝ = 0 := by
        refine Fin.lastCases ?_ (fun k₁ ↦ ?_)
        · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun k₂ _ ↦ ?_)
          simp only [fam, Fin.snoc_last, Fin.snoc_castSucc]
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal W (u₀ : H)).1 u₀.2 _
            (Submodule.subset_span ⟨k₂, rfl⟩)
        · refine Fin.lastCases (fun _ ↦ ?_) (fun k₂ hne' ↦ ?_)
          · simp only [fam, Fin.snoc_last, Fin.snoc_castSucc]
            exact (Submodule.mem_orthogonal W (u₀ : H)).1 u₀.2 _
              (Submodule.subset_span ⟨k₁, rfl⟩)
          · simp only [fam, Fin.snoc_castSucc]
            exact hv_ortho.2 fun heq ↦ hne' (congrArg Fin.castSucc heq)
      exact horth_pairs
    let lamFam : Fin (m + 1) → ℝ := Fin.snoc (fun k : Fin m ↦ A.variationalEigenvalue k.1) μ₀
    have hfam_eig : ∀ i, A (fam i) = lamFam i • fam i := fun i ↦
      Fin.lastCases (by simpa [fam, lamFam] using hu₀_H)
        (fun k ↦ by simpa [fam, lamFam] using hv_eig k) i
    have hfam_ge : ∀ i, μ₀ ≤ lamFam i := fun i ↦
      Fin.lastCases (by simp [lamFam]) (fun k ↦ by simpa [lamFam] using hμ₀_le_prev k) i
    set U : Submodule ℝ H := Submodule.span ℝ (Set.range fam)
    have hUfin : FiniteDimensional ℝ U :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hUdim : Module.finrank ℝ U = m + 1 := by
      rw [finrank_span_eq_card hfam_ortho.linearIndependent, Fintype.card_fin]
    have hμ₀_le_top : μ₀ ≤ A.variationalEigenvalue m := by
      rw [topEigenvalue_eq_sInf_rayleighBallSup]
      refine le_csInf (topEigenvalueSet_nonempty A m) ?_
      rintro _ ⟨V, hVfin, hVdim, rfl⟩
      have hlt_dim : Module.finrank ℝ V < Module.finrank ℝ U := by omega
      obtain ⟨x, hxU, hxV, hx1⟩ := exists_unit_mem_inter_orthogonal hlt_dim
      have hx_exp : x = ∑ i : Fin (m + 1), ⟪fam i, x⟫_ℝ • fam i := by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hxU
        have hcoeff : ∀ i, ⟪fam i, x⟫_ℝ = c i := fun i ↦ by
          rw [← hc, inner_sum, Finset.sum_eq_single i]
          · rw [inner_smul_right, real_inner_self_eq_norm_sq, hfam_ortho.1 i, one_pow, mul_one]
          · intro l _ hli
            rw [inner_smul_right, hfam_ortho.2 (Ne.symm hli), mul_zero]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        simp_rw [hcoeff]; exact hc.symm
      have hsum_sq : ∑ i : Fin (m + 1), ⟪fam i, x⟫_ℝ ^ 2 = 1 := by
        have h1 : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx1, one_pow]
        calc ∑ i : Fin (m + 1), ⟪fam i, x⟫_ℝ ^ 2
            = ∑ i : Fin (m + 1), ⟪fam i, x⟫_ℝ * ⟪x, fam i⟫_ℝ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_comm x (fam i), sq]
          _ = ⟪x, ∑ i : Fin (m + 1), ⟪fam i, x⟫_ℝ • fam i⟫_ℝ := by
              rw [inner_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [inner_smul_right, mul_comm]
          _ = ⟪x, x⟫_ℝ := by rw [← hx_exp]
          _ = 1 := h1
      have hAx : ⟪A x, x⟫_ℝ = ∑ i : Fin (m + 1), lamFam i * ⟪fam i, x⟫_ℝ ^ 2 := by
        have hAx_eq : A x = ∑ i : Fin (m + 1), (lamFam i * ⟪fam i, x⟫_ℝ) • fam i := by
          conv_lhs => rw [hx_exp]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, hfam_eig i, smul_smul, mul_comm]
        rw [hAx_eq, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_left, RCLike.conj_to_real]
        ring
      have hge : μ₀ ≤ ⟪A x, x⟫_ℝ := by
        rw [hAx]
        calc μ₀ = ∑ i : Fin (m + 1), μ₀ * ⟪fam i, x⟫_ℝ ^ 2 := by
              rw [← Finset.mul_sum, hsum_sq, mul_one]
          _ ≤ ∑ i : Fin (m + 1), lamFam i * ⟪fam i, x⟫_ℝ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_right (hfam_ge i) (sq_nonneg _)
      exact hge.trans (le_csSup (rayleighBallSet_bddAbove A V) ⟨x, hxV, hx1.le, rfl⟩)
    exact hlt.not_ge hμ₀_le_top
  obtain ⟨u_new, hu_norm, hu_eig⟩ :=
    exists_eigenvector_topEigenvalue_zero hcomp hsa (by rw [htop0, hray_eq]; exact hpos)
  have hu_H : A (u_new : H) = A.variationalEigenvalue m • (u_new : H) := by
    have h1 : (A_res u_new : H) = ((A_res.variationalEigenvalue 0 • u_new : Wᗮ) : H) :=
      congrArg Subtype.val hu_eig
    simpa [hval u_new, htop0, hray_eq] using h1
  exact ⟨hray_eq, ⟨(u_new : H), u_new.2, hu_norm, hu_H⟩⟩

private theorem topEigenvector_inductive {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hAsa : IsSelfAdjoint A) (j : ℕ) (hpos : 0 < A.variationalEigenvalue j) :
    (∀ k ≤ j, ‖A.topEigenvector k‖ = 1 ∧
      A (A.topEigenvector k) = A.variationalEigenvalue k • A.topEigenvector k ∧
      rayleighBallSup A (Submodule.span ℝ (Set.range fun m : Fin k ↦ A.topEigenvector m.1)) =
        A.variationalEigenvalue k) ∧
    (∀ k₁ k₂, k₁ < k₂ → k₂ ≤ j → ⟪A.topEigenvector k₁, A.topEigenvector k₂⟫_ℝ = 0) := by
  classical
  induction j with
  | zero =>
    let v0 : Fin 0 → H := fun k ↦ A.topEigenvector k.1
    have hv0_ortho : Orthonormal ℝ v0 := ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
    obtain ⟨hray0, hex0⟩ := exists_unit_eigenvector_mem_orthogonal_topEigenvalue hAc hAsa hv0_ortho
      (fun k ↦ Fin.elim0 k) (fun k ↦ Fin.elim0 k) hpos
    have hv_spec : ‖A.topEigenvector 0‖ = 1 ∧
        A (A.topEigenvector 0) = A.variationalEigenvalue 0 • A.topEigenvector 0 := by
      rw [topEigenvector_def]
      split_ifs with h
      · exact (Classical.choose_spec h).2
      · exact (h hex0).elim
    refine ⟨fun k hk ↦ ?_, fun _ _ h12 h2 ↦ by omega⟩
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact ⟨hv_spec.1, hv_spec.2, hray0⟩
  | succ m ih =>
    have hm_pos : 0 < A.variationalEigenvalue m :=
      hpos.trans_le (antitone_topEigenvalue A (Nat.le_succ m))
    obtain ⟨ih_eig, ih_orth⟩ := ih hm_pos
    let vm : Fin (m + 1) → H := fun k ↦ A.topEigenvector k.1
    have hvm_ortho : Orthonormal ℝ vm := by
      refine ⟨fun k ↦ (ih_eig k.1 (Nat.le_of_lt_succ k.2)).1, fun k₁ k₂ hne ↦ ?_⟩
      dsimp only
      have hne_val : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with h12 | h21
      · exact ih_orth k₁.1 k₂.1 h12 (Nat.le_of_lt_succ k₂.2)
      · rw [real_inner_comm]
        exact ih_orth k₂.1 k₁.1 h21 (Nat.le_of_lt_succ k₁.2)
    obtain ⟨hray_eq, hex⟩ := exists_unit_eigenvector_mem_orthogonal_topEigenvalue hAc hAsa hvm_ortho
      (fun k ↦ (ih_eig k.1 (Nat.le_of_lt_succ k.2)).2.1)
      (fun k ↦ (ih_eig k.1 (Nat.le_of_lt_succ k.2)).2.2) hpos
    set W := Submodule.span ℝ (Set.range vm)
    have hv_spec : A.topEigenvector (m + 1) ∈ Wᗮ ∧ ‖A.topEigenvector (m + 1)‖ = 1 ∧
        A (A.topEigenvector (m + 1)) =
          A.variationalEigenvalue (m + 1) • A.topEigenvector (m + 1) := by
      rw [topEigenvector_def]
      split_ifs with h
      · exact Classical.choose_spec h
      · exact (h hex).elim
    refine ⟨fun k hk ↦ ?_, fun k₁ k₂ h12 h2 ↦ ?_⟩
    · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact ih_eig k (Nat.le_of_lt_succ hlt)
      · exact ⟨hv_spec.2.1, hv_spec.2.2, hray_eq⟩
    · rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
      · exact ih_orth k₁ k₂ h12 (Nat.le_of_lt_succ hlt)
      · exact (Submodule.mem_orthogonal W (A.topEigenvector (m + 1))).1 hv_spec.1 _
          (Submodule.subset_span ⟨⟨k₁, h12⟩, rfl⟩)

/-- For compact self-adjoint `A` with `0 < A.variationalEigenvalue j`, every `A.topEigenvector k`
for `k ≤ j` has unit norm. -/
theorem norm_topEigenvector_eq_one {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hAsa : IsSelfAdjoint A) {j k : ℕ} (hpos : 0 < A.variationalEigenvalue j) (hk : k ≤ j) :
    ‖A.topEigenvector k‖ = 1 :=
  ((topEigenvector_inductive hAc hAsa j hpos).1 k hk).1

/-- For compact self-adjoint `A` with `0 < A.variationalEigenvalue j`, every `A.topEigenvector k`
for `k ≤ j` is an eigenvector of `A` with eigenvalue `A.variationalEigenvalue k`. -/
theorem apply_topEigenvector_eq_smul {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hAsa : IsSelfAdjoint A) {j k : ℕ} (hpos : 0 < A.variationalEigenvalue j) (hk : k ≤ j) :
    A (A.topEigenvector k) = A.variationalEigenvalue k • A.topEigenvector k :=
  ((topEigenvector_inductive hAc hAsa j hpos).1 k hk).2.1

/-- For compact self-adjoint `A` with `0 < A.variationalEigenvalue j`, distinct top eigenvectors
`A.topEigenvector k₁` and `A.topEigenvector k₂` (`k₁ < k₂ ≤ j`) are orthogonal. -/
theorem inner_topEigenvector_eq_zero {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hAsa : IsSelfAdjoint A) {j k₁ k₂ : ℕ} (hpos : 0 < A.variationalEigenvalue j)
    (h12 : k₁ < k₂) (hk₂ : k₂ ≤ j) :
    ⟪A.topEigenvector k₁, A.topEigenvector k₂⟫_ℝ = 0 :=
  (topEigenvector_inductive hAc hAsa j hpos).2 k₁ k₂ h12 hk₂

private theorem gap_sq_mul_one_sub_inner_sq_le_of_topEigenvalue {A B : H →L[ℝ] H}
    (hBc : IsCompactOperator B) (hBsa : IsSelfAdjoint B)
    {j : ℕ} (hgap : 0 < spectralGapAt B.variationalEigenvalue j)
    {u v : H} (hu : ‖u‖ = 1) (hAu : A u = A.variationalEigenvalue j • u)
    (hv : ‖v‖ = 1) (hBv : B v = B.variationalEigenvalue j • v) :
    (spectralGapAt B.variationalEigenvalue j) ^ 2 * (1 - ⟪u, v⟫_ℝ ^ 2) ≤ 4 * ‖A - B‖ ^ 2 := by
  classical
  set α := spectralGapAt B.variationalEigenvalue j
  have hBpos : 0 < B.variationalEigenvalue j := by
    linarith [spectralGapAt_le_sub_succ B.variationalEigenvalue j,
      variationalEigenvalue_nonneg B (j + 1)]
  obtain ⟨s, b, nu, hb_coe, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hBc hBsa.isSymmetric
  have hb : ∀ i : s, B (b i) = nu i • b i := fun i ↦ by
    rw [hb_coe]; exact (hev i).apply_eq_smul
  have hbdd : BddAbove (Set.range nu) := ⟨‖B‖, by
    rintro _ ⟨i, rfl⟩
    have hle : |nu i| ≤ ‖B‖ := by
      have h1 := B.le_opNorm (b i)
      rw [hb i, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one, mul_one] at h1
      exact h1
    exact (le_abs_self _).trans hle⟩
  have htopB : ∀ k, B.variationalEigenvalue k = TauCeti.decreasingRearrangement nu k :=
    topEigenvalue_eq_decreasingRearrangement b hb
  have hno_below : ∀ i : s, nu i < B.variationalEigenvalue j →
    nu i ≤ B.variationalEigenvalue (j + 1) := by
    intro i hilt
    by_contra hgt
    push Not at hgt
    have hr_nn : 0 ≤ nu i := (variationalEigenvalue_nonneg B (j + 1)).trans hgt.le
    obtain ⟨t, ht_card, ht_gt⟩ :=
      (TauCeti.lt_decreasingRearrangement_iff hbdd hr_nn j).1 (htopB j ▸ hilt)
    have hi_not : i ∉ t := fun hi ↦ (ht_gt i hi).ne rfl
    have hle_next : nu i ≤ B.variationalEigenvalue (j + 1) := by
      rw [htopB (j + 1)]
      refine TauCeti.le_decreasingRearrangement hbdd
        (s := insert i t) (by rw [Finset.card_insert_of_notMem hi_not, ht_card]) fun k hk ↦ ?_
      rcases Finset.mem_insert.1 hk with rfl | hkt
      · exact le_rfl
      · exact (ht_gt k hkt).le
    exact hgt.not_ge hle_next
  have hsep_val : ∀ i : s, nu i ≠ B.variationalEigenvalue j →
    α ≤ |nu i - B.variationalEigenvalue j| := by
    intro i hne
    rcases lt_or_gt_of_ne hne with hilt | higt
    · have hle := hno_below i hilt
      calc α ≤ B.variationalEigenvalue j - B.variationalEigenvalue (j + 1) :=
            spectralGapAt_le_sub_succ B.variationalEigenvalue j
        _ ≤ B.variationalEigenvalue j - nu i := sub_le_sub_left hle _
        _ ≤ |B.variationalEigenvalue j - nu i| := le_abs_self _
        _ = |nu i - B.variationalEigenvalue j| := abs_sub_comm _ _
    · cases j with
      | zero =>
        have hle0 : nu i ≤ B.variationalEigenvalue 0 := by
          rw [htopB 0]
          exact TauCeti.le_decreasingRearrangement hbdd (s := {i}) (by simp) fun k hk ↦ by
            rw [Finset.mem_singleton.1 hk]
        exact (higt.not_ge hle0).elim
      | succ m =>
        have hge_prev : B.variationalEigenvalue m ≤ nu i := by
          by_contra hlt_m
          push Not at hlt_m
          have hr_nn : 0 ≤ nu i := hBpos.le.trans higt.le
          obtain ⟨t, ht_card, ht_gt⟩ :=
            (TauCeti.lt_decreasingRearrangement_iff hbdd hr_nn m).1 (htopB m ▸ hlt_m)
          have hi_not : i ∉ t := fun hi ↦ (ht_gt i hi).ne rfl
          have hle_m1 : nu i ≤ B.variationalEigenvalue (m + 1) := by
            rw [htopB (m + 1)]
            refine TauCeti.le_decreasingRearrangement hbdd
              (s := insert i t) (by rw [Finset.card_insert_of_notMem hi_not, ht_card])
              fun k hk ↦ ?_
            rcases Finset.mem_insert.1 hk with rfl | hkt
            · exact le_rfl
            · exact (ht_gt k hkt).le
          exact higt.not_ge hle_m1
        calc α ≤ B.variationalEigenvalue m - B.variationalEigenvalue (m + 1) :=
              (spectralGapAt_succ _ _).le.trans (min_le_left _ _)
          _ ≤ nu i - B.variationalEigenvalue (m + 1) := sub_le_sub_right hge_prev _
          _ ≤ |nu i - B.variationalEigenvalue (m + 1)| := le_abs_self _
  have hfin_ge : {i : s | B.variationalEigenvalue (j + 1) < nu i}.Finite := by
    simpa only [← htopB (j + 1)] using
      TauCeti.finite_setOf_decreasingRearrangement_lt hbdd (j + 1)
  have hfin_gt : {i : s | B.variationalEigenvalue j < nu i}.Finite := by
    simpa only [← htopB j] using
      TauCeti.finite_setOf_decreasingRearrangement_lt hbdd j
  have hcard_ge : hfin_ge.toFinset.card = j + 1 := by
    refine le_antisymm ?_ ?_
    · exact TauCeti.card_le_of_forall_decreasingRearrangement_lt hbdd fun i hi ↦ by
        rw [← htopB (j + 1)]; exact (Set.Finite.mem_toFinset hfin_ge).1 hi
    · have hlt_j : B.variationalEigenvalue (j + 1) < B.variationalEigenvalue j := by
        linarith [spectralGapAt_le_sub_succ B.variationalEigenvalue j]
      obtain ⟨t, ht_card, ht_gt⟩ := (TauCeti.lt_decreasingRearrangement_iff hbdd
        (variationalEigenvalue_nonneg B (j + 1)) j).1 (htopB j ▸ hlt_j)
      have hsub : t ⊆ hfin_ge.toFinset := fun i hi ↦
        (Set.Finite.mem_toFinset hfin_ge).2 (ht_gt i hi)
      calc j + 1 = t.card := ht_card.symm
        _ ≤ hfin_ge.toFinset.card := Finset.card_le_card hsub
  have hcard_gt : hfin_gt.toFinset.card = j := by
    refine le_antisymm ?_ ?_
    · exact TauCeti.card_le_of_forall_decreasingRearrangement_lt hbdd fun i hi ↦ by
        rw [← htopB j]; exact (Set.Finite.mem_toFinset hfin_gt).1 hi
    · cases j with
      | zero => exact Nat.zero_le _
      | succ m =>
        have hlt_m : B.variationalEigenvalue (m + 1) < B.variationalEigenvalue m := by
          have h1 : α ≤ B.variationalEigenvalue m - B.variationalEigenvalue (m + 1) :=
            (spectralGapAt_succ _ _).le.trans (min_le_left _ _)
          linarith
        obtain ⟨t, ht_card, ht_gt⟩ := (TauCeti.lt_decreasingRearrangement_iff hbdd
          (variationalEigenvalue_nonneg B (m + 1)) m).1 (htopB m ▸ hlt_m)
        have hsub : t ⊆ hfin_gt.toFinset := fun i hi ↦
          (Set.Finite.mem_toFinset hfin_gt).2 (ht_gt i hi)
        calc m + 1 = t.card := ht_card.symm
          _ ≤ hfin_gt.toFinset.card := Finset.card_le_card hsub
  have hgt_sub_ge : hfin_gt.toFinset ⊆ hfin_ge.toFinset := fun i hi ↦ by
    have h1 : B.variationalEigenvalue j < nu i := (Set.Finite.mem_toFinset hfin_gt).1 hi
    have h2 : B.variationalEigenvalue (j + 1) < B.variationalEigenvalue j := by
      linarith [spectralGapAt_le_sub_succ B.variationalEigenvalue j]
    exact (Set.Finite.mem_toFinset hfin_ge).2 (h2.trans h1)
  have hcard_diff : (hfin_ge.toFinset \ hfin_gt.toFinset).card = 1 := by
    rw [Finset.card_sdiff_of_subset hgt_sub_ge, hcard_ge, hcard_gt]; omega
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.1 hcard_diff
  have hi₀_iff : ∀ i : s, nu i = B.variationalEigenvalue j ↔ i = i₀ := fun i ↦ by
    have hmem : i ∈ hfin_ge.toFinset \ hfin_gt.toFinset ↔ i = i₀ := by
      rw [hi₀_eq, Finset.mem_singleton]
    rw [← hmem, Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    simp only [Set.mem_ofPred_eq, not_lt]
    refine ⟨fun heq ↦ ⟨by linarith [spectralGapAt_le_sub_succ B.variationalEigenvalue j], heq.le⟩,
      fun ⟨hgt, hle⟩ ↦ le_antisymm hle (not_lt.1 fun hlt ↦ hgt.not_ge (hno_below i hlt))⟩
  have hnu_i₀ : nu i₀ = B.variationalEigenvalue j := (hi₀_iff i₀).2 rfl
  have hv_orth : ∀ i : s, i ≠ i₀ → ⟪b i, v⟫_ℝ = 0 := fun i hne ↦ by
    have hnu_ne : nu i ≠ B.variationalEigenvalue j := fun h ↦ hne ((hi₀_iff i).1 h)
    have h1 : nu i * ⟪b i, v⟫_ℝ = B.variationalEigenvalue j * ⟪b i, v⟫_ℝ := by
      calc nu i * ⟪b i, v⟫_ℝ
          = ⟪B (b i), v⟫_ℝ := by rw [hb i, inner_smul_left]; simp
        _ = ⟪b i, B v⟫_ℝ := hBsa.isSymmetric (b i) v
        _ = B.variationalEigenvalue j * ⟪b i, v⟫_ℝ := by rw [hBv, inner_smul_right]
    have hsub : (nu i - B.variationalEigenvalue j) * ⟪b i, v⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hnu_ne)
  have hv_eq : v = ⟪b i₀, v⟫_ℝ • b i₀ := by
    have hexp := (b.hasSum_repr v).congr_fun fun i ↦ by rw [b.repr_apply_apply]
    have hterm : (fun i : s ↦ ⟪b i, v⟫_ℝ • b i) =
        fun i : s ↦ if i = i₀ then ⟪b i₀, v⟫_ℝ • b i₀ else 0 := by
      ext i
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi, hv_orth i hi]
    exact hexp.unique (hterm ▸ hasSum_ite_eq i₀ (⟪b i₀, v⟫_ℝ • b i₀))
  have hc_sq : ⟪b i₀, v⟫_ℝ ^ 2 = 1 := by
    have h1 := congrArg (fun z : H ↦ ‖z‖ ^ 2) hv_eq
    rw [hv, one_pow, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i₀, mul_one, sq_abs] at h1
    exact h1.symm
  have hinner_sq : ⟪u, v⟫_ℝ ^ 2 = ⟪u, b i₀⟫_ℝ ^ 2 := by
    conv_lhs => rw [hv_eq, inner_smul_right, mul_pow, hc_sq, one_mul]
  rw [hinner_sq]
  exact gap_sq_mul_one_sub_inner_sq_le_of_eigenbasis b hb hu hAu
    (by rw [hnu_i₀]; exact abs_topEigenvalue_sub_le A B j)
    hgap.le
    fun k hne ↦ by rw [hnu_i₀]; exact hsep_val k fun h ↦ hne ((hi₀_iff k).1 h)

omit [CompleteSpace H] in
private theorem norm_sub_of_topEigenvalue_nonpos {A B : H →L[ℝ] H}
    {j : ℕ} (hgap : 0 < spectralGapAt B.variationalEigenvalue j)
    (hA0 : ¬ 0 < A.variationalEigenvalue j) (x y : H) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x - y‖ ≤ (2 * √2 / spectralGapAt B.variationalEigenvalue j) * ‖A - B‖ := by
  set α := spectralGapAt B.variationalEigenvalue j
  have hAeq : A.variationalEigenvalue j = 0 :=
    le_antisymm (not_lt.1 hA0) (variationalEigenvalue_nonneg A j)
  have hα_le_B : α ≤ B.variationalEigenvalue j := by
    linarith [spectralGapAt_le_sub_succ B.variationalEigenvalue j,
      variationalEigenvalue_nonneg B (j + 1)]
  have hα_le_norm : α ≤ ‖A - B‖ := by
    have hweyl := abs_topEigenvalue_sub_le A B j
    rw [hAeq, zero_sub, abs_neg, abs_of_nonneg (variationalEigenvalue_nonneg B j)] at hweyl
    exact hα_le_B.trans hweyl
  have hsqrt2 : (1 : ℝ) ≤ √2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hxy : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by linarith)
  have h1 : (2 : ℝ) ≤ 2 * √2 := by linarith
  have h2 : (2 * √2 : ℝ) ≤ (2 * √2 / α) * ‖A - B‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hgap]
    exact mul_le_mul_of_nonneg_left hα_le_norm (by positivity)
  exact hxy.trans (h1.trans h2)

/-- **Factored Courant–Fischer eigenvector perturbation**: for compact self-adjoint `B`,
`0 < spectralGapAt B.variationalEigenvalue j`, any unit `B.variationalEigenvalue j`-eigenvector
`v` of `B`, and any `u` with `‖u‖ ≤ 1` that is a unit `A.variationalEigenvalue j`-eigenvector
whenever `0 < A.variationalEigenvalue j`, both `‖sign ⟪u, v⟫ • u - v‖` and
`‖u - sign ⟪u, v⟫ • v‖` are bounded by
`(2 * √2 / spectralGapAt B.variationalEigenvalue j) * ‖A - B‖`. -/
theorem norm_sign_smul_sub_eigenvector_le_of_eigen {A B : H →L[ℝ] H}
    (hBc : IsCompactOperator B) (hBsa : IsSelfAdjoint B)
    {j : ℕ} (hgap : 0 < spectralGapAt B.variationalEigenvalue j)
    {u v : H} (hu_le : ‖u‖ ≤ 1)
    (hu_pos : 0 < A.variationalEigenvalue j → ‖u‖ = 1 ∧ A u = A.variationalEigenvalue j • u)
    (hv : ‖v‖ = 1) (hBv : B v = B.variationalEigenvalue j • v) :
    ‖Real.sign ⟪u, v⟫_ℝ • u - v‖ ≤ (2 * √2 / spectralGapAt B.variationalEigenvalue j) * ‖A - B‖ ∧
      ‖u - Real.sign ⟪u, v⟫_ℝ • v‖ ≤
        (2 * √2 / spectralGapAt B.variationalEigenvalue j) * ‖A - B‖ := by
  have hsign : |Real.sign ⟪u, v⟫_ℝ| ≤ 1 := by
    rcases Real.sign_apply_eq ⟪u, v⟫_ℝ with h | h | h <;> rw [h] <;> norm_num
  by_cases hApos : 0 < A.variationalEigenvalue j
  · obtain ⟨hu1, hAu⟩ := hu_pos hApos
    have hcore := gap_sq_mul_one_sub_inner_sq_le_of_topEigenvalue hBc hBsa hgap hu1 hAu hv hBv
    refine ⟨sq_le_eight_div_sq hgap (norm_nonneg _) (norm_nonneg _) ?_,
      sq_le_eight_div_sq hgap (norm_nonneg _) (norm_nonneg _) ?_⟩
    · have h2 := norm_sign_inner_smul_sub_sq_le hu1 hv
      nlinarith [sq_nonneg (spectralGapAt B.variationalEigenvalue j)]
    · have h2 := norm_sub_sign_inner_smul_sq_le hu1 hv
      nlinarith [sq_nonneg (spectralGapAt B.variationalEigenvalue j)]
  · refine ⟨norm_sub_of_topEigenvalue_nonpos hgap hApos _ _ ?_ hv.le,
      norm_sub_of_topEigenvalue_nonpos hgap hApos _ _ hu_le ?_⟩
    · rw [norm_smul, Real.norm_eq_abs]
      nlinarith [norm_nonneg u, abs_nonneg (Real.sign ⟪u, v⟫_ℝ)]
    · rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
      exact hsign

/-- **Perturbation of `A.topEigenvector j` against any unit `B.variationalEigenvalue j`-eigenvector
`v` (`sign • u - v` form)**: for compact self-adjoint `A, B : H →L[ℝ] H`, if
`0 < spectralGapAt B.variationalEigenvalue j`, `‖v‖ = 1`, and
`B v = B.variationalEigenvalue j • v`, then
`‖sign ⟪A.topEigenvector j, v⟫ • A.topEigenvector j - v‖ ≤`
`(2 * √2 / spectralGapAt B.variationalEigenvalue j) * ‖A - B‖`. -/
theorem norm_sign_smul_topEigenvector_sub_eigenvector_le {A B : H →L[ℝ] H}
    (hAc : IsCompactOperator A) (hAsa : IsSelfAdjoint A)
    (hBc : IsCompactOperator B) (hBsa : IsSelfAdjoint B)
    {j : ℕ} (hgap : 0 < spectralGapAt B.variationalEigenvalue j)
    {v : H} (hv : ‖v‖ = 1) (hBv : B v = B.variationalEigenvalue j • v) :
    ‖Real.sign ⟪A.topEigenvector j, v⟫_ℝ • A.topEigenvector j - v‖ ≤
      (2 * √2 / spectralGapAt B.variationalEigenvalue j) * ‖A - B‖ :=
  (norm_sign_smul_sub_eigenvector_le_of_eigen hBc hBsa hgap
    (norm_topEigenvector_le_one A j)
    (fun hpos ↦ ⟨norm_topEigenvector_eq_one hAc hAsa hpos le_rfl,
      apply_topEigenvector_eq_smul hAc hAsa hpos le_rfl⟩) hv hBv).1

/-- **Perturbation of `A.topEigenvector j` against any unit `B.variationalEigenvalue j`-eigenvector
`v` (`u - sign • v` form)**: symmetric sign placement of
`norm_sign_smul_topEigenvector_sub_eigenvector_le`. -/
theorem norm_topEigenvector_sub_sign_smul_eigenvector_le {A B : H →L[ℝ] H}
    (hAc : IsCompactOperator A) (hAsa : IsSelfAdjoint A)
    (hBc : IsCompactOperator B) (hBsa : IsSelfAdjoint B)
    {j : ℕ} (hgap : 0 < spectralGapAt B.variationalEigenvalue j)
    {v : H} (hv : ‖v‖ = 1) (hBv : B v = B.variationalEigenvalue j • v) :
    ‖A.topEigenvector j - Real.sign ⟪A.topEigenvector j, v⟫_ℝ • v‖ ≤
      (2 * √2 / spectralGapAt B.variationalEigenvalue j) * ‖A - B‖ :=
  (norm_sign_smul_sub_eigenvector_le_of_eigen hBc hBsa hgap
    (norm_topEigenvector_le_one A j)
    (fun hpos ↦ ⟨norm_topEigenvector_eq_one hAc hAsa hpos le_rfl,
      apply_topEigenvector_eq_smul hAc hAsa hpos le_rfl⟩) hv hBv).2

/-- **Master Courant–Fischer eigenvector perturbation theorem (`sign • u - v` form)**: for compact
self-adjoint operators `A, B : H →L[ℝ] H`, if `0 < spectralGapAt B.variationalEigenvalue j`, then
`‖sign ⟪A.topEigenvector j, B.topEigenvector j⟫ • A.topEigenvector j - B.topEigenvector j‖ ≤`
`(2 * √2 / spectralGapAt B.variationalEigenvalue j) * ‖A - B‖`. -/
theorem norm_sign_smul_topEigenvector_sub_le {A B : H →L[ℝ] H}
    (hAc : IsCompactOperator A) (hAsa : IsSelfAdjoint A)
    (hBc : IsCompactOperator B) (hBsa : IsSelfAdjoint B)
    {j : ℕ} (hgap : 0 < spectralGapAt B.variationalEigenvalue j) :
    ‖Real.sign ⟪A.topEigenvector j, B.topEigenvector j⟫_ℝ • A.topEigenvector j -
        B.topEigenvector j‖ ≤
      (2 * √2 / spectralGapAt B.variationalEigenvalue j) * ‖A - B‖ := by
  have hBpos : 0 < B.variationalEigenvalue j := by
    linarith [spectralGapAt_le_sub_succ B.variationalEigenvalue j,
      variationalEigenvalue_nonneg B (j + 1)]
  exact norm_sign_smul_topEigenvector_sub_eigenvector_le hAc hAsa hBc hBsa hgap
    (norm_topEigenvector_eq_one hBc hBsa hBpos le_rfl)
    (apply_topEigenvector_eq_smul hBc hBsa hBpos le_rfl)

/-- **Master Courant–Fischer eigenvector perturbation theorem (`u - sign • v` form)**: symmetric
sign placement of `norm_sign_smul_topEigenvector_sub_le`. -/
theorem norm_topEigenvector_sub_sign_smul_le {A B : H →L[ℝ] H}
    (hAc : IsCompactOperator A) (hAsa : IsSelfAdjoint A)
    (hBc : IsCompactOperator B) (hBsa : IsSelfAdjoint B)
    {j : ℕ} (hgap : 0 < spectralGapAt B.variationalEigenvalue j) :
    ‖A.topEigenvector j -
        Real.sign ⟪A.topEigenvector j, B.topEigenvector j⟫_ℝ • B.topEigenvector j‖ ≤
      (2 * √2 / spectralGapAt B.variationalEigenvalue j) * ‖A - B‖ := by
  have hBpos : 0 < B.variationalEigenvalue j := by
    linarith [spectralGapAt_le_sub_succ B.variationalEigenvalue j,
      variationalEigenvalue_nonneg B (j + 1)]
  exact norm_topEigenvector_sub_sign_smul_eigenvector_le hAc hAsa hBc hBsa hgap
    (norm_topEigenvector_eq_one hBc hBsa hBpos le_rfl)
    (apply_topEigenvector_eq_smul hBc hBsa hBpos le_rfl)

end TopEigenvector

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem decreasingRearrangement_fin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    let r : Fin 2 → ℝ := ![a, b]
    TauCeti.decreasingRearrangement r 0 = a ∧
      TauCeti.decreasingRearrangement r 1 = b ∧
      TauCeti.decreasingRearrangement r 2 = 0 := by
  intro r
  have hbdd : BddAbove (Set.range r) := Set.Finite.bddAbove (Set.finite_range r)
  have hr_le : ∀ i : Fin 2, r i ≤ a := fun i ↦ by fin_cases i <;> simp [r, hba]
  have h0 : TauCeti.decreasingRearrangement r 0 = a := by
    refine le_antisymm ?_ ?_
    · exact TauCeti.decreasingRearrangement_le_of_card_le ha (s := ∅) (by simp) fun i _ ↦ hr_le i
    · exact TauCeti.le_decreasingRearrangement hbdd (s := {0}) (by simp) fun i hi ↦ by
        rw [Finset.mem_singleton.1 hi]; simp [r]
  have h1 : TauCeti.decreasingRearrangement r 1 = b := by
    refine le_antisymm ?_ ?_
    · exact TauCeti.decreasingRearrangement_le_of_card_le hb (s := {0}) (by simp) fun i hi ↦ by
        fin_cases i
        · exact (hi (Finset.mem_singleton_self 0)).elim
        · simp [r]
    · exact TauCeti.le_decreasingRearrangement hbdd (s := Finset.univ) (by simp) fun i _ ↦ by
        fin_cases i <;> simp [r, hba]
  have h2 : TauCeti.decreasingRearrangement r 2 = 0 := by
    refine le_antisymm ?_ (TauCeti.decreasingRearrangement_nonneg 2)
    exact TauCeti.decreasingRearrangement_le_of_card_le le_rfl (s := Finset.univ) (by simp)
      fun i hi ↦ (hi (Finset.mem_univ i)).elim
  exact ⟨h0, h1, h2⟩

/-- **Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: the diagonal operator with
eigenvalues `3` and `1` is compact, self-adjoint, and positive, has exact top eigenvalues
`3, 1, 0`, positive spectral gaps `2` and `1`, and an orthonormal `topEigenvector` pair
satisfying the eigenvalue equations. -/
theorem topEigenvalue_diag_fin2_witness :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsCompactOperator D ∧ IsSelfAdjoint D ∧ D.IsPositive ∧
      D.variationalEigenvalue 0 = 3 ∧ D.variationalEigenvalue 1 = 1 ∧
        D.variationalEigenvalue 2 = 0 ∧
      spectralGapAt D.variationalEigenvalue 0 = 2 ∧ spectralGapAt D.variationalEigenvalue 1 = 1 ∧
      ‖D.topEigenvector 0‖ = 1 ∧ D (D.topEigenvector 0) = (3 : ℝ) • D.topEigenvector 0 ∧
      ‖D.topEigenvector 1‖ = 1 ∧ D (D.topEigenvector 1) = (1 : ℝ) • D.topEigenvector 1 ∧
      ⟪D.topEigenvector 0, D.topEigenvector 1⟫_ℝ = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (3 : ℝ) • rankOne ℝ (b 0) (b 0) + (1 : ℝ) • rankOne ℝ (b 1) (b 1)
  have hD_eig : ∀ i : Fin 2, D (b i) = (![(3 : ℝ), 1] i) • b i := fun i ↦ by
    fin_cases i
    · simp [D, rankOne_apply, b.orthonormal.1 0, b.orthonormal.2 (show (1 : Fin 2) ≠ 0 by decide)]
    · simp [D, rankOne_apply, b.orthonormal.1 1, b.orthonormal.2 (show (0 : Fin 2) ≠ 1 by decide)]
  have hDc : IsCompactOperator D := isCompactOperator_of_locallyCompactSpace_dom D
  have hDsa : IsSelfAdjoint D := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪(3 : ℝ) • rankOne ℝ (b 0) (b 0) x + (1 : ℝ) • rankOne ℝ (b 1) (b 1) x, y⟫_ℝ =
      ⟪x, (3 : ℝ) • rankOne ℝ (b 0) (b 0) y + (1 : ℝ) • rankOne ℝ (b 1) (b 1) y⟫_ℝ
    simp only [rankOne_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [real_inner_comm x (b 0), real_inner_comm x (b 1)]
    ring
  have hDpos : D.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff']
    refine ⟨hDsa, fun x ↦ ?_⟩
    change 0 ≤ ⟪(3 : ℝ) • rankOne ℝ (b 0) (b 0) x + (1 : ℝ) • rankOne ℝ (b 1) (b 1) x, x⟫_ℝ
    simp only [rankOne_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    nlinarith [sq_nonneg ⟪b 0, x⟫_ℝ, sq_nonneg ⟪b 1, x⟫_ℝ]
  obtain ⟨h0, h1, h2⟩ := decreasingRearrangement_fin2 (a := 3) (b := 1) (by norm_num) (by norm_num)
    (by norm_num)
  have htop0 : D.variationalEigenvalue 0 = 3 :=
    (topEigenvalue_eq_decreasingRearrangement b hD_eig 0).trans h0
  have htop1 : D.variationalEigenvalue 1 = 1 :=
    (topEigenvalue_eq_decreasingRearrangement b hD_eig 1).trans h1
  have htop2 : D.variationalEigenvalue 2 = 0 :=
    (topEigenvalue_eq_decreasingRearrangement b hD_eig 2).trans h2
  have hpos1 : 0 < D.variationalEigenvalue 1 := by rw [htop1]; norm_num
  refine ⟨D, hDc, hDsa, hDpos, htop0, htop1, htop2, ?_, ?_,
    norm_topEigenvector_eq_one hDc hDsa hpos1 (by decide),
    by
      simpa only [htop0] using apply_topEigenvector_eq_smul hDc hDsa hpos1 (k := 0) (by decide),
    norm_topEigenvector_eq_one hDc hDsa hpos1 le_rfl,
    by simpa only [htop1] using apply_topEigenvector_eq_smul hDc hDsa hpos1 le_rfl,
    inner_topEigenvector_eq_zero hDc hDsa hpos1 (by decide) le_rfl⟩
  · rw [spectralGapAt_zero, htop0, htop1]; norm_num
  · rw [spectralGapAt_succ, htop0, htop1, htop2]; norm_num

/-- **Sharpness witness when the spectral gap vanishes**: for `B = id` on `EuclideanSpace ℝ (Fin 2)`
(repeated eigenvalue `1 = 1`, spectral gap `0`), for every `ε > 0` there is a compact positive
self-adjoint perturbation `A` with `‖A - B‖ = ε` whose top eigenvector `A.topEigenvector 0` is
orthogonal to `B.topEigenvector 0`, hence at distance `√2` from `± B.topEigenvector 0`. -/
theorem exists_sharpness_zero_spectralGap_fin2 {ε : ℝ} (hε : 0 < ε) :
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    B.variationalEigenvalue 0 = 1 ∧ B.variationalEigenvalue 1 = 1 ∧
      spectralGapAt B.variationalEigenvalue 0 = 0 ∧
    ∃ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsCompactOperator A ∧ IsSelfAdjoint A ∧ A.IsPositive ∧ ‖A - B‖ = ε ∧
      ⟪A.topEigenvector 0, B.topEigenvector 0⟫_ℝ = 0 ∧
      ∀ s : ℝ, |s| = 1 → ‖A.topEigenvector 0 - s • B.topEigenvector 0‖ = √2 := by
  intro B
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  have hB_eig : ∀ i : Fin 2, B (b i) = (![(1 : ℝ), 1] i) • b i := fun i ↦ by
    fin_cases i <;> simp [B]
  obtain ⟨hB0_eq, hB1_eq, _⟩ :=
    decreasingRearrangement_fin2 (a := 1) (b := 1) zero_le_one zero_le_one le_rfl
  have hB0 : B.variationalEigenvalue 0 = 1 :=
    (topEigenvalue_eq_decreasingRearrangement b hB_eig 0).trans hB0_eq
  have hB1 : B.variationalEigenvalue 1 = 1 :=
    (topEigenvalue_eq_decreasingRearrangement b hB_eig 1).trans hB1_eq
  have hBgap : spectralGapAt B.variationalEigenvalue 0 = 0 := by
    rw [spectralGapAt_zero, hB0, hB1, sub_self]
  have hBc : IsCompactOperator B := isCompactOperator_of_locallyCompactSpace_dom B
  have hBsa : IsSelfAdjoint B := isPositive_id.isSelfAdjoint
  have hBpos1 : 0 < B.variationalEigenvalue 1 := by rw [hB1]; norm_num
  let w₀ := B.topEigenvector 0
  let w₁ := B.topEigenvector 1
  have hw₀ : ‖w₀‖ = 1 := norm_topEigenvector_eq_one hBc hBsa hBpos1 (by decide)
  have hw₁ : ‖w₁‖ = 1 := norm_topEigenvector_eq_one hBc hBsa hBpos1 le_rfl
  have hw_orth : ⟪w₀, w₁⟫_ℝ = 0 := inner_topEigenvector_eq_zero hBc hBsa hBpos1 (by decide) le_rfl
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    B + ε • rankOne ℝ w₁ w₁
  have hAc : IsCompactOperator A := isCompactOperator_of_locallyCompactSpace_dom A
  have hAsa : IsSelfAdjoint A := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪B x + ε • rankOne ℝ w₁ w₁ x, y⟫_ℝ = ⟪x, B y + ε • rankOne ℝ w₁ w₁ y⟫_ℝ
    simp only [B, ContinuousLinearMap.id_apply, rankOne_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm x w₁]
    ring
  have hApos : A.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff']
    refine ⟨hAsa, fun x ↦ ?_⟩
    change 0 ≤ ⟪B x + ε • rankOne ℝ w₁ w₁ x, x⟫_ℝ
    simp only [B, ContinuousLinearMap.id_apply, rankOne_apply, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖x‖, sq_nonneg ⟪w₁, x⟫_ℝ]
  have hAB_norm : ‖A - B‖ = ε := by
    have hdiff : A - B = ε • rankOne ℝ w₁ w₁ := by ext x; simp [A]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have hr1 : ‖rankOne ℝ w₁ w₁‖ = 1 := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
        rw [rankOne_apply, norm_smul, Real.norm_eq_abs, hw₁, mul_one, one_mul]
        simpa [hw₁] using abs_real_inner_le_norm w₁ x
      · have h1 := (rankOne ℝ w₁ w₁).le_opNorm w₁
        rw [rankOne_apply, real_inner_self_eq_norm_sq, hw₁, one_pow, one_smul, hw₁, mul_one] at h1
        exact h1
    rw [hr1, mul_one]
  let wFam : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![w₁, w₀]
  have hwFam_ortho : Orthonormal ℝ wFam := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [wFam, hw₀, hw₁]
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simp [wFam, real_inner_comm, hw_orth]
      · simp [wFam, hw_orth]
      · exact (hij rfl).elim
  have hwFam_top : Submodule.span ℝ (Set.range wFam) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hwFam_ortho.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin]
  let bW : HilbertBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (OrthonormalBasis.mk hwFam_ortho hwFam_top.ge).toHilbertBasis
  have hbW_apply : ∀ i : Fin 2, bW i = wFam i := fun i ↦ by
    simp [bW, OrthonormalBasis.coe_toHilbertBasis]
  have hA_eig : ∀ i : Fin 2, A (bW i) = (![1 + ε, 1] i) • bW i := fun i ↦ by
    fin_cases i
    · change A (bW 0) = (1 + ε) • bW 0
      rw [hbW_apply]
      change B w₁ + ε • rankOne ℝ w₁ w₁ w₁ = (1 + ε) • w₁
      rw [rankOne_apply, real_inner_self_eq_norm_sq, hw₁, one_pow, one_smul]
      simp [B, add_smul]
    · change A (bW 1) = (1 : ℝ) • bW 1
      rw [hbW_apply]
      change B w₀ + ε • rankOne ℝ w₁ w₁ w₀ = (1 : ℝ) • w₀
      rw [rankOne_apply, real_inner_comm, hw_orth, zero_smul, smul_zero, add_zero]
      simp [B]
  obtain ⟨hA0_eq, _, _⟩ := decreasingRearrangement_fin2 (a := 1 + ε) (b := 1)
    (by linarith) zero_le_one (by linarith)
  have hA0 : A.variationalEigenvalue 0 = 1 + ε :=
    (topEigenvalue_eq_decreasingRearrangement bW hA_eig 0).trans hA0_eq
  have hA0_pos : 0 < A.variationalEigenvalue 0 := by linarith
  have huA_norm : ‖A.topEigenvector 0‖ = 1 :=
    norm_topEigenvector_eq_one hAc hAsa hA0_pos le_rfl
  have huA_eig : A (A.topEigenvector 0) = (1 + ε) • A.topEigenvector 0 := by
    simpa [hA0] using apply_topEigenvector_eq_smul hAc hAsa hA0_pos le_rfl
  have horth_AB : ⟪A.topEigenvector 0, w₀⟫_ℝ = 0 := by
    have hAw₀ : A w₀ = w₀ := by
      change B w₀ + ε • rankOne ℝ w₁ w₁ w₀ = w₀
      rw [rankOne_apply, real_inner_comm, hw_orth, zero_smul, smul_zero, add_zero]
      rfl
    have h1 : (1 + ε) * ⟪A.topEigenvector 0, w₀⟫_ℝ = ⟪A.topEigenvector 0, w₀⟫_ℝ := by
      calc (1 + ε) * ⟪A.topEigenvector 0, w₀⟫_ℝ
          = ⟪A (A.topEigenvector 0), w₀⟫_ℝ := by rw [huA_eig, inner_smul_left]; simp
        _ = ⟪A.topEigenvector 0, A w₀⟫_ℝ := hAsa.isSymmetric (A.topEigenvector 0) w₀
        _ = ⟪A.topEigenvector 0, w₀⟫_ℝ := by rw [hAw₀]
    nlinarith
  refine ⟨hB0, hB1, hBgap, A, hAc, hAsa, hApos, hAB_norm, horth_AB, fun s hs ↦ ?_⟩
  have hsq : ‖A.topEigenvector 0 - s • w₀‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, huA_norm, norm_smul, Real.norm_eq_abs, hs, hw₀, inner_smul_right,
      horth_AB]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (A.topEigenvector 0 - s • w₀)), hsq]

end Witnesses

end ContinuousLinearMap
