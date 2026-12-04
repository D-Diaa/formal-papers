module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Hessian Spectral Bounds and Affine Laplacian Transfer

Coordinate-free Frobenius norm, determinant, and Hessian spectral transfer lemmas for convex `C²`
solutions of the Monge–Ampère equation `λ ≤ det D²u ≤ Λ`:

* `frobSq`: coordinate-free Frobenius norm squared of a linear endomorphism `A : E →ₗ[ℝ] E`,
  together with operator-norm, nested-section, contracted-section, and spectral-inverse bounds;
* `det_fderiv_gradient_ge_of_smul_le_mongeAmpereMeasure` and
  `det_fderiv_gradient_le_of_mongeAmpereMeasure_le_smul`: pointwise Hessian determinant bounds
  from Aleksandrov Monge–Ampère measure bounds;
* `laplacian_le_mul_frobSq_mul_laplacian_affine` and `mul_frobSq_le_laplacian_affine`: pointwise
  two-sided Hessian/Laplacian transfer across an affine normalization of a convex section.
-/

public section

noncomputable section

namespace TauCeti.PDE.MongeAmpere

open Filter InnerProductSpace Laplacian MeasureTheory Measure Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Coordinate-free Frobenius norm squared and affine geometry -/

/-- Every affine equivalence on a finite-dimensional real normed space is `C^m`. -/
theorem affineEquiv_contDiff (T : E ≃ᵃ[ℝ] E) {m : WithTop ℕ∞} :
    ContDiff ℝ m (T : E → E) := by
  have hEq : (T : E → E) =
      fun x ↦ (T.linear : E →ₗ[ℝ] E).toContinuousLinearMap x + T 0 := by
    funext x
    have h := (T : E →ᵃ[ℝ] E).linear_apply_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at h
    exact eq_add_of_sub_eq h.symm
  rw [hEq]
  exact (T.linear : E →ₗ[ℝ] E).toContinuousLinearMap.contDiff.add contDiff_const

/-- The coordinate-free Frobenius norm squared `∑ i, ‖A (b i)‖²` of `A : E →ₗ[ℝ] E`
in the standard orthonormal basis `b = stdOrthonormalBasis ℝ E`. -/
def frobSq (A : E →ₗ[ℝ] E) : ℝ :=
  ∑ i, ‖A (stdOrthonormalBasis ℝ E i)‖ ^ 2

theorem frobSq_eq (A : E →ₗ[ℝ] E) :
    frobSq A = ∑ i, ‖A (stdOrthonormalBasis ℝ E i)‖ ^ 2 := by
  rw [frobSq]

theorem frobSq_nonneg (A : E →ₗ[ℝ] E) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobSq_pos_of_equiv [Nontrivial E] (A : E ≃ₗ[ℝ] E) :
    0 < frobSq (A : E →ₗ[ℝ] E) := by
  set b := stdOrthonormalBasis ℝ E
  have hpos : 0 < finrank ℝ E := finrank_pos
  let i₀ : Fin (finrank ℝ E) := ⟨0, hpos⟩
  have hbi : b i₀ ≠ 0 := by
    intro h0
    have h1 := b.norm_eq_one i₀
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hAi : A (b i₀) ≠ 0 := fun h ↦ hbi (A.injective (by simpa using h))
  have hterm : 0 < ‖A (b i₀)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hAi)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖A (b i)‖) (Finset.mem_univ i₀))

theorem opNorm_sq_le_frobSq (A : E →ₗ[ℝ] E) :
    ‖A.toContinuousLinearMap‖ ^ 2 ≤ frobSq A := by
  set b := stdOrthonormalBasis ℝ E
  have hle : ‖A.toContinuousLinearMap‖ ≤ Real.sqrt (frobSq A) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    have hv : v = ∑ i, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
    have hAv : A v = ∑ i, ⟪b i, v⟫_ℝ • A (b i) := by
      conv_lhs => rw [hv]
      simp only [_root_.map_sum, map_smul]
    have hparseval : ∑ i, |⟪b i, v⟫_ℝ| ^ 2 = ‖v‖ ^ 2 := by
      have h := b.sum_sq_norm_inner_right v
      simpa only [Real.norm_eq_abs] using h
    calc ‖A.toContinuousLinearMap v‖
        = ‖∑ i, ⟪b i, v⟫_ℝ • A (b i)‖ := by
          rw [LinearMap.coe_toContinuousLinearMap', hAv]
      _ ≤ ∑ i, ‖⟪b i, v⟫_ℝ • A (b i)‖ := norm_sum_le _ _
      _ = ∑ i, |⟪b i, v⟫_ℝ| * ‖A (b i)‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Real.sqrt (∑ i, |⟪b i, v⟫_ℝ| ^ 2) * Real.sqrt (∑ i, ‖A (b i)‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
      _ = Real.sqrt (frobSq A) * ‖v‖ := by
          rw [hparseval, Real.sqrt_sq (norm_nonneg v), mul_comm, frobSq]
  calc ‖A.toContinuousLinearMap‖ ^ 2
      ≤ (Real.sqrt (frobSq A)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = frobSq A := Real.sq_sqrt (frobSq_nonneg A)

theorem frobSq_le_finrank_mul_opNorm_sq (A : E →ₗ[ℝ] E) :
    frobSq A ≤ finrank ℝ E * ‖A.toContinuousLinearMap‖ ^ 2 := by
  set b := stdOrthonormalBasis ℝ E
  calc frobSq A = ∑ i, ‖A.toContinuousLinearMap (b i)‖ ^ 2 := rfl
    _ ≤ ∑ _i : Fin (finrank ℝ E), ‖A.toContinuousLinearMap‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : ‖A.toContinuousLinearMap (b i)‖ ≤ ‖A.toContinuousLinearMap‖ := by
          simpa [b.norm_eq_one i] using A.toContinuousLinearMap.le_opNorm (b i)
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = finrank ℝ E * ‖A.toContinuousLinearMap‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [FiniteDimensional ℝ E] in
/-- Linear norm bound on `T₂.linear ∘ T₁.symm.linear` when `S₁ ⊆ S₂` are normalized. -/
private lemma norm_comp_symm_le_of_nested {S₁ S₂ : Set E} {T₁ T₂ : E ≃ᵃ[ℝ] E}
    {r : ℝ} (hr : 0 < r) (h₁ : ball 0 r ⊆ T₁ '' S₁) (h₂ : T₂ '' S₂ ⊆ ball 0 1)
    (hsub : S₁ ⊆ S₂) (w : E) :
    ‖(T₂.linear : E →ₗ[ℝ] E) ((T₁.symm.linear : E →ₗ[ℝ] E) w)‖ ≤
      (4 / r) * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  set s : ℝ := r / (2 * ‖w‖)
  have hs : 0 < s := by positivity
  have h0_mem : (0 : E) ∈ T₁ '' S₁ := h₁ (mem_ball_self hr)
  have hw'_mem : s • w ∈ T₁ '' S₁ := by
    refine h₁ ?_
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le]
    dsimp only [s]
    have : r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp
    linarith
  have hx₀ : T₁.symm 0 ∈ S₁ := by
    rcases h0_mem with ⟨x, hx, hx0⟩
    simpa [← hx0] using hx
  have hx₁ : T₁.symm (s • w) ∈ S₁ := by
    rcases hw'_mem with ⟨x, hx, hxw⟩
    simpa [← hxw] using hx
  have hT₂x₀ : T₂ (T₁.symm 0) ∈ ball 0 1 := h₂ ⟨T₁.symm 0, hsub hx₀, rfl⟩
  have hT₂x₁ : T₂ (T₁.symm (s • w)) ∈ ball 0 1 :=
    h₂ ⟨T₁.symm (s • w), hsub hx₁, rfl⟩
  have hdist : ‖T₂ (T₁.symm (s • w)) - T₂ (T₁.symm 0)‖ ≤ 2 := by
    have h0' : ‖T₂ (T₁.symm 0)‖ < 1 := mem_ball_zero_iff.1 hT₂x₀
    have h1' : ‖T₂ (T₁.symm (s • w))‖ < 1 := mem_ball_zero_iff.1 hT₂x₁
    calc ‖T₂ (T₁.symm (s • w)) - T₂ (T₁.symm 0)‖
        ≤ ‖T₂ (T₁.symm (s • w))‖ + ‖T₂ (T₁.symm 0)‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hdiff1 : T₁.symm (s • w) - T₁.symm 0 =
      (T₁.symm.linear : E →ₗ[ℝ] E) (s • w) := by
    simpa using ((T₁.symm : E →ᵃ[ℝ] E).linear_apply_vsub (s • w) 0).symm
  have hdiff2 : T₂ (T₁.symm (s • w)) - T₂ (T₁.symm 0) =
      (T₂.linear : E →ₗ[ℝ] E) (T₁.symm (s • w) - T₁.symm 0) := by
    simpa using
      ((T₂ : E →ᵃ[ℝ] E).linear_apply_vsub (T₁.symm (s • w)) (T₁.symm 0)).symm
  rw [hdiff2, hdiff1, map_smul, map_smul, norm_smul, Real.norm_of_nonneg hs.le] at hdist
  have hmul : s *
      ‖(T₂.linear : E →ₗ[ℝ] E) ((T₁.symm.linear : E →ₗ[ℝ] E) w)‖ ≤ 2 := hdist
  have : ‖(T₂.linear : E →ₗ[ℝ] E) ((T₁.symm.linear : E →ₗ[ℝ] E) w)‖ ≤ 2 / s :=
    (le_div_iff₀ hs).2 (by linarith)
  refine this.trans_eq ?_
  dsimp only [s]
  field_simp
  ring

theorem frobSq_le_of_nested_normalized {S₁ S₂ : Set E} {T₁ T₂ : E ≃ᵃ[ℝ] E} {r : ℝ}
    (hr : 0 < r) (h₁ : ball 0 r ⊆ T₁ '' S₁) (h₂ : T₂ '' S₂ ⊆ ball 0 1)
    (hsub : S₁ ⊆ S₂) :
    frobSq (T₂.linear : E →ₗ[ℝ] E) ≤
      (16 / r ^ 2) * frobSq (T₁.linear : E →ₗ[ℝ] E) := by
  set b := stdOrthonormalBasis ℝ E
  rw [frobSq, frobSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hkey := norm_comp_symm_le_of_nested hr h₁ h₂ hsub ((T₁.linear : E →ₗ[ℝ] E) (b i))
  have hid :
      (T₁.symm.linear : E →ₗ[ℝ] E) ((T₁.linear : E →ₗ[ℝ] E) (b i)) = b i := by
    simp
  rw [hid] at hkey
  calc ‖(T₂.linear : E →ₗ[ℝ] E) (b i)‖ ^ 2
      ≤ ((4 / r) * ‖(T₁.linear : E →ₗ[ℝ] E) (b i)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hkey 2
    _ = 16 / r ^ 2 * ‖(T₁.linear : E →ₗ[ℝ] E) (b i)‖ ^ 2 := by ring

theorem frobSq_le_of_contracted_normalized {S₁ S₂ : Set E} {T₁ T₂ : E ≃ᵃ[ℝ] E} {y : E}
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (h₂ : ball 0 r ⊆ T₂ '' S₂)
    (h₁ : T₁ '' S₁ ⊆ ball 0 1) (hsub : ∀ x ∈ S₂, y + t • (x - y) ∈ S₁) :
    frobSq (T₁.linear : E →ₗ[ℝ] E) ≤
      (16 / (t ^ 2 * r ^ 2)) * frobSq (T₂.linear : E →ₗ[ℝ] E) := by
  set b := stdOrthonormalBasis ℝ E
  have hstep : ∀ w : E,
      ‖(T₁.linear : E →ₗ[ℝ] E) ((T₂.symm.linear : E →ₗ[ℝ] E) w)‖ ≤
        (4 / (t * r)) * ‖w‖ := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    set s : ℝ := r / (2 * ‖w‖)
    have hs : 0 < s := by positivity
    have hx₀ : T₂.symm 0 ∈ S₂ := by
      rcases h₂ (mem_ball_self hr) with ⟨x, hx, hx0⟩
      simpa [← hx0] using hx
    have hx₁ : T₂.symm (s • w) ∈ S₂ := by
      have hmem : s • w ∈ T₂ '' S₂ := by
        refine h₂ ?_
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le]
        dsimp only [s]
        have : r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp
        linarith
      rcases hmem with ⟨x, hx, hxw⟩
      simpa [← hxw] using hx
    set p₀ : E := y + t • (T₂.symm 0 - y)
    set p₁ : E := y + t • (T₂.symm (s • w) - y)
    have hp₀ : T₁ p₀ ∈ ball 0 1 := h₁ ⟨p₀, hsub _ hx₀, rfl⟩
    have hp₁ : T₁ p₁ ∈ ball 0 1 := h₁ ⟨p₁, hsub _ hx₁, rfl⟩
    have hdist : ‖T₁ p₁ - T₁ p₀‖ ≤ 2 := by
      have h0' : ‖T₁ p₀‖ < 1 := mem_ball_zero_iff.1 hp₀
      have h1' : ‖T₁ p₁‖ < 1 := mem_ball_zero_iff.1 hp₁
      calc ‖T₁ p₁ - T₁ p₀‖ ≤ ‖T₁ p₁‖ + ‖T₁ p₀‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    have hpdiff : p₁ - p₀ = t • (T₂.symm (s • w) - T₂.symm 0) := by
      simp only [p₁, p₀]; module
    have hdiff2 : T₂.symm (s • w) - T₂.symm 0 =
        (T₂.symm.linear : E →ₗ[ℝ] E) (s • w) := by
      simpa using ((T₂.symm : E →ᵃ[ℝ] E).linear_apply_vsub (s • w) 0).symm
    have hdiff1 : T₁ p₁ - T₁ p₀ = (T₁.linear : E →ₗ[ℝ] E) (p₁ - p₀) := by
      simpa using ((T₁ : E →ᵃ[ℝ] E).linear_apply_vsub p₁ p₀).symm
    rw [hdiff1, hpdiff, hdiff2, map_smul, map_smul, map_smul, smul_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg ht.le hs.le)] at hdist
    have hts : 0 < t * s := mul_pos ht hs
    have : ‖(T₁.linear : E →ₗ[ℝ] E) ((T₂.symm.linear : E →ₗ[ℝ] E) w)‖ ≤
        2 / (t * s) :=
      (le_div_iff₀ hts).2 (by linarith)
    refine this.trans_eq ?_
    dsimp only [s]
    field_simp
    ring
  rw [frobSq, frobSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hkey := hstep ((T₂.linear : E →ₗ[ℝ] E) (b i))
  have hid :
      (T₂.symm.linear : E →ₗ[ℝ] E) ((T₂.linear : E →ₗ[ℝ] E) (b i)) = b i := by
    simp
  rw [hid] at hkey
  calc ‖(T₁.linear : E →ₗ[ℝ] E) (b i)‖ ^ 2
      ≤ ((4 / (t * r)) * ‖(T₂.linear : E →ₗ[ℝ] E) (b i)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hkey 2
    _ = 16 / (t ^ 2 * r ^ 2) * ‖(T₂.linear : E →ₗ[ℝ] E) (b i)‖ ^ 2 := by ring

theorem opNorm_symm_linear_le_of_normalized {S : Set E} {T : E ≃ᵃ[ℝ] E} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hTr : ball 0 r ⊆ T '' S) (hSR : S ⊆ ball 0 R) :
    ‖(T.symm.linear : E →ₗ[ℝ] E).toContinuousLinearMap‖ ≤ 4 * R / r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  set s : ℝ := r / (2 * ‖w‖)
  have hs : 0 < s := by positivity
  have hx₀ : T.symm 0 ∈ S := by
    rcases hTr (mem_ball_self hr) with ⟨x, hx, hx0⟩
    simpa [← hx0] using hx
  have hx₁ : T.symm (s • w) ∈ S := by
    have hmem : s • w ∈ T '' S := by
      refine hTr ?_
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le]
      dsimp only [s]
      have : r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp
      linarith
    rcases hmem with ⟨x, hx, hxw⟩
    simpa [← hxw] using hx
  have hdist : ‖T.symm (s • w) - T.symm 0‖ ≤ 2 * R := by
    have h0' : ‖T.symm 0‖ < R := mem_ball_zero_iff.1 (hSR hx₀)
    have h1' : ‖T.symm (s • w)‖ < R := mem_ball_zero_iff.1 (hSR hx₁)
    calc ‖T.symm (s • w) - T.symm 0‖
        ≤ ‖T.symm (s • w)‖ + ‖T.symm 0‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith
  have hdiff : T.symm (s • w) - T.symm 0 = (T.symm.linear : E →ₗ[ℝ] E) (s • w) := by
    simpa using ((T.symm : E →ᵃ[ℝ] E).linear_apply_vsub (s • w) 0).symm
  rw [hdiff, map_smul, norm_smul, Real.norm_of_nonneg hs.le] at hdist
  have hle : ‖(T.symm.linear : E →ₗ[ℝ] E) w‖ ≤ 2 * R / s :=
    (le_div_iff₀ hs).2 (by linarith)
  rw [LinearMap.coe_toContinuousLinearMap']
  refine hle.trans_eq ?_
  dsimp only [s]
  field_simp
  ring

/-- Spectral inverse Frobenius bound: if `B : E ≃ₗ[ℝ] E` has `‖B‖ ≤ M` and
`|det B| ≥ d > 0`, then `frobSq B⁻¹ ≤ finrank ℝ E * M^(2(n-1)) / d²`. -/
theorem frobSq_inv_le_of_opNorm_le_and_det_ge {B : E ≃ₗ[ℝ] E} {M d : ℝ}
    (hM : 0 < M) (hd : 0 < d) (hB : ‖(B : E →ₗ[ℝ] E).toContinuousLinearMap‖ ≤ M)
    (hdet : d ≤ |LinearMap.det (B : E →ₗ[ℝ] E)|) :
    frobSq (B.symm : E →ₗ[ℝ] E) ≤
      finrank ℝ E * M ^ (2 * (finrank ℝ E - 1)) / d ^ 2 := by
  set n := finrank ℝ E
  set Bl : E →ₗ[ℝ] E := (B : E →ₗ[ℝ] E)
  set P : E →ₗ[ℝ] E := LinearMap.adjoint Bl ∘ₗ Bl
  have hP_pos : P.IsPositive := by
    refine ⟨?_, fun v ↦ ?_⟩
    · intro x y
      simp only [P, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
        LinearMap.adjoint_inner_right]
    · simp only [P, LinearMap.comp_apply, LinearMap.adjoint_inner_left]
      exact real_inner_self_nonneg
  set ev := hP_pos.isSymmetric.eigenvalues rfl
  set b := hP_pos.isSymmetric.eigenvectorBasis rfl
  have hev_nn : ∀ i, 0 ≤ ev i := hP_pos.nonneg_eigenvalues rfl
  have hev_le : ∀ i, ev i ≤ M ^ 2 := fun i ↦ by
    have h1 : ⟪P (b i), b i⟫_ℝ = ev i := by
      rw [hP_pos.isSymmetric.apply_eigenvectorBasis rfl i, inner_smul_left,
        real_inner_self_eq_norm_sq, b.norm_eq_one i]
      simp [ev]
    have h2 : ⟪P (b i), b i⟫_ℝ = ‖Bl (b i)‖ ^ 2 := by
      simp only [P, LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    have h3 : ‖Bl (b i)‖ ≤ M := by
      have := Bl.toContinuousLinearMap.le_opNorm (b i)
      rw [LinearMap.coe_toContinuousLinearMap', b.norm_eq_one i, mul_one] at this
      exact this.trans hB
    rw [← h1, h2]
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hdetP : P.det = (Bl.det) ^ 2 := by
    set std0 := stdOrthonormalBasis ℝ E
    rw [LinearMap.det_comp, ← LinearMap.det_toMatrix std0.toBasis (LinearMap.adjoint Bl),
      ← LinearMap.det_toMatrix std0.toBasis Bl, LinearMap.toMatrix_adjoint std0 std0 Bl,
      Matrix.det_conjTranspose, star_trivial, sq]
  have hprod : d ^ 2 ≤ ∏ i : Fin n, ev i := by
    have h1 : P.det = ∏ i : Fin n, ev i := by
      simpa using hP_pos.isSymmetric.det_eq_prod_eigenvalues rfl
    rw [← h1, hdetP, ← sq_abs Bl.det]
    exact pow_le_pow_left₀ hd.le hdet 2
  have hev_lo : ∀ i : Fin n, d ^ 2 / (M ^ 2) ^ (n - 1) ≤ ev i := fun i ↦ by
    have hprod_split : ∏ j : Fin n, ev j = ev i * ∏ j ∈ Finset.univ.erase i, ev j :=
      (Finset.mul_prod_erase Finset.univ ev (Finset.mem_univ i)).symm
    have hrest : ∏ j ∈ Finset.univ.erase i, ev j ≤ (M ^ 2) ^ (n - 1) := by
      calc ∏ j ∈ Finset.univ.erase i, ev j
          ≤ ∏ _j ∈ Finset.univ.erase i, M ^ 2 :=
            Finset.prod_le_prod₀ (fun j _ ↦ hev_nn j) (fun j _ ↦ hev_le j)
        _ = (M ^ 2) ^ (Finset.univ.erase i).card := Finset.prod_const _
        _ = (M ^ 2) ^ (n - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hle : d ^ 2 ≤ ev i * (M ^ 2) ^ (n - 1) := by
      calc d ^ 2 ≤ ∏ j : Fin n, ev j := hprod
        _ = ev i * ∏ j ∈ Finset.univ.erase i, ev j := hprod_split
        _ ≤ ev i * (M ^ 2) ^ (n - 1) := mul_le_mul_of_nonneg_left hrest (hev_nn i)
    exact (div_le_iff₀ (by positivity)).2 hle
  have hcoerc : ∀ v : E,
      (d ^ 2 / (M ^ 2) ^ (n - 1)) * ‖v‖ ^ 2 ≤ ‖Bl v‖ ^ 2 := fun v ↦ by
    have hinner : ‖Bl v‖ ^ 2 = ⟪P v, v⟫_ℝ := by
      simp only [P, LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    have hspec : ⟪P v, v⟫_ℝ = ∑ i : Fin n, ev i * (⟪b i, v⟫_ℝ) ^ 2 := by
      have hv : v = ∑ i : Fin n, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
      conv_lhs => rw [hv]
      have hPb : ∀ i, P (b i) = ev i • b i := hP_pos.isSymmetric.apply_eigenvectorBasis rfl
      simp only [_root_.map_sum, map_smul, hPb, smul_smul]
      rw [b.orthonormal.inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [starRingEnd_apply, star_trivial]
        ring
    have hparseval : ∑ i : Fin n, (⟪b i, v⟫_ℝ) ^ 2 = ‖v‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right v
    rw [hinner, hspec, ← hparseval, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hev_lo i) (sq_nonneg _)
  have hinv_pt : ∀ w : E, ‖(B.symm : E →ₗ[ℝ] E) w‖ ^ 2 ≤
      (M ^ (2 * (n - 1)) / d ^ 2) * ‖w‖ ^ 2 := fun w ↦ by
    have h := hcoerc ((B.symm : E →ₗ[ℝ] E) w)
    have hBw : Bl ((B.symm : E →ₗ[ℝ] E) w) = w := B.apply_symm_apply w
    rw [hBw] at h
    have hpow : (M ^ 2) ^ (n - 1) = M ^ (2 * (n - 1)) := (pow_mul M 2 (n - 1)).symm
    rw [hpow] at h
    have hpos_c : 0 < d ^ 2 / M ^ (2 * (n - 1)) := by positivity
    have h1 := (le_div_iff₀ hpos_c).2 (by linarith :
      ‖(B.symm : E →ₗ[ℝ] E) w‖ ^ 2 * (d ^ 2 / M ^ (2 * (n - 1))) ≤ ‖w‖ ^ 2)
    refine h1.trans_eq ?_
    field_simp
  set std := stdOrthonormalBasis ℝ E
  calc frobSq (B.symm : E →ₗ[ℝ] E)
      = ∑ i : Fin n, ‖(B.symm : E →ₗ[ℝ] E) (std i)‖ ^ 2 := rfl
    _ ≤ ∑ i : Fin n, (M ^ (2 * (n - 1)) / d ^ 2) * ‖std i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hinv_pt (std i)
    _ = ∑ _i : Fin n, (M ^ (2 * (n - 1)) / d ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [std.norm_eq_one i]; ring
    _ = n * (M ^ (2 * (n - 1)) / d ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = n * M ^ (2 * (n - 1)) / d ^ 2 := by ring

/-! ### Hessian spectral bounds and affine Laplacian transfer -/

section MeasureAndSpectrum

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Pointwise lower determinant bound from a lower Aleksandrov Monge–Ampère bound on a convex
`C²` function on an open set `G`. -/
theorem det_fderiv_gradient_ge_of_smul_le_mongeAmpereMeasure {G : Set E} [DecidablePred (· ∈ G)]
    {v : E → ℝ} {lam : ℝ≥0} (hGo : IsOpen G) (hv : ConvexOn ℝ G v)
    (hv_cd : ContDiffOn ℝ 2 v G)
    (hMAlo : (lam : ℝ≥0∞) • μ.restrict G ≤
      mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤)) :
    ∀ x ∈ G, (lam : ℝ) ≤ (fderiv ℝ (∇ v) x).det := by
  have hd : DifferentiableOn ℝ v G := fun x hx ↦
    ((hv_cd.contDiffAt (hGo.mem_nhds hx)).differentiableAt two_ne_zero).differentiableWithinAt
  have hd₂ : DifferentiableOn ℝ (∇ v) G := fun x hx ↦
    (((hv_cd.contDiffAt (hGo.mem_nhds hx)).eventually_differentiableAt_gradient
      le_rfl).self_of_nhds).differentiableWithinAt
  rw [mongeAmpereMeasure_ite_eq_withDensity_det μ hGo hv hd hd₂] at hMAlo
  have hcont : ContinuousOn (fun x ↦ (fderiv ℝ (∇ v) x).det) G := by
    intro x hx
    have h1 := (hv_cd.contDiffAt (hGo.mem_nhds hx)).continuousAt_fderiv_gradient le_rfl
    exact ((ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := E)).continuousAt.comp
      h1).continuousWithinAt
  intro x hx
  by_contra hlt
  push Not at hlt
  have hdet_nn : 0 ≤ (fderiv ℝ (∇ v) x).det := by
    have hpos : ((fderiv ℝ (∇ v) x : E →L[ℝ] E) : E →ₗ[ℝ] E).IsPositive :=
      hv.isPositive_of_hasFDerivAt_gradient (hGo.mem_nhds hx)
        (eventually_of_mem (hGo.mem_nhds hx) fun y hy ↦
          (hv_cd.contDiffAt (hGo.mem_nhds hy)).differentiableAt two_ne_zero)
        (((hv_cd.contDiffAt (hGo.mem_nhds hx)).eventually_differentiableAt_gradient
          le_rfl).self_of_nhds).hasFDerivAt
    exact hpos.det_nonneg
  set ε : ℝ := ((lam : ℝ) - (fderiv ℝ (∇ v) x).det) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  set V : Set E := {y ∈ G | (fderiv ℝ (∇ v) y).det < (lam : ℝ) - ε}
  have hVo : IsOpen V := hcont.isOpen_inter_preimage hGo isOpen_Iio
  have hxV : x ∈ V := ⟨hx, by dsimp only [ε]; linarith⟩
  obtain ⟨r, hr, hballV⟩ := Metric.isOpen_iff.1 hVo x hxV
  have hballG : ball x r ⊆ G := hballV.trans fun _ hy ↦ hy.1
  have hμB_pos : 0 < μ (ball x r) := measure_ball_pos μ x hr
  have hμB_top : μ (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hle := Measure.le_iff'.1 hMAlo (ball x r)
  rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball,
    inter_eq_left.2 hballG, withDensity_apply _ measurableSet_ball] at hle
  have hup : ∫⁻ y in ball x r, ENNReal.ofReal (fderiv ℝ (∇ v) y).det ∂(μ.restrict G) ≤
      ENNReal.ofReal ((lam : ℝ) - ε) * μ (ball x r) := by
    calc ∫⁻ y in ball x r, ENNReal.ofReal (fderiv ℝ (∇ v) y).det ∂(μ.restrict G)
        ≤ ∫⁻ _y in ball x r, ENNReal.ofReal ((lam : ℝ) - ε) ∂(μ.restrict G) := by
          refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
          exact ENNReal.ofReal_le_ofReal (hballV hy).2.le
      _ = ENNReal.ofReal ((lam : ℝ) - ε) * (μ.restrict G) (ball x r) := setLIntegral_const _ _
      _ = ENNReal.ofReal ((lam : ℝ) - ε) * μ (ball x r) := by
          rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.2 hballG]
  have hcomb : (lam : ℝ≥0∞) * μ (ball x r) ≤
      ENNReal.ofReal ((lam : ℝ) - ε) * μ (ball x r) :=
    hle.trans hup
  have hcoef : (lam : ℝ≥0∞) ≤ ENNReal.ofReal ((lam : ℝ) - ε) :=
    (ENNReal.mul_le_mul_iff_left hμB_pos.ne' hμB_top).1 hcomb
  have hlt_enn : ENNReal.ofReal ((lam : ℝ) - ε) < (lam : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  exact (not_lt_of_ge hcoef) hlt_enn

/-- Pointwise upper determinant bound from an upper Aleksandrov Monge–Ampère bound on a convex
`C²` function on an open set `G`. -/
theorem det_fderiv_gradient_le_of_mongeAmpereMeasure_le_smul {G : Set E} [DecidablePred (· ∈ G)]
    {v : E → ℝ} {Lam : ℝ≥0} (hGo : IsOpen G) (hv : ConvexOn ℝ G v)
    (hv_cd : ContDiffOn ℝ 2 v G)
    (hMAhi : mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) ≤
      (Lam : ℝ≥0∞) • μ.restrict G) :
    ∀ x ∈ G, (fderiv ℝ (∇ v) x).det ≤ (Lam : ℝ) := by
  have hd : DifferentiableOn ℝ v G := fun x hx ↦
    ((hv_cd.contDiffAt (hGo.mem_nhds hx)).differentiableAt two_ne_zero).differentiableWithinAt
  have hd₂ : DifferentiableOn ℝ (∇ v) G := fun x hx ↦
    (((hv_cd.contDiffAt (hGo.mem_nhds hx)).eventually_differentiableAt_gradient
      le_rfl).self_of_nhds).differentiableWithinAt
  rw [mongeAmpereMeasure_ite_eq_withDensity_det μ hGo hv hd hd₂] at hMAhi
  have hcont : ContinuousOn (fun x ↦ (fderiv ℝ (∇ v) x).det) G := by
    intro x hx
    have h1 := (hv_cd.contDiffAt (hGo.mem_nhds hx)).continuousAt_fderiv_gradient le_rfl
    exact ((ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := E)).continuousAt.comp
      h1).continuousWithinAt
  intro x hx
  by_contra hgt
  push Not at hgt
  set ε : ℝ := ((fderiv ℝ (∇ v) x).det - (Lam : ℝ)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  set V : Set E := {y ∈ G | (Lam : ℝ) + ε < (fderiv ℝ (∇ v) y).det}
  have hVo : IsOpen V := hcont.isOpen_inter_preimage hGo isOpen_Ioi
  have hxV : x ∈ V := ⟨hx, by dsimp only [ε]; linarith⟩
  obtain ⟨r, hr, hballV⟩ := Metric.isOpen_iff.1 hVo x hxV
  have hballG : ball x r ⊆ G := hballV.trans fun _ hy ↦ hy.1
  have hμB_pos : 0 < μ (ball x r) := measure_ball_pos μ x hr
  have hμB_top : μ (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hle := Measure.le_iff'.1 hMAhi (ball x r)
  rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball,
    inter_eq_left.2 hballG, withDensity_apply _ measurableSet_ball] at hle
  have hlo : ENNReal.ofReal ((Lam : ℝ) + ε) * μ (ball x r) ≤
      ∫⁻ y in ball x r, ENNReal.ofReal (fderiv ℝ (∇ v) y).det ∂(μ.restrict G) := by
    calc ENNReal.ofReal ((Lam : ℝ) + ε) * μ (ball x r)
        = ENNReal.ofReal ((Lam : ℝ) + ε) * (μ.restrict G) (ball x r) := by
          rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.2 hballG]
      _ = ∫⁻ _y in ball x r, ENNReal.ofReal ((Lam : ℝ) + ε) ∂(μ.restrict G) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in ball x r, ENNReal.ofReal (fderiv ℝ (∇ v) y).det ∂(μ.restrict G) := by
          refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
          exact ENNReal.ofReal_le_ofReal (hballV hy).2.le
  have hcomb : ENNReal.ofReal ((Lam : ℝ) + ε) * μ (ball x r) ≤
      (Lam : ℝ≥0∞) * μ (ball x r) :=
    hlo.trans hle
  have hcoef : ENNReal.ofReal ((Lam : ℝ) + ε) ≤ (Lam : ℝ≥0∞) :=
    (ENNReal.mul_le_mul_iff_left hμB_pos.ne' hμB_top).1 hcomb
  have hlt_enn : (Lam : ℝ≥0∞) < ENNReal.ofReal ((Lam : ℝ) + ε) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [NNReal.coe_nonneg Lam, hε])).2 (by linarith)
  exact (not_lt_of_ge hcoef) hlt_enn

end MeasureAndSpectrum

/-- For a convex `C²` function `v` on an open set `G` and `x ∈ G`:
`0 ≤ Δ v x` and for every `z`, `0 ≤ D²v(x)(z, z) ≤ Δ v x * ‖z‖²`. -/
theorem laplacian_nonneg_and_iteratedFDeriv_two_le_of_convexOn {G : Set E} {v : E → ℝ}
    (hGo : IsOpen G) (hv : ConvexOn ℝ G v) (hv_cd : ContDiffOn ℝ 2 v G) {x : E} (hx : x ∈ G) :
    0 ≤ Δ v x ∧ ∀ z : E, 0 ≤ iteratedFDeriv ℝ 2 v x ![z, z] ∧
      iteratedFDeriv ℝ 2 v x ![z, z] ≤ Δ v x * ‖z‖ ^ 2 := by
  have hx_at : ContDiffAt ℝ 2 v x := hv_cd.contDiffAt (hGo.mem_nhds hx)
  set H : E →L[ℝ] E := fderiv ℝ (∇ v) x
  have hpos : (H : E →ₗ[ℝ] E).IsPositive :=
    hv.isPositive_of_hasFDerivAt_gradient (hGo.mem_nhds hx)
      (eventually_of_mem (hGo.mem_nhds hx) fun y hy ↦
        (hv_cd.contDiffAt (hGo.mem_nhds hy)).differentiableAt two_ne_zero)
      ((hx_at.eventually_differentiableAt_gradient le_rfl).self_of_nhds).hasFDerivAt
  set b := hpos.isSymmetric.eigenvectorBasis rfl
  set ev := hpos.isSymmetric.eigenvalues rfl
  have hev_nn : ∀ i, 0 ≤ ev i := hpos.nonneg_eigenvalues rfl
  have hquad : ∀ z : E, iteratedFDeriv ℝ 2 v x ![z, z] = ⟪H z, z⟫_ℝ := fun z ↦ by
    rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, ← TauCeti.inner_hessianOperator_left, ← TauCeti.fderiv_gradient]
  have hspec : ∀ z : E, ⟪H z, z⟫_ℝ = ∑ i, ev i * (⟪b i, z⟫_ℝ) ^ 2 := fun z ↦ by
    have hz : z = ∑ i, ⟪b i, z⟫_ℝ • b i := (b.sum_repr' z).symm
    conv_lhs => rw [hz]
    have hHb : ∀ i, H (b i) = ev i • b i := hpos.isSymmetric.apply_eigenvectorBasis rfl
    simp only [_root_.map_sum, map_smul, hHb, smul_smul]
    rw [b.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [starRingEnd_apply, star_trivial]
      ring
  have hΔ : Δ v x = ∑ i, ev i := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hquad (b i)]
    change ⟪(H : E →ₗ[ℝ] E) (b i), b i⟫_ℝ = ev i
    rw [hpos.isSymmetric.apply_eigenvectorBasis rfl i, inner_smul_left,
      real_inner_self_eq_norm_sq, b.norm_eq_one i]
    simp [ev]
  have hΔ_nn : 0 ≤ Δ v x := hΔ ▸ Finset.sum_nonneg fun i _ ↦ hev_nn i
  refine ⟨hΔ_nn, fun z ↦ ⟨?_, ?_⟩⟩
  · rw [hquad z, hspec z]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hev_nn i) (sq_nonneg _)
  · have hparseval : ∑ i, (⟪b i, z⟫_ℝ) ^ 2 = ‖z‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right z
    rw [hquad z, hspec z, ← hparseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [hΔ]
    exact Finset.single_le_sum (fun j _ ↦ hev_nn j) (Finset.mem_univ i)

/-- Spectral lower bound on the Hessian quadratic form from `det D²v(x) ≥ lam > 0` and
`Δ v(x) ≤ M`: `(lam / M ^ (n - 1)) * ‖z‖² ≤ D²v(x)(z, z)`. -/
theorem lower_iteratedFDeriv_two_of_det_ge_and_laplacian_le {G : Set E}
    {v : E → ℝ} (hGo : IsOpen G) (hv : ConvexOn ℝ G v) (hv_cd : ContDiffOn ℝ 2 v G)
    {x : E} (hx : x ∈ G) {lam M : ℝ} (_hlam : 0 < lam) (hM : 0 < M)
    (hdet : lam ≤ (fderiv ℝ (∇ v) x).det) (hΔM : Δ v x ≤ M) (z : E) :
    (lam / M ^ (finrank ℝ E - 1)) * ‖z‖ ^ 2 ≤ iteratedFDeriv ℝ 2 v x ![z, z] := by
  have hx_at : ContDiffAt ℝ 2 v x := hv_cd.contDiffAt (hGo.mem_nhds hx)
  set H : E →L[ℝ] E := fderiv ℝ (∇ v) x
  have hpos : (H : E →ₗ[ℝ] E).IsPositive :=
    hv.isPositive_of_hasFDerivAt_gradient (hGo.mem_nhds hx)
      (eventually_of_mem (hGo.mem_nhds hx) fun y hy ↦
        (hv_cd.contDiffAt (hGo.mem_nhds hy)).differentiableAt two_ne_zero)
      ((hx_at.eventually_differentiableAt_gradient le_rfl).self_of_nhds).hasFDerivAt
  set b := hpos.isSymmetric.eigenvectorBasis rfl
  set ev := hpos.isSymmetric.eigenvalues rfl
  have hev_nn : ∀ i, 0 ≤ ev i := hpos.nonneg_eigenvalues rfl
  have hquad : ∀ w : E, iteratedFDeriv ℝ 2 v x ![w, w] = ⟪H w, w⟫_ℝ := fun w ↦ by
    rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, ← TauCeti.inner_hessianOperator_left, ← TauCeti.fderiv_gradient]
  have hΔ : Δ v x = ∑ i, ev i := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hquad (b i)]
    change ⟪(H : E →ₗ[ℝ] E) (b i), b i⟫_ℝ = ev i
    rw [hpos.isSymmetric.apply_eigenvectorBasis rfl i, inner_smul_left,
      real_inner_self_eq_norm_sq, b.norm_eq_one i]
    simp [ev]
  have hev_le_M : ∀ i, ev i ≤ M := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ hev_nn j) (Finset.mem_univ i)).trans (hΔ ▸ hΔM)
  have hprod : lam ≤ ∏ i : Fin (finrank ℝ E), ev i := by
    have h1 : (H : E →ₗ[ℝ] E).det = ∏ i : Fin (finrank ℝ E), ev i := by
      simpa using hpos.isSymmetric.det_eq_prod_eigenvalues rfl
    rw [← h1]
    exact hdet
  have hev_lo : ∀ i : Fin (finrank ℝ E), lam / M ^ (finrank ℝ E - 1) ≤ ev i := fun i ↦ by
    have hsplit : ∏ j : Fin (finrank ℝ E), ev j = ev i * ∏ j ∈ Finset.univ.erase i, ev j :=
      (Finset.mul_prod_erase Finset.univ ev (Finset.mem_univ i)).symm
    have hrest : ∏ j ∈ Finset.univ.erase i, ev j ≤ M ^ (finrank ℝ E - 1) := by
      calc ∏ j ∈ Finset.univ.erase i, ev j
          ≤ ∏ _j ∈ Finset.univ.erase i, M :=
            Finset.prod_le_prod₀ (fun j _ ↦ hev_nn j) (fun j _ ↦ hev_le_M j)
        _ = M ^ (Finset.univ.erase i).card := Finset.prod_const _
        _ = M ^ (finrank ℝ E - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hle : lam ≤ ev i * M ^ (finrank ℝ E - 1) :=
      hprod.trans (hsplit.le.trans (mul_le_mul_of_nonneg_left hrest (hev_nn i)))
    exact (div_le_iff₀ (by positivity)).2 hle
  have hspec : ⟪H z, z⟫_ℝ = ∑ i, ev i * (⟪b i, z⟫_ℝ) ^ 2 := by
    have hz : z = ∑ i, ⟪b i, z⟫_ℝ • b i := (b.sum_repr' z).symm
    conv_lhs => rw [hz]
    have hHb : ∀ i, H (b i) = ev i • b i := hpos.isSymmetric.apply_eigenvectorBasis rfl
    simp only [_root_.map_sum, map_smul, hHb, smul_smul]
    rw [b.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [starRingEnd_apply, star_trivial]
      ring
  have hparseval : ∑ i, (⟪b i, z⟫_ℝ) ^ 2 = ‖z‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right z
  rw [hquad z, hspec, ← hparseval, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hev_lo i) (sq_nonneg _)

/-- Exact Laplacian formula across affine renormalization: if
`v' x' = H⁻¹ * (u (T.symm x') - u y - ℓ (T.symm x' - y) - H)` and `u` is `C²` at `x`, then
`Δ u x = H * ∑ i, D²v'(T x)(T.linear (b i), T.linear (b i))`. -/
theorem laplacian_eq_mul_sum_iteratedFDeriv_two_affine {u : E → ℝ} {T : E ≃ᵃ[ℝ] E}
    {y x : E} {ℓ : E →ₗ[ℝ] ℝ} {H : ℝ} (hH : H ≠ 0) (hu : ContDiffAt ℝ 2 u x) :
    let v' : E → ℝ := fun x' ↦ H⁻¹ * (u (T.symm x') - u y - ℓ (T.symm x' - y) - H)
    Δ u x = H * ∑ i, iteratedFDeriv ℝ 2 v' (T x)
      ![(T.linear : E →ₗ[ℝ] E) (stdOrthonormalBasis ℝ E i),
        (T.linear : E →ₗ[ℝ] E) (stdOrthonormalBasis ℝ E i)] := by
  intro v'
  set b := stdOrthonormalBasis ℝ E
  set e : E ≃L[ℝ] E := T.linear.toContinuousLinearEquiv
  set g : E → ℝ := fun w ↦ v' (w + T 0)
  have hT_eq : ∀ z : E, T z = e z + T 0 := fun z ↦ by
    have h := (T : E →ᵃ[ℝ] E).linear_apply_vsub z 0
    simp only [vsub_eq_sub, sub_zero] at h
    have h' : T z - T 0 = e z := by simpa [e] using h.symm
    exact eq_add_of_sub_eq h'
  have hu_eq : u = fun z ↦
      H * (g ∘ e) z + (ℓ.toContinuousLinearMap z + (u y - ℓ y + H)) := by
    funext z
    simp only [Function.comp_apply, g, ← hT_eq, v', AffineEquiv.symm_apply_apply, map_sub,
      LinearMap.coe_toContinuousLinearMap']
    field_simp
    ring
  have hge_cd : ContDiffAt ℝ 2 (g ∘ e) x := by
    have heq : (g ∘ e) = fun z ↦
        H⁻¹ * (u z - u y - ℓ.toContinuousLinearMap (z - y) - H) := by
      funext z
      simp only [Function.comp_apply, g, ← hT_eq, v', AffineEquiv.symm_apply_apply,
        LinearMap.coe_toContinuousLinearMap']
    rw [heq]
    exact contDiffAt_const.mul
      (((hu.sub contDiffAt_const).sub
        (ℓ.toContinuousLinearMap.contDiff.contDiffAt.comp x
          (contDiffAt_id.sub contDiffAt_const))).sub contDiffAt_const)
  have haff_cd : ContDiffAt ℝ 2
      (fun z ↦ ℓ.toContinuousLinearMap z + (u y - ℓ y + H)) x :=
    ℓ.toContinuousLinearMap.contDiff.contDiffAt.add contDiffAt_const
  have haff_Δ : Δ (fun z ↦ ℓ.toContinuousLinearMap z + (u y - ℓ y + H)) x = 0 := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 : iteratedFDeriv ℝ 2
        (fun z ↦ ℓ.toContinuousLinearMap z + (u y - ℓ y + H)) x = 0 := by
      have hconst : fderiv ℝ (fun z ↦ ℓ.toContinuousLinearMap z + (u y - ℓ y + H)) =
          fun _ ↦ ℓ.toContinuousLinearMap := by
        funext z
        exact ((ℓ.toContinuousLinearMap.hasFDerivAt).add_const (u y - ℓ y + H)).fderiv
      ext m
      rw [iteratedFDeriv_two_apply, hconst, fderiv_const_apply]
      simp
    rw [h1]
    rfl
  have hΔu : Δ u x = H * Δ (g ∘ e) x := by
    have h1 : Δ (fun z ↦ H * (g ∘ e) z + (ℓ.toContinuousLinearMap z + (u y - ℓ y + H))) x =
        Δ (fun z ↦ H * (g ∘ e) z) x +
          Δ (fun z ↦ ℓ.toContinuousLinearMap z + (u y - ℓ y + H)) x := by
      rw [laplacian_eq_traceL, laplacian_eq_traceL, laplacian_eq_traceL, ← map_add]
      congr 1
      have hfd1 : ContDiffAt ℝ 2 (fun z ↦ H * (g ∘ e) z) x := contDiffAt_const.mul hge_cd
      have hsum_f : fderiv ℝ (fun z ↦ H * (g ∘ e) z +
          (ℓ.toContinuousLinearMap z + (u y - ℓ y + H))) =ᶠ[𝓝 x]
          fun z ↦ fderiv ℝ (fun w ↦ H * (g ∘ e) w) z +
            fderiv ℝ (fun w ↦ ℓ.toContinuousLinearMap w + (u y - ℓ y + H)) z := by
        filter_upwards [hfd1.eventually (by norm_num),
          haff_cd.eventually (by norm_num)] with z hz1 hz2
        exact fderiv_fun_add (hz1.differentiableAt two_ne_zero)
          (hz2.differentiableAt two_ne_zero)
      rw [hsum_f.fderiv_eq, fderiv_fun_add
        ((hfd1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        ((haff_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
    have h2 : Δ (fun z ↦ H * (g ∘ e) z) x = H * Δ (g ∘ e) x := by
      rw [laplacian_eq_traceL, laplacian_eq_traceL, ← smul_eq_mul, ← map_smul]
      congr 1
      have hmul_f : fderiv ℝ (fun z ↦ H * (g ∘ e) z) =ᶠ[𝓝 x]
          fun z ↦ H • fderiv ℝ (g ∘ e) z := by
        filter_upwards [hge_cd.eventually (by norm_num)] with z hz
        exact fderiv_const_mul (hz.differentiableAt two_ne_zero) H
      rw [hmul_f.fderiv_eq,
        fderiv_fun_const_smul ((hge_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero) H]
    rw [hu_eq, h1, haff_Δ, add_zero, h2]
  rw [hΔu, TauCeti.laplacian_comp_continuousLinearEquiv_right_apply e b g x]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htrans : iteratedFDeriv ℝ 2 g (e x) = iteratedFDeriv ℝ 2 v' (e x + T 0) :=
    iteratedFDeriv_comp_add_right 2 (T 0) (e x)
  rw [htrans, ← hT_eq]
  rfl

/-- Pointwise upper Laplacian bound across affine normalization:
`Δ u x ≤ H * frobSq T.linear * Δ v' (T x)`. -/
theorem laplacian_le_mul_frobSq_mul_laplacian_affine {S : Set E} {u : E → ℝ}
    {T : E ≃ᵃ[ℝ] E} {y x : E} {ℓ : E →ₗ[ℝ] ℝ} {H : ℝ} (hSo : IsOpen S)
    (hH : 0 < H) (hu_conv : ConvexOn ℝ S u) (hu_cd : ContDiffOn ℝ 2 u S) (hx : x ∈ S) :
    let v' : E → ℝ := fun x' ↦ H⁻¹ * (u (T.symm x') - u y - ℓ (T.symm x' - y) - H)
    Δ u x ≤ H * frobSq (T.linear : E →ₗ[ℝ] E) * Δ v' (T x) := by
  intro v'
  set G' := T.symm ⁻¹' S
  have hG'o : IsOpen G' :=
    hSo.preimage (AffineEquiv.toContinuousAffineEquiv T.symm).continuous
  have hv'_conv : ConvexOn ℝ G' v' := by
    have h1 : ConvexOn ℝ S (fun z ↦ H⁻¹ * (u z + (-ℓ) z + (ℓ y - u y - H))) :=
      ((hu_conv.add ((-ℓ).convexOn hu_conv.1)).add_const _).smul (inv_pos.2 hH).le
    have h2 : v' = (fun z ↦ H⁻¹ * (u z + (-ℓ) z + (ℓ y - u y - H))) ∘ T.symm := by
      funext x'
      simp only [Function.comp_apply, v', LinearMap.neg_apply, map_sub]
      ring
    rw [h2]
    exact h1.comp_affineMap (T.symm : E →ᵃ[ℝ] E)
  have hv'_cd : ContDiffOn ℝ 2 v' G' := by
    have hT_cd : ContDiff ℝ 2 (T.symm : E → E) := affineEquiv_contDiff T.symm
    have hu_comp : ContDiffOn ℝ 2 (fun x' ↦ u (T.symm x')) G' :=
      hu_cd.comp hT_cd.contDiffOn fun _ hx' ↦ hx'
    exact contDiffOn_const.mul
      (((hu_comp.sub contDiffOn_const).sub
        (ℓ.toContinuousLinearMap.contDiff.contDiffOn.comp
          (hT_cd.contDiffOn.sub contDiffOn_const) (mapsTo_univ _ _))).sub contDiffOn_const)
  have hTx : T x ∈ G' := by simp [G', hx]
  have hspec := (laplacian_nonneg_and_iteratedFDeriv_two_le_of_convexOn hG'o hv'_conv hv'_cd hTx).2
  rw [laplacian_eq_mul_sum_iteratedFDeriv_two_affine hH.ne' (hu_cd.contDiffAt (hSo.mem_nhds hx))]
  calc H * ∑ i, iteratedFDeriv ℝ 2 v' (T x)
          ![(T.linear : E →ₗ[ℝ] E) (stdOrthonormalBasis ℝ E i),
            (T.linear : E →ₗ[ℝ] E) (stdOrthonormalBasis ℝ E i)]
      ≤ H * ∑ i, Δ v' (T x) *
          ‖(T.linear : E →ₗ[ℝ] E) (stdOrthonormalBasis ℝ E i)‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hH.le
        exact (hspec ((T.linear : E →ₗ[ℝ] E) (stdOrthonormalBasis ℝ E i))).2
    _ = H * frobSq (T.linear : E →ₗ[ℝ] E) * Δ v' (T x) := by
        rw [← Finset.mul_sum, frobSq]; ring

/-- Pointwise lower Laplacian bound across affine normalization at good points where
`lam' ≤ det D²v'(T x)` and `Δ v'(T x) ≤ M`. -/
theorem mul_frobSq_le_laplacian_affine {S : Set E} {u : E → ℝ}
    {T : E ≃ᵃ[ℝ] E} {y x : E} {ℓ : E →ₗ[ℝ] ℝ} {H lam' M : ℝ} (hSo : IsOpen S)
    (hH : 0 < H) (hlam' : 0 < lam') (hM : 0 < M) (hu_conv : ConvexOn ℝ S u)
    (hu_cd : ContDiffOn ℝ 2 u S) (hx : x ∈ S)
    (hdet : lam' ≤ (fderiv ℝ (∇ fun x' ↦
      H⁻¹ * (u (T.symm x') - u y - ℓ (T.symm x' - y) - H)) (T x)).det)
    (hΔM : Δ (fun x' ↦ H⁻¹ * (u (T.symm x') - u y - ℓ (T.symm x' - y) - H)) (T x) ≤ M) :
    H * frobSq (T.linear : E →ₗ[ℝ] E) * (lam' / M ^ (finrank ℝ E - 1)) ≤ Δ u x := by
  set v' : E → ℝ := fun x' ↦ H⁻¹ * (u (T.symm x') - u y - ℓ (T.symm x' - y) - H)
  set G' := T.symm ⁻¹' S
  have hG'o : IsOpen G' :=
    hSo.preimage (AffineEquiv.toContinuousAffineEquiv T.symm).continuous
  have hv'_conv : ConvexOn ℝ G' v' := by
    have h1 : ConvexOn ℝ S (fun z ↦ H⁻¹ * (u z + (-ℓ) z + (ℓ y - u y - H))) :=
      ((hu_conv.add ((-ℓ).convexOn hu_conv.1)).add_const _).smul (inv_pos.2 hH).le
    have h2 : v' = (fun z ↦ H⁻¹ * (u z + (-ℓ) z + (ℓ y - u y - H))) ∘ T.symm := by
      funext x'
      simp only [Function.comp_apply, v', LinearMap.neg_apply, map_sub]
      ring
    rw [h2]
    exact h1.comp_affineMap (T.symm : E →ᵃ[ℝ] E)
  have hv'_cd : ContDiffOn ℝ 2 v' G' := by
    have hT_cd : ContDiff ℝ 2 (T.symm : E → E) := affineEquiv_contDiff T.symm
    have hu_comp : ContDiffOn ℝ 2 (fun x' ↦ u (T.symm x')) G' :=
      hu_cd.comp hT_cd.contDiffOn fun _ hx' ↦ hx'
    exact contDiffOn_const.mul
      (((hu_comp.sub contDiffOn_const).sub
        (ℓ.toContinuousLinearMap.contDiff.contDiffOn.comp
          (hT_cd.contDiffOn.sub contDiffOn_const) (mapsTo_univ _ _))).sub contDiffOn_const)
  have hTx : T x ∈ G' := by simp [G', hx]
  have hlo := lower_iteratedFDeriv_two_of_det_ge_and_laplacian_le hG'o hv'_conv hv'_cd hTx
    hlam' hM hdet hΔM
  rw [laplacian_eq_mul_sum_iteratedFDeriv_two_affine hH.ne' (hu_cd.contDiffAt (hSo.mem_nhds hx))]
  calc H * frobSq (T.linear : E →ₗ[ℝ] E) * (lam' / M ^ (finrank ℝ E - 1))
      = H * ∑ i, (lam' / M ^ (finrank ℝ E - 1)) *
          ‖(T.linear : E →ₗ[ℝ] E) (stdOrthonormalBasis ℝ E i)‖ ^ 2 := by
        rw [← Finset.mul_sum, frobSq]; ring
    _ ≤ H * ∑ i, iteratedFDeriv ℝ 2 v' (T x)
          ![(T.linear : E →ₗ[ℝ] E) (stdOrthonormalBasis ℝ E i),
            (T.linear : E →ₗ[ℝ] E) (stdOrthonormalBasis ℝ E i)] := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hH.le
        exact hlo ((T.linear : E →ₗ[ℝ] E) (stdOrthonormalBasis ℝ E i))

end TauCeti.PDE.MongeAmpere
