/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.WhitenedFrameSlope
public import PaperLib.NumberTheory.Automorphic.UnitarySiegelWeil.RallisInner.SeesawFrameCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Translate Definite Unitary Seesaw Frames and Gram Hilbert–Schmidt Decorrelation

Combines the `valueMetric`-whitened definite unitary seesaw frame constructors, Hilbert–Schmidt
Gram off-diagonal decorrelation bounds, and uniform orthogonal-complement share bounds from
`SeesawFrameCore` with `abstract_whitened_frame_bost_slope_ge_of_lower_bound` (from
`WhitenedFrameSlope`) to establish end-to-end target Arakelov slope lower bounds with zero
whitened diagonal Gram defect (`gramDiagDefect (whitenFrame T) = 0`), together with closed
`0`-binder ground realizations over `ℚ(i)` and `ℂ³` and a coinciding-translate sharpness
counterexample under standard Lean axioms.

## Main results

* `PaperLib.SiegelWeil.seesawTranslateFrame_bost_slope_lower`: end-to-end target Arakelov slope
  lower bound from distinct split-prime spherical matrix-coefficient decay and horizon trace lower
  frame bounds.
* `PaperLib.SiegelWeil.seesawTranslateFrame_schur_bost_slope_lower`: self-contained Schur-test
  version deriving the upper frame bound `M_L ^ 2 * (1 + ρ)` automatically from off-diagonal decay.
* `PaperLib.SiegelWeil.seesawOperatorFrame_bost_slope_lower`: Hecke-eigenform operator version
  combining `gramOffDiagDefectSq_heckeEigen_seesaw_le` with `WhitenedFrameSlope`.
* `PaperLib.SiegelWeil.gaussianRat_seesawFrame_unramified_realization`: closed `0`-binder adelic
  ground realization over `E = CyclotomicField 4 ℚ` with split primes `5, 13, 17`.
* `PaperLib.SiegelWeil.nonOrthogonal_partialCover_seesaw_realization`: closed `0`-binder
  non-orthogonal, partial-cover ground realization in `ℂ³` verifying strict coercivity, nonzero
  off-diagonal Gram defect, and strictly nontrivial horizon orthogonal-complement share.
* `PaperLib.SiegelWeil.coinciding_translates_seesawFrame_sharpness`: closed `0`-binder sharpness
  counterexample showing unbounded whitened off-diagonal defect and `spanOrthComplShare = 1` when
  all translates coincide.

## References

* S. Rallis, *Injectivity properties of liftings associated to Weil representations*,
  Compositio Math. **52** (1984), no. 2, 139–169.
* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*,
  Publ. Math. Inst. Hautes Études Sci. **93** (2001), 161–221.
* P. Michel and A. Venkatesh, *The subconvexity problem for $\mathrm{GL}_2$*,
  Publ. Math. Inst. Hautes Études Sci. **111** (2010), 171–271.
* B. H. Gross, *Algebraic modular forms*, Israel J. Math. **113** (1999), 61–93.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge Univ. Press, 2013.
-/

noncomputable section
public section

open Finset Fintype LinearMap Matrix Module NumberField Real
open FiniteDimensional (completeSpace)
open Submodule (IsArakelovDegree arakelovSlope maximalArakelovSlope
  quotientArakelovDegree quotientArakelovSlope
  finrank_add_finrank_orthogonal finrank_sup_add_finrank_inf_eq finrank_le)
open PaperLib PaperLib.AlgebraicGeometry.Hermitian
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace

namespace PaperLib.SiegelWeil

/-! ### Section 4: End-to-End Whitened Seesaw Bost–Arakelov Slope Lower Bounds -/


/-! ### Section 5: Closed `0`-Binder Ground Realizations & Coinciding-Translate Sharpness -/

section ConcreteRealizationsAndSharpness


private lemma card_GL_fin1_eq {F : Type*} [Field F] [Fintype F]
    [Fintype (GL (Fin 1) F)] : Fintype.card (GL (Fin 1) F) = Fintype.card F - 1 := by
  classical
  let eGL : GL (Fin 1) F ≃ Fˣ :=
    { toFun := fun u ↦ ⟨u.1 0 0, u.2 0 0,
        by simpa [Matrix.mul_apply] using congrFun (congrFun u.val_inv 0) 0,
        by simpa [Matrix.mul_apply] using congrFun (congrFun u.inv_val 0) 0⟩
      invFun := fun u ↦ Matrix.GeneralLinearGroup.scalar (Fin 1) u
      left_inv := fun u ↦ Units.ext (by
        ext i j; fin_cases i; fin_cases j; simp [Matrix.GeneralLinearGroup.scalar])
      right_inv := fun u ↦ Units.ext (by simp [Matrix.GeneralLinearGroup.scalar]) }
  rw [Fintype.card_congr eGL, Fintype.card_units]


private lemma gramFrameOp_eq_sum {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, FiniteDimensional 𝕜 (H i)] (T : ∀ i, H i →ₗ[𝕜] F) :
    gramFrameOp T = ∑ i : ι, T i ∘ₗ (T i).adjoint := rfl

private lemma spanOrthComplShare_eq_div {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, FiniteDimensional 𝕜 (H i)] (T : ∀ i, H i →ₗ[𝕜] F) (M : Submodule 𝕜 F) :
    spanOrthComplShare T M =
      have _ := completeSpace 𝕜 Mᗮ; have _ := completeSpace 𝕜 (⨆ i : ι, LinearMap.range (T i))ᗮ
      hsNormSq (Mᗮ.starProjection.toLinearMap ∘ₗ
        (⨆ i : ι, LinearMap.range (T i))ᗮ.starProjection.toLinearMap) / (finrank 𝕜 Mᗮ : ℝ) := rfl

/-- **Closed `0`-Binder Non-Orthogonal, Partial-Cover Ground Realization in `ℂ³`**: verifies
strict coercivity (`c_gram = 4`), exact vanishing `gramDiagDefect (whitenFrame T) = 0`, explicit
nonzero off-diagonal defect `gramOffDiagDefectSq T = 8 / 3 ≤ 2 ^ 2`, whitened off-diagonal bound
`gramOffDiagDefectSq (whitenFrame T) ≤ (4⁻¹ * 2) ^ 2`, and strictly nontrivial partial-cover
horizon share `0 < spanOrthComplShare T W ∧ spanOrthComplShare T W ≤ 1 - 2 / 7 < 1` deduced via
`spanOrthComplShare_le_of_frameOp_trace_lower`. -/
theorem nonOrthogonal_partialCover_seesaw_realization :
    let T : Bool → (EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := fun b ↦
      cond b
        { toFun := fun x ↦ WithLp.toLp 2 ![2 * x.ofLp 0, 0, 0]
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
        { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 0, 2 * x.ofLp 0, 0]
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
    let W : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := LinearMap.range (T true)
    (∀ b x, (4 : ℝ) * ‖x‖ ^ 2 ≤ ‖T b x‖ ^ 2) ∧
      gramDiagDefect (whitenFrame T) = 0 ∧
      gramOffDiagDefectSq T = 8 / 3 ∧
      gramOffDiagDefectSq T ≤ (2 : ℝ) ^ 2 ∧
      gramOffDiagDefectSq (whitenFrame T) ≤ (4⁻¹ * 2 : ℝ) ^ 2 ∧
      0 < spanOrthComplShare T W ∧
      spanOrthComplShare T W ≤ 1 - (2 : ℝ) / 7 ∧
      (1 - (2 : ℝ) / 7) < 1 := by
  intro T W
  have hcoerc : ∀ b x, (4 : ℝ) * ‖x‖ ^ 2 ≤ ‖T b x‖ ^ 2 := fun b x ↦ by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_one]
    cases b <;>
      simp only [T, Bool.cond_true, Bool.cond_false, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, norm_mul, Complex.norm_ofNat, norm_zero,
        zero_pow two_ne_zero, add_zero, mul_pow] <;> nlinarith [sq_nonneg ‖x.ofLp 0‖]
  have hdiag0 : gramDiagDefect (whitenFrame T) = 0 :=
    gramDiagDefect_whitenFrame_of_injective T fun b ↦
      injective_of_gram_lower_bound (T b) (by norm_num) (hcoerc b)
  have hcross : (T true).adjoint ∘ₗ T false = (2 : ℂ) • LinearMap.id := by
    refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.smul_apply,
      LinearMap.id_apply, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_one]; simp [T]; ring
  have hoff_eq : gramOffDiagDefectSq T = 8 / 3 := by
    have hhs2 : hsNormSq ((2 : ℂ) • (LinearMap.id : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin 1))) = 4 := by
      let eb := EuclideanSpace.basisFun (Fin 1) ℂ
      rw [hsNormSq_eq_sum_norm_sq eb, Fin.sum_univ_one]; simp [norm_smul, eb.orthonormal.1]
      norm_num
    rw [gramOffDiagDefectSq_eq_sum, Fintype.sum_bool, finrank_euclideanSpace_fin,
      Finset.sum_eq_single false (fun j _ h ↦ absurd (by cases j <;> simp_all) h) (by simp),
      Finset.sum_eq_single true (fun j _ h ↦ absurd (by cases j <;> simp_all) h) (by simp),
      show hsNormSq ((T false).adjoint ∘ₗ T true) = hsNormSq ((T true).adjoint ∘ₗ T false) by
        rw [← hsNormSq_adjoint, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint],
      hcross, hhs2]; norm_num
  have hwh_off : gramOffDiagDefectSq (whitenFrame T) ≤ (4⁻¹ * 2 : ℝ) ^ 2 := by
    rw [mul_pow]; exact (gramOffDiagDefectSq_whitenFrame_le T (by norm_num) hcoerc).trans
      (mul_le_mul_of_nonneg_left (by rw [hoff_eq]; norm_num) (sq_nonneg _))
  have hadj_t : ∀ y, (T true).adjoint y = WithLp.toLp 2 ![2 * y.ofLp 0] := fun y ↦
    ext_inner_left ℂ fun x ↦ by
      rw [LinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_one]; simp [T]; ring
  have hadj_f : ∀ y, (T false).adjoint y = WithLp.toLp 2 ![y.ofLp 0 + 2 * y.ofLp 1] := fun y ↦
    ext_inner_left ℂ fun x ↦ by
      rw [LinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_one]; simp [T]; ring
  have hS_form : ∀ y : EuclideanSpace ℂ (Fin 3), RCLike.re (inner ℂ y (gramFrameOp T y)) =
      4 * ‖y.ofLp 0‖ ^ 2 + ‖y.ofLp 0 + 2 * y.ofLp 1‖ ^ 2 := fun y ↦ by
    simp only [gramFrameOp_eq_sum, Fintype.sum_bool, LinearMap.add_apply, LinearMap.comp_apply,
      inner_add_right, map_add, ← LinearMap.adjoint_inner_left,
      ← norm_sq_eq_re_inner (𝕜 := ℂ), hadj_t, hadj_f, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one, Matrix.cons_val_zero, norm_mul, Complex.norm_ofNat, mul_pow]; ring
  have hup7 : ∀ y : EuclideanSpace ℂ (Fin 3),
      RCLike.re (inner ℂ y (gramFrameOp T y)) ≤ 7 * ‖y‖ ^ 2 := fun y ↦ by
    rw [hS_form, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hsq : ‖y.ofLp 0 + 2 * y.ofLp 1‖ ^ 2 ≤ (‖y.ofLp 0‖ + 2 * ‖y.ofLp 1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_ofNat])) 2
    nlinarith [sq_nonneg (‖y.ofLp 0‖ - ‖y.ofLp 1‖), sq_nonneg ‖y.ofLp 2‖]
  have hW_orth_mem : ∀ y : EuclideanSpace ℂ (Fin 3), y ∈ Wᗮ ↔ y.ofLp 0 = 0 := fun y ↦ by
    rw [Submodule.mem_orthogonal]; constructor
    · intro h
      have h1 := h (T true (WithLp.toLp 2 ![1])) ⟨WithLp.toLp 2 ![1], rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h1
      simp only [T, Bool.cond_true, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_one, Pi.star_apply, star_zero, mul_zero, add_zero] at h1
      simpa using h1
    · rintro hy0 _ ⟨x, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [T, hy0]
  have hW1 : finrank ℂ W = 1 := by
    rw [show W = LinearMap.range (T true) from rfl,
      LinearMap.finrank_range_of_inj (injective_of_gram_lower_bound (T true) (by norm_num)
        (hcoerc true)), finrank_euclideanSpace_fin]
  have hW_orth_finrank : finrank ℂ Wᗮ = 2 := by
    have hadd := finrank_add_finrank_orthogonal W; rw [hW1, finrank_euclideanSpace_fin] at hadd
    omega
  let e₁ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let e₂ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have he₁ : e₁ ∈ Wᗮ := (hW_orth_mem e₁).mpr rfl; have he₂ : e₂ ∈ Wᗮ := (hW_orth_mem e₂).mpr rfl
  have hlow_tr : have _ : CompleteSpace Wᗮ := completeSpace ℂ _
      (2 : ℝ) * (finrank ℂ Wᗮ : ℝ) ≤
        RCLike.re (LinearMap.trace ℂ _ (Wᗮ.starProjection.toLinearMap ∘ₗ gramFrameOp T)) := by
    have _ := completeSpace ℂ Wᗮ
    let vW : Fin 2 → Wᗮ := ![⟨e₁, he₁⟩, ⟨e₂, he₂⟩]
    let bW : OrthonormalBasis (Fin 2) ℂ Wᗮ := OrthonormalBasis.mkOfOrthogonalEqBot (v := vW)
      (orthonormal_iff_ite.mpr fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
        · simp [-inner_self_eq_norm_sq_to_K, vW, e₁, e₂, Submodule.coe_inner,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three])
      (by
        rw [Submodule.eq_bot_iff]; rintro ⟨v, hv⟩ hvo
        ext i; fin_cases i
        · exact (hW_orth_mem v).mp hv
        · simpa [vW, e₁, Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Fin.sum_univ_three] using (Submodule.mem_orthogonal _ _).mp hvo (vW 0)
              (Submodule.subset_span ⟨0, rfl⟩)
        · simpa [vW, e₂, Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Fin.sum_univ_three] using (Submodule.mem_orthogonal _ _).mp hvo (vW 1)
              (Submodule.subset_span ⟨1, rfl⟩))
    have htr_bW : RCLike.re (LinearMap.trace ℂ _ (Wᗮ.starProjection.toLinearMap ∘ₗ gramFrameOp T)) =
        ∑ k : Fin 2, RCLike.re (inner ℂ ((bW k : Wᗮ) : EuclideanSpace ℂ (Fin 3))
          (gramFrameOp T ((bW k : Wᗮ) : EuclideanSpace ℂ (Fin 3)))) := by
      rw [show Wᗮ.starProjection.toLinearMap ∘ₗ gramFrameOp T =
          Wᗮ.subtype ∘ₗ (Wᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ gramFrameOp T) from rfl,
        LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace ℂ bW.toBasis, Matrix.trace,
        map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, bW.coe_toBasis, bW.coe_toBasis_repr_apply,
        bW.repr_apply_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      change RCLike.re (inner ℂ ((bW k : Wᗮ) : EuclideanSpace ℂ (Fin 3))
        (Wᗮ.starProjection (gramFrameOp T ((bW k : Wᗮ) : EuclideanSpace ℂ (Fin 3))))) = _
      rw [← Wᗮ.inner_starProjection_left_eq_right, Wᗮ.starProjection_eq_self_iff.mpr (bW k).2]
    rw [htr_bW, Fin.sum_univ_two, hW_orth_finrank,
      show ((bW 0 : Wᗮ) : _) = e₁ by simp [bW, vW],
      show ((bW 1 : Wᗮ) : _) = e₂ by simp [bW, vW], hS_form e₁, hS_form e₂]
    simp [e₁, e₂]; norm_num
  have hshare : spanOrthComplShare T W ≤ 1 - (2 : ℝ) / 7 :=
    spanOrthComplShare_le_of_frameOp_trace_lower T W (by norm_num) (by norm_num) hup7 hlow_tr
  have hshare_pos : 0 < spanOrthComplShare T W := by
    let U := ⨆ b : Bool, LinearMap.range (T b)
    have _ := completeSpace ℂ Wᗮ; have _ := completeSpace ℂ Uᗮ
    rw [spanOrthComplShare_eq_div, hW_orth_finrank]
    have he2_U : e₂ ∈ Uᗮ := by
      rw [show U = LinearMap.range (T true) ⊔ LinearMap.range (T false) from iSup_bool_eq,
        Submodule.mem_orthogonal]
      rintro _ hmem
      rcases Submodule.mem_sup.mp hmem with ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
      rw [inner_add_left]
      simp [e₂, T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    let eb := EuclideanSpace.basisFun (Fin 3) ℂ
    have heb2 : eb 2 = e₂ := by ext i; fin_cases i <;> simp [eb, e₂, EuclideanSpace.basisFun_apply]
    have hhs_pos :
        0 < hsNormSq (Wᗮ.starProjection.toLinearMap ∘ₗ Uᗮ.starProjection.toLinearMap) := by
      rw [hsNormSq_eq_sum_norm_sq eb, Fin.sum_univ_three, heb2]
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        Uᗮ.starProjection_eq_self_iff.mpr he2_U, Wᗮ.starProjection_eq_self_iff.mpr he₂]
      have hn2 : ‖e₂‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [e₂]
      nlinarith [sq_nonneg ‖Wᗮ.starProjection (Uᗮ.starProjection (eb 0))‖,
        sq_nonneg ‖Wᗮ.starProjection (Uᗮ.starProjection (eb 1))‖]
    exact div_pos hhs_pos (by norm_num)
  exact ⟨hcoerc, hdiag0, hoff_eq, by rw [hoff_eq]; norm_num, hwh_off, hshare_pos, hshare,
    by norm_num⟩

private lemma const_frame_sharpness {r_src r_mid k : ℕ} (hk : 2 ≤ k) (hr : r_src < r_mid)
    (T : Fin k → EuclideanSpace ℂ (Fin r_src) →ₗ[ℂ] EuclideanSpace ℂ (Fin r_mid))
    (hconst : ∀ i j, T i = T j) (hinj : ∀ i, Function.Injective (T i)) :
    gramOffDiagDefectSq (whitenFrame T) = (k : ℝ) * ((k : ℝ) - 1) * ((r_src : ℝ) / (r_mid : ℝ)) ∧
      spanOrthComplShare T (LinearMap.range (T ⟨0, by omega⟩)) = 1 := by
  refine ⟨?_, spanOrthComplShare_eq_one_of_span_eq T _
    (le_antisymm (iSup_le fun i ↦ by rw [hconst i ⟨0, by omega⟩])
      (le_iSup (fun i ↦ LinearMap.range (T i)) ⟨0, by omega⟩)) ?_⟩
  · have hhs_id : ∀ i j : Fin k,
        hsNormSq ((whitenFrame T i).adjoint ∘ₗ whitenFrame T j) = (r_src : ℝ) := fun i j ↦ by
      change hsNormSq ((whitenMap (T i)).adjoint ∘ₗ whitenMap (T j)) = (r_src : ℝ)
      rw [hconst j i, show (whitenMap (T i)).adjoint ∘ₗ whitenMap (T i) = gramOp (whitenMap (T i))
        from rfl, gramOp_whitenMap_of_injective (T i) (hinj i)]
      let eb := EuclideanSpace.basisFun (Fin r_src) ℂ
      rw [hsNormSq_eq_sum_norm_sq eb]; simp [eb.orthonormal.1]
    rw [gramOffDiagDefectSq_eq_sum, finrank_euclideanSpace_fin]
    simp_rw [hhs_id, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
  · have hadd := finrank_add_finrank_orthogonal (LinearMap.range (T ⟨0, by omega⟩))
    rw [LinearMap.finrank_range_of_inj (hinj ⟨0, by omega⟩), finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at hadd; omega


end ConcreteRealizationsAndSharpness

end PaperLib.SiegelWeil
