module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Probability.PointProcess.DeterminantalPointProcess.LEnsemble
public import Mathlib.Algebra.Order.Star.Real
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Volume-Sampled Ordinary Least Squares and Residual Bounds

This module develops subsampled ordinary least-squares regression under row volume sampling
(Deshpande–Rademacher–Vempala–Wang; Dereziński–Warmuth) on top of
`PaperLib.Probability.PointProcess.DeterminantalPointProcess.LEnsemble`:

1. **Subsampled least-squares estimators (`PaperLib.Matrix.volSampleLS`,
   `PaperLib.Matrix.volSampleLSMatrix`)**: canonical minimum-norm least-squares estimators
   `(X.submatrix Subtype.val id).pinv *ᵥ y_S` and `(X.submatrix Subtype.val id).pinv * Y_S`,
   reducing to `(X_{e, :})⁻¹ *ᵥ y_e` and `(X_{e, :})⁻¹ * Y_e` on every nonsingular `|κ|`-element
   row subset `e : κ ≃ S`.
2. **Exact unbiasedness and `(k + 1)` Euclidean / Frobenius residual guarantees**:
   for `X : Matrix m κ ℝ` of full column rank `X.rank = Fintype.card κ`, expectations under
   `PaperLib.ProbabilityTheory.volumeSamplingMeasure Xᵀ (Fintype.card κ) _` satisfy
   `𝔼[volSampleLS] = X.pinv *ᵥ y`, `𝔼[volSampleLSMatrix] = X.pinv * Y`,
   `𝔼[‖X *ᵥ volSampleLS - y‖₂²] ≤ (Fintype.card κ + 1) * ‖(1 - X * X.pinv) *ᵥ y‖₂²`, and
   `𝔼[‖X * volSampleLSMatrix - Y‖_F²] ≤ (Fintype.card κ + 1) * ‖(1 - X * X.pinv) * Y‖_F²`, with
   exact equality whenever every `|κ|`-element row subset of `X` is nonsingular.
3. **Low-dimensional sharpness and strict-inequality witnesses**:
   concrete witnesses on `Fin 3 × Fin 2` establishing both general-position equality (attaining
   the factor `k + 1 = 3`) and strict inequality when a `|κ|`-element row subset is singular.

## Main declarations

* `PaperLib.Matrix.volSampleLS`, `PaperLib.Matrix.volSampleLS_def`,
  `PaperLib.Matrix.volSampleLS_zero_right`, `PaperLib.Matrix.volSampleLS_empty`,
  `PaperLib.Matrix.volSampleLS_eq_inv_mulVec`
* `PaperLib.Matrix.volSampleLSMatrix`, `PaperLib.Matrix.volSampleLSMatrix_def`,
  `PaperLib.Matrix.volSampleLSMatrix_zero_right`, `PaperLib.Matrix.volSampleLSMatrix_empty`,
  `PaperLib.Matrix.volSampleLSMatrix_eq_inv_mul`
* `PaperLib.ProbabilityTheory.integral_volSampleLS_eq_pinv_mulVec`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_mulVec_volSampleLS_sub_le`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_mulVec_volSampleLS_sub_eq`,
  `PaperLib.ProbabilityTheory.integral_volSampleLSMatrix_eq_pinv_mul`,
  `PaperLib.ProbabilityTheory.integral_frobenius_norm_sq_mul_volSampleLSMatrix_sub_le`,
  `PaperLib.ProbabilityTheory.integral_frobenius_norm_sq_mul_volSampleLSMatrix_sub_eq`
* `PaperLib.ProbabilityTheory.exists_volSampleLS_residual_eq_fin_three_two`,
  `PaperLib.ProbabilityTheory.exists_volSampleLS_residual_lt_fin_three_two`
-/

public section
noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

/-! ### 1. Volume-sampled least-squares estimators (`volSampleLS`, `volSampleLSMatrix`) -/

namespace PaperLib.Matrix

open PaperLib _root_.Matrix

section VolSampleLS

variable {m κ n : Type*}

/-- **Volume-sampled least-squares vector estimator.** Given design matrix `X : Matrix m κ ℝ`,
response vector `y : m → ℝ`, and sampled row subset `S : Finset m`, `X.volSampleLS y S` is the
minimum-norm least-squares solution `(X.submatrix Subtype.val id).pinv *ᵥ (y ∘ Subtype.val)` of the
subsampled system on `S`. -/
def volSampleLS [Fintype κ] (X : Matrix m κ ℝ) (y : m → ℝ) (S : Finset m) : κ → ℝ :=
  (X.submatrix (Subtype.val : S → m) id).pinv *ᵥ fun i : S ↦ y i.1

/-- Definitional formula for `PaperLib.Matrix.volSampleLS`. -/
theorem volSampleLS_def [Fintype κ] (X : Matrix m κ ℝ) (y : m → ℝ) (S : Finset m) :
    volSampleLS X y S = (X.submatrix (Subtype.val : S → m) id).pinv *ᵥ fun i : S ↦ y i.1 := by rfl

/-- At zero response vector `0`, `volSampleLS X 0 S` vanishes. -/
@[simp, grind =]
theorem volSampleLS_zero_right [Fintype κ] (X : Matrix m κ ℝ) (S : Finset m) :
    volSampleLS X 0 S = 0 := by rw [volSampleLS_def]; exact mulVec_zero _

/-- On the empty sample `∅`, `volSampleLS X y ∅` vanishes. -/
@[simp, grind =]
theorem volSampleLS_empty [Fintype κ] (X : Matrix m κ ℝ) (y : m → ℝ) :
    volSampleLS X y ∅ = 0 := by rw [volSampleLS_def]; ext a; simp [mulVec, dotProduct]

/-- **Volume-sampled least-squares matrix-RHS estimator.** Given design matrix `X : Matrix m κ ℝ`,
matrix response `Y : Matrix m n ℝ`, and sampled row subset `S : Finset m`,
`volSampleLSMatrix X Y S` is `(X.submatrix Subtype.val id).pinv * Y.submatrix Subtype.val id`. -/
def volSampleLSMatrix [Fintype κ] (X : Matrix m κ ℝ) (Y : Matrix m n ℝ)
    (S : Finset m) : Matrix κ n ℝ :=
  (X.submatrix (Subtype.val : S → m) id).pinv * Y.submatrix (Subtype.val : S → m) id

/-- Definitional formula for `PaperLib.Matrix.volSampleLSMatrix`. -/
theorem volSampleLSMatrix_def [Fintype κ] (X : Matrix m κ ℝ) (Y : Matrix m n ℝ) (S : Finset m) :
    volSampleLSMatrix X Y S =
      (X.submatrix (Subtype.val : S → m) id).pinv * Y.submatrix (Subtype.val : S → m) id := by rfl

/-- At zero response matrix `0`, `volSampleLSMatrix X 0 S` vanishes. -/
@[simp, grind =]
theorem volSampleLSMatrix_zero_right [Fintype κ] (X : Matrix m κ ℝ) (S : Finset m) :
    volSampleLSMatrix X (0 : Matrix m n ℝ) S = 0 := by
  rw [volSampleLSMatrix_def]; exact _root_.Matrix.mul_zero _

/-- On the empty sample `∅`, `volSampleLSMatrix X Y ∅` vanishes. -/
@[simp, grind =]
theorem volSampleLSMatrix_empty [Fintype κ] (X : Matrix m κ ℝ) (Y : Matrix m n ℝ) :
    volSampleLSMatrix X Y ∅ = 0 := by
  rw [volSampleLSMatrix_def]; ext a c; simp [_root_.Matrix.mul_apply]

private lemma pinv_submatrix_eq_inv_submatrix [Fintype κ] [DecidableEq κ]
    (X : Matrix m κ ℝ) (S : Finset m) (e : κ ≃ S)
    (hX : IsUnit (X.submatrix (Subtype.val ∘ e) id)) :
    (X.submatrix (Subtype.val : S → m) id).pinv =
      (X.submatrix (Subtype.val ∘ e) id)⁻¹.submatrix id e.symm := by
  classical
  let Xs : Matrix S κ ℝ := X.submatrix (Subtype.val : S → m) id
  let Xe : Matrix κ κ ℝ := X.submatrix (Subtype.val ∘ e) id
  let G : Matrix κ S ℝ := Xe⁻¹.submatrix id e.symm
  have hdet : IsUnit Xe.det := (isUnit_iff_isUnit_det Xe).mp hX
  have hXs_eq : ∀ (i : S) (a : κ), Xs i a = Xe (e.symm i) a := fun i a ↦ by
    change X i.1 a = X (e (e.symm i)).1 a; rw [e.apply_symm_apply]
  have hGXs : G * Xs = 1 := by
    ext a b; rw [_root_.Matrix.mul_apply]
    have hsum : (∑ i : S, G a i * Xs i b) = ∑ k : κ, Xe⁻¹ a k * Xe k b := by
      simp_rw [G, submatrix_apply, id_eq, hXs_eq]
      exact e.symm.sum_comp fun k ↦ Xe⁻¹ a k * Xe k b
    rw [hsum, ← _root_.Matrix.mul_apply, nonsing_inv_mul Xe hdet]
  have hXsG : Xs * G = 1 := by
    ext i j; rw [_root_.Matrix.mul_apply]
    have hsum : (∑ a : κ, Xs i a * G a j) = (Xe * Xe⁻¹) (e.symm i) (e.symm j) := by
      simp_rw [G, submatrix_apply, id_eq, hXs_eq, _root_.Matrix.mul_apply]
    rw [hsum, mul_nonsing_inv Xe hdet]
    simp only [_root_.Matrix.one_apply, e.symm.injective.eq_iff]
  refine (pinv_eq_iff_isMoorePenroseInverse (A := Xs) (G := G)).mpr ?_
  rw [isMoorePenroseInverse_iff, hXsG, hGXs, _root_.Matrix.one_mul, _root_.Matrix.one_mul]
  exact ⟨rfl, rfl, isHermitian_one, isHermitian_one⟩

/-- When `e : κ ≃ S` and `X.submatrix (Subtype.val ∘ e) id` is nonsingular, `volSampleLS X y S`
reduces to `(X.submatrix (Subtype.val ∘ e) id)⁻¹ *ᵥ (y ∘ Subtype.val ∘ e)`. -/
theorem volSampleLS_eq_inv_mulVec [Fintype κ] [DecidableEq κ] (X : Matrix m κ ℝ) (y : m → ℝ)
    (S : Finset m) (e : κ ≃ S) (hX : IsUnit (X.submatrix (Subtype.val ∘ e) id)) :
    volSampleLS X y S = (X.submatrix (Subtype.val ∘ e) id)⁻¹ *ᵥ (y ∘ Subtype.val ∘ e) := by
  rw [volSampleLS_def, pinv_submatrix_eq_inv_submatrix X S e hX]; ext a
  simp only [mulVec, dotProduct, submatrix_apply, id_eq, Function.comp_apply, ← e.sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [e.symm_apply_apply]

/-- When `e : κ ≃ S` and `X.submatrix (Subtype.val ∘ e) id` is nonsingular,
`volSampleLSMatrix X Y S` reduces to
`(X.submatrix (Subtype.val ∘ e) id)⁻¹ * Y.submatrix (Subtype.val ∘ e) id`. -/
theorem volSampleLSMatrix_eq_inv_mul [Fintype κ] [DecidableEq κ] (X : Matrix m κ ℝ)
    (Y : Matrix m n ℝ) (S : Finset m) (e : κ ≃ S)
    (hX : IsUnit (X.submatrix (Subtype.val ∘ e) id)) :
    volSampleLSMatrix X Y S =
      (X.submatrix (Subtype.val ∘ e) id)⁻¹ * Y.submatrix (Subtype.val ∘ e) id := by
  rw [volSampleLSMatrix_def, pinv_submatrix_eq_inv_submatrix X S e hX]; ext a c
  simp only [_root_.Matrix.mul_apply, submatrix_apply, id_eq, Function.comp_apply, ← e.sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [e.symm_apply_apply]

/-- Column `c` of `volSampleLSMatrix X Y S` equals `volSampleLS X (fun r ↦ Y r c) S`. -/
lemma volSampleLSMatrix_col [Fintype κ] (X : Matrix m κ ℝ) (Y : Matrix m n ℝ)
    (S : Finset m) (c : n) :
    (fun a : κ ↦ volSampleLSMatrix X Y S a c) = volSampleLS X (fun r : m ↦ Y r c) S := by
  ext a
  simp [volSampleLSMatrix_def, volSampleLS_def, _root_.Matrix.mul_apply, mulVec, dotProduct]

end VolSampleLS

end PaperLib.Matrix

/-! ### 2. Unbiasedness and `(k + 1)` residual bounds for volume-sampled least squares -/

namespace PaperLib.ProbabilityTheory

open PaperLib _root_.ProbabilityTheory
open PaperLib.Matrix

section LeastSquaresGuarantees

variable {m κ n : Type*}

private lemma sum_powersetCard_eq_sum_fin_orderEmb [Fintype m] {k : ℕ} {β : Type*}
    [AddCommMonoid β] (em : Fin (Fintype.card m) ≃ m) (g : Finset m → β) :
    ∑ S ∈ (Finset.univ : Finset m).powersetCard k, g S =
      ∑ f : Fin k ↪o Fin (Fintype.card m),
        g (Finset.univ.map (f.toEmbedding.trans em.toEmbedding)) := by
  classical
  let equiv₁ : (Fin k ↪o Fin (Fintype.card m)) ≃
      ↥((Finset.univ : Finset (Fin (Fintype.card m))).powersetCard k) :=
    Set.powersetCard.ofFinEmbEquiv.trans
      { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hmap :
      ∑ S ∈ (Finset.univ : Finset m).powersetCard k, g S =
        ∑ T ∈ (Finset.univ : Finset (Fin (Fintype.card m))).powersetCard k,
          g (T.map em.toEmbedding) := by
    refine Finset.sum_bij (fun S _ ↦ S.map em.symm.toEmbedding)
      (fun S hS ↦ by simpa using hS) (fun _ _ _ _ h ↦ Finset.map_inj.mp h)
      (fun T hT ↦ ⟨T.map em.toEmbedding, by simpa using hT, by ext x; simp⟩)
      (fun S _ ↦ by congr 1; ext x; simp)
  rw [hmap, ← Finset.sum_coe_sort ((Finset.univ : Finset (Fin (Fintype.card m))).powersetCard k),
    ← equiv₁.sum_comp]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hf : (equiv₁ f).1 = Finset.univ.map f.toEmbedding := rfl
  rw [hf, Finset.map_map]

private def equivMapFin [Fintype m] {k : ℕ} (em : Fin (Fintype.card m) ≃ m) (ek : Fin k ≃ κ)
    (f : Fin k ↪o Fin (Fintype.card m)) :
    κ ≃ ↥(Finset.univ.map (f.toEmbedding.trans em.toEmbedding)) :=
  ek.symm.trans
    (({ toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } : Fin k ≃ ↥(Finset.univ : Finset (Fin k))).trans
      ((Finset.univ : Finset (Fin k)).equivMap (f.toEmbedding.trans em.toEmbedding)))

private lemma val_comp_equivMapFin [Fintype m] {k : ℕ} (em : Fin (Fintype.card m) ≃ m)
    (ek : Fin k ≃ κ) (f : Fin k ↪o Fin (Fintype.card m)) :
    (Subtype.val ∘ equivMapFin em ek f : κ → m) = em ∘ f ∘ ek.symm := funext fun _ ↦ rfl

private lemma inv_submatrix_equiv [Fintype κ] [DecidableEq κ] {k : ℕ} (ek : Fin k ≃ κ)
    (A : _root_.Matrix κ κ ℝ) (hA : IsUnit A.det) :
    (A.submatrix ek ek)⁻¹ = A⁻¹.submatrix ek ek :=
  _root_.Matrix.inv_eq_left_inv <| by
    rw [_root_.Matrix.submatrix_mul_equiv, _root_.Matrix.nonsing_inv_mul _ hA,
      _root_.Matrix.submatrix_one_equiv]

private lemma sum_volumeSampling_powersetCard [Fintype m] [DecidableEq m] [Fintype κ]
    {X : _root_.Matrix m κ ℝ} (hX : X.rank = Fintype.card κ) {E : Type*}
    [AddCommMonoid E] [Module ℝ E] (f : Finset m → E) :
    ∑ S : Finset m,
        ((volumeSamplingPMF Xᵀ (Fintype.card κ)
          (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) S).toReal • f S =
      ∑ S ∈ (Finset.univ : Finset m).powersetCard (Fintype.card κ),
        ((volumeSamplingPMF Xᵀ (Fintype.card κ)
          (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) S).toReal • f S := by
  have hfilt : (Finset.univ.filter fun S : Finset m ↦ S.card = Fintype.card κ) =
      Finset.univ.powersetCard (Fintype.card κ) := by ext S; simp [Finset.mem_powersetCard]
  rw [← hfilt, Finset.sum_filter]
  exact Finset.sum_congr rfl fun S _ ↦ by by_cases hS : S.card = Fintype.card κ <;> simp [hS]

/-- **Unbiasedness of volume-sampled ordinary least squares.** For `X : Matrix m κ ℝ` of full column
rank `X.rank = Fintype.card κ` and any response vector `y : m → ℝ`, the expectation of
`volSampleLS X y S` under row volume sampling equals `X.pinv *ᵥ y`. -/
theorem integral_volSampleLS_eq_pinv_mulVec [Fintype m] [DecidableEq m] [Fintype κ]
    {X : _root_.Matrix m κ ℝ} (hX : X.rank = Fintype.card κ) (y : m → ℝ) :
    ∫ S, volSampleLS X y S
      ∂(volumeSamplingMeasure Xᵀ (Fintype.card κ)
        (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) = X.pinv *ᵥ y := by
  classical
  let M := Fintype.card m; let k := Fintype.card κ
  let em : Fin M ≃ m := (Fintype.equivFin m).symm
  let ek : Fin k ≃ κ := (Fintype.equivFin κ).symm
  let X' : _root_.Matrix (Fin M) (Fin k) ℝ := X.submatrix em ek
  let y' : Fin M → ℝ := y ∘ em
  have hdet_pos : 0 < (Xᵀ * X).det := PaperLib.Matrix.det_transpose_mul_self_pos_of_rank_eq hX
  have hgram : (Xᵀ * X).submatrix ek ek = X'ᵀ * X' := by
    ext a b; simp [X', _root_.Matrix.mul_apply, ← em.sum_comp]
  have hdet_eq : (X'ᵀ * X').det = (Xᵀ * X).det := by
    rw [← hgram, _root_.Matrix.det_submatrix_equiv_self ek]
  have hdet'_unit : IsUnit (X'ᵀ * X').det := (hdet_eq ▸ hdet_pos).ne'.isUnit
  have hpinv : X.pinv = (Xᵀ * X)⁻¹ * Xᵀ := by
    simpa only [_root_.Matrix.conjTranspose_eq_transpose_of_trivial] using
      _root_.Matrix.pinv_eq_of_mulVec_injective
        ((_root_.Matrix.rank_eq_card_iff_mulVec_injective X).mp hX)
  rw [volumeSamplingMeasure_def, PMF.integral_eq_sum, sum_volumeSampling_powersetCard hX,
    sum_powersetCard_eq_sum_fin_orderEmb em]
  ext j; let j₀ : Fin k := ek.symm j
  rw [(ek.apply_symm_apply j).symm, Finset.sum_apply]
  have hterm : ∀ f : Fin k ↪o Fin M,
      (((volumeSamplingPMF Xᵀ (Fintype.card κ)
            (by rw [_root_.Matrix.rank_transpose]; exact hX.ge))
          (Finset.univ.map (f.toEmbedding.trans em.toEmbedding))).toReal •
        volSampleLS X y (Finset.univ.map (f.toEmbedding.trans em.toEmbedding))) (ek j₀) =
      ((X'ᵀ.submatrix id f).det * ((X'.updateCol j₀ y').submatrix f id).det) / (Xᵀ * X).det := by
    intro f
    let Sf := Finset.univ.map (f.toEmbedding.trans em.toEmbedding)
    let ef : κ ≃ Sf := equivMapFin em ek f
    have hval : (Subtype.val ∘ ef : κ → m) = em ∘ f ∘ ek.symm := val_comp_equivMapFin em ek f
    have hsub_ek : (X.submatrix (Subtype.val ∘ ef) id).submatrix ek ek = X'.submatrix f id := by
      ext r c; simp [hval, X']
    have hdet_f : (X.submatrix (Subtype.val ∘ ef) id).det = (X'.submatrix f id).det := by
      rw [← hsub_ek, _root_.Matrix.det_submatrix_equiv_self ek]
    have hdet_fT : (X'ᵀ.submatrix id f).det = (X'.submatrix f id).det := by
      rw [← _root_.Matrix.det_transpose]; rfl
    rw [Pi.smul_apply, smul_eq_mul, toReal_volumeSamplingPMF_transpose_of_rank_eq hX Sf ef,
      hdet_f, hdet_fT]
    by_cases h0 : (X'.submatrix f id).det = 0
    · rw [h0, zero_pow two_ne_zero, zero_div, zero_mul, zero_mul, zero_div]
    · have hu_f : IsUnit (X'.submatrix f id).det := Ne.isUnit h0
      have hu_ef : IsUnit (X.submatrix (Subtype.val ∘ ef) id) :=
        (_root_.Matrix.isUnit_iff_isUnit_det _).mpr (hdet_f.symm ▸ hu_f)
      rw [volSampleLS_eq_inv_mulVec X y Sf ef hu_ef]
      have hinv_vec :
          ((X.submatrix (Subtype.val ∘ ef) id)⁻¹ *ᵥ (y ∘ Subtype.val ∘ ef)) (ek j₀) =
            ((X'.submatrix f id)⁻¹ *ᵥ (y' ∘ f)) j₀ := by
        let Minv : _root_.Matrix κ κ ℝ := (X.submatrix (Subtype.val ∘ ef) id)⁻¹
        rw [← hsub_ek, inv_submatrix_equiv ek _ ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hu_ef)]
        change (∑ x : κ, Minv (ek j₀) x * y ((Subtype.val ∘ ef) x)) =
          ∑ c : Fin k, Minv (ek j₀) (ek c) * y' (f c)
        rw [← ek.sum_comp (fun x : κ ↦ Minv (ek j₀) x * y ((Subtype.val ∘ ef) x))]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hidx : (ef (ek c)).1 = em (f c) := by simpa using congrFun hval (ek c)
        simp [hidx, y']
      have hcramer :=
        congrFun
          (_root_.Matrix.det_smul_inv_mulVec_eq_cramer (X'.submatrix f id) (y' ∘ f) hu_f) j₀
      rw [Pi.smul_apply, smul_eq_mul, _root_.Matrix.cramer_apply] at hcramer
      have hupd :
          (X'.submatrix f id).updateCol j₀ (y' ∘ f) = (X'.updateCol j₀ y').submatrix f id := by
        ext r c
        by_cases hc : c = j₀
        · subst hc; simp
        · simp [hc]
      rw [hinv_vec, div_mul_eq_mul_div, sq, mul_assoc, hcramer, hupd]
  rw [Finset.sum_congr rfl fun f _ ↦ hterm f, ← Finset.sum_div,
    ← _root_.Matrix.det_mul_eq_sum_fin_orderEmb]
  have hmul_upd : X'ᵀ * X'.updateCol j₀ y' = (X'ᵀ * X').updateCol j₀ (X'ᵀ *ᵥ y') := by
    ext a c
    by_cases hc : c = j₀
    · subst hc; simp [_root_.Matrix.mul_apply, _root_.Matrix.mulVec, dotProduct]
    · simp [_root_.Matrix.mul_apply, hc]
  have hcramerG :=
    congrFun (_root_.Matrix.det_smul_inv_mulVec_eq_cramer (X'ᵀ * X') (X'ᵀ *ᵥ y') hdet'_unit) j₀
  rw [Pi.smul_apply, smul_eq_mul, _root_.Matrix.cramer_apply] at hcramerG
  rw [hmul_upd, ← hcramerG, hdet_eq, mul_div_cancel_left₀ _ hdet_pos.ne']
  have hvec : ∀ c : Fin k, (X'ᵀ *ᵥ y') c = (Xᵀ *ᵥ y) (ek c) := fun c ↦ by
    simp only [X', y', _root_.Matrix.mulVec, dotProduct, _root_.Matrix.transpose_apply,
      _root_.Matrix.submatrix_apply, Function.comp_apply]
    exact em.sum_comp fun r ↦ X r (ek c) * y r
  rw [hpinv, ← _root_.Matrix.mulVec_mulVec, ← hgram,
    inv_submatrix_equiv ek _ hdet_pos.ne'.isUnit]
  let Ginv : _root_.Matrix κ κ ℝ := (Xᵀ * X)⁻¹
  change (∑ c : Fin k, Ginv (ek j₀) (ek c) * (X'ᵀ *ᵥ y') c) =
    ∑ x : κ, Ginv (ek j₀) x * (Xᵀ *ᵥ y) x
  simp_rw [hvec]
  exact ek.sum_comp fun x : κ ↦ Ginv (ek j₀) x * (Xᵀ *ᵥ y) x

private lemma norm_toLp_two_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

private lemma exists_orthonormalCols_mul_isUnit [Fintype m] [Fintype κ] [DecidableEq κ]
    {X : _root_.Matrix m κ ℝ} (hX : X.rank = Fintype.card κ) :
    ∃ (Q : _root_.Matrix m κ ℝ) (R₀ : _root_.Matrix κ κ ℝ),
      Qᵀ * Q = 1 ∧ IsUnit R₀ ∧ X = Q * R₀ := by
  have hG : (Xᵀ * X).PosDef := PaperLib.Matrix.posDef_transpose_mul_self_of_rank_eq hX
  let hGH := hG.isHermitian
  let U : _root_.Matrix κ κ ℝ := (hGH.eigenvectorUnitary : _root_.Matrix κ κ ℝ)
  let D : _root_.Matrix κ κ ℝ := _root_.Matrix.diagonal fun i ↦ Real.sqrt (hGH.eigenvalues i)
  have hDD : D * D = _root_.Matrix.diagonal hGH.eigenvalues := by
    rw [_root_.Matrix.diagonal_mul_diagonal]
    exact congrArg _root_.Matrix.diagonal (funext fun i ↦ by
      rw [← sq, Real.sq_sqrt (hG.posSemidef.eigenvalues_nonneg i)])
  let R₀ : _root_.Matrix κ κ ℝ := D * Uᵀ
  have hR₀_gram : R₀ᵀ * R₀ = Xᵀ * X := by
    have hspec : Xᵀ * X = U * _root_.Matrix.diagonal hGH.eigenvalues * Uᵀ :=
      hGH.eq_eigenvectorUnitary_mul_diagonal_mul_transpose
    have hDT : Dᵀ = D := _root_.Matrix.diagonal_transpose _
    calc R₀ᵀ * R₀ = (U * Dᵀ) * (D * Uᵀ) := by
          rw [_root_.Matrix.transpose_mul, _root_.Matrix.transpose_transpose]
      _ = U * (D * D) * Uᵀ := by rw [hDT]; simp only [_root_.Matrix.mul_assoc]
      _ = Xᵀ * X := by rw [hDD, ← hspec]
  have hR₀_det : R₀.det ≠ 0 := by
    have hsq : R₀.det ^ 2 = (Xᵀ * X).det := by
      rw [← hR₀_gram, _root_.Matrix.det_mul R₀ᵀ R₀, _root_.Matrix.det_transpose, sq]
    exact (pow_ne_zero_iff two_ne_zero).mp (hsq.symm ▸ hG.det_pos.ne')
  have hR₀T_det : IsUnit R₀ᵀ.det := (_root_.Matrix.det_transpose R₀).symm ▸ hR₀_det.isUnit
  refine ⟨X * R₀⁻¹, R₀, ?_, (_root_.Matrix.isUnit_iff_isUnit_det R₀).mpr hR₀_det.isUnit, ?_⟩
  · calc (X * R₀⁻¹)ᵀ * (X * R₀⁻¹) = R₀ᵀ⁻¹ * (R₀ᵀ * R₀) * R₀⁻¹ := by
          simp [_root_.Matrix.transpose_mul, _root_.Matrix.mul_assoc,
            _root_.Matrix.transpose_nonsing_inv, hR₀_gram]
      _ = (R₀ᵀ⁻¹ * R₀ᵀ) * (R₀ * R₀⁻¹) := by simp [_root_.Matrix.mul_assoc]
      _ = 1 := by
          rw [_root_.Matrix.nonsing_inv_mul R₀ᵀ hR₀T_det,
            _root_.Matrix.mul_nonsing_inv R₀ hR₀_det.isUnit, _root_.Matrix.one_mul]
  · rw [_root_.Matrix.mul_assoc, _root_.Matrix.nonsing_inv_mul R₀ hR₀_det.isUnit,
      _root_.Matrix.mul_one]

private lemma pythagoras_orthonormalCols [Fintype m] [Fintype κ] [DecidableEq κ]
    {Q : _root_.Matrix m κ ℝ} (hQ : Qᵀ * Q = 1) {r : m → ℝ} (hQTr : Qᵀ *ᵥ r = 0) (w : κ → ℝ) :
    ‖WithLp.toLp 2 (Q *ᵥ w - r)‖ ^ 2 = r ⬝ᵥ r + w ⬝ᵥ w := by
  have hmulVec_dot : ∀ (u : κ → ℝ) (v : m → ℝ), (Q *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Qᵀ *ᵥ v) := fun u v ↦ by
    simp only [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hQw_r : (Q *ᵥ w) ⬝ᵥ r = 0 := by rw [hmulVec_dot, hQTr, dotProduct_zero]
  have hQw_Qw : (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w := by
    rw [hmulVec_dot, _root_.Matrix.mulVec_mulVec, hQ, _root_.Matrix.one_mulVec]
  rw [norm_toLp_two_sq, dotProduct_sub, sub_dotProduct, sub_dotProduct, hQw_Qw, hQw_r,
    dotProduct_comm r (Q *ᵥ w), hQw_r]; ring

private lemma sum_orderEmb_det_sq_updateCol_eq {M k : ℕ} {Q' : _root_.Matrix (Fin M) (Fin k) ℝ}
    (hQ' : Q'ᵀ * Q' = 1) {r' : Fin M → ℝ} (hQ'Tr' : Q'ᵀ *ᵥ r' = 0) :
    (∑ f : Fin k ↪o Fin M,
        ((Q'.submatrix f id).det ^ 2 * (r' ⬝ᵥ r') +
          ∑ j₀ : Fin k, ((Q'.updateCol j₀ r').submatrix f id).det ^ 2)) =
      (k + 1 : ℝ) * (r' ⬝ᵥ r') := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
  have hsumQ : ∑ f : Fin k ↪o Fin M, (Q'.submatrix f id).det ^ 2 = 1 := by
    have hdet1 : (Q'ᵀ * Q').det = 1 := by rw [hQ', _root_.Matrix.det_one]
    rw [_root_.Matrix.det_mul_eq_sum_fin_orderEmb Q'ᵀ Q'] at hdet1
    rw [← hdet1]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hT : (Q'ᵀ.submatrix id f).det = (Q'.submatrix f id).det := by
      rw [← _root_.Matrix.det_transpose]; rfl
    rw [hT, sq]
  have hsumQj : ∀ j₀ : Fin k,
      ∑ f : Fin k ↪o Fin M, ((Q'.updateCol j₀ r').submatrix f id).det ^ 2 = r' ⬝ᵥ r' := fun j₀ ↦ by
    let Qj := Q'.updateCol j₀ r'
    have hgramj :
        Qjᵀ * Qj = _root_.Matrix.diagonal (Function.update (fun _ : Fin k ↦ 1) j₀ (r' ⬝ᵥ r')) := by
      ext a b; by_cases ha : a = j₀ <;> by_cases hb : b = j₀
      · subst ha hb; simp [Qj, _root_.Matrix.mul_apply, dotProduct]
      · subst ha
        simpa [Qj, _root_.Matrix.mul_apply, _root_.Matrix.mulVec, dotProduct, hb, Ne.symm hb,
          mul_comm] using congrFun hQ'Tr' b
      · subst hb
        simpa [Qj, _root_.Matrix.mul_apply, _root_.Matrix.mulVec, dotProduct, ha, Ne.symm ha] using
          congrFun hQ'Tr' a
      · have hQab : ∑ i : Fin M, Q' i a * Q' i b = (1 : _root_.Matrix (Fin k) (Fin k) ℝ) a b := by
          simpa [_root_.Matrix.mul_apply] using congrFun (congrFun hQ' a) b
        have hrow : (Qjᵀ * Qj) a b = (1 : _root_.Matrix (Fin k) (Fin k) ℝ) a b := by
          simpa [Qj, _root_.Matrix.mul_apply, ha, hb] using hQab
        rw [hrow]; by_cases hab : a = b
        · subst hab
          rw [_root_.Matrix.one_apply_eq, _root_.Matrix.diagonal_apply_eq,
            Function.update_of_ne ha]
        · rw [_root_.Matrix.one_apply_ne hab, _root_.Matrix.diagonal_apply_ne _ hab]
    have hdetj : (Qjᵀ * Qj).det = r' ⬝ᵥ r' := by
      rw [hgramj, _root_.Matrix.det_diagonal,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hprod1 :
          ∏ x ∈ Finset.univ.erase j₀,
              Function.update (fun _ : Fin k ↦ (1 : ℝ)) j₀ (r' ⬝ᵥ r') x = 1 :=
        Finset.prod_eq_one fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
      rw [Function.update_self, hprod1, mul_one]
    rw [_root_.Matrix.det_mul_eq_sum_fin_orderEmb Qjᵀ Qj] at hdetj; rw [← hdetj]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hT : (Qjᵀ.submatrix id f).det = (Qj.submatrix f id).det := by
      rw [← _root_.Matrix.det_transpose]; rfl
    rw [hT, sq]
  rw [hsumQ, Finset.sum_congr rfl fun j₀ _ ↦ hsumQj j₀, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

private lemma proj_eq_orthonormalCols_mul_transpose [Fintype m] [Fintype κ] [DecidableEq κ]
    {X Q : _root_.Matrix m κ ℝ} {R₀ : _root_.Matrix κ κ ℝ} (hX : X.rank = Fintype.card κ)
    (hQ : Qᵀ * Q = 1) (hR₀ : IsUnit R₀) (hX_eq : X = Q * R₀) : X * X.pinv = Q * Qᵀ := by
  have hR₀_det : IsUnit R₀.det := (_root_.Matrix.isUnit_iff_isUnit_det R₀).mp hR₀
  have hR₀T_det : IsUnit R₀ᵀ.det := (_root_.Matrix.det_transpose R₀).symm ▸ hR₀_det
  have hgram : Xᵀ * X = R₀ᵀ * R₀ := by
    rw [hX_eq]
    calc (Q * R₀)ᵀ * (Q * R₀) = R₀ᵀ * (Qᵀ * Q) * R₀ := by
          simp [_root_.Matrix.transpose_mul, _root_.Matrix.mul_assoc]
      _ = R₀ᵀ * R₀ := by rw [hQ, _root_.Matrix.mul_one]
  have hgram_inv : (R₀ᵀ * R₀)⁻¹ = R₀⁻¹ * R₀ᵀ⁻¹ := _root_.Matrix.inv_eq_left_inv (by
    calc (R₀⁻¹ * R₀ᵀ⁻¹) * (R₀ᵀ * R₀) = R₀⁻¹ * (R₀ᵀ⁻¹ * R₀ᵀ) * R₀ := by
          simp [_root_.Matrix.mul_assoc]
      _ = 1 := by
        rw [_root_.Matrix.nonsing_inv_mul _ hR₀T_det, _root_.Matrix.mul_one,
          _root_.Matrix.nonsing_inv_mul _ hR₀_det])
  rw [_root_.Matrix.pinv_eq_of_mulVec_injective
      ((_root_.Matrix.rank_eq_card_iff_mulVec_injective X).mp hX),
    _root_.Matrix.conjTranspose_eq_transpose_of_trivial, hgram, hgram_inv]
  conv_lhs => rw [hX_eq]
  calc (Q * R₀) * (R₀⁻¹ * R₀ᵀ⁻¹ * (Q * R₀)ᵀ)
        = Q * (R₀ * R₀⁻¹) * (R₀ᵀ⁻¹ * R₀ᵀ) * Qᵀ := by
          simp [_root_.Matrix.transpose_mul, _root_.Matrix.mul_assoc]
    _ = Q * Qᵀ := by
        rw [_root_.Matrix.mul_nonsing_inv _ hR₀_det, _root_.Matrix.nonsing_inv_mul _ hR₀T_det,
          _root_.Matrix.mul_one, _root_.Matrix.mul_one]

private lemma volSampleLS_orderEmb_eval [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ]
    {X Q : _root_.Matrix m κ ℝ} {R₀ : _root_.Matrix κ κ ℝ} {y : m → ℝ}
    (hX : X.rank = Fintype.card κ) (hQ : Qᵀ * Q = 1) (hR₀ : IsUnit R₀) (hX_eq : X = Q * R₀)
    (hQTr : Qᵀ *ᵥ ((1 - X * X.pinv) *ᵥ y) = 0)
    (hy_decomp : y = Q *ᵥ (Qᵀ *ᵥ y) + (1 - X * X.pinv) *ᵥ y)
    (em : Fin (Fintype.card m) ≃ m) (ek : Fin (Fintype.card κ) ≃ κ)
    (f : Fin (Fintype.card κ) ↪o Fin (Fintype.card m)) :
    let r := (1 - X * X.pinv) *ᵥ y
    let S := Finset.univ.map (f.toEmbedding.trans em.toEmbedding)
    let Q' := Q.submatrix em ek
    let r' := r ∘ em
    ((volumeSamplingPMF Xᵀ (Fintype.card κ)
        (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) S).toReal =
      (Q'.submatrix f id).det ^ 2 ∧
    ((Q'.submatrix f id).det ≠ 0 →
      ((volumeSamplingPMF Xᵀ (Fintype.card κ)
          (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) S).toReal *
        ‖WithLp.toLp 2 (X *ᵥ volSampleLS X y S - y)‖ ^ 2 =
        (Q'.submatrix f id).det ^ 2 * (r' ⬝ᵥ r') +
          ∑ j₀ : Fin (Fintype.card κ), ((Q'.updateCol j₀ r').submatrix f id).det ^ 2) := by
  intro r S Q' r'
  have hR₀_det : IsUnit R₀.det := (_root_.Matrix.isUnit_iff_isUnit_det R₀).mp hR₀
  have hdetXTX : (Xᵀ * X).det = R₀.det ^ 2 := by
    have hgram : Xᵀ * X = R₀ᵀ * R₀ := by
      rw [hX_eq]
      calc (Q * R₀)ᵀ * (Q * R₀) = R₀ᵀ * (Qᵀ * Q) * R₀ := by
            simp [_root_.Matrix.transpose_mul, _root_.Matrix.mul_assoc]
        _ = R₀ᵀ * R₀ := by rw [hQ, _root_.Matrix.mul_one]
    rw [hgram, _root_.Matrix.det_mul, _root_.Matrix.det_transpose, sq]
  let ef : κ ≃ ↥S := equivMapFin em ek f
  have hval : (Subtype.val ∘ ef : κ → m) = em ∘ f ∘ ek.symm := val_comp_equivMapFin em ek f
  let Qe : _root_.Matrix κ κ ℝ := Q.submatrix (Subtype.val ∘ ef) id
  let Xe : _root_.Matrix κ κ ℝ := X.submatrix (Subtype.val ∘ ef) id
  have hXe_eq : Xe = Qe * R₀ := by
    ext a b; change X ((Subtype.val ∘ ef) a) b = _
    rw [hX_eq]; simp [Qe, _root_.Matrix.mul_apply]
  have hQe_sub : Qe.submatrix ek ek = Q'.submatrix f id := by ext a b; simp [Qe, Q', hval]
  have hQe_det : Qe.det = (Q'.submatrix f id).det := by
    rw [← hQe_sub, _root_.Matrix.det_submatrix_equiv_self ek]
  have hprob :
      ((volumeSamplingPMF Xᵀ (Fintype.card κ)
          (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) S).toReal =
        (Q'.submatrix f id).det ^ 2 := by
    rw [toReal_volumeSamplingPMF_transpose_of_rank_eq hX S ef,
      show (X.submatrix (Subtype.val ∘ ef) id) = Xe from rfl, hXe_eq, _root_.Matrix.det_mul,
      mul_pow, hdetXTX, mul_div_cancel_right₀ _ (pow_ne_zero 2 hR₀_det.ne_zero), hQe_det]
  refine ⟨hprob, fun h0 ↦ ?_⟩; rw [hprob]
  have hu_Qf : IsUnit (Q'.submatrix f id).det := h0.isUnit
  have hu_Qe : IsUnit Qe.det := hQe_det.symm ▸ hu_Qf
  have hu_Xe : IsUnit Xe :=
    (_root_.Matrix.isUnit_iff_isUnit_det Xe).mpr
      (by rw [hXe_eq, _root_.Matrix.det_mul]; exact hu_Qe.mul hR₀_det)
  have hXe_inv : Xe⁻¹ = R₀⁻¹ * Qe⁻¹ := _root_.Matrix.inv_eq_left_inv (by
    calc (R₀⁻¹ * Qe⁻¹) * Xe = R₀⁻¹ * (Qe⁻¹ * Qe) * R₀ := by
          rw [hXe_eq]; simp [_root_.Matrix.mul_assoc]
      _ = 1 := by
        rw [_root_.Matrix.nonsing_inv_mul _ hu_Qe, _root_.Matrix.mul_one,
          _root_.Matrix.nonsing_inv_mul _ hR₀_det])
  let α : κ → ℝ := Qᵀ *ᵥ y
  have hr_eq : (1 - X * X.pinv) *ᵥ y = r := rfl
  have hfit : X *ᵥ volSampleLS X y S - y = Q *ᵥ (Qe⁻¹ *ᵥ (r ∘ Subtype.val ∘ ef)) - r := by
    rw [volSampleLS_eq_inv_mulVec X y S ef hu_Xe,
      show (X.submatrix (Subtype.val ∘ ef) id) = Xe from rfl, hXe_inv]
    have hy_ef : (y ∘ Subtype.val ∘ ef) = Qe *ᵥ α + (r ∘ Subtype.val ∘ ef) := by
      ext a
      have hy_a : y ((ef a).1) = (Q *ᵥ α) ((ef a).1) + r ((ef a).1) := congrFun hy_decomp (ef a).1
      have hQa : (Qe *ᵥ α) a = (Q *ᵥ α) ((ef a).1) := rfl
      simpa only [Function.comp_apply, Pi.add_apply, hQa] using hy_a
    calc X *ᵥ ((R₀⁻¹ * Qe⁻¹) *ᵥ (y ∘ Subtype.val ∘ ef)) - y
          = (Q * R₀ * R₀⁻¹) *ᵥ (Qe⁻¹ *ᵥ (Qe *ᵥ α + (r ∘ Subtype.val ∘ ef))) - (Q *ᵥ α + r) := by
            rw [hy_ef, _root_.Matrix.mulVec_mulVec]; conv_lhs => enter [1, 1]; rw [hX_eq]
            conv_lhs => enter [2]; rw [hy_decomp]
            simp only [α, hr_eq, _root_.Matrix.mulVec_mulVec, _root_.Matrix.mul_assoc]
      _ = Q *ᵥ (α + Qe⁻¹ *ᵥ (r ∘ Subtype.val ∘ ef)) - (Q *ᵥ α + r) := by
            rw [_root_.Matrix.mul_assoc Q R₀ R₀⁻¹, _root_.Matrix.mul_nonsing_inv _ hR₀_det,
              _root_.Matrix.mul_one, _root_.Matrix.mulVec_add, _root_.Matrix.mulVec_mulVec,
              _root_.Matrix.nonsing_inv_mul _ hu_Qe, _root_.Matrix.one_mulVec]
      _ = Q *ᵥ (Qe⁻¹ *ᵥ (r ∘ Subtype.val ∘ ef)) - r := by
            rw [_root_.Matrix.mulVec_add]; abel
  let w' : Fin (Fintype.card κ) → ℝ := (Q'.submatrix f id)⁻¹ *ᵥ (r' ∘ f)
  have hw_norm :
      (Qe⁻¹ *ᵥ (r ∘ Subtype.val ∘ ef)) ⬝ᵥ (Qe⁻¹ *ᵥ (r ∘ Subtype.val ∘ ef)) = w' ⬝ᵥ w' := by
    let Qinv : _root_.Matrix κ κ ℝ := Qe⁻¹
    have hw_eq : ∀ a, w' a = (Qe⁻¹ *ᵥ (r ∘ Subtype.val ∘ ef)) (ek a) := fun a ↦ by
      dsimp [w']; rw [← hQe_sub, inv_submatrix_equiv ek Qe hu_Qe]
      change (∑ c, Qinv (ek a) (ek c) * r' (f c)) =
        ∑ x : κ, Qinv (ek a) x * r ((Subtype.val ∘ ef) x)
      rw [← ek.sum_comp (fun x : κ ↦ Qinv (ek a) x * r ((Subtype.val ∘ ef) x))]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hidx : (ef (ek c)).1 = em (f c) := by simpa using congrFun hval (ek c)
      simp [hidx, r']
    calc (Qe⁻¹ *ᵥ (r ∘ Subtype.val ∘ ef)) ⬝ᵥ (Qe⁻¹ *ᵥ (r ∘ Subtype.val ∘ ef))
          = ∑ a, (Qe⁻¹ *ᵥ (r ∘ Subtype.val ∘ ef)) (ek a) *
              (Qe⁻¹ *ᵥ (r ∘ Subtype.val ∘ ef)) (ek a) := (ek.sum_comp _).symm
      _ = w' ⬝ᵥ w' := Finset.sum_congr rfl fun a _ ↦ by rw [hw_eq a]
  have hrr' : r ⬝ᵥ r = r' ⬝ᵥ r' := (em.sum_comp fun i ↦ r i * r i).symm
  rw [hfit, pythagoras_orthonormalCols hQ hQTr, hw_norm, hrr', mul_add]; congr 1
  rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  have hcramer :=
    congrFun (_root_.Matrix.det_smul_inv_mulVec_eq_cramer (Q'.submatrix f id) (r' ∘ f) hu_Qf) j₀
  rw [Pi.smul_apply, smul_eq_mul, _root_.Matrix.cramer_apply] at hcramer
  have hupd :
      (Q'.submatrix f id).updateCol j₀ (r' ∘ f) = (Q'.updateCol j₀ r').submatrix f id := by
    ext a b; by_cases hb : b = j₀
    · subst hb; simp
    · simp [hb]
  rw [← hupd, ← hcramer]; ring

private lemma integral_norm_sq_mulVec_volSampleLS_sub_le_and_eq
    [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ]
    {X : _root_.Matrix m κ ℝ} (hX : X.rank = Fintype.card κ) (y : m → ℝ) :
    (∫ S, ‖WithLp.toLp 2 (X *ᵥ volSampleLS X y S - y)‖ ^ 2
        ∂(volumeSamplingMeasure Xᵀ (Fintype.card κ)
          (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) ≤
      (Fintype.card κ + 1 : ℝ) * ‖WithLp.toLp 2 ((1 - X * X.pinv) *ᵥ y)‖ ^ 2) ∧
    ((∀ S : Finset m, S.card = Fintype.card κ →
        ∃ e : κ ≃ S, IsUnit (X.submatrix (Subtype.val ∘ e) id)) →
      ∫ S, ‖WithLp.toLp 2 (X *ᵥ volSampleLS X y S - y)‖ ^ 2
        ∂(volumeSamplingMeasure Xᵀ (Fintype.card κ)
          (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) =
      (Fintype.card κ + 1 : ℝ) * ‖WithLp.toLp 2 ((1 - X * X.pinv) *ᵥ y)‖ ^ 2) := by
  obtain ⟨Q, R₀, hQ, hR₀, hX_eq⟩ := exists_orthonormalCols_mul_isUnit hX
  have hproj : X * X.pinv = Q * Qᵀ := proj_eq_orthonormalCols_mul_transpose hX hQ hR₀ hX_eq
  let r : m → ℝ := (1 - X * X.pinv) *ᵥ y
  have hy_decomp : y = Q *ᵥ (Qᵀ *ᵥ y) + r := by
    dsimp [r]
    rw [hproj, _root_.Matrix.sub_mulVec, _root_.Matrix.one_mulVec,
      _root_.Matrix.mulVec_mulVec, add_sub_cancel]
  have hQTr : Qᵀ *ᵥ r = 0 := by
    calc Qᵀ *ᵥ ((1 - X * X.pinv) *ᵥ y)
        = (Qᵀ * (1 - Q * Qᵀ)) *ᵥ y := by rw [hproj, _root_.Matrix.mulVec_mulVec]
      _ = (Qᵀ - (Qᵀ * Q) * Qᵀ) *ᵥ y := by
          rw [_root_.Matrix.mul_sub, _root_.Matrix.mul_one, _root_.Matrix.mul_assoc]
      _ = 0 := by rw [hQ, _root_.Matrix.one_mul, sub_self, _root_.Matrix.zero_mulVec]
  let em : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let ek : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let Q' := Q.submatrix em ek; let r' := r ∘ em
  have hQ' : Q'ᵀ * Q' = 1 := by
    have hsub : (Qᵀ * Q).submatrix ek ek = Q'ᵀ * Q' := by
      ext a b; simp [Q', _root_.Matrix.mul_apply, ← em.sum_comp]
    rw [← hsub, hQ]; ext a b; simp [_root_.Matrix.one_apply, ek.injective.eq_iff]
  have hQ'Tr' : Q'ᵀ *ᵥ r' = 0 := by
    ext a
    have hsum : (Q'ᵀ *ᵥ r') a = (Qᵀ *ᵥ r) (ek a) := by
      simp only [Q', r', _root_.Matrix.mulVec, dotProduct, _root_.Matrix.transpose_apply,
        _root_.Matrix.submatrix_apply, Function.comp_apply]
      exact em.sum_comp fun i ↦ Q i (ek a) * r i
    rw [hsum, hQTr]; rfl
  have hr'_norm : r' ⬝ᵥ r' = ‖WithLp.toLp 2 r‖ ^ 2 := by
    rw [norm_toLp_two_sq]; exact em.sum_comp fun i ↦ r i * r i
  let S_of : (Fin (Fintype.card κ) ↪o Fin (Fintype.card m)) → Finset m :=
    fun f ↦ Finset.univ.map (f.toEmbedding.trans em.toEmbedding)
  have hexpand :
      ∫ S, ‖WithLp.toLp 2 (X *ᵥ volSampleLS X y S - y)‖ ^ 2
        ∂(volumeSamplingMeasure Xᵀ (Fintype.card κ)
          (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) =
      ∑ f : Fin (Fintype.card κ) ↪o Fin (Fintype.card m),
        ((volumeSamplingPMF Xᵀ (Fintype.card κ)
            (by rw [_root_.Matrix.rank_transpose]; exact hX.ge))
            (S_of f)).toReal * ‖WithLp.toLp 2 (X *ᵥ volSampleLS X y (S_of f) - y)‖ ^ 2 := by
    rw [volumeSamplingMeasure_def, PMF.integral_eq_sum, sum_volumeSampling_powersetCard hX,
      sum_powersetCard_eq_sum_fin_orderEmb em]
    simp_rw [smul_eq_mul]; rfl
  have hf_eval := fun f ↦ volSampleLS_orderEmb_eval hX hQ hR₀ hX_eq hQTr hy_decomp em ek f
  rw [hexpand, ← hr'_norm, ← sum_orderEmb_det_sq_updateCol_eq hQ' hQ'Tr']
  refine ⟨Finset.sum_le_sum fun f _ ↦ ?_,
    fun hgen ↦ Finset.sum_congr rfl fun f _ ↦ (hf_eval f).2 ?_⟩
  · by_cases h0 : (Q'.submatrix f id).det = 0
    · rw [(hf_eval f).1, h0, zero_pow two_ne_zero, zero_mul, zero_mul, zero_add]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · exact le_of_eq ((hf_eval f).2 h0)
  · have hSf_card : (S_of f).card = Fintype.card κ := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hsupp : S_of f ∈ (volumeSamplingPMF Xᵀ (Fintype.card κ)
        (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)).support :=
      (mem_support_volumeSamplingPMF_transpose_iff hX (S_of f)).mpr (hgen (S_of f) hSf_card)
    have hne : ((volumeSamplingPMF Xᵀ (Fintype.card κ)
        (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) (S_of f)).toReal ≠ 0 := by
      rw [ENNReal.toReal_ne_zero]
      exact ⟨(PMF.mem_support_iff _ _).mp hsupp, PMF.apply_ne_top _ (S_of f)⟩
    rw [(hf_eval f).1] at hne; exact (pow_ne_zero_iff two_ne_zero).mp hne

/-- **Deshpande–Rademacher–Vempala–Wang `(k + 1)` Euclidean residual bound.** For
`X : Matrix m κ ℝ` of full column rank `X.rank = Fintype.card κ` and any `y : m → ℝ`, the expected
squared Euclidean residual of `volSampleLS X y S` under row volume sampling is at most
`(Fintype.card κ + 1) * ‖(1 - X * X.pinv) *ᵥ y‖₂²`. -/
theorem integral_norm_sq_mulVec_volSampleLS_sub_le [Fintype m] [DecidableEq m] [Fintype κ]
    {X : _root_.Matrix m κ ℝ} (hX : X.rank = Fintype.card κ) (y : m → ℝ) :
    ∫ S, ‖WithLp.toLp 2 (X *ᵥ volSampleLS X y S - y)‖ ^ 2
      ∂(volumeSamplingMeasure Xᵀ (Fintype.card κ)
        (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) ≤
      (Fintype.card κ + 1 : ℝ) * ‖WithLp.toLp 2 ((1 - X * X.pinv) *ᵥ y)‖ ^ 2 := by
  classical
  exact (integral_norm_sq_mulVec_volSampleLS_sub_le_and_eq hX y).1

/-- **General-position exact `(k + 1)` Euclidean residual identity.** When `X : Matrix m κ ℝ` has
full column rank `Fintype.card κ` and every `|κ|`-element row subset `S` of `X` is nonsingular, the
expected squared Euclidean residual of `volSampleLS X y S` equals
`(Fintype.card κ + 1) * ‖(1 - X * X.pinv) *ᵥ y‖₂²`. -/
theorem integral_norm_sq_mulVec_volSampleLS_sub_eq [Fintype m] [DecidableEq m]
    [Fintype κ] [DecidableEq κ] {X : _root_.Matrix m κ ℝ} (hX : X.rank = Fintype.card κ)
    (hgen : ∀ S : Finset m, S.card = Fintype.card κ →
      ∃ e : κ ≃ S, IsUnit (X.submatrix (Subtype.val ∘ e) id))
    (y : m → ℝ) :
    ∫ S, ‖WithLp.toLp 2 (X *ᵥ volSampleLS X y S - y)‖ ^ 2
      ∂(volumeSamplingMeasure Xᵀ (Fintype.card κ)
        (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) =
      (Fintype.card κ + 1 : ℝ) * ‖WithLp.toLp 2 ((1 - X * X.pinv) *ᵥ y)‖ ^ 2 :=
  (integral_norm_sq_mulVec_volSampleLS_sub_le_and_eq hX y).2 hgen

open scoped _root_.Matrix.Norms.Frobenius in
/-- **Unbiasedness of volume-sampled matrix-RHS least squares.** For `X : Matrix m κ ℝ` of full
column rank `X.rank = Fintype.card κ` and any `Y : Matrix m n ℝ`, the expectation of
`volSampleLSMatrix X Y S` under row volume sampling equals `X.pinv * Y`. -/
theorem integral_volSampleLSMatrix_eq_pinv_mul [Fintype m] [DecidableEq m]
    [Fintype κ] [Fintype n] {X : _root_.Matrix m κ ℝ} (hX : X.rank = Fintype.card κ)
    (Y : _root_.Matrix m n ℝ) :
    ∫ S, volSampleLSMatrix X Y S
      ∂(volumeSamplingMeasure Xᵀ (Fintype.card κ)
        (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) = X.pinv * Y := by
  let p := volumeSamplingPMF Xᵀ (Fintype.card κ) (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)
  rw [volumeSamplingMeasure_def, PMF.integral_eq_sum]; ext a c; rw [_root_.Matrix.sum_apply]
  have hcol := congrFun (integral_volSampleLS_eq_pinv_mulVec hX (fun r : m ↦ Y r c)) a
  rw [volumeSamplingMeasure_def, PMF.integral_eq_sum, Finset.sum_apply] at hcol
  have hcol_sum :
      (∑ S : Finset m, ((p S).toReal • volSampleLSMatrix X Y S) a c) =
        ∑ S : Finset m, ((p S).toReal • volSampleLS X (fun r : m ↦ Y r c) S) a :=
    Finset.sum_congr rfl fun S _ ↦ by
      simp only [_root_.Matrix.smul_apply, Pi.smul_apply,
        congrFun (volSampleLSMatrix_col X Y S c) a]
  rw [hcol_sum, hcol, _root_.Matrix.mul_apply, _root_.Matrix.mulVec, dotProduct]

open scoped _root_.Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_col [Fintype m] [Fintype n] (A : _root_.Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ c : n, ‖WithLp.toLp 2 (fun r : m ↦ A r c)‖ ^ 2 := by
  rw [_root_.Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp_rw [Real.rpow_two, norm_toLp_two_sq, dotProduct, Real.norm_eq_abs, sq_abs, sq]
  exact Finset.sum_comm

open scoped _root_.Matrix.Norms.Frobenius in
private lemma integral_frobenius_norm_sq_mul_volSampleLSMatrix_sub_decomp
    [Fintype m] [DecidableEq m] [Fintype κ] [Fintype n]
    {X : _root_.Matrix m κ ℝ} (hX : X.rank = Fintype.card κ) (Y : _root_.Matrix m n ℝ) :
    let μ := volumeSamplingMeasure Xᵀ (Fintype.card κ)
      (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)
    (∫ S, ‖X * volSampleLSMatrix X Y S - Y‖ ^ 2 ∂μ =
      ∑ c : n,
        ∫ S, ‖WithLp.toLp 2 (X *ᵥ volSampleLS X (fun r ↦ Y r c) S - fun r ↦ Y r c)‖ ^ 2 ∂μ) ∧
    ((Fintype.card κ + 1 : ℝ) * ‖(1 - X * X.pinv) * Y‖ ^ 2 =
      ∑ c : n, (Fintype.card κ + 1 : ℝ) *
        ‖WithLp.toLp 2 ((1 - X * X.pinv) *ᵥ fun r ↦ Y r c)‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · simp_rw [volumeSamplingMeasure_def, PMF.integral_eq_sum, frobenius_norm_sq_eq_sum_col,
      smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun S _ ↦ congrArg (_ * ·) ?_
    exact congrArg (fun v ↦ ‖WithLp.toLp 2 v‖ ^ 2) (funext fun r ↦ by
      simp only [_root_.Matrix.sub_apply, _root_.Matrix.mul_apply, Pi.sub_apply,
        _root_.Matrix.mulVec, dotProduct, congrFun (volSampleLSMatrix_col X Y S c)])
  · rw [← Finset.mul_sum, frobenius_norm_sq_eq_sum_col]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun c _ ↦ congrArg (fun v ↦ ‖WithLp.toLp 2 v‖ ^ 2)
      (funext fun r ↦ by simp [_root_.Matrix.mul_apply, _root_.Matrix.mulVec, dotProduct]))

open scoped _root_.Matrix.Norms.Frobenius in
/-- **Dereziński–Warmuth `(k + 1)` Frobenius residual bound.** For `X : Matrix m κ ℝ` of full
column rank `X.rank = Fintype.card κ` and any `Y : Matrix m n ℝ`, the expected squared Frobenius
residual of `volSampleLSMatrix X Y S` under row volume sampling is at most
`(Fintype.card κ + 1) * ‖(1 - X * X.pinv) * Y‖ ^ 2`. -/
theorem integral_frobenius_norm_sq_mul_volSampleLSMatrix_sub_le [Fintype m] [DecidableEq m]
    [Fintype κ] [Fintype n] {X : _root_.Matrix m κ ℝ} (hX : X.rank = Fintype.card κ)
    (Y : _root_.Matrix m n ℝ) :
    ∫ S, ‖X * volSampleLSMatrix X Y S - Y‖ ^ 2
      ∂(volumeSamplingMeasure Xᵀ (Fintype.card κ)
        (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) ≤
      (Fintype.card κ + 1 : ℝ) * ‖(1 - X * X.pinv) * Y‖ ^ 2 := by
  obtain ⟨hlhs, hrhs⟩ := integral_frobenius_norm_sq_mul_volSampleLSMatrix_sub_decomp hX Y
  rw [hlhs, hrhs]
  exact Finset.sum_le_sum fun c _ ↦ integral_norm_sq_mulVec_volSampleLS_sub_le hX (fun r ↦ Y r c)

open scoped _root_.Matrix.Norms.Frobenius in
/-- **General-position exact `(k + 1)` Frobenius residual identity.** When `X : Matrix m κ ℝ` has
full column rank `Fintype.card κ` and every `|κ|`-element row subset `S` of `X` is nonsingular, the
expected squared Frobenius residual of `volSampleLSMatrix X Y S` equals
`(Fintype.card κ + 1) * ‖(1 - X * X.pinv) * Y‖ ^ 2`. -/
theorem integral_frobenius_norm_sq_mul_volSampleLSMatrix_sub_eq [Fintype m] [DecidableEq m]
    [Fintype κ] [DecidableEq κ] [Fintype n] {X : _root_.Matrix m κ ℝ}
    (hX : X.rank = Fintype.card κ)
    (hgen : ∀ S : Finset m, S.card = Fintype.card κ →
      ∃ e : κ ≃ S, IsUnit (X.submatrix (Subtype.val ∘ e) id)) (Y : _root_.Matrix m n ℝ) :
    ∫ S, ‖X * volSampleLSMatrix X Y S - Y‖ ^ 2
      ∂(volumeSamplingMeasure Xᵀ (Fintype.card κ)
        (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) =
      (Fintype.card κ + 1 : ℝ) * ‖(1 - X * X.pinv) * Y‖ ^ 2 := by
  obtain ⟨hlhs, hrhs⟩ := integral_frobenius_norm_sq_mul_volSampleLSMatrix_sub_decomp hX Y
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun c _ ↦
    integral_norm_sq_mulVec_volSampleLS_sub_eq hX hgen (fun r ↦ Y r c)

end LeastSquaresGuarantees

/-! ### 3. Concrete low-dimensional equality, strict-inequality, and sharpness witnesses -/

section Witnesses

private lemma rank_fin_three_two_witness (X : _root_.Matrix (Fin 3) (Fin 2) ℝ)
    (hX00 : X 0 0 = 1) (hX01 : X 0 1 = 0)
    (hX10 : X 1 0 = 0) (hX11 : X 1 1 = 1) : X.rank = Fintype.card (Fin 2) := by
  refine le_antisymm X.rank_le_card_width ?_
  rw [Fintype.card_fin]
  have hinj : Function.Injective X.mulVec := fun u v huv ↦ by
    ext i; fin_cases i
    · simpa [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, hX00, hX01] using
        congrFun huv 0
    · simpa [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, hX10, hX11] using
        congrFun huv 1
  exact ((_root_.Matrix.rank_eq_card_iff_mulVec_injective X).mpr hinj).ge

private def pairFin3Equiv (a b : Fin 3) (hab : a ≠ b) : Fin 2 ≃ ↥({a, b} : Finset (Fin 3)) where
  toFun i := if i = 0 then ⟨a, Finset.mem_insert_self a {b}⟩
    else ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
  invFun x := if x.1 = a then 0 else 1
  left_inv i := by fin_cases i <;> simp [hab.symm]
  right_inv x := by
    rcases x with ⟨x, hx⟩
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · simp
    · rcases Finset.mem_singleton.mp hxb with rfl; simp [hab.symm]

private lemma sum_powersetCard_two_fin3 (g : Finset (Fin 3) → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2, g S =
      g {0, 1} + g {0, 2} + g {1, 2} := by
  have hpow2 : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by decide
  have h01 : ({0, 1} : Finset (Fin 3)) ≠ {0, 2} := by decide
  have h02 : ({0, 1} : Finset (Fin 3)) ≠ {1, 2} := by decide
  have h12 : ({0, 2} : Finset (Fin 3)) ≠ {1, 2} := by decide
  rw [hpow2]; simp [Finset.sum_insert, h01, h02, h12, add_assoc]

/-- **Exact-equality `Fin 3 × Fin 2` witness** for the `(k + 1)` volume-sampling residual bound:
for `X = [[1, 0], [0, 1], [1, 1]]` (`rank = 2`) and `y = (0, 0, 1)` (`(1 - X X⁺) y ≠ 0`),
the expected squared residual equals `(2 + 1) * ‖(1 - X X⁺) y‖₂²`. -/
theorem exists_volSampleLS_residual_eq_fin_three_two :
    ∃ (X : _root_.Matrix (Fin 3) (Fin 2) ℝ) (y : Fin 3 → ℝ) (hX : X.rank = Fintype.card (Fin 2)),
      (1 - X * X.pinv) *ᵥ y ≠ 0 ∧
      ∫ S, ‖WithLp.toLp 2 (X *ᵥ volSampleLS X y S - y)‖ ^ 2
        ∂(volumeSamplingMeasure Xᵀ (Fintype.card (Fin 2))
          (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) =
        (Fintype.card (Fin 2) + 1 : ℝ) * ‖WithLp.toLp 2 ((1 - X * X.pinv) *ᵥ y)‖ ^ 2 := by
  let X : _root_.Matrix (Fin 3) (Fin 2) ℝ := _root_.Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 1 => 1 | _, _ => 0
  let y : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 0
  have hX : X.rank = Fintype.card (Fin 2) := rank_fin_three_two_witness X rfl rfl rfl rfl
  have hpinv : X.pinv = (Xᵀ * X)⁻¹ * Xᵀ := by
    simpa only [_root_.Matrix.conjTranspose_eq_transpose_of_trivial] using
      _root_.Matrix.pinv_eq_of_mulVec_injective
        ((_root_.Matrix.rank_eq_card_iff_mulVec_injective X).mp hX)
  have hXTX : Xᵀ * X = _root_.Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Function.swap, _root_.Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hXTX_inv : (Xᵀ * X)⁻¹ =
      _root_.Matrix.of fun i j : Fin 2 ↦ if i = j then (2 / 3 : ℝ) else (-1 / 3 : ℝ) :=
    _root_.Matrix.inv_eq_left_inv (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hXTX, _root_.Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  have hXTy : Xᵀ *ᵥ y = fun _ : Fin 2 ↦ 1 := by
    ext i; fin_cases i <;> simp [X, y, _root_.Matrix.mulVec, dotProduct]
  have hbeta : (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y) = fun _ : Fin 2 ↦ (1 / 3 : ℝ) := by
    rw [hXTX_inv, hXTy]
    ext i; fin_cases i <;> simp [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hres2 : ((1 - X * X.pinv) *ᵥ y) 2 = 1 / 3 := by
    have hfit : (X * X.pinv) *ᵥ y = X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) := by
      rw [hpinv, _root_.Matrix.mulVec_mulVec, _root_.Matrix.mulVec_mulVec, _root_.Matrix.mul_assoc]
    rw [_root_.Matrix.sub_mulVec, _root_.Matrix.one_mulVec, hfit, hbeta]
    simp [X, y, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hne : (1 - X * X.pinv) *ᵥ y ≠ 0 := fun h ↦ by
    have h0 : ((1 - X * X.pinv) *ᵥ y) 2 = 0 := congrFun h 2; linarith
  have hgen : ∀ S : Finset (Fin 3), S.card = Fintype.card (Fin 2) →
      ∃ e : Fin 2 ≃ S, IsUnit (X.submatrix (Subtype.val ∘ e) id) := fun S hScard ↦ by
    have hmem : S ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by
      rw [← (by decide : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}})]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · refine ⟨pairFin3Equiv 0 1 (by decide), (_root_.Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
      rw [_root_.Matrix.det_fin_two]; simp [X, pairFin3Equiv]
    · rcases Finset.mem_insert.mp hmem with rfl | hmem
      · refine ⟨pairFin3Equiv 0 2 (by decide), (_root_.Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
        rw [_root_.Matrix.det_fin_two]; simp [X, pairFin3Equiv]
      · rcases Finset.mem_singleton.mp hmem with rfl
        refine ⟨pairFin3Equiv 1 2 (by decide), (_root_.Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
        rw [_root_.Matrix.det_fin_two]; simp [X, pairFin3Equiv]
  exact ⟨X, y, hX, hne, integral_norm_sq_mulVec_volSampleLS_sub_eq hX hgen y⟩

/-- **Strict-inequality `Fin 3 × Fin 2` witness** for the `(k + 1)` volume-sampling residual bound:
for `X = [[1, 0], [0, 1], [0, 0]]` (`rank = 2`) and `y = (0, 0, 1)`, only `S = {0, 1}` has positive
sampling weight and the expected squared residual is `1 < (2 + 1) * 1 = 3`. -/
theorem exists_volSampleLS_residual_lt_fin_three_two :
    ∃ (X : _root_.Matrix (Fin 3) (Fin 2) ℝ) (y : Fin 3 → ℝ) (hX : X.rank = Fintype.card (Fin 2)),
      ∫ S, ‖WithLp.toLp 2 (X *ᵥ volSampleLS X y S - y)‖ ^ 2
        ∂(volumeSamplingMeasure Xᵀ (Fintype.card (Fin 2))
          (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) <
        (Fintype.card (Fin 2) + 1 : ℝ) * ‖WithLp.toLp 2 ((1 - X * X.pinv) *ᵥ y)‖ ^ 2 := by
  let X : _root_.Matrix (Fin 3) (Fin 2) ℝ := _root_.Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 | 1, 1 => 1 | _, _ => 0
  let y : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 0
  have hX : X.rank = Fintype.card (Fin 2) := rank_fin_three_two_witness X rfl rfl rfl rfl
  have hpinv : X.pinv = (Xᵀ * X)⁻¹ * Xᵀ := by
    simpa only [_root_.Matrix.conjTranspose_eq_transpose_of_trivial] using
      _root_.Matrix.pinv_eq_of_mulVec_injective
        ((_root_.Matrix.rank_eq_card_iff_mulVec_injective X).mp hX)
  have hXTX : Xᵀ * X = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Function.swap, _root_.Matrix.mul_apply, Fin.sum_univ_three]
  have hXTy : Xᵀ *ᵥ y = 0 := by
    ext i; fin_cases i <;> simp [X, y, _root_.Matrix.mulVec, dotProduct]
  have hres : (1 - X * X.pinv) *ᵥ y = y := by
    rw [hpinv, hXTX, inv_one, _root_.Matrix.one_mul, _root_.Matrix.sub_mulVec,
      _root_.Matrix.one_mulVec, ← _root_.Matrix.mulVec_mulVec, hXTy, _root_.Matrix.mulVec_zero,
      sub_zero]
  refine ⟨X, y, hX, ?_⟩
  have hrhs :
      (Fintype.card (Fin 2) + 1 : ℝ) * ‖WithLp.toLp 2 ((1 - X * X.pinv) *ᵥ y)‖ ^ 2 = 3 := by
    rw [Fintype.card_fin, hres, norm_toLp_two_sq, dotProduct, Fin.sum_univ_three]
    simp [y]; norm_num
  rw [hrhs, integral_volumeSamplingMeasure, _root_.Matrix.transpose_transpose,
    PaperLib.Matrix.principalMinorSum_mul_transpose_card X, hXTX, _root_.Matrix.det_one]
  simp_rw [smul_eq_mul]
  rw [show (Fintype.card (Fin 2) : ℕ) = 2 from Fintype.card_fin 2, sum_powersetCard_two_fin3]
  let e01 := pairFin3Equiv 0 1 (by decide)
  have hX01 : X.submatrix (Subtype.val ∘ e01) id = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, e01, pairFin3Equiv]
  have hu01 : IsUnit (X.submatrix (Subtype.val ∘ e01) id) := by
    rw [_root_.Matrix.isUnit_iff_isUnit_det, hX01, _root_.Matrix.det_one]; exact isUnit_one
  have hpm01 : (X * Xᵀ).principalMinor {0, 1} = 1 := by
    rw [PaperLib.Matrix.principalMinor_mul_transpose_of_equiv X {0, 1} e01, hX01,
      _root_.Matrix.det_one, one_pow]
  have hpm02 : (X * Xᵀ).principalMinor {0, 2} = 0 := by
    rw [PaperLib.Matrix.principalMinor_mul_transpose_of_equiv X {0, 2}
      (pairFin3Equiv 0 2 (by decide)), _root_.Matrix.det_fin_two]; simp [X, pairFin3Equiv]
  have hpm12 : (X * Xᵀ).principalMinor {1, 2} = 0 := by
    rw [PaperLib.Matrix.principalMinor_mul_transpose_of_equiv X {1, 2}
      (pairFin3Equiv 1 2 (by decide)), _root_.Matrix.det_fin_two]; simp [X, pairFin3Equiv]
  have hn01 : ‖WithLp.toLp 2 (X *ᵥ volSampleLS X y {0, 1} - y)‖ ^ 2 = 1 := by
    rw [volSampleLS_eq_inv_mulVec X y {0, 1} e01 hu01, hX01, inv_one, _root_.Matrix.one_mulVec,
      show (y ∘ Subtype.val ∘ e01) = 0 from by ext i; fin_cases i <;> simp [e01, pairFin3Equiv, y],
      _root_.Matrix.mulVec_zero, zero_sub, norm_toLp_two_sq, dotProduct, Fin.sum_univ_three]
    simp [y]
  rw [hpm01, hpm02, hpm12, hn01]; norm_num

/-- **Sharpness witness on `Fin 2 × Fin 1` (`k = 1`).** For `X = (1/√2, 1/√2)ᵀ` and
`y = (1/√2, -1/√2)ᵀ`, one has `Xᵀ * X = 1`, `X.pinv *ᵥ y = 0`,
`‖(1 - X * X.pinv) *ᵥ y‖₂² = 1`, `𝔼[volSampleLS X y S] = 0`, and
`𝔼[‖X *ᵥ volSampleLS X y S - y‖₂²] = 2 = (1 + 1) * ‖(1 - X * X.pinv) *ᵥ y‖₂²`. -/
private theorem volSampleLS_fin_two_one_witness :
    ∃ (X : _root_.Matrix (Fin 2) (Fin 1) ℝ) (y : Fin 2 → ℝ) (hX : X.rank = Fintype.card (Fin 1)),
      Xᵀ * X = 1 ∧ X.pinv *ᵥ y = 0 ∧
      ‖WithLp.toLp 2 ((1 - X * X.pinv) *ᵥ y)‖ ^ 2 = 1 ∧
      ∫ S, volSampleLS X y S
        ∂(volumeSamplingMeasure Xᵀ (Fintype.card (Fin 1))
          (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) = 0 ∧
      ∫ S, ‖WithLp.toLp 2 (X *ᵥ volSampleLS X y S - y)‖ ^ 2
        ∂(volumeSamplingMeasure Xᵀ (Fintype.card (Fin 1))
          (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) = 2 ∧
      (Fintype.card (Fin 1) + 1 : ℝ) * ‖WithLp.toLp 2 ((1 - X * X.pinv) *ᵥ y)‖ ^ 2 = 2 := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  let X : _root_.Matrix (Fin 2) (Fin 1) ℝ := _root_.Matrix.of fun _ _ ↦ s
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then s else -s
  have hs_sq : s * s = 1 / 2 := by
    dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hs_ne : s ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hXTX : Xᵀ * X = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [X, Function.swap, _root_.Matrix.mul_apply, hs_sq]
  have hX : X.rank = Fintype.card (Fin 1) := PaperLib.Matrix.rank_eq_card_of_transpose_mul_self hXTX
  have hpinv : X.pinv = Xᵀ := by
    have hp : X.pinv = (Xᵀ * X)⁻¹ * Xᵀ := by
      simpa only [_root_.Matrix.conjTranspose_eq_transpose_of_trivial] using
        _root_.Matrix.pinv_eq_of_mulVec_injective
          ((_root_.Matrix.rank_eq_card_iff_mulVec_injective X).mp hX)
    rw [hp, hXTX, inv_one, _root_.Matrix.one_mul]
  have hpy : X.pinv *ᵥ y = 0 := by
    rw [hpinv]
    ext j; fin_cases j; simp [X, y, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hres : (1 - X * X.pinv) *ᵥ y = y := by
    rw [_root_.Matrix.sub_mulVec, _root_.Matrix.one_mulVec, ← _root_.Matrix.mulVec_mulVec, hpy,
      _root_.Matrix.mulVec_zero, sub_zero]
  have hres_norm : ‖WithLp.toLp 2 ((1 - X * X.pinv) *ᵥ y)‖ ^ 2 = 1 := by
    rw [hres, norm_toLp_two_sq, dotProduct, Fin.sum_univ_two]; simp [y, hs_sq]; norm_num
  have hgen : ∀ S : Finset (Fin 2), S.card = Fintype.card (Fin 1) →
      ∃ e : Fin 1 ≃ S, IsUnit (X.submatrix (Subtype.val ∘ e) id) := fun S hScard ↦ by
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hScard
    refine ⟨{ toFun := fun _ ↦ ⟨a, Finset.mem_singleton_self a⟩
              invFun := fun _ ↦ 0
              left_inv := fun i ↦ by fin_cases i; rfl
              right_inv := fun ⟨x, hx⟩ ↦ by rcases Finset.mem_singleton.mp hx with rfl; rfl }, ?_⟩
    rw [_root_.Matrix.isUnit_iff_isUnit_det, _root_.Matrix.det_fin_one]; exact hs_ne.isUnit
  have hrhs :
      (Fintype.card (Fin 1) + 1 : ℝ) * ‖WithLp.toLp 2 ((1 - X * X.pinv) *ᵥ y)‖ ^ 2 = 2 := by
    rw [Fintype.card_fin, hres_norm]; norm_num
  exact ⟨X, y, hX, hXTX, hpy, hres_norm,
    (integral_volSampleLS_eq_pinv_mulVec hX y).trans hpy,
    (integral_norm_sq_mulVec_volSampleLS_sub_eq hX hgen y).trans hrhs, hrhs⟩

end Witnesses

end PaperLib.ProbabilityTheory
