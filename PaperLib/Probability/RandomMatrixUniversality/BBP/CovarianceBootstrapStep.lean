module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.FluctuationAveraging
public import PaperLib.Probability.RandomMatrixUniversality.BBP.MarchenkoPasturStieltjes

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Single-Point Self-Consistent and Probabilistic Bootstrap Engine for Sample Covariance Resolvents

Under standard Lean axioms, deterministic and probabilistic building blocks for the optimal local
Marchenko--Pastur
law of sample covariance matrices `X Xᴴ` on product-entry measures
`Measure.pi (fun i : Fin p ↦ Measure.pi (fun μ : Fin n ↦ ν i μ))`:

* Continuity of `X ↦ linearizedResolvent (zeroRows (Matrix.of X) T) w a b` on `ℂ₊`.
* `Sum.inl`-only deterministic multi-row removal stability
  (`linearizedResolvent_zeroRows_inl_bounds_of_good`).
* Exact Ward-identity variance formulas for the centered quadratic form `Z^{(T)}_i` and
  off-diagonal linear form `L_{ij}` involving only `Sum.inl` diagonal entries.
* Sharp and unconditional bounds on `n⁻¹ ∑_μ (G_{μμ} - G^{[i]}_{μμ})`.
* Unified two-branch quadratic stability lemma yielding simultaneously the optimal entrywise bound
  `O(√M_err · Ψ)` and the optimal averaged bound `O(M_err / (n η))` together with the small-branch
  propagation invariant `a x ≤ (2 / 25) d`.
* Row-fluctuation identity `rowFluct_inv_diag_eq_neg_centeredQuad`, polynomial `L^{4q}` moment
  bounds on `(G^{[T]}_{ii})⁻¹`, and Fubini-conditioned high-moment large deviation bounds for
  `Z^{(T)}_i` and `G_{ij}` (`i ≠ j`).
-/

public section
noncomputable section

open Complex Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal NNReal

namespace ProbabilityTheory

/-! ### Continuity and measurability of linearized resolvent entries -/

section ResolventContinuity

private lemma continuous_sum_finset {α β E : Type*} [TopologicalSpace α]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    (s : Finset β) {f : β → α → E} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hbs ih =>
    have hfun : (fun x ↦ ∑ c ∈ insert b s, f c x) = fun x ↦ f b x + ∑ c ∈ s, f c x := by
      ext x; exact Finset.sum_insert hbs
    rw [hfun]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma continuous_prod_finset {α β E : Type*} [TopologicalSpace α]
    [TopologicalSpace E] [CommMonoid E] [ContinuousMul E]
    (s : Finset β) {f : β → α → E} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ ∏ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hbs ih =>
    have hfun : (fun x ↦ ∏ c ∈ insert b s, f c x) = fun x ↦ f b x * ∏ c ∈ s, f c x := by
      ext x; exact Finset.prod_insert hbs
    rw [hfun]
    exact (hf b (Finset.mem_insert_self b s)).mul
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma continuous_matrix_det {m : Type*} [Fintype m] [DecidableEq m]
    {α : Type*} [TopologicalSpace α] {A : α → Matrix m m ℂ}
    (hA : ∀ a b, Continuous (fun x ↦ A x a b)) :
    Continuous (fun x ↦ (A x).det) := by
  have hdet (x : α) : (A x).det =
      ∑ σ : Equiv.Perm m, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : m, A x (σ i) i := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  simp_rw [hdet]
  refine continuous_sum_finset Finset.univ fun σ _ ↦ continuous_const.mul ?_
  exact continuous_prod_finset Finset.univ fun i _ ↦ hA (σ i) i

/-- Continuity of `X ↦ linearizedResolvent (zeroRows (Matrix.of X) T) w a b` on `ℂ \ ℝ`. -/
theorem continuous_linearizedResolvent_entry {p n : ℕ} {w : ℂ} (hw : w.im ≠ 0)
    (T : Finset (Fin p)) (a b : Fin p ⊕ Fin n) :
    Continuous (fun X : Fin p → Fin n → ℂ ↦
      linearizedResolvent (zeroRows (Matrix.of X) T) w a b) := by
  classical
  let M (X : Fin p → Fin n → ℂ) : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ :=
    linearizedMatrix (zeroRows (Matrix.of X) T) w
  have hM_cont (c d : Fin p ⊕ Fin n) : Continuous (fun X ↦ M X c d) := by
    dsimp only [M]
    rcases c with i | μ <;> rcases d with j | ν
    · simp only [linearizedMatrix_def, Matrix.fromBlocks_apply₁₁]
      exact continuous_const
    · simp only [linearizedMatrix_def, Matrix.fromBlocks_apply₁₂, zeroRows_def, Matrix.of_apply]
      split_ifs
      · exact continuous_const
      · exact (continuous_apply ν).comp (continuous_apply i)
    · simp only [linearizedMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply,
        zeroRows_def, Matrix.of_apply]
      split_ifs
      · exact continuous_const
      · exact Complex.conjCLE.continuous.comp ((continuous_apply μ).comp (continuous_apply j))
    · simp only [linearizedMatrix_def, Matrix.fromBlocks_apply₂₂]
      exact continuous_const
  have hdet_cont : Continuous (fun X ↦ (M X).det) := continuous_matrix_det hM_cont
  have hdet_ne (X : Fin p → Fin n → ℂ) : (M X).det ≠ 0 := by
    have hu : IsUnit (M X).det := (Matrix.isUnit_iff_isUnit_det (M X)).mp
      (isUnit_linearizedMatrix (zeroRows (Matrix.of X) T) hw)
    exact hu.ne_zero
  have hadj_cont : Continuous (fun X ↦ (M X).adjugate a b) := by
    have hupd_eq (X : Fin p → Fin n → ℂ) : (M X).adjugate a b =
        (Matrix.of fun c d ↦ if c = b then Pi.single a (1 : ℂ) d else M X c d).det := by
      rw [Matrix.adjugate_apply]
      congr 1; ext c d; simp [Matrix.updateRow_apply]
    simp_rw [hupd_eq]
    refine continuous_matrix_det fun c d ↦ ?_
    simp only [Matrix.of_apply]
    split_ifs
    · exact continuous_const
    · exact hM_cont c d
  have hinv_eq (X : Fin p → Fin n → ℂ) :
      linearizedResolvent (zeroRows (Matrix.of X) T) w a b =
        ((M X).det)⁻¹ * (M X).adjugate a b := by
    rw [linearizedResolvent_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv']
  simp_rw [hinv_eq]
  exact (hdet_cont.inv₀ hdet_ne).mul hadj_cont

end ResolventContinuity

/-! ### Deterministic `Sum.inl` stability, Ward variance identities, and quadratic stability -/

section DeterministicBootstrap

/-- `Sum.inl`-only deterministic multi-row removal stability: if `G(X)` satisfies
`2 * c₁ ≤ ‖G (inl a) (inl a)‖` and `‖G (inl a) (inl b)‖ ≤ Φ_o` (`a ≠ b`) with
`8 * m * Φ_o ≤ c₁`, then for every `T : Finset (Fin p)` with `T.card ≤ m`:
1. `‖G^{[T]} (inl a) (inl b)‖ ≤ (1 + T.card / m) * Φ_o` for `a ≠ b`, `a, b ∉ T`;
2. `‖G^{[T]} (inl a) (inl a) - G (inl a) (inl a)‖ ≤ (T.card / m) * Φ_o` for `a ∉ T`. -/
theorem linearizedResolvent_zeroRows_inl_bounds_of_good {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    {w : ℂ} (hw : w.im ≠ 0) {c₁ Φ_o : ℝ} {m : ℕ}
    (hc₁ : 0 < c₁) (hΦ : 0 ≤ Φ_o) (hm : 1 ≤ m) (hsmall : 8 * (m : ℝ) * Φ_o ≤ c₁)
    (hdiag : ∀ a : Fin p, 2 * c₁ ≤ ‖linearizedResolvent X w (Sum.inl a) (Sum.inl a)‖)
    (hoff : ∀ a b : Fin p, a ≠ b →
      ‖linearizedResolvent X w (Sum.inl a) (Sum.inl b)‖ ≤ Φ_o)
    (T : Finset (Fin p)) (hT : T.card ≤ m) :
    (∀ a b : Fin p, a ∉ T → b ∉ T → a ≠ b →
      ‖linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl b)‖ ≤
        (1 + (T.card : ℝ) / m) * Φ_o) ∧
    (∀ a : Fin p, a ∉ T →
      ‖linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl a) -
        linearizedResolvent X w (Sum.inl a) (Sum.inl a)‖ ≤ ((T.card : ℝ) / m) * Φ_o) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun a b _ _ hab ↦ by simpa [zeroRows_empty] using hoff a b hab,
      fun a _ ↦ by simp [zeroRows_empty]⟩
  | insert i S hiS ih =>
    have hScard : S.card ≤ m :=
      (Nat.le_succ S.card).trans (by simpa [Finset.card_insert_of_notMem hiS] using hT)
    obtain ⟨ih_off, ih_diag⟩ := ih hScard
    have hcard_eq : ((insert i S).card : ℝ) = (S.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem hiS]; push_cast; ring
    have hS_div_le : (S.card : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hScard)
    have hS_off_le : (1 + (S.card : ℝ) / m) * Φ_o ≤ 2 * Φ_o :=
      mul_le_mul_of_nonneg_right (by linarith) hΦ
    have hGi_ge : c₁ ≤ ‖linearizedResolvent (zeroRows X S) w (Sum.inl i) (Sum.inl i)‖ := by
      have hdiff := ih_diag i hiS
      have htri := norm_sub_norm_le (linearizedResolvent X w (Sum.inl i) (Sum.inl i))
        (linearizedResolvent (zeroRows X S) w (Sum.inl i) (Sum.inl i))
      rw [norm_sub_rev] at hdiff
      have hΦ_le : Φ_o ≤ c₁ := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      have hmul_le : (S.card : ℝ) / m * Φ_o ≤ Φ_o := mul_le_of_le_one_left hΦ hS_div_le
      linarith [hdiag i]
    have hstep_bound : (2 * Φ_o) ^ 2 / c₁ ≤ Φ_o / m := by
      rw [div_le_div_iff₀ hc₁ hm_pos]; nlinarith
    have hupd (a b : Fin p) (ha : a ∉ insert i S) (hb : b ∉ insert i S) :
        ‖linearizedResolvent (zeroRows X (insert i S)) w (Sum.inl a) (Sum.inl b) -
          linearizedResolvent (zeroRows X S) w (Sum.inl a) (Sum.inl b)‖ ≤ Φ_o / m := by
      have hai : a ≠ i := fun h ↦ ha (h ▸ Finset.mem_insert_self i S)
      have hbi : b ≠ i := fun h ↦ hb (h ▸ Finset.mem_insert_self i S)
      have haS : a ∉ S := fun h ↦ ha (Finset.mem_insert_of_mem h)
      have hbS : b ∉ S := fun h ↦ hb (Finset.mem_insert_of_mem h)
      have hbi' : (Sum.inl b : Fin p ⊕ Fin n) ≠ Sum.inl i := fun h ↦ hbi (Sum.inl.inj h)
      rw [← zeroRows_singleton_zeroRows, norm_sub_rev,
        linearizedResolvent_sub_zeroRows_single (zeroRows X S) hw i hbi', norm_div, norm_mul]
      have h1 : ‖linearizedResolvent (zeroRows X S) w (Sum.inl a) (Sum.inl i)‖ ≤ 2 * Φ_o :=
        (ih_off a i haS hiS hai).trans hS_off_le
      have h2 : ‖linearizedResolvent (zeroRows X S) w (Sum.inl i) (Sum.inl b)‖ ≤ 2 * Φ_o :=
        (ih_off i b hiS hbS hbi.symm).trans hS_off_le
      have hnum : ‖linearizedResolvent (zeroRows X S) w (Sum.inl a) (Sum.inl i)‖ *
          ‖linearizedResolvent (zeroRows X S) w (Sum.inl i) (Sum.inl b)‖ ≤ (2 * Φ_o) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      exact ((div_le_div_of_nonneg_right hnum (hc₁.le.trans hGi_ge)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hc₁ hGi_ge)).trans hstep_bound
    refine ⟨fun a b ha hb hab ↦ ?_, fun a ha ↦ ?_⟩
    · have haS : a ∉ S := fun h ↦ ha (Finset.mem_insert_of_mem h)
      have hbS : b ∉ S := fun h ↦ hb (Finset.mem_insert_of_mem h)
      have h1 := norm_add_le
        (linearizedResolvent (zeroRows X (insert i S)) w (Sum.inl a) (Sum.inl b) -
          linearizedResolvent (zeroRows X S) w (Sum.inl a) (Sum.inl b))
        (linearizedResolvent (zeroRows X S) w (Sum.inl a) (Sum.inl b))
      rw [sub_add_cancel] at h1
      calc ‖linearizedResolvent (zeroRows X (insert i S)) w (Sum.inl a) (Sum.inl b)‖
          ≤ Φ_o / m + (1 + (S.card : ℝ) / m) * Φ_o :=
            h1.trans (add_le_add (hupd a b ha hb) (ih_off a b haS hbS hab))
        _ = (1 + ((insert i S).card : ℝ) / m) * Φ_o := by rw [hcard_eq]; ring
    · have haS : a ∉ S := fun h ↦ ha (Finset.mem_insert_of_mem h)
      have h1 := norm_add_le
        (linearizedResolvent (zeroRows X (insert i S)) w (Sum.inl a) (Sum.inl a) -
          linearizedResolvent (zeroRows X S) w (Sum.inl a) (Sum.inl a))
        (linearizedResolvent (zeroRows X S) w (Sum.inl a) (Sum.inl a) -
          linearizedResolvent X w (Sum.inl a) (Sum.inl a))
      rw [sub_add_sub_cancel] at h1
      calc ‖linearizedResolvent (zeroRows X (insert i S)) w (Sum.inl a) (Sum.inl a) -
              linearizedResolvent X w (Sum.inl a) (Sum.inl a)‖
          ≤ Φ_o / m + ((S.card : ℝ) / m) * Φ_o :=
            h1.trans (add_le_add (hupd a a ha ha) (ih_diag a haS))
        _ = (((insert i S).card : ℝ) / m) * Φ_o := by rw [hcard_eq]; ring

/-- Exact Frobenius-norm Ward identity for the `G₂₂` block expressed solely in terms of the
`Sum.inl` diagonal entries:
`∑ μ, ∑ ν, ‖G (inr μ) (inr ν)‖² = (‖w‖² / w.im) * ∑ i, (G (inl i) (inl i)).im + ((n : ℝ) - p)`. -/
theorem sum_norm_linearizedResolvent_inr_inr_sq_eq {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℂ)
    {w : ℂ} (hw : w.im ≠ 0) :
    ∑ μ : Fin n, ∑ ν : Fin n, ‖linearizedResolvent Y w (Sum.inr μ) (Sum.inr ν)‖ ^ 2 =
      (‖w‖ ^ 2 / w.im) * ∑ i : Fin p, (linearizedResolvent Y w (Sum.inl i) (Sum.inl i)).im +
        ((n : ℝ) - p) := by
  simp_rw [sum_norm_linearizedResolvent_inr_inr_sq Y hw, ← Finset.sum_div]
  have hsum_inr : ∑ μ : Fin n, conj w * linearizedResolvent Y w (Sum.inr μ) (Sum.inr μ) =
      conj w * (w * (companionResolvent Y w).trace) := by
    rw [← Finset.mul_sum]; congr 1
    simp_rw [linearizedResolvent_inr_inr Y hw, ← Finset.mul_sum]; rfl
  have hsum_inl : ∑ i : Fin p, linearizedResolvent Y w (Sum.inl i) (Sum.inl i) =
      (sampleCovResolvent Y w).trace := by
    simp_rw [linearizedResolvent_inl_inl Y hw]; rfl
  have htr := mul_sub_trace_sampleCovResolvent_companionResolvent Y hw
  have hmul_conj : conj w * (w * (companionResolvent Y w).trace) =
      (((‖w‖ ^ 2 : ℝ) : ℂ)) * (sampleCovResolvent Y w).trace +
        (((p : ℝ) - (n : ℝ) : ℝ) : ℂ) * conj w := by
    have hww : conj w * w = (((‖w‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow]
    have htr' : w * (companionResolvent Y w).trace =
        w * (sampleCovResolvent Y w).trace + (((p : ℝ) - (n : ℝ) : ℝ) : ℂ) := by
      push_cast; linear_combination -htr
    rw [htr', mul_add, ← mul_assoc, hww, mul_comm (conj w)]
  have heq : ∑ μ : Fin n, conj w * linearizedResolvent Y w (Sum.inr μ) (Sum.inr μ) =
      (((‖w‖ ^ 2 : ℝ) : ℂ)) * (∑ i : Fin p, linearizedResolvent Y w (Sum.inl i) (Sum.inl i)) +
        (((p : ℝ) - (n : ℝ) : ℝ) : ℂ) * conj w := by
    rw [hsum_inr, hsum_inl, hmul_conj]
  have him := congrArg Complex.im heq
  simp only [Complex.im_sum, Complex.add_im, Complex.im_ofReal_mul, Complex.conj_im] at him
  rw [him]
  field_simp [hw]
  ring

/-- If row `i` is zeroed in `T`, then `G^{[T]} (inl i) (inl i) = -w⁻¹`, so
`(‖w‖² / w.im) * (G^{[T]} (inl i) (inl i)).im = 1`. -/
theorem im_linearizedResolvent_zeroRows_inl_of_mem {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℂ)
    {w : ℂ} (hw : w.im ≠ 0) {T : Finset (Fin p)} {i : Fin p} (hi : i ∈ T) :
    (‖w‖ ^ 2 / w.im) * (linearizedResolvent (zeroRows Y T) w (Sum.inl i) (Sum.inl i)).im = 1 := by
  have hzero : zeroRows Y T = zeroRows (zeroRows Y T) {i} := by
    ext k μ; by_cases hk : k ∈ T <;> by_cases hki : k = i <;>
      simp [zeroRows_def, hk, hki, hi]
  have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hw (by simp [h])
  rw [hzero, (linearizedResolvent_zeroRows_single_inl (zeroRows Y T) hw i).1,
    Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq]
  field_simp [hw, hw0]

/-- Sharp Ward-identity bound on the rank-one `G₂₂` trace difference
`n⁻¹ ∑ μ, (G (inr μ) (inr μ) - G^{[i]} (inr μ) (inr μ))`. -/
theorem norm_avg_trace_inr_sub_zeroRows_le_sharp {p n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin p) (Fin n) ℂ) {w : ℂ} (hw : 0 < w.im) (i : Fin p) :
    ‖((n : ℂ)⁻¹) * ∑ μ : Fin n,
        (linearizedResolvent Y w (Sum.inr μ) (Sum.inr μ) -
          linearizedResolvent (zeroRows Y {i}) w (Sum.inr μ) (Sum.inr μ))‖ ≤
      (w * linearizedResolvent Y w (Sum.inl i) (Sum.inl i)).im /
        ((n : ℝ) * w.im * ‖linearizedResolvent Y w (Sum.inl i) (Sum.inl i)‖) := by
  have hGne : linearizedResolvent Y w (Sum.inl i) (Sum.inl i) ≠ 0 :=
    linearizedResolvent_inl_ne_zero Y hw.ne' i
  have hGpos : 0 < ‖linearizedResolvent Y w (Sum.inl i) (Sum.inl i)‖ :=
    norm_pos_iff.mpr hGne
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm (μ : Fin n) :
      linearizedResolvent Y w (Sum.inr μ) (Sum.inr μ) -
        linearizedResolvent (zeroRows Y {i}) w (Sum.inr μ) (Sum.inr μ) =
      linearizedResolvent Y w (Sum.inr μ) (Sum.inl i) *
        linearizedResolvent Y w (Sum.inl i) (Sum.inr μ) /
        linearizedResolvent Y w (Sum.inl i) (Sum.inl i) :=
    linearizedResolvent_sub_zeroRows_single Y hw.ne' i (by simp)
  simp_rw [hterm, ← Finset.sum_div]
  rw [norm_mul, norm_inv, Complex.norm_natCast, norm_div]
  have hcs : ‖∑ μ : Fin n,
      linearizedResolvent Y w (Sum.inr μ) (Sum.inl i) *
        linearizedResolvent Y w (Sum.inl i) (Sum.inr μ)‖ ≤
      (w * linearizedResolvent Y w (Sum.inl i) (Sum.inl i)).im / w.im := by
    have h1 := (norm_sum_le Finset.univ fun μ : Fin n ↦
      linearizedResolvent Y w (Sum.inr μ) (Sum.inl i) *
        linearizedResolvent Y w (Sum.inl i) (Sum.inr μ))
    simp_rw [norm_mul] at h1
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun μ : Fin n ↦ ‖linearizedResolvent Y w (Sum.inr μ) (Sum.inl i)‖)
      (fun μ : Fin n ↦ ‖linearizedResolvent Y w (Sum.inl i) (Sum.inr μ)‖)
    rw [sum_norm_linearizedResolvent_inr_inl_col_sq Y hw.ne' i,
      sum_norm_linearizedResolvent_inl_inr_sq Y hw.ne' i] at hsq
    have him_nn : 0 ≤ (w * linearizedResolvent Y w (Sum.inl i) (Sum.inl i)).im / w.im := by
      rw [linearizedResolvent_inl_inl Y hw.ne']
      exact div_nonneg (im_mul_sampleCovResolvent_self_nonneg Y hw i) hw.le
    refine h1.trans (le_of_sq_le_sq ?_ him_nn)
    simpa [sq] using hsq
  calc (n : ℝ)⁻¹ * (‖∑ μ : Fin n,
          linearizedResolvent Y w (Sum.inr μ) (Sum.inl i) *
            linearizedResolvent Y w (Sum.inl i) (Sum.inr μ)‖ /
          ‖linearizedResolvent Y w (Sum.inl i) (Sum.inl i)‖)
      ≤ (n : ℝ)⁻¹ * (((w * linearizedResolvent Y w (Sum.inl i) (Sum.inl i)).im / w.im) /
          ‖linearizedResolvent Y w (Sum.inl i) (Sum.inl i)‖) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcs hGpos.le) (by positivity)
    _ = (w * linearizedResolvent Y w (Sum.inl i) (Sum.inl i)).im /
          ((n : ℝ) * w.im * ‖linearizedResolvent Y w (Sum.inl i) (Sum.inl i)‖) := by
        field_simp [hn_pos.ne', hw.ne', hGpos.ne']

/-- Unconditional deterministic bound `‖n⁻¹ ∑ μ, (G_{μμ} - G^{[i]}_{μμ})‖ ≤ ‖w‖ / (n * w.im)`. -/
theorem norm_avg_trace_inr_sub_zeroRows_le {p n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin p) (Fin n) ℂ) {w : ℂ} (hw : 0 < w.im) (i : Fin p) :
    ‖((n : ℂ)⁻¹) * ∑ μ : Fin n,
        (linearizedResolvent Y w (Sum.inr μ) (Sum.inr μ) -
          linearizedResolvent (zeroRows Y {i}) w (Sum.inr μ) (Sum.inr μ))‖ ≤
      ‖w‖ / ((n : ℝ) * w.im) := by
  have hGpos : 0 < ‖linearizedResolvent Y w (Sum.inl i) (Sum.inl i)‖ :=
    norm_pos_iff.mpr (linearizedResolvent_inl_ne_zero Y hw.ne' i)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (norm_avg_trace_inr_sub_zeroRows_le_sharp hn Y hw i).trans ?_
  have him_le : (w * linearizedResolvent Y w (Sum.inl i) (Sum.inl i)).im ≤
      ‖w‖ * ‖linearizedResolvent Y w (Sum.inl i) (Sum.inl i)‖ := by
    rw [← norm_mul]; exact Complex.im_le_norm _
  calc (w * linearizedResolvent Y w (Sum.inl i) (Sum.inl i)).im /
          ((n : ℝ) * w.im * ‖linearizedResolvent Y w (Sum.inl i) (Sum.inl i)‖)
      ≤ (‖w‖ * ‖linearizedResolvent Y w (Sum.inl i) (Sum.inl i)‖) /
          ((n : ℝ) * w.im * ‖linearizedResolvent Y w (Sum.inl i) (Sum.inl i)‖) :=
        div_le_div_of_nonneg_right him_le (by positivity)
    _ = ‖w‖ / ((n : ℝ) * w.im) := by field_simp [hn_pos.ne', hw.ne', hGpos.ne']

/-- Unified two-branch quadratic stability lemma: from `x * (d - a * x) ≤ e` and
`x * (a * x - d) ≤ e` with `e = C_e * M_err * Ψ²`, `(nη)⁻¹ ≤ Ψ`,
`Ψ² ≤ C_Ψ * (d / nη + (nη)⁻¹²)`, `1 ≤ M_err`, and `(d² < 25 * a * e ∨ a * x ≤ d / 2)`, deduces:
1. entrywise-grade bound `x ≤ 6 * √(C_e / a) * √M_err * Ψ`,
2. optimal averaged bound `x ≤ C_avg * M_err / nη`,
3. small-branch preservation `25 * a * e ≤ d² → a * x ≤ (2 / 25) * d`. -/
theorem quadratic_stability_both_bounds {a d x M_err Ψ nη C_e C_Ψ : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hx : 0 ≤ x) (hM : 1 ≤ M_err) (hnη : 0 < nη)
    (hCe : 0 < C_e) (hCΨ : 0 < C_Ψ) (hΨ_ge : nη⁻¹ ≤ Ψ)
    (hΨ_sq : Ψ ^ 2 ≤ C_Ψ * (d / nη + nη⁻¹ ^ 2))
    (hquad₁ : x * (d - a * x) ≤ C_e * M_err * Ψ ^ 2)
    (hquad₂ : x * (a * x - d) ≤ C_e * M_err * Ψ ^ 2)
    (hbranch : d ^ 2 < 25 * a * (C_e * M_err * Ψ ^ 2) ∨ a * x ≤ d / 2) :
    let K := C_e * C_Ψ
    let C_avg := max (2 * K + 2 * K / (5 * Real.sqrt (a * C_e)))
      (6 * Real.sqrt (K * (25 * a * K + 2) / a))
    x ≤ 6 * Real.sqrt (C_e / a) * Real.sqrt M_err * Ψ ∧
      x ≤ C_avg * M_err / nη ∧
      (25 * a * (C_e * M_err * Ψ ^ 2) ≤ d ^ 2 → a * x ≤ (2 / 25) * d) := by
  intro K C_avg
  set e := C_e * M_err * Ψ ^ 2
  have hΨ_pos : 0 < Ψ := lt_of_lt_of_le (inv_pos.mpr hnη) hΨ_ge
  have he_nn : 0 ≤ e := by positivity
  have hsqrt_e : Real.sqrt (e / a) = Real.sqrt (C_e / a) * Real.sqrt M_err * Ψ := by
    dsimp only [e]
    rw [show C_e * M_err * Ψ ^ 2 / a = (C_e / a) * M_err * Ψ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hΨ_pos.le]
  have he_le : e ≤ K * M_err * (d / nη + nη⁻¹ ^ 2) := by
    dsimp only [e, K]
    calc C_e * M_err * Ψ ^ 2
        ≤ C_e * M_err * (C_Ψ * (d / nη + nη⁻¹ ^ 2)) :=
          mul_le_mul_of_nonneg_left hΨ_sq (by positivity)
      _ = C_e * C_Ψ * M_err * (d / nη + nη⁻¹ ^ 2) := by ring
  by_cases hsep : 25 * a * e ≤ d ^ 2
  · have hsmall : a * x ≤ d / 2 := by
      rcases hbranch with hlt | hle
      · exact absurd hlt (not_lt.mpr hsep)
      · exact hle
    have hdich := quadratic_stability_dichotomy ha.le hd hx hquad₁ hsep
    have ⟨hx_le, hax_le⟩ : x ≤ 2 * e / d ∧ a * x ≤ (2 / 25) * d := by
      rcases hdich with h | h
      · exact h
      · linarith
    refine ⟨?_, ?_, fun _ ↦ hax_le⟩
    · have hd_ge : 5 * Real.sqrt (a * e) ≤ d :=
        le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith) hd.le
      have hsq_eq : Real.sqrt (a * e) = a * Real.sqrt (e / a) := by
        have h1 : (a * Real.sqrt (e / a)) ^ 2 = a * e := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg he_nn ha.le)]; field_simp [ha.ne']
        exact (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr h1.symm
      have h2ed : 2 * e / d ≤ 6 * Real.sqrt (e / a) := by
        by_cases he0 : e = 0
        · rw [he0, mul_zero, zero_div]; exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
        · have he_pos : 0 < e := lt_of_le_of_ne he_nn (Ne.symm he0)
          have h5pos : 0 < 5 * Real.sqrt (a * e) := by positivity
          calc 2 * e / d ≤ 2 * e / (5 * Real.sqrt (a * e)) :=
                div_le_div_of_nonneg_left (by positivity) h5pos hd_ge
            _ = (2 / 5) * Real.sqrt (e / a) := by
                rw [hsq_eq]
                have hrt : 0 < Real.sqrt (e / a) := Real.sqrt_pos.mpr (div_pos he_pos ha)
                have hsq : Real.sqrt (e / a) ^ 2 = e / a :=
                  Real.sq_sqrt (div_nonneg he_pos.le ha.le)
                rw [div_eq_iff (by positivity : 5 * (a * Real.sqrt (e / a)) ≠ 0)]
                have hmul : (2 / 5) * Real.sqrt (e / a) * (5 * (a * Real.sqrt (e / a))) =
                    2 * a * Real.sqrt (e / a) ^ 2 := by ring
                rw [hmul, hsq]; field_simp [ha.ne']
            _ ≤ 6 * Real.sqrt (e / a) := by linarith [Real.sqrt_nonneg (e / a)]
      exact hx_le.trans (h2ed.trans_eq (by rw [hsqrt_e]; ring))
    · have he_ge : C_e * nη⁻¹ ^ 2 ≤ e := by
        dsimp only [e]
        have h1 : C_e * 1 * nη⁻¹ ^ 2 ≤ C_e * M_err * Ψ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM hCe.le)
            (pow_le_pow_left₀ (by positivity) hΨ_ge 2) (by positivity) (by positivity)
        linarith
      have hd_ge : 5 * Real.sqrt (a * C_e) / nη ≤ d := by
        refine le_of_sq_le_sq ?_ hd.le
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv, ← inv_pow]
        linarith [mul_le_mul_of_nonneg_left he_ge (by positivity : (0 : ℝ) ≤ 25 * a)]
      have h5pos : 0 < 5 * Real.sqrt (a * C_e) := by positivity
      calc x ≤ 2 * e / d := hx_le
        _ ≤ 2 * (K * M_err * (d / nη + nη⁻¹ ^ 2)) / d :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he_le (by norm_num)) hd.le
        _ = 2 * K * M_err / nη + (2 * K * M_err / nη ^ 2) / d := by
            field_simp [hd.ne', hnη.ne']
        _ ≤ 2 * K * M_err / nη + (2 * K * M_err / nη ^ 2) / (5 * Real.sqrt (a * C_e) / nη) :=
            add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity)
              (div_pos h5pos hnη) hd_ge)
        _ = (2 * K + 2 * K / (5 * Real.sqrt (a * C_e))) * M_err / nη := by
            field_simp [hnη.ne', h5pos.ne']
        _ ≤ C_avg * M_err / nη :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hnη.le
  · push Not at hsep
    have hx_big := quadratic_stability_large_e ha hd.le he_nn hquad₂ hsep
    refine ⟨hx_big.trans_eq (by rw [hsqrt_e]; ring), ?_, fun h ↦ absurd h (not_le.mpr hsep)⟩
    have hd_quad : d ^ 2 ≤ (25 * a * K * M_err / nη) * d +
        25 * a * K * (M_err / nη) ^ 2 := by
      have h1 : d ^ 2 ≤ 25 * a * (K * M_err * (d / nη + nη⁻¹ ^ 2)) :=
        hsep.le.trans (mul_le_mul_of_nonneg_left he_le (by positivity))
      have hM_sq : M_err ≤ M_err ^ 2 := by nlinarith
      have h2 : M_err * nη⁻¹ ^ 2 ≤ (M_err / nη) ^ 2 := by
        rw [div_pow, div_eq_mul_inv, ← inv_pow]
        exact mul_le_mul_of_nonneg_right hM_sq (by positivity)
      calc d ^ 2 ≤ 25 * a * K * M_err * (d / nη) + 25 * a * K * (M_err * nη⁻¹ ^ 2) := by
            linarith
        _ ≤ (25 * a * K * M_err / nη) * d + 25 * a * K * (M_err / nη) ^ 2 := by
            have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 25 * a * K)
            have h4 : 25 * a * K * M_err * (d / nη) = (25 * a * K * M_err / nη) * d := by ring
            linarith
    have hd_le : d ≤ (25 * a * K + 1) * (M_err / nη) := by
      by_contra hgt; push Not at hgt
      have hM_pos : 0 < M_err / nη := by positivity
      have hlt1 : (25 * a * K + 1) * (M_err / nη) * d < d ^ 2 := by nlinarith
      have hlt2 : 25 * a * K * (M_err / nη) ^ 2 < (M_err / nη) * d := by
        have : 25 * a * K * (M_err / nη) < d := by linarith
        nlinarith
      have hsum : (25 * a * K * M_err / nη) * d + 25 * a * K * (M_err / nη) ^ 2 <
          (25 * a * K + 1) * (M_err / nη) * d := by
        have hrew : (25 * a * K * M_err / nη) * d = 25 * a * K * (M_err / nη) * d := by ring
        linarith
      linarith
    have he_avg : e ≤ K * (25 * a * K + 2) * (M_err / nη) ^ 2 := by
      have h1 : d / nη + nη⁻¹ ^ 2 ≤ (25 * a * K + 2) * M_err / nη ^ 2 := by
        have h1a : d / nη ≤ (25 * a * K + 1) * M_err / nη ^ 2 := by
          calc d / nη ≤ ((25 * a * K + 1) * (M_err / nη)) / nη :=
                div_le_div_of_nonneg_right hd_le hnη.le
            _ = (25 * a * K + 1) * M_err / nη ^ 2 := by ring
        have h1b : nη⁻¹ ^ 2 ≤ M_err / nη ^ 2 := by
          rw [inv_pow, ← one_div]; exact div_le_div_of_nonneg_right hM (sq_nonneg nη)
        calc d / nη + nη⁻¹ ^ 2
            ≤ (25 * a * K + 1) * M_err / nη ^ 2 + M_err / nη ^ 2 := add_le_add h1a h1b
          _ = (25 * a * K + 2) * M_err / nη ^ 2 := by ring
      calc e ≤ K * M_err * (d / nη + nη⁻¹ ^ 2) := he_le
        _ ≤ K * M_err * ((25 * a * K + 2) * M_err / nη ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = K * (25 * a * K + 2) * (M_err / nη) ^ 2 := by ring
    calc x ≤ 6 * Real.sqrt (e / a) := hx_big
      _ ≤ 6 * Real.sqrt (K * (25 * a * K + 2) * (M_err / nη) ^ 2 / a) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right he_avg ha.le))
            (by norm_num)
      _ = 6 * Real.sqrt (K * (25 * a * K + 2) / a) * (M_err / nη) := by
          rw [show K * (25 * a * K + 2) * (M_err / nη) ^ 2 / a =
              (K * (25 * a * K + 2) / a) * (M_err / nη) ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
      _ = (6 * Real.sqrt (K * (25 * a * K + 2) / a)) * M_err / nη := by ring
      _ ≤ C_avg * M_err / nη :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hnη.le

end DeterministicBootstrap

/-! ### Product-entry probability bounds: row fluctuations, `L^{4q}` moments, and Fubini LD -/

section ProductEntryProb

/-- Row measure `Measure.pi (ν i)` on `Fin n → ℂ` for an independent-entry matrix law `ν`. -/
def entryRowMeasure {p n : ℕ} (ν : Fin p → Fin n → Measure ℂ) (i : Fin p) :
    Measure (Fin n → ℂ) :=
  Measure.pi (ν i)

/-- Definitional expansion of `ProbabilityTheory.entryRowMeasure`. -/
theorem entryRowMeasure_def {p n : ℕ} (ν : Fin p → Fin n → Measure ℂ) (i : Fin p) :
    entryRowMeasure ν i = Measure.pi (ν i) := by rfl

/-- `entryRowMeasure ν i` is a probability measure whenever each entry law `ν i μ` is. -/
instance instIsProbabilityMeasureEntryRowMeasure {p n : ℕ} (ν : Fin p → Fin n → Measure ℂ)
    [∀ i μ, IsProbabilityMeasure (ν i μ)] (i : Fin p) :
    IsProbabilityMeasure (entryRowMeasure ν i) := by
  rw [entryRowMeasure_def]; infer_instance

/-- Centered quadratic form `Z^{(T)}_i(X)` associated to row `i ∉ T` of `zeroRows (Matrix.of X) T`
with variance scale `n⁻¹`. -/
def centeredRowQuadForm {p n : ℕ} (T : Finset (Fin p)) (w : ℂ) (i : Fin p)
    (X : Fin p → Fin n → ℂ) : ℂ :=
  (∑ μ : Fin n, ∑ ν : Fin n,
    X i μ * linearizedResolvent (zeroRows (Matrix.of X) (insert i T)) w (Sum.inr μ) (Sum.inr ν) *
      star (X i ν)) -
  ((n : ℂ)⁻¹) * ∑ μ : Fin n,
    linearizedResolvent (zeroRows (Matrix.of X) (insert i T)) w (Sum.inr μ) (Sum.inr μ)

/-- Definitional expansion of `ProbabilityTheory.centeredRowQuadForm`. -/
theorem centeredRowQuadForm_def {p n : ℕ} (T : Finset (Fin p)) (w : ℂ) (i : Fin p)
    (X : Fin p → Fin n → ℂ) :
    centeredRowQuadForm T w i X =
      (∑ μ : Fin n, ∑ ν : Fin n,
        X i μ * linearizedResolvent (zeroRows (Matrix.of X) (insert i T)) w
          (Sum.inr μ) (Sum.inr ν) * star (X i ν)) -
      ((n : ℂ)⁻¹) * ∑ μ : Fin n,
        linearizedResolvent (zeroRows (Matrix.of X) (insert i T)) w (Sum.inr μ) (Sum.inr μ) := by
  rfl

private lemma zeroRows_update_of_mem {p n : ℕ} (X : Fin p → Fin n → ℂ)
    {T : Finset (Fin p)} {i : Fin p} (hi : i ∈ T) (row : Fin n → ℂ) :
    zeroRows (Matrix.of (Function.update X i row)) T = zeroRows (Matrix.of X) T := by
  ext k μ; simp only [zeroRows_def, Matrix.of_apply]
  split_ifs with hk
  · rfl
  · have hki : k ≠ i := fun h ↦ hk (h ▸ hi)
    exact congrFun (Function.update_of_ne hki row X) μ

/-- Exact row-fluctuation identity: for every `T : Finset (Fin p)`, `i ∉ T`, and `X`,
`bbpRFlct (entryRowMeasure ν) i (fun Y ↦ (G^{[T]} (inl i) (inl i))⁻¹) X`
equals `-centeredRowQuadForm T w i X`. -/
theorem rowFluct_inv_diag_eq_neg_centeredRowQuadForm {p n : ℕ}
    (ν : Fin p → Fin n → Measure ℂ) [∀ i μ, IsProbabilityMeasure (ν i μ)]
    (hmean : ∀ i μ, ∫ z, z ∂(ν i μ) = 0)
    (hvar : ∀ i μ, ∫ z, ‖z‖ ^ 2 ∂(ν i μ) = (n : ℝ)⁻¹)
    (hmom2 : ∀ i μ, Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (ν i μ))
    {w : ℂ} (hw : w.im ≠ 0) (T : Finset (Fin p)) {i : Fin p} (hi : i ∉ T)
    (X : Fin p → Fin n → ℂ) :
    bbpRFlct (entryRowMeasure ν) i
        (fun Y ↦ (linearizedResolvent (zeroRows (Matrix.of Y) T) w (Sum.inl i) (Sum.inl i))⁻¹)
        X = -centeredRowQuadForm T w i X := by
  have hi_ins : i ∈ insert i T := Finset.mem_insert_self i T
  set B : Fin n → Fin n → ℂ := fun μ ν' ↦
    linearizedResolvent (zeroRows (Matrix.of X) (insert i T)) w (Sum.inr μ) (Sum.inr ν')
  have hinv_upd (row : Fin n → ℂ) :
      (linearizedResolvent (zeroRows (Matrix.of (Function.update X i row)) T) w
        (Sum.inl i) (Sum.inl i))⁻¹ =
      -w - ∑ μ : Fin n, ∑ ν' : Fin n, row μ * B μ ν' * star (row ν') := by
    rw [inv_linearizedResolvent_inl_self _ hw i, zeroRows_singleton_zeroRows,
      zeroRows_update_of_mem X hi_ins row]
    congr 1; refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν' _ ↦ ?_
    simp [zeroRows_def, hi, B]
  have hinv_X :
      (linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl i) (Sum.inl i))⁻¹ =
      -w - ∑ μ : Fin n, ∑ ν' : Fin n, X i μ * B μ ν' * star (X i ν') := by
    simpa [Function.update_eq_self] using hinv_upd (X i)
  have hcoord_mem2 (μ : Fin n) :
      MemLp (fun row : Fin n → ℂ ↦ row μ) (2 : ℕ) (Measure.pi (ν i)) := by
    have hmp := MeasureTheory.measurePreserving_eval (ν i) μ
    have hint2 : Integrable (fun row : Fin n → ℂ ↦ ‖row μ‖ ^ 2) (Measure.pi (ν i)) :=
      hmp.integrable_comp_of_integrable (hmom2 i μ)
    have haesm : AEStronglyMeasurable (fun row : Fin n → ℂ ↦ row μ) (Measure.pi (ν i)) :=
      (continuous_apply μ : Continuous fun row : Fin n → ℂ ↦ row μ).aestronglyMeasurable
    have hiff := integrable_norm_rpow_iff haesm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at hiff
    exact hiff.mp hint2
  have hterm_int (μ ν' : Fin n) :
      Integrable (fun row : Fin n → ℂ ↦ row μ * B μ ν' * star (row ν')) (Measure.pi (ν i)) := by
    have haesm : AEStronglyMeasurable
        (fun row : Fin n → ℂ ↦ row μ * B μ ν' * star (row ν')) (Measure.pi (ν i)) := by
      exact (((continuous_apply μ : Continuous fun row : Fin n → ℂ ↦ row μ).mul
        continuous_const).mul
        (Complex.conjCLE.continuous.comp
          (continuous_apply ν' : Continuous fun row : Fin n → ℂ ↦ row ν'))).aestronglyMeasurable
    have hdom : Integrable (fun row : Fin n → ℂ ↦
        ‖B μ ν'‖ * (‖row μ‖ ^ 2 + ‖row ν'‖ ^ 2)) (Measure.pi (ν i)) :=
      (((hcoord_mem2 μ).integrable_norm_pow'.add
        (hcoord_mem2 ν').integrable_norm_pow').const_mul _)
    refine hdom.mono' haesm (ae_of_all _ fun row ↦ ?_)
    rw [norm_mul, norm_mul, norm_star]
    have h2 : ‖row μ‖ * ‖row ν'‖ ≤ ‖row μ‖ ^ 2 + ‖row ν'‖ ^ 2 := by
      nlinarith [sq_nonneg (‖row μ‖ - ‖row ν'‖)]
    calc ‖row μ‖ * ‖B μ ν'‖ * ‖row ν'‖ = ‖B μ ν'‖ * (‖row μ‖ * ‖row ν'‖) := by ring
      _ ≤ ‖B μ ν'‖ * (‖row μ‖ ^ 2 + ‖row ν'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have hterm_val (μ ν' : Fin n) :
      ∫ row : Fin n → ℂ, row μ * B μ ν' * star (row ν') ∂(Measure.pi (ν i)) =
        if μ = ν' then ((n : ℂ)⁻¹) * B μ μ else 0 := by
    by_cases hμν : μ = ν'
    · subst hμν
      simp only [↓reduceIte]
      have hrew (row : Fin n → ℂ) : row μ * B μ μ * star (row μ) =
          B μ μ * (((‖row μ‖ ^ 2 : ℝ) : ℂ)) := by
        rw [mul_right_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, mul_comm]
      simp_rw [hrew, integral_const_mul, integral_complex_ofReal]
      have hmp := MeasureTheory.measurePreserving_eval (ν i) μ
      have heval : ∫ row : Fin n → ℂ, ‖row μ‖ ^ 2 ∂(Measure.pi (ν i)) =
          ∫ z : ℂ, ‖z‖ ^ 2 ∂(ν i μ) := by
        have h := integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact (continuous_norm.pow 2).aestronglyMeasurable)
        rw [hmp.map_eq] at h; exact h.symm
      rw [heval, hvar i μ]; push_cast; ring
    · simp only [hμν, ↓reduceIte]
      have hmp := TauCeti.measurePreserving_update_prod_pi (α := fun _ : Fin n ↦ ℂ) (ν i) μ
      have hprod_int := hmp.integrable_comp_of_integrable (hterm_int μ ν')
      have hmap := integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact (hterm_int μ ν').aestronglyMeasurable)
      rw [hmp.map_eq] at hmap
      have hprod_int' : Integrable (fun q : (Fin n → ℂ) × ℂ ↦
          Function.update q.1 μ q.2 μ * B μ ν' * star (Function.update q.1 μ q.2 ν'))
          ((Measure.pi (ν i)).prod (ν i μ)) := hprod_int
      rw [hmap, integral_prod _ hprod_int']
      have hzero (row : Fin n → ℂ) :
          ∫ z : ℂ, (Function.update row μ z μ) * B μ ν' * star (Function.update row μ z ν')
            ∂(ν i μ) = 0 := by
        have hrew (z : ℂ) :
            Function.update row μ z μ * B μ ν' * star (Function.update row μ z ν') =
              z * (B μ ν' * star (row ν')) := by
          rw [Function.update_self, Function.update_of_ne (Ne.symm hμν)]; ring
        simp_rw [hrew, integral_mul_const, hmean i μ, zero_mul]
      simpa [Function.comp_apply] using
        (integral_congr_ae (ae_of_all _ hzero)).trans (by simp)
  have havg : rowAvg (entryRowMeasure ν) i
      (fun Y ↦ (linearizedResolvent (zeroRows (Matrix.of Y) T) w (Sum.inl i) (Sum.inl i))⁻¹) X =
      -w - ((n : ℂ)⁻¹) * ∑ μ : Fin n, B μ μ := by
    rw [rowAvg_def, entryRowMeasure_def]
    simp_rw [hinv_upd]
    rw [integral_sub (integrable_const (-w))
      (integrable_finsetSum _ fun μ _ ↦ integrable_finsetSum _ fun ν' _ ↦ hterm_int μ ν'),
      integral_const, probReal_univ, one_smul]
    congr 1
    rw [integral_finsetSum _ fun μ _ ↦ integrable_finsetSum _ fun ν' _ ↦ hterm_int μ ν']
    simp_rw [integral_finsetSum _ fun ν' _ ↦ hterm_int _ ν', hterm_val, Finset.sum_ite_eq]
    simp [Finset.mul_sum]
  rw [bbpRFlct_def, hinv_X, havg, centeredRowQuadForm_def]
  dsimp only [B]; ring

private lemma add_pow_le_two_pow_mul' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ m ≤ (2 * max a b) ^ m := pow_le_pow_left₀ (add_nonneg ha hb) hmax m
  rw [mul_pow] at h1
  have h2 : (max a b) ^ m ≤ a ^ m + b ^ m := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg ha m]
    · rw [max_eq_left h]; linarith [pow_nonneg hb m]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- Polynomial `L^{4q}` moment bound for the inverse diagonal resolvent entry
`(linearizedResolvent (zeroRows (Matrix.of X) T) w (inl i) (inl i))⁻¹`
on the product-entry probability measure `Measure.pi (entryRowMeasure ν)`. -/
theorem memLp_and_integral_inv_diag_pow_le {p n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (ν : Fin p → Fin n → Measure ℂ) [∀ i μ, IsProbabilityMeasure (ν i μ)]
    {M : ℝ} (hM : 1 ≤ M)
    (hmom : ∀ i μ, Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ (8 * q)) (ν i μ) ∧
      ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ (8 * q) ∂(ν i μ) ≤ M)
    {w : ℂ} (hw : 0 < w.im) (T : Finset (Fin p)) (i : Fin p) :
    let P := Measure.pi (entryRowMeasure ν)
    let Bmom := 2 * (‖w‖ + (‖w‖ / w.im) * M)
    MemLp (fun X : Fin p → Fin n → ℂ ↦
      (linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl i) (Sum.inl i))⁻¹)
      ((4 * q : ℕ) : ℝ≥0∞) P ∧
    ∫ X : Fin p → Fin n → ℂ,
      ‖(linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl i) (Sum.inl i))⁻¹‖ ^ (4 * q)
      ∂P ≤ Bmom ^ (4 * q) := by
  intro P Bmom
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcont : Continuous (fun X : Fin p → Fin n → ℂ ↦
      (linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl i) (Sum.inl i))⁻¹) :=
    (continuous_linearizedResolvent_entry hw.ne' T (Sum.inl i) (Sum.inl i)).inv₀
      (fun X ↦ linearizedResolvent_inl_ne_zero _ hw.ne' i)
  have hrow_sq_le (X : Fin p → Fin n → ℂ) :
      ∑ μ : Fin n, ‖zeroRows (Matrix.of X) T i μ‖ ^ 2 ≤ ∑ μ : Fin n, ‖X i μ‖ ^ 2 :=
    Finset.sum_le_sum fun μ _ ↦ by simp only [zeroRows_def, Matrix.of_apply]; split_ifs <;> simp
  have hpt (X : Fin p → Fin n → ℂ) :
      ‖(linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl i) (Sum.inl i))⁻¹‖ ^ (4 * q) ≤
        (2 : ℝ) ^ (4 * q) * (‖w‖ ^ (4 * q) +
          (‖w‖ / w.im) ^ (4 * q) * (n : ℝ)⁻¹ * ∑ μ : Fin n, (Real.sqrt n * ‖X i μ‖) ^ (8 * q)) := by
    have h1 := (norm_inv_linearizedResolvent_inl_le (zeroRows (Matrix.of X) T) hw i).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hrow_sq_le X) (by positivity)))
    have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 (4 * q)).trans
      (add_pow_le_two_pow_mul' (norm_nonneg w) (by positivity) (4 * q))
    have hsum_eq : ∑ μ : Fin n, ‖X i μ‖ ^ 2 =
        ∑ μ : Fin n, (n : ℝ)⁻¹ * (Real.sqrt n * ‖X i μ‖) ^ 2 := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt hn_pos.le, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    have hjensen : (∑ μ : Fin n, ‖X i μ‖ ^ 2) ^ (4 * q) ≤
        (n : ℝ)⁻¹ * ∑ μ : Fin n, (Real.sqrt n * ‖X i μ‖) ^ (8 * q) := by
      rw [hsum_eq]
      have hconv := (convexOn_pow (4 * q)).map_sum_le (t := (Finset.univ : Finset (Fin n)))
        (w := fun _ ↦ (n : ℝ)⁻¹) (p := fun μ ↦ (Real.sqrt n * ‖X i μ‖) ^ 2)
        (fun _ _ ↦ by positivity)
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ hn_pos.ne'])
        (fun _ _ ↦ Set.mem_Ici.mpr (sq_nonneg _))
      simp only [smul_eq_mul, ← Finset.mul_sum, ← pow_mul,
        show 2 * (4 * q) = 8 * q by ring] at hconv
      rw [← Finset.mul_sum]; exact hconv
    refine h2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hjensen (by positivity)
  have hcoord_int (μ : Fin n) :
      Integrable (fun X : Fin p → Fin n → ℂ ↦ (Real.sqrt n * ‖X i μ‖) ^ (8 * q)) P ∧
      ∫ X : Fin p → Fin n → ℂ, (Real.sqrt n * ‖X i μ‖) ^ (8 * q) ∂P ≤ M := by
    have hmp1 := MeasureTheory.measurePreserving_eval (entryRowMeasure ν) i
    have hmp2 := MeasureTheory.measurePreserving_eval (ν i) μ
    have hmp := hmp2.comp hmp1
    have heq (z : ℂ) : (Real.sqrt n * ‖z‖) ^ (8 * q) =
        ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ (8 * q) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hint_z : Integrable (fun z : ℂ ↦ (Real.sqrt n * ‖z‖) ^ (8 * q)) (ν i μ) := by
      simpa only [heq] using (hmom i μ).1
    refine ⟨hmp.integrable_comp_of_integrable hint_z, ?_⟩
    have h := integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hint_z.aestronglyMeasurable)
    rw [hmp.map_eq] at h
    have hrew : ∫ X : Fin p → Fin n → ℂ, (Real.sqrt n * ‖X i μ‖) ^ (8 * q) ∂P =
        ∫ z : ℂ, (Real.sqrt n * ‖z‖) ^ (8 * q) ∂(ν i μ) := by
      simpa [Function.comp_apply, Function.eval] using h.symm
    rw [hrew]; simpa only [heq] using (hmom i μ).2
  have hdom_int : Integrable (fun X : Fin p → Fin n → ℂ ↦
      (2 : ℝ) ^ (4 * q) * (‖w‖ ^ (4 * q) +
        (‖w‖ / w.im) ^ (4 * q) * (n : ℝ)⁻¹ * ∑ μ : Fin n, (Real.sqrt n * ‖X i μ‖) ^ (8 * q))) P :=
    ((integrable_const _).add
      ((integrable_finsetSum _ fun μ _ ↦ (hcoord_int μ).1).const_mul _)).const_mul _
  have hint4q : Integrable (fun X : Fin p → Fin n → ℂ ↦
      ‖(linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl i) (Sum.inl i))⁻¹‖ ^ (4 * q)) P :=
    hdom_int.mono' (hcont.aestronglyMeasurable.norm.pow _) (ae_of_all _ fun X ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hpt X)
  have hmem : MemLp (fun X : Fin p → Fin n → ℂ ↦
      (linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl i) (Sum.inl i))⁻¹)
      ((4 * q : ℕ) : ℝ≥0∞) P := by
    have hm0 : ((4 * q : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hiff := integrable_norm_rpow_iff (hcont.aestronglyMeasurable (μ := P)) hm0
      (ENNReal.natCast_ne_top (4 * q))
    rw [ENNReal.toReal_natCast] at hiff
    exact hiff.mp (by simpa only [Real.rpow_natCast] using hint4q)
  refine ⟨hmem, ?_⟩
  have hM_le : M ≤ M ^ (4 * q) := by
    have h1 : M ^ 1 ≤ M ^ (4 * q) := pow_le_pow_right₀ hM (by omega)
    simpa using h1
  calc ∫ X, ‖(linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl i) (Sum.inl i))⁻¹‖ ^ (4 * q)
          ∂P
      ≤ ∫ X, (2 : ℝ) ^ (4 * q) * (‖w‖ ^ (4 * q) +
          (‖w‖ / w.im) ^ (4 * q) * (n : ℝ)⁻¹ * ∑ μ : Fin n, (Real.sqrt n * ‖X i μ‖) ^ (8 * q))
          ∂P := integral_mono hint4q hdom_int hpt
    _ = (2 : ℝ) ^ (4 * q) * (‖w‖ ^ (4 * q) +
          (‖w‖ / w.im) ^ (4 * q) * (n : ℝ)⁻¹ *
            ∑ μ : Fin n, ∫ X, (Real.sqrt n * ‖X i μ‖) ^ (8 * q) ∂P) := by
        rw [integral_const_mul, integral_add (integrable_const _)
          ((integrable_finsetSum _ fun μ _ ↦ (hcoord_int μ).1).const_mul _),
          integral_const (μ := P), probReal_univ, one_smul, integral_const_mul,
          integral_finsetSum _ fun μ _ ↦ (hcoord_int μ).1]
    _ ≤ (2 : ℝ) ^ (4 * q) * (‖w‖ ^ (4 * q) +
          (‖w‖ / w.im) ^ (4 * q) * (n : ℝ)⁻¹ * ∑ _μ : Fin n, M) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun μ _ ↦ (hcoord_int μ).2) (by positivity))) (by positivity)
    _ = (2 : ℝ) ^ (4 * q) * (‖w‖ ^ (4 * q) + (‖w‖ / w.im) ^ (4 * q) * M) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_assoc ((‖w‖ / w.im) ^ (4 * q)), ← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hn_pos.ne',
          one_mul]
    _ ≤ (2 : ℝ) ^ (4 * q) * (‖w‖ ^ (4 * q) + ((‖w‖ / w.im) * M) ^ (4 * q)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM_le (by positivity))) (by positivity)
    _ ≤ (2 : ℝ) ^ (4 * q) * (‖w‖ + (‖w‖ / w.im) * M) ^ (4 * q) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have ha : 0 ≤ ‖w‖ := norm_nonneg w
        have hb : 0 ≤ (‖w‖ / w.im) * M := by positivity
        have h1 : ‖w‖ ^ (4 * q) ≤ (‖w‖ + (‖w‖ / w.im) * M) ^ (4 * q) :=
          pow_le_pow_left₀ ha (le_add_of_nonneg_right hb) _
        -- Use binomial expansion: `a^m + b^m ≤ (a + b)^m` for `a, b ≥ 0, m ≥ 1`.
        have hbin (a b : ℝ) (ha' : 0 ≤ a) (hb' : 0 ≤ b) :
            ∀ k : ℕ, 1 ≤ k → a ^ k + b ^ k ≤ (a + b) ^ k := by
          intro k hk; induction k with
          | zero => omega
          | succ m ih =>
            by_cases hm0 : m = 0
            · subst hm0; simp
            · have hm1 : 1 ≤ m := by omega
              have ihm := ih hm1
              rw [pow_succ, pow_succ, pow_succ]
              nlinarith [pow_nonneg ha' m, pow_nonneg hb' m]
        exact hbin _ _ ha hb (4 * q) (by omega)
    _ = Bmom ^ (4 * q) := by dsimp only [Bmom]; rw [mul_pow]

private lemma measureReal_le_of_update_section {p n : ℕ}
    (ν : Fin p → Fin n → Measure ℂ) [∀ i μ, IsProbabilityMeasure (ν i μ)]
    (i : Fin p) {E : Set (Fin p → Fin n → ℂ)} (hE : MeasurableSet E) {B : ℝ}
    (hcond : ∀ X : Fin p → Fin n → ℂ,
      (entryRowMeasure ν i).real {row : Fin n → ℂ | Function.update X i row ∈ E} ≤ B) :
    (Measure.pi (entryRowMeasure ν)).real E ≤ B := by
  let P := Measure.pi (entryRowMeasure ν)
  have hmp : MeasurePreserving (fun q : (Fin p → Fin n → ℂ) × (Fin n → ℂ) ↦
      Function.update q.1 i q.2) (P.prod (entryRowMeasure ν i)) P :=
    TauCeti.measurePreserving_update_prod_pi (α := fun _ : Fin p ↦ Fin n → ℂ)
      (entryRowMeasure ν) i
  have hind_int : Integrable (E.indicator (1 : (Fin p → Fin n → ℂ) → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hE
  have hprod_int : Integrable (fun q : (Fin p → Fin n → ℂ) × (Fin n → ℂ) ↦
      E.indicator (1 : (Fin p → Fin n → ℂ) → ℝ) (Function.update q.1 i q.2))
      (P.prod (entryRowMeasure ν i)) :=
    hmp.integrable_comp_of_integrable hind_int
  have hsec_eq (X : Fin p → Fin n → ℂ) :
      ∫ row : Fin n → ℂ, E.indicator (1 : (Fin p → Fin n → ℂ) → ℝ) (Function.update X i row)
        ∂(entryRowMeasure ν i) =
      (entryRowMeasure ν i).real {row : Fin n → ℂ | Function.update X i row ∈ E} := by
    have hupd_meas : Measurable (fun row : Fin n → ℂ ↦ Function.update X i row) := by
      refine Measurable.of_eval fun k ↦ ?_
      by_cases hki : k = i
      · subst hki; simp only [Function.update_self]; exact measurable_id
      · simp only [Function.update_of_ne hki]; exact measurable_const
    have hsec_meas : MeasurableSet {row : Fin n → ℂ | Function.update X i row ∈ E} :=
      hE.preimage hupd_meas
    rw [← integral_indicator_one hsec_meas]
    refine integral_congr_ae (ae_of_all _ fun row ↦ ?_)
    by_cases h : Function.update X i row ∈ E <;> simp [h]
  have hP_eq : P.real E = ∫ X : Fin p → Fin n → ℂ,
      (entryRowMeasure ν i).real {row : Fin n → ℂ | Function.update X i row ∈ E} ∂P := by
    rw [← integral_indicator_one hE]
    have hmap := integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hind_int.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    rw [hmap, integral_prod _ hprod_int]
    exact integral_congr_ae (ae_of_all _ hsec_eq)
  have hsec_int : Integrable (fun X : Fin p → Fin n → ℂ ↦
      (entryRowMeasure ν i).real {row : Fin n → ℂ | Function.update X i row ∈ E}) P :=
    hprod_int.integral_prod_left.congr (ae_of_all _ hsec_eq)
  calc P.real E = ∫ X, (entryRowMeasure ν i).real {row | Function.update X i row ∈ E} ∂P := hP_eq
    _ ≤ ∫ _X, B ∂P := integral_mono hsec_int (integrable_const _) hcond
    _ = B := by rw [integral_const (μ := P), probReal_univ, one_smul]

/-- Fubini-conditioned high-moment large deviation bound for the centered row quadratic form
`centeredRowQuadForm T w i`: if `V_i^{(T)}(X) := n⁻² ∑ μ, ∑ ν, ‖G^{[T ∪ {i}]}_{μν}‖² ≤ V₀`,
then `P.real {X | V_i^{(T)}(X) ≤ V₀ ∧ t < ‖centeredRowQuadForm T w i X‖}` decays as
`C(q, M) * V₀ ^ q / t ^ (2 * q)`. -/
theorem measureReal_centeredRowQuadForm_gt_of_var_le {p n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (ν : Fin p → Fin n → Measure ℂ) [∀ i μ, IsProbabilityMeasure (ν i μ)]
    {M : ℝ} (hM : 1 ≤ M)
    (hmean : ∀ i μ, ∫ z, z ∂(ν i μ) = 0)
    (hvar : ∀ i μ, ∫ z, ‖z‖ ^ 2 ∂(ν i μ) = (n : ℝ)⁻¹)
    (hmom : ∀ i μ, ∀ r : ℕ, 1 ≤ r → r ≤ 4 * q →
      Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ) ∧
      ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ) ≤ M)
    {w : ℂ} (hw : 0 < w.im) (T : Finset (Fin p)) (i : Fin p) {V₀ t : ℝ}
    (hV₀ : 0 ≤ V₀) (ht : 0 < t) :
    let P := Measure.pi (entryRowMeasure ν)
    let Cq := (2 : ℝ) ^ (2 * q) *
      ((q : ℝ) ^ (2 * q) * ((2 : ℝ) ^ (2 * q) * (M + 2)) ^ q +
        (4 : ℝ) ^ (2 * q) * ((q : ℝ) ^ (2 * q) * M ^ q) ^ 2)
    P.real {X : Fin p → Fin n → ℂ |
      ((n : ℝ) ^ 2)⁻¹ * (∑ μ : Fin n, ∑ ν' : Fin n,
        ‖linearizedResolvent (zeroRows (Matrix.of X) (insert i T)) w
          (Sum.inr μ) (Sum.inr ν')‖ ^ 2) ≤ V₀ ∧
      t < ‖centeredRowQuadForm T w i X‖} ≤
      Cq * V₀ ^ q / t ^ (2 * q) := by
  intro P Cq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let E_var : Set (Fin p → Fin n → ℂ) := {X |
    ((n : ℝ) ^ 2)⁻¹ * (∑ μ : Fin n, ∑ ν' : Fin n,
      ‖linearizedResolvent (zeroRows (Matrix.of X) (insert i T)) w
        (Sum.inr μ) (Sum.inr ν')‖ ^ 2) ≤ V₀}
  let E_bad : Set (Fin p → Fin n → ℂ) := {X | X ∈ E_var ∧ t < ‖centeredRowQuadForm T w i X‖}
  have hcont_V : Continuous (fun X : Fin p → Fin n → ℂ ↦
      ((n : ℝ) ^ 2)⁻¹ * (∑ μ : Fin n, ∑ ν' : Fin n,
        ‖linearizedResolvent (zeroRows (Matrix.of X) (insert i T)) w
          (Sum.inr μ) (Sum.inr ν')‖ ^ 2)) := by
    refine continuous_const.mul (continuous_sum_finset _ fun μ _ ↦
      continuous_sum_finset _ fun ν' _ ↦ ?_)
    exact (continuous_linearizedResolvent_entry hw.ne' (insert i T)
      (Sum.inr μ) (Sum.inr ν')).norm.pow 2
  have hcont_Z : Continuous (fun X : Fin p → Fin n → ℂ ↦ centeredRowQuadForm T w i X) := by
    simp_rw [centeredRowQuadForm_def]
    refine (continuous_sum_finset _ fun μ _ ↦ continuous_sum_finset _ fun ν' _ ↦ ?_).sub
      (continuous_const.mul (continuous_sum_finset _ fun μ _ ↦
        continuous_linearizedResolvent_entry hw.ne' (insert i T) (Sum.inr μ) (Sum.inr μ)))
    have hcoord (μ' : Fin n) : Continuous (fun X : Fin p → Fin n → ℂ ↦ X i μ') :=
      (continuous_apply μ').comp (continuous_apply i)
    exact ((hcoord μ).mul (continuous_linearizedResolvent_entry hw.ne' (insert i T)
      (Sum.inr μ) (Sum.inr ν'))).mul (Complex.conjCLE.continuous.comp (hcoord ν'))
  have hE_var_meas : MeasurableSet E_var := isClosed_le hcont_V continuous_const |>.measurableSet
  have hE_bad_meas : MeasurableSet E_bad :=
    hE_var_meas.inter (isOpen_lt continuous_const hcont_Z.norm).measurableSet
  have hE_var_indep (X : Fin p → Fin n → ℂ) (row : Fin n → ℂ) :
      Function.update X i row ∈ E_var ↔ X ∈ E_var := by
    simp only [E_var, Set.mem_ofPred_eq, zeroRows_update_of_mem X (Finset.mem_insert_self i T) row]
  have hcond (X : Fin p → Fin n → ℂ) :
      (entryRowMeasure ν i).real {row : Fin n → ℂ | Function.update X i row ∈ E_bad} ≤
        Cq * V₀ ^ q / t ^ (2 * q) := by
    by_cases hX : X ∈ E_var
    · let ξ : Fin n → (Fin n → ℂ) → ℂ := fun μ row ↦ ((Real.sqrt n : ℝ) : ℂ) * row μ
      let B : Fin n → Fin n → ℂ := fun ν' μ ↦
        ((n : ℂ)⁻¹) * linearizedResolvent (zeroRows (Matrix.of X) (insert i T)) w
          (Sum.inr μ) (Sum.inr ν')
      have hZ_eq (row : Fin n → ℂ) :
          centeredRowQuadForm T w i (Function.update X i row) =
            (∑ ν' : Fin n, ∑ μ : Fin n, B ν' μ * star (ξ ν' row) * ξ μ row) -
            (1 : ℂ) * ∑ μ : Fin n, B μ μ := by
        rw [centeredRowQuadForm_def, zeroRows_update_of_mem X (Finset.mem_insert_self i T) row]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν' _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
          have hupd_μ : Function.update X i row i μ = row μ := by simp
          have hupd_ν : Function.update X i row i ν' = row ν' := by simp
          rw [hupd_μ, hupd_ν]
          dsimp only [B, ξ]
          have hsq : ((Real.sqrt n : ℝ) : ℂ) * ((Real.sqrt n : ℝ) : ℂ) = (n : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hn_pos.le, Complex.ofReal_natCast]
          have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [star_mul, Complex.star_def, Complex.conj_ofReal]
          calc row μ * linearizedResolvent (zeroRows (Matrix.of X) (insert i T)) w
                  (Sum.inr μ) (Sum.inr ν') * (starRingEnd ℂ) (row ν')
              = ((n : ℂ)⁻¹ * (n : ℂ)) * (row μ *
                  linearizedResolvent (zeroRows (Matrix.of X) (insert i T)) w
                    (Sum.inr μ) (Sum.inr ν') * (starRingEnd ℂ) (row ν')) := by
                rw [inv_mul_cancel₀ hnC, one_mul]
            _ = _ := by rw [← hsq]; ring
        · rw [one_mul, Finset.mul_sum]
      have hind_ξ : iIndepFun ξ (entryRowMeasure ν i) := by
        rw [entryRowMeasure_def]
        exact iIndepFun_pi (μ := ν i)
          (X := fun _ (z : ℂ) ↦ ((Real.sqrt n : ℝ) : ℂ) * z)
          (fun _ ↦ (continuous_const.mul continuous_id).measurable.aemeasurable)
      have hmem_ξ (μ : Fin n) : MemLp (ξ μ) ((4 * q : ℕ) : ℝ≥0∞) (entryRowMeasure ν i) := by
        rw [entryRowMeasure_def]
        have hmp := MeasureTheory.measurePreserving_eval (ν i) μ
        have hint : Integrable (fun row : Fin n → ℂ ↦ ‖ξ μ row‖ ^ (4 * q)) (Measure.pi (ν i)) :=
          hmp.integrable_comp_of_integrable (hmom i μ (4 * q) (by omega) le_rfl).1
        have haesm : AEStronglyMeasurable (ξ μ) (Measure.pi (ν i)) :=
          (continuous_const.mul
            (continuous_apply μ : Continuous fun row : Fin n → ℂ ↦ row μ)).aestronglyMeasurable
        have hm0 : ((4 * q : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hiff := integrable_norm_rpow_iff haesm hm0 (ENNReal.natCast_ne_top (4 * q))
        rw [ENNReal.toReal_natCast] at hiff
        exact hiff.mp (by simpa only [Real.rpow_natCast] using hint)
      have hmean_ξ (μ : Fin n) : ∫ row, ξ μ row ∂(entryRowMeasure ν i) = 0 := by
        rw [entryRowMeasure_def]
        have hmp := MeasureTheory.measurePreserving_eval (ν i) μ
        have h := integral_map (f := fun z : ℂ ↦ ((Real.sqrt n : ℝ) : ℂ) * z)
          hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact (continuous_const.mul continuous_id).aestronglyMeasurable)
        rw [hmp.map_eq] at h
        have hrew : ∫ row, ξ μ row ∂(Measure.pi (ν i)) =
            ∫ z : ℂ, ((Real.sqrt n : ℝ) : ℂ) * z ∂(ν i μ) := by
          simpa [ξ, Function.eval] using h.symm
        rw [hrew, integral_const_mul, hmean i μ, mul_zero]
      have hvar_ξ (μ : Fin n) : ∫ row, ‖ξ μ row‖ ^ 2 ∂(entryRowMeasure ν i) = 1 := by
        rw [entryRowMeasure_def]
        have hmp := MeasureTheory.measurePreserving_eval (ν i) μ
        have h := integral_map (f := fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ 2)
          hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]
              exact ((continuous_const.mul continuous_id).norm.pow 2).aestronglyMeasurable)
        rw [hmp.map_eq] at h
        have hrew : ∫ row, ‖ξ μ row‖ ^ 2 ∂(Measure.pi (ν i)) =
            ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ 2 ∂(ν i μ) := by
          simpa [ξ, Function.eval] using h.symm
        rw [hrew]
        have heq (z : ℂ) : ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ 2 = (n : ℝ) * ‖z‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt hn_pos.le]
        simp_rw [heq, integral_const_mul, hvar i μ, mul_inv_cancel₀ hn_pos.ne']
      have hmom_ξ (μ : Fin n) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 4 * q) :
          ∫ row, ‖ξ μ row‖ ^ r ∂(entryRowMeasure ν i) ≤ M := by
        rw [entryRowMeasure_def]
        have hmp := MeasureTheory.measurePreserving_eval (ν i) μ
        have h := integral_map (f := fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r)
          hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]
              exact ((continuous_const.mul continuous_id).norm.pow r).aestronglyMeasurable)
        rw [hmp.map_eq] at h
        have hrew : ∫ row, ‖ξ μ row‖ ^ r ∂(Measure.pi (ν i)) =
            ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ) := by
          simpa [ξ, Function.eval] using h.symm
        rw [hrew]; exact (hmom i μ r hr1 hr2).2
      have hquad_mom := integral_norm_centeredQuadForm_pow_two_mul_le hq zero_le_one hM
        hind_ξ hmem_ξ hmean_ξ hvar_ξ hmom_ξ B
      have hB_sq : ∑ ν' : Fin n, ∑ μ : Fin n, ‖B ν' μ‖ ^ 2 ≤ V₀ := by
        have hrew : ∑ ν' : Fin n, ∑ μ : Fin n, ‖B ν' μ‖ ^ 2 =
            ((n : ℝ) ^ 2)⁻¹ * ∑ μ : Fin n, ∑ ν' : Fin n,
              ‖linearizedResolvent (zeroRows (Matrix.of X) (insert i T)) w
                (Sum.inr μ) (Sum.inr ν')‖ ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν' _ ↦ ?_
          dsimp only [B]
          rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
        rw [hrew]; exact hX
      have hZ_int2q : Integrable (fun row : Fin n → ℂ ↦
          ‖centeredRowQuadForm T w i (Function.update X i row)‖ ^ (2 * q))
          (entryRowMeasure ν i) := by
        have hmem_term (ν' μ : Fin n) :
            MemLp (fun row : Fin n → ℂ ↦ B ν' μ * star (ξ ν' row) * ξ μ row)
              ((2 * q : ℕ) : ℝ≥0∞) (entryRowMeasure ν i) := by
          have haesm : AEStronglyMeasurable
              (fun row : Fin n → ℂ ↦ B ν' μ * star (ξ ν' row) * ξ μ row)
              (entryRowMeasure ν i) := by
            refine ((continuous_const.mul (Complex.conjCLE.continuous.comp
              (continuous_const.mul
                (continuous_apply ν' : Continuous fun row : Fin n → ℂ ↦ row ν')))).mul
              (continuous_const.mul
                (continuous_apply μ : Continuous fun row : Fin n → ℂ ↦ row μ))).aestronglyMeasurable
          have hm0 : ((2 * q : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hiff := integrable_norm_rpow_iff haesm hm0 (ENNReal.natCast_ne_top (2 * q))
          rw [ENNReal.toReal_natCast] at hiff
          refine hiff.mp ?_
          simp only [Real.rpow_natCast]
          refine (((hmem_ξ ν').integrable_norm_pow'.add
            (hmem_ξ μ).integrable_norm_pow').const_mul (‖B ν' μ‖ ^ (2 * q))).mono'
            (haesm.norm.pow _) (ae_of_all _ fun row ↦ ?_)
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), norm_mul, norm_mul, norm_star,
            mul_pow, mul_pow, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
          have h4 (x : ℝ) : (x ^ (2 * q)) ^ 2 = x ^ (4 * q) := by
            rw [← pow_mul, show 2 * q * 2 = 4 * q by ring]
          have h2 : ‖ξ ν' row‖ ^ (2 * q) * ‖ξ μ row‖ ^ (2 * q) ≤
              (‖ξ ν' row‖ ^ (2 * q)) ^ 2 + (‖ξ μ row‖ ^ (2 * q)) ^ 2 := by
            nlinarith [sq_nonneg (‖ξ ν' row‖ ^ (2 * q) - ‖ξ μ row‖ ^ (2 * q))]
          rw [h4, h4] at h2; exact h2
        have hmem_Z : MemLp (fun row : Fin n → ℂ ↦
            centeredRowQuadForm T w i (Function.update X i row))
            ((2 * q : ℕ) : ℝ≥0∞) (entryRowMeasure ν i) := by
          simp_rw [hZ_eq]
          exact (memLp_finsetSum Finset.univ fun ν' _ ↦
            memLp_finsetSum Finset.univ fun μ _ ↦ hmem_term ν' μ).sub (memLp_const _)
        exact hmem_Z.integrable_norm_pow'
      have hmom_Z : ∫ row : Fin n → ℂ,
          ‖centeredRowQuadForm T w i (Function.update X i row)‖ ^ (2 * q)
          ∂(entryRowMeasure ν i) ≤ Cq * V₀ ^ q := by
        simp_rw [hZ_eq]
        have h1pow : (1 : ℝ) ^ (2 * q) = 1 := one_pow _
        have hCq_eq : (2 : ℝ) ^ (2 * q) *
            ((q : ℝ) ^ (2 * q) * ((2 : ℝ) ^ (2 * q) * (M + (1 : ℝ) ^ (2 * q) + 1)) ^ q +
              (4 : ℝ) ^ (2 * q) * ((q : ℝ) ^ (2 * q) * M ^ q) ^ 2) = Cq := by
          dsimp only [Cq]; rw [h1pow]; ring
        rw [hCq_eq] at hquad_mom
        exact hquad_mom.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            hB_sq q) (by positivity))
      have hsub : {row : Fin n → ℂ | Function.update X i row ∈ E_bad} ⊆
          {row : Fin n → ℂ | t ≤ ‖centeredRowQuadForm T w i (Function.update X i row)‖} :=
        fun row hrow ↦ hrow.2.le
      have hmarkov := (measureReal_ge_le_of_integral_norm_pow_le hZ_int2q ht).trans
        (div_le_div_of_nonneg_right hmom_Z (pow_nonneg ht.le _))
      exact (measureReal_mono hsub).trans hmarkov
    · have hemp : {row : Fin n → ℂ | Function.update X i row ∈ E_bad} = ∅ := by
        ext row; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; exact hX ((hE_var_indep X row).mp h.1)
      rw [hemp, measureReal_empty]; positivity
  exact measureReal_le_of_update_section ν i hE_bad_meas hcond

/-- Fubini-conditioned high-moment large deviation bound for off-diagonal resolvent entries
`G_{ij}` (`i ≠ j`): on `{‖G_{ii}‖ ≤ C_g ∧ W_{ij} ≤ W₀}`, the probability of `t < ‖G_{ij}‖`
decays as `((q ^ (2 * q) * M ^ q) * (C_g ^ 2 * W₀) ^ q) / t ^ (2 * q)`. -/
theorem measureReal_offDiag_gt_of_var_le {p n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (ν : Fin p → Fin n → Measure ℂ) [∀ i μ, IsProbabilityMeasure (ν i μ)]
    {M : ℝ} (hM : 1 ≤ M)
    (hmean : ∀ i μ, ∫ z, z ∂(ν i μ) = 0)
    (hmom : ∀ i μ, ∀ r : ℕ, 1 ≤ r → r ≤ 2 * q →
      Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ) ∧
      ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ) ≤ M)
    {w : ℂ} (hw : 0 < w.im) {i j : Fin p} (hij : i ≠ j) {C_g W₀ t : ℝ}
    (hCg : 0 < C_g) (hW₀ : 0 ≤ W₀) (ht : 0 < t) :
    let P := Measure.pi (entryRowMeasure ν)
    P.real {X : Fin p → Fin n → ℂ |
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i)‖ ≤ C_g ∧
      ((n : ℝ) * w.im)⁻¹ *
        (w * linearizedResolvent (zeroRows (Matrix.of X) {i}) w (Sum.inl j) (Sum.inl j)).im ≤
        W₀ ∧
      t < ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl j)‖} ≤
      ((q : ℝ) ^ (2 * q) * M ^ q) * (C_g ^ 2 * W₀) ^ q / t ^ (2 * q) := by
  intro P
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let L_lin (X : Fin p → Fin n → ℂ) : ℂ :=
    ∑ μ : Fin n, X i μ *
      linearizedResolvent (zeroRows (Matrix.of X) {i}) w (Sum.inr μ) (Sum.inl j)
  let E_var : Set (Fin p → Fin n → ℂ) := {X |
    ((n : ℝ) * w.im)⁻¹ *
      (w * linearizedResolvent (zeroRows (Matrix.of X) {i}) w (Sum.inl j) (Sum.inl j)).im ≤ W₀}
  let E_lin : Set (Fin p → Fin n → ℂ) := {X | X ∈ E_var ∧ t / C_g < ‖L_lin X‖}
  have hsub_ev : {X : Fin p → Fin n → ℂ |
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i)‖ ≤ C_g ∧
      X ∈ E_var ∧
      t < ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl j)‖} ⊆ E_lin := by
    intro X ⟨hGii, hW, hGij⟩
    refine ⟨hW, ?_⟩
    have hfac := linearizedResolvent_inl_apply_of_ne (Matrix.of X) hw.ne' i
      (b := Sum.inl j) (fun h ↦ hij (Sum.inl.inj h).symm)
    have hnorm : ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl j)‖ =
        ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i)‖ * ‖L_lin X‖ := by
      rw [hfac, norm_neg, norm_mul]; rfl
    rw [div_lt_iff₀ hCg]
    have hle : ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl j)‖ ≤ C_g * ‖L_lin X‖ := by
      rw [hnorm]; exact mul_le_mul_of_nonneg_right hGii (norm_nonneg _)
    linarith
  have hcont_W : Continuous (fun X : Fin p → Fin n → ℂ ↦
      ((n : ℝ) * w.im)⁻¹ *
        (w * linearizedResolvent (zeroRows (Matrix.of X) {i}) w (Sum.inl j) (Sum.inl j)).im) :=
    continuous_const.mul (Complex.continuous_im.comp (continuous_const.mul
      (continuous_linearizedResolvent_entry hw.ne' {i} (Sum.inl j) (Sum.inl j))))
  have hcont_L : Continuous L_lin :=
    continuous_sum_finset _ fun μ _ ↦
      ((continuous_apply μ : Continuous fun row : Fin n → ℂ ↦ row μ).comp
        (continuous_apply i : Continuous fun X : Fin p → Fin n → ℂ ↦ X i)).mul
        (continuous_linearizedResolvent_entry hw.ne' {i} (Sum.inr μ) (Sum.inl j))
  have hE_var_meas : MeasurableSet E_var := isClosed_le hcont_W continuous_const |>.measurableSet
  have hE_lin_meas : MeasurableSet E_lin :=
    hE_var_meas.inter (isOpen_lt continuous_const hcont_L.norm).measurableSet
  have hE_var_indep (X : Fin p → Fin n → ℂ) (row : Fin n → ℂ) :
      Function.update X i row ∈ E_var ↔ X ∈ E_var := by
    simp only [E_var, Set.mem_ofPred_eq, zeroRows_update_of_mem X (Finset.mem_singleton_self i) row]
  have ht' : 0 < t / C_g := div_pos ht hCg
  have hcond (X : Fin p → Fin n → ℂ) :
      (entryRowMeasure ν i).real {row : Fin n → ℂ | Function.update X i row ∈ E_lin} ≤
        ((q : ℝ) ^ (2 * q) * M ^ q) * W₀ ^ q / (t / C_g) ^ (2 * q) := by
    by_cases hX : X ∈ E_var
    · let ξ : Fin n → (Fin n → ℂ) → ℂ := fun μ row ↦ ((Real.sqrt n : ℝ) : ℂ) * row μ
      let a : Fin n → ℂ := fun μ ↦
        ((Real.sqrt n : ℝ) : ℂ)⁻¹ *
          linearizedResolvent (zeroRows (Matrix.of X) {i}) w (Sum.inr μ) (Sum.inl j)
      have hL_eq (row : Fin n → ℂ) : L_lin (Function.update X i row) =
          ∑ μ : Fin n, a μ * ξ μ row := by
        dsimp only [L_lin]
        rw [zeroRows_update_of_mem X (Finset.mem_singleton_self i) row]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        have hupd : Function.update X i row i μ = row μ := by simp
        rw [hupd]
        dsimp only [a, ξ]
        have hsqrtC : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp [hsqrtC]
      have hind_ξ : iIndepFun ξ (entryRowMeasure ν i) := by
        rw [entryRowMeasure_def]
        exact iIndepFun_pi (μ := ν i)
          (X := fun _ (z : ℂ) ↦ ((Real.sqrt n : ℝ) : ℂ) * z)
          (fun _ ↦ (continuous_const.mul continuous_id).measurable.aemeasurable)
      have hmem_ξ (μ : Fin n) : MemLp (ξ μ) ((2 * q : ℕ) : ℝ≥0∞) (entryRowMeasure ν i) := by
        rw [entryRowMeasure_def]
        have hmp := MeasureTheory.measurePreserving_eval (ν i) μ
        have hint : Integrable (fun row : Fin n → ℂ ↦ ‖ξ μ row‖ ^ (2 * q)) (Measure.pi (ν i)) :=
          hmp.integrable_comp_of_integrable (hmom i μ (2 * q) (by omega) le_rfl).1
        have haesm : AEStronglyMeasurable (ξ μ) (Measure.pi (ν i)) :=
          (continuous_const.mul
            (continuous_apply μ : Continuous fun row : Fin n → ℂ ↦ row μ)).aestronglyMeasurable
        have hm0 : ((2 * q : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hiff := integrable_norm_rpow_iff haesm hm0 (ENNReal.natCast_ne_top (2 * q))
        rw [ENNReal.toReal_natCast] at hiff
        exact hiff.mp (by simpa only [Real.rpow_natCast] using hint)
      have hmean_ξ (μ : Fin n) : ∫ row, ξ μ row ∂(entryRowMeasure ν i) = 0 := by
        rw [entryRowMeasure_def]
        have hmp := MeasureTheory.measurePreserving_eval (ν i) μ
        have h := integral_map (f := fun z : ℂ ↦ ((Real.sqrt n : ℝ) : ℂ) * z)
          hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact (continuous_const.mul continuous_id).aestronglyMeasurable)
        rw [hmp.map_eq] at h
        have hrew : ∫ row, ξ μ row ∂(Measure.pi (ν i)) =
            ∫ z : ℂ, ((Real.sqrt n : ℝ) : ℂ) * z ∂(ν i μ) := by
          simpa [ξ, Function.eval] using h.symm
        rw [hrew, integral_const_mul, hmean i μ, mul_zero]
      have hmom_ξ (μ : Fin n) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * q) :
          ∫ row, ‖ξ μ row‖ ^ r ∂(entryRowMeasure ν i) ≤ M := by
        rw [entryRowMeasure_def]
        have hmp := MeasureTheory.measurePreserving_eval (ν i) μ
        have h := integral_map (f := fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r)
          hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]
              exact ((continuous_const.mul continuous_id).norm.pow r).aestronglyMeasurable)
        rw [hmp.map_eq] at h
        have hrew : ∫ row, ‖ξ μ row‖ ^ r ∂(Measure.pi (ν i)) =
            ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ) := by
          simpa [ξ, Function.eval] using h.symm
        rw [hrew]; exact (hmom i μ r hr1 hr2).2
      have hlin_mom := bbp_int_sumMul_pow2m_le hq hM hind_ξ hmem_ξ hmean_ξ hmom_ξ a
      have ha_sq : ∑ μ : Fin n, ‖a μ‖ ^ 2 ≤ W₀ := by
        have hrew : ∑ μ : Fin n, ‖a μ‖ ^ 2 = ((n : ℝ) * w.im)⁻¹ *
            (w * linearizedResolvent (zeroRows (Matrix.of X) {i}) w
              (Sum.inl j) (Sum.inl j)).im := by
          have h1 : ∑ μ : Fin n, ‖a μ‖ ^ 2 = (n : ℝ)⁻¹ * ∑ μ : Fin n,
              ‖linearizedResolvent (zeroRows (Matrix.of X) {i}) w (Sum.inr μ) (Sum.inl j)‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ _ ↦ ?_
            dsimp only [a]
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
          rw [h1, sum_norm_linearizedResolvent_inr_inl_col_sq _ hw.ne' j]
          field_simp [hn_pos.ne', hw.ne']
        rw [hrew]; exact hX
      have hL_mem : MemLp (fun row : Fin n → ℂ ↦ L_lin (Function.update X i row))
          ((2 * q : ℕ) : ℝ≥0∞) (entryRowMeasure ν i) := by
        simp_rw [hL_eq]
        exact memLp_finsetSum Finset.univ fun μ _ ↦ (hmem_ξ μ).const_mul (a μ)
      have hmom_L : ∫ row : Fin n → ℂ, ‖L_lin (Function.update X i row)‖ ^ (2 * q)
          ∂(entryRowMeasure ν i) ≤ ((q : ℝ) ^ (2 * q) * M ^ q) * W₀ ^ q := by
        simp_rw [hL_eq]
        exact hlin_mom.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ha_sq q) (by positivity))
      have hsub : {row : Fin n → ℂ | Function.update X i row ∈ E_lin} ⊆
          {row : Fin n → ℂ | t / C_g ≤ ‖L_lin (Function.update X i row)‖} :=
        fun row hrow ↦ hrow.2.le
      have hmarkov := (measureReal_ge_le_of_integral_norm_pow_le
        hL_mem.integrable_norm_pow' ht').trans (div_le_div_of_nonneg_right hmom_L
          (pow_nonneg ht'.le _))
      exact (measureReal_mono hsub).trans hmarkov
    · have hemp : {row : Fin n → ℂ | Function.update X i row ∈ E_lin} = ∅ := by
        ext row; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; exact hX ((hE_var_indep X row).mp h.1)
      rw [hemp, measureReal_empty]; positivity
  have hP_lin : P.real E_lin ≤ ((q : ℝ) ^ (2 * q) * M ^ q) * W₀ ^ q / (t / C_g) ^ (2 * q) :=
    measureReal_le_of_update_section ν i hE_lin_meas hcond
  refine (measureReal_mono hsub_ev).trans (hP_lin.trans_eq ?_)
  rw [div_pow, mul_pow, ← pow_mul, mul_comm 2 q, pow_mul]
  field_simp [hCg.ne', ht.ne']

end ProductEntryProb

end ProbabilityTheory
