module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEntryTruncation
public import PaperLib.Probability.RandomMatrixUniversality.EdgeIndicatorBridge
public import PaperLib.Probability.RandomMatrixUniversality.InterpCumulantEngine
public import PaperLib.Probability.RandomMatrixUniversality.ResidualDerivatives

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Edge Interpolation Bridge, Good Sets, and Trace Power Expansions

Under standard Lean axioms, foundational infrastructure for continuous Wigner--GUE Green function
comparison at the
spectral edge:

1. **Interpolated-ensemble bridge**: `isInterpolatedWigner_interpWignerGue`.
2. **Multi-point good edge resolvent sets**: `goodHermSetAll`, `edgeResolventGood`, measurability,
   `edgeResolventGood ⊆ goodHermSetAll · 2`, rank-2 stability, and
   `integral_goodHermAll_indicator_le`.
3. **Exact FTC derivative of `smoothedEdgeCount`**:
   `iteratedDeriv_smoothedEdgeCount_eq_sub_trace_pow`.
4. **Explicit `m = 1, 2, 3, 4` trace formulas & sharp `δ_G` bounds** on `edgeResolventGood`, plus
   dimension-free `2 ^ m * M ^ m` rank-2 trace bounds.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Nat NNReal

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexETE (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### Section 1: Bridge `IsNormalizedTruncWigner` → `IsInterpolatedWigner` -/
section InterpBridge

private lemma measurable_gaussianEnsemble_two_apply_ete (N : ℕ) (i j : Fin N) :
    Measurable fun g : Fin N × Fin N → ℝ ↦ gaussianEnsemble 2 N g i j := by
  have h2 : (2 : ℕ) ≠ 1 := by decide
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [gaussianEnsemble_apply_of_lt_of_ne_one _ h2 hij]; fun_prop
  · simp_rw [gaussianEnsemble_apply_self_of_ne_one _ h2 i]; fun_prop
  · simp_rw [gaussianEnsemble_apply_of_gt_of_ne_one _ h2 hji]; fun_prop

private lemma hermitian_re_eq_coord {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian)
    (a k : Fin N) : (M a k).re = wignerRealCoord M (min a k, max a k) := by
  rcases lt_trichotomy a k with hak | rfl | hka
  · rw [min_eq_left hak.le, max_eq_right hak.le, wignerRealCoord_of_lt M hak]
  · rw [min_self, max_self, wignerRealCoord_diag]
  · rw [min_eq_right hka.le, max_eq_left hka.le, wignerRealCoord_of_lt M hka]
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using
      (congrArg Complex.re (congrFun (congrFun hM a) k)).symm

private lemma hermitian_im_eq_coord_of_ne {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) {a k : Fin N} (hak : a ≠ k) :
    (M a k).im = (if a < k then (1 : ℝ) else -1) * wignerRealCoord M (max a k, min a k) := by
  rcases lt_or_gt_of_ne hak with hlt | hgt
  · simp [hlt, hlt.le, wignerRealCoord_of_gt M hlt]
  · simp only [hgt.not_gt, ↓reduceIte, max_eq_left hgt.le, min_eq_right hgt.le,
      wignerRealCoord_of_gt M hgt]
    have h := congrArg Complex.im (congrFun (congrFun hM a) k)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith

private lemma hermitian_im_diag_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian)
    (a : Fin N) : (M a a).im = 0 := by
  have h := congrArg Complex.im (congrFun (congrFun hM a) a)
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith

private lemma real_smul_eq_ofReal_smul {N : ℕ} (c : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) :
    c • M = (c : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

private lemma wignerRealCoord_symmElementary_apply {N : ℕ} (a k : Fin N) (p : Fin N × Fin N) :
    wignerRealCoord (Matrix.symmElementary a k) p = if p = (min a k, max a k) then 1 else 0 := by
  by_cases hp : p = (min a k, max a k)
  · subst hp; simp only [↓reduceIte]
    rcases lt_trichotomy a k with hak | rfl | hka
    · rw [min_eq_left hak.le, max_eq_right hak.le, wignerRealCoord_of_lt _ hak,
        Matrix.symmElementary_of_ne hak.ne]
      simp [hak.ne, hak.ne']
    · rw [min_self, max_self, wignerRealCoord_diag, Matrix.symmElementary_self]; simp
    · rw [min_eq_right hka.le, max_eq_left hka.le, wignerRealCoord_of_lt _ hka,
        Matrix.symmElementary_of_ne hka.ne']
      simp [hka.ne, hka.ne']
  · simp only [hp, ↓reduceIte]
    rcases lt_trichotomy p.1 p.2 with h12 | h12 | h21
    · rw [wignerRealCoord_of_lt _ h12]
      rcases eq_or_ne a k with rfl | hak
      · rw [Matrix.symmElementary_self, Matrix.single_apply]
        have hne : ¬ (a = p.1 ∧ a = p.2) := by rintro ⟨h1, h2⟩; exact h12.ne (h1.symm.trans h2)
        simp [hne]
      · rw [Matrix.symmElementary_of_ne hak, Matrix.add_apply, Matrix.single_apply,
          Matrix.single_apply]
        have h1 : ¬ (a = p.1 ∧ k = p.2) := by
          rintro ⟨h1, h2⟩
          exact hp (Prod.ext (by rw [← h1, min_eq_left (by rw [h1, h2]; exact h12.le)])
            (by rw [← h2, max_eq_right (by rw [h1, h2]; exact h12.le)]))
        have h2 : ¬ (k = p.1 ∧ a = p.2) := by
          rintro ⟨h1, h2⟩
          exact hp (Prod.ext (by rw [← h1, min_eq_right (by rw [h1, h2]; exact h12.le)])
            (by rw [← h2, max_eq_left (by rw [h1, h2]; exact h12.le)]))
        simp [h1, h2]
    · have hp' : p = (p.1, p.1) := Prod.ext rfl h12.symm
      rw [hp', wignerRealCoord_diag]
      rcases eq_or_ne a k with rfl | hak
      · rw [Matrix.symmElementary_self, Matrix.single_apply]
        have hne : a ≠ p.1 := fun h ↦ hp (by rw [hp', ← h, min_self, max_self])
        simp [hne]
      · rw [Matrix.symmElementary_of_ne hak, Matrix.add_apply, Matrix.single_apply,
          Matrix.single_apply]
        have h1 : ¬ (a = p.1 ∧ k = p.1) := fun ⟨h1, h2⟩ ↦ hak (h1.trans h2.symm)
        have h2 : ¬ (k = p.1 ∧ a = p.1) := fun ⟨h1, h2⟩ ↦ hak (h2.trans h1.symm)
        simp [h1, h2]
    · rw [wignerRealCoord_of_gt _ h21]
      rcases eq_or_ne a k with rfl | hak
      · rw [Matrix.symmElementary_self, Matrix.single_apply]; split_ifs <;> simp
      · rw [Matrix.symmElementary_of_ne hak, Matrix.add_apply, Matrix.single_apply,
          Matrix.single_apply]; split_ifs <;> simp

private lemma hermitian_sub_re_symmElementary {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) (a k : Fin N) :
    M - (M a k).re • Matrix.symmElementary a k =
      hermitianOfRealCoord (Function.update (wignerRealCoord M) (min a k, max a k) 0) := by
  have hHs : (M - (M a k).re • Matrix.symmElementary a k).IsHermitian :=
    hM.sub ((Matrix.isHermitian_symmElementary a k).smul (by simp [IsSelfAdjoint]))
  rw [← hermitianOfRealCoord_wignerRealCoord hHs]
  congr 1; funext p
  rw [wignerRealCoord_sub, real_smul_eq_ofReal_smul, wignerRealCoord_real_smul,
    hermitian_re_eq_coord hM a k, wignerRealCoord_symmElementary_apply]
  by_cases hp : p = (min a k, max a k) <;> simp [hp]

private lemma hermitian_sub_im_skewHermitianElementary {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) {a k : Fin N} (hak : a ≠ k) :
    M - (M a k).im • Matrix.skewHermitianElementary a k =
      hermitianOfRealCoord (Function.update (wignerRealCoord M) (max a k, min a k) 0) := by
  have hHs : (M - (M a k).im • Matrix.skewHermitianElementary a k).IsHermitian :=
    hM.sub ((Matrix.isHermitian_skewHermitianElementary a k).smul (by simp [IsSelfAdjoint]))
  rw [← hermitianOfRealCoord_wignerRealCoord hHs]
  congr 1; funext p
  rw [wignerRealCoord_sub, real_smul_eq_ofReal_smul, wignerRealCoord_real_smul,
    hermitian_im_eq_coord_of_ne hM hak]
  by_cases hp : p = (max a k, min a k)
  · subst hp; rw [Function.update_self]
    rcases lt_or_gt_of_ne hak with hlt | hgt
    · rw [max_eq_right hlt.le, min_eq_left hlt.le, wignerRealCoord_of_gt _ hlt,
        Matrix.skewHermitianElementary_of_ne hak]
      simp [hlt, hak]
    · rw [max_eq_left hgt.le, min_eq_right hgt.le,
        wignerRealCoord_of_gt (Matrix.skewHermitianElementary a k) hgt,
        Matrix.skewHermitianElementary_of_ne hak, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.single_apply, Matrix.single_apply]
      simp [hgt.not_gt, hak, hak.symm]
  · rw [Function.update_of_ne hp]
    suffices wignerRealCoord (Matrix.skewHermitianElementary a k) p = 0 by
      rw [this, mul_zero, sub_zero]
    rw [Matrix.skewHermitianElementary_of_ne hak]
    rcases lt_trichotomy p.1 p.2 with h12 | h12 | h21
    · rw [wignerRealCoord_of_lt _ h12, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
        Matrix.single_apply]; split_ifs <;> simp
    · rw [show p = (p.1, p.1) from Prod.ext rfl h12.symm, wignerRealCoord_diag,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
      split_ifs <;> simp
    · rw [wignerRealCoord_of_gt _ h21, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
        Matrix.single_apply]
      have h1 : ¬ (a = p.2 ∧ k = p.1) := by
        rintro ⟨h1, h2⟩
        exact hp (Prod.ext (by rw [← h2, max_eq_right (by rw [h1, h2]; exact h21.le)])
          (by rw [← h1, min_eq_left (by rw [h1, h2]; exact h21.le)]))
      have h2 : ¬ (k = p.2 ∧ a = p.1) := by
        rintro ⟨h1, h2⟩
        exact hp (Prod.ext (by rw [← h2, max_eq_left (by rw [h1, h2]; exact h21.le)])
          (by rw [← h1, min_eq_right (by rw [h1, h2]; exact h21.le)]))
      simp [h1, h2]

private lemma indepFun_prod_fst_snd {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω₁} {Q : Measure Ω₂}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Ω₁ → α} {g : Ω₁ → β}
    (hf : Measurable f) (hg : Measurable g) (hind : IndepFun f g P) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ f p.1) (fun p : Ω₁ × Ω₂ ↦ (g p.1, p.2)) (P.prod Q) := by
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (show Measurable fun p : Ω₁ × Ω₂ ↦ f p.1 from hf.comp measurable_fst).aemeasurable
    (show Measurable fun p : Ω₁ × Ω₂ ↦ (g p.1, p.2) from
      (hg.comp measurable_fst).prodMk measurable_snd).aemeasurable).mpr ?_
  have h1 : (P.prod Q).map (fun p : Ω₁ × Ω₂ ↦ f p.1) = P.map f := by
    rw [show (fun p : Ω₁ × Ω₂ ↦ f p.1) = f ∘ Prod.fst from rfl,
      ← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have h2 : (P.prod Q).map (fun p : Ω₁ × Ω₂ ↦ (g p.1, p.2)) = (P.map g).prod Q := by
    rw [show (fun p : Ω₁ × Ω₂ ↦ (g p.1, p.2)) = Prod.map g id from rfl,
      ← Measure.map_prod_map P Q hg measurable_id, Measure.map_id]
  have hL : (fun p : Ω₁ × Ω₂ ↦ (f p.1, (g p.1, p.2))) =
      MeasurableEquiv.prodAssoc ∘ Prod.map (fun ω ↦ (f ω, g ω)) id := rfl
  rw [hL, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
      ((hf.prodMk hg).prodMap measurable_id),
    ← Measure.map_prod_map P Q (hf.prodMk hg) measurable_id, Measure.map_id,
    hind.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable, Measure.prodAssoc_prod, h1, h2]

private lemma indepFun_prod_snd_fst {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω₁} {Q : Measure Ω₂}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Ω₂ → α} {g : Ω₂ → β}
    (hf : Measurable f) (hg : Measurable g) (hind : IndepFun f g Q) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ f p.2) (fun p : Ω₁ × Ω₂ ↦ (p.1, g p.2)) (P.prod Q) := by
  have h := indepFun_prod_fst_snd (Q := P) hf hg hind
  have hswap := Measure.measurePreserving_swap (μ := P) (ν := Q)
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (show Measurable fun p : Ω₁ × Ω₂ ↦ f p.2 from hf.comp measurable_snd).aemeasurable
    (show Measurable fun p : Ω₁ × Ω₂ ↦ (p.1, g p.2) from
      measurable_fst.prodMk (hg.comp measurable_snd)).aemeasurable).mpr ?_
  have heq := h.map_prod_eq_prod_map_map
    (show Measurable fun q : Ω₂ × Ω₁ ↦ f q.1 from hf.comp measurable_fst).aemeasurable
    (show Measurable fun q : Ω₂ × Ω₁ ↦ (g q.1, q.2) from
      (hg.comp measurable_fst).prodMk measurable_snd).aemeasurable
  have hmap_sw : (P.prod Q).map (fun p : Ω₁ × Ω₂ ↦ (f p.2, (p.1, g p.2))) =
      ((Q.prod P).map (fun q : Ω₂ × Ω₁ ↦ (f q.1, (g q.1, q.2)))).map
        (Prod.map id Prod.swap) := by
    rw [← hswap.map_eq, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) measurable_swap]; rfl
  rw [hmap_sw, heq, ← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id]
  congr 1
  · rw [← hswap.map_eq, Measure.map_map (by fun_prop) measurable_swap]; rfl
  · rw [← hswap.map_eq, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) measurable_swap]; rfl

private lemma indepFun_coord_update_zero {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {X : Fin N × Fin N → Ω → ℝ}
    (hX_meas : ∀ q, Measurable (X q)) (hind : iIndepFun X P) (q₀ : Fin N × Fin N) :
    IndepFun (X q₀) (fun ω ↦ Function.update (fun q ↦ X q ω) q₀ 0) P := by
  let S : Finset (Fin N × Fin N) := {q₀}
  let T : Finset (Fin N × Fin N) := Finset.univ.erase q₀
  have hfin := hind.indepFun_finset S T (by simp [S, T]) hX_meas
  let f₁ : (S → ℝ) → ℝ := fun u ↦ u ⟨q₀, Finset.mem_singleton_self q₀⟩
  let f₂ : (T → ℝ) → (Fin N × Fin N → ℝ) :=
    fun u q ↦ if hq : q = q₀ then 0 else u ⟨q, Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩⟩
  have hf₁ : Measurable f₁ := measurable_pi_apply _
  have hf₂ : Measurable f₂ := measurable_pi_iff.mpr fun q ↦ by
    dsimp only [f₂]; split_ifs with hq
    · exact measurable_const
    · exact measurable_pi_apply _
  refine (hfin.comp hf₁ hf₂).congr (.of_forall fun _ ↦ rfl) (.of_forall fun ω ↦ ?_)
  funext q; dsimp only [Function.comp_def, f₂]; by_cases hq : q = q₀ <;> simp [hq]

private lemma measurable_hermitianOfRealCoord_ete (N : ℕ) :
    Measurable (hermitianOfRealCoord (N := N)) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  have hEq : (fun x : Fin N × Fin N → ℝ ↦ hermitianOfRealCoord x i j) =
      if i < j then fun x ↦ (x (i, j) : ℂ) + Complex.I * (x (j, i) : ℂ)
      else if i = j then fun x ↦ (x (i, i) : ℂ)
      else fun x ↦ (x (j, i) : ℂ) - Complex.I * (x (i, j) : ℂ) := by
    funext x
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp [hermitianOfRealCoord_diag]
    · simp [hji.not_gt, hji.ne', hermitianOfRealCoord_of_gt x hji]
  rw [hEq]; split_ifs <;> fun_prop

private lemma map_snd_const_mul_gaussian {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (q : Fin N × Fin N) (c : ℝ) :
    (P.prod (gaussianMatrixMeasure N)).map (fun p : Ω × (Fin N × Fin N → ℝ) ↦ c * p.2 q) =
      gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩ := by
  have h1 : (P.prod (gaussianMatrixMeasure N)).map (fun p : Ω × (Fin N × Fin N → ℝ) ↦ c * p.2 q) =
      (gaussianMatrixMeasure N).map (fun g : Fin N × Fin N → ℝ ↦ c * g q) := by
    rw [show (fun p : Ω × (Fin N × Fin N → ℝ) ↦ c * p.2 q) =
        (fun g : Fin N × Fin N → ℝ ↦ c * g q) ∘ Prod.snd from rfl,
      ← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  rw [h1]
  have hlaw := (gaussianReal_const_mul (hasLaw_eval_gaussianMatrixMeasure N q) c).map_eq
  rw [hlaw]; congr 1
  · simp
  · apply Subtype.ext; simp only [mul_one]; rfl

/-- Bridge from `IsNormalizedTruncWigner` to `IsInterpolatedWigner` for `interpWignerGue A θ`. -/
theorem isInterpolatedWigner_interpWignerGue
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 1 ≤ N)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} {c₂ τ : ℝ} {μ : ℕ → ℝ}
    (hc₂ : 0 ≤ c₂) (hμ : ∀ r, 0 ≤ μ r)
    (hA : IsNormalizedTruncWigner A P c₂ τ)
    (hAmom : ∀ r p, ∫ ω, |Real.sqrt N * wignerRealCoord (A ω) p| ^ r ∂P ≤ μ r)
    (θ : ℝ) :
    IsInterpolatedWigner (P.prod (gaussianMatrixMeasure N))
      (fun p ↦ A p.1) (fun p ↦ gaussianEnsemble 2 N p.2) θ c₂
      (2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)) μ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hAcoord_meas : ∀ q, Measurable fun ω ↦ wignerRealCoord (A ω) q :=
    fun q ↦ measurable_wignerRealCoord_apply hA.measurable_apply q
  have hG_meas := measurable_gaussianEnsemble_two_apply_ete N
  have hGcoord_eq (g : Fin N × Fin N → ℝ) (q : Fin N × Fin N) :
      wignerRealCoord (gaussianEnsemble 2 N g) q =
        (if q.1 = q.2 then (Real.sqrt N)⁻¹ else (Real.sqrt (2 * (N : ℝ)))⁻¹) * g q :=
    wignerRealCoord_gaussianEnsemble_two N g q
  have hGcoord_ind : iIndepFun (fun q (g : Fin N × Fin N → ℝ) ↦
      wignerRealCoord (gaussianEnsemble 2 N g) q) (gaussianMatrixMeasure N) := by
    let σ : Fin N × Fin N → ℝ := fun q ↦
      if q.1 = q.2 then (Real.sqrt N)⁻¹ else (Real.sqrt (2 * (N : ℝ)))⁻¹
    exact ((iIndepFun_eval_gaussianMatrixMeasure N).comp (fun q x ↦ σ q * x)
      fun q ↦ by fun_prop).congr fun q ↦ .of_forall fun g ↦ (hGcoord_eq g q).symm
  have hGcoord_meas : ∀ q, Measurable fun g ↦ wignerRealCoord (gaussianEnsemble 2 N g) q :=
    fun q ↦ measurable_wignerRealCoord_apply hG_meas q
  have hcombA_meas : Measurable (fun u : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
      Real.cos θ • hermitianOfRealCoord u.1 + Real.sin θ • gaussianEnsemble 2 N u.2) :=
    (((measurable_hermitianOfRealCoord_ete N).comp measurable_fst).const_smul (Real.cos θ)).add
      (((Matrix.measurable_iff.mpr hG_meas).comp measurable_snd).const_smul (Real.sin θ))
  have hcombG_meas : Measurable (fun u : Ω × (Fin N × Fin N → ℝ) ↦
      Real.cos θ • A u.1 + Real.sin θ • hermitianOfRealCoord u.2) :=
    (((Matrix.measurable_iff.mpr hA.measurable_apply).comp measurable_fst).const_smul
      (Real.cos θ)).add
      (((measurable_hermitianOfRealCoord_ete N).comp measurable_snd).const_smul (Real.sin θ))
  have hμ0 : 1 ≤ μ 0 := by simpa using hAmom 0 (⟨0, hN⟩, ⟨0, hN⟩)
  refine
    { hA_herm := fun p ↦ hA.isHermitian p.1
      hG_herm := fun p ↦ isHermitian_gaussianEnsemble 2 N p.2
      hA_meas := fun i j ↦ (hA.measurable_apply i j).comp measurable_fst
      hG_meas := fun i j ↦ (hG_meas i j).comp measurable_snd
      hR_nonneg := by positivity
      hc₂_nonneg := hc₂
      hμ_nonneg := hμ
      hA_re_indep := fun a k ↦ ?_
      hA_im_indep := fun a k hak ↦ ?_
      hG_re_indep := fun a k ↦ ?_
      hG_im_indep := fun a k hak ↦ ?_
      hA_re_mean := fun a k ↦ by
        simp_rw [hermitian_re_eq_coord (hA.isHermitian _) a k]
        rw [integral_fun_fst (fun ω ↦ wignerRealCoord (A ω) (min a k, max a k)),
          hA.integral_coord]; simp
      hA_im_mean := fun a k ↦ by
        by_cases hak : a = k
        · subst hak; simp_rw [hermitian_im_diag_zero (hA.isHermitian _) a]; simp
        · simp_rw [hermitian_im_eq_coord_of_ne (hA.isHermitian _) hak, integral_const_mul]
          rw [integral_fun_fst (fun ω ↦ wignerRealCoord (A ω) (max a k, min a k)),
            hA.integral_coord]; simp
      hA_re_var_off := fun a k hak ↦ by
        simp_rw [hermitian_re_eq_coord (hA.isHermitian _) a k]
        rw [integral_fun_fst (fun ω ↦ wignerRealCoord (A ω) (min a k, max a k) ^ 2),
          probReal_univ, one_smul]
        have hne : (min a k, max a k).1 ≠ (min a k, max a k).2 := by
          rcases lt_or_gt_of_ne hak with h | h <;> simp [h.le, h.ne]
        exact hA.integral_sq_offDiag (min a k, max a k) hne
      hA_im_var_off := fun a k hak ↦ by
        have hsq (ω : Ω) : ((A ω a k).im) ^ 2 = wignerRealCoord (A ω) (max a k, min a k) ^ 2 := by
          rw [hermitian_im_eq_coord_of_ne (hA.isHermitian ω) hak]; split_ifs <;> ring
        simp_rw [hsq]
        rw [integral_fun_fst (fun ω ↦ wignerRealCoord (A ω) (max a k, min a k) ^ 2),
          probReal_univ, one_smul]
        have hne : (max a k, min a k).1 ≠ (max a k, min a k).2 := by
          rcases lt_or_gt_of_ne hak with h | h <;> simp [h.le, h.ne']
        exact hA.integral_sq_offDiag (max a k, min a k) hne
      hA_re_var_diag := fun a ↦ by
        simp_rw [hermitian_re_eq_coord (hA.isHermitian _) a a, min_self, max_self]
        rw [integral_fun_fst (fun ω ↦ wignerRealCoord (A ω) (a, a) ^ 2)]
        simpa using hA.integral_sq_diag_le a
      hA_re_bound := fun p a k ↦ by
        rw [hermitian_re_eq_coord (hA.isHermitian p.1) a k]; exact hA.abs_coord_le p.1 _
      hA_im_bound := fun p a k ↦ by
        by_cases hak : a = k
        · subst hak; rw [hermitian_im_diag_zero (hA.isHermitian p.1) a, abs_zero]; positivity
        · rw [hermitian_im_eq_coord_of_ne (hA.isHermitian p.1) hak, abs_mul]
          have h1 : |if a < k then (1 : ℝ) else -1| = 1 := by split_ifs <;> simp
          rw [h1, one_mul]; exact hA.abs_coord_le p.1 _
      hA_re_mom := fun r a k ↦ by
        simp_rw [hermitian_re_eq_coord (hA.isHermitian _) a k]
        rw [integral_fun_fst (fun ω ↦ |Real.sqrt N * wignerRealCoord (A ω) (min a k, max a k)| ^ r)]
        simpa using hAmom r (min a k, max a k)
      hA_im_mom := fun r a k ↦ by
        by_cases hak : a = k
        · subst hak
          simp_rw [hermitian_im_diag_zero (hA.isHermitian _) a, mul_zero, abs_zero]
          rcases r with _ | r
          · simpa using hμ0
          · simpa [zero_pow (Nat.succ_ne_zero r)] using hμ (r + 1)
        · have habs (ω : Ω) : |Real.sqrt N * (A ω a k).im| =
              |Real.sqrt N * wignerRealCoord (A ω) (max a k, min a k)| := by
            rw [hermitian_im_eq_coord_of_ne (hA.isHermitian ω) hak]; split_ifs <;> simp
          simp_rw [habs]
          rw [integral_fun_fst (fun ω ↦
            |Real.sqrt N * wignerRealCoord (A ω) (max a k, min a k)| ^ r)]
          simpa using hAmom r (max a k, min a k)
      hG_re_law_diag := fun a ↦ ?_
      hG_re_law_off := fun a k hak ↦ ?_
      hG_im_law_off := fun a k hak ↦ ?_ }
  · have hind := indepFun_prod_fst_snd (Q := gaussianMatrixMeasure N)
      (hAcoord_meas (min a k, max a k))
      (measurable_pi_iff.mpr fun q ↦ by
        by_cases hq : q = (min a k, max a k)
        · simp [hq]
        · simpa [hq] using hAcoord_meas q)
      (indepFun_coord_update_zero hAcoord_meas hA.iIndepFun_coord (min a k, max a k))
    refine (hind.comp measurable_id hcombA_meas).congr
      (.of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
    · exact (hermitian_re_eq_coord (hA.isHermitian p.1) a k).symm
    · dsimp only [Function.comp_def]
      rw [← hermitian_sub_re_symmElementary (hA.isHermitian p.1) a k, smul_sub, smul_smul]; abel
  · have hind := indepFun_prod_fst_snd (Q := gaussianMatrixMeasure N)
      (hAcoord_meas (max a k, min a k))
      (measurable_pi_iff.mpr fun q ↦ by
        by_cases hq : q = (max a k, min a k)
        · simp [hq]
        · simpa [hq] using hAcoord_meas q)
      (indepFun_coord_update_zero hAcoord_meas hA.iIndepFun_coord (max a k, min a k))
    let sgn : ℝ → ℝ := fun x ↦ (if a < k then (1 : ℝ) else -1) * x
    refine (hind.comp (by fun_prop : Measurable sgn) hcombA_meas).congr
      (.of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
    · exact (hermitian_im_eq_coord_of_ne (hA.isHermitian p.1) hak).symm
    · dsimp only [Function.comp_def]
      rw [← hermitian_sub_im_skewHermitianElementary (hA.isHermitian p.1) hak, smul_sub, smul_smul]
      abel
  · have hind := indepFun_prod_snd_fst (P := P)
      (hGcoord_meas (min a k, max a k))
      (measurable_pi_iff.mpr fun q ↦ by
        by_cases hq : q = (min a k, max a k)
        · simp [hq]
        · simpa [hq] using hGcoord_meas q)
      (indepFun_coord_update_zero hGcoord_meas hGcoord_ind (min a k, max a k))
    refine (hind.comp measurable_id hcombG_meas).congr
      (.of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
    · exact (hermitian_re_eq_coord (isHermitian_gaussianEnsemble 2 N p.2) a k).symm
    · dsimp only [Function.comp_def]
      rw [← hermitian_sub_re_symmElementary (isHermitian_gaussianEnsemble 2 N p.2) a k,
        smul_sub, smul_smul]; abel
  · have hind := indepFun_prod_snd_fst (P := P)
      (hGcoord_meas (max a k, min a k))
      (measurable_pi_iff.mpr fun q ↦ by
        by_cases hq : q = (max a k, min a k)
        · simp [hq]
        · simpa [hq] using hGcoord_meas q)
      (indepFun_coord_update_zero hGcoord_meas hGcoord_ind (max a k, min a k))
    let sgn : ℝ → ℝ := fun x ↦ (if a < k then (1 : ℝ) else -1) * x
    refine (hind.comp (by fun_prop : Measurable sgn) hcombG_meas).congr
      (.of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
    · exact (hermitian_im_eq_coord_of_ne (isHermitian_gaussianEnsemble 2 N p.2) hak).symm
    · dsimp only [Function.comp_def]
      rw [← hermitian_sub_im_skewHermitianElementary (isHermitian_gaussianEnsemble 2 N p.2) hak,
        smul_sub, smul_smul]; abel
  · have heq : (fun p : Ω × (Fin N × Fin N → ℝ) ↦ (gaussianEnsemble 2 N p.2 a a).re) =
        fun p ↦ (Real.sqrt N)⁻¹ * p.2 (a, a) := funext fun p ↦ by
      rw [hermitian_re_eq_coord (isHermitian_gaussianEnsemble 2 N p.2) a a, min_self, max_self,
        hGcoord_eq]; simp
    rw [heq, map_snd_const_mul_gaussian (a, a) (Real.sqrt N)⁻¹]
    congr 1; apply Subtype.ext; simp [inv_pow, Real.sq_sqrt hNpos.le]
  · have hne : min a k ≠ max a k := by
      rcases lt_or_gt_of_ne hak with h | h <;> simp [h.le, h.ne]
    have heq : (fun p : Ω × (Fin N × Fin N → ℝ) ↦ (gaussianEnsemble 2 N p.2 a k).re) =
        fun p ↦ (Real.sqrt (2 * (N : ℝ)))⁻¹ * p.2 (min a k, max a k) := funext fun p ↦ by
      rw [hermitian_re_eq_coord (isHermitian_gaussianEnsemble 2 N p.2) a k, hGcoord_eq]
      simp [hne]
    rw [heq, map_snd_const_mul_gaussian (min a k, max a k) (Real.sqrt (2 * (N : ℝ)))⁻¹]
    congr 1; apply Subtype.ext
    change ((Real.sqrt (2 * (N : ℝ)))⁻¹) ^ 2 = (2 * (N : ℝ))⁻¹
    rw [inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))]
  · have hne : max a k ≠ min a k := by
      rcases lt_or_gt_of_ne hak with h | h <;> simp [h.le, h.ne']
    let c : ℝ := (if a < k then (1 : ℝ) else -1) * (Real.sqrt (2 * (N : ℝ)))⁻¹
    have heq : (fun p : Ω × (Fin N × Fin N → ℝ) ↦ (gaussianEnsemble 2 N p.2 a k).im) =
        fun p ↦ c * p.2 (max a k, min a k) := funext fun p ↦ by
      rw [hermitian_im_eq_coord_of_ne (isHermitian_gaussianEnsemble 2 N p.2) hak, hGcoord_eq]
      simp [c, hne, mul_assoc]
    rw [heq, map_snd_const_mul_gaussian (max a k, min a k) c]
    congr 1; apply Subtype.ext
    change c ^ 2 = (2 * (N : ℝ))⁻¹
    dsimp only [c]
    rw [mul_pow, show (if a < k then (1 : ℝ) else -1) ^ 2 = 1 by split_ifs <;> norm_num,
      one_mul, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))]

end InterpBridge

/-! ### Section 2: Multi-Point Good Edge Resolvent Sets -/
section EdgeGoodSets

variable {N : ℕ}

/-- Multi-point entrywise bounded-resolvent set: `Y ∈ goodHermSet N z M0` for every `z ∈ pts`. -/
def goodHermSetAll (N : ℕ) (pts : Finset ℂ) (M0 : ℝ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  {Y | ∀ z ∈ pts, Y ∈ goodHermSet N z M0}

theorem goodHermSetAll_def (N : ℕ) (pts : Finset ℂ) (M0 : ℝ) :
    goodHermSetAll N pts M0 = {Y | ∀ z ∈ pts, Y ∈ goodHermSet N z M0} := by rfl

theorem mem_goodHermSetAll_iff {pts : Finset ℂ} {M0 : ℝ} {Y : Matrix (Fin N) (Fin N) ℂ} :
    Y ∈ goodHermSetAll N pts M0 ↔ ∀ z ∈ pts, ∀ u v : Fin N, ‖(hermPart Y - z • 1)⁻¹ u v‖ ≤ M0 := by
  simp only [goodHermSetAll_def, mem_ofPred_eq, mem_goodHermSet_iff]

theorem mem_goodHermSetAll_of_isHermitian {pts : Finset ℂ} {M0 : ℝ} {Y : Matrix (Fin N) (Fin N) ℂ}
    (hY : Y.IsHermitian) :
    Y ∈ goodHermSetAll N pts M0 ↔ ∀ z ∈ pts, ∀ u v : Fin N, ‖(Y - z • 1)⁻¹ u v‖ ≤ M0 := by
  simp only [mem_goodHermSetAll_iff, hermPart_eq_self hY]

theorem measurableSet_goodHermSetAll {pts : Finset ℂ} (hpts : ∀ z ∈ pts, z.im ≠ 0) (M0 : ℝ) :
    MeasurableSet (goodHermSetAll N pts M0) := by
  have heq : goodHermSetAll N pts M0 = ⋂ z ∈ pts, goodHermSet N z M0 := by
    ext Y; simp [goodHermSetAll_def]
  rw [heq]
  exact Finset.measurableSet_biInter pts fun z hz ↦ measurableSet_goodHermSet (hpts z hz) M0

theorem goodHermSetAll_add_smul_of_mem {pts : Finset ℂ} (hpts : ∀ z ∈ pts, z.im ≠ 0)
    {B : Matrix (Fin N) (Fin N) ℂ} {a k : Fin N}
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {t M0 : ℝ} (hM0 : 0 < M0) (hsmall : 4 * |t| * M0 ≤ 1 / 2)
    {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y ∈ goodHermSetAll N pts M0) :
    hermPart Y + t • B ∈ goodHermSetAll N pts (2 * M0) := by
  rw [goodHermSetAll_def] at hY ⊢
  exact fun z hz ↦ goodHermSet_add_smul_of_mem (hpts z hz) hB hM0 hsmall (hY z hz)

/-- Multi-point indicator majorant on `goodHermSetAll N pts (2 * M0)`. -/
theorem integral_goodHermAll_indicator_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → Matrix (Fin N) (Fin N) ℂ}
    {X : Ω → ℝ} {B : Matrix (Fin N) (Fin N) ℂ} {a k : Fin N}
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {pts : Finset ℂ} (hpts : ∀ z ∈ pts, z.im ≠ 0) {c R M0 K_good K_bad : ℝ}
    (hM0 : 0 < M0) (hKg : 0 ≤ K_good) (hKb : 0 ≤ K_bad)
    (hM_herm : ∀ ω, (M ω).IsHermitian) (hM_meas : Measurable M)
    (hX_meas : Measurable X) (hX_bd : ∀ ω, |c * X ω| ≤ R)
    (hsmall : 4 * R * M0 ≤ 1 / 2) :
    let F : Matrix (Fin N) (Fin N) ℂ → ℝ :=
      fun Y ↦ K_good + (goodHermSetAll N pts (2 * M0))ᶜ.indicator (fun _ ↦ K_bad) Y
    Measurable F ∧ (∀ Y, |F Y| ≤ K_good + K_bad) ∧
      ∫ ω, F (M ω - (c * X ω) • B) ∂P ≤
        K_good + K_bad * P.real {ω | M ω ∉ goodHermSetAll N pts M0} := by
  intro F
  have hmeas_set := (measurableSet_goodHermSetAll (N := N) hpts (2 * M0)).compl
  have hF_meas : Measurable F := measurable_const.add (measurable_const.indicator hmeas_set)
  have hF_bd (Y : Matrix (Fin N) (Fin N) ℂ) : |F Y| ≤ K_good + K_bad := by
    dsimp only [F]
    by_cases hY : Y ∈ (goodHermSetAll N pts (2 * M0))ᶜ
    · rw [Set.indicator_of_mem hY, abs_of_nonneg (add_nonneg hKg hKb)]
    · rw [Set.indicator_of_notMem hY, add_zero, abs_of_nonneg hKg]; linarith
  refine ⟨hF_meas, hF_bd, ?_⟩
  have hbad_meas : MeasurableSet {ω | M ω ∉ goodHermSetAll N pts M0} :=
    (measurableSet_goodHermSetAll hpts M0).compl.preimage hM_meas
  have hY_meas : Measurable (fun ω ↦ M ω - (c * X ω) • B) :=
    hM_meas.sub ((measurable_const.mul hX_meas).smul measurable_const)
  have hint_lhs : Integrable (fun ω ↦ F (M ω - (c * X ω) • B)) P :=
    (integrable_const (K_good + K_bad)).mono' (hF_meas.comp hY_meas).aestronglyMeasurable
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hF_bd _)
  have hint_rhs : Integrable (fun ω ↦ K_good +
      {ω | M ω ∉ goodHermSetAll N pts M0}.indicator (fun _ ↦ K_bad) ω) P :=
    (integrable_const K_good).add ((integrable_const K_bad).indicator hbad_meas)
  have hpt (ω : Ω) : F (M ω - (c * X ω) • B) ≤
      K_good + {ω | M ω ∉ goodHermSetAll N pts M0}.indicator (fun _ ↦ K_bad) ω := by
    dsimp only [F]
    by_cases hω : M ω ∈ goodHermSetAll N pts M0
    · have hmem : M ω - (c * X ω) • B ∈ goodHermSetAll N pts (2 * M0) := by
        have heq : M ω - (c * X ω) • B = hermPart (M ω) + (-(c * X ω)) • B := by
          rw [hermPart_eq_self (hM_herm ω), neg_smul, sub_eq_add_neg]
        rw [heq]
        refine goodHermSetAll_add_smul_of_mem hpts hB hM0 ?_ hω
        rw [abs_neg]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hX_bd ω) (by norm_num))
          hM0.le).trans hsmall
      rw [Set.indicator_of_notMem (by simpa using hmem),
        Set.indicator_of_notMem (by simpa using hω)]
    · rw [Set.indicator_of_mem (show ω ∈ {ω | M ω ∉ goodHermSetAll N pts M0} from hω)]
      by_cases hY : M ω - (c * X ω) • B ∈ (goodHermSetAll N pts (2 * M0))ᶜ
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY]; linarith
  calc ∫ ω, F (M ω - (c * X ω) • B) ∂P
      ≤ ∫ ω, (K_good + {ω | M ω ∉ goodHermSetAll N pts M0}.indicator (fun _ ↦ K_bad) ω) ∂P :=
        integral_mono hint_lhs hint_rhs hpt
    _ = K_good + K_bad * P.real {ω | M ω ∉ goodHermSetAll N pts M0} := by
        rw [integral_add (integrable_const K_good) ((integrable_const K_bad).indicator hbad_meas),
          integral_const, integral_indicator_const _ hbad_meas, smul_eq_mul, smul_eq_mul,
          probReal_univ, one_mul, mul_comm]

/-- Edge resolvent good set: for every `z ∈ pts`, `‖G_{uu} + 1‖ ≤ δ_G` and for `u ≠ v`,
`‖G_{uv}‖ ≤ δ_G`. -/
def edgeResolventGood (N : ℕ) (pts : Finset ℂ) (δ_G : ℝ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  {Y | ∀ z ∈ pts,
    (∀ u : Fin N, ‖(hermPart Y - z • 1)⁻¹ u u + 1‖ ≤ δ_G) ∧
    (∀ u v : Fin N, u ≠ v → ‖(hermPart Y - z • 1)⁻¹ u v‖ ≤ δ_G)}

theorem edgeResolventGood_def (N : ℕ) (pts : Finset ℂ) (δ_G : ℝ) :
    edgeResolventGood N pts δ_G =
      {Y | ∀ z ∈ pts,
        (∀ u : Fin N, ‖(hermPart Y - z • 1)⁻¹ u u + 1‖ ≤ δ_G) ∧
        (∀ u v : Fin N, u ≠ v → ‖(hermPart Y - z • 1)⁻¹ u v‖ ≤ δ_G)} := by rfl

theorem mem_edgeResolventGood_iff {pts : Finset ℂ} {δ_G : ℝ} {Y : Matrix (Fin N) (Fin N) ℂ} :
    Y ∈ edgeResolventGood N pts δ_G ↔
      ∀ z ∈ pts, (∀ u : Fin N, ‖(hermPart Y - z • 1)⁻¹ u u + 1‖ ≤ δ_G) ∧
        (∀ u v : Fin N, u ≠ v → ‖(hermPart Y - z • 1)⁻¹ u v‖ ≤ δ_G) := by
  simp only [edgeResolventGood_def, mem_ofPred_eq]

theorem mem_edgeResolventGood_of_isHermitian {pts : Finset ℂ} {δ_G : ℝ}
    {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y.IsHermitian) :
    Y ∈ edgeResolventGood N pts δ_G ↔
      ∀ z ∈ pts, (∀ u : Fin N, ‖(Y - z • 1)⁻¹ u u + 1‖ ≤ δ_G) ∧
        (∀ u v : Fin N, u ≠ v → ‖(Y - z • 1)⁻¹ u v‖ ≤ δ_G) := by
  simp only [mem_edgeResolventGood_iff, hermPart_eq_self hY]

theorem measurableSet_edgeResolventGood {pts : Finset ℂ} (hpts : ∀ z ∈ pts, z.im ≠ 0) (δ_G : ℝ) :
    MeasurableSet (edgeResolventGood N pts δ_G) := by
  have heq : edgeResolventGood N pts δ_G =
      ⋂ z ∈ pts,
        (⋂ u : Fin N, {Y | ‖(hermPart Y - z • 1)⁻¹ u u + 1‖ ≤ δ_G}) ∩
        (⋂ u : Fin N, ⋂ v : Fin N, ⋂ (_ : u ≠ v), {Y | ‖(hermPart Y - z • 1)⁻¹ u v‖ ≤ δ_G}) := by
    ext Y; simp [edgeResolventGood_def]
  rw [heq]
  refine Finset.measurableSet_biInter pts fun z hz ↦ MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun u ↦ isClosed_le ?_ continuous_const |>.measurableSet
    exact (((continuous_apply u).comp (continuous_apply u)).comp
      (continuous_resolvent_hermPart (hpts z hz)) |>.add continuous_const).norm
  · refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦
      MeasurableSet.iInter fun _ ↦ isClosed_le ?_ continuous_const |>.measurableSet
    exact (((continuous_apply v).comp (continuous_apply u)).comp
      (continuous_resolvent_hermPart (hpts z hz))).norm

theorem subset_goodHermSetAll_of_edgeResolventGood {pts : Finset ℂ} {δ_G : ℝ} (hδ1 : δ_G ≤ 1) :
    edgeResolventGood N pts δ_G ⊆ goodHermSetAll N pts 2 := by
  intro Y hY
  rw [mem_edgeResolventGood_iff] at hY; rw [mem_goodHermSetAll_iff]
  intro z hz u v; obtain ⟨hd, ho⟩ := hY z hz
  by_cases huv : u = v
  · subst huv
    have h1 : ‖(hermPart Y - z • 1)⁻¹ u u‖ ≤ ‖(hermPart Y - z • 1)⁻¹ u u + 1‖ + ‖(1 : ℂ)‖ := by
      simpa using norm_sub_le ((hermPart Y - z • 1)⁻¹ u u + 1) (1 : ℂ)
    simp only [norm_one] at h1; linarith [hd u]
  · linarith [ho u v huv]

end EdgeGoodSets

/-! ### Section 3: Exact FTC Derivative Identity for `smoothedEdgeCount` -/
section SmoothedEdgeCountFTC

private lemma mul_pow_eq_pow_mul {α : Type*} [Monoid α] (a b : α) :
    ∀ m : ℕ, (a * b) ^ m * a = a * (b * a) ^ m
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, pow_succ, ← mul_assoc ((a * b) ^ m), mul_pow_eq_pow_mul a b m]
      simp only [mul_assoc]

private lemma hasDerivAt_resolvent_E {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {η : ℝ} (hη : 0 < η) (E : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ (A - ((x : ℂ) + Complex.I * (η : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹)
      ((A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ *
        (A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹) E := by
  have hd := Matrix.hasDerivAt_perturbedResolvent hA Matrix.isHermitian_one.neg
    (by simpa using hη.ne' : (Complex.I * (η : ℂ)).im ≠ 0) E
  have hfun : Matrix.perturbedResolvent A (-1) (Complex.I * (η : ℂ)) =
      fun x : ℝ ↦ (A - ((x : ℂ) + Complex.I * (η : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ := by
    funext x; rw [Matrix.perturbedResolvent_def]; congr 1
    ext i j; simp [Complex.real_smul]; ring
  rw [hfun] at hd
  simpa only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg] using hd

private lemma hasDerivAt_resolvent_mul_pow {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {η : ℝ} (hη : 0 < η) (E : ℝ) :
    ∀ m : ℕ,
      let R : ℝ → Matrix (Fin N) (Fin N) ℂ :=
        fun x ↦ (A - ((x : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹
      HasDerivAt (fun x : ℝ ↦ (R x * B) ^ m)
        (∑ j ∈ Finset.range m, (R E * B) ^ j * (R E * R E * B) * (R E * B) ^ (m - 1 - j)) E
  | 0 => by simp only [pow_zero, Finset.range_zero, Finset.sum_empty]; exact hasDerivAt_const E 1
  | m + 1 => by
      intro R
      have h1 : HasDerivAt (fun x : ℝ ↦ R x * B) (R E * R E * B) E :=
        (hasDerivAt_resolvent_E hA hη E).mul_const B
      have ihm := hasDerivAt_resolvent_mul_pow (B := B) hA hη E m
      have hpow : (fun x : ℝ ↦ (R x * B) ^ (m + 1)) = fun x ↦ (R x * B) ^ m * (R x * B) :=
        funext fun x ↦ pow_succ _ _
      rw [hpow]
      refine (ihm.mul h1).congr_deriv ?_
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one,
        Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hexp : m - 1 - j + 1 = m - j := by omega
      change (R E * B) ^ j * (R E * R E * B) * (R E * B) ^ (m - 1 - j) * (R E * B) = _
      simp only [Matrix.mul_assoc, ← pow_succ, hexp]

private lemma hasDerivAt_im_trace_resolvent_mul_pow {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {η : ℝ} (hη : 0 < η) (m : ℕ) (E : ℝ) :
    let R : ℝ → Matrix (Fin N) (Fin N) ℂ :=
      fun x ↦ (A - ((x : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹
    HasDerivAt (fun x : ℝ ↦ (((R x * B) ^ m).trace).im)
      ((m : ℝ) * ((R E * (B * R E) ^ m).trace).im) E := by
  intro R
  let trCLM : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
    (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap
  have h1 := (Complex.imCLM.comp trCLM).hasFDerivAt.comp_hasDerivAt E
    (hasDerivAt_resolvent_mul_pow (B := B) hA hη E m)
  refine h1.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, trCLM,
    LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply, map_sum]
  have hterm : ∀ j ∈ Finset.range m,
      (((R E * B) ^ j * (R E * R E * B) * (R E * B) ^ (m - 1 - j)).trace).im =
        ((R E * (B * R E) ^ m).trace).im := fun j hj ↦ by
    congr 1
    have hjm : j < m := Finset.mem_range.mp hj
    calc ((R E * B) ^ j * (R E * R E * B) * (R E * B) ^ (m - 1 - j)).trace
        = ((R E * B) ^ j * (R E * ((R E * B) * (R E * B) ^ (m - 1 - j)))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (R E * ((R E * B) * (R E * B) ^ (m - 1 - j)) * (R E * B) ^ j).trace :=
            Matrix.trace_mul_comm _ _
      _ = (R E * (R E * B) ^ m).trace := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, ← pow_add, ← pow_succ',
              show m - 1 - j + j + 1 = m by omega]
      _ = ((R E * B) ^ m * R E).trace := Matrix.trace_mul_comm _ _
      _ = (R E * (B * R E) ^ m).trace := by rw [mul_pow_eq_pow_mul]
  change (∑ j ∈ Finset.range m,
    (((R E * B) ^ j * (R E * R E * B) * (R E * B) ^ (m - 1 - j)).trace).im) = _
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Exact FTC derivative identity for `smoothedEdgeCount` (`m ≥ 1`)**: every directional
derivative of order `m ≥ 1` collapses to the endpoint difference at `E₂` and `E₁`. -/
theorem iteratedDeriv_smoothedEdgeCount_eq_sub_trace_pow
    {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ smoothedEdgeCount (A + s • B) E₁ E₂ η) t =
      ((-1 : ℝ) ^ m * ((m - 1).factorial : ℝ) / Real.pi) *
        ((((A + t • B - ((E₂ : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B) ^ m).trace -
         (((A + t • B - ((E₁ : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B) ^ m).trace).im := by
  have hsmul (s : ℝ) : A + s • B = A + (s : ℂ) • B := by rw [real_smul_eq_ofReal_smul]
  simp_rw [hsmul]
  rw [iteratedDeriv_smoothedEdgeCount_add_smul hA hB E₁ E₂ hη m t]
  have hAt : (A + t • B).IsHermitian := hA.add (hB.smul (by simp [IsSelfAdjoint]))
  let R : ℝ → Matrix (Fin N) (Fin N) ℂ :=
    fun E ↦ (A + t • B - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹
  have hint_eq (E : ℝ) :
      (iteratedDeriv m (fun s : ℝ ↦
        ((A + (s : ℂ) • B - ((E : ℂ) + Complex.I * (η : ℂ)) •
          (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace)) t).im =
        ((-1 : ℝ) ^ m * ((m - 1).factorial : ℝ)) *
          ((m : ℝ) * ((R E * (B * R E) ^ m).trace).im) := by
    have hz : ((E : ℂ) + Complex.I * (η : ℂ)).im ≠ 0 := by simpa using hη.ne'
    have htr := iteratedDeriv_resolvent_trace hA hB hz m t
    have hfun : (fun s : ℝ ↦ (A + (s : ℂ) • B - ((E : ℂ) + Complex.I * (η : ℂ)) •
        (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace) =
        fun s : ℝ ↦ (A + s • B - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹.trace :=
      funext fun s ↦ by rw [hsmul s]
    rw [hfun, htr, Matrix.perturbedResolvent_def]
    have hcoeff : (-1 : ℂ) ^ m * (m.factorial : ℂ) =
        (((-1 : ℝ) ^ m * (m.factorial : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcoeff, Complex.im_ofReal_mul]
    have hfac : (m.factorial : ℝ) = ((m - 1).factorial : ℝ) * (m : ℝ) := by
      have hm_eq : m - 1 + 1 = m := by omega
      calc (m.factorial : ℝ) = (((m - 1 + 1).factorial : ℕ) : ℝ) := by rw [hm_eq]
        _ = ((m - 1 + 1 : ℕ) : ℝ) * ((m - 1).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
        _ = ((m - 1).factorial : ℝ) * (m : ℝ) := by rw [hm_eq]; ring
    rw [hfac]; dsimp only [R]; ring
  simp_rw [hint_eq]
  rw [intervalIntegral.integral_const_mul]
  have hcont_R : Continuous R := by
    have h1 := (Matrix.contDiff_perturbedResolvent hAt Matrix.isHermitian_one.neg
      (by simpa using hη.ne' : (Complex.I * (η : ℂ)).im ≠ 0)).continuous
    have heq : R = Matrix.perturbedResolvent (A + t • B) (-1) (Complex.I * (η : ℂ)) :=
      funext fun E ↦ by
        rw [Matrix.perturbedResolvent_def]; dsimp only [R]; congr 1
        ext i j; simp [Complex.real_smul]; ring
    exact heq ▸ h1
  have hcont_integrand : Continuous (fun E : ℝ ↦ (m : ℝ) * ((R E * (B * R E) ^ m).trace).im) := by
    let trCLM : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
      (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap
    exact continuous_const.mul (Complex.continuous_im.comp (trCLM.continuous.comp
      (hcont_R.mul ((continuous_const.mul hcont_R).pow m))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun E _ ↦ hasDerivAt_im_trace_resolvent_mul_pow hAt hη m E)
    (hcont_integrand.intervalIntegrable E₁ E₂)
  rw [hftc, ← Complex.sub_im]; dsimp only [R]; rw [← hsmul t]; ring

end SmoothedEdgeCountFTC

/-! ### Section 4: Explicit `m = 1..4` Trace Formulas and Sharp `δ_G` Bounds -/
section TraceBounds

variable {N : ℕ}

private lemma mul_rankTwo_pow_entries {G B : Matrix (Fin N) (Fin N) ℂ} {a k : Fin N} (hak : a ≠ k)
    (hsupp : ∀ p q, (p ≠ a ∨ q ≠ k) → (p ≠ k ∨ q ≠ a) → B p q = 0) :
    let T : Matrix (Fin 2) (Fin 2) ℂ :=
      !![B k a * G a k, B a k * G a a; B k a * G k k, B a k * G k a]
    ∀ m : ℕ, 1 ≤ m →
      (∀ u v, v ≠ a → v ≠ k → ((G * B) ^ m) u v = 0) ∧
      ((G * B) ^ m) a a = (T ^ m) 0 0 ∧ ((G * B) ^ m) a k = (T ^ m) 0 1 ∧
      ((G * B) ^ m) k a = (T ^ m) 1 0 ∧ ((G * B) ^ m) k k = (T ^ m) 1 1 := by
  intro T
  have hGB_apply (u v : Fin N) : (G * B) u v =
      if v = a then B k a * G u k else if v = k then B a k * G u a else 0 := by
    rw [Matrix.mul_apply]
    by_cases hva : v = a
    · simp only [hva, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · ring
      · intro w _ hwk; rw [hsupp w a (Or.inr hak) (Or.inl hwk), mul_zero]
      · simp
    · simp only [hva, ↓reduceIte]
      by_cases hvk : v = k
      · simp only [hvk, ↓reduceIte]
        rw [Finset.sum_eq_single a]
        · ring
        · intro w _ hwa; rw [hsupp w k (Or.inl hwa) (Or.inr hak.symm), mul_zero]
        · simp
      · simp only [hvk, ↓reduceIte]
        exact Finset.sum_eq_zero fun w _ ↦ by
          rw [hsupp w v (Or.inr hvk) (Or.inr hva), mul_zero]
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [zero_add, pow_one]
        refine ⟨fun u v hva hvk ↦ by simp [hGB_apply, hva, hvk],
          by simp [T, hGB_apply], by simp [T, hGB_apply, hak.symm],
          by simp [T, hGB_apply], by simp [T, hGB_apply, hak.symm]⟩
      · obtain ⟨hzero, h00, h01, h10, h11⟩ := ih (Nat.pos_of_ne_zero hm0)
        have hstep (u v : Fin N) :
            ((G * B) ^ (m + 1)) u v =
              ((G * B) ^ m) u a * (G * B) a v + ((G * B) ^ m) u k * (G * B) k v := by
          rw [pow_succ, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hak.symm, Finset.mem_univ k⟩)]
          have hrest : ∑ w ∈ (Finset.univ.erase a).erase k,
              ((G * B) ^ m) u w * (G * B) w v = 0 :=
            Finset.sum_eq_zero fun w hw ↦ by
              rw [hzero u w (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
                (Finset.mem_erase.mp hw).1, zero_mul]
          rw [hrest, add_zero]
        refine ⟨fun u v hva hvk ↦ by simp [hstep, hGB_apply, hva, hvk], ?_, ?_, ?_, ?_⟩ <;>
          simp [hstep, h00, h01, h10, h11, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, T,
            hGB_apply, hak.symm]

private lemma trace_mul_rankTwo_pow_eq {G B : Matrix (Fin N) (Fin N) ℂ} {a k : Fin N} (hak : a ≠ k)
    (hsupp : ∀ p q, (p ≠ a ∨ q ≠ k) → (p ≠ k ∨ q ≠ a) → B p q = 0) {m : ℕ} (hm : 1 ≤ m) :
    ((G * B) ^ m).trace =
      ((!![B k a * G a k, B a k * G a a; B k a * G k k, B a k * G k a] :
        Matrix (Fin 2) (Fin 2) ℂ) ^ m) 0 0 +
      ((!![B k a * G a k, B a k * G a a; B k a * G k k, B a k * G k a] :
        Matrix (Fin 2) (Fin 2) ℂ) ^ m) 1 1 := by
  obtain ⟨hzero, h00, _, _, h11⟩ := mul_rankTwo_pow_entries hak hsupp m hm
  rw [Matrix.trace, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hak.symm, Finset.mem_univ k⟩)]
  have hrest : ∑ u ∈ (Finset.univ.erase a).erase k, Matrix.diag ((G * B) ^ m) u = 0 :=
    Finset.sum_eq_zero fun u hu ↦
      hzero u u (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 (Finset.mem_erase.mp hu).1
  rw [hrest, add_zero, Matrix.diag, Matrix.diag, h00, h11]

/-- Support property for `Matrix.symmElementary a k`. -/
theorem symmElementary_supp_of_ne {a k : Fin N} (p q : Fin N)
    (h1 : p ≠ a ∨ q ≠ k) (h2 : p ≠ k ∨ q ≠ a) : Matrix.symmElementary a k p q = 0 := by
  by_cases hak : a = k
  · subst hak; rw [Matrix.symmElementary_self, Matrix.single_apply]
    simp [show ¬ (a = p ∧ a = q) by rintro ⟨rfl, rfl⟩; exact h1.elim (· rfl) (· rfl)]
  · rw [Matrix.symmElementary_of_ne hak, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
    simp [show ¬ (a = p ∧ k = q) by rintro ⟨rfl, rfl⟩; exact h1.elim (· rfl) (· rfl),
      show ¬ (k = p ∧ a = q) by rintro ⟨rfl, rfl⟩; exact h2.elim (· rfl) (· rfl)]

/-- Support property for `Matrix.skewHermitianElementary a k`. -/
theorem skewHermitianElementary_supp_of_ne {a k : Fin N} (p q : Fin N)
    (h1 : p ≠ a ∨ q ≠ k) (h2 : p ≠ k ∨ q ≠ a) : Matrix.skewHermitianElementary a k p q = 0 := by
  by_cases hak : a = k
  · subst hak; simp
  · rw [Matrix.skewHermitianElementary_of_ne hak, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.single_apply, Matrix.single_apply]
    simp [show ¬ (a = p ∧ k = q) by rintro ⟨rfl, rfl⟩; exact h1.elim (· rfl) (· rfl),
      show ¬ (k = p ∧ a = q) by rintro ⟨rfl, rfl⟩; exact h2.elim (· rfl) (· rfl)]

private lemma symmElementary_entries_of_ne {a k : Fin N} (hak : a ≠ k) :
    Matrix.symmElementary a k a k = 1 ∧ Matrix.symmElementary a k k a = 1 := by
  simp [hak, hak.symm]

private lemma skewHermitianElementary_entries_of_ne {a k : Fin N} (hak : a ≠ k) :
    Matrix.skewHermitianElementary a k a k = Complex.I ∧
      Matrix.skewHermitianElementary a k k a = -Complex.I := by
  simp [hak, hak.symm]

/-- Explicit `m = 1` trace formula for `symmElementary a k` (`a ≠ k`). -/
theorem trace_mul_symmElementary_of_ne (G : Matrix (Fin N) (Fin N) ℂ) {a k : Fin N} (hak : a ≠ k) :
    (G * Matrix.symmElementary a k).trace = G a k + G k a := by
  have h := trace_mul_rankTwo_pow_eq (G := G) hak symmElementary_supp_of_ne (m := 1) le_rfl
  obtain ⟨h1, h2⟩ := symmElementary_entries_of_ne hak
  simpa [h1, h2] using h

/-- Explicit `m = 1` trace formula for `skewHermitianElementary a k` (`a ≠ k`). -/
theorem trace_mul_skewHermitianElementary_of_ne (G : Matrix (Fin N) (Fin N) ℂ) {a k : Fin N}
    (hak : a ≠ k) :
    (G * Matrix.skewHermitianElementary a k).trace = Complex.I * (G k a - G a k) := by
  have h := trace_mul_rankTwo_pow_eq (G := G) hak skewHermitianElementary_supp_of_ne (m := 1) le_rfl
  obtain ⟨h1, h2⟩ := skewHermitianElementary_entries_of_ne hak
  rw [pow_one] at h; rw [h, h1, h2]; simp; ring

/-- Explicit `m = 2` trace formula for `symmElementary a k` (`a ≠ k`). -/
theorem trace_mul_symmElementary_sq_of_ne (G : Matrix (Fin N) (Fin N) ℂ) {a k : Fin N}
    (hak : a ≠ k) :
    ((G * Matrix.symmElementary a k) ^ 2).trace = 2 * G a a * G k k + G a k ^ 2 + G k a ^ 2 := by
  rw [trace_mul_rankTwo_pow_eq (G := G) hak symmElementary_supp_of_ne (m := 2) (by omega)]
  obtain ⟨h1, h2⟩ := symmElementary_entries_of_ne hak
  rw [h1, h2]; simp [sq, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Explicit `m = 2` trace formula for `skewHermitianElementary a k` (`a ≠ k`). -/
theorem trace_mul_skewHermitianElementary_sq_of_ne (G : Matrix (Fin N) (Fin N) ℂ) {a k : Fin N}
    (hak : a ≠ k) :
    ((G * Matrix.skewHermitianElementary a k) ^ 2).trace =
      2 * G a a * G k k - G a k ^ 2 - G k a ^ 2 := by
  rw [trace_mul_rankTwo_pow_eq (G := G) hak skewHermitianElementary_supp_of_ne (m := 2) (by omega)]
  obtain ⟨h1, h2⟩ := skewHermitianElementary_entries_of_ne hak
  rw [h1, h2]; simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (G a k ^ 2 + G k a ^ 2 - 2 * G a a * G k k) * Complex.I_sq

/-- Explicit `m = 3` trace formula for `symmElementary a k` (`a ≠ k`). -/
theorem trace_mul_symmElementary_cube_of_ne (G : Matrix (Fin N) (Fin N) ℂ) {a k : Fin N}
    (hak : a ≠ k) :
    ((G * Matrix.symmElementary a k) ^ 3).trace =
      3 * G a a * G k k * (G a k + G k a) + G a k ^ 3 + G k a ^ 3 := by
  rw [trace_mul_rankTwo_pow_eq (G := G) hak symmElementary_supp_of_ne (m := 3) (by omega)]
  obtain ⟨h1, h2⟩ := symmElementary_entries_of_ne hak
  rw [h1, h2]
  simp [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Explicit `m = 3` trace formula for `skewHermitianElementary a k` (`a ≠ k`). -/
theorem trace_mul_skewHermitianElementary_cube_of_ne (G : Matrix (Fin N) (Fin N) ℂ) {a k : Fin N}
    (hak : a ≠ k) :
    ((G * Matrix.skewHermitianElementary a k) ^ 3).trace =
      3 * Complex.I * G a a * G k k * (G k a - G a k) + Complex.I * (G a k ^ 3 - G k a ^ 3) := by
  rw [trace_mul_rankTwo_pow_eq (G := G) hak skewHermitianElementary_supp_of_ne (m := 3) (by omega)]
  obtain ⟨h1, h2⟩ := skewHermitianElementary_entries_of_ne hak
  rw [h1, h2]
  simp [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination
    Complex.I * (3 * G a a * G k k * (G a k - G k a) + G k a ^ 3 - G a k ^ 3) * Complex.I_sq

/-- Explicit diagonal trace formula `Tr((G S_{aa})^m) = (G_{aa})^m` for `m ≥ 1`. -/
theorem trace_mul_symmElementary_self_pow (G : Matrix (Fin N) (Fin N) ℂ) (a : Fin N) {m : ℕ}
    (hm : 1 ≤ m) :
    ((G * Matrix.symmElementary a a) ^ m).trace = G a a ^ m := by
  have hentry : ∀ n : ℕ, 1 ≤ n → ∀ u v : Fin N,
      ((G * Matrix.symmElementary a a) ^ n) u v = if v = a then G a a ^ (n - 1) * G u a else 0 := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
        intro u v
        rcases eq_or_ne n 0 with rfl | hn0
        · rw [pow_one, Matrix.symmElementary_self, Matrix.mul_apply, Finset.sum_eq_single a]
          · simp [Matrix.single_apply, eq_comm]
          · intro w _ hwa; simp [hwa.symm]
          · simp
        · rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single a]
          · rw [ih (Nat.pos_of_ne_zero hn0) u a]
            simp only [↓reduceIte]
            rw [Matrix.symmElementary_self, Matrix.mul_apply, Finset.sum_eq_single a]
            · simp only [Matrix.single_apply, true_and, mul_ite, mul_one, mul_zero]
              by_cases hva : v = a
              · subst hva; simp only [↓reduceIte, Nat.add_sub_cancel]
                rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
              · simp [hva, Ne.symm hva]
            · intro w _ hwa; simp [hwa.symm]
            · simp
          · intro w _ hwa; rw [ih (Nat.pos_of_ne_zero hn0) u w]; simp [hwa]
          · simp
  rw [Matrix.trace, Finset.sum_eq_single a]
  · rw [Matrix.diag, hentry m hm a a]; simp only [↓reduceIte, ← pow_succ, Nat.sub_add_cancel hm]
  · intro u _ hua; rw [Matrix.diag, hentry m hm u u]; simp [hua]
  · simp

private lemma norm_prod_sub_one_le {p q : ℂ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (hp : ‖p + 1‖ ≤ δ) (hq : ‖q + 1‖ ≤ δ) : ‖p * q - 1‖ ≤ 3 * δ := by
  have heq : p * q - 1 = (p + 1) * (q + 1) - (p + 1) - (q + 1) := by ring
  rw [heq]
  have h1 := (norm_sub_le ((p + 1) * (q + 1) - (p + 1)) (q + 1)).trans
    (add_le_add (norm_sub_le ((p + 1) * (q + 1)) (p + 1)) le_rfl)
  rw [norm_mul] at h1
  have hmul : ‖p + 1‖ * ‖q + 1‖ ≤ δ ^ 2 := by
    rw [sq]; exact mul_le_mul hp hq (norm_nonneg _) hδ0
  nlinarith

/-- Sharp `m = 1` bound `|(Tr(G B)).im| ≤ 2 * δ_G` for `B ∈ {S_{ak}, Sk_{ak}}` (`a ≠ k`). -/
theorem abs_im_trace_mul_elem_le_of_edgeResolventGood {G B : Matrix (Fin N) (Fin N) ℂ}
    {a k : Fin N} (hak : a ≠ k)
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {δ_G : ℝ} (hGak : ‖G a k‖ ≤ δ_G) (hGka : ‖G k a‖ ≤ δ_G) :
    |((G * B).trace).im| ≤ 2 * δ_G := by
  refine (Complex.abs_im_le_norm _).trans ?_
  rcases hB with rfl | rfl
  · rw [trace_mul_symmElementary_of_ne G hak]; exact (norm_add_le _ _).trans (by linarith)
  · rw [trace_mul_skewHermitianElementary_of_ne G hak, norm_mul, Complex.norm_I, one_mul]
    exact (norm_sub_le _ _).trans (by linarith)

/-- Sharp `m = 2` bound `|(Tr((G B)^2)).im| ≤ 10 * δ_G` on `edgeResolventGood`. -/
theorem abs_im_trace_mul_elem_sq_le_of_edgeResolventGood {G B : Matrix (Fin N) (Fin N) ℂ}
    {a k : Fin N} (hak : a ≠ k)
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {δ_G : ℝ} (hδ0 : 0 ≤ δ_G) (hδ1 : δ_G ≤ 1 / 4)
    (hGaa : ‖G a a + 1‖ ≤ δ_G) (hGkk : ‖G k k + 1‖ ≤ δ_G)
    (hGak : ‖G a k‖ ≤ δ_G) (hGka : ‖G k a‖ ≤ δ_G) :
    |(((G * B) ^ 2).trace).im| ≤ 10 * δ_G := by
  have hpq := norm_prod_sub_one_le hδ0 hδ1 hGaa hGkk
  have hsub : (((G * B) ^ 2).trace).im = (((G * B) ^ 2).trace - 2).im := by simp
  rw [hsub]; refine (Complex.abs_im_le_norm _).trans ?_
  have hsq1 : ‖G a k ^ 2‖ ≤ δ_G ^ 2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hGak 2
  have hsq2 : ‖G k a ^ 2‖ ≤ δ_G ^ 2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hGka 2
  rcases hB with rfl | rfl
  · rw [trace_mul_symmElementary_sq_of_ne G hak,
      show 2 * G a a * G k k + G a k ^ 2 + G k a ^ 2 - 2 =
        2 * (G a a * G k k - 1) + (G a k ^ 2 + G k a ^ 2) by ring]
    have h1 := (norm_add_le (2 * (G a a * G k k - 1)) (G a k ^ 2 + G k a ^ 2)).trans
      (add_le_add le_rfl (norm_add_le (G a k ^ 2) (G k a ^ 2)))
    rw [norm_mul, Complex.norm_ofNat] at h1; nlinarith
  · rw [trace_mul_skewHermitianElementary_sq_of_ne G hak,
      show 2 * G a a * G k k - G a k ^ 2 - G k a ^ 2 - 2 =
        2 * (G a a * G k k - 1) - (G a k ^ 2 + G k a ^ 2) by ring]
    have h1 := (norm_sub_le (2 * (G a a * G k k - 1)) (G a k ^ 2 + G k a ^ 2)).trans
      (add_le_add le_rfl (norm_add_le (G a k ^ 2) (G k a ^ 2)))
    rw [norm_mul, Complex.norm_ofNat] at h1; nlinarith

/-- Sharp `m = 3` linear approximation bound for `symmElementary a k` (`a ≠ k`). -/
theorem norm_trace_mul_symmElementary_cube_sub_le_of_edgeResolventGood
    {G : Matrix (Fin N) (Fin N) ℂ} {a k : Fin N} (hak : a ≠ k)
    {δ_G : ℝ} (hδ0 : 0 ≤ δ_G) (hδ1 : δ_G ≤ 1 / 4)
    (hGaa : ‖G a a + 1‖ ≤ δ_G) (hGkk : ‖G k k + 1‖ ≤ δ_G)
    (hGak : ‖G a k‖ ≤ δ_G) (hGka : ‖G k a‖ ≤ δ_G) :
    ‖((G * Matrix.symmElementary a k) ^ 3).trace - 3 * (G a k + G k a)‖ ≤ 20 * δ_G ^ 2 := by
  have hpq := norm_prod_sub_one_le hδ0 hδ1 hGaa hGkk
  rw [trace_mul_symmElementary_cube_of_ne G hak,
    show 3 * G a a * G k k * (G a k + G k a) + G a k ^ 3 + G k a ^ 3 - 3 * (G a k + G k a) =
      3 * (G a a * G k k - 1) * (G a k + G k a) + (G a k ^ 3 + G k a ^ 3) by ring]
  have h1 := (norm_add_le (3 * (G a a * G k k - 1) * (G a k + G k a))
      (G a k ^ 3 + G k a ^ 3)).trans (add_le_add le_rfl (norm_add_le (G a k ^ 3) (G k a ^ 3)))
  rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow] at h1
  have hsum : ‖G a k + G k a‖ ≤ 2 * δ_G := (norm_add_le _ _).trans (by linarith)
  have h3a : ‖G a k‖ ^ 3 ≤ δ_G ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hGak 3
  have h3k : ‖G k a‖ ^ 3 ≤ δ_G ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hGka 3
  have hm : 3 * ‖G a a * G k k - 1‖ * ‖G a k + G k a‖ ≤ 3 * (3 * δ_G) * (2 * δ_G) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hpq (by norm_num)) hsum (norm_nonneg _) (by positivity)
  nlinarith [sq_nonneg δ_G]

/-- Sharp `m = 3` linear approximation bound for `skewHermitianElementary a k` (`a ≠ k`). -/
theorem norm_trace_mul_skewHermitianElementary_cube_sub_le_of_edgeResolventGood
    {G : Matrix (Fin N) (Fin N) ℂ} {a k : Fin N} (hak : a ≠ k)
    {δ_G : ℝ} (hδ0 : 0 ≤ δ_G) (hδ1 : δ_G ≤ 1 / 4)
    (hGaa : ‖G a a + 1‖ ≤ δ_G) (hGkk : ‖G k k + 1‖ ≤ δ_G)
    (hGak : ‖G a k‖ ≤ δ_G) (hGka : ‖G k a‖ ≤ δ_G) :
    ‖((G * Matrix.skewHermitianElementary a k) ^ 3).trace -
        3 * Complex.I * (G k a - G a k)‖ ≤ 20 * δ_G ^ 2 := by
  have hpq := norm_prod_sub_one_le hδ0 hδ1 hGaa hGkk
  rw [trace_mul_skewHermitianElementary_cube_of_ne G hak,
    show 3 * Complex.I * G a a * G k k * (G k a - G a k) + Complex.I * (G a k ^ 3 - G k a ^ 3) -
        3 * Complex.I * (G k a - G a k) =
      Complex.I * (3 * (G a a * G k k - 1) * (G k a - G a k) + (G a k ^ 3 - G k a ^ 3)) by ring,
    norm_mul, Complex.norm_I, one_mul]
  have h1 := (norm_add_le (3 * (G a a * G k k - 1) * (G k a - G a k))
      (G a k ^ 3 - G k a ^ 3)).trans (add_le_add le_rfl (norm_sub_le (G a k ^ 3) (G k a ^ 3)))
  rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow] at h1
  have hsub : ‖G k a - G a k‖ ≤ 2 * δ_G := (norm_sub_le _ _).trans (by linarith)
  have h3a : ‖G a k‖ ^ 3 ≤ δ_G ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hGak 3
  have h3k : ‖G k a‖ ^ 3 ≤ δ_G ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hGka 3
  have hm : 3 * ‖G a a * G k k - 1‖ * ‖G k a - G a k‖ ≤ 3 * (3 * δ_G) * (2 * δ_G) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hpq (by norm_num)) hsub (norm_nonneg _) (by positivity)
  nlinarith [sq_nonneg δ_G]

private lemma trace_two_by_two_pow_four (T : Matrix (Fin 2) (Fin 2) ℂ) :
    let s := T 0 0 + T 1 1
    let d := T 0 0 * T 1 1 - T 0 1 * T 1 0
    (T ^ 4) 0 0 + (T ^ 4) 1 1 = s ^ 4 - 4 * d * s ^ 2 + 2 * d ^ 2 := by
  intro s d
  simp only [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, pow_zero, Matrix.one_mul,
    Matrix.mul_apply, Fin.sum_univ_two, s, d]
  ring

/-- Sharp `m = 4` bound `|(Tr((G B)^4)).im| ≤ 100 * δ_G` on `edgeResolventGood`. -/
theorem abs_im_trace_mul_elem_pow_four_le_of_edgeResolventGood {G B : Matrix (Fin N) (Fin N) ℂ}
    {a k : Fin N} (hak : a ≠ k)
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {δ_G : ℝ} (hδ0 : 0 ≤ δ_G) (hδ1 : δ_G ≤ 1 / 4)
    (hGaa : ‖G a a + 1‖ ≤ δ_G) (hGkk : ‖G k k + 1‖ ≤ δ_G)
    (hGak : ‖G a k‖ ≤ δ_G) (hGka : ‖G k a‖ ≤ δ_G) :
    |(((G * B) ^ 4).trace).im| ≤ 100 * δ_G := by
  have hsupp : ∀ p q, (p ≠ a ∨ q ≠ k) → (p ≠ k ∨ q ≠ a) → B p q = 0 :=
    hB.elim (fun h ↦ h ▸ symmElementary_supp_of_ne)
      (fun h ↦ h ▸ skewHermitianElementary_supp_of_ne)
  let T : Matrix (Fin 2) (Fin 2) ℂ :=
    !![B k a * G a k, B a k * G a a; B k a * G k k, B a k * G k a]
  have h4 : ((G * B) ^ 4).trace = (T 0 0 + T 1 1) ^ 4 -
      4 * (T 0 0 * T 1 1 - T 0 1 * T 1 0) * (T 0 0 + T 1 1) ^ 2 +
      2 * (T 0 0 * T 1 1 - T 0 1 * T 1 0) ^ 2 := by
    rw [trace_mul_rankTwo_pow_eq (G := G) hak hsupp (m := 4) (by omega)]
    exact trace_two_by_two_pow_four T
  have hBprops : ‖B a k‖ = 1 ∧ ‖B k a‖ = 1 ∧ B a k * B k a = 1 := by
    rcases hB with rfl | rfl
    · obtain ⟨h1, h2⟩ := symmElementary_entries_of_ne hak; simp [h1, h2]
    · obtain ⟨h1, h2⟩ := skewHermitianElementary_entries_of_ne hak; simp [h1, h2]
  obtain ⟨hBak, hBka, hBprod⟩ := hBprops
  set s := T 0 0 + T 1 1
  set d := T 0 0 * T 1 1 - T 0 1 * T 1 0
  have hs : ‖s‖ ≤ 2 * δ_G := by
    refine (norm_add_le _ _).trans ?_
    simp only [T, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, hBka,
      hBak, one_mul]; linarith
  have hd_eq : d = G a k * G k a - G a a * G k k := by
    simp only [d, T, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (G a k * G k a - G a a * G k k) * hBprod
  have hpq := norm_prod_sub_one_le hδ0 hδ1 hGaa hGkk
  have hd1 : ‖d + 1‖ ≤ 4 * δ_G := by
    rw [hd_eq, show G a k * G k a - G a a * G k k + 1 = G a k * G k a - (G a a * G k k - 1) by ring]
    have h1 := norm_sub_le (G a k * G k a) (G a a * G k k - 1)
    rw [norm_mul] at h1
    have hxy : ‖G a k‖ * ‖G k a‖ ≤ δ_G ^ 2 := by
      rw [sq]; exact mul_le_mul hGak hGka (norm_nonneg _) hδ0
    nlinarith
  have hd_le : ‖d‖ ≤ 3 := by
    have h1 : ‖d‖ ≤ ‖d + 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_sub_le (d + 1) (1 : ℂ)
    simp only [norm_one] at h1; linarith
  have hdm1 : ‖d - 1‖ ≤ 4 := by
    have h1 := norm_sub_le d (1 : ℂ); simp only [norm_one] at h1; linarith
  have him_eq : (((G * B) ^ 4).trace).im = (((G * B) ^ 4).trace - 2).im := by simp
  rw [him_eq]; refine (Complex.abs_im_le_norm _).trans ?_
  rw [h4, show s ^ 4 - 4 * d * s ^ 2 + 2 * d ^ 2 - 2 =
      s ^ 4 - 4 * d * s ^ 2 + 2 * (d + 1) * (d - 1) by ring]
  have htri := (norm_add_le (s ^ 4 - 4 * d * s ^ 2) (2 * (d + 1) * (d - 1))).trans
    (add_le_add (norm_sub_le (s ^ 4) (4 * d * s ^ 2)) le_rfl)
  rw [norm_pow, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, norm_mul, norm_mul,
    Complex.norm_ofNat] at htri
  have hs4 : ‖s‖ ^ 4 ≤ (2 * δ_G) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hs 4
  have hs2 : ‖s‖ ^ 2 ≤ (2 * δ_G) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have h4ds2 : 4 * ‖d‖ * ‖s‖ ^ 2 ≤ 4 * 3 * (2 * δ_G) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hd_le (by norm_num)) hs2 (sq_nonneg _) (by norm_num)
  have h2dd : 2 * ‖d + 1‖ * ‖d - 1‖ ≤ 2 * (4 * δ_G) * 4 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hd1 (by norm_num)) hdm1 (norm_nonneg _) (by positivity)
  have hδ2 : δ_G ^ 2 ≤ δ_G := by nlinarith
  have hδ4 : δ_G ^ 4 ≤ δ_G := by
    have : δ_G ^ 4 = (δ_G ^ 2) ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg δ_G]
  nlinarith

/-- Sharp diagonal bound `|((G_{aa})^m).im| ≤ 20 * δ_G` for `1 ≤ m ≤ 4` on `edgeResolventGood`. -/
theorem abs_im_trace_mul_symmElementary_self_pow_le_of_edgeResolventGood
    {G : Matrix (Fin N) (Fin N) ℂ} (a : Fin N) {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4)
    {δ_G : ℝ} (hδ0 : 0 ≤ δ_G) (hδ1 : δ_G ≤ 1 / 4) (hGaa : ‖G a a + 1‖ ≤ δ_G) :
    |(((G * Matrix.symmElementary a a) ^ m).trace).im| ≤ 20 * δ_G := by
  rw [trace_mul_symmElementary_self_pow G a hm1]
  have him_eq : (G a a ^ m).im = (G a a ^ m - (-1 : ℂ) ^ m).im := by
    have hre : ((-1 : ℂ) ^ m).im = 0 := by
      have : (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    rw [Complex.sub_im, hre, sub_zero]
  rw [him_eq]; refine (Complex.abs_im_le_norm _).trans ?_
  have hGnorm : ‖G a a‖ ≤ 5 / 4 := by
    have h1 : ‖G a a‖ ≤ ‖G a a + 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_sub_le (G a a + 1) (1 : ℂ)
    simp only [norm_one] at h1; linarith
  have hpow_sub : G a a ^ m - (-1 : ℂ) ^ m =
      (G a a + 1) * ∑ j ∈ Finset.range m, G a a ^ j * (-1 : ℂ) ^ (m - 1 - j) := by
    have h := geom_sum₂_mul (G a a) (-1 : ℂ) m
    rw [sub_neg_eq_add] at h
    rw [← h, mul_comm]
  rw [hpow_sub, norm_mul]
  have hsum : ‖∑ j ∈ Finset.range m, G a a ^ j * (-1 : ℂ) ^ (m - 1 - j)‖ ≤
      (m : ℝ) * (5 / 4 : ℝ) ^ (m - 1) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ (5 / 4 : ℝ) ^ (m - 1)) fun j hj ↦ ?_).trans_eq ?_
    · rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, mul_one]
      have hjm : j ≤ m - 1 := by have := Finset.mem_range.mp hj; omega
      exact (pow_le_pow_left₀ (norm_nonneg _) hGnorm j).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5 / 4) hjm)
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hnum : (m : ℝ) * (5 / 4 : ℝ) ^ (m - 1) ≤ 20 := by
    have hm_le : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
    have hp_le : (5 / 4 : ℝ) ^ (m - 1) ≤ (5 / 4 : ℝ) ^ 3 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [show (5 / 4 : ℝ) ^ 3 = 125 / 64 by norm_num]
  exact (mul_le_mul hGaa (hsum.trans hnum) (norm_nonneg _) hδ0).trans_eq (mul_comm _ _)

/-- Dimension-free rank-2 trace power bound `‖Tr((G B)^m)‖ ≤ 2 ^ m * M ^ m` (`m ≥ 1`). -/
theorem norm_trace_mul_rankTwo_pow_le_of_entry_bound {G B : Matrix (Fin N) (Fin N) ℂ}
    {a k : Fin N} {M : ℝ} (hM : 0 ≤ M)
    (hsupp : ∀ p q, (p ≠ a ∨ q ≠ k) → (p ≠ k ∨ q ≠ a) → B p q = 0)
    (hBak : ‖B a k‖ ≤ 1) (hBka : ‖B k a‖ ≤ 1) (hG : ∀ u v, ‖G u v‖ ≤ M)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖((G * B) ^ m).trace‖ ≤ 2 ^ m * M ^ m := by
  by_cases hak : a = k
  · subst hak
    have hB_eq : B = B a a • Matrix.symmElementary a a := by
      ext p q; rw [Matrix.smul_apply, Matrix.symmElementary_self, Matrix.single_apply, smul_eq_mul]
      by_cases h : a = p ∧ a = q
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp only [h, ↓reduceIte, mul_zero]
        apply hsupp p q <;> (by_contra hc; push Not at hc; exact h ⟨hc.1.symm, hc.2.symm⟩)
    rw [hB_eq, Matrix.mul_smul, smul_pow, Matrix.trace_smul, smul_eq_mul,
      trace_mul_symmElementary_self_pow G a hm, norm_mul, norm_pow, norm_pow]
    have h1 : ‖B a a‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hBak
    have h2 : ‖G a a‖ ^ m ≤ M ^ m := pow_le_pow_left₀ (norm_nonneg _) (hG a a) m
    calc ‖B a a‖ ^ m * ‖G a a‖ ^ m ≤ 1 * M ^ m :=
          mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) zero_le_one
      _ ≤ 2 ^ m * M ^ m := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (pow_nonneg hM m)
  · rw [trace_mul_rankTwo_pow_eq (G := G) hak hsupp hm]
    let T : Matrix (Fin 2) (Fin 2) ℂ :=
      !![B k a * G a k, B a k * G a a; B k a * G k k, B a k * G k a]
    have hT (i j : Fin 2) : ‖T i j‖ ≤ M := by
      fin_cases i <;> fin_cases j <;>
        (dsimp only [T, Fin.zero_eta, Fin.mk_one]; simp only [Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul]
         exact (mul_le_mul (by assumption) (hG _ _) (norm_nonneg _) zero_le_one).trans_eq
           (one_mul M))
    have hTpow : ∀ n : ℕ, 1 ≤ n → ∀ i j : Fin 2, ‖(T ^ n) i j‖ ≤ 2 ^ (n - 1) * M ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
          intro i j
          rcases eq_or_ne n 0 with rfl | hn0
          · simpa using hT i j
          · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Nat.add_sub_cancel]
            have hm0 := mul_le_mul (ih (Nat.pos_of_ne_zero hn0) i 0) (hT 0 j)
              (norm_nonneg _) (by positivity)
            have hm1 := mul_le_mul (ih (Nat.pos_of_ne_zero hn0) i 1) (hT 1 j)
              (norm_nonneg _) (by positivity)
            have hexp : 2 ^ (n - 1) * M ^ n * M + 2 ^ (n - 1) * M ^ n * M =
                2 ^ n * M ^ (n + 1) := by
              rw [pow_succ M n, ← two_mul, ← mul_assoc, ← mul_assoc, ← pow_succ' 2,
                Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]; ring
            exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul]; linarith)
    have h0 := hTpow m hm 0 0
    have h1 := hTpow m hm 1 1
    refine (norm_add_le ((T ^ m) 0 0) ((T ^ m) 1 1)).trans ?_
    have hexp : 2 ^ (m - 1) * M ^ m + 2 ^ (m - 1) * M ^ m = 2 ^ m * M ^ m := by
      rw [← two_mul, ← mul_assoc, ← pow_succ' 2, Nat.sub_add_cancel hm]
    linarith

/-- Integral representation of `smoothedEdgeCount` for Hermitian matrices. -/
theorem smoothedEdgeCount_eq_integral {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) :
    smoothedEdgeCount A E₁ E₂ η =
      (Real.pi)⁻¹ * ∫ E in E₁..E₂,
        ((A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹.trace).im := by
  rw [smoothedEdgeCount_eq_sum_arctan hA E₁ E₂ hη, ← Finset.mul_sum]; congr 1
  simp_rw [im_trace_inv_sub_smul_one_eq_sum hA _ hη.ne']
  let g : Fin N → ℝ → ℝ := fun j E ↦ η / ((hA.eigenvalues₀ ⟨j.val, by simp⟩ - E) ^ 2 + η ^ 2)
  have hg_cont (j : Fin N) : Continuous (g j) :=
    continuous_const.div (by fun_prop) fun _ ↦ by positivity
  have hint_sum : ∀ (s : Finset (Fin N)),
      Continuous (fun E ↦ ∑ j ∈ s, g j E) ∧
        ∫ E in E₁..E₂, ∑ j ∈ s, g j E = ∑ j ∈ s, ∫ E in E₁..E₂, g j E := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ⟨(hg_cont a).add ih.1,
          (intervalIntegral.integral_add ((hg_cont a).intervalIntegrable E₁ E₂)
            (ih.1.intervalIntegrable E₁ E₂)).trans (by rw [ih.2])⟩
  rw [(hint_sum Finset.univ).2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set lam : ℝ := hA.eigenvalues₀ ⟨j.val, by simp⟩
  have hderiv : ∀ E ∈ Set.uIcc E₁ E₂,
      HasDerivAt (fun x ↦ Real.arctan ((x - lam) / η)) (g j E) E := fun E _ ↦ by
    have h1 : HasDerivAt (fun x ↦ (x - lam) / η) (1 / η) E := by
      simpa only [sub_zero] using ((hasDerivAt_id' E).sub_const lam).div_const η
    have hc : HasDerivAt (fun x ↦ Real.arctan ((x - lam) / η))
        (1 / (1 + ((E - lam) / η) ^ 2) * (1 / η)) E := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_arctan ((E - lam) / η)).comp E h1
    refine hc.congr_deriv ?_
    have hden : (lam - E) ^ 2 + η ^ 2 ≠ 0 := by positivity
    dsimp only [g, lam]; field_simp [hη.ne', hden]; ring
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hg_cont j).intervalIntegrable E₁ E₂)).symm

/-- Exact FTC derivative of `s ↦ smoothedEdgeCount (cos s • A + sin s • G) E₁ E₂ η` at `θ`. -/
theorem hasDerivAt_smoothedEdgeCount_interp {N : ℕ} {A G : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hG : G.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) (θ : ℝ) :
    let M : Matrix (Fin N) (Fin N) ℂ := Real.cos θ • A + Real.sin θ • G
    let M' : Matrix (Fin N) (Fin N) ℂ := (-Real.sin θ) • A + Real.cos θ • G
    HasDerivAt (fun s : ℝ ↦ smoothedEdgeCount (Real.cos s • A + Real.sin s • G) E₁ E₂ η)
      ((-1 / Real.pi) *
        (((M - ((E₂ : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * M').trace -
         ((M - ((E₁ : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * M').trace).im) θ := by
  intro M M'
  let Mf : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s ↦ Real.cos s • A + Real.sin s • G
  let M'f : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s ↦ (-Real.sin s) • A + Real.cos s • G
  have hMf_herm (s : ℝ) : (Mf s).IsHermitian :=
    (hA.smul (by simp [IsSelfAdjoint])).add (hG.smul (by simp [IsSelfAdjoint]))
  let R : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ :=
    fun s E ↦ (Mf s - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹
  let F : ℝ → ℝ → ℝ := fun s E ↦ ((R s E).trace).im
  let F' : ℝ → ℝ → ℝ := fun s E ↦ -((R s E * M'f s * R s E).trace).im
  let trCLM : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
    (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap
  have hR_cont (s : ℝ) : Continuous (R s) :=
    continuous_iff_continuousAt.mpr fun E ↦ (hasDerivAt_resolvent_E (hMf_herm s) hη E).continuousAt
  have hF_diff (E s : ℝ) : HasDerivAt (fun u ↦ F u E) (F' s E) s := by
    have hM_d : HasDerivAt Mf (M'f s) s :=
      ((Real.hasDerivAt_cos s).smul_const A).add ((Real.hasDerivAt_sin s).smul_const G)
    have him : RCLike.im ((E : ℂ) + Complex.I * (η : ℂ)) ≠ 0 := by simpa using hη.ne'
    have hR_cont_s : ContinuousAt (fun u ↦ R u E) s := by
      have hc := (continuous_resolvent_hermPart (N := N) (z := (E : ℂ) + Complex.I * (η : ℂ))
        (by simpa using hη.ne')).continuousAt.comp hM_d.continuousAt
      have heq : (fun u ↦ (hermPart (Mf u) - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹) =
          fun u ↦ R u E := funext fun u ↦ by dsimp only [R]; rw [hermPart_eq_self (hMf_herm u)]
      exact heq ▸ hc
    have hR_mul_left (u : ℝ) : R u E * (Mf u - ((E : ℂ) + Complex.I * (η : ℂ)) • 1) = 1 :=
      Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp ((hMf_herm u).isUnit_sub_smul_one_of_im_ne_zero him))
    have hR_mul_right (u : ℝ) : (Mf u - ((E : ℂ) + Complex.I * (η : ℂ)) • 1) * R u E = 1 :=
      Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp ((hMf_herm u).isUnit_sub_smul_one_of_im_ne_zero him))
    have hres (u : ℝ) : R u E - R s E = -(R u E * (Mf u - Mf s) * R s E) := by
      have h1 : (Mf u - ((E : ℂ) + Complex.I * (η : ℂ)) • 1) -
          (Mf s - ((E : ℂ) + Complex.I * (η : ℂ)) • 1) = Mf u - Mf s := by abel
      calc R u E - R s E = R u E * 1 - 1 * R s E := by simp
        _ = R u E * ((Mf s - ((E : ℂ) + Complex.I * (η : ℂ)) • 1) * R s E) -
            (R u E * (Mf u - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)) * R s E := by
            rw [hR_mul_right s, hR_mul_left u]
        _ = -(R u E * (((Mf u - ((E : ℂ) + Complex.I * (η : ℂ)) • 1) -
            (Mf s - ((E : ℂ) + Complex.I * (η : ℂ)) • 1))) * R s E) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
        _ = -(R u E * (Mf u - Mf s) * R s E) := by rw [h1]
    have hR_d : HasDerivAt (fun u ↦ R u E) (-(R s E * M'f s * R s E)) s := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hslope_eq : slope (fun u ↦ R u E) s =
          fun u ↦ -(R u E * slope Mf s u * R s E) := funext fun u ↦ by
        simp only [slope_def_module, hres u, smul_neg, Matrix.mul_smul, Matrix.smul_mul]
      rw [hslope_eq]
      exact ((hR_cont_s.tendsto.mono_left nhdsWithin_le_nhds).mul
        (hasDerivAt_iff_tendsto_slope.mp hM_d) |>.mul tendsto_const_nhds).neg
    simpa [Function.comp_def, F, F', trCLM, map_neg] using
      (Complex.imCLM.comp trCLM).hasFDerivAt.comp_hasDerivAt s hR_d
  have hbound (E s : ℝ) : ‖F' s E‖ ≤ (N : ℝ) * (η⁻¹ * (‖A‖ + ‖G‖) * η⁻¹) := by
    have hR_op : ‖R s E‖ ≤ η⁻¹ := by
      simpa [R, abs_of_pos hη] using (hMf_herm s).l2_opNorm_inv_sub_smul_one_le
        (z := (E : ℂ) + Complex.I * (η : ℂ)) (by simpa using hη.ne')
    have hM'_op : ‖M'f s‖ ≤ ‖A‖ + ‖G‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_neg]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one s)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one s)
    have hRMR_op : ‖R s E * M'f s * R s E‖ ≤ η⁻¹ * (‖A‖ + ‖G‖) * η⁻¹ :=
      (norm_mul_le _ _).trans <| mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hR_op hM'_op (norm_nonneg _) (inv_nonneg.mpr hη.le)))
        hR_op (norm_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, show F' s E = -((R s E * M'f s * R s E).trace).im from rfl, abs_neg]
    refine (Complex.abs_im_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ ↦ η⁻¹ * (‖A‖ + ‖G‖) * η⁻¹) fun p _ ↦
      (Matrix.norm_apply_le_l2_opNorm _ p p).trans hRMR_op).trans_eq (by simp)
  have hF_cont (s : ℝ) : Continuous (F s) := (Complex.imCLM.comp trCLM).continuous.comp (hR_cont s)
  have hF'_cont : Continuous (F' θ) :=
    ((Complex.imCLM.comp trCLM).continuous.comp
      (((hR_cont θ).mul continuous_const).mul (hR_cont θ))).neg
  have hint := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (bound := fun _ ↦ (N : ℝ) * (η⁻¹ * (‖A‖ + ‖G‖) * η⁻¹))
    (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun s ↦ (hF_cont s).aestronglyMeasurable)
    ((hF_cont θ).intervalIntegrable E₁ E₂) hF'_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun E _ s _ ↦ hbound E s) intervalIntegrable_const
    (Filter.Eventually.of_forall fun E _ s _ ↦ hF_diff E s)).2
  have hftc : ∫ E in E₁..E₂, F' θ E = -(((R θ E₂ * M').trace - (R θ E₁ * M').trace).im) := by
    have hd (E : ℝ) : HasDerivAt (fun x : ℝ ↦ -(((R θ x * M').trace).im)) (F' θ E) E := by
      have h1 := hasDerivAt_im_trace_resolvent_mul_pow (B := M') (hMf_herm θ) hη 1 E
      simp only [pow_one, Nat.cast_one, one_mul] at h1
      exact h1.neg.congr_deriv (by simp only [F', M'f, M', R, Matrix.mul_assoc])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun E _ ↦ hd E)
      (hF'_cont.intervalIntegrable E₁ E₂), Complex.sub_im]; ring
  have hsc : (fun s : ℝ ↦ smoothedEdgeCount (Real.cos s • A + Real.sin s • G) E₁ E₂ η) =
      fun s ↦ (Real.pi)⁻¹ * ∫ E in E₁..E₂, F s E :=
    funext fun s ↦ smoothedEdgeCount_eq_integral (hMf_herm s) E₁ E₂ hη
  rw [hsc]; refine (hint.const_mul (Real.pi)⁻¹).congr_deriv ?_; rw [hftc]; ring

/-- Dimension-free `m`-th directional derivative bound for `smoothedEdgeCount` along a rank-2
elementary direction `B` given a uniform entry bound `M` on the resolvent at both endpoints. -/
theorem abs_iteratedDeriv_smoothedEdgeCount_le_of_entry_bound {N : ℕ}
    {Y B : Matrix (Fin N) (Fin N) ℂ} (hY : Y.IsHermitian) (hB : B.IsHermitian)
    {a j : Fin N} (hB_elem : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j)
    (E₁ E₂ : ℝ) {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M) {m : ℕ} (hm : 1 ≤ m) (t : ℝ)
    (hG₁ : ∀ u v, ‖(Y + t • B - ((E₁ : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u v‖ ≤ M)
    (hG₂ : ∀ u v, ‖(Y + t • B - ((E₂ : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u v‖ ≤ M) :
    |iteratedDeriv m (fun s : ℝ ↦ smoothedEdgeCount (Y + s • B) E₁ E₂ η) t| ≤
      ((m - 1).factorial : ℝ) * 2 ^ (m + 1) * M ^ m := by
  rw [iteratedDeriv_smoothedEdgeCount_eq_sub_trace_pow hY hB E₁ E₂ hη hm t, abs_mul]
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hcoeff : |(-1 : ℝ) ^ m * ((m - 1).factorial : ℝ) / Real.pi| ≤ ((m - 1).factorial : ℝ) := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos Real.pi_pos]
    exact div_le_self (Nat.cast_nonneg _) hpi
  have hsupp : ∀ p q, (p ≠ a ∨ q ≠ j) → (p ≠ j ∨ q ≠ a) → B p q = 0 :=
    hB_elem.elim (fun h ↦ h ▸ symmElementary_supp_of_ne)
      (fun h ↦ h ▸ skewHermitianElementary_supp_of_ne)
  have hBentry (u v : Fin N) : (u = a ∧ v = j) ∨ (u = j ∧ v = a) → ‖B u v‖ ≤ 1 := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases hB_elem with rfl | rfl <;>
      by_cases huv : u = v <;> simp [huv, Ne.symm, Matrix.symmElementary_self]
  have him : |((((Y + t • B - ((E₂ : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B) ^ m).trace -
      (((Y + t • B - ((E₁ : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B) ^ m).trace).im| ≤
      2 ^ (m + 1) * M ^ m := by
    refine (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    have hb2 := norm_trace_mul_rankTwo_pow_le_of_entry_bound hM hsupp
      (hBentry a j (Or.inl ⟨rfl, rfl⟩)) (hBentry j a (Or.inr ⟨rfl, rfl⟩)) hG₂ hm
    have hb1 := norm_trace_mul_rankTwo_pow_le_of_entry_bound hM hsupp
      (hBentry a j (Or.inl ⟨rfl, rfl⟩)) (hBentry j a (Or.inr ⟨rfl, rfl⟩)) hG₁ hm
    rw [pow_succ]; linarith
  calc _ ≤ ((m - 1).factorial : ℝ) * (2 ^ (m + 1) * M ^ m) :=
        mul_le_mul hcoeff him (abs_nonneg _) (Nat.cast_nonneg _)
    _ = ((m - 1).factorial : ℝ) * 2 ^ (m + 1) * M ^ m := by ring

end TraceBounds

end ProbabilityTheory
