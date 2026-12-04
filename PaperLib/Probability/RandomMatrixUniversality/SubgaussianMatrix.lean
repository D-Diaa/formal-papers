module

public import PaperLib.Probability.Concentration.HansonWright.Decoupling
public import PaperLib.Probability.RandomMatrix.QuadraticForm
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Complex Sub-Gaussian Matrix Concentration and Packing Bounds

Complex linear and quadratic (Hanson--Wright) sub-Gaussian tail inequalities, a volumetric
`1/4`-net packing lemma on the Euclidean unit ball, and operator-norm and leave-one-out
independence bounds for sub-Gaussian Hermitian Wigner matrices.

## Main declarations

* `ProbabilityTheory.indepFun_measureReal_and_le`: product-measure conditioning bound for
  independent measurable maps.
* `ProbabilityTheory.iIndepFun_re_im_sum`: joint independence of real and imaginary parts of
  mutually independent complex random variables with independent real/imaginary components.
* `ProbabilityTheory.measureReal_norm_sum_mul_ge_le_of_subgaussian`: complex sub-Gaussian linear
  combination tail inequality.
* `ProbabilityTheory.measureReal_norm_quadForm_sub_ge_le_of_subgaussian`: complex sub-Gaussian
  Hanson--Wright inequality via `2 × 2` realification.
* `ProbabilityTheory.exists_quarter_net_closedBall_complex`: volumetric `1/4`-net of size
  `≤ 9 ^ (2 * m)` in the unit ball of `EuclideanSpace ℂ (Fin m)`.
* `ProbabilityTheory.IsSubgaussianWignerMatrix`,
  `ProbabilityTheory.IsSubgaussianWignerMatrix.measureReal_l2_opNorm_gt_le`,
  `ProbabilityTheory.IsSubgaussianWignerMatrix.indepFun_minor_col`: sub-Gaussian Wigner matrix
  predicate, high-probability Euclidean operator-norm bound, and principal-minor/column
  independence.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Product-measure conditioning and joint real/imaginary independence -/

section Conditioning

/-- Conditioning bound on a joint event `{X ∈ A ∧ (X, Y) ∈ S}` for independent measurable maps
`X` and `Y`, proved directly via product-measure Tonelli integration. -/
theorem indepFun_measureReal_and_le {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    {S : Set (α × β)} (hS : MeasurableSet S) {A : Set α} (hA : MeasurableSet A)
    {p : ℝ} (hp : 0 ≤ p)
    (hcond : ∀ a ∈ A, P.real {ω | (a, Y ω) ∈ S} ≤ p) :
    P.real {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ S} ≤ p := by
  let E : Set (α × β) := (A ×ˢ Set.univ) ∩ S
  have hE : MeasurableSet E := (hA.prod MeasurableSet.univ).inter hS
  have hpre : {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ S} = (fun ω ↦ (X ω, Y ω)) ⁻¹' E := by
    ext ω; simp [E]
  have hmap : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hmeas_eq : P {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ S} = ((P.map X).prod (P.map Y)) E := by
    rw [hpre, ← Measure.map_apply (hX.prodMk hY) hE, hmap]
  have hle : ((P.map X).prod (P.map Y)) E ≤ ENNReal.ofReal p := by
    rw [Measure.prod_apply hE]
    calc ∫⁻ a, (P.map Y) (Prod.mk a ⁻¹' E) ∂(P.map X)
        ≤ ∫⁻ _, ENNReal.ofReal p ∂(P.map X) := by
          refine lintegral_mono fun a ↦ ?_
          by_cases ha : a ∈ A
          · have hsec : Prod.mk a ⁻¹' E = Prod.mk a ⁻¹' S := by
              ext b; simp [E, ha]
            have hsec_meas : MeasurableSet (Prod.mk a ⁻¹' S) := hS.preimage measurable_prodMk_left
            rw [hsec, Measure.map_apply hY hsec_meas]
            have hbound := hcond a ha
            rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
            exact ENNReal.ofReal_le_ofReal hbound
          · have hsec : Prod.mk a ⁻¹' E = ∅ := by ext b; simp [E, ha]
            rw [hsec, measure_empty]; exact zero_le
      _ = ENNReal.ofReal p * (P.map X) Set.univ := lintegral_const _
      _ = ENNReal.ofReal p := by
          rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ, mul_one]
  rw [measureReal_def, hmeas_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hp)

/-- Mutually independent complex random variables whose real and imaginary parts are pairwise
independent yield a jointly independent real family indexed by `ι ⊕ ι`. -/
theorem iIndepFun_re_im_sum {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℂ}
    (hindep : iIndepFun X P)
    (hre_im : ∀ i, IndepFun (fun ω ↦ (X i ω).re) (fun ω ↦ (X i ω).im) P) :
    iIndepFun (Sum.elim (fun i ω ↦ (X i ω).re) (fun i ω ↦ (X i ω).im)) P := by
  classical
  cases nonempty_fintype ι
  let Y : ι ⊕ ι → Ω → ℝ := Sum.elim (fun i ω ↦ (X i ω).re) (fun i ω ↦ (X i ω).im)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let sRe : ι → Set ℝ := fun i ↦ if Sum.inl i ∈ S then sets (Sum.inl i) else Set.univ
  let sIm : ι → Set ℝ := fun i ↦ if Sum.inr i ∈ S then sets (Sum.inr i) else Set.univ
  have hsRe : ∀ i, MeasurableSet (sRe i) := fun i ↦ by
    dsimp only [sRe]; split_ifs with h
    · exact hsets _ h
    · exact MeasurableSet.univ
  have hsIm : ∀ i, MeasurableSet (sIm i) := fun i ↦ by
    dsimp only [sIm]; split_ifs with h
    · exact hsets _ h
    · exact MeasurableSet.univ
  let cSet : ι → Set ℂ := fun i ↦ (Complex.re ⁻¹' sRe i) ∩ (Complex.im ⁻¹' sIm i)
  have hcSet : ∀ i, MeasurableSet (cSet i) := fun i ↦
    (Complex.measurable_re (hsRe i)).inter (Complex.measurable_im (hsIm i))
  have hinter : (⋂ u ∈ S, Y u ⁻¹' sets u) = ⋂ i ∈ (Finset.univ : Finset ι), X i ⁻¹' cSet i := by
    ext ω
    simp only [mem_iInter, mem_preimage, Finset.mem_univ, forall_true_left, cSet, mem_inter_iff,
      sRe, sIm]
    constructor
    · intro h i
      constructor
      · split_ifs with hi
        · exact h (Sum.inl i) hi
        · trivial
      · split_ifs with hi
        · exact h (Sum.inr i) hi
        · trivial
    · intro h u hu
      cases u with
      | inl i => simpa [Y, hu] using (h i).1
      | inr i => simpa [Y, hu] using (h i).2
  rw [hinter, hindep.measure_inter_preimage_eq_mul _ (fun i _ ↦ hcSet i)]
  have hfactor (i : ι) : P (X i ⁻¹' cSet i) =
      (if Sum.inl i ∈ S then P (Y (Sum.inl i) ⁻¹' sets (Sum.inl i)) else 1) *
      (if Sum.inr i ∈ S then P (Y (Sum.inr i) ⁻¹' sets (Sum.inr i)) else 1) := by
    have hpre_i : X i ⁻¹' cSet i =
        ((fun ω ↦ (X i ω).re) ⁻¹' sRe i) ∩ ((fun ω ↦ (X i ω).im) ⁻¹' sIm i) := by
      ext ω; rfl
    rw [hpre_i, (hre_im i).measure_inter_preimage_eq_mul _ _ (hsRe i) (hsIm i)]
    congr 1
    · dsimp only [sRe]; split_ifs with h
      · rfl
      · simp
    · dsimp only [sIm]; split_ifs with h
      · rfl
      · simp
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, ← Fintype.prod_sum_type
    (fun u : ι ⊕ ι ↦ if u ∈ S then P (Y u ⁻¹' sets u) else 1)]
  simp only [Finset.prod_ite_mem, Finset.univ_inter]
  rfl

end Conditioning

/-! ### Complex sub-Gaussian linear and quadratic concentration -/

section ComplexSubgaussian

private lemma norm_ge_imp_abs_re_or_im_ge {z : ℂ} {t : ℝ} (ht : 0 ≤ t) (hz : t ≤ ‖z‖) :
    t / Real.sqrt 2 ≤ |z.re| ∨ t / Real.sqrt 2 ≤ |z.im| := by
  by_contra h
  push Not at h
  have hre : z.re ^ 2 < (t / Real.sqrt 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ h.1 (abs_nonneg _) two_ne_zero
  have him : z.im ^ 2 < (t / Real.sqrt 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ h.2 (abs_nonneg _) two_ne_zero
  have hsq : t ^ 2 ≤ z.re ^ 2 + z.im ^ 2 := by
    have h1 := pow_le_pow_left₀ ht hz 2
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h1
  have hrhs : (t / Real.sqrt 2) ^ 2 + (t / Real.sqrt 2) ^ 2 = t ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; ring
  linarith

private lemma measureReal_abs_ge_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {c : ℝ≥0}
    (hZ : HasSubgaussianMGF Z c P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |Z ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  have hsub : {ω | t ≤ |Z ω|} ⊆ {ω | t ≤ Z ω} ∪ {ω | t ≤ (-Z) ω} := fun ω hω ↦ by
    simpa only [mem_ofPred_eq, mem_union, Pi.neg_apply, le_abs] using hω
  calc P.real {ω | t ≤ |Z ω|}
      ≤ P.real {ω | t ≤ Z ω} + P.real {ω | t ≤ (-Z) ω} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-t ^ 2 / (2 * (c : ℝ))) + Real.exp (-t ^ 2 / (2 * (c : ℝ))) :=
        add_le_add (hZ.measure_ge_le ht) (hZ.neg.measure_ge_le ht)
    _ = 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by ring

/-- **Complex sub-Gaussian linear tail bound.** For mutually independent complex entries with
independent `K`-sub-Gaussian real and imaginary parts, every deterministic linear combination
`∑ i, v i * X i` satisfies a sub-Gaussian tail bound with variance proxy `2 * K * ∑ ‖v i‖ ^ 2`. -/
theorem measureReal_norm_sum_mul_ge_le_of_subgaussian {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℂ} {K : ℝ≥0} (hindep : iIndepFun X P)
    (hre_im : ∀ i, IndepFun (fun ω ↦ (X i ω).re) (fun ω ↦ (X i ω).im) P)
    (hsubG_re : ∀ i, HasSubgaussianMGF (fun ω ↦ (X i ω).re) K P)
    (hsubG_im : ∀ i, HasSubgaussianMGF (fun ω ↦ (X i ω).im) K P)
    (v : ι → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i, v i * X i ω‖} ≤
      4 * Real.exp (-t ^ 2 / (4 * (K : ℝ) * ∑ i, ‖v i‖ ^ 2)) := by
  let Y : ι ⊕ ι → Ω → ℝ := Sum.elim (fun i ω ↦ (X i ω).re) (fun i ω ↦ (X i ω).im)
  have hY_ind : iIndepFun Y P := iIndepFun_re_im_sum hindep hre_im
  have hY_subG : ∀ u, HasSubgaussianMGF (Y u) K P := fun u ↦ by
    cases u with
    | inl i => exact hsubG_re i
    | inr i => exact hsubG_im i
  let cRe : ι ⊕ ι → ℝ := Sum.elim (fun i ↦ (v i).re) (fun i ↦ -(v i).im)
  let cIm : ι ⊕ ι → ℝ := Sum.elim (fun i ↦ (v i).im) (fun i ↦ (v i).re)
  let S : ℝ≥0 := ⟨∑ i, ‖v i‖ ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  have hsum_cRe : ∑ u : ι ⊕ ι, NNReal.mk (cRe u ^ 2) (sq_nonneg _) * K = S * K := by
    apply NNReal.eq
    simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk, ← Finset.sum_mul, S]
    congr 1
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [cRe, Sum.elim_inl, Sum.elim_inr, neg_sq]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
  have hsum_cIm : ∑ u : ι ⊕ ι, NNReal.mk (cIm u ^ 2) (sq_nonneg _) * K = S * K := by
    apply NNReal.eq
    simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk, ← Finset.sum_mul, S]
    congr 1
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [cIm, Sum.elim_inl, Sum.elim_inr]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, add_comm]
  have hRe_subG : HasSubgaussianMGF (fun ω ↦ (∑ i, v i * X i ω).re) (S * K) P := by
    rw [← hsum_cRe]
    have hfun : (fun ω ↦ (∑ i, v i * X i ω).re) = fun ω ↦ ∑ u : ι ⊕ ι, cRe u * Y u ω := by
      ext ω
      rw [Complex.re_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [cRe, Y, Complex.mul_re]; ring
    rw [hfun]
    exact HasSubgaussianMGF.sum_of_iIndepFun
      (hY_ind.comp (fun u x ↦ cRe u * x) fun _ ↦ by fun_prop)
      (fun u _ ↦ (hY_subG u).const_mul (cRe u))
  have hIm_subG : HasSubgaussianMGF (fun ω ↦ (∑ i, v i * X i ω).im) (S * K) P := by
    rw [← hsum_cIm]
    have hfun : (fun ω ↦ (∑ i, v i * X i ω).im) = fun ω ↦ ∑ u : ι ⊕ ι, cIm u * Y u ω := by
      ext ω
      rw [Complex.im_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [cIm, Y, Complex.mul_im]; ring
    rw [hfun]
    exact HasSubgaussianMGF.sum_of_iIndepFun
      (hY_ind.comp (fun u x ↦ cIm u * x) fun _ ↦ by fun_prop)
      (fun u _ ↦ (hY_subG u).const_mul (cIm u))
  have hsub : {ω | t ≤ ‖∑ i, v i * X i ω‖} ⊆
      {ω | t / Real.sqrt 2 ≤ |(∑ i, v i * X i ω).re|} ∪
      {ω | t / Real.sqrt 2 ≤ |(∑ i, v i * X i ω).im|} := fun ω hω ↦
    norm_ge_imp_abs_re_or_im_ge ht hω
  have ht2 : 0 ≤ t / Real.sqrt 2 := div_nonneg ht (Real.sqrt_nonneg _)
  have hexp : -(t / Real.sqrt 2) ^ 2 / (2 * ((S * K : ℝ≥0) : ℝ)) =
      -t ^ 2 / (4 * (K : ℝ) * ∑ i, ‖v i‖ ^ 2) := by
    rw [div_pow, Real.sq_sqrt zero_le_two, NNReal.coe_mul, neg_div, neg_div, div_div]
    congr 2
    rw [show (S : ℝ) = ∑ i, ‖v i‖ ^ 2 from rfl]
    ring
  calc P.real {ω | t ≤ ‖∑ i, v i * X i ω‖}
      ≤ P.real {ω | t / Real.sqrt 2 ≤ |(∑ i, v i * X i ω).re|} +
        P.real {ω | t / Real.sqrt 2 ≤ |(∑ i, v i * X i ω).im|} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ 2 * Real.exp (-(t / Real.sqrt 2) ^ 2 / (2 * ((S * K : ℝ≥0) : ℝ))) +
        2 * Real.exp (-(t / Real.sqrt 2) ^ 2 / (2 * ((S * K : ℝ≥0) : ℝ))) :=
        add_le_add (measureReal_abs_ge_le_of_hasSubgaussianMGF hRe_subG ht2)
          (measureReal_abs_ge_le_of_hasSubgaussianMGF hIm_subG ht2)
    _ = 4 * Real.exp (-t ^ 2 / (4 * (K : ℝ) * ∑ i, ‖v i‖ ^ 2)) := by rw [hexp]; ring

private lemma integral_eq_zero_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {c : ℝ≥0}
    (hZ : HasSubgaussianMGF Z c P) : ∫ ω, Z ω ∂P = 0 := by
  have hle_zero {W : Ω → ℝ} (hW : HasSubgaussianMGF W c P) : ∫ ω, W ω ∂P ≤ 0 := by
    have hW_int : Integrable W P := (hW.memLp 1).integrable le_rfl
    by_contra hpos
    push Not at hpos
    set μ := ∫ ω, W ω ∂P
    let t : ℝ := min (μ / (2 * ((c : ℝ) + 1))) (1 / ((c : ℝ) + 1))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    set u : ℝ := (c : ℝ) * t ^ 2 / 2
    have hu_nn : 0 ≤ u := by positivity
    have hu_le : u ≤ 1 / 2 := by
      have ht1 : t ≤ 1 / ((c : ℝ) + 1) := min_le_right _ _
      have hct : (c : ℝ) * t ≤ 1 := by
        calc (c : ℝ) * t ≤ (c : ℝ) * (1 / ((c : ℝ) + 1)) := by gcongr
          _ ≤ ((c : ℝ) + 1) * (1 / ((c : ℝ) + 1)) := by gcongr; linarith
          _ = 1 := mul_one_div_cancel (by positivity)
      have ht_le1 : t ≤ 1 :=
        ht1.trans (div_le_one_of_le₀ (by linarith [c.coe_nonneg]) (by positivity))
      dsimp only [u]; nlinarith [c.coe_nonneg]
    have hexp_le : Real.exp u ≤ 1 + 2 * u := by
      have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have h2 : (1 - u) * Real.exp u ≤ 1 := by
        calc (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u := by gcongr
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith
    have hmono : 1 + t * μ ≤ Real.exp u := by
      have hpt : ∀ ω, 1 + t * W ω ≤ Real.exp (t * W ω) := fun ω ↦ by
        linarith [Real.add_one_le_exp (t * W ω)]
      have hint : ∫ ω, (1 + t * W ω) ∂P ≤ ∫ ω, Real.exp (t * W ω) ∂P :=
        integral_mono ((integrable_const 1).add (hW_int.const_mul t))
          (hW.integrable_exp_mul t) hpt
      rw [integral_add (integrable_const 1) (hW_int.const_mul t), integral_const,
        probReal_univ, one_smul, integral_const_mul] at hint
      exact hint.trans (hW.mgf_le t)
    have hlt : 2 * u < t * μ := by
      have ht2 : t ≤ μ / (2 * ((c : ℝ) + 1)) := min_le_left _ _
      have hct2 : ((c : ℝ) + 1) * t ≤ μ / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((c : ℝ) + 1))).mp ht2
        linarith
      dsimp only [u]; nlinarith [c.coe_nonneg]
    linarith
  have h1 := hle_zero hZ
  have h2 := hle_zero hZ.neg
  simp only [Pi.neg_apply, integral_neg] at h2
  linarith

private def realifyRe {ι : Type*} (B : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (B.map Complex.re) (-(B.map Complex.im)) (B.map Complex.im) (B.map Complex.re)

private def realifyIm {ι : Type*} (B : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (B.map Complex.im) (B.map Complex.re) (-(B.map Complex.re)) (B.map Complex.im)

private lemma realify_toComplex_norm_eq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ (ι ⊕ ι)) :
    ‖(WithLp.toLp 2 (fun i ↦ (v.ofLp (Sum.inl i) : ℂ) +
      Complex.I * (v.ofLp (Sum.inr i) : ℂ)) : EuclideanSpace ℂ ι)‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

private lemma l2_opNorm_realifyRe_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : ‖realifyRe B‖ ≤ ‖B‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℝ) (realifyRe B)).opNorm_le_bound
    (norm_nonneg B) fun v ↦ ?_
  let w : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 fun i ↦ (v.ofLp (Sum.inl i) : ℂ) + Complex.I * (v.ofLp (Sum.inr i) : ℂ)
  have hw_re (x : ι) : (w.ofLp x).re = v.ofLp (Sum.inl x) := by simp [w]
  have hw_im (x : ι) : (w.ofLp x).im = v.ofLp (Sum.inr x) := by simp [w]
  have hmul : (WithLp.toLp 2 (fun i ↦
      (((Matrix.toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℝ) (realifyRe B) v).ofLp (Sum.inl i) : ℝ) : ℂ) +
      Complex.I * (((Matrix.toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℝ) (realifyRe B) v).ofLp
        (Sum.inr i) : ℝ) : ℂ)) :
      EuclideanSpace ℂ ι) = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B w := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, realifyRe, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.neg_apply]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.re_sum,
        hw_re, hw_im, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, mul_zero, zero_add, one_mul, Complex.im_sum,
        hw_re, hw_im, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
  calc ‖Matrix.toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℝ) (realifyRe B) v‖
      = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B w‖ := by rw [← hmul, realify_toComplex_norm_eq]
    _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ w
    _ = ‖B‖ * ‖v‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, realify_toComplex_norm_eq]

private lemma l2_opNorm_realifyIm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : ‖realifyIm B‖ ≤ ‖B‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℝ) (realifyIm B)).opNorm_le_bound
    (norm_nonneg B) fun v ↦ ?_
  let w : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 fun i ↦ (v.ofLp (Sum.inl i) : ℂ) + Complex.I * (v.ofLp (Sum.inr i) : ℂ)
  have hw_re (x : ι) : (w.ofLp x).re = v.ofLp (Sum.inl x) := by simp [w]
  have hw_im (x : ι) : (w.ofLp x).im = v.ofLp (Sum.inr x) := by simp [w]
  have hmul : (WithLp.toLp 2 (fun i ↦
      (((Matrix.toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℝ) (realifyIm B) v).ofLp (Sum.inl i) : ℝ) : ℂ) +
      Complex.I * (((Matrix.toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℝ) (realifyIm B) v).ofLp
        (Sum.inr i) : ℝ) : ℂ)) :
      EuclideanSpace ℂ ι) = (-Complex.I) • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B w := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, realifyIm,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.neg_apply]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.neg_re, Complex.I_re,
        Complex.neg_im, Complex.I_im, Complex.ofReal_im, Complex.im_sum, Complex.mul_im,
        zero_mul, mul_zero, neg_zero, sub_self, add_zero, zero_sub, hw_re, hw_im,
        ← Finset.sum_add_distrib]
      rw [neg_mul, one_mul, neg_neg]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.neg_im, Complex.I_im, Complex.ofReal_re, Complex.re_sum, Complex.mul_re,
        zero_mul, mul_zero, zero_add, one_mul, neg_mul, hw_re, hw_im,
        ← Finset.sum_add_distrib]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
  calc ‖Matrix.toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℝ) (realifyIm B) v‖
      = ‖(-Complex.I) • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B w‖ := by
          rw [← hmul, realify_toComplex_norm_eq]
    _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B w‖ := by
          rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ w
    _ = ‖B‖ * ‖v‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, realify_toComplex_norm_eq]

private lemma sum_sq_realifyRe {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) :
    ∑ u : ι ⊕ ι, ∑ v : ι ⊕ ι, realifyRe B u v ^ 2 = 2 * ∑ i : ι, ∑ j : ι, ‖B i j‖ ^ 2 := by
  simp only [Fintype.sum_sum_type, realifyRe, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.neg_apply,
    neg_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma sum_sq_realifyIm {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) :
    ∑ u : ι ⊕ ι, ∑ v : ι ⊕ ι, realifyIm B u v ^ 2 = 2 * ∑ i : ι, ∑ j : ι, ‖B i j‖ ^ 2 := by
  simp only [Fintype.sum_sum_type, realifyIm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.neg_apply,
    neg_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma re_star_dotProduct_mulVec_eq_quadForm {Ω ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℂ) (X : ι → Ω → ℂ) (ω : Ω) :
    (star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω)).re =
      quadForm (realifyRe B) (Sum.elim (fun i ω ↦ (X i ω).re) (fun i ω ↦ (X i ω).im)) ω := by
  rw [quadForm_def]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum,
    Complex.re_sum, Fintype.sum_sum_type, realifyRe, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.map_apply, Matrix.neg_apply, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.mul_re, Complex.mul_im]; ring

private lemma im_star_dotProduct_mulVec_eq_quadForm {Ω ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℂ) (X : ι → Ω → ℂ) (ω : Ω) :
    (star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω)).im =
      quadForm (realifyIm B) (Sum.elim (fun i ω ↦ (X i ω).re) (fun i ω ↦ (X i ω).im)) ω := by
  rw [quadForm_def]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum,
    Complex.im_sum, Fintype.sum_sum_type, realifyIm, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.map_apply, Matrix.neg_apply, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.mul_re, Complex.mul_im]; ring

/-- **Complex sub-Gaussian Hanson--Wright inequality** via `2 × 2` realification and the real
sub-Gaussian Hanson--Wright theorem. -/
theorem measureReal_norm_quadForm_sub_ge_le_of_subgaussian {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℂ} {K : ℝ≥0} (hindep : iIndepFun X P)
    (hre_im : ∀ i, IndepFun (fun ω ↦ (X i ω).re) (fun ω ↦ (X i ω).im) P)
    (hsubG_re : ∀ i, HasSubgaussianMGF (fun ω ↦ (X i ω).re) K P)
    (hsubG_im : ∀ i, HasSubgaussianMGF (fun ω ↦ (X i ω).im) K P)
    (B : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) -
        ∑ i, B i i * ((∫ ω', ‖X i ω'‖ ^ 2 ∂P : ℝ) : ℂ)‖} ≤
      4 * Real.exp (-t ^ 2 / (4 * (1024 * (K : ℝ) ^ 2 * (∑ i, ∑ j, ‖B i j‖ ^ 2) +
        8 * (K : ℝ) * ‖B‖ * t))) := by
  let Y : ι ⊕ ι → Ω → ℝ := Sum.elim (fun i ω ↦ (X i ω).re) (fun i ω ↦ (X i ω).im)
  have hY_ind : iIndepFun Y P := iIndepFun_re_im_sum hindep hre_im
  have hY_subG : ∀ u, HasSubgaussianMGF (Y u) K P := fun u ↦ by
    cases u with
    | inl i => exact hsubG_re i
    | inr i => exact hsubG_im i
  have hX_mem2 (i : ι) : MemLp (X i) 2 P := by
    have h1 : MemLp (fun ω ↦ ((X i ω).re : ℂ)) 2 P := ((hsubG_re i).memLp 2).ofReal
    have h2 : MemLp (fun ω ↦ Complex.I * ((X i ω).im : ℂ)) 2 P :=
      (((hsubG_im i).memLp 2).ofReal).const_mul Complex.I
    refine (h1.add h2).ae_eq (.of_forall fun ω ↦ ?_)
    rw [Pi.add_apply, mul_comm Complex.I, Complex.re_add_im]
  have hX_mean (i : ι) : ∫ ω, X i ω ∂P = 0 := by
    have hX_int : Integrable (X i) P := (hX_mem2 i).integrable one_le_two
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hX_int]
      simpa only [Complex.reCLM_apply, Complex.zero_re] using
        integral_eq_zero_of_hasSubgaussianMGF (hsubG_re i)
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hX_int]
      simpa only [Complex.imCLM_apply, Complex.zero_im] using
        integral_eq_zero_of_hasSubgaussianMGF (hsubG_im i)
  have hQ_int : Integrable (fun ω ↦ star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω)) P :=
    integrable_star_dotProduct_mulVec hX_mem2 B
  have hQ_mean : ∫ ω, star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) ∂P =
      ∑ i, B i i * ((∫ ω', ‖X i ω'‖ ^ 2 ∂P : ℝ) : ℂ) :=
    integral_star_dotProduct_mulVec_of_indepFun hX_mem2 hX_mean
      (fun _ _ hij ↦ hindep.indepFun hij) B
  have hre_diff (ω : Ω) :
      (star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) -
          ∑ i, B i i * ((∫ ω', ‖X i ω'‖ ^ 2 ∂P : ℝ) : ℂ)).re =
        quadForm (realifyRe B) Y ω - ∫ ω', quadForm (realifyRe B) Y ω' ∂P := by
    have hre_int := Complex.reCLM.integral_comp_comm hQ_int
    simp only [Complex.reCLM_apply] at hre_int
    rw [Complex.sub_re, ← hQ_mean, ← hre_int, re_star_dotProduct_mulVec_eq_quadForm]
    congr 1
    exact integral_congr_ae (.of_forall fun ω' ↦ re_star_dotProduct_mulVec_eq_quadForm B X ω')
  have him_diff (ω : Ω) :
      (star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) -
          ∑ i, B i i * ((∫ ω', ‖X i ω'‖ ^ 2 ∂P : ℝ) : ℂ)).im =
        quadForm (realifyIm B) Y ω - ∫ ω', quadForm (realifyIm B) Y ω' ∂P := by
    have him_int := Complex.imCLM.integral_comp_comm hQ_int
    simp only [Complex.imCLM_apply] at him_int
    rw [Complex.sub_im, ← hQ_mean, ← him_int, im_star_dotProduct_mulVec_eq_quadForm]
    congr 1
    exact integral_congr_ae (.of_forall fun ω' ↦ im_star_dotProduct_mulVec_eq_quadForm B X ω')
  have ht2 : 0 ≤ t / Real.sqrt 2 := div_nonneg ht (Real.sqrt_nonneg _)
  have hsub : {ω | t ≤ ‖star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) -
        ∑ i, B i i * ((∫ ω', ‖X i ω'‖ ^ 2 ∂P : ℝ) : ℂ)‖} ⊆
      {ω | t / Real.sqrt 2 ≤ |quadForm (realifyRe B) Y ω -
        ∫ ω', quadForm (realifyRe B) Y ω' ∂P|} ∪
      {ω | t / Real.sqrt 2 ≤ |quadForm (realifyIm B) Y ω -
        ∫ ω', quadForm (realifyIm B) Y ω' ∂P|} := by
    intro ω hω
    simpa only [mem_ofPred_eq, mem_union, hre_diff ω, him_diff ω] using
      norm_ge_imp_abs_re_or_im_ge ht hω
  have hexp_le {M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
      (hF : ∑ u, ∑ v, M u v ^ 2 = 2 * ∑ i, ∑ j, ‖B i j‖ ^ 2) (hOp : ‖M‖ ≤ ‖B‖) :
      Real.exp (-(t / Real.sqrt 2) ^ 2 /
          (2 * (512 * (K : ℝ) ^ 2 * (∑ u, ∑ v, M u v ^ 2) +
            8 * (K : ℝ) * ‖M‖ * (t / Real.sqrt 2)))) ≤
        Real.exp (-t ^ 2 / (4 * (1024 * (K : ℝ) ^ 2 * (∑ i, ∑ j, ‖B i j‖ ^ 2) +
          8 * (K : ℝ) * ‖B‖ * t))) := by
    refine Real.exp_le_exp.mpr ?_
    rw [hF, div_pow, Real.sq_sqrt zero_le_two]
    set D₁ := 1024 * (K : ℝ) ^ 2 * (∑ i, ∑ j, ‖B i j‖ ^ 2) + 8 * (K : ℝ) * ‖M‖ * (t / Real.sqrt 2)
    set D₂ := 1024 * (K : ℝ) ^ 2 * (∑ i, ∑ j, ‖B i j‖ ^ 2) + 8 * (K : ℝ) * ‖B‖ * t
    have hrewrite : -(t ^ 2 / 2) / (2 * (512 * (K : ℝ) ^ 2 * (2 * ∑ i, ∑ j, ‖B i j‖ ^ 2) +
        8 * (K : ℝ) * ‖M‖ * (t / Real.sqrt 2))) = -t ^ 2 / (4 * D₁) := by
      rw [neg_div, neg_div, div_div]; congr 2; dsimp only [D₁]; ring
    rw [hrewrite]
    have hD1_nonneg : 0 ≤ D₁ := by
      dsimp only [D₁]
      exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity)
    have ht_div_le : t / Real.sqrt 2 ≤ t := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact div_le_self ht h1
    have hD1_le_D2 : D₁ ≤ D₂ := by
      dsimp only [D₁, D₂]
      gcongr
    by_cases hD1 : D₁ = 0
    · have hK_or : (K : ℝ) = 0 ∨ ∑ i, ∑ j, ‖B i j‖ ^ 2 = 0 := by
        have hsum_nn : 0 ≤ ∑ i, ∑ j, ‖B i j‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hterm1 : 1024 * (K : ℝ) ^ 2 * (∑ i, ∑ j, ‖B i j‖ ^ 2) = 0 := by
          have hterm1_nn : 0 ≤ 1024 * (K : ℝ) ^ 2 * (∑ i, ∑ j, ‖B i j‖ ^ 2) := by positivity
          have hterm2 : 0 ≤ 8 * (K : ℝ) * ‖M‖ * (t / Real.sqrt 2) := by positivity
          dsimp only [D₁] at hD1; linarith
        rcases mul_eq_zero.mp hterm1 with h1 | h2
        · left; nlinarith [K.coe_nonneg]
        · exact Or.inr h2
      have hD2 : D₂ = 0 := by
        rcases hK_or with hK0 | hB0
        · simp [D₂, hK0]
        · have hBij : ∀ i j, B i j = 0 := fun i j ↦ by
            have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
              Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖B i j‖)).mp hB0 i (Finset.mem_univ i)
            have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖B i j‖)).mp h1 j
              (Finset.mem_univ j)
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
          have hB_eq : B = 0 := Matrix.ext hBij
          simp [D₂, hB_eq]
      simp [hD1, hD2]
    · have hD1_pos : 0 < D₁ := lt_of_le_of_ne hD1_nonneg (Ne.symm hD1)
      have hD2_pos : 0 < D₂ := hD1_pos.trans_le hD1_le_D2
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
  calc P.real {ω | t ≤ ‖star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) -
          ∑ i, B i i * ((∫ ω', ‖X i ω'‖ ^ 2 ∂P : ℝ) : ℂ)‖}
      ≤ P.real {ω | t / Real.sqrt 2 ≤
            |quadForm (realifyRe B) Y ω - ∫ ω', quadForm (realifyRe B) Y ω' ∂P|} +
        P.real {ω | t / Real.sqrt 2 ≤
            |quadForm (realifyIm B) Y ω - ∫ ω', quadForm (realifyIm B) Y ω' ∂P|} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ 2 * Real.exp (-(t / Real.sqrt 2) ^ 2 /
          (2 * (512 * (K : ℝ) ^ 2 * (∑ u, ∑ v, realifyRe B u v ^ 2) +
            8 * (K : ℝ) * ‖realifyRe B‖ * (t / Real.sqrt 2)))) +
        2 * Real.exp (-(t / Real.sqrt 2) ^ 2 /
          (2 * (512 * (K : ℝ) ^ 2 * (∑ u, ∑ v, realifyIm B u v ^ 2) +
            8 * (K : ℝ) * ‖realifyIm B‖ * (t / Real.sqrt 2)))) :=
        add_le_add (hY_ind.measureReal_abs_quadForm_sub_integral_ge_le hY_subG (realifyRe B) ht2)
          (hY_ind.measureReal_abs_quadForm_sub_integral_ge_le hY_subG (realifyIm B) ht2)
    _ ≤ 2 * Real.exp (-t ^ 2 / (4 * (1024 * (K : ℝ) ^ 2 * (∑ i, ∑ j, ‖B i j‖ ^ 2) +
          8 * (K : ℝ) * ‖B‖ * t))) +
        2 * Real.exp (-t ^ 2 / (4 * (1024 * (K : ℝ) ^ 2 * (∑ i, ∑ j, ‖B i j‖ ^ 2) +
          8 * (K : ℝ) * ‖B‖ * t))) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hexp_le (sum_sq_realifyRe B) (l2_opNorm_realifyRe_le B))
            zero_le_two)
          (mul_le_mul_of_nonneg_left (hexp_le (sum_sq_realifyIm B) (l2_opNorm_realifyIm_le B))
            zero_le_two)
    _ = 4 * Real.exp (-t ^ 2 / (4 * (1024 * (K : ℝ) ^ 2 * (∑ i, ∑ j, ‖B i j‖ ^ 2) +
          8 * (K : ℝ) * ‖B‖ * t))) := by ring

end ComplexSubgaussian

/-! ### Volumetric `1/4`-net packing lemma -/

section QuarterNet

private lemma card_separated_le_nine_pow {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hball : ∀ x ∈ S, ‖x‖ ≤ 1)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 4 : ℝ) < ‖x - y‖) :
    S.card ≤ 9 ^ d := by
  rcases eq_or_ne d 0 with rfl | hd
  · by_cases hS : S.card ≤ 1
    · simpa using hS
    · exfalso
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hS)
      exact hxy (Subsingleton.elim x y)
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    have hdisj : Set.PairwiseDisjoint (S : Set (EuclideanSpace ℝ (Fin d)))
        fun x ↦ Metric.ball x (1 / 8 : ℝ) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro z hzx hzy
      rw [Metric.mem_ball, dist_eq_norm] at hzx hzy
      have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
      rw [norm_sub_rev x z] at htri
      linarith [hsep x hx y hy hxy]
    have hsub : (⋃ x ∈ S, Metric.ball x (1 / 8 : ℝ)) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d))
        (9 / 8 : ℝ) := by
      intro z hz
      simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, sub_zero] at hz ⊢
      rcases hz with ⟨x, hx, hzx⟩
      have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - x) x
      linarith [hball x hx]
    have hvol_le : ∑ x ∈ S, volume (Metric.ball x (1 / 8 : ℝ)) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (9 / 8 : ℝ)) := by
      rw [← measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet]
      exact measure_mono hsub
    have hc_pos : 0 < √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) :=
      div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) (Real.Gamma_pos_of_pos (by positivity))
    simp only [EuclideanSpace.volume_ball, Fintype.card_fin, Finset.sum_const,
      nsmul_eq_mul] at hvol_le
    have hvol_r := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      hvol_le
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 8),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 8),
      ENNReal.toReal_ofReal hc_pos.le] at hvol_r
    rw [show (9 / 8 : ℝ) = 9 * (1 / 8) by norm_num, mul_pow, mul_assoc] at hvol_r
    have hfac_pos : 0 < (1 / 8 : ℝ) ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) :=
      mul_pos (pow_pos (by norm_num) d) hc_pos
    have hcard_r : (S.card : ℝ) ≤ (9 : ℝ) ^ d := le_of_mul_le_mul_right hvol_r hfac_pos
    exact_mod_cast hcard_r

private lemma exists_quarter_net_closedBall_real (d : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card ≤ 9 ^ d ∧
      (∀ x ∈ S, ‖x‖ ≤ 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 4 := by
  let P : Finset (EuclideanSpace ℝ (Fin d)) → Prop := fun S ↦
    (∀ x ∈ S, ‖x‖ ≤ 1) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 4 : ℝ) < ‖x - y‖)
  suffices h : ∀ n : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin d)), P S → 9 ^ d - S.card ≤ n →
      ∃ T : Finset (EuclideanSpace ℝ (Fin d)), T.card ≤ 9 ^ d ∧ (∀ x ∈ T, ‖x‖ ≤ 1) ∧
        ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 → ∃ y ∈ T, ‖x - y‖ ≤ 1 / 4 by
    exact h (9 ^ d) ∅ ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩ (by simp)
  intro n
  induction n with
  | zero =>
    intro S hS hrem
    have hcard_le : S.card ≤ 9 ^ d := card_separated_le_nine_pow S hS.1 hS.2
    refine ⟨S, hcard_le, hS.1, fun x hx ↦ ?_⟩
    by_contra hfar
    push Not at hfar
    have hx_not_mem : x ∉ S := fun hxS ↦ by
      have h0 := hfar x hxS; simp at h0; norm_num at h0
    let S' := insert x S
    have hS' : P S' := by
      refine ⟨fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_⟩
      · rcases Finset.mem_insert.mp hu with rfl | huS
        · exact hx
        · exact hS.1 u huS
      · rcases Finset.mem_insert.mp hu with rfl | huS <;>
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact absurd rfl huv
        · exact hfar v hvS
        · rw [norm_sub_rev]; exact hfar u huS
        · exact hS.2 u huS v hvS huv
    have hcard' := card_separated_le_nine_pow S' hS'.1 hS'.2
    rw [Finset.card_insert_of_notMem hx_not_mem] at hcard'
    omega
  | succ k ih =>
    intro S hS hrem
    by_cases hcov : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 4
    · exact ⟨S, card_separated_le_nine_pow S hS.1 hS.2, hS.1, hcov⟩
    · push Not at hcov
      rcases hcov with ⟨x, hx, hfar⟩
      have hx_not_mem : x ∉ S := fun hxS ↦ by
        have h0 := hfar x hxS; simp at h0; norm_num at h0
      let S' := insert x S
      have hS' : P S' := by
        refine ⟨fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_⟩
        · rcases Finset.mem_insert.mp hu with rfl | huS
          · exact hx
          · exact hS.1 u huS
        · rcases Finset.mem_insert.mp hu with rfl | huS <;>
          rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact absurd rfl huv
          · exact hfar v hvS
          · rw [norm_sub_rev]; exact hfar u huS
          · exact hS.2 u huS v hvS huv
      have hcard' := card_separated_le_nine_pow S' hS'.1 hS'.2
      rw [Finset.card_insert_of_notMem hx_not_mem] at hcard'
      exact ih S' hS' (by rw [Finset.card_insert_of_notMem hx_not_mem]; omega)

/-- Volumetric `1/4`-net of cardinality at most `9 ^ (2 * m)` in the closed unit ball of
`EuclideanSpace ℂ (Fin m)`. -/
theorem exists_quarter_net_closedBall_complex (m : ℕ) :
    ∃ S : Finset (EuclideanSpace ℂ (Fin m)), S.card ≤ 9 ^ (2 * m) ∧
      (∀ x ∈ S, ‖x‖ ≤ 1) ∧
      ∀ x : EuclideanSpace ℂ (Fin m), ‖x‖ ≤ 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 4 := by
  classical
  obtain ⟨S₀, hcard, hball, hcov⟩ := exists_quarter_net_closedBall_real (2 * m)
  let φ : EuclideanSpace ℝ (Fin (2 * m)) → EuclideanSpace ℂ (Fin m) := fun v ↦
    WithLp.toLp 2 fun i ↦
      (v.ofLp ⟨i.val, by omega⟩ : ℂ) + Complex.I * (v.ofLp ⟨m + i.val, by omega⟩ : ℂ)
  let ψ : EuclideanSpace ℂ (Fin m) → EuclideanSpace ℝ (Fin (2 * m)) := fun w ↦
    WithLp.toLp 2 fun j ↦ if h : j.val < m then (w.ofLp ⟨j.val, h⟩).re
      else (w.ofLp ⟨j.val - m, by omega⟩).im
  have hφ_sub (u v : EuclideanSpace ℝ (Fin (2 * m))) : φ (u - v) = φ u - φ v := by
    apply WithLp.ofLp_injective 2; ext i; simp [φ]; ring
  have hφ_norm (v : EuclideanSpace ℝ (Fin (2 * m))) : ‖φ v‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsplit : ∑ j : Fin (2 * m), ‖v.ofLp j‖ ^ 2 =
        ∑ i : Fin m, (v.ofLp ⟨i.val, by omega⟩ ^ 2 + v.ofLp ⟨m + i.val, by omega⟩ ^ 2) := by
      rw [Finset.sum_add_distrib]
      have hcast : ∑ j : Fin (2 * m), ‖v.ofLp j‖ ^ 2 =
          ∑ j : Fin (m + m), v.ofLp (j.cast (by omega)) ^ 2 := by
        refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun j ↦ ?_
        simp [Real.norm_eq_abs, sq_abs]
      rw [hcast, Fin.sum_univ_add]
      congr 1
    rw [hsplit]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [φ]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hφψ (w : EuclideanSpace ℂ (Fin m)) : φ (ψ w) = w := by
    apply WithLp.ofLp_injective 2; ext i
    have hlt : i.val < m := i.isLt
    have hge : ¬ (m + i.val < m) := by omega
    simp only [φ, ψ, hlt, dite_true, hge, dite_false, Nat.add_sub_cancel_left]
    rw [mul_comm Complex.I, Complex.re_add_im]
  refine ⟨S₀.image φ, Finset.card_image_le.trans hcard, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    rw [hφ_norm]; exact hball v hv
  · have hψ_norm : ‖ψ x‖ ≤ 1 := by rw [← hφ_norm, hφψ]; exact hx
    obtain ⟨v, hv, hdist⟩ := hcov (ψ x) hψ_norm
    refine ⟨φ v, Finset.mem_image_of_mem φ hv, ?_⟩
    rw [← hφψ x, ← hφ_sub, hφ_norm]; exact hdist

end QuarterNet

/-! ### Sub-Gaussian Wigner matrices: operator norm and minor independence -/

section SubgaussianWigner

/-- Sub-Gaussian Hermitian Wigner matrix predicate with variance proxy `K : ℝ≥0` and off-diagonal
row-variance defect parameter `c_v : ℝ`. Covers standard Wigner matrices, entrywise hybrids,
one-entry-zeroed matrices, and `(N - 1) × (N - 1)` principal minors simultaneously. -/
def IsSubgaussianWignerMatrix {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (A : Ω → Matrix (Fin m) (Fin m) ℂ) (P : Measure Ω) (K : ℝ≥0) (c_v : ℝ) : Prop :=
  (∀ ω, (A ω).IsHermitian) ∧
  (∀ i j : Fin m, Measurable fun ω ↦ A ω i j) ∧
  iIndepFun (fun p : {ij : Fin m × Fin m // ij.1 ≤ ij.2} ↦ fun ω ↦ A ω p.1.1 p.1.2) P ∧
  (∀ i j : Fin m, i < j → IndepFun (fun ω ↦ (A ω i j).re) (fun ω ↦ (A ω i j).im) P) ∧
  (∀ i j : Fin m, i ≤ j → HasSubgaussianMGF (fun ω ↦ (A ω i j).re) K P) ∧
  (∀ i j : Fin m, i ≤ j → HasSubgaussianMGF (fun ω ↦ (A ω i j).im) K P) ∧
  (∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |∫ ω, ‖A ω i j‖ ^ 2 ∂P - (m : ℝ)⁻¹| ≤ c_v / m)

/-- Definitional expansion of `ProbabilityTheory.IsSubgaussianWignerMatrix`. -/
theorem isSubgaussianWignerMatrix_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (A : Ω → Matrix (Fin m) (Fin m) ℂ) (P : Measure Ω) (K : ℝ≥0) (c_v : ℝ) :
    IsSubgaussianWignerMatrix A P K c_v ↔
      (∀ ω, (A ω).IsHermitian) ∧
      (∀ i j : Fin m, Measurable fun ω ↦ A ω i j) ∧
      iIndepFun (fun p : {ij : Fin m × Fin m // ij.1 ≤ ij.2} ↦ fun ω ↦ A ω p.1.1 p.1.2) P ∧
      (∀ i j : Fin m, i < j → IndepFun (fun ω ↦ (A ω i j).re) (fun ω ↦ (A ω i j).im) P) ∧
      (∀ i j : Fin m, i ≤ j → HasSubgaussianMGF (fun ω ↦ (A ω i j).re) K P) ∧
      (∀ i j : Fin m, i ≤ j → HasSubgaussianMGF (fun ω ↦ (A ω i j).im) K P) ∧
      (∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |∫ ω, ‖A ω i j‖ ^ 2 ∂P - (m : ℝ)⁻¹| ≤ c_v / m) :=
  Iff.rfl

private lemma hermitian_l2_opNorm_le_two_mul_sup_net {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) {S : Finset (EuclideanSpace ℂ (Fin m))}
    (hball : ∀ y ∈ S, ‖y‖ ≤ 1)
    (hcov : ∀ x : EuclideanSpace ℂ (Fin m), ‖x‖ ≤ 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 4)
    {M : ℝ} (hM : ∀ y ∈ S, |(star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)).re| ≤ M) :
    ‖A‖ ≤ 2 * M := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hA0 : A = 0 := Matrix.ext fun i _ ↦ Fin.elim0 i
    rw [hA0, norm_zero]
    obtain ⟨y, hy, _⟩ := hcov 0 (by simp)
    have h0 := hM y hy
    simp only [hA0, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, abs_zero] at h0
    linarith
  · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    have hM_nn : 0 ≤ M := by
      obtain ⟨y, hy, _⟩ := hcov 0 (by simp)
      exact (abs_nonneg _).trans (hM y hy)
    have hhalf : ‖hA.eigenvalues‖ ≤ M + (1 / 2 : ℝ) * ‖A‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
      let x : EuclideanSpace ℂ (Fin m) := hA.eigenvectorBasis k
      have hx_norm : ‖x‖ = 1 := hA.eigenvectorBasis.norm_eq_one k
      obtain ⟨y, hyS, hxy⟩ := hcov x hx_norm.le
      have hx_quad : star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = (hA.eigenvalues k : ℂ) := by
        have heig : A *ᵥ x.ofLp = (hA.eigenvalues k : ℂ) • x.ofLp := by
          simpa [x, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis k
        rw [heig, dotProduct_smul, smul_eq_mul]
        have hunit : star x.ofLp ⬝ᵥ x.ofLp = 1 := by
          have h1 : ⟪x, x⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, hx_norm]; norm_num
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
          exact h1
        rw [hunit, mul_one]
      let T := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) A
      have hdiff : star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) - star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) =
          ⟪x - y, T x⟫_ℂ + ⟪y, T (x - y)⟫_ℂ := by
        have hinner (u v : EuclideanSpace ℂ (Fin m)) :
            ⟪u, T v⟫_ℂ = star u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
          simp [T, PiLp.inner_apply, dotProduct, mul_comm]
        rw [inner_sub_left, map_sub, inner_sub_right, hinner x x, hinner y x, hinner y y]
        ring
      have hnorm_diff : ‖star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) - star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)‖ ≤
          (1 / 2 : ℝ) * ‖A‖ := by
        rw [hdiff]
        calc ‖⟪x - y, T x⟫_ℂ + ⟪y, T (x - y)⟫_ℂ‖
            ≤ ‖⟪x - y, T x⟫_ℂ‖ + ‖⟪y, T (x - y)⟫_ℂ‖ := norm_add_le _ _
          _ ≤ ‖x - y‖ * ‖T x‖ + ‖y‖ * ‖T (x - y)‖ :=
              add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
          _ ≤ ‖x - y‖ * (‖T‖ * ‖x‖) + ‖y‖ * (‖T‖ * ‖x - y‖) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T x) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T (x - y))
                  (norm_nonneg _))
          _ = ‖x - y‖ * (‖A‖ * 1) + ‖y‖ * (‖A‖ * ‖x - y‖) := by
              rw [show ‖T‖ = ‖A‖ from Matrix.l2_opNorm_toEuclideanCLM A, hx_norm]
          _ ≤ (1 / 4) * (‖A‖ * 1) + 1 * (‖A‖ * (1 / 4)) := by
              gcongr; exact hball y hyS
          _ = (1 / 2 : ℝ) * ‖A‖ := by ring
      have hre_diff :
          |hA.eigenvalues k - (star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)).re| ≤ (1 / 2 : ℝ) * ‖A‖ := by
        have h1 : hA.eigenvalues k - (star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)).re =
            (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) - star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)).re := by
          rw [Complex.sub_re, hx_quad, Complex.ofReal_re]
        rw [h1]
        exact (Complex.abs_re_le_norm _).trans hnorm_diff
      rw [Real.norm_eq_abs]
      have htri : |hA.eigenvalues k| ≤
          |hA.eigenvalues k - (star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)).re| +
          |(star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)).re| := by
        simpa [sub_add_cancel] using abs_add_le
          (hA.eigenvalues k - (star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)).re)
          (star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)).re
      linarith [hM y hyS]
    rw [← hA.l2_opNorm_eq_norm_eigenvalues] at hhalf
    linarith

private lemma sum_filter_diag {m : ℕ} (f : Fin m → Fin m → ℝ) :
    ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 = p.2), f p.1 p.2 =
      ∑ i : Fin m, f i i := by
  refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Prod.ext h (h1.symm.trans (h.trans h2))
  · intro i _; exact ⟨(i, i), by simp, rfl⟩
  · rintro ⟨i, j⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; subst h; rfl

private lemma sum_fin_prod_eq_diag_add_two_mul_lt {m : ℕ} (f : Fin m → Fin m → ℝ)
    (hsym : ∀ i j, f j i = f i j) :
    ∑ i : Fin m, ∑ j : Fin m, f i j =
      (∑ i : Fin m, f i i) +
      2 * ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2), f p.1 p.2 := by
  rw [← Fintype.sum_prod_type' f,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m × Fin m))
      (fun p ↦ p.1 = p.2), sum_filter_diag]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun p : Fin m × Fin m ↦ ¬p.1 = p.2)) (fun p ↦ p.1 < p.2)]
  have hlt_eq : (Finset.univ.filter (fun p : Fin m × Fin m ↦ ¬p.1 = p.2)).filter
      (fun p ↦ p.1 < p.2) = Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2) := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩
  have hgt_eq : (Finset.univ.filter (fun p : Fin m × Fin m ↦ ¬p.1 = p.2)).filter
      (fun p ↦ ¬p.1 < p.2) = Finset.univ.filter (fun p : Fin m × Fin m ↦ p.2 < p.1) := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, hnot⟩ ↦ lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hne),
      fun h ↦ ⟨ne_of_gt h, not_lt.mpr h.le⟩⟩
  rw [hlt_eq, hgt_eq]
  have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.2 < p.1), f p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun ⟨i, j⟩ h ↦ by simpa using h)
      (fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
      (fun ⟨i, j⟩ h ↦ ⟨(j, i), by simpa using h, rfl⟩)
      (fun ⟨i, j⟩ _ ↦ hsym j i)
  rw [hswap, two_mul]

private lemma sum_upperTri_eq_diag_add_lt {m : ℕ} (g : Fin m → Fin m → ℝ) :
    ∑ p : {ij : Fin m × Fin m // ij.1 ≤ ij.2}, g p.1.1 p.1.2 =
      (∑ i : Fin m, g i i) +
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2), g p.1 p.2 := by
  have hsub : ∑ p : {ij : Fin m × Fin m // ij.1 ≤ ij.2}, g p.1.1 p.1.2 =
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 ≤ p.2), g p.1 p.2 :=
    Finset.sum_bij (fun p _ ↦ p.1)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≤ p.2)) (fun p ↦ p.1 = p.2)]
  have heq_f : (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≤ p.2)).filter
      (fun p ↦ p.1 = p.2) = Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 = p.2) := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩
  have hlt_f : (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≤ p.2)).filter
      (fun p ↦ ¬p.1 = p.2) = Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2) := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne, fun h ↦ ⟨h.le, ne_of_lt h⟩⟩
  rw [heq_f, hlt_f, sum_filter_diag]

private lemma re_hermitian_quadForm_eq_upperTri_sum {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (y : Fin m → ℂ) :
    (star y ⬝ᵥ (A *ᵥ y)).re =
      ∑ p : {ij : Fin m × Fin m // ij.1 ≤ ij.2},
        (if p.1.1 = p.1.2 then (‖y p.1.1‖ ^ 2) * (A p.1.1 p.1.2).re
          else 2 * ((star (y p.1.1) * y p.1.2).re * (A p.1.1 p.1.2).re -
            (star (y p.1.1) * y p.1.2).im * (A p.1.1 p.1.2).im)) := by
  have hdiag_im (i : Fin m) : (A i i).im = 0 := by
    simpa [Complex.conj_eq_iff_im] using hA.apply i i
  have hsymA (i j : Fin m) : A j i = star (A i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA.eq j) i).symm
  have hsum_all : (star y ⬝ᵥ (A *ᵥ y)).re =
      ∑ i : Fin m, ∑ j : Fin m, (star (y i) * A i j * y j).re := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring_nf
  let f : Fin m → Fin m → ℝ := fun i j ↦ (star (y i) * A i j * y j).re
  have hsym_f (i j : Fin m) : f j i = f i j := by
    dsimp only [f]; rw [hsymA i j]; simp [Complex.mul_re, Complex.mul_im]; ring
  rw [hsum_all, sum_fin_prod_eq_diag_add_two_mul_lt f hsym_f,
    sum_upperTri_eq_diag_add_lt (fun i j ↦
      if i = j then ‖y i‖ ^ 2 * (A i j).re
      else 2 * ((star (y i) * y j).re * (A i j).re - (star (y i) * y j).im * (A i j).im))]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [↓reduceIte, f]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im, hdiag_im i]; ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [ne_of_lt hp, ↓reduceIte, f]
    simp [Complex.mul_re, Complex.mul_im]; ring

/-- **High-probability operator-norm bound for sub-Gaussian Wigner matrices:**
`P.real {ω | 12 * √(K * m) < ‖A ω‖} ≤ 2 * exp (-m)`. -/
theorem IsSubgaussianWignerMatrix.measureReal_l2_opNorm_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {K : ℝ≥0} {c_v : ℝ}
    {A : Ω → Matrix (Fin m) (Fin m) ℂ} (hA : IsSubgaussianWignerMatrix A P K c_v) :
    P.real {ω | 12 * Real.sqrt ((K : ℝ) * m) < ‖A ω‖} ≤ 2 * Real.exp (-(m : ℝ)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hA0 (ω : Ω) : ‖A ω‖ = 0 := by
      have : A ω = 0 := Matrix.ext fun i _ ↦ Fin.elim0 i
      rw [this, norm_zero]
    simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, neg_zero, Real.exp_zero, mul_one, hA0,
      lt_self_iff_false, ofPred_false, measureReal_empty]
    norm_num
  · rcases eq_or_ne (K : ℝ) 0 with hK0 | hKpos
    · have hK_zero : K = 0 := NNReal.eq hK0
      have hae_zero : ∀ᵐ ω ∂P, A ω = 0 := by
        have hall : ∀ i j : Fin m, ∀ᵐ ω ∂P, A ω i j = 0 := fun i j ↦ by
          rcases le_total i j with hij | hji
          · have hre := (hK_zero ▸ hA.2.2.2.2.1 i j hij).ae_eq_zero_of_hasSubgaussianMGF_zero
            have him := (hK_zero ▸ hA.2.2.2.2.2.1 i j hij).ae_eq_zero_of_hasSubgaussianMGF_zero
            filter_upwards [hre, him] with ω h1 h2
            simp only [Pi.zero_apply] at h1 h2
            exact Complex.ext h1 h2
          · have hre := (hK_zero ▸ hA.2.2.2.2.1 j i hji).ae_eq_zero_of_hasSubgaussianMGF_zero
            have him := (hK_zero ▸ hA.2.2.2.2.2.1 j i hji).ae_eq_zero_of_hasSubgaussianMGF_zero
            filter_upwards [hre, him] with ω h1 h2
            simp only [Pi.zero_apply] at h1 h2
            have hsym := congrFun (congrFun (hA.1 ω).eq i) j
            simp only [Matrix.conjTranspose_apply, Complex.star_def] at hsym
            have h0 : A ω j i = 0 := Complex.ext h1 h2
            rw [← hsym, h0, map_zero]
        have hpair : ∀ᵐ ω ∂P, ∀ p : Fin m × Fin m, A ω p.1 p.2 = 0 :=
          ae_all_iff.mpr fun p ↦ hall p.1 p.2
        filter_upwards [hpair] with ω hω
        exact Matrix.ext fun i j ↦ hω (i, j)
      have hnull : P {ω | 12 * Real.sqrt ((K : ℝ) * m) < ‖A ω‖} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_zero)
        intro h0
        simp only [mem_ofPred_eq, hK0, zero_mul, Real.sqrt_zero, mul_zero, h0, norm_zero,
          lt_self_iff_false] at hω
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      positivity
    · have hK_pos : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hKpos)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      obtain ⟨S, hScard, hSball, hScov⟩ := exists_quarter_net_closedBall_complex m
      let t : ℝ := 12 * Real.sqrt ((K : ℝ) * m)
      have ht_nn : 0 ≤ t := by positivity
      have hsub : {ω | t < ‖A ω‖} ⊆ ⋃ y ∈ S,
          {ω | t / 2 ≤ |(star y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)).re|} := by
        intro ω hω
        by_contra hnot
        simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
        have hle := hermitian_l2_opNorm_le_two_mul_sup_net (hA.1 ω) hSball hScov
          (M := t / 2) fun y hy ↦ (hnot y hy).le
        have hlt : t < ‖A ω‖ := hω
        linarith
      let UIdx := {ij : Fin m × Fin m // ij.1 ≤ ij.2}
      let X : UIdx → Ω → ℂ := fun p ω ↦ A ω p.1.1 p.1.2
      have hX_re_im : ∀ p : UIdx,
          IndepFun (fun ω ↦ (X p ω).re) (fun ω ↦ (X p ω).im) P := fun p ↦ by
        rcases eq_or_lt_of_le p.2 with heq | hlt
        · have him0 : (fun ω ↦ (X p ω).im) = fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
            dsimp only [X]; rw [heq]
            simpa [Complex.conj_eq_iff_im] using (hA.1 ω).apply p.1.2 p.1.2
          rw [him0]; exact indepFun_const_right (fun ω ↦ (X p ω).re) (0 : ℝ)
        · exact hA.2.2.2.1 p.1.1 p.1.2 hlt
      let Y : UIdx ⊕ UIdx → Ω → ℝ := Sum.elim (fun p ω ↦ (X p ω).re) (fun p ω ↦ (X p ω).im)
      have hY_ind : iIndepFun Y P := iIndepFun_re_im_sum hA.2.2.1 hX_re_im
      have hY_subG : ∀ u, HasSubgaussianMGF (Y u) K P := fun u ↦ by
        cases u with
        | inl p => exact hA.2.2.2.2.1 p.1.1 p.1.2 p.2
        | inr p => exact hA.2.2.2.2.2.1 p.1.1 p.1.2 p.2
      have hpoint (y : EuclideanSpace ℂ (Fin m)) (hy : ‖y‖ ≤ 1) :
          P.real {ω | t / 2 ≤ |(star y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)).re|} ≤
            2 * Real.exp (-9 * (m : ℝ)) := by
        let coeff : UIdx ⊕ UIdx → ℝ := Sum.elim
          (fun p ↦ if p.1.1 = p.1.2 then ‖y.ofLp p.1.1‖ ^ 2
            else 2 * (star (y.ofLp p.1.1) * y.ofLp p.1.2).re)
          (fun p ↦ if p.1.1 = p.1.2 then 0
            else -(2 * (star (y.ofLp p.1.1) * y.ofLp p.1.2).im))
        have hfun : (fun ω ↦ (star y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)).re) =
            fun ω ↦ ∑ u : UIdx ⊕ UIdx, coeff u * Y u ω := by
          ext ω
          rw [re_hermitian_quadForm_eq_upperTri_sum (hA.1 ω) y.ofLp, Fintype.sum_sum_type,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [coeff, Y, X, Sum.elim_inl, Sum.elim_inr]
          split_ifs <;> ring
        have hvar_sum : ∑ u : UIdx ⊕ UIdx, coeff u ^ 2 ≤ 2 := by
          rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
          have hpair : ∑ p : UIdx, (coeff (Sum.inl p) ^ 2 + coeff (Sum.inr p) ^ 2) =
              ∑ p : UIdx, (if p.1.1 = p.1.2 then ‖y.ofLp p.1.1‖ ^ 4
                else 4 * ‖y.ofLp p.1.1‖ ^ 2 * ‖y.ofLp p.1.2‖ ^ 2) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp only [coeff, Sum.elim_inl, Sum.elim_inr]
            split_ifs
            · ring
            · have hnsq : (star (y.ofLp p.1.1) * y.ofLp p.1.2).re ^ 2 +
                  (star (y.ofLp p.1.1) * y.ofLp p.1.2).im ^ 2 =
                  ‖y.ofLp p.1.1‖ ^ 2 * ‖y.ofLp p.1.2‖ ^ 2 := by
                rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_mul, norm_star,
                  mul_pow]
              nlinarith
          rw [hpair, sum_upperTri_eq_diag_add_lt (fun i j ↦
            if i = j then ‖y.ofLp i‖ ^ 4 else 4 * ‖y.ofLp i‖ ^ 2 * ‖y.ofLp j‖ ^ 2)]
          have h2y : ∑ i : Fin m, ∑ j : Fin m, ‖y.ofLp i‖ ^ 2 * ‖y.ofLp j‖ ^ 2 ≤ 1 := by
            have hfac : ∑ i : Fin m, ∑ j : Fin m, ‖y.ofLp i‖ ^ 2 * ‖y.ofLp j‖ ^ 2 =
                (∑ i : Fin m, ‖y.ofLp i‖ ^ 2) ^ 2 := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
            rw [hfac, ← EuclideanSpace.norm_sq_eq]
            have h1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
            nlinarith [sq_nonneg ‖y‖]
          have hsplit := sum_fin_prod_eq_diag_add_two_mul_lt
            (fun i j : Fin m ↦ ‖y.ofLp i‖ ^ 2 * ‖y.ofLp j‖ ^ 2) (fun i j ↦ mul_comm _ _)
          have hd_eq : ∑ i : Fin m, (if i = i then ‖y.ofLp i‖ ^ 4
              else 4 * ‖y.ofLp i‖ ^ 2 * ‖y.ofLp i‖ ^ 2) =
              ∑ i : Fin m, ‖y.ofLp i‖ ^ 2 * ‖y.ofLp i‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by simp only [↓reduceIte]; ring
          have ho_eq : ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
              (if p.1 = p.2 then ‖y.ofLp p.1‖ ^ 4 else 4 * ‖y.ofLp p.1‖ ^ 2 * ‖y.ofLp p.2‖ ^ 2) =
              4 * ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
                ‖y.ofLp p.1‖ ^ 2 * ‖y.ofLp p.2‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            simp only [ne_of_lt hp, ↓reduceIte]; ring
          have hdiag_nn : 0 ≤ ∑ i : Fin m, ‖y.ofLp i‖ ^ 2 * ‖y.ofLp i‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          rw [hd_eq, ho_eq]
          linarith
        let cSum : ℝ≥0 := ∑ u : UIdx ⊕ UIdx, NNReal.mk (coeff u ^ 2) (sq_nonneg _) * K
        have hcSum_le : (cSum : ℝ) ≤ 2 * (K : ℝ) := by
          simp only [cSum, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk, ← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hvar_sum K.coe_nonneg
        have hsubG_y : HasSubgaussianMGF (fun ω ↦ (star y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)).re) cSum P := by
          rw [hfun]
          exact HasSubgaussianMGF.sum_of_iIndepFun
            (hY_ind.comp (fun u x ↦ coeff u * x) fun _ ↦ by fun_prop)
            (fun u _ ↦ (hY_subG u).const_mul (coeff u))
        have hsubG_2K : HasSubgaussianMGF (fun ω ↦ (star y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)).re) (2 * K) P :=
          ⟨hsubG_y.integrable_exp_mul, fun s ↦ (hsubG_y.mgf_le s).trans (Real.exp_le_exp.mpr (by
            have h1 : (cSum : ℝ) * s ^ 2 / 2 ≤ ((2 * K : ℝ≥0) : ℝ) * s ^ 2 / 2 := by
              push_cast; gcongr
            exact h1))⟩
        have htail := measureReal_abs_ge_le_of_hasSubgaussianMGF hsubG_2K
          (by positivity : 0 ≤ t / 2)
        refine htail.trans_eq ?_
        congr 2
        have hsq : t ^ 2 = 144 * ((K : ℝ) * m) := by
          dsimp only [t]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        push_cast
        rw [div_pow, hsq]
        field_simp [hK_pos.ne']
        ring
      have h9_le : (9 : ℝ) ≤ Real.exp 3 := by
        have he := Real.exp_one_gt_d9
        have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h2 : (7 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
        rw [h3]; nlinarith
      have h9_pow : ((S.card : ℝ)) * Real.exp (-9 * (m : ℝ)) ≤ Real.exp (-(m : ℝ)) := by
        have hcard_r : (S.card : ℝ) ≤ (9 : ℝ) ^ (2 * m) := by exact_mod_cast hScard
        calc (S.card : ℝ) * Real.exp (-9 * (m : ℝ))
            ≤ (9 : ℝ) ^ (2 * m) * Real.exp (-9 * (m : ℝ)) := by gcongr
          _ ≤ (Real.exp 3) ^ (2 * m) * Real.exp (-9 * (m : ℝ)) := by gcongr
          _ = Real.exp (6 * (m : ℝ) + (-9 * (m : ℝ))) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
          _ ≤ Real.exp (-(m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      calc P.real {ω | t < ‖A ω‖}
          ≤ P.real (⋃ y ∈ S, {ω | t / 2 ≤ |(star y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)).re|}) :=
            measureReal_mono hsub (measure_ne_top P _)
        _ ≤ ∑ y ∈ S, P.real {ω | t / 2 ≤ |(star y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)).re|} :=
            measureReal_biUnion_finset_le S _
        _ ≤ ∑ _y ∈ S, (2 * Real.exp (-9 * (m : ℝ))) :=
            Finset.sum_le_sum fun y hy ↦ hpoint y (hSball y hy)
        _ = 2 * ((S.card : ℝ) * Real.exp (-9 * (m : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * Real.exp (-(m : ℝ)) := by gcongr

/-- For any sub-Gaussian Wigner matrix `A` and fixed index `i : Fin m`, the `(m - 1) × (m - 1)`
principal minor `A^{(i)}` is independent of the `i`-th off-diagonal column `a_i`. -/
theorem IsSubgaussianWignerMatrix.indepFun_minor_col {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {K : ℝ≥0} {c_v : ℝ}
    {A : Ω → Matrix (Fin m) (Fin m) ℂ} (hA : IsSubgaussianWignerMatrix A P K c_v) (i : Fin m) :
    IndepFun
      (fun ω ↦ (A ω).submatrix ((↑) : {a : Fin m // a ≠ i} → Fin m)
        ((↑) : {a : Fin m // a ≠ i} → Fin m))
      (fun ω (k : {a : Fin m // a ≠ i}) ↦ A ω k.1 i) P := by
  let UIdx := {ij : Fin m × Fin m // ij.1 ≤ ij.2}
  let S_min : Finset UIdx := Finset.univ.filter fun p : UIdx ↦ p.1.1 ≠ i ∧ p.1.2 ≠ i
  let S_col : Finset UIdx := Finset.univ.filter fun p : UIdx ↦
    (p.1.1 = i ∧ p.1.2 ≠ i) ∨ (p.1.1 ≠ i ∧ p.1.2 = i)
  have hdisj : Disjoint S_min S_col := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S_min, S_col, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
    · exact h1.1 h
    · exact h1.2 h
  have hind_sets := hA.2.2.1.indepFun_finset S_min S_col hdisj (fun p ↦ hA.2.1 p.1.1 p.1.2)
  let fMin : (S_min → ℂ) → Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ :=
    fun u a b ↦
      if h : a.1 ≤ b.1 then
        u ⟨⟨(a.1, b.1), h⟩, by simp [S_min, a.2, b.2]⟩
      else
        star (u ⟨⟨(b.1, a.1), le_of_not_ge h⟩, by simp [S_min, a.2, b.2]⟩)
  let fCol : (S_col → ℂ) → ({a : Fin m // a ≠ i} → ℂ) :=
    fun u k ↦
      if h : k.1 ≤ i then
        u ⟨⟨(k.1, i), h⟩, by simp [S_col, k.2]⟩
      else
        star (u ⟨⟨(i, k.1), le_of_not_ge h⟩, by simp [S_col, k.2]⟩)
  have hfMin : Measurable fMin := by
    refine Matrix.measurable_iff.mpr fun a b ↦ ?_
    dsimp only [fMin]; split_ifs
    · exact measurable_pi_apply _
    · exact continuous_star.measurable.comp (measurable_pi_apply _)
  have hfCol : Measurable fCol := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    dsimp only [fCol]; split_ifs
    · exact measurable_pi_apply _
    · exact continuous_star.measurable.comp (measurable_pi_apply _)
  have hcomp := hind_sets.comp hfMin hfCol
  have hEqMin : (fMin ∘ fun ω (p : S_min) ↦ A ω p.1.1.1 p.1.1.2) =
      fun ω ↦ (A ω).submatrix ((↑) : {a : Fin m // a ≠ i} → Fin m)
        ((↑) : {a : Fin m // a ≠ i} → Fin m) := by
    ext ω a b
    change fMin (fun p ↦ A ω p.1.1.1 p.1.1.2) a b = A ω a.1 b.1
    dsimp only [fMin]
    split_ifs with h
    · rfl
    · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hA.1 ω).eq a.1) b.1
  have hEqCol : (fCol ∘ fun ω (p : S_col) ↦ A ω p.1.1.1 p.1.1.2) =
      fun ω (k : {a : Fin m // a ≠ i}) ↦ A ω k.1 i := by
    ext ω k
    change fCol (fun p ↦ A ω p.1.1.1 p.1.1.2) k = A ω k.1 i
    dsimp only [fCol]
    split_ifs with h
    · rfl
    · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hA.1 ω).eq k.1) i
  rwa [hEqMin, hEqCol] at hcomp

/-- For any sub-Gaussian Wigner matrix `A` and fixed index `i : Fin m`, the entries of the
`i`-th off-diagonal column `a_i` are mutually independent. -/
theorem IsSubgaussianWignerMatrix.col_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {K : ℝ≥0} {c_v : ℝ}
    {A : Ω → Matrix (Fin m) (Fin m) ℂ} (hA : IsSubgaussianWignerMatrix A P K c_v) (i : Fin m) :
    iIndepFun (fun (k : {a : Fin m // a ≠ i}) ω ↦ A ω k.1 i) P := by
  let UIdx := {ij : Fin m × Fin m // ij.1 ≤ ij.2}
  let g : {a : Fin m // a ≠ i} → UIdx := fun k ↦
    if h : k.1 ≤ i then ⟨(k.1, i), h⟩ else ⟨(i, k.1), le_of_not_ge h⟩
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ hEq
    dsimp only [g] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact Subtype.ext (congrArg (fun p : UIdx ↦ p.1.1) hEq)
    · exfalso
      have h1' := congrArg (fun p : UIdx ↦ p.1.1) hEq
      exact k₁.2 h1'
    · exfalso
      have h1' := congrArg (fun p : UIdx ↦ p.1.1) hEq
      exact k₂.2 h1'.symm
    · exact Subtype.ext (congrArg (fun p : UIdx ↦ p.1.2) hEq)
  let f : {a : Fin m // a ≠ i} → ℂ → ℂ := fun k z ↦ if k.1 ≤ i then z else star z
  have hf : ∀ k, Measurable (f k) := fun k ↦ by
    dsimp only [f]; split_ifs
    · exact measurable_id
    · exact continuous_star.measurable
  have hcomp := (hA.2.2.1.precomp hg_inj).comp f hf
  have hEq : (fun (k : {a : Fin m // a ≠ i}) ω ↦ A ω k.1 i) =
      fun k ↦ f k ∘ (fun p ω ↦ A ω p.1.1 p.1.2) (g k) := by
    funext k ω
    dsimp only [Function.comp_apply, f, g]
    split_ifs with h
    · rfl
    · exact (by simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun (hA.1 ω).eq k.1) i : star (A ω i k.1) = A ω k.1 i).symm
  rwa [hEq]

/-- Real and imaginary parts of each off-diagonal column entry `A_{ki}` (`k ≠ i`)
are independent. -/
theorem IsSubgaussianWignerMatrix.col_indepFun_re_im {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {K : ℝ≥0} {c_v : ℝ}
    {A : Ω → Matrix (Fin m) (Fin m) ℂ} (hA : IsSubgaussianWignerMatrix A P K c_v) (i : Fin m)
    (k : {a : Fin m // a ≠ i}) :
    IndepFun (fun ω ↦ (A ω k.1 i).re) (fun ω ↦ (A ω k.1 i).im) P := by
  rcases lt_or_gt_of_ne k.2 with hlt | hgt
  · exact hA.2.2.2.1 k.1 i hlt
  · have hsym (ω : Ω) : A ω k.1 i = star (A ω i k.1) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (hA.1 ω).eq k.1) i).symm
    have hre : (fun ω ↦ (A ω k.1 i).re) = fun ω ↦ (A ω i k.1).re :=
      funext fun ω ↦ by rw [hsym ω, Complex.star_def, Complex.conj_re]
    have him : (fun ω ↦ (A ω k.1 i).im) = fun ω ↦ -(A ω i k.1).im :=
      funext fun ω ↦ by rw [hsym ω, Complex.star_def, Complex.conj_im]
    rw [hre, him]
    exact (hA.2.2.2.1 i k.1 hgt).comp measurable_id measurable_neg

/-- Real part of every matrix entry `A_{ij}` is `K`-sub-Gaussian. -/
theorem IsSubgaussianWignerMatrix.entry_hasSubgaussianMGF_re {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {K : ℝ≥0} {c_v : ℝ}
    {A : Ω → Matrix (Fin m) (Fin m) ℂ} (hA : IsSubgaussianWignerMatrix A P K c_v)
    (i j : Fin m) : HasSubgaussianMGF (fun ω ↦ (A ω i j).re) K P := by
  rcases le_total i j with hij | hji
  · exact hA.2.2.2.2.1 i j hij
  · have hre : (fun ω ↦ (A ω i j).re) = fun ω ↦ (A ω j i).re := funext fun ω ↦ by
      have hsym : A ω i j = star (A ω j i) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (hA.1 ω).eq i) j).symm
      rw [hsym, Complex.star_def, Complex.conj_re]
    rw [hre]; exact hA.2.2.2.2.1 j i hji

/-- Imaginary part of every matrix entry `A_{ij}` is `K`-sub-Gaussian. -/
theorem IsSubgaussianWignerMatrix.entry_hasSubgaussianMGF_im {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {K : ℝ≥0} {c_v : ℝ}
    {A : Ω → Matrix (Fin m) (Fin m) ℂ} (hA : IsSubgaussianWignerMatrix A P K c_v)
    (i j : Fin m) : HasSubgaussianMGF (fun ω ↦ (A ω i j).im) K P := by
  rcases le_total i j with hij | hji
  · exact hA.2.2.2.2.2.1 i j hij
  · have him : (fun ω ↦ (A ω i j).im) = -(fun ω ↦ (A ω j i).im) := funext fun ω ↦ by
      have hsym : A ω i j = star (A ω j i) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (hA.1 ω).eq i) j).symm
      rw [hsym, Complex.star_def, Complex.conj_im, Pi.neg_apply]
    rw [him]; exact (hA.2.2.2.2.2.1 j i hji).neg

end SubgaussianWigner

end ProbabilityTheory


