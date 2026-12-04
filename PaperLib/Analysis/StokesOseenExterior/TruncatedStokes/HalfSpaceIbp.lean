module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceCalculus

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Half-Space Stokes Corrector: Symbol Witnesses and Boundary-Layer IBP

Constructs the canonical Hardy–Mihlin / order-2 Mihlin symbol witnesses, algebraic identities
(`blCoef_sq_sum`, `blB_add_blA_decomp`), polymorphic $L^q$-norm helpers on `halfSpace3`, and the
vanishing boundary-layer integration-by-parts identity `blOp3_diff_exp_ibp_zero`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open PaperLib.Analysis.StokesOseenExterior.TruncatedStokes
open scoped ContDiff Distributions ENNReal NNReal Topology InnerProductSpace SchwartzMap
open scoped FourierTransform

/-! ### Section 1: Canonical Symbol Witnesses, Algebra, and $L^q$-Norm Helpers -/

section Helpers

/-- Canonical uniform Hardy–Mihlin constant for $A e^{-(x+y)A}$. -/
def blConstAExpA : ℝ≥0 := exists_hardyMihlin_blA_exp_neg_blA.choose

lemma hmAExpA : IsHardyMihlinSymbol
    (fun x y ξ' ↦ blA ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ')) blConstAExpA :=
  exists_hardyMihlin_blA_exp_neg_blA.choose_spec

/-- Canonical uniform Hardy–Mihlin constant for $\tau_k e^{-(x+y)A}$. -/
def blConstTauExpA : ℝ≥0 := exists_hardyMihlin_blTau_exp_neg_blA.choose

lemma hmTauExpA (k : Fin 2) : IsHardyMihlinSymbol
    (fun x y ξ' ↦ blTau k ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ')) blConstTauExpA :=
  exists_hardyMihlin_blTau_exp_neg_blA.choose_spec k

/-- Canonical uniform Hardy–Mihlin constant for $B e^{-(x+y)B}$. -/
def blConstBExpB : ℝ≥0 := exists_hardyMihlin_blB_exp_neg_blB.choose

lemma hmBExpB {lam : ℂ} (hlam : 0 < lam.re) : IsHardyMihlinSymbol
    (fun x y ξ' ↦ blB lam ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ')) blConstBExpB :=
  exists_hardyMihlin_blB_exp_neg_blB.choose_spec lam hlam

/-- Canonical uniform Hardy–Mihlin constant for $A e^{-(x+y)B}$. -/
def blConstAExpB : ℝ≥0 := exists_hardyMihlin_blA_exp_neg_blB.choose

lemma hmAExpB {lam : ℂ} (hlam : 0 < lam.re) : IsHardyMihlinSymbol
    (fun x y ξ' ↦ blA ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ')) blConstAExpB :=
  exists_hardyMihlin_blA_exp_neg_blB.choose_spec lam hlam

/-- Canonical uniform Hardy–Mihlin constant for $\tau_k e^{-(x+y)B}$. -/
def blConstTauExpB : ℝ≥0 := exists_hardyMihlin_blTau_exp_neg_blB.choose

lemma hmTauExpB {lam : ℂ} (hlam : 0 < lam.re) (k : Fin 2) : IsHardyMihlinSymbol
    (fun x y ξ' ↦ blTau k ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ')) blConstTauExpB :=
  exists_hardyMihlin_blTau_exp_neg_blB.choose_spec lam hlam k

/-- Canonical uniform Hardy–Mihlin constant for $\sqrt{\lambda} e^{-(x+y)B}$. -/
def blConstSqrtExpB : ℝ≥0 := exists_hardyMihlin_blSqrt_exp_neg_blB.choose

lemma hmSqrtExpB {lam : ℂ} (hlam : 0 < lam.re) : IsHardyMihlinSymbol
    (fun x y ξ' ↦ blSqrt lam * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ')) blConstSqrtExpB :=
  exists_hardyMihlin_blSqrt_exp_neg_blB.choose_spec lam hlam

/-- Canonical uniform Hardy–Mihlin constant for $A e^{-xB} e^{-yA}$. -/
def blConstAExpBExpA : ℝ≥0 := exists_hardyMihlin_blA_exp_neg_blB_exp_neg_blA.choose

lemma hmAExpBExpA {lam : ℂ} (hlam : 0 < lam.re) : IsHardyMihlinSymbol
    (fun x y ξ' ↦ blA ξ' * Complex.exp (-(x : ℂ) * blB lam ξ') *
      Complex.exp (-(y : ℂ) * blA ξ')) blConstAExpBExpA :=
  exists_hardyMihlin_blA_exp_neg_blB_exp_neg_blA.choose_spec lam hlam

/-- Canonical uniform Hardy–Mihlin constant for $A^2 M(x) e^{-yA}$. -/
def blConstASqMExpA : ℝ≥0 := exists_hardyMihlin_blA_sq_blM_exp_neg_blA.choose

lemma hmASqMExpA {lam : ℂ} (hlam : 0 < lam.re) : IsHardyMihlinSymbol
    (fun x y ξ' ↦ blA ξ' ^ 2 * blM x lam ξ' * Complex.exp (-(y : ℂ) * blA ξ')) blConstASqMExpA :=
  exists_hardyMihlin_blA_sq_blM_exp_neg_blA.choose_spec lam hlam

/-- Canonical uniform order-2 Mihlin constant for `blDir`. -/
def blConstDir : ℝ≥0 := exists_mihlin_blDir.choose

lemma mihlinBlDir (m : Fin 3) : IsOrder2MihlinEuclid2 (blDir m) blConstDir :=
  exists_mihlin_blDir.choose_spec m

/-- Canonical uniform order-2 Mihlin constant for `blCoef`. -/
def blConstCoef : ℝ≥0 := exists_mihlin_blCoef.choose

lemma mihlinBlCoef (k : Fin 3) : IsOrder2MihlinEuclid2 (blCoef k) blConstCoef :=
  exists_mihlin_blCoef.choose_spec k

/-- Canonical uniform order-2 Mihlin constant for $\tau_k / A$. -/
def blConstTauDivA : ℝ≥0 := exists_mihlin_blTau_div_blA.choose

lemma mihlinBlTauDivA (k : Fin 2) :
    IsOrder2MihlinEuclid2 (fun ξ' ↦ blTau k ξ' / blA ξ') blConstTauDivA :=
  exists_mihlin_blTau_div_blA.choose_spec k

/-- Canonical uniform order-2 Mihlin constant for $A / B$. -/
def blConstADivB : ℝ≥0 := exists_mihlin_blA_div_blB.choose

lemma mihlinBlADivB {lam : ℂ} (hlam : 0 < lam.re) :
    IsOrder2MihlinEuclid2 (fun ξ' ↦ blA ξ' / blB lam ξ') blConstADivB :=
  exists_mihlin_blA_div_blB.choose_spec lam hlam

/-- Canonical uniform order-2 Mihlin constant for $\sqrt{\lambda} / B$. -/
def blConstSqrtDivB : ℝ≥0 := exists_mihlin_sqrtLam_div_blB.choose

lemma mihlinBlSqrtDivB {lam : ℂ} (hlam : 0 < lam.re) :
    IsOrder2MihlinEuclid2 (fun ξ' ↦ blSqrt lam / blB lam ξ') blConstSqrtDivB :=
  exists_mihlin_sqrtLam_div_blB.choose_spec lam hlam

/-- Fixed-$\lambda$ Hardy–Mihlin constant for $e^{-(x+y)B}$. -/
def blConstExpB {lam : ℂ} (hlam : 0 < lam.re) : ℝ≥0 :=
  4 * (exists_mihlin_inv_blB hlam).choose * blConstBExpB

@[simp]
lemma blConstExpB_eq {lam : ℂ} (hlam : 0 < lam.re) :
    blConstExpB hlam = 4 * (exists_mihlin_inv_blB hlam).choose * blConstBExpB := by rfl

lemma hmExpB {lam : ℂ} (hlam : 0 < lam.re) : IsHardyMihlinSymbol
    (fun x y ξ' ↦ Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ')) (blConstExpB hlam) := by
  have hinv := (exists_mihlin_inv_blB hlam).choose_spec
  refine ((hmBExpB hlam).mul_left_mihlin hinv).congr fun x _ y _ ξ' _ ↦ ?_
  have hB0 := blB_ne_zero hlam ξ'
  field_simp [hB0]

/-- Algebraic identity $c_0^2 + c_1^2 + c_2^2 = 0$ for $\xi' \ne 0$. -/
lemma blCoef_sq_sum {ξ' : Euc2} (hξ' : ξ' ≠ 0) :
    blCoef 0 ξ' ^ 2 + blCoef 1 ξ' ^ 2 + blCoef 2 ξ' ^ 2 = 0 := by
  simp only [blCoef_zero, blCoef_one, blCoef_two]
  have hA0 := blA_ne_zero hξ'
  have htau := blTau_sq_sum ξ'
  field_simp [hA0]
  linear_combination htau

/-- Algebraic identity $B + A = (\sqrt{\lambda}/B) \cdot \sqrt{\lambda} + (A/B + 1) \cdot A$. -/
lemma blB_add_blA_decomp {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) :
    blB lam ξ' + blA ξ' = (blSqrt lam / blB lam ξ') * blSqrt lam +
      (blA ξ' / blB lam ξ' + 1) * blA ξ' := by
  have hB0 := blB_ne_zero hlam ξ'
  have hBsq := blB_sq hlam ξ'
  have hsq := blSqrt_sq hlam
  field_simp [hB0]
  linear_combination hBsq - hsq

lemma ofReal_q_gt_one_hh {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < pQ3 q := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq

lemma q_conj_gt_one_hh {q : ℝ} (hq : 1 < q) : 1 < q / (q - 1) := by
  have h1 : 0 < q - 1 := by linarith
  rw [one_lt_div h1]; linarith

lemma lpNorm_nonneg_hh {E : Type*} [NormedAddCommGroup E] (f : Euclid3 → E)
    (p : ℝ≥0∞) (μ : Measure Euclid3) : 0 ≤ lpNorm f p μ := ENNReal.toReal_nonneg

lemma lpNorm_add_le_hh {E : Type*} [NormedAddCommGroup E] {q : ℝ} (hq : 1 < q)
    {f g : Euclid3 → E} (hf : MemLp f (pQ3 q) μHs3) (hg : MemLp g (pQ3 q) μHs3) :
    lpNorm (fun x ↦ f x + g x) (pQ3 q) μHs3 ≤
      lpNorm f (pQ3 q) μHs3 + lpNorm g (pQ3 q) μHs3 := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (f := f) (g := g) (ofReal_q_gt_one_hh hq).le)

lemma lpNorm_sub_le_hh {E : Type*} [NormedAddCommGroup E] {q : ℝ} (hq : 1 < q)
    {f g : Euclid3 → E} (hf : MemLp f (pQ3 q) μHs3) (hg : MemLp g (pQ3 q) μHs3) :
    lpNorm (fun x ↦ f x - g x) (pQ3 q) μHs3 ≤
      lpNorm f (pQ3 q) μHs3 + lpNorm g (pQ3 q) μHs3 := by
  have h := lpNorm_add_le_hh hq hf hg.neg
  simpa only [sub_eq_add_neg, Pi.neg_apply, lpNorm, eLpNorm_neg] using h

lemma lpNorm_neg_eq_hh {E : Type*} [NormedAddCommGroup E] (f : Euclid3 → E)
    (p : ℝ≥0∞) (μ : Measure Euclid3) :
    lpNorm (fun x ↦ -f x) p μ = lpNorm f p μ := by
  simp only [lpNorm]; exact congrArg ENNReal.toReal (eLpNorm_neg f p μ)

lemma lpNorm_const_mul_eq_hh (c : ℂ) (f : Euclid3 → ℂ) (p : ℝ≥0∞) (μ : Measure Euclid3) :
    lpNorm (fun x ↦ c * f x) p μ = ‖c‖ * lpNorm f p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm,
    show (fun x ↦ c * f x) = c • f from rfl, eLpNorm_const_smul, ENNReal.toReal_mul,
    ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c)]

lemma lpNorm_const_smul_eq_hh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (f : Euclid3 → E) (p : ℝ≥0∞) (μ : Measure Euclid3) :
    lpNorm (fun x ↦ c • f x) p μ = ‖c‖ * lpNorm f p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm,
    show (fun x ↦ c • f x) = c • f from rfl, eLpNorm_const_smul, ENNReal.toReal_mul,
    ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c)]

lemma lpNorm_coord_le_hh {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    lpNorm (fun x ↦ f x i) p μ ≤ lpNorm f p μ := by
  have hci : MemLp (fun x ↦ f x i) p μ := (EuclideanSpace.proj (𝕜 := ℂ) i).comp_memLp' hf
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
    (eLpNorm_mono hci.aestronglyMeasurable fun x ↦ PiLp.norm_apply_le (f x) i)

lemma norm_toLp_le_sum_hh {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖WithLp.toLp 2 v‖ ≤ ∑ i : ι, ‖v i‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  simpa only [Real.norm_eq_abs, sq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : ι ↦ ‖v i‖)
      (fun _ _ ↦ norm_nonneg _)

lemma memLp_toLp_hh {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    {μ : Measure Euclid3} {g : ι → Euclid3 → ℂ} (hg : ∀ i, MemLp (g i) p μ) :
    MemLp (fun x ↦ WithLp.toLp 2 fun i ↦ g i x) p μ := by
  classical
  let e (i : ι) : EuclideanSpace ℂ ι := PiLp.single (p := 2) (β := fun _ : ι ↦ ℂ) i (1 : ℂ)
  have hsum_eq : (fun x ↦ WithLp.toLp 2 fun i ↦ g i x) =
      fun x ↦ ∑ i : ι, g i x • e i := funext fun x ↦ by
    ext j; simp [e, Pi.single_apply]
  rw [hsum_eq]
  exact memLp_finsetSum Finset.univ fun i _ ↦ (toSpanSingleton ℂ (e i)).comp_memLp' (hg i)

lemma lpNorm_toLp_le_sum_hh {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1 < q)
    {g : ι → Euclid3 → ℂ} (hg : ∀ i, MemLp (g i) (pQ3 q) μHs3) :
    lpNorm (fun x ↦ WithLp.toLp 2 fun i ↦ g i x) (pQ3 q) μHs3 ≤
      ∑ i : ι, lpNorm (g i) (pQ3 q) μHs3 := by
  have hp : (1 : ℝ≥0∞) ≤ pQ3 q := (ofReal_q_gt_one_hh hq).le
  have h1 : eLpNorm (fun x ↦ WithLp.toLp 2 fun i ↦ g i x) (pQ3 q) μHs3 ≤
      ∑ i : ι, eLpNorm (g i) (pQ3 q) μHs3 := by
    calc eLpNorm (fun x ↦ WithLp.toLp 2 fun i ↦ g i x) (pQ3 q) μHs3
        ≤ eLpNorm (fun x ↦ ∑ i : ι, ‖g i x‖) (pQ3 q) μHs3 :=
          eLpNorm_mono (memLp_toLp_hh hg).aestronglyMeasurable fun x ↦ by
            rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
            exact norm_toLp_le_sum_hh (fun i ↦ g i x)
      _ ≤ ∑ i : ι, eLpNorm (fun x ↦ ‖g i x‖) (pQ3 q) μHs3 := by
          have hfun : (fun x ↦ ∑ i : ι, ‖g i x‖) = ∑ i : ι, fun x ↦ ‖g i x‖ :=
            funext fun x ↦ (Finset.sum_apply x Finset.univ (fun i x ↦ ‖g i x‖)).symm
          rw [hfun]; exact eLpNorm_sum_le hp
      _ = ∑ i : ι, eLpNorm (g i) (pQ3 q) μHs3 :=
          Finset.sum_congr rfl fun i _ ↦ eLpNorm_norm (g i) (hg i).aestronglyMeasurable
  rw [← toReal_eLpNorm]
  calc (eLpNorm (fun x ↦ WithLp.toLp 2 fun i ↦ g i x) (pQ3 q) μHs3).toReal
      ≤ (∑ i : ι, eLpNorm (g i) (pQ3 q) μHs3).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun i _ ↦ (hg i).eLpNorm_lt_top).ne h1
    _ = ∑ i : ι, lpNorm (g i) (pQ3 q) μHs3 := by
        rw [ENNReal.toReal_sum fun i _ ↦ (hg i).eLpNorm_lt_top.ne]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [toReal_eLpNorm]

lemma lpNorm_congr_ae_hh {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f g : Euclid3 → E} (h : f =ᵐ[μ] g) : lpNorm f p μ = lpNorm g p μ := by
  simp only [lpNorm, eLpNorm_congr_ae h]

/-- Symmetry of mixed weak second derivatives on `halfSpace3`. -/
lemma hess_symm_ae_hh {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hhess : HasWeakSpatialHessVec halfSpace3 U DU D2U) (j k l : Fin 3) :
    (fun x ↦ D2U x (j, k, l)) =ᵐ[μHs3] (fun x ↦ D2U x (j, l, k)) := by
  have h1 := (hhess.2 j k l).1
  have h2 := (hhess.2 j l k).1
  rw [add_comm] at h2
  exact h1.ae_eq isOpen_halfSpace3 h2

/-- Rewriting $\lambda \cdot \mathrm{blOp3}(a e^{-(x+y)B})(f)$ as a $\lambda$-uniform operator
applied to $\sqrt{\lambda} f$. -/
lemma lam_mul_blOp3_expB_ae {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3) :
    (fun x ↦ lam * blOp3 hq ((hmExpB hlam).mul_left_mihlin ha) hf x) =ᵐ[μHs3]
      blOp3 hq ((hmSqrtExpB hlam).mul_left_mihlin ha) (hf.const_mul (blSqrt lam)) := by
  have h1 := (blOp3_smul_sym hq lam ((hmExpB hlam).mul_left_mihlin ha) hf).symm
  have h2 : blOp3 hq (((hmExpB hlam).mul_left_mihlin ha).smul lam) hf =ᵐ[μHs3]
      blOp3 hq (((hmSqrtExpB hlam).mul_left_mihlin ha).smul (blSqrt lam)) hf := by
    refine blOp3_congr_sym hq _ _ (fun x _ y _ ξ' _ ↦ ?_) hf
    have hsq := blSqrt_sq hlam
    calc lam * (a ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ'))
        = blSqrt lam ^ 2 * (a ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ')) := by rw [hsq]
      _ = blSqrt lam * (a ξ' * (blSqrt lam * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ'))) := by
          ring
  have h3 := blOp3_smul_sym hq (blSqrt lam) ((hmSqrtExpB hlam).mul_left_mihlin ha) hf
  have h4 := (blOp3_smul_fun hq (blSqrt lam) ((hmSqrtExpB hlam).mul_left_mihlin ha) hf).symm
  exact (h1.trans h2).trans (h3.trans h4)

lemma integrableOn_mul_halfSpace3_hh {q : ℝ} (hq : 1 < q) {f g : Euclid3 → ℂ}
    (hf : MemLp f (pQ3 q) μHs3) (hg : MemLp g (pQ3 (q / (q - 1))) μHs3) :
    Integrable (fun x ↦ f x * g x) μHs3 :=
  integrableOn_mul_halfSpace3_ht hq hf hg

lemma norm_integral_mul_hs_le_hh {q : ℝ} (hq : 1 < q) {f g : Euclid3 → ℂ}
    (hf : MemLp f (pQ3 q) μHs3) (hg : MemLp g (pQ3 (q / (q - 1))) μHs3) :
    ‖∫ x in halfSpace3, f x * g x‖ ≤
      lpNorm f (pQ3 q) μHs3 * lpNorm g (pQ3 (q / (q - 1))) μHs3 := by
  have hi := (norm_integral_mul_le_lpNorm_mul hq
    ((memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hf)
    ((memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hg)).2
  have heq : (∫ x : Euclid3, halfSpace3.indicator f x * halfSpace3.indicator g x) =
      ∫ x in halfSpace3, f x * g x := by
    rw [show (fun x ↦ halfSpace3.indicator f x * halfSpace3.indicator g x) =
        halfSpace3.indicator (fun x ↦ f x * g x) by
          ext x; by_cases hx : x ∈ halfSpace3 <;> simp [hx],
      integral_indicator measurableSet_halfSpace3]
  have hlf : lpNorm (halfSpace3.indicator f) (pQ3 q) volume = lpNorm f (pQ3 q) μHs3 := by
    rw [lpNorm, lpNorm,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_halfSpace3.nullMeasurableSet]
  have hlg : lpNorm (halfSpace3.indicator g) (pQ3 (q / (q - 1))) volume =
      lpNorm g (pQ3 (q / (q - 1))) μHs3 := by
    rw [lpNorm, lpNorm,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_halfSpace3.nullMeasurableSet]
  rwa [heq, hlf, hlg] at hi

lemma integrableOn_mul_cc_hs_hh {q : ℝ} (hq : 1 < q) {f : Euclid3 → ℂ}
    (hf : MemLp f (pQ3 q) μHs3) {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    Integrable (fun x ↦ f x * (φ x : ℂ)) μHs3 := by
  have hφ_mem : MemLp (fun x ↦ (φ x : ℂ)) (pQ3 (q / (q - 1))) μHs3 :=
    ((Complex.continuous_ofReal.comp hφ.2.1.continuous).memLp_of_hasCompactSupport
      (hφ.1.comp_left Complex.ofReal_zero)).restrict halfSpace3
  exact integrableOn_mul_halfSpace3_hh hq hf hφ_mem

end Helpers

/-! ### Section 2: Vanishing Boundary-Layer Difference-Exponential IBP Identity -/

section DiffExpIbp

private lemma norm_exp_neg_blB_le_decay {lam : ℂ} (hlam : 0 < lam.re) {δ : ℝ} (hδ : 0 < δ)
    {y : ℝ} (hy : δ ≤ y) (ξ' : Euc2) :
    ‖Complex.exp (-(y : ℂ) * blB lam ξ')‖ ≤
      (min 1 ((δ * Real.pi) ^ 2))⁻¹ * (1 + ‖ξ'‖ ^ 2)⁻¹ := by
  have hre_B : 2 * Real.pi * ‖ξ'‖ ≤ (blB lam ξ').re := (blA_lt_re_blB hlam ξ').le
  have hy_nn : 0 ≤ y := le_trans hδ.le hy
  have hre : (-(y : ℂ) * blB lam ξ').re = -(y * (blB lam ξ').re) := by simp
  rw [Complex.norm_exp, hre]
  have hexp_le : Real.exp (-(y * (blB lam ξ').re)) ≤ Real.exp (-(2 * (δ * Real.pi * ‖ξ'‖))) := by
    apply Real.exp_le_exp.mpr
    have h1 : δ * (2 * Real.pi * ‖ξ'‖) ≤ y * (blB lam ξ').re :=
      mul_le_mul hy hre_B (by positivity) hy_nn
    linarith
  have hadd : 1 + δ * Real.pi * ‖ξ'‖ ≤ Real.exp (δ * Real.pi * ‖ξ'‖) := by
    linarith [Real.add_one_le_exp (δ * Real.pi * ‖ξ'‖)]
  have hsq : (1 + δ * Real.pi * ‖ξ'‖) ^ 2 ≤ Real.exp (2 * (δ * Real.pi * ‖ξ'‖)) := by
    calc (1 + δ * Real.pi * ‖ξ'‖) ^ 2
        ≤ (Real.exp (δ * Real.pi * ‖ξ'‖)) ^ 2 := pow_le_pow_left₀ (by positivity) hadd 2
      _ = Real.exp (2 * (δ * Real.pi * ‖ξ'‖)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have hlow : min 1 ((δ * Real.pi) ^ 2) * (1 + ‖ξ'‖ ^ 2) ≤ (1 + δ * Real.pi * ‖ξ'‖) ^ 2 := by
    have hm1 : min 1 ((δ * Real.pi) ^ 2) ≤ 1 := min_le_left _ _
    have hm2 : min 1 ((δ * Real.pi) ^ 2) ≤ (δ * Real.pi) ^ 2 := min_le_right _ _
    have h1 : min 1 ((δ * Real.pi) ^ 2) * (1 + ‖ξ'‖ ^ 2) ≤
        1 + (δ * Real.pi) ^ 2 * ‖ξ'‖ ^ 2 := by
      have : min 1 ((δ * Real.pi) ^ 2) * ‖ξ'‖ ^ 2 ≤ (δ * Real.pi) ^ 2 * ‖ξ'‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)
      linarith
    have h2 : 1 + (δ * Real.pi) ^ 2 * ‖ξ'‖ ^ 2 ≤ (1 + δ * Real.pi * ‖ξ'‖) ^ 2 := by
      have : 0 ≤ 2 * (δ * Real.pi * ‖ξ'‖) := by positivity
      nlinarith
    exact h1.trans h2
  have hc_pos : 0 < min 1 ((δ * Real.pi) ^ 2) := lt_min zero_lt_one (by positivity)
  calc Real.exp (-(y * (blB lam ξ').re))
      ≤ Real.exp (-(2 * (δ * Real.pi * ‖ξ'‖))) := hexp_le
    _ = (Real.exp (2 * (δ * Real.pi * ‖ξ'‖)))⁻¹ := Real.exp_neg _
    _ ≤ (min 1 ((δ * Real.pi) ^ 2) * (1 + ‖ξ'‖ ^ 2))⁻¹ :=
        inv_anti₀ (by positivity) (hlow.trans hsq)
    _ = (min 1 ((δ * Real.pi) ^ 2))⁻¹ * (1 + ‖ξ'‖ ^ 2)⁻¹ := mul_inv _ _

private lemma norm_blB_le_hh {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) :
    ‖blB lam ξ'‖ ≤ Real.sqrt ‖lam‖ + 2 * Real.pi * ‖ξ'‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← norm_pow, blB_sq hlam ξ']
  calc ‖blA ξ' ^ 2 + lam‖ = ‖lam + blA ξ' ^ 2‖ := by rw [add_comm]
    _ ≤ ‖lam‖ + ‖blA ξ' ^ 2‖ := norm_add_le _ _
    _ = ‖lam‖ + (2 * Real.pi * ‖ξ'‖) ^ 2 := by
        rw [norm_pow, blA_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ (Real.sqrt ‖lam‖ + 2 * Real.pi * ‖ξ'‖) ^ 2 := by
        have hsq : Real.sqrt ‖lam‖ ^ 2 = ‖lam‖ := Real.sq_sqrt (norm_nonneg _)
        have : 0 ≤ 2 * Real.sqrt ‖lam‖ * (2 * Real.pi * ‖ξ'‖) := by positivity
        nlinarith

private lemma norm_blTau_le_hh (r : Fin 2) (ξ' : Euc2) :
    ‖blTau r ξ'‖ ≤ 2 * Real.pi * ‖ξ'‖ := by
  rw [blTau_apply, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ' r) (by positivity)

private lemma norm_exp_two_pi_I_inner_hh (x' ξ' : Euc2) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)).re = 0 by simp,
    Real.exp_zero]

private lemma aestronglyMeasurable_sym_prod_hh {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) :
    AEStronglyMeasurable (fun p : (ℝ × Euc2) × (ℝ × Euc2) ↦ m p.2.1 p.1.1 (-p.2.2))
      (((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Euc2)).prod
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Euc2))) := by
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μz : Measure (ℝ × Euc2) := μt.prod (volume : Measure Euc2)
  let U : Set ((ℝ × Euc2) × (ℝ × Euc2)) :=
    ((Ioi (0 : ℝ)) ×ˢ univ) ×ˢ ((Ioi (0 : ℝ)) ×ˢ ({0}ᶜ : Set Euc2))
  have hU_open : IsOpen U :=
    (isOpen_Ioi.prod isOpen_univ).prod (isOpen_Ioi.prod isOpen_compl_singleton)
  have hmap_cont : Continuous (fun p : (ℝ × Euc2) × (ℝ × Euc2) ↦
      ((p.2.1, p.1.1), -p.2.2)) :=
    ((continuous_fst.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_snd).neg
  have hcont : ContinuousOn (fun p : (ℝ × Euc2) × (ℝ × Euc2) ↦ m p.2.1 p.1.1 (-p.2.2)) U :=
    hm.2.2.comp hmap_cont.continuousOn fun p hp ↦ ⟨⟨hp.2.1, hp.1.1⟩, by simpa using hp.2.2⟩
  have hμt0 : μt (Ioi (0 : ℝ))ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ioi.compl, compl_inter_self, measure_empty]
  have hvol0 : (volume : Measure Euc2) ({0}ᶜ : Set Euc2)ᶜ = 0 := by simp
  have hsub : Uᶜ ⊆ ((Ioi (0 : ℝ))ᶜ ×ˢ univ) ×ˢ univ ∪
      univ ×ˢ (((Ioi (0 : ℝ))ᶜ ×ˢ univ) ∪ (univ ×ˢ ({0}ᶜ : Set Euc2)ᶜ)) := by
    intro ⟨⟨t, x'⟩, ⟨y, ξ'⟩⟩ hp
    simp only [U, mem_compl_iff, mem_prod, mem_Ioi, mem_univ, and_true, true_and,
      not_and_or, not_not, mem_union] at hp ⊢
    tauto
  have hnull : (μz.prod μz) Uᶜ = 0 := by
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, Measure.prod_prod, hμt0, zero_mul, zero_mul]
    · rw [Measure.prod_prod, measure_union_null
        (by rw [Measure.prod_prod, hμt0, zero_mul]) (by rw [Measure.prod_prod, hvol0, mul_zero]),
        mul_zero]
  have hres : (μz.prod μz).restrict U = μz.prod μz :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)
  rw [← hres]
  exact hcont.aestronglyMeasurable hU_open.measurableSet

private lemma smooth_diff_exp_ibp_zero {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca) (r : Fin 2)
    {S1 S2 : ℝ → ℝ → Euc2 → ℂ} {A1 A2 : ℝ≥0}
    (hS1 : IsHardyMihlinSymbol S1 A1) (hS2 : IsHardyMihlinSymbol S2 A2)
    (hS1eq : ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      S1 x y ξ' = a ξ' * (-blB lam ξ' * Complex.exp (-(y : ℂ) * blB lam ξ') +
        blA ξ' * Complex.exp (-(y : ℂ) * blA ξ')) * Complex.exp (-(x : ℂ) * blB lam ξ'))
    (hS2eq : ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      S2 x y ξ' = a ξ' * blTau r ξ' * (Complex.exp (-(y : ℂ) * blB lam ξ') -
        Complex.exp (-(y : ℂ) * blA ξ')) * Complex.exp (-(x : ℂ) * blB lam ξ'))
    (ψ : 𝓓(halfProdOpen Euc2, ℂ)) {u : Euclid3 → ℂ}
    (hu_test : IsSmoothCompactComplexTestOn Set.univ u) :
    (-∫ x in halfSpace3, u x * blTest (blTranspose S1) (partialTestTang r ψ) (half3ToProd x)) +
      ∫ x in halfSpace3, classicalGradScalar3C u x 2 * blTest (blTranspose S2) ψ (half3ToProd x) =
      0 := by
  obtain ⟨hur, hui⟩ := isSmoothCompactComplexTestOn_iff.mp hu_test
  have hu_split : u = fun x ↦ ((u x).re : ℂ) + Complex.I * ((u x).im : ℂ) := funext fun x ↦ by
    have h := (Complex.re_add_im (u x)).symm; rw [mul_comm] at h; exact h
  have hu_cd : ContDiff ℝ ∞ u := by
    rw [hu_split]
    exact (Complex.ofRealCLM.contDiff.comp hur.2.1).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hui.2.1))
  have hu_cs : HasCompactSupport u := by
    rw [hu_split]
    exact (hur.1.comp_left Complex.ofReal_zero).add ((hui.1.comp_left Complex.ofReal_zero).mul_left)
  let Du2 : Euclid3 → ℂ := fun x ↦ classicalGradScalar3C u x 2
  have hDu2_eq : Du2 = fun x ↦
      (partialDerivReal 2 (fun y ↦ (u y).re) x : ℂ) +
        Complex.I * (partialDerivReal 2 (fun y ↦ (u y).im) x : ℂ) :=
    funext fun x ↦ by
      dsimp only [Du2]; rw [classicalGradScalar3C_apply, partialDerivComplex_eq_re_add_I_im hu_cd]
  have hDu2_cont : Continuous Du2 := by
    rw [hDu2_eq]
    exact (Complex.continuous_ofReal.comp (hur.partialDerivReal 2).2.1.continuous).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (hui.partialDerivReal 2).2.1.continuous))
  have hDu2_cs : HasCompactSupport Du2 := by
    rw [hDu2_eq]
    exact ((hur.partialDerivReal 2).1.comp_left Complex.ofReal_zero).add
      (((hui.partialDerivReal 2).1.comp_left Complex.ofReal_zero).mul_left)
  have hhasDeriv : ∀ (x' : Euc2) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ u (prodToHalf3 (s, x'))) (Du2 (prodToHalf3 (t, x'))) t := by
    intro x' t
    have hg : HasDerivAt (fun s : ℝ ↦ prodToHalf3 (s, x')) (EuclideanSpace.single 2 1) t := by
      have hlin : (fun s : ℝ ↦ prodToHalf3 (s, x')) =
          fun s ↦ prodToHalf3 (0, x') + s • EuclideanSpace.single 2 1 := funext fun s ↦ by
        rw [prodToHalf3_eq_symm_bt]
        have h1 : (s, x') = (0, x') + s • (1, (0 : Euc2)) := by ext <;> simp
        rw [h1, map_add, map_smul, ← prodToHalf3_eq_symm_bt, prodToHalf3_norm_unit_bt]
      rw [hlin]
      simpa using ((hasDerivAt_id t).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add (prodToHalf3 (0, x'))
    have hre : HasDerivAt (fun s : ℝ ↦ (u (prodToHalf3 (s, x'))).re)
        (partialDerivReal 2 (fun y ↦ (u y).re) (prodToHalf3 (t, x'))) t := by
      have hf := (hur.2.1.differentiable (by simp)).differentiableAt (x := prodToHalf3 (t, x'))
      exact (hf.hasFDerivAt.comp_hasDerivAt t hg).congr_deriv rfl
    have him : HasDerivAt (fun s : ℝ ↦ (u (prodToHalf3 (s, x'))).im)
        (partialDerivReal 2 (fun y ↦ (u y).im) (prodToHalf3 (t, x'))) t := by
      have hf := (hui.2.1.differentiable (by simp)).differentiableAt (x := prodToHalf3 (t, x'))
      exact (hf.hasFDerivAt.comp_hasDerivAt t hg).congr_deriv rfl
    have hc := (hre.smul_const (1 : ℂ)).add (him.smul_const Complex.I)
    refine hc.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp only [Complex.real_smul, mul_one]; exact (Complex.re_add_im _).symm
    · rw [hDu2_eq]; simp only [Complex.real_smul, mul_one]; ring
  obtain ⟨M, hMpos, hM_u, hM_Du⟩ : ∃ M : ℝ, 0 < M ∧
      (∀ z : ℝ × Euc2, M ≤ ‖z.1‖ ∨ M ≤ ‖z.2‖ → u (prodToHalf3 z) = 0) ∧
      (∀ z : ℝ × Euc2, M ≤ ‖z.1‖ ∨ M ≤ ‖z.2‖ → Du2 (prodToHalf3 z) = 0) := by
    obtain ⟨R₀, hR₀⟩ := (hu_cs.union hDu2_cs).isBounded.subset_ball (0 : Euclid3)
    have hnorm_le : ∀ z : ℝ × Euc2, ‖z.1‖ ≤ ‖prodToHalf3 z‖ ∧ ‖z.2‖ ≤ ‖prodToHalf3 z‖ :=
      fun z ↦ ⟨by
        have h2 : prodToHalf3 z 2 = z.1 := by rw [← half3ToProd_fst, half3ToProd_prodToHalf3]
        have := PiLp.norm_apply_le (prodToHalf3 z) 2
        rwa [h2] at this, by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ?_
        rw [Fin.sum_univ_two, Fin.sum_univ_three]
        have h0 : prodToHalf3 z 0 = z.2 0 := by
          simpa [half3ToProd_prodToHalf3] using (half3ToProd_snd_apply (prodToHalf3 z) 0).symm
        have h1' : prodToHalf3 z 1 = z.2 1 := by
          simpa [half3ToProd_prodToHalf3] using (half3ToProd_snd_apply (prodToHalf3 z) 1).symm
        rw [h0, h1']; linarith [sq_nonneg ‖prodToHalf3 z 2‖]⟩
    refine ⟨max R₀ 1, by positivity, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · by_contra hne
      have hmem : ‖prodToHalf3 z‖ < R₀ :=
        mem_ball_zero_iff.mp (hR₀ (Or.inl (subset_tsupport _ hne)))
      rcases hz with h | h <;> linarith [(hnorm_le z).1, (hnorm_le z).2, le_max_left R₀ 1]
    · by_contra hne
      have hmem : ‖prodToHalf3 z‖ < R₀ :=
        mem_ball_zero_iff.mp (hR₀ (Or.inr (subset_tsupport _ hne)))
      rcases hz with h | h <;> linarith [(hnorm_le z).1, (hnorm_le z).2, le_max_left R₀ 1]
  obtain ⟨Mu, hMu⟩ := hu_cs.exists_bound_of_continuous hu_cd.continuous
  obtain ⟨MD, hMD⟩ := hDu2_cs.exists_bound_of_continuous hDu2_cont
  have hMu_nn : 0 ≤ Mu := (norm_nonneg _).trans (hMu 0)
  have hMD_nn : 0 ≤ MD := (norm_nonneg _).trans (hMD 0)
  obtain ⟨δ, R, Cψ, hδ, hδR, hCψ_nn, _, hzero, hdec⟩ := sliceTest_fourier_decay 2 ψ
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μz : Measure (ℝ × Euc2) := μt.prod (volume : Measure Euc2)
  let e_f : (ℝ × Euc2) × (ℝ × Euc2) → ℂ := fun p ↦
    Complex.exp (2 * Real.pi * Complex.I * (⟪p.1.2, p.2.2⟫_ℝ : ℂ))
  let G1 : (ℝ × Euc2) × (ℝ × Euc2) → ℂ := fun p ↦
    -(u (prodToHalf3 p.1) * (e_f p * S1 p.2.1 p.1.1 (-p.2.2) *
      (blTau r p.2.2 * 𝓕 (sliceTest ψ p.2.1) p.2.2)))
  let G2 : (ℝ × Euc2) × (ℝ × Euc2) → ℂ := fun p ↦
    Du2 (prodToHalf3 p.1) * (e_f p * S2 p.2.1 p.1.1 (-p.2.2) * 𝓕 (sliceTest ψ p.2.1) p.2.2)
  have hprod_cont : Continuous prodToHalf3 := by
    rw [prodToHalf3_eq_symm_bt]; exact half3ToProdEquiv.symm.continuous
  have he_cont : Continuous e_f :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_inner.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)))))
  have htau_cont : Continuous (fun p : (ℝ × Euc2) × (ℝ × Euc2) ↦ blTau r p.2.2) := by
    have hrew : (fun p : (ℝ × Euc2) × (ℝ × Euc2) ↦ blTau r p.2.2) =
        fun p ↦ 2 * Real.pi * Complex.I * (p.2.2 r : ℂ) := funext fun p ↦ blTau_apply r p.2.2
    rw [hrew]
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 _ r).comp (continuous_snd.comp continuous_snd)))
  have hFψ_cont : Continuous (fun p : (ℝ × Euc2) × (ℝ × Euc2) ↦
      𝓕 (sliceTest ψ p.2.1) p.2.2) :=
    (continuous_fourier_sliceTest ψ).comp continuous_snd
  have hG1_ae : AEStronglyMeasurable G1 (μz.prod μz) :=
    (((hu_cd.continuous.comp (hprod_cont.comp continuous_fst)).aestronglyMeasurable).mul
      (((he_cont.aestronglyMeasurable.mul (aestronglyMeasurable_sym_prod_hh hS1))).mul
        (htau_cont.mul hFψ_cont).aestronglyMeasurable)).neg
  have hG2_ae : AEStronglyMeasurable G2 (μz.prod μz) :=
    ((hDu2_cont.comp (hprod_cont.comp continuous_fst)).aestronglyMeasurable).mul
      (((he_cont.aestronglyMeasurable.mul (aestronglyMeasurable_sym_prod_hh hS2))).mul
        hFψ_cont.aestronglyMeasurable)
  let cδ : ℝ := (min 1 ((δ * Real.pi) ^ 2))⁻¹
  have hcδ_nn : 0 ≤ cδ := inv_nonneg.mpr (le_min zero_le_one (sq_nonneg _))
  let D1 : ℝ := Mu * ((Ca : ℝ) * (2 * Real.pi * (Real.sqrt ‖lam‖ + 4 * Real.pi + 1)) * cδ * Cψ)
  let D2 : ℝ := MD * ((Ca : ℝ) * (4 * Real.pi) * cδ * Cψ)
  let dom_z : ℝ × Euc2 → ℝ :=
    (Ioc (0 : ℝ) M ×ˢ closedBall (0 : Euc2) M).indicator fun _ ↦ (1 : ℝ)
  let dom_w : ℝ × Euc2 → ℝ := fun w ↦
    (Icc δ R).indicator (fun _ ↦ (1 : ℝ)) w.1 * ((1 + ‖w.2‖ ^ 2) ^ 2)⁻¹
  have hdom_z_int : Integrable dom_z μz := by
    have h1 : Integrable ((Ioc (0 : ℝ) M).indicator fun _ ↦ (1 : ℝ)) μt :=
      (integrableOn_const
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
        measurableSet_Ioc |>.mono_measure Measure.restrict_le_self
    have h2 : Integrable ((closedBall (0 : Euc2) M).indicator fun _ ↦ (1 : ℝ)) volume :=
      (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    have heq : dom_z = fun z ↦
        (Ioc (0 : ℝ) M).indicator (fun _ ↦ (1 : ℝ)) z.1 *
          (closedBall (0 : Euc2) M).indicator (fun _ ↦ (1 : ℝ)) z.2 := funext fun z ↦ by
      by_cases h1' : z.1 ∈ Ioc 0 M <;> by_cases h2' : z.2 ∈ closedBall (0 : Euc2) M <;>
        simp [dom_z, h1', h2']
    rw [heq]; exact h1.mul_prod h2
  have hdom_w_int : Integrable dom_w μz := by
    have h1 : Integrable ((Icc δ R).indicator fun _ ↦ (1 : ℝ)) μt :=
      (integrableOn_const
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
        measurableSet_Icc |>.mono_measure Measure.restrict_le_self
    exact h1.mul_prod
      (integrable_inv_one_add_norm_sq_pow (V := Euc2) (m := 2)
        (by rw [finrank_euclideanSpace_fin]; norm_num))
  have ha_bd : ∀ ξ' : Euc2, ξ' ≠ 0 → ‖a ξ'‖ ≤ (Ca : ℝ) := fun ξ' hξ' ↦ by
    have h := ha.2 0 (by norm_num) ξ' hξ'
    simpa [norm_iteratedFDeriv_zero] using h
  have hdom_ae : ∀ᵐ p : (ℝ × Euc2) × (ℝ × Euc2) ∂(μz.prod μz),
      0 < p.1.1 ∧ 0 < p.2.1 ∧ p.2.2 ≠ 0 := by
    have h1 : ∀ᵐ z : ℝ × Euc2 ∂μz, 0 < z.1 := by
      have : ∀ᵐ t : ℝ ∂μt, 0 < t := ae_restrict_mem measurableSet_Ioi
      exact Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst) |>.mpr
        (this.mono fun t ht ↦ Eventually.of_forall fun _ ↦ ht)
    have h2 : ∀ᵐ w : ℝ × Euc2 ∂μz, 0 < w.1 ∧ w.2 ≠ 0 := by
      have ht : ∀ᵐ t : ℝ ∂μt, 0 < t := ae_restrict_mem measurableSet_Ioi
      have hξ : ∀ᵐ ξ' : Euc2 ∂volume, ξ' ≠ 0 := Measure.ae_ne volume 0
      exact Measure.ae_prod_iff_ae_ae
        ((measurableSet_lt measurable_const measurable_fst).inter
          (isOpen_compl_singleton.measurableSet.preimage measurable_snd)) |>.mpr
        (ht.mono fun y hy ↦ hξ.mono fun ξ' hξ' ↦ ⟨hy, hξ'⟩)
    exact Measure.ae_prod_iff_ae_ae
      ((measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
          (isOpen_compl_singleton.measurableSet.preimage
            (measurable_snd.comp measurable_snd)))) |>.mpr
      (h1.mono fun z hz ↦ h2.mono fun w hw ↦ ⟨hz, hw.1, hw.2⟩)
  have hG1_int : Integrable G1 (μz.prod μz) := by
    refine ((hdom_z_int.mul_prod hdom_w_int).const_mul D1).mono' hG1_ae ?_
    filter_upwards [hdom_ae] with ⟨⟨t, x'⟩, ⟨y, ξ'⟩⟩ ⟨ht, hy, hξ'⟩
    have hξn : -ξ' ≠ 0 := neg_ne_zero.mpr hξ'
    by_cases hyI : y ∈ Icc δ R
    · by_cases hzI : (t, x') ∈ Ioc (0 : ℝ) M ×ˢ closedBall (0 : Euc2) M
      · have he1 : ‖Complex.exp (-(t : ℂ) * blB lam (-ξ'))‖ ≤ 1 := by
          rw [Complex.norm_exp, show (-(t : ℂ) * blB lam (-ξ')).re = -(t * (blB lam (-ξ')).re)
            by simp, Real.exp_le_one_iff]
          linarith [mul_pos ht (re_blB_pos hlam (-ξ'))]
        have he2 : ‖Complex.exp (-(t : ℂ) * blA (-ξ'))‖ ≤ 1 := by
          rw [Complex.norm_exp, blA_apply, show (-(t : ℂ) * ((2 * Real.pi * ‖-ξ'‖ : ℝ) : ℂ)).re =
            -(t * (2 * Real.pi * ‖-ξ'‖)) by simp, Real.exp_le_one_iff]
          have : 0 ≤ t * (2 * Real.pi * ‖-ξ'‖) := by positivity
          linarith
        have hS1_bd : ‖S1 y t (-ξ')‖ ≤ (Ca : ℝ) * (Real.sqrt ‖lam‖ + 4 * Real.pi * ‖ξ'‖) *
            (cδ * (1 + ‖ξ'‖ ^ 2)⁻¹) := by
          rw [hS1eq y hy t ht (-ξ') hξn, norm_mul, norm_mul]
          have hmid : ‖-blB lam (-ξ') * Complex.exp (-(t : ℂ) * blB lam (-ξ')) +
              blA (-ξ') * Complex.exp (-(t : ℂ) * blA (-ξ'))‖ ≤
              Real.sqrt ‖lam‖ + 4 * Real.pi * ‖ξ'‖ := by
            calc _ ≤ ‖-blB lam (-ξ') * Complex.exp (-(t : ℂ) * blB lam (-ξ'))‖ +
                  ‖blA (-ξ') * Complex.exp (-(t : ℂ) * blA (-ξ'))‖ := norm_add_le _ _
              _ = ‖blB lam (-ξ')‖ * ‖Complex.exp (-(t : ℂ) * blB lam (-ξ'))‖ +
                  ‖blA (-ξ')‖ * ‖Complex.exp (-(t : ℂ) * blA (-ξ'))‖ := by
                    simp only [norm_mul, norm_neg]
              _ ≤ (Real.sqrt ‖lam‖ + 2 * Real.pi * ‖-ξ'‖) * 1 +
                  (2 * Real.pi * ‖-ξ'‖) * 1 := by
                    gcongr
                    · exact norm_blB_le_hh hlam (-ξ')
                    · rw [blA_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
              _ = Real.sqrt ‖lam‖ + 4 * Real.pi * ‖ξ'‖ := by rw [norm_neg]; ring
          have hdecB := norm_exp_neg_blB_le_decay hlam hδ hyI.1 (-ξ')
          rw [norm_neg] at hdecB
          exact mul_le_mul (mul_le_mul (ha_bd (-ξ') hξn) hmid (norm_nonneg _) Ca.coe_nonneg)
            hdecB (norm_nonneg _) (by positivity)
        have hpoly : 2 * Real.pi * ‖ξ'‖ * (Real.sqrt ‖lam‖ + 4 * Real.pi * ‖ξ'‖) ≤
            (2 * Real.pi * (Real.sqrt ‖lam‖ + 4 * Real.pi + 1)) * (1 + ‖ξ'‖ ^ 2) := by
          have h1 : ‖ξ'‖ ≤ 1 + ‖ξ'‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ'‖ - 1)]
          have h2 : ‖ξ'‖ ^ 2 ≤ 1 + ‖ξ'‖ ^ 2 := by linarith
          calc 2 * Real.pi * ‖ξ'‖ * (Real.sqrt ‖lam‖ + 4 * Real.pi * ‖ξ'‖)
              = 2 * Real.pi * Real.sqrt ‖lam‖ * ‖ξ'‖ + 8 * Real.pi ^ 2 * ‖ξ'‖ ^ 2 := by ring
            _ ≤ 2 * Real.pi * Real.sqrt ‖lam‖ * (1 + ‖ξ'‖ ^ 2) +
                  8 * Real.pi ^ 2 * (1 + ‖ξ'‖ ^ 2) := by gcongr
            _ ≤ (2 * Real.pi * (Real.sqrt ‖lam‖ + 4 * Real.pi + 1)) * (1 + ‖ξ'‖ ^ 2) := by
                nlinarith [Real.pi_pos, sq_nonneg ‖ξ'‖]
        have hne : (1 + ‖ξ'‖ ^ 2) ≠ 0 := by positivity
        simp only [G1, e_f, norm_neg, norm_mul, norm_exp_two_pi_I_inner_hh, one_mul, dom_z, dom_w,
          indicator_of_mem hzI, indicator_of_mem hyI]
        calc ‖u (prodToHalf3 (t, x'))‖ * (‖S1 y t (-ξ')‖ *
              (‖blTau r ξ'‖ * ‖𝓕 (sliceTest ψ y) ξ'‖))
            ≤ Mu * (((Ca : ℝ) * (Real.sqrt ‖lam‖ + 4 * Real.pi * ‖ξ'‖) *
                (cδ * (1 + ‖ξ'‖ ^ 2)⁻¹)) * ((2 * Real.pi * ‖ξ'‖) *
                  (Cψ / (1 + ‖ξ'‖ ^ 2) ^ 2))) := by
              gcongr
              · exact hMu _
              · exact norm_blTau_le_hh r ξ'
              · exact hdec y ξ'
          _ = Mu * (Ca : ℝ) * cδ * Cψ * (2 * Real.pi * ‖ξ'‖ *
                (Real.sqrt ‖lam‖ + 4 * Real.pi * ‖ξ'‖)) *
                ((1 + ‖ξ'‖ ^ 2)⁻¹ * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹) := by ring
          _ ≤ Mu * (Ca : ℝ) * cδ * Cψ *
                ((2 * Real.pi * (Real.sqrt ‖lam‖ + 4 * Real.pi + 1)) * (1 + ‖ξ'‖ ^ 2)) *
                ((1 + ‖ξ'‖ ^ 2)⁻¹ * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹) := by gcongr
          _ = D1 * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹ := by dsimp only [D1]; field_simp [hne]
      · have hu0 : u (prodToHalf3 (t, x')) = 0 := by
          apply hM_u
          simp only [mem_prod, mem_Ioc, mem_closedBall_zero_iff, not_and_or, not_le] at hzI
          rcases hzI with h | h
          · rcases h with h | h
            · exact absurd ht h
            · exact Or.inl (by rw [Real.norm_of_nonneg ht.le]; linarith)
          · exact Or.inr h.le
        simp only [G1, hu0, zero_mul, neg_zero, norm_zero, dom_z, indicator_of_notMem hzI, zero_mul,
          mul_zero, le_refl]
    · have hψ0 : 𝓕 (sliceTest ψ y) ξ' = 0 := by rw [hzero y hyI]; simp
      simp only [G1, hψ0, mul_zero, neg_zero, norm_zero, dom_w, indicator_of_notMem hyI, zero_mul,
        mul_zero, le_refl]
  have hG2_int : Integrable G2 (μz.prod μz) := by
    refine ((hdom_z_int.mul_prod hdom_w_int).const_mul D2).mono' hG2_ae ?_
    filter_upwards [hdom_ae] with ⟨⟨t, x'⟩, ⟨y, ξ'⟩⟩ ⟨ht, hy, hξ'⟩
    have hξn : -ξ' ≠ 0 := neg_ne_zero.mpr hξ'
    by_cases hyI : y ∈ Icc δ R
    · by_cases hzI : (t, x') ∈ Ioc (0 : ℝ) M ×ˢ closedBall (0 : Euc2) M
      · have he1 : ‖Complex.exp (-(t : ℂ) * blB lam (-ξ'))‖ ≤ 1 := by
          rw [Complex.norm_exp, show (-(t : ℂ) * blB lam (-ξ')).re = -(t * (blB lam (-ξ')).re)
            by simp, Real.exp_le_one_iff]
          linarith [mul_pos ht (re_blB_pos hlam (-ξ'))]
        have he2 : ‖Complex.exp (-(t : ℂ) * blA (-ξ'))‖ ≤ 1 := by
          rw [Complex.norm_exp, blA_apply, show (-(t : ℂ) * ((2 * Real.pi * ‖-ξ'‖ : ℝ) : ℂ)).re =
            -(t * (2 * Real.pi * ‖-ξ'‖)) by simp, Real.exp_le_one_iff]
          have : 0 ≤ t * (2 * Real.pi * ‖-ξ'‖) := by positivity
          linarith
        have hS2_bd : ‖S2 y t (-ξ')‖ ≤ (Ca : ℝ) * (4 * Real.pi * ‖ξ'‖) *
            (cδ * (1 + ‖ξ'‖ ^ 2)⁻¹) := by
          rw [hS2eq y hy t ht (-ξ') hξn, norm_mul, norm_mul, norm_mul]
          have hmid : ‖Complex.exp (-(t : ℂ) * blB lam (-ξ')) -
              Complex.exp (-(t : ℂ) * blA (-ξ'))‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by linarith)
          have htau := norm_blTau_le_hh r (-ξ')
          rw [norm_neg] at htau
          have hdecB := norm_exp_neg_blB_le_decay hlam hδ hyI.1 (-ξ')
          rw [norm_neg] at hdecB
          calc ‖a (-ξ')‖ * ‖blTau r (-ξ')‖ * ‖Complex.exp (-(t : ℂ) * blB lam (-ξ')) -
                Complex.exp (-(t : ℂ) * blA (-ξ'))‖ * ‖Complex.exp (-(y : ℂ) * blB lam (-ξ'))‖
              ≤ (Ca : ℝ) * (2 * Real.pi * ‖ξ'‖) * 2 * (cδ * (1 + ‖ξ'‖ ^ 2)⁻¹) := by
                gcongr; exact ha_bd (-ξ') hξn
            _ = (Ca : ℝ) * (4 * Real.pi * ‖ξ'‖) * (cδ * (1 + ‖ξ'‖ ^ 2)⁻¹) := by ring
        have h1 : ‖ξ'‖ ≤ 1 + ‖ξ'‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ'‖ - 1)]
        have hne : (1 + ‖ξ'‖ ^ 2) ≠ 0 := by positivity
        simp only [G2, e_f, norm_mul, norm_exp_two_pi_I_inner_hh, one_mul, dom_z, dom_w,
          indicator_of_mem hzI, indicator_of_mem hyI]
        calc ‖Du2 (prodToHalf3 (t, x'))‖ * (‖S2 y t (-ξ')‖ * ‖𝓕 (sliceTest ψ y) ξ'‖)
            ≤ MD * (((Ca : ℝ) * (4 * Real.pi * ‖ξ'‖) * (cδ * (1 + ‖ξ'‖ ^ 2)⁻¹)) *
                (Cψ / (1 + ‖ξ'‖ ^ 2) ^ 2)) := by
              gcongr
              · exact hMD _
              · exact hdec y ξ'
          _ = MD * (Ca : ℝ) * (4 * Real.pi) * cδ * Cψ * ‖ξ'‖ *
                ((1 + ‖ξ'‖ ^ 2)⁻¹ * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹) := by ring
          _ ≤ MD * (Ca : ℝ) * (4 * Real.pi) * cδ * Cψ * (1 + ‖ξ'‖ ^ 2) *
                ((1 + ‖ξ'‖ ^ 2)⁻¹ * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹) := by gcongr
          _ = D2 * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹ := by dsimp only [D2]; field_simp [hne]
      · have hDu0 : Du2 (prodToHalf3 (t, x')) = 0 := by
          apply hM_Du
          simp only [mem_prod, mem_Ioc, mem_closedBall_zero_iff, not_and_or, not_le] at hzI
          rcases hzI with h | h
          · rcases h with h | h
            · exact absurd ht h
            · exact Or.inl (by rw [Real.norm_of_nonneg ht.le]; linarith)
          · exact Or.inr h.le
        simp only [G2, hDu0, zero_mul, norm_zero, dom_z, indicator_of_notMem hzI, zero_mul,
          mul_zero, le_refl]
    · have hψ0 : 𝓕 (sliceTest ψ y) ξ' = 0 := by rw [hzero y hyI]; simp
      simp only [G2, hψ0, mul_zero, norm_zero, dom_w, indicator_of_notMem hyI, zero_mul,
        mul_zero, le_refl]
  have hme_prod : MeasurableEmbedding prodToHalf3 := by
    rw [prodToHalf3_eq_symm_bt]
    exact half3ToProdEquiv.symm.toHomeomorph.measurableEmbedding
  have hchg1 : -∫ x in halfSpace3, u x *
        blTest (blTranspose S1) (partialTestTang r ψ) (half3ToProd x) =
      ∫ z : ℝ × Euc2, ∫ w : ℝ × Euc2, G1 (z, w) ∂μz ∂μz := by
    rw [← measurePreserving_prodToHalf3_hs.integral_comp (g := fun x ↦ u x *
      blTest (blTranspose S1) (partialTestTang r ψ) (half3ToProd x)) hme_prod, ← integral_neg,
      μHalf]
    refine integral_congr_ae ?_
    filter_upwards [hG1_int.prod_right_ae] with z hz_int
    rw [half3ToProd_prodToHalf3, blTest_apply]
    simp_rw [blTranspose_apply, fourier_sliceTest_partialTestTang_bt r ψ]
    have hpull : -(u (prodToHalf3 z) *
        ∫ y in Ioi (0 : ℝ), ∫ ξ' : Euc2,
          Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) * S1 y z.1 (-ξ') *
            (blTau r ξ' * 𝓕 (sliceTest ψ y) ξ')) =
        ∫ y in Ioi (0 : ℝ), ∫ ξ' : Euc2, G1 (z, (y, ξ')) := by
      rw [← integral_const_mul, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [← integral_const_mul, ← integral_neg]
    rw [hpull, ← integral_prod (fun w ↦ G1 (z, w)) hz_int]
  have hchg2 : ∫ x in halfSpace3, Du2 x * blTest (blTranspose S2) ψ (half3ToProd x) =
      ∫ z : ℝ × Euc2, ∫ w : ℝ × Euc2, G2 (z, w) ∂μz ∂μz := by
    rw [← measurePreserving_prodToHalf3_hs.integral_comp (g := fun x ↦ Du2 x *
      blTest (blTranspose S2) ψ (half3ToProd x)) hme_prod, μHalf]
    refine integral_congr_ae ?_
    filter_upwards [hG2_int.prod_right_ae] with z hz_int
    rw [half3ToProd_prodToHalf3, blTest_apply]
    simp_rw [blTranspose_apply]
    have hpull : Du2 (prodToHalf3 z) *
        ∫ y in Ioi (0 : ℝ), ∫ ξ' : Euc2,
          Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) * S2 y z.1 (-ξ') *
            𝓕 (sliceTest ψ y) ξ' =
        ∫ y in Ioi (0 : ℝ), ∫ ξ' : Euc2, G2 (z, (y, ξ')) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [← integral_const_mul]
    rw [hpull, ← integral_prod (fun w ↦ G2 (z, w)) hz_int]
  change (-∫ x in halfSpace3, u x * blTest (blTranspose S1) (partialTestTang r ψ) (half3ToProd x)) +
      ∫ x in halfSpace3, Du2 x * blTest (blTranspose S2) ψ (half3ToProd x) = 0
  rw [hchg1, hchg2, ← integral_add hG1_int.integral_prod_left hG2_int.integral_prod_left]
  have hsum_z : (fun z ↦ (∫ w, G1 (z, w) ∂μz) + ∫ w, G2 (z, w) ∂μz) =ᵐ[μz]
      fun z ↦ ∫ w, (G1 (z, w) + G2 (z, w)) ∂μz := by
    filter_upwards [hG1_int.prod_right_ae, hG2_int.prod_right_ae] with z hz1 hz2
    exact (integral_add hz1 hz2).symm
  rw [integral_congr_ae hsum_z, integral_integral_swap (hG1_int.add hG2_int)]
  have hw_ae : ∀ᵐ w : ℝ × Euc2 ∂μz, 0 < w.1 ∧ w.2 ≠ 0 := by
    have ht : ∀ᵐ t : ℝ ∂μt, 0 < t := ae_restrict_mem measurableSet_Ioi
    have hξ : ∀ᵐ ξ' : Euc2 ∂volume, ξ' ≠ 0 := Measure.ae_ne volume 0
    exact Measure.ae_prod_iff_ae_ae
      ((measurableSet_lt measurable_const measurable_fst).inter
        (isOpen_compl_singleton.measurableSet.preimage measurable_snd)) |>.mpr
      (ht.mono fun y hy ↦ hξ.mono fun ξ' hξ' ↦ ⟨hy, hξ'⟩)
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hw_ae, (hG1_int.add hG2_int).prod_left_ae] with ⟨y, ξ'⟩ ⟨hy, hξ'⟩ hint_z
  have hξn : -ξ' ≠ 0 := neg_ne_zero.mpr hξ'
  change ∫ z : ℝ × Euc2, (G1 + G2) (z, (y, ξ')) ∂μz = 0
  rw [integral_prod_symm _ hint_z]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x' ↦ ?_)
  let Cw : ℂ := Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
    a (-ξ') * blTau r (-ξ') * Complex.exp (-(y : ℂ) * blB lam (-ξ')) * 𝓕 (sliceTest ψ y) ξ'
  let Φt : ℝ → ℂ := fun t ↦ u (prodToHalf3 (t, x')) *
    (Complex.exp (-(t : ℂ) * blB lam (-ξ')) - Complex.exp (-(t : ℂ) * blA (-ξ')))
  let dΦt : ℝ → ℂ := fun t ↦
    Du2 (prodToHalf3 (t, x')) *
      (Complex.exp (-(t : ℂ) * blB lam (-ξ')) - Complex.exp (-(t : ℂ) * blA (-ξ'))) +
    u (prodToHalf3 (t, x')) *
      (-blB lam (-ξ') * Complex.exp (-(t : ℂ) * blB lam (-ξ')) +
        blA (-ξ') * Complex.exp (-(t : ℂ) * blA (-ξ')))
  have hpt : ∀ t > 0, G1 ((t, x'), (y, ξ')) + G2 ((t, x'), (y, ξ')) = Cw * dΦt t := fun t ht ↦ by
    dsimp only [G1, G2, e_f, Cw, dΦt]
    rw [hS1eq y hy t ht (-ξ') hξn, hS2eq y hy t ht (-ξ') hξn]
    have htau_n : blTau r (-ξ') = -blTau r ξ' := by rw [blTau_apply, blTau_apply]; simp
    rw [htau_n]; ring
  change ∫ t in Ioi (0 : ℝ), (G1 ((t, x'), (y, ξ')) + G2 ((t, x'), (y, ξ'))) = 0
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  have hvan : ∀ t ∈ Ioi (0 : ℝ), t ∉ Ioc (0 : ℝ) M → dΦt t = 0 := fun t ht hnot ↦ by
    have hMt : M ≤ ‖t‖ := by
      rw [Real.norm_of_nonneg ht.le]
      simp only [mem_Ioc, not_and_or, not_le] at hnot
      exact (hnot.resolve_left (not_not.mpr ht)).le
    simp only [dΦt, hM_u (t, x') (Or.inl hMt), hM_Du (t, x') (Or.inl hMt), zero_mul, add_zero]
  have hIoi_eq : ∫ t in Ioi (0 : ℝ), dΦt t = ∫ t in Ioc (0 : ℝ) M, dΦt t := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · by_cases htm : t ∈ Ioc (0 : ℝ) M
      · simp [ht, htm]
      · simp [ht, htm, hvan t ht htm]
    · have htm : t ∉ Ioc (0 : ℝ) M := fun h ↦ ht h.1
      simp [ht, htm]
  rw [hIoi_eq, ← intervalIntegral.integral_of_le hMpos.le]
  have hΦ_deriv : ∀ t ∈ uIcc (0 : ℝ) M, HasDerivAt Φt (dΦt t) t := fun t _ ↦ by
    have hd1 := hhasDeriv x' t
    have hd2 := (hasDerivAt_exp_neg_mul_const (blB lam (-ξ')) t).sub
      (hasDerivAt_exp_neg_mul_const (blA (-ξ')) t)
    exact (hd1.mul hd2).congr_deriv (by dsimp only [dΦt, Pi.sub_apply]; ring)
  have hdΦ_cont : Continuous dΦt :=
    ((hDu2_cont.comp (hprod_cont.comp (continuous_id.prodMk continuous_const))).mul
      ((Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const)).sub
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const)))).add
      ((hu_cd.continuous.comp (hprod_cont.comp (continuous_id.prodMk continuous_const))).mul
        ((continuous_const.mul (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.neg.mul continuous_const))).add
          (continuous_const.mul (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.neg.mul continuous_const)))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv (hdΦ_cont.intervalIntegrable 0 M)]
  have hΦM : Φt M = 0 := by
    dsimp only [Φt]
    rw [hM_u (M, x') (Or.inl (by rw [Real.norm_of_nonneg hMpos.le])), zero_mul]
  have hΦ0 : Φt 0 = 0 := by simp [Φt]
  rw [hΦM, hΦ0, sub_self, mul_zero]

/-- **Vanishing Boundary-Layer Difference-Exponential IBP Identity**: for any order-2 Mihlin
multiplier $a(\xi')$ and $v \in W^{1,q}(\mathbb{R}^3_+)$,
`blOp3 (a (-B e^{-yB} + A e^{-yA}) e^{-xB}) (∂_r v) +
blOp3 (a τ_r (e^{-yB} - e^{-yA}) e^{-xB}) (∂_2 v) = 0`
almost everywhere on `halfSpace3`. -/
theorem blOp3_diff_exp_ibp_zero {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca) (r : Fin 2)
    {S1 S2 : ℝ → ℝ → Euc2 → ℂ} {A1 A2 : ℝ≥0}
    (hS1 : IsHardyMihlinSymbol S1 A1) (hS2 : IsHardyMihlinSymbol S2 A2)
    (hS1eq : ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      S1 x y ξ' = a ξ' * (-blB lam ξ' * Complex.exp (-(y : ℂ) * blB lam ξ') +
        blA ξ' * Complex.exp (-(y : ℂ) * blA ξ')) * Complex.exp (-(x : ℂ) * blB lam ξ'))
    (hS2eq : ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      S2 x y ξ' = a ξ' * blTau r ξ' * (Complex.exp (-(y : ℂ) * blB lam ξ') -
        Complex.exp (-(y : ℂ) * blA ξ')) * Complex.exp (-(x : ℂ) * blB lam ξ'))
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3)
    (hgrad : HasWeakGradScalarOn halfSpace3 v Dv) :
    (fun x ↦ blOp3 hq hS1 ((EuclideanSpace.proj (𝕜 := ℂ) r.castSucc).comp_memLp' hDv) x +
      blOp3 hq hS2 ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hDv) x) =ᵐ[μHs3] 0 := by
  let Dvr : MemLp (fun x ↦ Dv x r.castSucc) (pQ3 q) μHs3 :=
    (EuclideanSpace.proj (𝕜 := ℂ) r.castSucc).comp_memLp' hDv
  let Dv2 : MemLp (fun x ↦ Dv x 2) (pQ3 q) μHs3 :=
    (EuclideanSpace.proj (𝕜 := ℂ) (2 : Fin 3)).comp_memLp' hDv
  let F : Euclid3 → ℂ := fun x ↦ blOp3 hq hS1 Dvr x + blOp3 hq hS2 Dv2 x
  have hF_mem : MemLp F (pQ3 q) μHs3 := (blOp3_memLp hq hS1 Dvr).add (blOp3_memLp hq hS2 Dv2)
  have hF_loc : LocallyIntegrableOn F halfSpace3 volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (hF_mem.locallyIntegrable (ofReal_q_gt_one_hh hq).le)
  have hpair_zero : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn halfSpace3 φ →
      ∫ x in halfSpace3, F x * (φ x : ℂ) = 0 := by
    intro φ hφ
    have hφu : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
    have hi1 := integrableOn_mul_cc_hs_hh hq (blOp3_memLp hq hS1 Dvr) hφu
    have hi2 := integrableOn_mul_cc_hs_hh hq (blOp3_memLp hq hS2 Dv2) hφu
    have hrew : (fun x ↦ F x * (φ x : ℂ)) =
        fun x ↦ blOp3 hq hS1 Dvr x * (φ x : ℂ) + blOp3 hq hS2 Dv2 x * (φ x : ℂ) :=
      funext fun x ↦ by dsimp only [F]; ring
    rw [hrew, integral_add hi1 hi2, blOp3_duality hq hS1 Dvr hφ, blOp3_duality hq hS2 Dv2 hφ]
    let ψ : 𝓓(halfProdOpen Euc2, ℂ) := testOfReal3 hφ
    have htang := blOp3_tang_ibp_test hq hS1 r hv hDv hgrad ψ
    have htang' : ∫ x in halfSpace3, Dv x r.castSucc * blTest (blTranspose S1) ψ (half3ToProd x) =
        -∫ x in halfSpace3, v x * blTest (blTranspose S1) (partialTestTang r ψ) (half3ToProd x) :=
      by linear_combination htang
    rw [htang']
    obtain ⟨φseq, hφ_test, hφ_f, hφ_Df⟩ :=
      exists_seq_cc_univ_tendsto_w1q_halfSpace3 hq hv hDv hgrad
    have hbl1 := blTest_transpose_memLp_hs3 hq hS1 (partialTestTang r ψ)
    have hbl2 := blTest_transpose_memLp_hs3 hq hS2 ψ
    have hseq_mem : ∀ n, MemLp (φseq n) (pQ3 q) μHs3 ∧
        MemLp (fun x ↦ classicalGradScalar3C (φseq n) x 2) (pQ3 q) μHs3 := fun n ↦ by
      obtain ⟨hr, hi⟩ := isSmoothCompactComplexTestOn_iff.mp (hφ_test n)
      have hm_r : ∀ {g : Euclid3 → ℝ}, IsSmoothCompactSupportedOn Set.univ g →
          MemLp (fun x ↦ (g x : ℂ)) (pQ3 q) μHs3 := fun {g} hg ↦
        ((Complex.continuous_ofReal.comp hg.2.1.continuous).memLp_of_hasCompactSupport
          (hg.1.comp_left Complex.ofReal_zero)).restrict halfSpace3
      refine ⟨?_, ?_⟩
      · rw [show φseq n = fun x ↦ ((φseq n x).re : ℂ) + Complex.I * ((φseq n x).im : ℂ) by
          ext x; have h := (Complex.re_add_im (φseq n x)).symm; rw [mul_comm] at h; exact h]
        exact (hm_r hr).add ((hm_r hi).const_mul Complex.I)
      · have hφ_cd : ContDiff ℝ ∞ (φseq n) := by
          rw [show φseq n = fun x ↦ ((φseq n x).re : ℂ) + Complex.I * ((φseq n x).im : ℂ) by
            ext x; have h := (Complex.re_add_im (φseq n x)).symm; rw [mul_comm] at h; exact h]
          exact (Complex.ofRealCLM.contDiff.comp hr.2.1).add
            (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hi.2.1))
        rw [show (fun x ↦ classicalGradScalar3C (φseq n) x 2) = fun x ↦
          (partialDerivReal 2 (fun y ↦ (φseq n y).re) x : ℂ) +
            Complex.I * (partialDerivReal 2 (fun y ↦ (φseq n y).im) x : ℂ) from
          funext fun x ↦ by
            rw [classicalGradScalar3C_apply, partialDerivComplex_eq_re_add_I_im hφ_cd]]
        exact (hm_r (hr.partialDerivReal 2)).add
          ((hm_r (hi.partialDerivReal 2)).const_mul Complex.I)
    have ht1 : Tendsto (fun n ↦
        -∫ x in halfSpace3, φseq n x *
          blTest (blTranspose S1) (partialTestTang r ψ) (half3ToProd x))
        atTop (𝓝 (-∫ x in halfSpace3, v x *
          blTest (blTranspose S1) (partialTestTang r ψ) (half3ToProd x))) := by
      apply Tendsto.neg; rw [Metric.tendsto_nhds]; intro ε hε
      have hmul : Tendsto (fun n ↦ lpNorm (fun x ↦ φseq n x - v x) (pQ3 q) μHs3 *
          lpNorm (fun x ↦ blTest (blTranspose S1) (partialTestTang r ψ) (half3ToProd x))
            (pQ3 (q / (q - 1))) μHs3) atTop (𝓝 0) := by simpa using hφ_f.mul_const _
      filter_upwards [(Metric.tendsto_nhds.mp hmul) ε hε] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (lpNorm_nonneg_hh _ _ _)
        (lpNorm_nonneg_hh _ _ _))] at hn
      rw [dist_eq_norm, ← integral_sub (integrableOn_mul_halfSpace3_hh hq (hseq_mem n).1 hbl1)
        (integrableOn_mul_halfSpace3_hh hq hv hbl1)]
      have heq : (fun x ↦ φseq n x * blTest (blTranspose S1) (partialTestTang r ψ) (half3ToProd x) -
          v x * blTest (blTranspose S1) (partialTestTang r ψ) (half3ToProd x)) =
          fun x ↦ (φseq n x - v x) *
            blTest (blTranspose S1) (partialTestTang r ψ) (half3ToProd x) :=
        funext fun x ↦ by ring
      rw [heq]
      exact (norm_integral_mul_hs_le_hh hq ((hseq_mem n).1.sub hv) hbl1).trans_lt hn
    have ht2 : Tendsto (fun n ↦
        ∫ x in halfSpace3, classicalGradScalar3C (φseq n) x 2 *
          blTest (blTranspose S2) ψ (half3ToProd x))
        atTop (𝓝 (∫ x in halfSpace3, Dv x 2 * blTest (blTranspose S2) ψ (half3ToProd x))) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have hmul : Tendsto (fun n ↦
          lpNorm (fun x ↦ classicalGradScalar3C (φseq n) x 2 - Dv x 2) (pQ3 q) μHs3 *
          lpNorm (fun x ↦ blTest (blTranspose S2) ψ (half3ToProd x))
            (pQ3 (q / (q - 1))) μHs3) atTop (𝓝 0) := by simpa using (hφ_Df 2).mul_const _
      filter_upwards [(Metric.tendsto_nhds.mp hmul) ε hε] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (lpNorm_nonneg_hh _ _ _)
        (lpNorm_nonneg_hh _ _ _))] at hn
      rw [dist_eq_norm, ← integral_sub (integrableOn_mul_halfSpace3_hh hq (hseq_mem n).2 hbl2)
        (integrableOn_mul_halfSpace3_hh hq Dv2 hbl2)]
      have heq : (fun x ↦ classicalGradScalar3C (φseq n) x 2 *
            blTest (blTranspose S2) ψ (half3ToProd x) -
            Dv x 2 * blTest (blTranspose S2) ψ (half3ToProd x)) =
          fun x ↦ (classicalGradScalar3C (φseq n) x 2 - Dv x 2) *
            blTest (blTranspose S2) ψ (half3ToProd x) := funext fun x ↦ by ring
      rw [heq]
      exact (norm_integral_mul_hs_le_hh hq ((hseq_mem n).2.sub Dv2) hbl2).trans_lt hn
    have hsum := ht1.add ht2
    exact tendsto_nhds_unique hsum
      (tendsto_const_nhds.congr fun n ↦
        (smooth_diff_exp_ibp_zero hlam ha r hS1 hS2 hS1eq hS2eq ψ (hφ_test n)).symm)
  exact (ae_restrict_iff' measurableSet_halfSpace3).mpr
    (isOpen_halfSpace3.ae_eq_zero_of_integral_contDiff_smul_eq_zero hF_loc
      fun φ hφ_cd hφ_cs hφ_sub ↦ by
        have hφ : IsSmoothCompactSupportedOn halfSpace3 φ := ⟨hφ_cs, hφ_cd, hφ_sub⟩
        have h0 := hpair_zero φ hφ
        have heq : (fun x ↦ φ x • F x) = fun x ↦ F x * (φ x : ℂ) := funext fun x ↦ by
          rw [Complex.real_smul, mul_comm]
        change ∫ x, φ x • F x = 0
        rw [heq, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
        · exact h0
        · have hφ0 : φ x = 0 := by
            by_contra hne; exact hx (hφ_sub (subset_tsupport _ hne))
          simp [hφ0])

end DiffExpIbp

end TauCeti.PDE

end
