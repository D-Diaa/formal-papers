module

public import PaperLib.Probability.FreeProbability.BooleanConvolution.Maassen
public import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Continuous Boolean Convolution Powers, Symmetric Squares, and the Boolean Central Limit Flow

This module develops continuous Boolean convolution powers `μ^{⊎ t}` (`0 ≤ t`), finite-family
Boolean convolution `⊎_{i ∈ A} μ_i`, symmetric square pushforwards `μ^{(2)} = μ.map (· ^ 2)` and
negative-axis Stieltjes calculus on `[0, ∞)`, the inverse Maassen representation `Φ⁻¹` on
centered unit-variance laws `P_{0,1}(ℝ)` with fourth-moment identities, and the continuous-time
Boolean central limit flow `μ_t = D_{t^{-1/2}}(μ^{⊎ t})` converging weakly to the Rademacher law
as `t → +∞`.

## Main declarations

* `PaperLib.ProbabilityTheory.symBernoulli_eq_rademacherMeasure`,
  `PaperLib.ProbabilityTheory.isNegInvariant_booleanConv`: bridge identifying `symBernoulli` with
  `TauCeti.Probability.rademacherMeasure` and symmetry preservation under Boolean convolution.
* `PaperLib.ProbabilityTheory.booleanConvRealPow`: continuous Boolean convolution power `μ^{⊎ t}`
  (`0 ≤ t`) characterized by `F_{μ^{⊎ t}}(z) = z - t * K_μ(z)` on `ℂ⁺`, with
  `booleanConvRealPow_add`, `booleanConvRealPow_mul`, `booleanConvRealPow_map_mul`, and
  `isNegInvariant_booleanConvRealPow`.
* `PaperLib.ProbabilityTheory.finsetBooleanConv`: finite-set Boolean convolution `⊎_{i ∈ A} μ_i`
  over any `Finset ι`, with `selfEnergy_finsetBooleanConv`, `finsetBooleanConv_insert`,
  `finsetBooleanConv_union`, and `finsetBooleanConv_const`.
* `PaperLib.ProbabilityTheory.sqMap`,
  `PaperLib.ProbabilityTheory.cauchyTransform_eq_mul_cauchyTransform_sqMap`,
  `PaperLib.ProbabilityTheory.sqMap_booleanConv`,
  `PaperLib.ProbabilityTheory.sqMap_finsetBooleanConv`:
  square pushforward `x ↦ x ^ 2` and `(μ ⊎ ν)^{(2)} = μ^{(2)} ⊎ ν^{(2)}` for symmetric laws.
* `PaperLib.ProbabilityTheory.negCauchy`, `PaperLib.ProbabilityTheory.negSelfEnergy`,
  `PaperLib.ProbabilityTheory.monotoneOn_negSelfEnergy`,
  `PaperLib.ProbabilityTheory.booleanConvRealPow_Iio_zero`,
  `PaperLib.ProbabilityTheory.negCauchy_booleanConvRealPow`: negative-axis Stieltjes transform and
  self-energy for laws supported on `[0, ∞)` and preservation of `[0, ∞)` support.
* `PaperLib.ProbabilityTheory.maassenInvMeasure`: inverse Maassen map `Φ⁻¹(μ)` for `μ ∈ P_{0,1}(ℝ)`
  with `maassenMeasure_maassenInvMeasure`, `maassenInvMeasure_maassenMeasure`, and fourth-moment
  identities `integrable_sq_maassenInvMeasure`, `integral_id_maassenInvMeasure`,
  `integral_sq_maassenInvMeasure`, `sub_one_sub_sq_integral_cube_nonneg`.
* `PaperLib.ProbabilityTheory.booleanCLTFlow`, `PaperLib.ProbabilityTheory.booleanCLTFlowProb`,
  `PaperLib.ProbabilityTheory.booleanCLTFlow_booleanCLTFlow`,
  `PaperLib.ProbabilityTheory.booleanCLTFlow_maassenMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_booleanCLTFlowProb`: the Boolean central limit semigroup and
  weak convergence to `TauCeti.Probability.rademacherMeasure`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set ProbabilityTheory
open scoped Topology ComplexConjugate ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Rademacher bridge and reflection-symmetry helpers -/

/-- `ProbabilityTheory.symBernoulli` coincides with `TauCeti.Probability.rademacherMeasure`. -/
@[simp]
theorem symBernoulli_eq_rademacherMeasure :
    symBernoulli = TauCeti.Probability.rademacherMeasure :=
  Measure.ext_of_cauchyTransform fun z _ ↦ by
    rw [cauchyTransform_eq_integral, cauchyTransform_eq_integral, integral_symBernoulli,
      TauCeti.Probability.integral_rademacherMeasure]

private lemma map_neg_one_mul_eq_self (μ : Measure ℝ) [μ.IsNegInvariant] :
    μ.map (fun x : ℝ ↦ (-1 : ℝ) * x) = μ := by
  rw [show (fun x : ℝ ↦ (-1 : ℝ) * x) = (fun x : ℝ ↦ -x) by ext x; ring, Measure.map_neg_eq_self]

private lemma isNegInvariant_of_map_neg_one_mul_eq {μ : Measure ℝ}
    (h : μ.map (fun x : ℝ ↦ (-1 : ℝ) * x) = μ) : μ.IsNegInvariant :=
  ⟨by rw [Measure.neg_def, show (Neg.neg : ℝ → ℝ) = fun x ↦ (-1 : ℝ) * x by ext x; ring, h]⟩

private lemma isProbabilityMeasure_map_const_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c : ℝ) : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ c * x)) :=
  ⟨by rw [Measure.map_apply (measurable_const_mul c) MeasurableSet.univ]; simp⟩

/-- Boolean convolution preserves negation invariance (`x ↦ -x`) of probability measures. -/
instance isNegInvariant_booleanConv (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [μ.IsNegInvariant] [ν.IsNegInvariant] :
    (booleanConv μ ν).IsNegInvariant :=
  isNegInvariant_of_map_neg_one_mul_eq <| by
    rw [booleanConv_map_mul μ ν (by norm_num : (-1 : ℝ) ≠ 0),
      map_neg_one_mul_eq_self μ, map_neg_one_mul_eq_self ν]

/-! ### 2. Continuous Boolean convolution powers `booleanConvRealPow` -/

/-- Existence and uniqueness of the `t`-th Boolean convolution power `μ^{⊎ t}` (`0 ≤ t`),
characterized by `F_{μ^{⊎ t}}(z) = z - t K_μ(z)` on `ℂ⁺`. -/
theorem existsUnique_booleanConvRealPow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) :
    ∃! ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      ∀ z : ℂ, 0 < z.im → recipCauchyTransform ρ z = z - (t : ℂ) * selfEnergy μ z := by
  refine existsUnique_isProbabilityMeasure_recipCauchyTransform_eq
    (differentiableOn_id.sub
      ((differentiableOn_selfEnergy (IsProbabilityMeasure.ne_zero μ)).const_mul (t : ℂ)))
    (fun z hz ↦ ?_) ?_
  · simp only [Complex.sub_im, Complex.im_ofReal_mul]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht (im_selfEnergy_le_zero (μ := μ) hz)]
  · have hlim : Tendsto
        (fun y : ℝ ↦ (1 : ℂ) - (t : ℂ) * (selfEnergy μ ((y : ℂ) * I) / ((y : ℂ) * I)))
        atTop (𝓝 ((1 : ℂ) - (t : ℂ) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_selfEnergy_div_mul_I (μ := μ)))
    simp only [mul_zero, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') I_ne_zero
    rw [sub_div, div_self hyI, mul_div_assoc]

/-- The **continuous Boolean convolution power** `μ^{⊎ t}` (`t ≥ 0`) of `μ`, characterized by
`F_{μ^{⊎ t}}(z) = z - t K_μ(z)` on `ℂ⁺` (and `Measure.dirac 0` outside the guard). -/
def booleanConvRealPow (μ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  @dite _ (IsProbabilityMeasure μ ∧ 0 ≤ t) (Classical.propDecidable _)
    (fun h ↦ let _ := h.1; Classical.choose (existsUnique_booleanConvRealPow μ h.2).exists)
    (fun _ ↦ Measure.dirac 0)

/-- Definitional unfolding of `booleanConvRealPow`. -/
theorem booleanConvRealPow_def (μ : Measure ℝ) (t : ℝ) :
    booleanConvRealPow μ t =
      @dite _ (IsProbabilityMeasure μ ∧ 0 ≤ t) (Classical.propDecidable _)
        (fun h ↦ let _ := h.1; Classical.choose (existsUnique_booleanConvRealPow μ h.2).exists)
        (fun _ ↦ Measure.dirac 0) := by
  rw [booleanConvRealPow]

/-- `booleanConvRealPow μ t` is always a Borel probability measure. -/
instance isProbabilityMeasure_booleanConvRealPow (μ : Measure ℝ) (t : ℝ) :
    IsProbabilityMeasure (booleanConvRealPow μ t) := by
  rw [booleanConvRealPow_def]; split_ifs with h
  · let _ := h.1; exact (Classical.choose_spec (existsUnique_booleanConvRealPow μ h.2).exists).1
  · infer_instance

/-- Reciprocal Cauchy transform of `μ^{⊎ t}` (`0 ≤ t`) on `ℂ⁺`: `F_{μ^{⊎ t}}(z) = z - t K_μ(z)`. -/
theorem recipCauchyTransform_booleanConvRealPow (μ : Measure ℝ) [hμ : IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    recipCauchyTransform (booleanConvRealPow μ t) z = z - (t : ℂ) * selfEnergy μ z := by
  rw [booleanConvRealPow_def, dite_eq_left ⟨hμ, ht⟩]
  exact (Classical.choose_spec (existsUnique_booleanConvRealPow μ ht).exists).2 z hz

/-- Self-energy of `μ^{⊎ t}` (`0 ≤ t`) on `ℂ⁺`: `K_{μ^{⊎ t}}(z) = t K_μ(z)`. -/
theorem selfEnergy_booleanConvRealPow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    selfEnergy (booleanConvRealPow μ t) z = (t : ℂ) * selfEnergy μ z := by
  rw [selfEnergy_def, recipCauchyTransform_booleanConvRealPow μ ht hz]; ring

/-- Uniqueness characterization of `booleanConvRealPow`. -/
theorem eq_booleanConvRealPow_of_recipCauchyTransform {μ ρ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ z : ℂ, 0 < z.im → recipCauchyTransform ρ z = z - (t : ℂ) * selfEnergy μ z) :
    ρ = booleanConvRealPow μ t :=
  Measure.ext_of_recipCauchyTransform fun z hz ↦ by
    rw [h z hz, recipCauchyTransform_booleanConvRealPow μ ht hz]

@[simp] theorem booleanConvRealPow_zero (μ : Measure ℝ) :
    booleanConvRealPow μ 0 = Measure.dirac 0 := by
  by_cases hμ : IsProbabilityMeasure μ
  · exact (eq_booleanConvRealPow_of_recipCauchyTransform le_rfl fun _ _ ↦ by simp).symm
  · rw [booleanConvRealPow_def, dite_eq_right (fun h ↦ hμ h.1)]

@[simp] theorem booleanConvRealPow_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    booleanConvRealPow μ 1 = μ :=
  (eq_booleanConvRealPow_of_recipCauchyTransform zero_le_one fun _ _ ↦ by
    rw [Complex.ofReal_one, one_mul, recipCauchyTransform_eq_sub_selfEnergy]).symm

@[simp] theorem booleanConvRealPow_natCast (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    booleanConvRealPow μ (n : ℝ) = booleanConvPow μ n :=
  (eq_booleanConvRealPow_of_recipCauchyTransform (Nat.cast_nonneg n) fun z hz ↦ by
    rw [recipCauchyTransform_booleanConvPow μ n hz, selfEnergy_def]; push_cast; ring).symm

@[simp] theorem booleanConvRealPow_dirac (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    booleanConvRealPow (Measure.dirac a) t = Measure.dirac (t * a) :=
  (eq_booleanConvRealPow_of_recipCauchyTransform ht fun _ _ ↦ by simp [Complex.ofReal_mul]).symm

/-- Additive semigroup law: `μ^{⊎ (s + t)} = μ^{⊎ s} ⊎ μ^{⊎ t}` for `0 ≤ s` and `0 ≤ t`. -/
theorem booleanConvRealPow_add (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    booleanConvRealPow μ (s + t) =
      booleanConv (booleanConvRealPow μ s) (booleanConvRealPow μ t) :=
  Measure.ext_of_recipCauchyTransform fun z hz ↦ by
    rw [recipCauchyTransform_booleanConvRealPow μ (add_nonneg hs ht) hz,
      recipCauchyTransform_booleanConv _ _ hz,
      recipCauchyTransform_booleanConvRealPow μ hs hz,
      recipCauchyTransform_booleanConvRealPow μ ht hz]; push_cast; ring

/-- Multiplicative composition law: `(μ^{⊎ s})^{⊎ t} = μ^{⊎ (s * t)}` for `0 ≤ s` and `0 ≤ t`. -/
theorem booleanConvRealPow_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    booleanConvRealPow (booleanConvRealPow μ s) t = booleanConvRealPow μ (s * t) :=
  Measure.ext_of_recipCauchyTransform fun z hz ↦ by
    rw [recipCauchyTransform_booleanConvRealPow _ ht hz,
      selfEnergy_booleanConvRealPow μ hs hz,
      recipCauchyTransform_booleanConvRealPow μ (mul_nonneg hs ht) hz]; push_cast; ring

private lemma selfEnergy_conj (ρ : Measure ℝ) (w : ℂ) :
    selfEnergy ρ (conj w) = conj (selfEnergy ρ w) := by
  rw [selfEnergy_def, selfEnergy_def, recipCauchyTransform_def, recipCauchyTransform_def,
    cauchyTransform_def, cauchyTransform_def, Measure.resolventTransform_conj,
    ← map_neg, ← map_inv₀, ← map_sub]

private lemma selfEnergy_map_mul (μ : Measure ℝ) {c : ℝ} (hc : c ≠ 0) (z : ℂ) :
    selfEnergy (μ.map (fun x : ℝ ↦ c * x)) z = (c : ℂ) * selfEnergy μ (z / c) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  rw [selfEnergy_def, selfEnergy_def, recipCauchyTransform_map_mul μ hc z]; field_simp [hc']

/-- Dilation equivariance: `D_c(μ^{⊎ t}) = (D_c μ)^{⊎ t}` for `0 ≤ t` and `c ≠ 0`. -/
theorem booleanConvRealPow_map_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) {c : ℝ} (hc : c ≠ 0) :
    (booleanConvRealPow μ t).map (fun x : ℝ ↦ c * x) =
      booleanConvRealPow (μ.map (fun x : ℝ ↦ c * x)) t := by
  have : IsProbabilityMeasure ((booleanConvRealPow μ t).map (fun x : ℝ ↦ c * x)) :=
    isProbabilityMeasure_map_const_mul _ c
  have : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ c * x)) := isProbabilityMeasure_map_const_mul μ c
  refine eq_booleanConvRealPow_of_recipCauchyTransform ht fun z hz ↦ ?_
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  rw [recipCauchyTransform_map_mul _ hc z, selfEnergy_map_mul μ hc z]
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hzc : 0 < (conj (z / c)).im := by
      have him : (z / (c : ℂ)).im = z.im / c := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]; ring
      simp only [Complex.conj_im, him]; linarith [div_neg_of_pos_of_neg hz hneg]
    have hconj_eq := recipCauchyTransform_booleanConvRealPow μ ht hzc
    have hFconj (ρ : Measure ℝ) (w : ℂ) :
        recipCauchyTransform ρ (conj w) = conj (recipCauchyTransform ρ w) := by
      rw [recipCauchyTransform_eq_sub_selfEnergy, recipCauchyTransform_eq_sub_selfEnergy,
        selfEnergy_conj, map_sub]
    rw [hFconj, selfEnergy_conj] at hconj_eq
    have hraw : recipCauchyTransform (booleanConvRealPow μ t) (z / c) =
        z / c - (t : ℂ) * selfEnergy μ (z / c) :=
      (starRingEnd ℂ).injective <| by
        simpa only [map_sub, map_mul, Complex.conj_ofReal] using hconj_eq
    rw [hraw]; field_simp [hc']
  · have hzc : 0 < (z / (c : ℂ)).im := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
      exact mul_pos (inv_pos.2 hpos) hz
    rw [recipCauchyTransform_booleanConvRealPow μ ht hzc]; field_simp [hc']

/-- Continuous Boolean convolution powers preserve negation invariance. -/
theorem isNegInvariant_booleanConvRealPow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] {t : ℝ} (ht : 0 ≤ t) :
    (booleanConvRealPow μ t).IsNegInvariant :=
  isNegInvariant_of_map_neg_one_mul_eq <| by
    rw [booleanConvRealPow_map_mul μ ht (by norm_num : (-1 : ℝ) ≠ 0), map_neg_one_mul_eq_self μ]

/-! ### 3. Finite-set Boolean convolution `finsetBooleanConv` -/

/-- Binary Boolean convolution bundled on `ProbabilityMeasure ℝ`. -/
def booleanConvProb (μ ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  (booleanConv (μ : Measure ℝ) (ν : Measure ℝ)).toProbabilityMeasure

/-- Definitional unfolding of `booleanConvProb`. -/
theorem booleanConvProb_def (μ ν : ProbabilityMeasure ℝ) :
    booleanConvProb μ ν = (booleanConv (μ : Measure ℝ) (ν : Measure ℝ)).toProbabilityMeasure := by
  rw [booleanConvProb]

@[simp] theorem coe_booleanConvProb (μ ν : ProbabilityMeasure ℝ) :
    (booleanConvProb μ ν : Measure ℝ) = booleanConv μ ν := by
  rw [booleanConvProb_def, Measure.coe_toProbabilityMeasure]

instance instCommutativeBooleanConvProb : Std.Commutative booleanConvProb :=
  ⟨fun μ ν ↦ ProbabilityMeasure.toMeasure_injective (by simp [booleanConv_comm])⟩

instance instAssociativeBooleanConvProb : Std.Associative booleanConvProb :=
  ⟨fun μ ν ρ ↦ ProbabilityMeasure.toMeasure_injective (by simp [booleanConv_assoc])⟩

/-- **Finite-set Boolean convolution** `⊎_{i ∈ A} μ_i` of `μ : ι → Measure ℝ` over `A : Finset ι`.
Folds `booleanConvProb` when `∀ i ∈ A, IsProbabilityMeasure (μ i)`, else `Measure.dirac 0`. -/
def finsetBooleanConv {ι : Type*} (μ : ι → Measure ℝ) (A : Finset ι) : Measure ℝ :=
  @dite _ (∀ i ∈ A, IsProbabilityMeasure (μ i)) (Classical.propDecidable _)
    (fun h ↦ ProbabilityMeasure.toMeasure <|
      A.attach.fold booleanConvProb (Measure.dirac 0).toProbabilityMeasure
        (fun x ↦ @Measure.toProbabilityMeasure _ _ (μ x.1) (h x.1 x.2)))
    (fun _ ↦ Measure.dirac 0)

/-- Definitional unfolding of `finsetBooleanConv`. -/
theorem finsetBooleanConv_def {ι : Type*} (μ : ι → Measure ℝ) (A : Finset ι) :
    finsetBooleanConv μ A =
      @dite _ (∀ i ∈ A, IsProbabilityMeasure (μ i)) (Classical.propDecidable _)
        (fun h ↦ ProbabilityMeasure.toMeasure <|
          A.attach.fold booleanConvProb (Measure.dirac 0).toProbabilityMeasure
            (fun x ↦ @Measure.toProbabilityMeasure _ _ (μ x.1) (h x.1 x.2)))
        (fun _ ↦ Measure.dirac 0) := by
  rw [finsetBooleanConv]

/-- `finsetBooleanConv μ A` is always a Borel probability measure. -/
instance isProbabilityMeasure_finsetBooleanConv {ι : Type*} (μ : ι → Measure ℝ) (A : Finset ι) :
    IsProbabilityMeasure (finsetBooleanConv μ A) := by
  rw [finsetBooleanConv_def]; split_ifs <;> infer_instance

@[simp] theorem finsetBooleanConv_empty {ι : Type*} (μ : ι → Measure ℝ) :
    finsetBooleanConv μ ∅ = Measure.dirac 0 := by
  rw [finsetBooleanConv_def, dite_eq_left (by simp)]; simp

private lemma selfEnergy_fold_booleanConvProb {α : Type*} (s : Finset α)
    (f : α → ProbabilityMeasure ℝ) {z : ℂ} (hz : 0 < z.im) :
    selfEnergy (ProbabilityMeasure.toMeasure
      (s.fold booleanConvProb (Measure.dirac 0).toProbabilityMeasure f)) z =
      ∑ a ∈ s, selfEnergy (f a : Measure ℝ) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.fold_insert ha, coe_booleanConvProb, selfEnergy_booleanConv _ _ hz, ih,
        Finset.sum_insert ha]

/-- Additivity of the Boolean self-energy over a finite set (`0 < z.im`). -/
theorem selfEnergy_finsetBooleanConv {ι : Type*} (μ : ι → Measure ℝ) (A : Finset ι)
    (hμ : ∀ i ∈ A, IsProbabilityMeasure (μ i)) {z : ℂ} (hz : 0 < z.im) :
    selfEnergy (finsetBooleanConv μ A) z = ∑ i ∈ A, selfEnergy (μ i) z := by
  rw [finsetBooleanConv_def, dite_eq_left hμ, selfEnergy_fold_booleanConvProb _ _ hz]
  exact Finset.sum_attach A fun i ↦ selfEnergy (μ i) z

/-- Reciprocal Cauchy transform of `finsetBooleanConv` on `ℂ⁺`. -/
theorem recipCauchyTransform_finsetBooleanConv {ι : Type*} (μ : ι → Measure ℝ) (A : Finset ι)
    (hμ : ∀ i ∈ A, IsProbabilityMeasure (μ i)) {z : ℂ} (hz : 0 < z.im) :
    recipCauchyTransform (finsetBooleanConv μ A) z = z - ∑ i ∈ A, selfEnergy (μ i) z := by
  rw [recipCauchyTransform_eq_sub_selfEnergy, selfEnergy_finsetBooleanConv μ A hμ hz]

@[simp] theorem finsetBooleanConv_singleton {ι : Type*} (μ : ι → Measure ℝ) (i : ι)
    [IsProbabilityMeasure (μ i)] : finsetBooleanConv μ {i} = μ i := by
  have hμ : ∀ j ∈ ({i} : Finset ι), IsProbabilityMeasure (μ j) := fun j hj ↦ by
    rw [Finset.mem_singleton.1 hj]; infer_instance
  refine Measure.ext_of_recipCauchyTransform fun z hz ↦ ?_
  rw [recipCauchyTransform_finsetBooleanConv μ {i} hμ hz, Finset.sum_singleton,
    ← recipCauchyTransform_eq_sub_selfEnergy]

/-- Inserting `i ∉ A` splits off a Boolean convolution factor `μ i`. -/
theorem finsetBooleanConv_insert {ι : Type*} [DecidableEq ι] (μ : ι → Measure ℝ)
    {i : ι} {A : Finset ι} (hi : i ∉ A) (hμ : ∀ j ∈ insert i A, IsProbabilityMeasure (μ j)) :
    finsetBooleanConv μ (insert i A) = booleanConv (μ i) (finsetBooleanConv μ A) := by
  have : IsProbabilityMeasure (μ i) := hμ i (Finset.mem_insert_self i A)
  have hA : ∀ j ∈ A, IsProbabilityMeasure (μ j) := fun j hj ↦ hμ j (Finset.mem_insert_of_mem hj)
  refine Measure.ext_of_recipCauchyTransform fun z hz ↦ ?_
  rw [recipCauchyTransform_finsetBooleanConv μ (insert i A) hμ hz, Finset.sum_insert hi,
    recipCauchyTransform_eq_sub_selfEnergy (booleanConv _ _), selfEnergy_booleanConv _ _ hz,
    selfEnergy_finsetBooleanConv μ A hA hz, sub_add_eq_sub_sub]

/-- Disjoint union of index sets corresponds to Boolean convolution. -/
theorem finsetBooleanConv_union {ι : Type*} [DecidableEq ι] (μ : ι → Measure ℝ)
    {A B : Finset ι} (hAB : Disjoint A B) (hμ : ∀ j ∈ A ∪ B, IsProbabilityMeasure (μ j)) :
    finsetBooleanConv μ (A ∪ B) =
      booleanConv (finsetBooleanConv μ A) (finsetBooleanConv μ B) := by
  have hA : ∀ j ∈ A, IsProbabilityMeasure (μ j) := fun j hj ↦ hμ j (Finset.mem_union_left B hj)
  have hB : ∀ j ∈ B, IsProbabilityMeasure (μ j) := fun j hj ↦ hμ j (Finset.mem_union_right A hj)
  refine Measure.ext_of_recipCauchyTransform fun z hz ↦ ?_
  rw [recipCauchyTransform_finsetBooleanConv μ (A ∪ B) hμ hz, Finset.sum_union hAB,
    recipCauchyTransform_eq_sub_selfEnergy (booleanConv _ _), selfEnergy_booleanConv _ _ hz,
    selfEnergy_finsetBooleanConv μ A hA hz, selfEnergy_finsetBooleanConv μ B hB hz]

/-- Finite-set Boolean convolution of a constant law `μ` equals `booleanConvPow μ A.card`. -/
theorem finsetBooleanConv_const {ι : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (A : Finset ι) : finsetBooleanConv (fun _ ↦ μ) A = booleanConvPow μ A.card :=
  Measure.ext_of_recipCauchyTransform fun z hz ↦ by
    rw [recipCauchyTransform_finsetBooleanConv (fun _ ↦ μ) A (fun _ _ ↦ inferInstance) hz,
      Finset.sum_const, nsmul_eq_mul, recipCauchyTransform_eq_sub_selfEnergy (booleanConvPow _ _),
      selfEnergy_booleanConvPow μ A.card hz]

/-- Dilation equivariance of finite-set Boolean convolution for `c ≠ 0`. -/
theorem finsetBooleanConv_map_mul {ι : Type*} (μ : ι → Measure ℝ) (A : Finset ι)
    (hμ : ∀ i ∈ A, IsProbabilityMeasure (μ i)) {c : ℝ} (hc : c ≠ 0) :
    (finsetBooleanConv μ A).map (fun x : ℝ ↦ c * x) =
      finsetBooleanConv (fun i ↦ (μ i).map (fun x : ℝ ↦ c * x)) A := by
  classical
  induction A using Finset.induction_on with
  | empty =>
      rw [finsetBooleanConv_empty, finsetBooleanConv_empty,
        Measure.map_dirac' (measurable_const_mul c)]; simp
  | insert i B hi ih =>
      have : IsProbabilityMeasure (μ i) := hμ i (Finset.mem_insert_self i B)
      have hmap : ∀ j ∈ insert i B, IsProbabilityMeasure ((μ j).map (fun x : ℝ ↦ c * x)) :=
        fun j hj ↦ @isProbabilityMeasure_map_const_mul (μ j) (hμ j hj) c
      have : IsProbabilityMeasure ((μ i).map (fun x : ℝ ↦ c * x)) :=
        hmap i (Finset.mem_insert_self i B)
      rw [finsetBooleanConv_insert μ hi hμ, booleanConv_map_mul _ _ hc,
        ih (fun j hj ↦ hμ j (Finset.mem_insert_of_mem hj)), finsetBooleanConv_insert _ hi hmap]

/-- Finite-set Boolean convolution preserves negation invariance. -/
theorem isNegInvariant_finsetBooleanConv {ι : Type*} (μ : ι → Measure ℝ) (A : Finset ι)
    (hμ : ∀ i ∈ A, IsProbabilityMeasure (μ i)) (hneg : ∀ i ∈ A, (μ i).IsNegInvariant) :
    (finsetBooleanConv μ A).IsNegInvariant := by
  refine isNegInvariant_of_map_neg_one_mul_eq ?_
  rw [finsetBooleanConv_map_mul μ A hμ (by norm_num : (-1 : ℝ) ≠ 0)]
  have hmap_prob : ∀ i ∈ A, IsProbabilityMeasure ((μ i).map (fun x : ℝ ↦ (-1 : ℝ) * x)) :=
    fun i hi ↦ @isProbabilityMeasure_map_const_mul (μ i) (hμ i hi) (-1)
  refine Measure.ext_of_recipCauchyTransform fun z hz ↦ ?_
  rw [recipCauchyTransform_finsetBooleanConv _ A hmap_prob hz,
    recipCauchyTransform_finsetBooleanConv μ A hμ hz]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have : (μ i).IsNegInvariant := hneg i hi
  rw [map_neg_one_mul_eq_self (μ i)]

/-! ### 4. Symmetric square pushforwards and negative-axis Stieltjes calculus -/

/-- The **square pushforward** `μ^{(2)} = μ.map (fun x ↦ x ^ 2)` of a Borel measure on `ℝ`. -/
def sqMap (μ : Measure ℝ) : Measure ℝ := μ.map (fun x : ℝ ↦ x ^ 2)

/-- Definitional unfolding of `sqMap`. -/
theorem sqMap_def (μ : Measure ℝ) : sqMap μ = μ.map (fun x : ℝ ↦ x ^ 2) := by rw [sqMap]

/-- The square pushforward of a probability measure is a probability measure. -/
instance isProbabilityMeasure_sqMap (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (sqMap μ) :=
  ⟨by rw [sqMap_def, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩

/-- Every square pushforward `sqMap μ` charges `(-∞, 0)` with mass `0`. -/
@[simp] theorem sqMap_Iio_zero (μ : Measure ℝ) : sqMap μ (Set.Iio 0) = 0 := by
  rw [sqMap_def, Measure.map_apply (by fun_prop) measurableSet_Iio]
  rw [show (fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iio (0 : ℝ) = ∅ by ext x; simp [not_lt.2 (sq_nonneg x)],
    measure_empty]

@[simp] theorem sqMap_dirac (a : ℝ) : sqMap (Measure.dirac a) = Measure.dirac (a ^ 2) := by
  rw [sqMap_def, Measure.map_dirac' (by fun_prop)]

/-- The square pushforward of the Rademacher law is `Measure.dirac 1`. -/
@[simp] theorem sqMap_rademacherMeasure :
    sqMap TauCeti.Probability.rademacherMeasure = Measure.dirac 1 :=
  Measure.ext_of_cauchyTransform fun z _ ↦ by
    have hm : AEStronglyMeasurable (fun y : ℝ ↦ (z - (y : ℂ))⁻¹)
        (TauCeti.Probability.rademacherMeasure.map (fun x : ℝ ↦ x ^ 2)) :=
      (by fun_prop : Measurable fun y : ℝ ↦ (z - (y : ℂ))⁻¹).aestronglyMeasurable
    rw [cauchyTransform_eq_integral, cauchyTransform_dirac, sqMap_def,
      integral_map (by fun_prop) hm, TauCeti.Probability.integral_rademacherMeasure]
    norm_num [Complex.real_smul]; ring

/-- Scaling law for `sqMap`: `(D_c μ)^{(2)} = D_{c^2}(μ^{(2)})` for every `c : ℝ`. -/
theorem sqMap_map_mul (μ : Measure ℝ) (c : ℝ) :
    sqMap (μ.map (fun x : ℝ ↦ c * x)) = (sqMap μ).map (fun x : ℝ ↦ c ^ 2 * x) := by
  rw [sqMap_def, sqMap_def, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext x; dsimp only [Function.comp_apply]; ring

/-- **Cauchy transform of a symmetric probability measure via its square pushforward:**
`G_μ(z) = z * G_{μ^{(2)}}(z^2)` for `0 < z.re` and `0 < z.im`. -/
theorem cauchyTransform_eq_mul_cauchyTransform_sqMap (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [μ.IsNegInvariant] {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    cauchyTransform μ z = z * cauchyTransform (sqMap μ) (z ^ 2) := by
  have hz2_im : 0 < (z ^ 2).im := by
    rw [show (z ^ 2).im = 2 * z.re * z.im by rw [sq, Complex.mul_im]; ring]; positivity
  have hint_sq : Integrable (fun y : ℝ ↦ (z ^ 2 - (y : ℂ))⁻¹) (sqMap μ) :=
    (integrable_resolvent_of_im_ne_zero (μ := sqMap μ) hz2_im.ne').neg.congr <|
      ae_of_all _ fun y ↦ by simp [resolvent, Ring.inverse_eq_inv', ← inv_neg, neg_sub]
  have hint_minus : Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) μ :=
    (integrable_resolvent_of_im_ne_zero (μ := μ) him.ne').neg.congr <|
      ae_of_all _ fun x ↦ by simp [resolvent, Ring.inverse_eq_inv', ← inv_neg, neg_sub]
  have hint_plus : Integrable (fun x : ℝ ↦ (z + (x : ℂ))⁻¹) μ :=
    hint_minus.comp_neg.congr (ae_of_all _ fun x ↦ by simp [sub_neg_eq_add])
  have hsym : ∫ x, (z + (x : ℂ))⁻¹ ∂μ = ∫ x, (z - (x : ℂ))⁻¹ ∂μ :=
    (integral_congr_ae (ae_of_all _ fun x ↦ by simp [sub_neg_eq_add])).trans
      (integral_neg_eq_self (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) μ)
  have hker (x : ℝ) :
      (z - (x : ℂ))⁻¹ + (z + (x : ℂ))⁻¹ = (2 * z) * (z ^ 2 - ((x ^ 2 : ℝ) : ℂ))⁻¹ := by
    have hm : z - (x : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
    have hp : z + (x : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
    rw [show z ^ 2 - ((x ^ 2 : ℝ) : ℂ) = (z - (x : ℂ)) * (z + (x : ℂ)) by push_cast; ring]
    field_simp [hm, hp]; ring
  have hmap_int : cauchyTransform (sqMap μ) (z ^ 2) = ∫ x, (z ^ 2 - ((x ^ 2 : ℝ) : ℂ))⁻¹ ∂μ := by
    have haesm := hint_sq.aestronglyMeasurable
    rw [sqMap_def] at haesm
    rw [cauchyTransform_eq_integral, sqMap_def, integral_map (by fun_prop) haesm]
  refine mul_left_cancel₀ (two_ne_zero' ℂ) ?_
  calc (2 : ℂ) * cauchyTransform μ z
      = ∫ x, ((z - (x : ℂ))⁻¹ + (z + (x : ℂ))⁻¹) ∂μ := by
          rw [integral_add hint_minus hint_plus, hsym, cauchyTransform_eq_integral]; ring
    _ = (2 : ℂ) * (z * cauchyTransform (sqMap μ) (z ^ 2)) := by
          rw [integral_congr_ae (ae_of_all _ hker), integral_const_mul, hmap_int]; ring

/-- **Reciprocal Cauchy transform of a symmetric law via its square pushforward:**
`F_μ(z) = F_{μ^{(2)}}(z^2) / z` for `0 < z.re` and `0 < z.im`. -/
theorem recipCauchyTransform_eq_recipCauchyTransform_sqMap_div (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [μ.IsNegInvariant] {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    recipCauchyTransform μ z = recipCauchyTransform (sqMap μ) (z ^ 2) / z := by
  rw [recipCauchyTransform_def, recipCauchyTransform_def,
    cauchyTransform_eq_mul_cauchyTransform_sqMap μ hre him, mul_inv, mul_comm, div_eq_mul_inv]

/-- **Self-energy of a symmetric law via its square pushforward:**
`K_μ(z) = K_{μ^{(2)}}(z^2) / z` for `0 < z.re` and `0 < z.im`. -/
theorem selfEnergy_eq_selfEnergy_sqMap_div (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [μ.IsNegInvariant] {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    selfEnergy μ z = selfEnergy (sqMap μ) (z ^ 2) / z := by
  have hzne : z ≠ 0 := fun h ↦ by simp [h] at him
  rw [selfEnergy_def, selfEnergy_def,
    recipCauchyTransform_eq_recipCauchyTransform_sqMap_div μ hre him]; field_simp [hzne]

private lemma selfEnergy_sqMap_eq_mul (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [μ.IsNegInvariant] {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    selfEnergy (sqMap μ) (z ^ 2) = z * selfEnergy μ z := by
  have hzne : z ≠ 0 := fun h ↦ by simp [h] at him
  rw [selfEnergy_eq_selfEnergy_sqMap_div μ hre him]; field_simp [hzne]

private lemma exists_re_pos_im_pos_sq_eq {w : ℂ} (hw : 0 < w.im) :
    ∃ z : ℂ, 0 < z.re ∧ 0 < z.im ∧ z ^ 2 = w := by
  have hns : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hplus : 0 < (‖w‖ + w.re) / 2 := by nlinarith [norm_nonneg w, sq_pos_of_pos hw]
  have hminus : 0 < (‖w‖ - w.re) / 2 := by nlinarith [norm_nonneg w, sq_pos_of_pos hw]
  set a : ℝ := Real.sqrt ((‖w‖ + w.re) / 2)
  set b : ℝ := Real.sqrt ((‖w‖ - w.re) / 2)
  have ha : 0 < a := Real.sqrt_pos.2 hplus
  have hb : 0 < b := Real.sqrt_pos.2 hminus
  have ha2 : a ^ 2 = (‖w‖ + w.re) / 2 := Real.sq_sqrt hplus.le
  have hb2 : b ^ 2 = (‖w‖ - w.re) / 2 := Real.sq_sqrt hminus.le
  have hab_sq : (2 * a * b) ^ 2 = w.im ^ 2 := by nlinarith
  have hab : 2 * a * b = w.im := by nlinarith [mul_pos ha hb]
  exact ⟨⟨a, b⟩, ha, hb, Complex.ext (by simp only [sq, Complex.mul_re]; linarith)
    (by simp only [sq, Complex.mul_im]; linarith)⟩

/-- **Square-convolution theorem for symmetric probability measures:**
`(μ ⊎ ν)^{(2)} = μ^{(2)} ⊎ ν^{(2)}`. -/
theorem sqMap_booleanConv (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.IsNegInvariant] [ν.IsNegInvariant] :
    sqMap (booleanConv μ ν) = booleanConv (sqMap μ) (sqMap ν) := by
  refine Measure.ext_of_recipCauchyTransform fun w hw ↦ ?_
  obtain ⟨z, hre, him, rfl⟩ := exists_re_pos_im_pos_sq_eq hw
  rw [recipCauchyTransform_eq_sub_selfEnergy, recipCauchyTransform_eq_sub_selfEnergy,
    selfEnergy_booleanConv (sqMap μ) (sqMap ν) hw,
    selfEnergy_sqMap_eq_mul (booleanConv μ ν) hre him, selfEnergy_booleanConv μ ν him, mul_add,
    ← selfEnergy_sqMap_eq_mul μ hre him, ← selfEnergy_sqMap_eq_mul ν hre him]

/-- **Square-convolution theorem for finite families of symmetric probability measures:**
`(⊎_{i ∈ A} μ_i)^{(2)} = ⊎_{i ∈ A} μ_i^{(2)}`. -/
theorem sqMap_finsetBooleanConv {ι : Type*} (μ : ι → Measure ℝ) (A : Finset ι)
    (hμ : ∀ i ∈ A, IsProbabilityMeasure (μ i)) (hneg : ∀ i ∈ A, (μ i).IsNegInvariant) :
    sqMap (finsetBooleanConv μ A) = finsetBooleanConv (fun i ↦ sqMap (μ i)) A := by
  have : (finsetBooleanConv μ A).IsNegInvariant := isNegInvariant_finsetBooleanConv μ A hμ hneg
  have hsq_prob : ∀ i ∈ A, IsProbabilityMeasure (sqMap (μ i)) :=
    fun i hi ↦ @isProbabilityMeasure_sqMap (μ i) (hμ i hi)
  refine Measure.ext_of_recipCauchyTransform fun w hw ↦ ?_
  obtain ⟨z, hre, him, rfl⟩ := exists_re_pos_im_pos_sq_eq hw
  rw [recipCauchyTransform_eq_sub_selfEnergy, recipCauchyTransform_eq_sub_selfEnergy,
    selfEnergy_finsetBooleanConv _ A hsq_prob hw,
    selfEnergy_sqMap_eq_mul (finsetBooleanConv μ A) hre him,
    selfEnergy_finsetBooleanConv μ A hμ him, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have : IsProbabilityMeasure (μ i) := hμ i hi
  have : (μ i).IsNegInvariant := hneg i hi
  exact (selfEnergy_sqMap_eq_mul (μ i) hre him).symm

/-- Square pushforward commutes with continuous Boolean convolution powers (`0 ≤ t`) for
symmetric probability measures: `(μ^{⊎ t})^{(2)} = (μ^{(2)})^{⊎ t}`. -/
theorem sqMap_booleanConvRealPow (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    {t : ℝ} (ht : 0 ≤ t) : sqMap (booleanConvRealPow μ t) = booleanConvRealPow (sqMap μ) t := by
  have : (booleanConvRealPow μ t).IsNegInvariant := isNegInvariant_booleanConvRealPow μ ht
  refine Measure.ext_of_recipCauchyTransform fun w hw ↦ ?_
  obtain ⟨z, hre, him, rfl⟩ := exists_re_pos_im_pos_sq_eq hw
  rw [recipCauchyTransform_eq_sub_selfEnergy, recipCauchyTransform_booleanConvRealPow _ ht hw,
    selfEnergy_sqMap_eq_mul (booleanConvRealPow μ t) hre him,
    selfEnergy_booleanConvRealPow μ ht him, selfEnergy_sqMap_eq_mul μ hre him]; ring

/-! #### Negative-axis Stieltjes calculus and `[0, ∞)` support preservation -/

/-- The **negative-axis Stieltjes transform** `h_ρ(s) = ∫ (x + s)⁻¹ dρ(x)` (`s > 0`). -/
def negCauchy (ρ : Measure ℝ) (s : ℝ) : ℝ := ∫ x, (x + s)⁻¹ ∂ρ

/-- Definitional unfolding of `negCauchy`. -/
theorem negCauchy_def (ρ : Measure ℝ) (s : ℝ) : negCauchy ρ s = ∫ x, (x + s)⁻¹ ∂ρ := by
  rw [negCauchy]

/-- The **negative-axis self-energy** `r_ρ(s) = (h_ρ(s))⁻¹ - s` (`s > 0`). -/
def negSelfEnergy (ρ : Measure ℝ) (s : ℝ) : ℝ := (negCauchy ρ s)⁻¹ - s

/-- Definitional unfolding of `negSelfEnergy`. -/
theorem negSelfEnergy_def (ρ : Measure ℝ) (s : ℝ) : negSelfEnergy ρ s = (negCauchy ρ s)⁻¹ - s := by
  rw [negSelfEnergy]

@[simp] theorem negCauchy_dirac (a s : ℝ) : negCauchy (Measure.dirac a) s = (a + s)⁻¹ := by
  rw [negCauchy_def, integral_dirac]

@[simp] theorem negSelfEnergy_dirac_zero (s : ℝ) : negSelfEnergy (Measure.dirac 0) s = 0 := by
  rw [negSelfEnergy_def, negCauchy_dirac, zero_add, inv_inv, sub_self]

private lemma ae_nonneg_of_Iio_zero {ρ : Measure ℝ} (hρ : ρ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂ρ, 0 ≤ x := by rw [ae_iff]; convert hρ using 2; ext x; simp

private lemma integrable_inv_add_of_Iio_zero {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ρ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ (x + s)⁻¹) ρ := by
  refine Integrable.of_bound ((measurable_id.add_const s).inv).aestronglyMeasurable s⁻¹ ?_
  filter_upwards [ae_nonneg_of_Iio_zero hρ] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith))]
  exact inv_anti₀ hs (by linarith)

/-- For a probability measure `ρ` concentrated on `[0, ∞)` and `0 < s`, `0 < negCauchy ρ s`. -/
theorem negCauchy_pos {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : ρ (Set.Iio 0) = 0)
    {s : ℝ} (hs : 0 < s) : 0 < negCauchy ρ s := by
  rw [negCauchy_def]
  have hf_nn : 0 ≤ᵐ[ρ] fun x : ℝ ↦ (x + s)⁻¹ := by
    filter_upwards [ae_nonneg_of_Iio_zero hρ] with x hx; exact inv_nonneg.2 (by linarith)
  rw [integral_pos_iff_support_of_nonneg_ae hf_nn (integrable_inv_add_of_Iio_zero hρ hs)]
  have hsub : Set.Ici (0 : ℝ) ⊆ Function.support (fun x : ℝ ↦ (x + s)⁻¹) := fun x hx ↦ by
    rw [Function.mem_support, ne_eq, inv_eq_zero]; linarith [show 0 ≤ x from hx]
  have hm := measure_union (Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge h2 h1)
    measurableSet_Ici (s₁ := Set.Iio (0 : ℝ)) (μ := ρ)
  rw [Iio_union_Ici, measure_univ, hρ, zero_add] at hm
  exact lt_of_lt_of_le (by rw [← hm]; exact zero_lt_one) (measure_mono hsub)

/-- For a probability measure `ρ` concentrated on `[0, ∞)` and `0 < s`, `negCauchy ρ s ≤ s⁻¹`. -/
theorem negCauchy_le_inv {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : ρ (Set.Iio 0) = 0)
    {s : ℝ} (hs : 0 < s) : negCauchy ρ s ≤ s⁻¹ := by
  rw [negCauchy_def]
  refine (integral_mono_ae (integrable_inv_add_of_Iio_zero hρ hs) (integrable_const s⁻¹) ?_).trans
    (by simp [probReal_univ])
  filter_upwards [ae_nonneg_of_Iio_zero hρ] with x hx; exact inv_anti₀ hs (by linarith)

/-- For a probability measure `ρ` concentrated on `[0, ∞)` and `0 < s`, `0 ≤ negSelfEnergy ρ s`. -/
theorem negSelfEnergy_nonneg {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : ρ (Set.Iio 0) = 0)
    {s : ℝ} (hs : 0 < s) : 0 ≤ negSelfEnergy ρ s := by
  rw [negSelfEnergy_def, sub_nonneg]
  simpa only [inv_inv] using inv_anti₀ (negCauchy_pos hρ hs) (negCauchy_le_inv hρ hs)

/-- Evaluation of the Cauchy transform on the negative real axis: `G_ρ(-s) = -h_ρ(s)`. -/
theorem cauchyTransform_neg_ofReal (ρ : Measure ℝ) (s : ℝ) :
    cauchyTransform ρ (-(s : ℂ)) = -(negCauchy ρ s : ℂ) := by
  rw [cauchyTransform_eq_integral, negCauchy_def, ← integral_complex_ofReal, ← integral_neg]
  congr 1; ext x
  rw [show -(s : ℂ) - (x : ℂ) = -(((x + s : ℝ) : ℂ)) by push_cast; ring,
    inv_neg, Complex.ofReal_inv]

/-- **Monotonicity of `negSelfEnergy ρ` on `(0, ∞)`.** -/
theorem monotoneOn_negSelfEnergy {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ρ (Set.Iio 0) = 0) : MonotoneOn (negSelfEnergy ρ) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  have hs₁_pos : 0 < s₁ := hs₁
  have hs₂_pos : 0 < s₂ := hs₂
  set g₁ : ℝ → ℝ := fun x ↦ (x + s₁)⁻¹
  set g₂ : ℝ → ℝ := fun x ↦ (x + s₂)⁻¹
  have hg₁ : Integrable g₁ ρ := integrable_inv_add_of_Iio_zero hρ hs₁_pos
  have hg₂ : Integrable g₂ ρ := integrable_inv_add_of_Iio_zero hρ hs₂_pos
  have hm₁₂ : Measurable (fun x ↦ g₁ x * g₂ x) :=
    ((measurable_id.add_const s₁).inv).mul ((measurable_id.add_const s₂).inv)
  have hg₁₂ : Integrable (fun x ↦ g₁ x * g₂ x) ρ := by
    refine Integrable.of_bound hm₁₂.aestronglyMeasurable (s₁⁻¹ * s₂⁻¹) ?_
    filter_upwards [ae_nonneg_of_Iio_zero hρ] with x hx
    have hp₂ : 0 < x + s₂ := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.2 (by linarith)) (inv_pos.2 hp₂))]
    exact mul_le_mul (inv_anti₀ hs₁_pos (by linarith)) (inv_anti₀ hs₂_pos (by linarith))
      (inv_nonneg.2 hp₂.le) (inv_nonneg.2 hs₁_pos.le)
  set I₁ : ℝ := negCauchy ρ s₁
  set I₂ : ℝ := negCauchy ρ s₂
  have h_fkg : I₁ * I₂ ≤ ∫ x, g₁ x * g₂ x ∂ρ := by
    have hinner : ∀ᵐ x ∂ρ,
        0 ≤ g₁ x * g₂ x - g₁ x * I₂ - g₂ x * I₁ + ∫ y, g₁ y * g₂ y ∂ρ := by
      filter_upwards [ae_nonneg_of_Iio_zero hρ] with x hx
      have hpoint : 0 ≤ᵐ[ρ] fun y ↦ (g₁ x - g₁ y) * (g₂ x - g₂ y) := by
        filter_upwards [ae_nonneg_of_Iio_zero hρ] with y hy
        rcases le_total x y with hxy | hyx
        · exact mul_nonneg (sub_nonneg.2 (inv_anti₀ (by linarith) (by linarith)))
            (sub_nonneg.2 (inv_anti₀ (by linarith) (by linarith)))
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.2 (inv_anti₀ (by linarith) (by linarith)))
            (sub_nonpos.2 (inv_anti₀ (by linarith) (by linarith)))
      have hnn := integral_nonneg_of_ae hpoint
      have ha : Integrable (fun y ↦ g₁ x * g₂ x - g₁ x * g₂ y) ρ :=
        (integrable_const _).sub (hg₂.const_mul _)
      have hb : Integrable (fun y ↦ g₁ x * g₂ x - g₁ x * g₂ y - g₂ x * g₁ y) ρ :=
        ha.sub (hg₁.const_mul _)
      rw [show (fun y ↦ (g₁ x - g₁ y) * (g₂ x - g₂ y)) =
          fun y ↦ (g₁ x * g₂ x - g₁ x * g₂ y - g₂ x * g₁ y) + g₁ y * g₂ y by ext y; ring,
        integral_add hb hg₁₂, integral_sub ha (hg₁.const_mul _),
        integral_sub (integrable_const _) (hg₂.const_mul _), integral_const, integral_const_mul,
        integral_const_mul] at hnn
      simpa only [probReal_univ, one_smul, I₁, I₂, negCauchy_def, g₁, g₂] using hnn
    have houter := integral_nonneg_of_ae hinner
    have ha : Integrable (fun x ↦ g₁ x * g₂ x - g₁ x * I₂) ρ := hg₁₂.sub (hg₁.mul_const I₂)
    have hb : Integrable (fun x ↦ g₁ x * g₂ x - g₁ x * I₂ - g₂ x * I₁) ρ :=
      ha.sub (hg₂.mul_const I₁)
    rw [integral_add hb (integrable_const _), integral_sub ha (hg₂.mul_const I₁),
      integral_sub hg₁₂ (hg₁.mul_const I₂), integral_const, integral_mul_const,
      integral_mul_const] at houter
    simp only [probReal_univ, one_smul] at houter
    change 0 ≤ (∫ a, g₁ a * g₂ a ∂ρ) - I₁ * I₂ - I₂ * I₁ + ∫ y, g₁ y * g₂ y ∂ρ at houter
    linarith
  have hdiff : (s₂ - s₁) * (I₁ * I₂) ≤ I₁ - I₂ := by
    calc (s₂ - s₁) * (I₁ * I₂)
        ≤ ∫ x, (s₂ - s₁) * (g₁ x * g₂ x) ∂ρ := by
            rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h_fkg (sub_nonneg.2 hs₁₂)
      _ = ∫ x, (g₁ x - g₂ x) ∂ρ := by
            refine integral_congr_ae ?_
            filter_upwards [ae_nonneg_of_Iio_zero hρ] with x hx
            have hp₁ : x + s₁ ≠ 0 := by linarith
            have hp₂ : x + s₂ ≠ 0 := by linarith
            dsimp only [g₁, g₂]; field_simp [hp₁, hp₂]; ring
      _ = I₁ - I₂ := integral_sub hg₁ hg₂
  have hI₁ : 0 < I₁ := negCauchy_pos hρ hs₁_pos
  have hI₂ : 0 < I₂ := negCauchy_pos hρ hs₂_pos
  have hdiv : s₂ - s₁ ≤ (I₁ - I₂) / (I₁ * I₂) := (le_div_iff₀ (mul_pos hI₁ hI₂)).2 hdiff
  have hinv_eq : (I₁ - I₂) / (I₁ * I₂) = I₂⁻¹ - I₁⁻¹ := by field_simp [hI₁.ne', hI₂.ne']
  rw [negSelfEnergy_def, negSelfEnergy_def]; linarith

private lemma continuousAt_cauchyTransform_of_re_neg {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ρ (Set.Iio 0) = 0) {w : ℂ} (hw : w.re < 0) :
    ContinuousAt (cauchyTransform ρ) w := by
  rw [funext (cauchyTransform_eq_integral ρ)]
  set r : ℝ := -w.re / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  refine continuousAt_of_dominated (bound := fun _ ↦ r⁻¹)
    (Eventually.of_forall fun _ ↦
      ((measurable_const.sub Complex.measurable_ofReal).inv).aestronglyMeasurable)
    ?_ (integrable_const r⁻¹) ?_
  · filter_upwards [Metric.ball_mem_nhds w hr] with z hz
    filter_upwards [ae_nonneg_of_Iio_zero hρ] with x hx
    have hz_dist : |z.re - w.re| < r :=
      (Complex.abs_re_le_norm (z - w)).trans_lt (by simpa [dist_eq_norm] using hz)
    have hz_re : z.re < -r := by have := (abs_lt.1 hz_dist).2; dsimp only [r] at this ⊢; linarith
    have h1 : |z.re - x| ≤ ‖z - (x : ℂ)‖ := by simpa using Complex.abs_re_le_norm (z - (x : ℂ))
    rw [norm_inv]
    exact inv_anti₀ hr ((by rw [abs_of_neg (by linarith)]; linarith : r ≤ |z.re - x|).trans h1)
  · filter_upwards [ae_nonneg_of_Iio_zero hρ] with x hx
    refine (continuousAt_id.sub continuousAt_const).inv₀ fun h0 ↦ ?_
    have := congrArg Complex.re h0; simp at this; linarith

private lemma continuousAt_selfEnergy_of_re_neg {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ρ (Set.Iio 0) = 0) {w : ℂ} (hw : w.re < 0) (him : 0 ≤ w.im) :
    ContinuousAt (selfEnergy ρ) w := by
  have hG_ne : cauchyTransform ρ w ≠ 0 := by
    rcases him.eq_or_lt with him0 | him_pos
    · rw [show w = -((-w.re : ℝ) : ℂ) from Complex.ext (by simp) (by simp [← him0]),
        cauchyTransform_neg_ofReal]
      exact neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (negCauchy_pos hρ (neg_pos.2 hw)).ne')
    · exact cauchyTransform_ne_zero (IsProbabilityMeasure.ne_zero ρ) him_pos
  rw [show selfEnergy ρ = fun z ↦ z - (cauchyTransform ρ z)⁻¹ by
    ext z; rw [selfEnergy_def, recipCauchyTransform_def]]
  exact continuousAt_id.sub ((continuousAt_cauchyTransform_of_re_neg hρ hw).inv₀ hG_ne)

private lemma selfEnergy_neg_ofReal {ρ : Measure ℝ} (s : ℝ) :
    selfEnergy ρ (-(s : ℂ)) = (negSelfEnergy ρ s : ℂ) := by
  rw [selfEnergy_def, recipCauchyTransform_def, cauchyTransform_neg_ofReal, inv_neg, sub_neg_eq_add,
    negSelfEnergy_def, Complex.ofReal_sub, Complex.ofReal_inv]; ring

private lemma iio_zero_and_negCauchy_of_selfEnergy {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {K : ℂ → ℂ} {r : ℝ → ℝ}
    (hK_eq : ∀ z : ℂ, 0 < z.im → selfEnergy μ z = K z)
    (hK_im : ∀ z : ℂ, 0 < z.im → (K z).im ≤ 0)
    (hK_cont : ∀ w : ℂ, w.re < 0 → 0 ≤ w.im → ContinuousAt K w)
    (hK_neg : ∀ s : ℝ, 0 < s → K (-(s : ℂ)) = (r s : ℂ) ∧ 0 ≤ r s) :
    μ (Set.Iio 0) = 0 ∧ ∀ s : ℝ, 0 < s → negCauchy μ s = (s + r s)⁻¹ := by
  let F : ℂ → ℂ := fun z ↦ z - K z
  have hF_eq (z : ℂ) (hz : 0 < z.im) : recipCauchyTransform μ z = F z := by
    rw [recipCauchyTransform_eq_sub_selfEnergy, hK_eq z hz]
  have hF_ne (w : ℂ) (hw : w.re < 0) (him : 0 ≤ w.im) : F w ≠ 0 := by
    rcases him.eq_or_lt with him0 | him_pos
    · have hw_eq : w = -((-w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← him0])
      obtain ⟨hval, hnn⟩ := hK_neg (-w.re) (neg_pos.2 hw)
      have hpos : 0 < (-w.re) + r (-w.re) := by linarith
      dsimp only [F]
      rw [hw_eq, hval, show -((-w.re : ℝ) : ℂ) - (r (-w.re) : ℂ) =
        -((((-w.re) + r (-w.re) : ℝ) : ℂ)) by push_cast; ring]
      exact neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hpos.ne')
    · intro h0
      have him_ge : w.im ≤ (F w).im := by
        dsimp only [F]; simp only [Complex.sub_im]; linarith [hK_im w him_pos]
      rw [h0, Complex.zero_im] at him_ge; linarith
  have hμ_null : μ (Set.Iio 0) = 0 := by
    have hIcc (a b : ℝ) (ha : 0 < a) (hab : a < b) : μ (Icc (-b) (-a)) = 0 := by
      refine measure_Icc_eq_zero_of_continuousOn_cauchyTransform_im_zero
        (G := fun z ↦ (F z)⁻¹) (neg_lt_neg hab) zero_lt_one ?_ ?_ ?_
      · intro z hz; rw [← hF_eq z hz, recipCauchyTransform_def, inv_inv]
      · refine Complex.continuous_im.comp_continuousOn fun w hw ↦ ?_
        have hw_re : w.re < 0 := by linarith [(hw.1 : w.re ∈ Icc (-b) (-a)).2]
        exact ((continuousAt_id.sub (hK_cont w hw_re hw.2.1)).inv₀
          (hF_ne w hw_re hw.2.1)).continuousWithinAt
      · intro u hu
        obtain ⟨hval, _⟩ := hK_neg (-u) (by linarith [hu.2])
        dsimp only [F]
        rw [show (u : ℂ) = -((-u : ℝ) : ℂ) by push_cast; ring, hval, Complex.inv_im]; simp
    have hcov : Set.Iio (0 : ℝ) = ⋃ n : ℕ, Icc (-((n : ℝ) + 2)) (-(1 / ((n : ℝ) + 1))) := by
      ext x; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Icc]
      constructor
      · intro hx
        obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / (-x))
        obtain ⟨n₂, hn₂⟩ := exists_nat_gt (-x)
        refine ⟨max n₁ n₂, ?_, ?_⟩
        · have : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.2 (le_max_right n₁ n₂); linarith
        · have hle : (n₁ : ℝ) + 1 ≤ (max n₁ n₂ : ℕ) + 1 := by
            linarith [show (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) from Nat.cast_le.2 (le_max_left n₁ n₂)]
          have h2 := one_div_le_one_div_of_le (by positivity) hle
          have h1x : 1 / (-x) < (n₁ : ℝ) + 1 := by linarith
          have h3 : 1 / ((n₁ : ℝ) + 1) < -x :=
            (div_lt_iff₀ (by positivity)).2 (by linarith [(div_lt_iff₀ (neg_pos.2 hx)).1 h1x])
          linarith
      · rintro ⟨n, _, hx2⟩; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [hcov]
    refine measure_iUnion_null fun n ↦ hIcc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 2) (by positivity) ?_
    have : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨hμ_null, fun s hs ↦ ?_⟩
  obtain ⟨hval, hnn⟩ := hK_neg s hs
  have hpos : 0 < s + r s := by linarith
  have harg : Tendsto (fun η : ℝ ↦ -(s : ℂ) + (η : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 (-(s : ℂ))) := by
    have hη := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using tendsto_const_nhds.add (hη.mul tendsto_const_nhds)
  have hlim1 : Tendsto (fun η : ℝ ↦ cauchyTransform μ (-(s : ℂ) + (η : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(negCauchy μ s : ℂ))) := by
    have hc := (continuousAt_cauchyTransform_of_re_neg hμ_null (by simp [hs])).tendsto.comp harg
    rw [cauchyTransform_neg_ofReal] at hc
    exact hc.congr fun _ ↦ rfl
  have hF_cont : ContinuousAt F (-(s : ℂ)) :=
    continuousAt_id.sub (hK_cont _ (by simp [hs]) (by simp))
  have hF_s : F (-(s : ℂ)) = -(((s + r s : ℝ) : ℂ)) := by
    dsimp only [F]; rw [hval]; push_cast; ring
  have hlim2 : Tendsto (fun η : ℝ ↦ (F (-(s : ℂ) + (η : ℂ) * I))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(((s + r s : ℝ) : ℂ)))⁻¹) := by
    have hf : Tendsto (fun η : ℝ ↦ F (-(s : ℂ) + (η : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 (F (-(s : ℂ)))) := (hF_cont.tendsto.comp harg).congr fun _ ↦ rfl
    rw [hF_s] at hf
    exact hf.inv₀ (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hpos.ne'))
  have hcongr : (fun η : ℝ ↦ cauchyTransform μ (-(s : ℂ) + (η : ℂ) * I)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun η : ℝ ↦ (F (-(s : ℂ) + (η : ℂ) * I))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    rw [← hF_eq _ (by simpa using hη), recipCauchyTransform_def, inv_inv]
  have heq := tendsto_nhds_unique hlim1 (hlim2.congr' hcongr.symm)
  rw [inv_neg, ← Complex.ofReal_inv, neg_inj] at heq
  exact Complex.ofReal_injective heq

private lemma booleanConvRealPow_iio_and_negCauchy {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ρ (Set.Iio 0) = 0) {c : ℝ} (hc : 0 ≤ c) :
    (booleanConvRealPow ρ c) (Set.Iio 0) = 0 ∧
      ∀ s : ℝ, 0 < s → negCauchy (booleanConvRealPow ρ c) s = (s + c * negSelfEnergy ρ s)⁻¹ :=
  iio_zero_and_negCauchy_of_selfEnergy
    (K := fun z ↦ (c : ℂ) * selfEnergy ρ z) (r := fun s ↦ c * negSelfEnergy ρ s)
    (fun _ hz ↦ selfEnergy_booleanConvRealPow ρ hc hz)
    (fun _ hz ↦ by
      rw [Complex.im_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hc (im_selfEnergy_le_zero hz))
    (fun _ hw him ↦ continuousAt_const.mul (continuousAt_selfEnergy_of_re_neg hρ hw him))
    (fun s hs ↦ ⟨by rw [selfEnergy_neg_ofReal, Complex.ofReal_mul],
      mul_nonneg hc (negSelfEnergy_nonneg hρ hs)⟩)

private lemma booleanConv_iio_and_negCauchy {ρ₁ ρ₂ : Measure ℝ}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (h₁ : ρ₁ (Set.Iio 0) = 0) (h₂ : ρ₂ (Set.Iio 0) = 0) :
    (booleanConv ρ₁ ρ₂) (Set.Iio 0) = 0 ∧
      ∀ s : ℝ, 0 < s →
        negCauchy (booleanConv ρ₁ ρ₂) s = (s + (negSelfEnergy ρ₁ s + negSelfEnergy ρ₂ s))⁻¹ :=
  iio_zero_and_negCauchy_of_selfEnergy
    (K := fun z ↦ selfEnergy ρ₁ z + selfEnergy ρ₂ z)
    (r := fun s ↦ negSelfEnergy ρ₁ s + negSelfEnergy ρ₂ s)
    (fun _ hz ↦ selfEnergy_booleanConv ρ₁ ρ₂ hz)
    (fun _ hz ↦ by
      rw [Complex.add_im]
      linarith [im_selfEnergy_le_zero (μ := ρ₁) hz, im_selfEnergy_le_zero (μ := ρ₂) hz])
    (fun _ hw him ↦ (continuousAt_selfEnergy_of_re_neg h₁ hw him).add
      (continuousAt_selfEnergy_of_re_neg h₂ hw him))
    (fun s hs ↦ ⟨by rw [selfEnergy_neg_ofReal, selfEnergy_neg_ofReal, Complex.ofReal_add],
      add_nonneg (negSelfEnergy_nonneg h₁ hs) (negSelfEnergy_nonneg h₂ hs)⟩)

/-- **Support in `[0, ∞)` is preserved under `booleanConvRealPow ρ c` (`0 ≤ c`).** -/
theorem booleanConvRealPow_Iio_zero {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ρ (Set.Iio 0) = 0) {c : ℝ} (hc : 0 ≤ c) : (booleanConvRealPow ρ c) (Set.Iio 0) = 0 :=
  (booleanConvRealPow_iio_and_negCauchy hρ hc).1

/-- **Negative-axis Stieltjes transform of `ρ^{⊎ c}` (`0 ≤ c`) for `s > 0`:**
`h_{ρ^{⊎ c}}(s) = (s + c * r_ρ(s))⁻¹`. -/
theorem negCauchy_booleanConvRealPow {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ρ (Set.Iio 0) = 0) {c : ℝ} (hc : 0 ≤ c) {s : ℝ} (hs : 0 < s) :
    negCauchy (booleanConvRealPow ρ c) s = (s + c * negSelfEnergy ρ s)⁻¹ :=
  (booleanConvRealPow_iio_and_negCauchy hρ hc).2 s hs

/-- **Negative-axis self-energy of `ρ^{⊎ c}` (`0 ≤ c`, `s > 0`):** `r_{ρ^{⊎ c}}(s) = c * r_ρ(s)`. -/
theorem negSelfEnergy_booleanConvRealPow {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ρ (Set.Iio 0) = 0) {c : ℝ} (hc : 0 ≤ c) {s : ℝ} (hs : 0 < s) :
    negSelfEnergy (booleanConvRealPow ρ c) s = c * negSelfEnergy ρ s := by
  rw [negSelfEnergy_def, negCauchy_booleanConvRealPow hρ hc hs, inv_inv, add_sub_cancel_left]

/-- **Support in `[0, ∞)` is preserved under binary Boolean convolution.** -/
theorem booleanConv_Iio_zero {ρ₁ ρ₂ : Measure ℝ} [IsProbabilityMeasure ρ₁]
    [IsProbabilityMeasure ρ₂] (h₁ : ρ₁ (Set.Iio 0) = 0) (h₂ : ρ₂ (Set.Iio 0) = 0) :
    (booleanConv ρ₁ ρ₂) (Set.Iio 0) = 0 :=
  (booleanConv_iio_and_negCauchy h₁ h₂).1

/-- **Additivity of negative-axis self-energy under binary Boolean convolution (`s > 0`).** -/
theorem negSelfEnergy_booleanConv {ρ₁ ρ₂ : Measure ℝ} [IsProbabilityMeasure ρ₁]
    [IsProbabilityMeasure ρ₂] (h₁ : ρ₁ (Set.Iio 0) = 0) (h₂ : ρ₂ (Set.Iio 0) = 0)
    {s : ℝ} (hs : 0 < s) :
    negSelfEnergy (booleanConv ρ₁ ρ₂) s = negSelfEnergy ρ₁ s + negSelfEnergy ρ₂ s := by
  rw [negSelfEnergy_def, (booleanConv_iio_and_negCauchy h₁ h₂).2 s hs, inv_inv, add_sub_cancel_left]

/-- **Support in `[0, ∞)` is preserved under finite-set Boolean convolution.** -/
theorem finsetBooleanConv_Iio_zero {ι : Type*} (ρ : ι → Measure ℝ) (A : Finset ι)
    (hρ_prob : ∀ i ∈ A, IsProbabilityMeasure (ρ i)) (hρ : ∀ i ∈ A, ρ i (Set.Iio 0) = 0) :
    (finsetBooleanConv ρ A) (Set.Iio 0) = 0 := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [finsetBooleanConv_empty, Measure.dirac_apply' _ measurableSet_Iio]; simp
  | insert i B hi ih =>
      have : IsProbabilityMeasure (ρ i) := hρ_prob i (Finset.mem_insert_self i B)
      rw [finsetBooleanConv_insert ρ hi hρ_prob]
      exact booleanConv_Iio_zero (hρ i (Finset.mem_insert_self i B))
        (ih (fun j hj ↦ hρ_prob j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hρ j (Finset.mem_insert_of_mem hj)))

/-- **Additivity of negative-axis self-energy over finite sets (`s > 0`).** -/
theorem negSelfEnergy_finsetBooleanConv {ι : Type*} (ρ : ι → Measure ℝ) (A : Finset ι)
    (hρ_prob : ∀ i ∈ A, IsProbabilityMeasure (ρ i)) (hρ : ∀ i ∈ A, ρ i (Set.Iio 0) = 0)
    {s : ℝ} (hs : 0 < s) :
    negSelfEnergy (finsetBooleanConv ρ A) s = ∑ i ∈ A, negSelfEnergy (ρ i) s := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [finsetBooleanConv_empty, negSelfEnergy_dirac_zero, Finset.sum_empty]
  | insert i B hi ih =>
      have : IsProbabilityMeasure (ρ i) := hρ_prob i (Finset.mem_insert_self i B)
      have hB_prob : ∀ j ∈ B, IsProbabilityMeasure (ρ j) :=
        fun j hj ↦ hρ_prob j (Finset.mem_insert_of_mem hj)
      have hB_null : ∀ j ∈ B, ρ j (Set.Iio 0) = 0 :=
        fun j hj ↦ hρ j (Finset.mem_insert_of_mem hj)
      rw [finsetBooleanConv_insert ρ hi hρ_prob,
        negSelfEnergy_booleanConv (hρ i (Finset.mem_insert_self i B))
          (finsetBooleanConv_Iio_zero ρ B hB_prob hB_null) hs,
        ih hB_prob hB_null, Finset.sum_insert hi]

/-! ### 5. Inverse Maassen representation `maassenInvMeasure` and fourth-moment identities -/

/-- For `μ ∈ P_{0,1}(ℝ)`, `(i y) * K_μ(i y) → 1` as `y → +∞`. -/
theorem tendsto_mul_I_mul_selfEnergy_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1) :
    Tendsto (fun y : ℝ ↦ ((y : ℂ) * I) * selfEnergy μ ((y : ℂ) * I)) atTop (𝓝 (1 : ℂ)) := by
  have hnum : Tendsto (fun y : ℝ ↦
      ((y : ℂ) * I) ^ 3 * (cauchyTransform μ ((y : ℂ) * I) - ((y : ℂ) * I)⁻¹))
      atTop (𝓝 (1 : ℂ)) := by
    have hneg := (tendsto_mul_I_pow_mul_resolventTransform_add_sum (μ := μ) (r := 2) h2).neg
    rw [hm2, Complex.ofReal_one, neg_neg] at hneg
    refine hneg.congr fun y ↦ ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
      integral_const, probReal_univ, one_smul, Complex.ofReal_one, zero_add, one_mul, pow_one,
      hm1, Complex.ofReal_zero, zero_mul, add_zero, cauchyTransform_def]; ring
  have hquot : Tendsto (fun y : ℝ ↦
      (((y : ℂ) * I) ^ 3 * (cauchyTransform μ ((y : ℂ) * I) - ((y : ℂ) * I)⁻¹)) /
        (((y : ℂ) * I) * cauchyTransform μ ((y : ℂ) * I)))
      atTop (𝓝 ((1 : ℂ) / 1)) :=
    hnum.div (tendsto_mul_I_mul_cauchyTransform_one (μ := μ)) one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  set z : ℂ := (y : ℂ) * I
  have hz : 0 < z.im := by simpa [z] using hy
  have hzne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') I_ne_zero
  have hGne : cauchyTransform μ z ≠ 0 := cauchyTransform_ne_zero (IsProbabilityMeasure.ne_zero μ) hz
  rw [selfEnergy_def, recipCauchyTransform_def]; field_simp [hzne, hGne]

/-- **Existence and uniqueness of the inverse Maassen measure `Φ⁻¹(μ)`** for `μ ∈ P_{0,1}(ℝ)`. -/
theorem existsUnique_maassenInvMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1) :
    ∃! ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ∀ z : ℂ, 0 < z.im → cauchyTransform ν z = selfEnergy μ z :=
  existsUnique_isProbabilityMeasure_cauchyTransform_eq
    (differentiableOn_selfEnergy (IsProbabilityMeasure.ne_zero μ))
    (fun _ hz ↦ im_selfEnergy_le_zero hz) (tendsto_mul_I_mul_selfEnergy_one μ h2 hm1 hm2)

/-- The **inverse Maassen measure** `Φ⁻¹(μ)` of `μ ∈ P_{0,1}(ℝ)`, characterized by
`G_{Φ⁻¹(μ)}(z) = K_μ(z)` on `ℂ⁺` (and `Measure.dirac 0` outside `P_{0,1}(ℝ)`). -/
def maassenInvMeasure (μ : Measure ℝ) : Measure ℝ :=
  @dite _ (IsProbabilityMeasure μ ∧ Integrable (fun x : ℝ ↦ x ^ 2) μ ∧
      ∫ x, x ∂μ = 0 ∧ ∫ x, x ^ 2 ∂μ = 1) (Classical.propDecidable _)
    (fun h ↦ let _ := h.1
      Classical.choose (existsUnique_maassenInvMeasure μ h.2.1 h.2.2.1 h.2.2.2).exists)
    (fun _ ↦ Measure.dirac 0)

/-- Definitional unfolding of `maassenInvMeasure`. -/
theorem maassenInvMeasure_def (μ : Measure ℝ) :
    maassenInvMeasure μ =
      @dite _ (IsProbabilityMeasure μ ∧ Integrable (fun x : ℝ ↦ x ^ 2) μ ∧
          ∫ x, x ∂μ = 0 ∧ ∫ x, x ^ 2 ∂μ = 1) (Classical.propDecidable _)
        (fun h ↦ let _ := h.1
          Classical.choose (existsUnique_maassenInvMeasure μ h.2.1 h.2.2.1 h.2.2.2).exists)
        (fun _ ↦ Measure.dirac 0) := by
  rw [maassenInvMeasure]

/-- `maassenInvMeasure μ` is always a Borel probability measure. -/
instance isProbabilityMeasure_maassenInvMeasure (μ : Measure ℝ) :
    IsProbabilityMeasure (maassenInvMeasure μ) := by
  rw [maassenInvMeasure_def]; split_ifs with h
  · let _ := h.1
    exact (Classical.choose_spec (existsUnique_maassenInvMeasure μ h.2.1 h.2.2.1 h.2.2.2).exists).1
  · infer_instance

/-- Cauchy transform of `maassenInvMeasure`: `G_{Φ⁻¹(μ)}(z) = K_μ(z)` on `ℂ⁺`. -/
theorem cauchyTransform_maassenInvMeasure (μ : Measure ℝ) [hμ : IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1)
    {z : ℂ} (hz : 0 < z.im) : cauchyTransform (maassenInvMeasure μ) z = selfEnergy μ z := by
  rw [maassenInvMeasure_def, dite_eq_left ⟨hμ, h2, hm1, hm2⟩]
  exact (Classical.choose_spec (existsUnique_maassenInvMeasure μ h2 hm1 hm2).exists).2 z hz

/-- Right-inverse identity `Φ(Φ⁻¹(μ)) = μ` for `μ ∈ P_{0,1}(ℝ)`. -/
theorem maassenMeasure_maassenInvMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1) :
    maassenMeasure (maassenInvMeasure μ) = μ :=
  (eq_maassenMeasure_of_recipCauchyTransform fun z hz ↦ by
    rw [cauchyTransform_maassenInvMeasure μ h2 hm1 hm2 hz,
      recipCauchyTransform_eq_sub_selfEnergy]).symm

/-- Left-inverse identity `Φ⁻¹(Φ(ρ)) = ρ` for every Borel probability measure `ρ`. -/
@[simp] theorem maassenInvMeasure_maassenMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    maassenInvMeasure (maassenMeasure ρ) = ρ :=
  Measure.ext_of_cauchyTransform fun z hz ↦ by
    rw [cauchyTransform_maassenInvMeasure (maassenMeasure ρ) (integrable_sq_maassenMeasure ρ)
      (integral_id_maassenMeasure ρ) (integral_sq_maassenMeasure ρ) hz,
      selfEnergy_maassenMeasure ρ hz]

/-! #### Fourth-moment identities for `maassenInvMeasure` -/

private lemma integrable_pow_of_le {μ : Measure ℝ} [IsFiniteMeasure μ] {r k : ℕ}
    (hr : Integrable (fun x : ℝ ↦ x ^ r) μ) (hkr : k ≤ r) :
    Integrable (fun x : ℝ ↦ x ^ k) μ :=
  (integrable_norm_pow_of_le (f := id) aestronglyMeasurable_id hkr
    (by simpa only [id_eq, norm_pow] using hr.norm)).mono (by fun_prop)
    (ae_of_all _ fun _ ↦ by simp)

private lemma tendsto_inv_mul_I_pow (k : ℕ) (hk : 0 < k) :
    Tendsto (fun y : ℝ ↦ ((y : ℂ) * I)⁻¹ ^ k) atTop (𝓝 (0 : ℂ)) := by
  have hy : Tendsto (fun y : ℝ ↦ (y : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    simpa [Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have h1 : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I)⁻¹) atTop (𝓝 (0 : ℂ)) :=
    (by simpa using hy.mul_const I⁻¹ : Tendsto (fun y : ℝ ↦ (y : ℂ)⁻¹ * I⁻¹) atTop (𝓝 0)).congr
      fun y ↦ by rw [mul_inv, mul_comm]
  simpa only [zero_pow hk.ne'] using h1.pow k

private lemma tendsto_maassenInvMeasure_resolvent_expansion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ) (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1) :
    Tendsto (fun y : ℝ ↦ ((y : ℂ) * I) ^ 3 *
      (resolventTransform (maassenInvMeasure μ) ((y : ℂ) * I) + ((y : ℂ) * I)⁻¹ +
        ((∫ x, x ^ 3 ∂μ : ℝ) : ℂ) * ((y : ℂ) * I)⁻¹ ^ 2))
      atTop (𝓝 (-(((∫ x, x ^ 4 ∂μ) - 1 : ℝ) : ℂ))) := by
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := integrable_pow_of_le h4 (by norm_num)
  set ν := maassenInvMeasure μ
  set m₃ : ℝ := ∫ x, x ^ 3 ∂μ
  set m₄ : ℝ := ∫ x, x ^ 4 ∂μ
  let w : ℝ → ℂ := fun y ↦ (y : ℂ) * I
  let E : ℝ → ℂ := fun y ↦
    (w y) ^ 5 * (cauchyTransform μ (w y) - (w y)⁻¹ - (w y)⁻¹ ^ 3 - (m₃ : ℂ) * (w y)⁻¹ ^ 4)
  have hE : Tendsto E atTop (𝓝 (m₄ : ℂ)) := by
    have hexp := (tendsto_mul_I_pow_mul_resolventTransform_add_sum (μ := μ) (r := 4) h4).neg
    rw [neg_neg] at hexp
    refine hexp.congr fun y ↦ ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
      integral_const, probReal_univ, one_smul, Complex.ofReal_one, zero_add, one_mul, pow_one,
      hm1, Complex.ofReal_zero, zero_mul, add_zero, hm2, cauchyTransform_def, E, w, m₃]; ring
  let D : ℝ → ℂ := fun y ↦ 1 + (w y)⁻¹ ^ 2 + (m₃ : ℂ) * (w y)⁻¹ ^ 3 + E y * (w y)⁻¹ ^ 4
  have hD : Tendsto D atTop (𝓝 (1 : ℂ)) := by
    simpa only [add_zero, mul_zero] using
      (((tendsto_const_nhds (x := (1 : ℂ))).add (tendsto_inv_mul_I_pow 2 (by norm_num))).add
        ((tendsto_const_nhds (x := (m₃ : ℂ))).mul (tendsto_inv_mul_I_pow 3 (by norm_num)))).add
        (hE.mul (tendsto_inv_mul_I_pow 4 (by norm_num)))
  let N : ℝ → ℂ := fun y ↦ (E y - 1) - 2 * (m₃ : ℂ) * (w y)⁻¹ -
    ((m₃ : ℂ) ^ 2 + E y) * (w y)⁻¹ ^ 2 - (m₃ : ℂ) * E y * (w y)⁻¹ ^ 3
  have hN : Tendsto N atTop (𝓝 ((m₄ : ℂ) - 1)) := by
    simpa only [mul_zero, sub_zero, pow_one] using
      (((hE.sub (tendsto_const_nhds (x := (1 : ℂ)))).sub
        ((tendsto_const_nhds (x := 2 * (m₃ : ℂ))).mul (tendsto_inv_mul_I_pow 1 (by norm_num)))).sub
        (((tendsto_const_nhds (x := (m₃ : ℂ) ^ 2)).add hE).mul
          (tendsto_inv_mul_I_pow 2 (by norm_num)))).sub
        (((tendsto_const_nhds (x := (m₃ : ℂ))).mul hE).mul (tendsto_inv_mul_I_pow 3 (by norm_num)))
  have hquot : Tendsto (fun y : ℝ ↦ -(N y / D y)) atTop (𝓝 (-(((m₄ - 1 : ℝ) : ℂ)))) := by
    have hq := (hN.div hD one_ne_zero).neg
    rw [div_one, ← Complex.ofReal_one, ← Complex.ofReal_sub] at hq
    exact hq.congr fun _ ↦ rfl
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  set z : ℂ := w y
  have hz : 0 < z.im := by simpa [z, w] using hy
  have hw_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') I_ne_zero
  have hEz : E y = z ^ 5 * (cauchyTransform μ z - z⁻¹ - z⁻¹ ^ 3 - (m₃ : ℂ) * z⁻¹ ^ 4) := rfl
  have hDz : D y = 1 + z⁻¹ ^ 2 + (m₃ : ℂ) * z⁻¹ ^ 3 + E y * z⁻¹ ^ 4 := rfl
  have hNz : N y = (E y - 1) - 2 * (m₃ : ℂ) * z⁻¹ - ((m₃ : ℂ) ^ 2 + E y) * z⁻¹ ^ 2 -
      (m₃ : ℂ) * E y * z⁻¹ ^ 3 := rfl
  have hG_eq : cauchyTransform μ z = z⁻¹ * D y := by rw [hDz, hEz]; field_simp [hw_ne]; ring
  have hD_ne : D y ≠ 0 := fun h0 ↦
    cauchyTransform_ne_zero (IsProbabilityMeasure.ne_zero μ) hz (by rw [hG_eq, h0, mul_zero])
  have hν_res : resolventTransform ν z = -selfEnergy μ z := by
    have := cauchyTransform_maassenInvMeasure μ h2 hm1 hm2 hz
    rw [cauchyTransform_def] at this; linear_combination -this
  change -(N y / D y) = z ^ 3 * (resolventTransform ν z + z⁻¹ + (m₃ : ℂ) * z⁻¹ ^ 2)
  rw [hν_res, selfEnergy_def, recipCauchyTransform_def, hG_eq, hNz]
  field_simp [hw_ne, hD_ne]; rw [hDz]; field_simp [hw_ne]; ring

/-- **Finite second moment of `maassenInvMeasure μ` under finite fourth moment of `μ`.** -/
theorem integrable_sq_maassenInvMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ) (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1) :
    Integrable (fun x : ℝ ↦ x ^ 2) (maassenInvMeasure μ) := by
  set ν := maassenInvMeasure μ
  set m₄ : ℝ := ∫ x, x ^ 4 ∂μ
  have h_ident (y : ℝ) (hy : 0 < y) :
      ∫ x, (y ^ 2 * x ^ 2) / (x ^ 2 + y ^ 2) ∂ν =
        y ^ 2 * (1 - y * (-(cauchyTransform ν ((y : ℂ) * I)).im)) := by
    have h1 : -(cauchyTransform ν ((y : ℂ) * I)).im = ∫ x, y / (x ^ 2 + y ^ 2) ∂ν := by
      rw [im_cauchyTransform, neg_neg]; congr 1; ext x; simp
    have hint1 : Integrable (fun x : ℝ ↦ y * (y / (x ^ 2 + y ^ 2))) ν := by
      refine Integrable.of_bound
        (measurable_const.mul (measurable_const.div
          ((measurable_id.pow_const 2).add measurable_const))).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_div_assoc', ← sq,
        div_le_one (by positivity)]; nlinarith [sq_nonneg x]
    rw [h1, ← integral_const_mul,
      show 1 - ∫ x, y * (y / (x ^ 2 + y ^ 2)) ∂ν = ∫ x, (1 - y * (y / (x ^ 2 + y ^ 2))) ∂ν by
        rw [integral_sub (integrable_const 1) hint1, integral_const]; simp [probReal_univ],
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hden : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hre_lim : Tendsto
      (fun y : ℝ ↦ y ^ 2 * (1 - y * (-(cauchyTransform ν ((y : ℂ) * I)).im)))
      atTop (𝓝 (m₄ - 1)) := by
    have hre := ((Complex.continuous_re.tendsto _).comp
      (tendsto_maassenInvMeasure_resolvent_expansion μ h4 hm1 hm2)).neg
    simp only [Complex.neg_re, Complex.ofReal_re, neg_neg, Function.comp_def] at hre
    refine hre.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hres : resolventTransform ν ((y : ℂ) * I) = -cauchyTransform ν ((y : ℂ) * I) := by
      rw [cauchyTransform_def, neg_neg]
    have hw3 : ((y : ℂ) * I) ^ 3 = -((y ^ 3 : ℝ) : ℂ) * I := by
      push_cast; rw [mul_pow, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]; ring
    have hwinv : ((y : ℂ) * I)⁻¹ = -((y⁻¹ : ℝ) : ℂ) * I := by
      rw [mul_inv, inv_I, ← Complex.ofReal_inv]; ring
    have hwinv2 : ((y : ℂ) * I)⁻¹ ^ 2 = -(((y⁻¹) ^ 2 : ℝ) : ℂ) := by
      rw [hwinv, mul_pow, I_sq]; push_cast; ring
    rw [hres, hw3, hwinv2, hwinv]
    simp only [Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im, Complex.neg_im, Complex.ofReal_im]
    field_simp [hy.ne']; ring
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral]
  let f : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal ((((n : ℝ) + 1) ^ 2 * x ^ 2) / (x ^ 2 + ((n : ℝ) + 1) ^ 2))
  have hf_mono : ∀ᵐ x ∂ν, Monotone (fun n ↦ f n x) := ae_of_all _ fun x m n hmn ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : ((m : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1) 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (by positivity : 0 ≤ x ^ 4) (sub_nonneg.2 hle)]
  have hf_tendsto : ∀ᵐ x ∂ν, Tendsto (fun n ↦ f n x) atTop (𝓝 (ENNReal.ofReal (x ^ 2))) :=
    ae_of_all _ fun x ↦ (ENNReal.continuous_ofReal.tendsto _).comp <| by
      have hinv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp <| (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ (x ^ 2) / (x ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹ + 1))
          atTop (𝓝 ((x ^ 2) / (x ^ 2 * 0 + 1))) :=
        tendsto_const_nhds.div ((tendsto_const_nhds.mul hinv).add tendsto_const_nhds) (by norm_num)
      simp only [mul_zero, zero_add, div_one] at h1
      refine h1.congr fun n ↦ ?_
      have hp : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      rw [inv_eq_one_div]; field_simp [hp]
  have hmon := lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ by dsimp only [f]; fun_prop)
    hf_mono hf_tendsto
  have hseq : Tendsto (fun n : ℕ ↦ ∫⁻ x, f n x ∂ν) atTop (𝓝 (ENNReal.ofReal (m₄ - 1))) := by
    refine ((ENNReal.continuous_ofReal.tendsto (m₄ - 1)).comp
      (hre_lim.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))))).congr fun n ↦ ?_
    dsimp only [Function.comp_apply, f]
    have hint_fn : Integrable (fun x : ℝ ↦
        (((n : ℝ) + 1) ^ 2 * x ^ 2) / (x ^ 2 + ((n : ℝ) + 1) ^ 2)) ν := by
      refine Integrable.of_bound
        ((measurable_const.mul (measurable_id.pow_const 2)).div
          ((measurable_id.pow_const 2).add measurable_const)).aestronglyMeasurable
        (((n : ℝ) + 1) ^ 2) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg x]
    rw [← h_ident ((n : ℝ) + 1) (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint_fn (ae_of_all _ fun _ ↦ by positivity)]
  rw [lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (sq_nonneg x), tendsto_nhds_unique hmon hseq]
  exact ENNReal.ofReal_lt_top

/-- **First moment of `maassenInvMeasure μ`:** `∫ x dΦ⁻¹(μ) = ∫ x^3 dμ`. -/
theorem integral_id_maassenInvMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ) (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1) :
    ∫ x, x ∂(maassenInvMeasure μ) = ∫ x, x ^ 3 ∂μ := by
  set ν := maassenInvMeasure μ
  have hν1 : Integrable (fun x : ℝ ↦ x ^ 1) ν :=
    integrable_pow_of_le (integrable_sq_maassenInvMeasure μ h4 hm1 hm2) (by norm_num)
  have hlhs : Tendsto (fun y : ℝ ↦
      ((y : ℂ) * I) ^ 2 * (resolventTransform ν ((y : ℂ) * I) + ((y : ℂ) * I)⁻¹))
      atTop (𝓝 (-((∫ x, x ∂ν : ℝ) : ℂ))) := by
    simpa [probReal_univ] using
      tendsto_mul_I_pow_mul_resolventTransform_add_sum (μ := ν) (r := 1) hν1
  have hrhs : Tendsto (fun y : ℝ ↦
      ((y : ℂ) * I) ^ 2 * (resolventTransform ν ((y : ℂ) * I) + ((y : ℂ) * I)⁻¹))
      atTop (𝓝 (-((∫ x, x ^ 3 ∂μ : ℝ) : ℂ))) := by
    have hprod := (tendsto_inv_mul_I_pow 1 (by norm_num)).mul
      (tendsto_maassenInvMeasure_resolvent_expansion μ h4 hm1 hm2)
    simp only [pow_one, zero_mul] at hprod
    have hsub := hprod.sub (tendsto_const_nhds (x := ((∫ x, x ^ 3 ∂μ : ℝ) : ℂ)))
    rw [zero_sub] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    set z : ℂ := (y : ℂ) * I
    have hzne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') I_ne_zero
    change z⁻¹ * (z ^ 3 * (resolventTransform ν z + z⁻¹ +
      ((∫ x, x ^ 3 ∂μ : ℝ) : ℂ) * z⁻¹ ^ 2)) - ((∫ x, x ^ 3 ∂μ : ℝ) : ℂ) =
      z ^ 2 * (resolventTransform ν z + z⁻¹)
    field_simp [hzne]; ring
  exact Complex.ofReal_injective (neg_inj.1 (tendsto_nhds_unique hlhs hrhs))

/-- **Second moment of `maassenInvMeasure μ`:** `∫ x^2 dΦ⁻¹(μ) = (∫ x^4 dμ) - 1`. -/
theorem integral_sq_maassenInvMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ) (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1) :
    ∫ x, x ^ 2 ∂(maassenInvMeasure μ) = (∫ x, x ^ 4 ∂μ) - 1 := by
  set ν := maassenInvMeasure μ
  have hexp2 := tendsto_mul_I_pow_mul_resolventTransform_add_sum (μ := ν) (r := 2)
    (integrable_sq_maassenInvMeasure μ h4 hm1 hm2)
  have hm1_ν : ∫ x, x ∂ν = ∫ x, x ^ 3 ∂μ := integral_id_maassenInvMeasure μ h4 hm1 hm2
  have hlhs : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I) ^ 3 *
      (resolventTransform ν ((y : ℂ) * I) + ((y : ℂ) * I)⁻¹ +
        ((∫ x, x ^ 3 ∂μ : ℝ) : ℂ) * ((y : ℂ) * I)⁻¹ ^ 2))
      atTop (𝓝 (-((∫ x, x ^ 2 ∂ν : ℝ) : ℂ))) :=
    hexp2.congr fun y ↦ by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        integral_const, probReal_univ, one_smul, Complex.ofReal_one, zero_add, one_mul, pow_one,
        hm1_ν]; ring
  exact Complex.ofReal_injective (neg_inj.1
    (tendsto_nhds_unique hlhs (tendsto_maassenInvMeasure_resolvent_expansion μ h4 hm1 hm2)))

/-- **Pearson kurtosis–skewness inequality via the inverse Maassen measure:**
`0 ≤ (∫ x^4 dμ) - 1 - (∫ x^3 dμ)^2` whenever `μ ∈ P_{0,1}(ℝ)` has finite fourth moment. -/
theorem sub_one_sub_sq_integral_cube_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ) (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1) :
    0 ≤ (∫ x, x ^ 4 ∂μ) - 1 - (∫ x, x ^ 3 ∂μ) ^ 2 := by
  set ν := maassenInvMeasure μ
  set m₃ : ℝ := ∫ x, x ^ 3 ∂μ
  have hν2 := integrable_sq_maassenInvMeasure μ h4 hm1 hm2
  have hν1 : Integrable (fun x : ℝ ↦ x) ν := by
    simpa only [pow_one] using integrable_pow_of_le hν2 (by norm_num : 1 ≤ 2)
  have hnn : 0 ≤ ∫ x, ((x ^ 2 - (2 * m₃) * x) + m₃ ^ 2) ∂ν :=
    (integral_nonneg (μ := ν) fun x ↦ sq_nonneg (x - m₃)).trans_eq (by congr 1; ext x; ring)
  have ha : Integrable (fun x : ℝ ↦ x ^ 2 - (2 * m₃) * x) ν := hν2.sub (hν1.const_mul _)
  rw [integral_add ha (integrable_const _), integral_sub hν2 (hν1.const_mul _),
    integral_const_mul, integral_const] at hnn
  simp only [probReal_univ, one_smul] at hnn
  rw [integral_id_maassenInvMeasure μ h4 hm1 hm2,
    integral_sq_maassenInvMeasure μ h4 hm1 hm2] at hnn
  linarith

/-! ### 6. Boolean central limit flow `booleanCLTFlow` and weak convergence -/

/-- The **Boolean central limit flow** `μ_t = D_{t^{-1/2}}(μ^{⊎ t})` (`t > 0`). -/
def booleanCLTFlow (μ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  (booleanConvRealPow μ t).map (fun x : ℝ ↦ (Real.sqrt t)⁻¹ * x)

/-- Definitional unfolding of `booleanCLTFlow`. -/
theorem booleanCLTFlow_def (μ : Measure ℝ) (t : ℝ) :
    booleanCLTFlow μ t = (booleanConvRealPow μ t).map (fun x : ℝ ↦ (Real.sqrt t)⁻¹ * x) := by
  rw [booleanCLTFlow]

/-- `booleanCLTFlow μ t` is always a Borel probability measure. -/
instance isProbabilityMeasure_booleanCLTFlow (μ : Measure ℝ) (t : ℝ) :
    IsProbabilityMeasure (booleanCLTFlow μ t) := by
  rw [booleanCLTFlow_def]
  exact isProbabilityMeasure_map_const_mul (booleanConvRealPow μ t) (Real.sqrt t)⁻¹

/-- Reciprocal Cauchy transform of `booleanCLTFlow μ t` (`0 < t`) on `ℂ⁺`:
`F_{μ_t}(z) = z - √t * K_μ(√t * z)`. -/
theorem recipCauchyTransform_booleanCLTFlow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 < z.im) :
    recipCauchyTransform (booleanCLTFlow μ t) z =
      z - (Real.sqrt t : ℂ) * selfEnergy μ ((Real.sqrt t : ℂ) * z) := by
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hz_scaled : 0 < ((Real.sqrt t : ℂ) * z).im := by
    rw [Complex.im_ofReal_mul]; exact mul_pos hsq hz
  rw [booleanCLTFlow_def, recipCauchyTransform_map_mul _ (inv_ne_zero hsq.ne') z,
    show z / (((Real.sqrt t)⁻¹ : ℝ) : ℂ) = (Real.sqrt t : ℂ) * z by
      rw [Complex.ofReal_inv, div_inv_eq_mul, mul_comm],
    recipCauchyTransform_booleanConvRealPow μ ht.le hz_scaled, Complex.ofReal_inv,
    show (t : ℂ) = (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]]
  field_simp [Complex.ofReal_ne_zero.2 hsq.ne']

/-- Cauchy transform of `booleanCLTFlow μ t` (`0 < t`) on `ℂ⁺`. -/
theorem cauchyTransform_booleanCLTFlow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 < z.im) :
    cauchyTransform (booleanCLTFlow μ t) z =
      (z - (Real.sqrt t : ℂ) * selfEnergy μ ((Real.sqrt t : ℂ) * z))⁻¹ := by
  rw [← recipCauchyTransform_booleanCLTFlow μ ht hz, recipCauchyTransform_def, inv_inv]

/-- Self-energy of `booleanCLTFlow μ t` (`0 < t`) on `ℂ⁺`: `K_{μ_t}(z) = √t * K_μ(√t * z)`. -/
theorem selfEnergy_booleanCLTFlow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 < z.im) :
    selfEnergy (booleanCLTFlow μ t) z =
      (Real.sqrt t : ℂ) * selfEnergy μ ((Real.sqrt t : ℂ) * z) := by
  rw [selfEnergy_def, recipCauchyTransform_booleanCLTFlow μ ht hz]; ring

@[simp] theorem booleanCLTFlow_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    booleanCLTFlow μ 1 = μ := by
  rw [booleanCLTFlow_def, booleanConvRealPow_one, Real.sqrt_one, inv_one,
    show (fun x : ℝ ↦ (1 : ℝ) * x) = id by ext x; simp, Measure.map_id]

/-- At positive integers `n > 0`, `booleanCLTFlow μ n` agrees with `(μ^{⊎ n}).map ((√n)⁻¹ * ·)`. -/
theorem booleanCLTFlow_natCast (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (_hn : 0 < n) :
    booleanCLTFlow μ (n : ℝ) = (booleanConvPow μ n).map (fun x : ℝ ↦ (Real.sqrt n)⁻¹ * x) := by
  rw [booleanCLTFlow_def, booleanConvRealPow_natCast]

/-- The Boolean central limit flow preserves negation invariance. -/
theorem isNegInvariant_booleanCLTFlow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] {t : ℝ} (ht : 0 < t) : (booleanCLTFlow μ t).IsNegInvariant := by
  have : (booleanConvRealPow μ t).IsNegInvariant := isNegInvariant_booleanConvRealPow μ ht.le
  refine isNegInvariant_of_map_neg_one_mul_eq ?_
  rw [booleanCLTFlow_def, Measure.map_map (measurable_const_mul _) (measurable_const_mul _),
    show ((fun x : ℝ ↦ (-1 : ℝ) * x) ∘ fun x : ℝ ↦ (Real.sqrt t)⁻¹ * x) =
      ((fun x : ℝ ↦ (Real.sqrt t)⁻¹ * x) ∘ fun x : ℝ ↦ (-1 : ℝ) * x) by ext x; dsimp; ring,
    ← Measure.map_map (measurable_const_mul _) (measurable_const_mul _), map_neg_one_mul_eq_self]

/-- **Multiplicative semigroup law:** `(μ_t)_s = μ_{t * s}` for `0 < t` and `0 < s`. -/
theorem booleanCLTFlow_booleanCLTFlow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    booleanCLTFlow (booleanCLTFlow μ t) s = booleanCLTFlow μ (t * s) := by
  refine Measure.ext_of_recipCauchyTransform fun z hz ↦ ?_
  have hsz : 0 < ((Real.sqrt s : ℂ) * z).im := by
    rw [Complex.im_ofReal_mul]; exact mul_pos (Real.sqrt_pos.2 hs) hz
  rw [recipCauchyTransform_booleanCLTFlow _ hs hz, selfEnergy_booleanCLTFlow μ ht hsz,
    recipCauchyTransform_booleanCLTFlow μ (mul_pos ht hs) hz, Real.sqrt_mul ht.le s,
    Complex.ofReal_mul]
  congr 1; rw [show (Real.sqrt t : ℂ) * ((Real.sqrt s : ℂ) * z) =
    ((Real.sqrt t : ℂ) * (Real.sqrt s : ℂ)) * z by ring]; ring

/-- **Maassen conjugacy for the Boolean central limit flow:** `(Φ(ρ))_t = Φ(D_{t^{-1/2}} ρ)`. -/
theorem booleanCLTFlow_maassenMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {t : ℝ} (ht : 0 < t) :
    booleanCLTFlow (maassenMeasure ρ) t =
      maassenMeasure (ρ.map (fun x : ℝ ↦ (Real.sqrt t)⁻¹ * x)) := by
  set c : ℝ := (Real.sqrt t)⁻¹
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have : IsProbabilityMeasure (ρ.map (fun x : ℝ ↦ c * x)) := isProbabilityMeasure_map_const_mul ρ c
  refine Measure.ext_of_recipCauchyTransform fun z hz ↦ ?_
  have htz : 0 < ((Real.sqrt t : ℂ) * z).im := by
    rw [Complex.im_ofReal_mul]; exact mul_pos hsq hz
  rw [recipCauchyTransform_booleanCLTFlow _ ht hz, selfEnergy_maassenMeasure ρ htz,
    recipCauchyTransform_maassenMeasure (ρ.map (fun x : ℝ ↦ c * x)) hz,
    cauchyTransform_map_mul ρ (inv_ne_zero hsq.ne') z]
  rw [Complex.ofReal_inv, inv_inv, div_inv_eq_mul, mul_comm z]

/-- Maassen representation `μ_t = Φ(D_{t^{-1/2}} Φ⁻¹(μ))` for `μ ∈ P_{0,1}(ℝ)` and `0 < t`. -/
theorem booleanCLTFlow_eq_maassenMeasure_maassenInvMeasure (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1) {t : ℝ} (ht : 0 < t) :
    booleanCLTFlow μ t =
      maassenMeasure ((maassenInvMeasure μ).map (fun x : ℝ ↦ (Real.sqrt t)⁻¹ * x)) := by
  conv_lhs => rw [← maassenMeasure_maassenInvMeasure μ h2 hm1 hm2]
  exact booleanCLTFlow_maassenMeasure (maassenInvMeasure μ) ht

/-- For `μ ∈ P_{0,1}(ℝ)` and `0 < t`, `booleanCLTFlow μ t` has finite second moment. -/
theorem integrable_sq_booleanCLTFlow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1)
    {t : ℝ} (ht : 0 < t) : Integrable (fun x : ℝ ↦ x ^ 2) (booleanCLTFlow μ t) := by
  have : IsProbabilityMeasure ((maassenInvMeasure μ).map (fun x : ℝ ↦ (Real.sqrt t)⁻¹ * x)) :=
    isProbabilityMeasure_map_const_mul _ _
  rw [booleanCLTFlow_eq_maassenMeasure_maassenInvMeasure μ h2 hm1 hm2 ht]
  exact integrable_sq_maassenMeasure _

/-- For `μ ∈ P_{0,1}(ℝ)` and `0 < t`, `booleanCLTFlow μ t` has mean `0`. -/
theorem integral_id_booleanCLTFlow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1)
    {t : ℝ} (ht : 0 < t) : ∫ x, x ∂(booleanCLTFlow μ t) = 0 := by
  have : IsProbabilityMeasure ((maassenInvMeasure μ).map (fun x : ℝ ↦ (Real.sqrt t)⁻¹ * x)) :=
    isProbabilityMeasure_map_const_mul _ _
  rw [booleanCLTFlow_eq_maassenMeasure_maassenInvMeasure μ h2 hm1 hm2 ht]
  exact integral_id_maassenMeasure _

/-- For `μ ∈ P_{0,1}(ℝ)` and `0 < t`, `booleanCLTFlow μ t` has second moment `1`. -/
theorem integral_sq_booleanCLTFlow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1)
    {t : ℝ} (ht : 0 < t) : ∫ x, x ^ 2 ∂(booleanCLTFlow μ t) = 1 := by
  have : IsProbabilityMeasure ((maassenInvMeasure μ).map (fun x : ℝ ↦ (Real.sqrt t)⁻¹ * x)) :=
    isProbabilityMeasure_map_const_mul _ _
  rw [booleanCLTFlow_eq_maassenMeasure_maassenInvMeasure μ h2 hm1 hm2 ht]
  exact integral_sq_maassenMeasure _

/-- The Boolean central limit flow bundled in `ProbabilityMeasure ℝ` (`booleanCLTFlow μ t` for
`0 < t`, `TauCeti.Probability.rademacherMeasure` otherwise). -/
def booleanCLTFlowProb (μ : Measure ℝ) (t : ℝ) : ProbabilityMeasure ℝ :=
  if 0 < t then (booleanCLTFlow μ t).toProbabilityMeasure
  else TauCeti.Probability.rademacherMeasure.toProbabilityMeasure

/-- Definitional unfolding of `booleanCLTFlowProb`. -/
theorem booleanCLTFlowProb_def (μ : Measure ℝ) (t : ℝ) :
    booleanCLTFlowProb μ t = if 0 < t then (booleanCLTFlow μ t).toProbabilityMeasure
      else TauCeti.Probability.rademacherMeasure.toProbabilityMeasure := by
  rw [booleanCLTFlowProb]

@[simp] theorem coe_booleanCLTFlowProb (μ : Measure ℝ)
    {t : ℝ} (ht : 0 < t) : (booleanCLTFlowProb μ t : Measure ℝ) = booleanCLTFlow μ t := by
  rw [booleanCLTFlowProb_def]; split_ifs; exact Measure.coe_toProbabilityMeasure _

private lemma tendsto_cauchyTransform_map_inv_sqrt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun t : ℝ ↦ cauchyTransform (ν.map (fun x : ℝ ↦ (Real.sqrt t)⁻¹ * x)) z)
      atTop (𝓝 z⁻¹) := by
  have hlim : Tendsto (fun t : ℝ ↦ ∫ x, (z - (((Real.sqrt t)⁻¹ * x : ℝ) : ℂ))⁻¹ ∂ν)
      atTop (𝓝 (∫ _, z⁻¹ ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ z.im⁻¹)
      (Eventually.of_forall fun _ ↦
        ((measurable_const.sub (Complex.measurable_ofReal.comp
          (measurable_const_mul _))).inv).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ ?_)
      (integrable_const z.im⁻¹) (ae_of_all _ fun x ↦ ?_)
    · rw [norm_inv]
      exact inv_anti₀ hz (by simpa [abs_of_pos hz] using
        Complex.abs_im_le_norm (z - (((Real.sqrt t)⁻¹ * x : ℝ) : ℂ)))
    · have hmul : Tendsto (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * x) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).mul_const x
      have hm : Tendsto (fun t : ℝ ↦ (((Real.sqrt t)⁻¹ * x : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hmul
      exact (by simpa using tendsto_const_nhds.sub hm :
        Tendsto (fun t : ℝ ↦ z - (((Real.sqrt t)⁻¹ * x : ℝ) : ℂ)) atTop (𝓝 z)).inv₀
        (fun h ↦ by simp [h] at hz)
  rw [show (∫ _, z⁻¹ ∂ν) = z⁻¹ by simp [probReal_univ]] at hlim
  refine hlim.congr fun t ↦ ?_
  rw [cauchyTransform_eq_integral]
  exact (integral_map (measurable_const_mul _).aemeasurable
    (((measurable_const.sub Complex.measurable_ofReal).inv).aestronglyMeasurable)).symm

/-- **Continuous-Time Boolean Central Limit Theorem.**
For every `μ ∈ P_{0,1}(ℝ)`, `booleanCLTFlowProb μ t` converges weakly as `t → +∞` to
`TauCeti.Probability.rademacherMeasure`. -/
theorem tendsto_booleanCLTFlowProb (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1) :
    Tendsto (booleanCLTFlowProb μ) atTop
      (𝓝 ⟨TauCeti.Probability.rademacherMeasure, inferInstance⟩) := by
  refine MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform.2 fun z hz ↦ ?_
  rw [ProbabilityMeasure.coe_mk]
  set ν := maassenInvMeasure μ
  have hz_sub_ne : z - z⁻¹ ≠ 0 := fun h0 ↦ by
    have hzne : z ≠ 0 := fun h ↦ by simp [h] at hz
    have him := congrArg Complex.im h0
    rw [Complex.sub_im, Complex.inv_im, neg_div, sub_neg_eq_add, Complex.zero_im] at him
    linarith [div_pos hz (Complex.normSq_pos.2 hzne)]
  have hrad_res : resolventTransform TauCeti.Probability.rademacherMeasure z = -(z - z⁻¹)⁻¹ := by
    rw [← symBernoulli_eq_rademacherMeasure]
    have hF := recipCauchyTransform_symBernoulli hz
    rw [recipCauchyTransform_def, cauchyTransform_def] at hF
    have hinv : (-resolventTransform symBernoulli z) = (z - z⁻¹)⁻¹ := by rw [← hF, inv_inv]
    linear_combination -hinv
  rw [hrad_res]
  refine (((tendsto_const_nhds.sub (tendsto_cauchyTransform_map_inv_sqrt ν hz)).inv₀
    hz_sub_ne).neg).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have : IsProbabilityMeasure (ν.map (fun x : ℝ ↦ (Real.sqrt t)⁻¹ * x)) :=
    isProbabilityMeasure_map_const_mul ν _
  rw [coe_booleanCLTFlowProb μ ht,
    booleanCLTFlow_eq_maassenMeasure_maassenInvMeasure μ h2 hm1 hm2 ht]
  have hF := recipCauchyTransform_maassenMeasure (ν.map (fun x : ℝ ↦ (Real.sqrt t)⁻¹ * x)) hz
  rw [recipCauchyTransform_def, cauchyTransform_def] at hF
  have hinv : (-resolventTransform (maassenMeasure (ν.map (fun x : ℝ ↦ (Real.sqrt t)⁻¹ * x))) z) =
      (z - cauchyTransform (ν.map (fun x : ℝ ↦ (Real.sqrt t)⁻¹ * x)) z)⁻¹ := by
    rw [← hF, inv_inv]
  rw [← hinv, neg_neg]

end PaperLib.ProbabilityTheory

end
