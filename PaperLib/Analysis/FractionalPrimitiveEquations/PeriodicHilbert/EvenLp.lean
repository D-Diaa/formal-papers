module

public import PaperLib.Analysis.FractionalPrimitiveEquations.PeriodicMultiplier

/-!
# Complex-Linear Periodic Hilbert Transform and Even-Integer $L^{2k}$ Bounds

Complex-linear lift of the periodic Hilbert transform $\mathcal{H}$ to a contraction on
$L^2(\mathbb{T}, \mathbb{C})$ (`complexHilbertLp`), its Fourier-basis characterization,
almost-everywhere agreement with `circleHilbertTransform` on real $L^2(\mathbb{T})$ profiles,
$L^2(\mathbb{T})$ skew-adjointness, and Marcel Riesz's even-integer $L^{2k}(\mathbb{T}, \mathbb{C})$
bound $\|\mathcal{H}_{\mathbb{C}} P\|_{L^{2k}} \le 4 \cdot 4^k \|P\|_{L^{2k}}$ for complex
trigonometric polynomials.

## Main declarations

- `hilbertTransformSymbol_neg_eq_neg`: oddness $\sigma_{\mathcal{H}}(-k) = -\sigma_{\mathcal{H}}(k)$
  of the periodic Hilbert transform symbol.
- `complexHilbertLp`, `complexHilbertLp_def`: complex-linear lift of the periodic Hilbert
  transform to `Lp ℂ 2 haarAddCircle →L[ℂ] Lp ℂ 2 haarAddCircle` and its spectral characterization.
- `norm_complexHilbertLp_le_one`: $L^2(\mathbb{T}, \mathbb{C})$ contraction bound
  `‖complexHilbertLp‖ ≤ 1`.
- `fourierCoeff_complexHilbertLp`, `complexHilbertLp_fourierLp`: Fourier-coefficient and
  trigonometric eigenmode actions of `complexHilbertLp`.
- `complexHilbertLp_ofReal_ae_eq`: almost-everywhere agreement of `complexHilbertLp` with
  `circleHilbertTransform` on real $L^2(\mathbb{T})$ profiles.
- `integral_circleHilbertTransform_mul_eq_neg`: $L^2(\mathbb{T})$ skew-adjointness
  $\int_{\mathbb{T}} (\mathcal{H} f) g = -\int_{\mathbb{T}} f (\mathcal{H} g)$.
- `eLpNorm_trigPoly_hilbert_le`: even-integer $L^{2k}(\mathbb{T}, \mathbb{C})$ bound for complex
  trigonometric polynomials ($k \ge 1$).
-/

public section

section PeriodicHilbertEvenLp

namespace FractionalPrimitiveEquations

open MeasureTheory AddCircle Filter Set
open scoped ENNReal NNReal ComplexConjugate Topology

/-! ### Complex-Linear Hilbert Transform on $L^2(\mathbb{T}, \mathbb{C})$ -/

private lemma volume_eq_haar :
    (volume : Measure UnitAddCircle) = (haarAddCircle : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- Oddness of the periodic Hilbert transform symbol:
`hilbertTransformSymbol (-k) = -hilbertTransformSymbol k`. -/
theorem hilbertTransformSymbol_neg_eq_neg (k : ℤ) :
    hilbertTransformSymbol (-k) = -hilbertTransformSymbol k := by
  rw [hilbertTransformSymbol_apply, hilbertTransformSymbol_apply]
  split_ifs with h1 h2 h3 h4 <;> first | omega | simp

private lemma conj_hilbertTransformSymbol (k : ℤ) :
    conj (hilbertTransformSymbol k) = -hilbertTransformSymbol k := by
  rw [← hilbertTransformSymbol_neg, hilbertTransformSymbol_neg_eq_neg]

private lemma norm_hilbertTransformSymbol_sq_le_one (k : ℤ) :
    ‖hilbertTransformSymbol k‖ ^ 2 ≤ 1 := by
  simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_hilbertTransformSymbol_le_one k) 2

private lemma memℓp_hilbertSeq (c : lp (fun _ : ℤ ↦ ℂ) 2) :
    Memℓp (fun k : ℤ ↦ hilbertTransformSymbol k * c k) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  have hc := (memℓp_gen_iff h2).mp (lp.memℓp c)
  refine hc.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (norm_hilbertTransformSymbol_sq_le_one k)

private noncomputable def hilbertSeqLM :
    lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun c := ⟨(fun k ↦ hilbertTransformSymbol k * c k : PreLp (fun _ : ℤ ↦ ℂ)), memℓp_hilbertSeq c⟩
  map_add' a b := Subtype.ext (funext fun k ↦ mul_add _ _ _)
  map_smul' r a := Subtype.ext (funext fun k ↦ by
    change hilbertTransformSymbol k * (r * a k) = r * (hilbertTransformSymbol k * a k); ring)

private noncomputable def hilbertSeqCLM :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  hilbertSeqLM.mkContinuous 1 fun c ↦ by
    rw [one_mul]
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg c) ?_
    simp_rw [← sq]
    have hL := lp.norm_rpow_eq_tsum h2 (hilbertSeqLM c)
    have hR := lp.norm_rpow_eq_tsum h2 c
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hL hR
    have hsumR : Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_gen_iff h2).mp (lp.memℓp c)
    have hle : ∀ k : ℤ, ‖hilbertSeqLM c k‖ ^ 2 ≤ ‖c k‖ ^ 2 := fun k ↦ by
      change ‖hilbertTransformSymbol k * c k‖ ^ 2 ≤ ‖c k‖ ^ 2
      rw [norm_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (norm_hilbertTransformSymbol_sq_le_one k)
    rw [hL, hR]
    exact (hsumR.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle).tsum_le_tsum hle hsumR

private lemma hilbertSeqCLM_apply (c : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    hilbertSeqCLM c k = hilbertTransformSymbol k * c k := rfl

private lemma norm_hilbertSeqCLM_le_one : ‖hilbertSeqCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Complex-linear periodic Hilbert transform lifted to a bounded linear operator on
$L^2(\mathbb{T}, \mathbb{C})$ via the orthonormal Fourier basis `fourierBasis`. -/
noncomputable def complexHilbertLp :
    Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle) →L[ℂ]
      Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle) :=
  ((fourierBasis (T := 1)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (hilbertSeqCLM.comp (fourierBasis (T := 1)).repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Defining spectral characterization of `complexHilbertLp`: on the $k$-th `fourierBasis`
coordinate it multiplies by `hilbertTransformSymbol k`. -/
theorem complexHilbertLp_def (f : Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle)) (k : ℤ) :
    (fourierBasis (T := 1)).repr (complexHilbertLp f) k =
      hilbertTransformSymbol k * (fourierBasis (T := 1)).repr f k := by
  have h : (fourierBasis (T := 1)).repr (complexHilbertLp f) =
      hilbertSeqCLM ((fourierBasis (T := 1)).repr f) :=
    (fourierBasis (T := 1)).repr.apply_symm_apply _
  rw [h]; exact hilbertSeqCLM_apply _ k

/-- The complex-linear periodic Hilbert transform `complexHilbertLp` is a contraction on
$L^2(\mathbb{T}, \mathbb{C})$. -/
theorem norm_complexHilbertLp_le_one : ‖complexHilbertLp‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  calc ‖complexHilbertLp f‖
      = ‖hilbertSeqCLM ((fourierBasis (T := 1)).repr f)‖ := by
          change ‖(fourierBasis (T := 1)).repr.symm
            (hilbertSeqCLM ((fourierBasis (T := 1)).repr f))‖ = _
          exact LinearIsometryEquiv.norm_map _ _
    _ ≤ ‖hilbertSeqCLM‖ * ‖(fourierBasis (T := 1)).repr f‖ := hilbertSeqCLM.le_opNorm _
    _ ≤ 1 * ‖f‖ := by
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul_of_nonneg_right norm_hilbertSeqCLM_le_one (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- Fourier-coefficient action of `complexHilbertLp`: multiplying each $k$-th coefficient by
`hilbertTransformSymbol k`. -/
theorem fourierCoeff_complexHilbertLp (f : Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle))
    (k : ℤ) :
    fourierCoeff (T := 1) (complexHilbertLp f : UnitAddCircle → ℂ) k =
      hilbertTransformSymbol k * fourierCoeff (T := 1) (f : UnitAddCircle → ℂ) k := by
  rw [← fourierBasis_repr, ← fourierBasis_repr, complexHilbertLp_def]

/-- Eigenmode action of `complexHilbertLp` on the $L^2(\mathbb{T}, \mathbb{C})$ Fourier character
`fourierLp (T := 1) 2 n`. -/
theorem complexHilbertLp_fourierLp (n : ℤ) :
    complexHilbertLp (fourierLp (T := 1) 2 n) =
      hilbertTransformSymbol n • fourierLp (T := 1) 2 n := by
  apply (fourierBasis (T := 1)).repr.injective; ext k
  rw [fourierBasis_repr, fourierCoeff_complexHilbertLp, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, fourierBasis_repr, fourierCoeff_congr_ae (coeFn_fourierLp (T := 1) 2 n),
    fourierCoeff_fourier]
  by_cases h : k = n <;> simp [h]

/-- On every real profile $f \in L^2(\mathbb{T})$, `complexHilbertLp` agrees almost everywhere with
the real-valued periodic Hilbert transform `circleHilbertTransform f`. -/
theorem complexHilbertLp_ofReal_ae_eq {f : UnitAddCircle → ℝ}
    (hf : MemLp f 2 (volume : Measure UnitAddCircle))
    (hfC : MemLp (fun x : UnitAddCircle ↦ (f x : ℂ)) 2 haarAddCircle) :
    (complexHilbertLp (hfC.toLp _) : UnitAddCircle → ℂ) =ᵐ[haarAddCircle]
      fun x : UnitAddCircle ↦ (circleHilbertTransform f x : ℂ) := by
  have hH2 : MemLp (circleHilbertTransform f) 2 haarAddCircle := by
    rw [← volume_eq_haar, circleHilbertTransform_def]
    exact memLp_circleMultiplier_two hilbertTransformSymbol f
  have hHC : MemLp (fun x : UnitAddCircle ↦ (circleHilbertTransform f x : ℂ)) 2 haarAddCircle :=
    Complex.ofRealCLM.comp_memLp' hH2
  have heq : complexHilbertLp (hfC.toLp _) = hHC.toLp _ := by
    apply (fourierBasis (T := 1)).repr.injective; ext k
    rw [fourierBasis_repr, fourierCoeff_complexHilbertLp, fourierBasis_repr,
      fourierCoeff_congr_ae hfC.coeFn_toLp, fourierCoeff_congr_ae hHC.coeFn_toLp,
      ← circleFourierCoeff_def, ← circleFourierCoeff_def, circleHilbertTransform_def,
      circleFourierCoeff_circleMultiplier hilbertTransformSymbol_neg
        (memCircleMultiplierDomain_hilbert_of_memLp_two hf) k]
  exact (heq ▸ hHC.coeFn_toLp : _ =ᵐ[haarAddCircle] _)

/-- $L^2(\mathbb{T})$ skew-adjointness of the real periodic Hilbert transform:
$\int_{\mathbb{T}} (\mathcal{H} f)(x)\,g(x)\,dx = -\int_{\mathbb{T}} f(x)\,(\mathcal{H} g)(x)\,dx$
for all $f, g \in L^2(\mathbb{T})$. -/
theorem integral_circleHilbertTransform_mul_eq_neg {f g : UnitAddCircle → ℝ}
    (hf : MemLp f 2 (volume : Measure UnitAddCircle))
    (hg : MemLp g 2 (volume : Measure UnitAddCircle)) :
    ∫ x : UnitAddCircle, circleHilbertTransform f x * g x =
      -∫ x : UnitAddCircle, f x * circleHilbertTransform g x := by
  have hf_h : MemLp f 2 haarAddCircle := by rwa [← volume_eq_haar]
  have hg_h : MemLp g 2 haarAddCircle := by rwa [← volume_eq_haar]
  have hHf_h : MemLp (circleHilbertTransform f) 2 haarAddCircle := by
    rw [← volume_eq_haar, circleHilbertTransform_def]
    exact memLp_circleMultiplier_two hilbertTransformSymbol f
  have hHg_h : MemLp (circleHilbertTransform g) 2 haarAddCircle := by
    rw [← volume_eq_haar, circleHilbertTransform_def]
    exact memLp_circleMultiplier_two hilbertTransformSymbol g
  have hfC : MemLp (fun x : UnitAddCircle ↦ (f x : ℂ)) 2 haarAddCircle :=
    Complex.ofRealCLM.comp_memLp' hf_h
  have hgC : MemLp (fun x : UnitAddCircle ↦ (g x : ℂ)) 2 haarAddCircle :=
    Complex.ofRealCLM.comp_memLp' hg_h
  let F : Lp ℂ 2 haarAddCircle := hfC.toLp _
  let G : Lp ℂ 2 haarAddCircle := hgC.toLp _
  have hskew : @inner ℂ _ _ (complexHilbertLp F) G = -@inner ℂ _ _ F (complexHilbertLp G) := by
    rw [← (fourierBasis (T := 1)).repr.inner_map_map (complexHilbertLp F) G,
      ← (fourierBasis (T := 1)).repr.inner_map_map F (complexHilbertLp G)]
    have hsum : ∀ u v : lp (fun _ : ℤ ↦ ℂ) 2,
        @inner ℂ _ _ u v = ∑' k : ℤ, conj (u k) * v k := fun u v ↦ by
      rw [lp.inner_eq_tsum]; congr 1 with k; simp [mul_comm]
    rw [hsum, hsum, ← tsum_neg]; congr 1 with k
    rw [fourierBasis_repr, fourierCoeff_complexHilbertLp, fourierBasis_repr,
      fourierBasis_repr, fourierBasis_repr, fourierCoeff_complexHilbertLp, map_mul,
      conj_hilbertTransformSymbol]
    ring
  have hHF := complexHilbertLp_ofReal_ae_eq hf hfC
  have hHG := complexHilbertLp_ofReal_ae_eq hg hgC
  have hint1 : Integrable (fun x : UnitAddCircle ↦ circleHilbertTransform f x * g x)
      haarAddCircle := hHf_h.integrable_mul hg_h
  have hint2 : Integrable (fun x : UnitAddCircle ↦ f x * circleHilbertTransform g x)
      haarAddCircle := hf_h.integrable_mul hHg_h
  have hL : @inner ℂ _ _ (complexHilbertLp F) G =
      ((∫ x : UnitAddCircle, circleHilbertTransform f x * g x ∂haarAddCircle : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def,
      show ((∫ x : UnitAddCircle, circleHilbertTransform f x * g x ∂haarAddCircle : ℝ) : ℂ) =
        ∫ x : UnitAddCircle, ((circleHilbertTransform f x * g x : ℝ) : ℂ) ∂haarAddCircle from
        (Complex.ofRealCLM.integral_comp_comm hint1).symm]
    refine integral_congr_ae ?_
    filter_upwards [hHF, hgC.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  have hR : @inner ℂ _ _ F (complexHilbertLp G) =
      ((∫ x : UnitAddCircle, f x * circleHilbertTransform g x ∂haarAddCircle : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def,
      show ((∫ x : UnitAddCircle, f x * circleHilbertTransform g x ∂haarAddCircle : ℝ) : ℂ) =
        ∫ x : UnitAddCircle, ((f x * circleHilbertTransform g x : ℝ) : ℂ) ∂haarAddCircle from
        (Complex.ofRealCLM.integral_comp_comm hint2).symm]
    refine integral_congr_ae ?_
    filter_upwards [hfC.coeFn_toLp, hHG] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  rw [volume_eq_haar]
  rw [hL, hR, ← Complex.ofReal_neg] at hskew
  exact Complex.ofReal_injective hskew

/-! ### Even-Integer $L^{2k}$ Bounds for Trigonometric Polynomials -/

private noncomputable def evalTrig (L : List (ℂ × ℤ)) (x : UnitAddCircle) : ℂ :=
  (L.map fun p ↦ p.1 * fourier (T := 1) p.2 x).sum

private lemma continuous_evalTrig (L : List (ℂ × ℤ)) : Continuous (evalTrig L) := by
  induction L with
  | nil => exact show Continuous (fun _ : UnitAddCircle ↦ (0 : ℂ)) from continuous_const
  | cons p L ih =>
    change Continuous (fun x : UnitAddCircle ↦ p.1 * fourier (T := 1) p.2 x + evalTrig L x)
    exact (continuous_const.mul (fourier (T := 1) p.2).continuous).add ih

private lemma integral_fourier_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ x : UnitAddCircle, fourier (T := 1) n x ∂haarAddCircle = 0 := by
  have h := congr_fun (fourierCoeff_fourier (T := 1) n) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, Pi.single_apply,
    eq_comm (a := (0 : ℤ))] at h
  rw [h, ite_eq_right_iff.mpr fun h0 ↦ (hn h0).elim]

private lemma integral_evalTrig_eq_zero {L : List (ℂ × ℤ)} (hpos : ∀ p ∈ L, 0 < p.2) :
    ∫ x : UnitAddCircle, evalTrig L x ∂haarAddCircle = 0 := by
  induction L with
  | nil => simp [evalTrig]
  | cons p L ih =>
    have hp : 0 < p.2 := hpos p (by simp)
    have hL : ∀ q ∈ L, 0 < q.2 := fun q hq ↦ hpos q (by simp [hq])
    have hint1 : Integrable (fun x : UnitAddCircle ↦ p.1 * fourier (T := 1) p.2 x) haarAddCircle :=
      (continuous_const.mul (fourier (T := 1) p.2).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (evalTrig L) haarAddCircle :=
      (continuous_evalTrig L).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change ∫ x : UnitAddCircle, (p.1 * fourier (T := 1) p.2 x + evalTrig L x) ∂haarAddCircle = 0
    rw [integral_add hint1 hint2, integral_const_mul, integral_fourier_eq_zero hp.ne', mul_zero,
      zero_add]
    exact ih hL

private def mulTrigList (L₁ L₂ : List (ℂ × ℤ)) : List (ℂ × ℤ) :=
  L₁.flatMap fun p ↦ L₂.map fun q ↦ (p.1 * q.1, p.2 + q.2)

private lemma evalTrig_map_mul (p : ℂ × ℤ) (L₂ : List (ℂ × ℤ)) (x : UnitAddCircle) :
    evalTrig (L₂.map fun q ↦ (p.1 * q.1, p.2 + q.2)) x =
      p.1 * fourier (T := 1) p.2 x * evalTrig L₂ x := by
  induction L₂ with
  | nil => simp [evalTrig]
  | cons q L₂ ih =>
    simp only [evalTrig, List.map_cons, List.sum_cons, mul_add, fourier_add] at ih ⊢
    rw [ih]; ring

private lemma evalTrig_mulTrigList (L₁ L₂ : List (ℂ × ℤ)) (x : UnitAddCircle) :
    evalTrig (mulTrigList L₁ L₂) x = evalTrig L₁ x * evalTrig L₂ x := by
  induction L₁ with
  | nil => simp [evalTrig, mulTrigList]
  | cons p L₁ ih =>
    have hcons : evalTrig (mulTrigList (p :: L₁) L₂) x =
        evalTrig (L₂.map fun q ↦ (p.1 * q.1, p.2 + q.2)) x + evalTrig (mulTrigList L₁ L₂) x := by
      simp [evalTrig, mulTrigList]
    rw [hcons, evalTrig_map_mul, ih]
    simp [evalTrig, add_mul]

private lemma mulTrigList_pos {L₁ L₂ : List (ℂ × ℤ)} (h₁ : ∀ p ∈ L₁, 0 < p.2)
    (h₂ : ∀ q ∈ L₂, 0 < q.2) : ∀ r ∈ mulTrigList L₁ L₂, 0 < r.2 := by
  intro r hr
  simp only [mulTrigList, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨p, hp, q, hq, rfl⟩
  exact add_pos (h₁ p hp) (h₂ q hq)

private lemma integral_evalTrig_pow_eq_zero {L : List (ℂ × ℤ)} (hpos : ∀ p ∈ L, 0 < p.2)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ x : UnitAddCircle, evalTrig L x ^ m ∂haarAddCircle = 0 := by
  have hex : ∀ n : ℕ, 1 ≤ n → ∃ L' : List (ℂ × ℤ),
      (∀ p ∈ L', 0 < p.2) ∧ ∀ x : UnitAddCircle, evalTrig L x ^ n = evalTrig L' x := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · exact ⟨L, hpos, fun _ ↦ pow_one _⟩
      · obtain ⟨L', hL'pos, hL'eq⟩ := ih (Nat.one_le_iff_ne_zero.mpr hn0)
        refine ⟨mulTrigList L' L, mulTrigList_pos hL'pos hpos, fun x ↦ ?_⟩
        rw [pow_succ, hL'eq x, evalTrig_mulTrigList]
  obtain ⟨L', hL'pos, hL'eq⟩ := hex m hm
  simp_rw [hL'eq]
  exact integral_evalTrig_eq_zero hL'pos

private lemma re_add_I_mul_pow_two_mul (a b : ℝ) (k : ℕ) :
    (((a : ℂ) + Complex.I * (b : ℂ)) ^ (2 * k)).re =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * ((2 * k).choose (2 * j) : ℝ) * (a ^ (2 * k - 2 * j) * b ^ (2 * j)) := by
  rw [add_comm, add_pow, Complex.re_sum]
  have hsplit : ∀ n : ℕ, ∑ m ∈ Finset.range (2 * n + 1),
      (((Complex.I * (b : ℂ)) ^ m * (a : ℂ) ^ (2 * k - m) * ((2 * k).choose m : ℂ)).re) =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ j * ((2 * k).choose (2 * j) : ℝ) * (a ^ (2 * k - 2 * j) * b ^ (2 * j)) := by
    intro n
    induction n with
    | zero => simp [← Complex.ofReal_pow]
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ (n := n + 1)]
      have hodd : (((Complex.I * (b : ℂ)) ^ (2 * n + 1) * (a : ℂ) ^ (2 * k - (2 * n + 1)) *
          ((2 * k).choose (2 * n + 1) : ℂ)).re) = 0 := by
        have hcast : (Complex.I * (b : ℂ)) ^ (2 * n + 1) * (a : ℂ) ^ (2 * k - (2 * n + 1)) *
            ((2 * k).choose (2 * n + 1) : ℂ) =
            (((-1 : ℝ) ^ n * b ^ (2 * n + 1) * a ^ (2 * k - (2 * n + 1)) *
              ((2 * k).choose (2 * n + 1) : ℝ) : ℝ) : ℂ) * Complex.I := by
          rw [mul_pow, pow_succ, pow_mul, Complex.I_sq]; push_cast; ring
        rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have heven : (((Complex.I * (b : ℂ)) ^ (2 * n + 2) * (a : ℂ) ^ (2 * k - (2 * n + 2)) *
          ((2 * k).choose (2 * n + 2) : ℂ)).re) =
          (-1 : ℝ) ^ (n + 1) * ((2 * k).choose (2 * (n + 1)) : ℝ) *
            (a ^ (2 * k - 2 * (n + 1)) * b ^ (2 * (n + 1))) := by
        have hcast : (Complex.I * (b : ℂ)) ^ (2 * n + 2) * (a : ℂ) ^ (2 * k - (2 * n + 2)) *
            ((2 * k).choose (2 * n + 2) : ℂ) =
            (((-1 : ℝ) ^ (n + 1) * ((2 * k).choose (2 * (n + 1)) : ℝ) *
              (a ^ (2 * k - 2 * (n + 1)) * b ^ (2 * (n + 1))) : ℝ) : ℂ) := by
          rw [show 2 * n + 2 = 2 * (n + 1) by omega, mul_pow, pow_mul, Complex.I_sq]
          push_cast; ring
        rw [hcast, Complex.ofReal_re]
      rw [hodd, add_zero, heven]
  exact hsplit k

private lemma integral_abs_pow_eq_lpNorm_pow {u : UnitAddCircle → ℝ} (hu : Continuous u)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ x : UnitAddCircle, |u x| ^ m ∂haarAddCircle =
      lpNorm u (m : ℝ≥0∞) haarAddCircle ^ m := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [lpNorm_eq_integral_norm_rpow_toReal hm0 (ENNReal.natCast_ne_top m) hu.aestronglyMeasurable,
    ENNReal.toReal_natCast, ← Real.rpow_natCast _ m,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), inv_mul_cancel₀ hmR, Real.rpow_one]
  congr 1 with x; rw [Real.norm_eq_abs, Real.rpow_natCast]

private lemma ae_eq_zero_of_lpNorm_eq_zero {u : UnitAddCircle → ℝ} (hu : Continuous u)
    {m : ℕ} (hm : 1 ≤ m) (h0 : lpNorm u (m : ℝ≥0∞) haarAddCircle = 0) :
    ∀ᵐ x ∂haarAddCircle, |u x| = 0 := by
  have hint : Integrable (fun x : UnitAddCircle ↦ |u x| ^ m) haarAddCircle :=
    ((continuous_pow m).comp hu.abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hae : (fun x : UnitAddCircle ↦ |u x| ^ m) =ᵐ[haarAddCircle] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ pow_nonneg (abs_nonneg _) _) hint).mp
      (by rw [integral_abs_pow_eq_lpNorm_pow hu hm, h0, zero_pow (by omega)])
  filter_upwards [hae] with x hx
  exact (pow_eq_zero_iff (by omega : m ≠ 0)).mp hx

private lemma integral_pow_mul_pow_le {u v : UnitAddCircle → ℝ} (hu : Continuous u)
    (hv : Continuous v) {k j : ℕ} (hjk : j < k) :
    ∫ x : UnitAddCircle, |u x| ^ (2 * k - 2 * j) * |v x| ^ (2 * j) ∂haarAddCircle ≤
      lpNorm u ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle ^ (2 * k - 2 * j) *
        lpNorm v ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle ^ (2 * j) := by
  have hk1 : 1 ≤ 2 * k := by omega
  have hU_eq := integral_abs_pow_eq_lpNorm_pow hu hk1
  have hV_eq := integral_abs_pow_eq_lpNorm_pow hv hk1
  set U : ℝ := lpNorm u ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle
  set V : ℝ := lpNorm v ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle
  have hU_nn : 0 ≤ U := lpNorm_nonneg
  have hV_nn : 0 ≤ V := lpNorm_nonneg
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [hU_eq]
  rcases hU_nn.eq_or_lt with hU0 | hU_pos
  · rw [integral_eq_zero_of_ae ((ae_eq_zero_of_lpNorm_eq_zero hu hk1 hU0.symm).mono fun x hx ↦ by
      rw [hx, zero_pow (by omega), zero_mul, Pi.zero_apply])]
    exact mul_nonneg (pow_nonneg hU_nn _) (pow_nonneg hV_nn _)
  rcases hV_nn.eq_or_lt with hV0 | hV_pos
  · rw [integral_eq_zero_of_ae ((ae_eq_zero_of_lpNorm_eq_zero hv hk1 hV0.symm).mono fun x hx ↦ by
      rw [hx, zero_pow (by omega), mul_zero, Pi.zero_apply])]
    exact mul_nonneg (pow_nonneg hU_nn _) (pow_nonneg hV_nn _)
  let w₁ : ℝ := ((k - j : ℕ) : ℝ) / (k : ℝ)
  let w₂ : ℝ := (j : ℝ) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hw : w₁ + w₂ = 1 := by
    simp only [w₁, w₂, Nat.cast_sub hjk.le]; field_simp [hk_pos.ne']; ring
  have hpt : ∀ x : UnitAddCircle,
      (|u x| / U) ^ (2 * k - 2 * j) * (|v x| / V) ^ (2 * j) ≤
        w₁ * (|u x| / U) ^ (2 * k) + w₂ * (|v x| / V) ^ (2 * k) := fun x ↦ by
    have h1 : ((|u x| / U) ^ (2 * k)) ^ w₁ = (|u x| / U) ^ (2 * k - 2 * j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((2 * k : ℕ) : ℝ) * w₁ = ((2 * k - 2 * j : ℕ) : ℝ) by
          simp only [w₁, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 2 * j ≤ 2 * k),
            Nat.cast_sub hjk.le]; field_simp [hk_pos.ne'],
        Real.rpow_natCast]
    have h2 : ((|v x| / V) ^ (2 * k)) ^ w₂ = (|v x| / V) ^ (2 * j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((2 * k : ℕ) : ℝ) * w₂ = ((2 * j : ℕ) : ℝ) by
          simp only [w₂, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hk_pos.ne'],
        Real.rpow_natCast]
    rw [← h1, ← h2]
    exact Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
      (by positivity) (by positivity) hw
  have hintL : Integrable (fun x : UnitAddCircle ↦
      (|u x| / U) ^ (2 * k - 2 * j) * (|v x| / V) ^ (2 * j)) haarAddCircle :=
    (((hu.abs.div_const U).pow _).mul ((hv.abs.div_const V).pow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintU : Integrable (fun x : UnitAddCircle ↦ w₁ * (|u x| / U) ^ (2 * k)) haarAddCircle :=
    (continuous_const.mul ((hu.abs.div_const U).pow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintV : Integrable (fun x : UnitAddCircle ↦ w₂ * (|v x| / V) ^ (2 * k)) haarAddCircle :=
    (continuous_const.mul ((hv.abs.div_const V).pow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnorm_le : ∫ x : UnitAddCircle,
      (|u x| / U) ^ (2 * k - 2 * j) * (|v x| / V) ^ (2 * j) ∂haarAddCircle ≤ 1 := by
    calc ∫ x : UnitAddCircle,
            (|u x| / U) ^ (2 * k - 2 * j) * (|v x| / V) ^ (2 * j) ∂haarAddCircle
        ≤ ∫ x : UnitAddCircle,
            (w₁ * (|u x| / U) ^ (2 * k) + w₂ * (|v x| / V) ^ (2 * k)) ∂haarAddCircle :=
          integral_mono hintL (hintU.add hintV) hpt
      _ = w₁ * (∫ x : UnitAddCircle, (|u x| / U) ^ (2 * k) ∂haarAddCircle) +
            w₂ * (∫ x : UnitAddCircle, (|v x| / V) ^ (2 * k) ∂haarAddCircle) := by
          rw [integral_add hintU hintV, integral_const_mul, integral_const_mul]
      _ = w₁ * 1 + w₂ * 1 := by
          simp_rw [div_pow, integral_div, hU_eq, hV_eq, div_self (pow_ne_zero _ hU_pos.ne'),
            div_self (pow_ne_zero _ hV_pos.ne')]
      _ = 1 := by linarith
  have hrew : ∫ x : UnitAddCircle, |u x| ^ (2 * k - 2 * j) * |v x| ^ (2 * j) ∂haarAddCircle =
      (U ^ (2 * k - 2 * j) * V ^ (2 * j)) *
        ∫ x : UnitAddCircle,
          (|u x| / U) ^ (2 * k - 2 * j) * (|v x| / V) ^ (2 * j) ∂haarAddCircle := by
    rw [← integral_const_mul]
    congr 1 with x
    rw [div_pow, div_pow]; field_simp [hU_pos.ne', hV_pos.ne']
  rw [hrew]
  exact (mul_le_mul_of_nonneg_left hnorm_le (by positivity)).trans_eq (mul_one _)

private lemma lpNorm_im_le_four_pow_mul_re_of_integral_pow_eq_zero {u v : UnitAddCircle → ℝ}
    (hu : Continuous u) (hv : Continuous v) {k : ℕ} (hk : 1 ≤ k)
    (hint : ∫ x : UnitAddCircle,
      ((u x : ℂ) + Complex.I * (v x : ℂ)) ^ (2 * k) ∂haarAddCircle = 0) :
    lpNorm v ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle ≤
      (4 : ℝ) ^ k * lpNorm u ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by
  have hk1 : 1 ≤ 2 * k := by omega
  set U : ℝ := lpNorm u ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle
  set V : ℝ := lpNorm v ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle
  have hre_zero : ∫ x : UnitAddCircle,
      (((u x : ℂ) + Complex.I * (v x : ℂ)) ^ (2 * k)).re ∂haarAddCircle = 0 := by
    have hcont : Continuous (fun x : UnitAddCircle ↦
        ((u x : ℂ) + Complex.I * (v x : ℂ)) ^ (2 * k)) :=
      ((Complex.continuous_ofReal.comp hu).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hv))).pow (2 * k)
    have hintC : Integrable (fun x : UnitAddCircle ↦
        ((u x : ℂ) + Complex.I * (v x : ℂ)) ^ (2 * k)) haarAddCircle :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa [hint] using Complex.reCLM.integral_comp_comm hintC
  simp_rw [re_add_I_mul_pow_two_mul] at hre_zero
  have hterm_int (j : ℕ) : Integrable (fun x : UnitAddCircle ↦
      (-1 : ℝ) ^ j * ((2 * k).choose (2 * j) : ℝ) *
        (u x ^ (2 * k - 2 * j) * v x ^ (2 * j))) haarAddCircle :=
    (continuous_const.mul ((hu.pow _).mul (hv.pow _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun j _ ↦ hterm_int j, Finset.sum_range_succ] at hre_zero
  have htop : ∫ x : UnitAddCircle, (-1 : ℝ) ^ k * ((2 * k).choose (2 * k) : ℝ) *
      (u x ^ (2 * k - 2 * k) * v x ^ (2 * k)) ∂haarAddCircle =
      (-1 : ℝ) ^ k * V ^ (2 * k) := by
    simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, one_mul,
      integral_const_mul]
    congr 1; rw [← integral_abs_pow_eq_lpNorm_pow hv hk1]
    congr 1 with x; rw [pow_mul, pow_mul, sq_abs]
  rw [htop] at hre_zero
  have hVpow : V ^ (2 * k) ≤ ∑ j ∈ Finset.range k,
      ((2 * k).choose (2 * j) : ℝ) * U ^ (2 * k - 2 * j) * V ^ (2 * j) := by
    have heq : (-1 : ℝ) ^ k * V ^ (2 * k) =
        -(∑ j ∈ Finset.range k, ∫ x : UnitAddCircle, (-1 : ℝ) ^ j *
          ((2 * k).choose (2 * j) : ℝ) *
          (u x ^ (2 * k - 2 * j) * v x ^ (2 * j)) ∂haarAddCircle) := by linarith
    have habs : V ^ (2 * k) = |(-1 : ℝ) ^ k * V ^ (2 * k)| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg lpNorm_nonneg _)]
    rw [habs, heq, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [Finset.mem_range] at hj
    rw [integral_const_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    calc ((2 * k).choose (2 * j) : ℝ) *
            |∫ x : UnitAddCircle, u x ^ (2 * k - 2 * j) * v x ^ (2 * j) ∂haarAddCircle|
        ≤ ((2 * k).choose (2 * j) : ℝ) *
            ∫ x : UnitAddCircle, |u x ^ (2 * k - 2 * j) * v x ^ (2 * j)| ∂haarAddCircle := by
          gcongr
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x : UnitAddCircle ↦ u x ^ (2 * k - 2 * j) * v x ^ (2 * j))
      _ = ((2 * k).choose (2 * j) : ℝ) *
            ∫ x : UnitAddCircle, |u x| ^ (2 * k - 2 * j) * |v x| ^ (2 * j) ∂haarAddCircle := by
          congr 1; congr 1 with x; rw [abs_mul, abs_pow, abs_pow]
      _ ≤ ((2 * k).choose (2 * j) : ℝ) * (U ^ (2 * k - 2 * j) * V ^ (2 * j)) := by
          gcongr; exact integral_pow_mul_pow_le hu hv hj
      _ = ((2 * k).choose (2 * j) : ℝ) * U ^ (2 * k - 2 * j) * V ^ (2 * j) := by ring
  by_contra! hgt
  have hV_pos : 0 < V := lt_of_le_of_lt (mul_nonneg (by positivity) lpNorm_nonneg) hgt
  have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hU_le : U ≤ ((4 : ℝ) ^ k)⁻¹ * V := by
    rw [inv_mul_eq_div, le_div_iff₀' h4k_pos]; exact hgt.le
  have hterm_le : ∀ j ∈ Finset.range k,
      U ^ (2 * k - 2 * j) * V ^ (2 * j) ≤ (((4 : ℝ) ^ k)⁻¹) ^ 2 * V ^ (2 * k) := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    have hpow_le : (((4 : ℝ) ^ k)⁻¹) ^ (2 * k - 2 * j) ≤ (((4 : ℝ) ^ k)⁻¹) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
        (by omega)
    calc U ^ (2 * k - 2 * j) * V ^ (2 * j)
        ≤ (((4 : ℝ) ^ k)⁻¹ * V) ^ (2 * k - 2 * j) * V ^ (2 * j) := by
          gcongr; exact lpNorm_nonneg
      _ = (((4 : ℝ) ^ k)⁻¹) ^ (2 * k - 2 * j) * V ^ (2 * k) := by
          rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ (((4 : ℝ) ^ k)⁻¹) ^ 2 * V ^ (2 * k) := by gcongr
  have hchoose_sum : ∑ j ∈ Finset.range k, ((2 * k).choose (2 * j) : ℝ) ≤ (4 : ℝ) ^ k := by
    have hsub : (Finset.range k).image (fun j ↦ 2 * j) ⊆ Finset.range (2 * k + 1) := by
      intro m hm; rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj ⊢; omega
    calc ∑ j ∈ Finset.range k, ((2 * k).choose (2 * j) : ℝ)
        = ∑ m ∈ (Finset.range k).image (fun j ↦ 2 * j), ((2 * k).choose m : ℝ) := by
          rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
      _ ≤ ∑ m ∈ Finset.range (2 * k + 1), ((2 * k).choose m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ (2 * k) := by exact_mod_cast Nat.sum_range_choose (2 * k)
      _ = (4 : ℝ) ^ k := by rw [pow_mul]; norm_num
  have hsum_le : ∑ j ∈ Finset.range k,
      ((2 * k).choose (2 * j) : ℝ) * U ^ (2 * k - 2 * j) * V ^ (2 * j) ≤
      ((4 : ℝ) ^ k)⁻¹ * V ^ (2 * k) := by
    calc ∑ j ∈ Finset.range k,
            ((2 * k).choose (2 * j) : ℝ) * U ^ (2 * k - 2 * j) * V ^ (2 * j)
        ≤ ∑ j ∈ Finset.range k,
            ((2 * k).choose (2 * j) : ℝ) * ((((4 : ℝ) ^ k)⁻¹) ^ 2 * V ^ (2 * k)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hterm_le j hj) (Nat.cast_nonneg _)
      _ = (∑ j ∈ Finset.range k, ((2 * k).choose (2 * j) : ℝ)) *
            ((((4 : ℝ) ^ k)⁻¹) ^ 2 * V ^ (2 * k)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (4 : ℝ) ^ k * ((((4 : ℝ) ^ k)⁻¹) ^ 2 * V ^ (2 * k)) := by gcongr
      _ = ((4 : ℝ) ^ k)⁻¹ * V ^ (2 * k) := by field_simp [h4k_pos.ne']
  have hstrict : ((4 : ℝ) ^ k)⁻¹ * V ^ (2 * k) < V ^ (2 * k) := by
    have hinv : ((4 : ℝ) ^ k)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) (by omega))
    have hVp : 0 < V ^ (2 * k) := pow_pos hV_pos _
    nlinarith
  exact hstrict.not_ge (hVpow.trans hsum_le)

private lemma finset_sum_split_sign {M : Type*} [AddCommMonoid M] (s : Finset ℤ) (f : ℤ → M) :
    ∑ n ∈ s, f n = (∑ n ∈ s.filter (0 < ·), f n) + (∑ n ∈ s.filter (· < 0), f n) +
      (∑ n ∈ s.filter (· = 0), f n) := by
  have h1 : s = s.filter (0 < ·) ∪ (s.filter (· < 0) ∪ s.filter (· = 0)) := by
    ext n; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hn; rcases lt_trichotomy n 0 with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨hn, hlt⟩)
      · exact Or.inr (Or.inr ⟨hn, rfl⟩)
      · exact Or.inl ⟨hn, hgt⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hd1 : Disjoint (s.filter (0 < ·)) (s.filter (· < 0) ∪ s.filter (· = 0)) := by
    rw [Finset.disjoint_left]; intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_union] at hn1 hn2; omega
  have hd2 : Disjoint (s.filter (· < 0)) (s.filter (· = 0)) := by
    rw [Finset.disjoint_left]; intro n hn1 hn2
    simp only [Finset.mem_filter] at hn1 hn2; omega
  conv_lhs => rw [h1]
  rw [Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]

private lemma lpNorm_re_trigPoly_hilbert_le {k : ℕ} (hk : 1 ≤ k) (s : Finset ℤ) (c : ℤ → ℂ) :
    lpNorm (fun x : UnitAddCircle ↦
        (∑ n ∈ s, (hilbertTransformSymbol n * c n) * fourier (T := 1) n x).re)
      ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle ≤
      2 * (4 : ℝ) ^ k * lpNorm (fun x : UnitAddCircle ↦ ∑ n ∈ s, c n * fourier (T := 1) n x)
        ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by
  set P : UnitAddCircle → ℂ := fun x ↦ ∑ n ∈ s, c n * fourier (T := 1) n x
  set HP : UnitAddCircle → ℂ :=
    fun x ↦ ∑ n ∈ s, (hilbertTransformSymbol n * c n) * fourier (T := 1) n x
  let L₁ : List (ℂ × ℤ) := (s.filter (0 < ·)).toList.map (fun n ↦ (c n, n))
  let L₂ : List (ℂ × ℤ) := (s.filter (· < 0)).toList.map (fun n ↦ (conj (c n), -n))
  let L : List (ℂ × ℤ) := L₁ ++ L₂
  have hL_pos : ∀ p ∈ L, 0 < p.2 := by
    intro p hp
    simp only [L, L₁, L₂, List.mem_append, List.mem_map, Finset.mem_toList,
      Finset.mem_filter] at hp
    rcases hp with ⟨n, ⟨_, hn⟩, rfl⟩ | ⟨n, ⟨_, hn⟩, rfl⟩
    · exact hn
    · omega
  let Φ : UnitAddCircle → ℂ := evalTrig L
  have hΦ_eq (x : UnitAddCircle) :
      Φ x = (∑ n ∈ s.filter (0 < ·), c n * fourier (T := 1) n x) +
        (∑ n ∈ s.filter (· < 0), conj (c n) * fourier (T := 1) (-n) x) := by
    simp only [Φ, evalTrig, L, L₁, L₂, List.map_append, List.sum_append, List.map_map]
    congr 1
    · simp [Function.comp_def]
    · simp [Function.comp_def]
  let c₀ : ℝ := ∑ n ∈ s.filter (· = 0), (c n).re
  have hΦ_re (x : UnitAddCircle) : (Φ x).re = (P x).re - c₀ := by
    have hsplit := finset_sum_split_sign s (fun n ↦ c n * fourier (T := 1) n x)
    have h0 : (∑ n ∈ s.filter (· = 0), c n * fourier (T := 1) n x).re = c₀ := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2]; simp
    have hneg : (∑ n ∈ s.filter (· < 0), conj (c n) * fourier (T := 1) (-n) x).re =
        (∑ n ∈ s.filter (· < 0), c n * fourier (T := 1) n x).re := by
      rw [Complex.re_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [fourier_neg, ← map_mul, Complex.conj_re]
    change (Φ x).re = (∑ n ∈ s, c n * fourier (T := 1) n x).re - c₀
    rw [hΦ_eq, Complex.add_re, hneg, hsplit, Complex.add_re, Complex.add_re, h0]; ring
  have hΦ_im (x : UnitAddCircle) : (Φ x).im = (HP x).re := by
    have hsplit :=
      finset_sum_split_sign s (fun n ↦ (hilbertTransformSymbol n * c n) * fourier (T := 1) n x)
    have h0 : ∑ n ∈ s.filter (· = 0),
        (hilbertTransformSymbol n * c n) * fourier (T := 1) n x = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2]; simp
    have hpos_eq : (∑ n ∈ s.filter (0 < ·), c n * fourier (T := 1) n x).im =
        (∑ n ∈ s.filter (0 < ·), (hilbertTransformSymbol n * c n) * fourier (T := 1) n x).re := by
      rw [Complex.im_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnpos : 0 < n := (Finset.mem_filter.mp hn).2
      rw [hilbertTransformSymbol_apply, ite_eq_left_iff.mpr fun h ↦ (h hnpos).elim, mul_assoc]; simp
    have hneg_eq : (∑ n ∈ s.filter (· < 0), conj (c n) * fourier (T := 1) (-n) x).im =
        (∑ n ∈ s.filter (· < 0), (hilbertTransformSymbol n * c n) * fourier (T := 1) n x).re := by
      rw [Complex.im_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnneg : n < 0 := (Finset.mem_filter.mp hn).2
      rw [hilbertTransformSymbol_apply, ite_eq_right_iff.mpr fun h ↦ (by omega),
        ite_eq_left_iff.mpr fun h ↦ (h hnneg).elim, fourier_neg, ← map_mul, Complex.conj_im,
        mul_assoc]; simp
    change (Φ x).im = (∑ n ∈ s, (hilbertTransformSymbol n * c n) * fourier (T := 1) n x).re
    rw [hΦ_eq, Complex.add_im, hpos_eq, hneg_eq, hsplit, h0, add_zero, Complex.add_re]
  have hΦ_cont : Continuous Φ := continuous_evalTrig L
  have hP_cont : Continuous P :=
    continuous_finsetSum _ fun n _ ↦ continuous_const.mul (fourier (T := 1) n).continuous
  have hint_pow : ∫ x : UnitAddCircle,
      (((Φ x).re : ℂ) + Complex.I * ((Φ x).im : ℂ)) ^ (2 * k) ∂haarAddCircle = 0 := by
    have hreim : ∀ x : UnitAddCircle, ((Φ x).re : ℂ) + Complex.I * ((Φ x).im : ℂ) = Φ x :=
      fun x ↦ by rw [mul_comm, Complex.re_add_im]
    simp_rw [hreim]
    exact integral_evalTrig_pow_eq_zero hL_pos (by omega)
  have hstep1 : lpNorm (fun x ↦ (HP x).re) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle ≤
      (4 : ℝ) ^ k * lpNorm (fun x ↦ (Φ x).re) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by
    rw [show (fun x ↦ (HP x).re) = fun x ↦ (Φ x).im from funext fun x ↦ (hΦ_im x).symm]
    exact lpNorm_im_le_four_pow_mul_re_of_integral_pow_eq_zero
      (Complex.continuous_re.comp hΦ_cont) (Complex.continuous_im.comp hΦ_cont) hk hint_pow
  have hc0_eq : c₀ = ∫ x : UnitAddCircle, (P x).re ∂haarAddCircle := by
    have hΦ_int0 : ∫ x : UnitAddCircle, (Φ x).re ∂haarAddCircle = 0 := by
      have hintΦ : Integrable Φ haarAddCircle :=
        hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simpa [Φ, integral_evalTrig_eq_zero hL_pos] using Complex.reCLM.integral_comp_comm hintΦ
    have hPre_int : Integrable (fun x : UnitAddCircle ↦ (P x).re) haarAddCircle :=
      (Complex.continuous_re.comp hP_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub := integral_sub hPre_int (integrable_const c₀)
    have hsub' : ∫ x : UnitAddCircle, ((P x).re - c₀) ∂haarAddCircle = 0 := by
      simpa [hΦ_re] using hΦ_int0
    rw [hsub', integral_const] at hsub
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hsub
    linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ((2 * k : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ 2 * k by omega)
  have hq0 : ((2 * k : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show 2 * k ≠ 0 by omega)
  have hP_mem : MemLp P ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle :=
    hP_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPre_mem : MemLp (fun x ↦ (P x).re) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle :=
    (Complex.continuous_re.comp hP_cont).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hPre_le : lpNorm (fun x ↦ (P x).re) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle ≤
      lpNorm P ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by
    simp only [lpNorm]
    exact ENNReal.toReal_mono hP_mem.eLpNorm_lt_top.ne
      (eLpNorm_mono hPre_mem.aestronglyMeasurable fun x ↦ by
        rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm (P x))
  have hc0_le : lpNorm (fun _ : UnitAddCircle ↦ c₀) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle ≤
      lpNorm P ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by
    rw [lpNorm_const hq0 (NeZero.ne _)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one,
      Real.norm_eq_abs]
    calc |c₀| = |∫ x : UnitAddCircle, (P x).re ∂haarAddCircle| := by rw [hc0_eq]
      _ ≤ ∫ x : UnitAddCircle, |(P x).re| ∂haarAddCircle := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x : UnitAddCircle ↦ (P x).re)
      _ ≤ ∫ x : UnitAddCircle, ‖P x‖ ∂haarAddCircle :=
          integral_mono
            ((Complex.continuous_re.comp hP_cont).abs.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (hP_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun x ↦ Complex.abs_re_le_norm (P x)
      _ = lpNorm P 1 haarAddCircle := by
          rw [lpNorm_eq_integral_norm_rpow_toReal one_ne_zero ENNReal.one_ne_top
            hP_cont.aestronglyMeasurable]; simp
      _ ≤ lpNorm P ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by
          simp only [lpNorm]
          exact ENNReal.toReal_mono hP_mem.eLpNorm_lt_top.ne
            (eLpNorm_le_eLpNorm_of_exponent_le hq1)
  have hΦre_le : lpNorm (fun x ↦ (Φ x).re) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle ≤
      2 * lpNorm P ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by
    rw [show (fun x ↦ (Φ x).re) = (fun x ↦ (P x).re) - (fun _ ↦ c₀) from funext hΦ_re]
    calc lpNorm ((fun x ↦ (P x).re) - (fun _ ↦ c₀)) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle
        ≤ lpNorm (fun x ↦ (P x).re) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle +
            lpNorm (fun _ : UnitAddCircle ↦ c₀) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle :=
          lpNorm_sub_le hPre_mem hq1
      _ ≤ lpNorm P ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle +
            lpNorm P ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := add_le_add hPre_le hc0_le
      _ = 2 * lpNorm P ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by ring
  calc lpNorm (fun x ↦ (HP x).re) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle
      ≤ (4 : ℝ) ^ k * lpNorm (fun x ↦ (Φ x).re) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := hstep1
    _ ≤ (4 : ℝ) ^ k * (2 * lpNorm P ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle) := by gcongr
    _ = 2 * (4 : ℝ) ^ k * lpNorm P ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by ring

/-- Even-integer $L^{2k}(\mathbb{T}, \mathbb{C})$ bound for the periodic Hilbert transform on
complex trigonometric polynomials ($k \ge 1$):
$\|\mathcal{H}_{\mathbb{C}} P\|_{L^{2k}} \le 4 \cdot 4^k \|P\|_{L^{2k}}$. -/
theorem eLpNorm_trigPoly_hilbert_le {k : ℕ} (hk : 1 ≤ k) (s : Finset ℤ) (c : ℤ → ℂ) :
    eLpNorm (fun x : UnitAddCircle ↦
        ∑ n ∈ s, (hilbertTransformSymbol n * c n) * fourier (T := 1) n x)
      ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle ≤
      (((4 * 4 ^ k : ℕ) : ℝ≥0) : ℝ≥0∞) *
        eLpNorm (fun x : UnitAddCircle ↦ ∑ n ∈ s, c n * fourier (T := 1) n x)
          ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by
  set P : UnitAddCircle → ℂ := fun x ↦ ∑ n ∈ s, c n * fourier (T := 1) n x
  set HP : UnitAddCircle → ℂ :=
    fun x ↦ ∑ n ∈ s, (hilbertTransformSymbol n * c n) * fourier (T := 1) n x
  have hq1 : (1 : ℝ≥0∞) ≤ ((2 * k : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ 2 * k by omega)
  have hP_cont : Continuous P :=
    continuous_finsetSum _ fun n _ ↦ continuous_const.mul (fourier (T := 1) n).continuous
  have hHP_cont : Continuous HP :=
    continuous_finsetSum _ fun n _ ↦ continuous_const.mul (fourier (T := 1) n).continuous
  have hP_mem : MemLp P ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle :=
    hP_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHP_mem : MemLp HP ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle :=
    hHP_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre := lpNorm_re_trigPoly_hilbert_le hk s c
  have him_aux := lpNorm_re_trigPoly_hilbert_le hk s (fun n ↦ -Complex.I * c n)
  have hP_rot : (fun x : UnitAddCircle ↦ ∑ n ∈ s, (-Complex.I * c n) * fourier (T := 1) n x) =
      (-Complex.I) • P := by
    ext x; simp only [P, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hHP_rot : (fun x : UnitAddCircle ↦ (∑ n ∈ s,
      (hilbertTransformSymbol n * (-Complex.I * c n)) * fourier (T := 1) n x).re) =
      fun x ↦ (HP x).im := by
    ext x
    have h1 : ∑ n ∈ s, (hilbertTransformSymbol n * (-Complex.I * c n)) * fourier (T := 1) n x =
        (-Complex.I) * HP x := by
      simp only [HP, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [h1]; simp
  rw [hP_rot, hHP_rot, lpNorm_const_smul] at him_aux
  simp only [coe_nnNorm, norm_neg, Complex.norm_I, one_mul] at him_aux
  have hsplit : lpNorm HP ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle ≤
      lpNorm (fun x ↦ (HP x).re) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle +
        lpNorm (fun x ↦ (HP x).im) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by
    have hre_cont : Continuous (fun x : UnitAddCircle ↦ ((HP x).re : ℂ)) :=
      Complex.continuous_ofReal.comp (Complex.continuous_re.comp hHP_cont)
    have him_cont : Continuous (fun x : UnitAddCircle ↦ ((HP x).im : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hHP_cont)).mul continuous_const
    have hre_mem : MemLp (fun x ↦ ((HP x).re : ℂ)) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle :=
      hre_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdecomp : HP = (fun x ↦ ((HP x).re : ℂ)) + fun x ↦ ((HP x).im : ℂ) * Complex.I := by
      ext x; exact (Complex.re_add_im (HP x)).symm
    have h1 : lpNorm (fun x ↦ ((HP x).re : ℂ)) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle =
        lpNorm (fun x ↦ (HP x).re) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by
      simp only [lpNorm]; congr 1
      exact eLpNorm_congr_norm_ae hre_cont.aestronglyMeasurable
        (Complex.continuous_re.comp hHP_cont).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simp)
    have h2 : lpNorm (fun x ↦ ((HP x).im : ℂ) * Complex.I) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle =
        lpNorm (fun x ↦ (HP x).im) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by
      simp only [lpNorm]; congr 1
      exact eLpNorm_congr_norm_ae him_cont.aestronglyMeasurable
        (Complex.continuous_im.comp hHP_cont).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simp)
    calc lpNorm HP ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle
        = lpNorm ((fun x ↦ ((HP x).re : ℂ)) + fun x ↦ ((HP x).im : ℂ) * Complex.I)
            ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle :=
          congrArg (fun f ↦ lpNorm f ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle) hdecomp
      _ ≤ lpNorm (fun x ↦ ((HP x).re : ℂ)) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle +
            lpNorm (fun x ↦ ((HP x).im : ℂ) * Complex.I) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle :=
          lpNorm_add_le hre_mem hq1
      _ = lpNorm (fun x ↦ (HP x).re) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle +
            lpNorm (fun x ↦ (HP x).im) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by rw [h1, h2]
  have hreal : lpNorm HP ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle ≤
      (4 * (4 : ℝ) ^ k) * lpNorm P ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by linarith
  rw [← ENNReal.ofReal_toReal hHP_mem.eLpNorm_lt_top.ne,
    ← ENNReal.ofReal_toReal hP_mem.eLpNorm_lt_top.ne,
    show (((4 * 4 ^ k : ℕ) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (4 * (4 : ℝ) ^ k) by
      rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

end FractionalPrimitiveEquations

end PeriodicHilbertEvenLp
