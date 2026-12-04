module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceCompanionLaw

/-!
# All-Four-Block Local Law for Linearized Sample Covariance Resolvents

Under standard Lean axioms, extension of the strong local Marchenko--Pastur law
(`CovarianceLocalLaw.lean`) to all
four blocks of the `(p + n) × (p + n)` linearized resolvent `linearizedResolvent X w`:

* `(Sum.inl i, Sum.inl j)`: `sampleCovResolvent X w i j ≈ δ_{ij} m(w)` (from `CovarianceLocalLaw`).
* `(Sum.inr μ, Sum.inr ν)`: `w * companionResolvent X w μ ν ≈ δ_{μν} w m_c(w)` (from
  `CovarianceCompanionLaw`).
* `(Sum.inl i, Sum.inr μ)` and `(Sum.inr μ, Sum.inl i)`: `O(n^ε Ψ(w))`, proved via the column-`μ`
  Schur identities (`linearizedResolvent_apply_inr_of_ne`, `linearizedResolvent_inr_apply_of_ne`),
  the `p × (n - 1)` column-deleted local law, the Ward identity, and `HighMomentDeviation`.

## Main Declarations

* `ProbabilityTheory.product_entry_linearizedResolvent_local_law`: all-4-block local law on product
  entry measures `Measure.pi (entryRowMeasure ν)` with threshold `N₀` depending only on
  `(γMin, γMax, μ, τ, ε, D)` (uniform across matrix interpolations).
* `ProbabilityTheory.sampleCovariance_linearizedResolvent_local_law`: all-4-block local law for any
  `IsSampleCovarianceDataEnsemble` with aspect ratio in `[γMin, γMax]`.
-/

public section
noncomputable section

open Complex Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

section AllBlockLocalLaw

/-- Product-measure Tonelli bound: if `B ⊆ Set.univ ×ˢ S` is measurable and every `Y ∈ S` has
section measure `Q {v | (v, Y) ∈ B} ≤ b`, then `(Q.prod P').real B ≤ b`. -/
private lemma prod_real_le_of_section_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {Q : Measure α} {P' : Measure β} [IsProbabilityMeasure Q] [IsProbabilityMeasure P']
    {S : Set β} {B : Set (α × β)} (hB : MeasurableSet B) {b : ℝ} (hb : 0 ≤ b)
    (hsec : ∀ Y, Y ∈ S → Q.real ((Prod.mk · Y) ⁻¹' B) ≤ b)
    (hsub : ∀ v Y, (v, Y) ∈ B → Y ∈ S) :
    (Q.prod P').real B ≤ b := by
  have hsec_e (Y : β) : Q ((Prod.mk · Y) ⁻¹' B) ≤ ENNReal.ofReal b := by
    by_cases hY : Y ∈ S
    · rw [← ENNReal.ofReal_toReal (measure_ne_top Q _)]
      exact ENNReal.ofReal_le_ofReal (hsec Y hY)
    · have hempty : (Prod.mk · Y) ⁻¹' B = ∅ := by
        ext v; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro h; exact hY (hsub v Y h)
      rw [hempty, measure_empty]; exact zero_le
  have hle_e : (Q.prod P') B ≤ ENNReal.ofReal b := by
    rw [Measure.prod_apply_symm hB]
    calc ∫⁻ Y, Q ((Prod.mk · Y) ⁻¹' B) ∂P'
        ≤ ∫⁻ _, ENNReal.ofReal b ∂P' := lintegral_mono hsec_e
      _ = ENNReal.ofReal b * P' Set.univ := lintegral_const _
      _ = ENNReal.ofReal b := by rw [measure_univ, mul_one]
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e).trans_eq (ENNReal.toReal_ofReal hb)

private lemma prod_prod_of_isProb {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Q : Measure α) (P' : Measure β) [IsProbabilityMeasure P'] (s : Set α) (t : Set β) :
    (Q.prod P') (s ×ˢ t) = Q s * P' t :=
  Measure.prod_prod s t

/-- Column-sum Ward identity for `sampleCovResolvent`:
`∑ j, ‖G (inl j) (inl i)‖² = (G (inl i) (inl i)).im / w.im`. -/
private lemma sum_norm_linearizedResolvent_inl_inl_col_sq {p n : ℕ} (Z : Matrix (Fin p) (Fin n) ℂ)
    {w : ℂ} (hw : w.im ≠ 0) (i : Fin p) :
    ∑ j : Fin p, ‖linearizedResolvent Z w (Sum.inl j) (Sum.inl i)‖ ^ 2 =
      (linearizedResolvent Z w (Sum.inl i) (Sum.inl i)).im / w.im := by
  rw [← sum_norm_linearizedResolvent_inl_inl_sq Z hw i]
  set R := sampleCovResolvent Z w
  have hH : (Z * Zᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hcomm : Rᴴ * R = R * Rᴴ := by
    have hA : (Z * Zᴴ - w • (1 : Matrix (Fin p) (Fin p) ℂ)) * (Z * Zᴴ - star w • 1) =
        (Z * Zᴴ - star w • 1) * (Z * Zᴴ - w • 1) := by
      ext a b
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hR_conj : Rᴴ = (Z * Zᴴ - star w • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹ := by
      dsimp only [R]; rw [sampleCovResolvent_def, Matrix.conjTranspose_nonsing_inv,
        Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    have hdet1 : IsUnit (Z * Zᴴ - w • (1 : Matrix (Fin p) (Fin p) ℂ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (hH.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hw))
    have hdet2 : IsUnit (Z * Zᴴ - star w • (1 : Matrix (Fin p) (Fin p) ℂ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (hH.isUnit_sub_smul_one_of_im_ne_zero (by simp [hw]))
    have hR1 : R * (Z * Zᴴ - w • 1) = 1 := by
      dsimp only [R]; rw [sampleCovResolvent_def]; exact Matrix.nonsing_inv_mul _ hdet1
    have h1R : (Z * Zᴴ - w • 1) * R = 1 := by
      dsimp only [R]; rw [sampleCovResolvent_def]; exact Matrix.mul_nonsing_inv _ hdet1
    have hR2 : Rᴴ * (Z * Zᴴ - star w • 1) = 1 := by
      rw [hR_conj]; exact Matrix.nonsing_inv_mul _ hdet2
    have h2R : (Z * Zᴴ - star w • 1) * Rᴴ = 1 := by
      rw [hR_conj]; exact Matrix.mul_nonsing_inv _ hdet2
    have hBR : (Z * Zᴴ - star w • (1 : Matrix (Fin p) (Fin p) ℂ)) * R =
        R * (Z * Zᴴ - star w • 1) := by
      calc (Z * Zᴴ - star w • 1) * R
          = (R * (Z * Zᴴ - w • 1)) * ((Z * Zᴴ - star w • 1) * R) := by rw [hR1, Matrix.one_mul]
        _ = R * ((Z * Zᴴ - w • 1) * (Z * Zᴴ - star w • 1)) * R := by simp only [Matrix.mul_assoc]
        _ = R * ((Z * Zᴴ - star w • 1) * (Z * Zᴴ - w • 1)) * R := by rw [hA]
        _ = R * (Z * Zᴴ - star w • 1) * ((Z * Zᴴ - w • 1) * R) := by simp only [Matrix.mul_assoc]
        _ = R * (Z * Zᴴ - star w • 1) := by rw [h1R, Matrix.mul_one]
    calc Rᴴ * R = (Rᴴ * R) * ((Z * Zᴴ - star w • 1) * Rᴴ) := by rw [h2R, Matrix.mul_one]
      _ = Rᴴ * (R * (Z * Zᴴ - star w • 1)) * Rᴴ := by simp only [Matrix.mul_assoc]
      _ = Rᴴ * ((Z * Zᴴ - star w • 1) * R) * Rᴴ := by rw [hBR]
      _ = (Rᴴ * (Z * Zᴴ - star w • 1)) * (R * Rᴴ) := by simp only [Matrix.mul_assoc]
      _ = R * Rᴴ := by rw [hR2, Matrix.one_mul]
  have hdiag := congrFun (congrFun hcomm i) i
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow]
  have hL : (Rᴴ * R) i i =
      ∑ j : Fin p, ((‖linearizedResolvent Z w (Sum.inl j) (Sum.inl i)‖ : ℂ) ^ 2) := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [R]; rw [linearizedResolvent_inl_inl _ hw, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_mul']
  have hR' : (R * Rᴴ) i i =
      ∑ j : Fin p, ((‖linearizedResolvent Z w (Sum.inl i) (Sum.inl j)‖ : ℂ) ^ 2) := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [R]; rw [linearizedResolvent_inl_inl _ hw, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.mul_conj']
  rw [← hL, ← hR', hdiag]

/-- Continuity of `zeroCol`-restricted linearized resolvent entries as a function of
`(v, Y)` under `insertCol hn μ₁ c 0 Y`. -/
private lemma continuous_zeroCol_insertCol_entry {p n : ℕ} (hn : 2 ≤ n) (μ₁ : Fin n) (c : ℝ)
    {w : ℂ} (hw : w.im ≠ 0) (a b : Fin p) :
    Continuous (fun q' : (Fin p → ℂ) × (Fin p → Fin (n - 1) → ℂ) ↦
      linearizedResolvent (zeroCol (Matrix.of (insertCol hn μ₁ c 0 q'.2)) μ₁) w
        (Sum.inl a) (Sum.inl b)) := by
  have hψ_cont : Continuous (fun q' : (Fin p → ℂ) × (Fin p → Fin (n - 1) → ℂ) ↦
      insertCol hn μ₁ c 0 q'.2) :=
    continuous_pi fun i ↦ continuous_pi fun μ' ↦ by
      simp_rw [insertCol_def]
      cases (colInsertEquiv hn μ₁).symm μ' with
      | inl u => simp only [Sum.elim_inl]; exact continuous_const
      | inr k =>
        simp only [Sum.elim_inr]
        exact continuous_const.mul
          ((continuous_apply k).comp ((continuous_apply i).comp continuous_snd))
  have hzero_cont : Continuous (fun q' : (Fin p → ℂ) × (Fin p → Fin (n - 1) → ℂ) ↦
      fun i μ' ↦ if μ' = μ₁ then (0 : ℂ) else insertCol hn μ₁ c 0 q'.2 i μ') :=
    continuous_pi fun i ↦ continuous_pi fun μ' ↦ by
      by_cases hμ' : μ' = μ₁
      · simp only [hμ', ↓reduceIte]; exact continuous_const
      · simp only [hμ', ↓reduceIte]
        exact (continuous_apply μ').comp ((continuous_apply i).comp hψ_cont)
  have hrew : (fun q' : (Fin p → ℂ) × (Fin p → Fin (n - 1) → ℂ) ↦
      linearizedResolvent (zeroCol (Matrix.of (insertCol hn μ₁ c 0 q'.2)) μ₁) w
        (Sum.inl a) (Sum.inl b)) =
      (fun Z : Fin p → Fin n → ℂ ↦
        linearizedResolvent (zeroRows (Matrix.of Z) ∅) w (Sum.inl a) (Sum.inl b)) ∘
      (fun q' i μ' ↦ if μ' = μ₁ then 0 else insertCol hn μ₁ c 0 q'.2 i μ') := by
    ext q'; simp only [Function.comp_apply, zeroRows_empty]
    congr 2; ext i μ'; simp
  rw [hrew]
  exact (continuous_linearizedResolvent_entry hw ∅ (Sum.inl a) (Sum.inl b)).comp hzero_cont

/-- Tail bound for a centered linear form `∑ j, a j * v j` under product entry measure `Q`,
from a variance bound `n⁻¹ ∑ j, ‖a j‖² ≤ V`. -/
private lemma measureReal_linearForm_gt_of_var_le {p n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    {ν : Fin p → Measure ℂ} [∀ j, IsProbabilityMeasure (ν j)]
    (hmean : ∀ j, ∫ z, z ∂(ν j) = 0)
    {M : ℝ} (hM : 1 ≤ M)
    (hmom : ∀ j, ∀ r : ℕ, 1 ≤ r → r ≤ 2 * q →
      Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν j) ∧
      ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν j) ≤ M)
    {a : Fin p → ℂ} {V t : ℝ} (ht : 0 < t)
    (hvar : (n : ℝ)⁻¹ * ∑ j : Fin p, ‖a j‖ ^ 2 ≤ V) :
    (Measure.pi ν).real {v : Fin p → ℂ | t < ‖∑ j : Fin p, a j * v j‖} ≤
      ((q : ℝ) ^ (2 * q) * M ^ q) * V ^ q / t ^ (2 * q) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrtC_ne : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  let ξ : Fin p → (Fin p → ℂ) → ℂ := fun j v ↦ ((Real.sqrt n : ℝ) : ℂ) * v j
  let a' : Fin p → ℂ := fun j ↦ (((Real.sqrt n : ℝ)⁻¹ : ℝ) : ℂ) * a j
  have hsum_eq (v : Fin p → ℂ) : ∑ j : Fin p, a' j * ξ j v = ∑ j : Fin p, a j * v j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a', ξ]
    rw [Complex.ofReal_inv]
    calc (((Real.sqrt n : ℝ) : ℂ)⁻¹ * a j) * (((Real.sqrt n : ℝ) : ℂ) * v j)
        = ((((Real.sqrt n : ℝ) : ℂ)⁻¹ * ((Real.sqrt n : ℝ) : ℂ)) * a j) * v j := by ring
      _ = a j * v j := by rw [inv_mul_cancel₀ hsqrtC_ne, one_mul]
  have hind : iIndepFun ξ (Measure.pi ν) :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ z ↦ ((Real.sqrt n : ℝ) : ℂ) * z) fun _ ↦ by fun_prop
  have hmp (j : Fin p) : MeasurePreserving (fun v : Fin p → ℂ ↦ v j) (Measure.pi ν) (ν j) :=
    MeasureTheory.measurePreserving_eval ν j
  have hmem (j : Fin p) : MemLp (ξ j) ((2 * q : ℕ) : ℝ≥0∞) (Measure.pi ν) := by
    have haesm : AEStronglyMeasurable (ξ j) (Measure.pi ν) :=
      (continuous_const.mul (continuous_apply j)).aestronglyMeasurable
    have h2q_ne : ((2 * q : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hiff := integrable_norm_rpow_iff haesm h2q_ne (ENNReal.natCast_ne_top (2 * q))
    rw [ENNReal.toReal_natCast] at hiff
    have hint_z := (hmom j (2 * q) (by omega) le_rfl).1
    have hint_v : Integrable (fun v : Fin p → ℂ ↦ ‖ξ j v‖ ^ (2 * q)) (Measure.pi ν) :=
      memLp_one_iff_integrable.mp
        ((memLp_one_iff_integrable.mpr hint_z).comp_measurePreserving (hmp j))
    exact hiff.mp (by simpa only [← Nat.cast_mul, Real.rpow_natCast] using hint_v)
  have hmean_ξ (j : Fin p) : ∫ v, ξ j v ∂Measure.pi ν = 0 := by
    have hcont : Continuous (fun z : ℂ ↦ ((Real.sqrt n : ℝ) : ℂ) * z) := by fun_prop
    have hcomp : ∫ v, ξ j v ∂Measure.pi ν = ∫ z, ((Real.sqrt n : ℝ) : ℂ) * z ∂(ν j) := by
      rw [← (hmp j).map_eq,
        integral_map (measurable_pi_apply j).aemeasurable hcont.aestronglyMeasurable]
    rw [hcomp, integral_const_mul, hmean j, mul_zero]
  have hmom_ξ (j : Fin p) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * q) :
      ∫ v, ‖ξ j v‖ ^ r ∂Measure.pi ν ≤ M := by
    have hcont : Continuous (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) := by fun_prop
    have hcomp : ∫ v, ‖ξ j v‖ ^ r ∂Measure.pi ν =
        ∫ z, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν j) := by
      rw [← (hmp j).map_eq,
        integral_map (measurable_pi_apply j).aemeasurable hcont.aestronglyMeasurable]
    rw [hcomp]; exact (hmom j r hr1 hr2).2
  have h1 := bbp_int_sumMul_pow2m_le hq hM hind hmem hmean_ξ hmom_ξ a'
  have ha'_sq : ∑ j : Fin p, ‖a' j‖ ^ 2 = (n : ℝ)⁻¹ * ∑ j : Fin p, ‖a j‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
      mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
  have hint_sum : Integrable (fun v : Fin p → ℂ ↦ ‖∑ j : Fin p, a j * v j‖ ^ (2 * q))
      (Measure.pi ν) := by
    have hmem_s : MemLp (fun v : Fin p → ℂ ↦ ∑ j : Fin p, a' j * ξ j v)
        ((2 * q : ℕ) : ℝ≥0∞) (Measure.pi ν) :=
      memLp_finsetSum Finset.univ fun j _ ↦ (hmem j).const_mul (a' j)
    have h2 := hmem_s.integrable_norm_pow'
    simpa only [hsum_eq] using h2
  have hint_le : ∫ v : Fin p → ℂ, ‖∑ j : Fin p, a j * v j‖ ^ (2 * q) ∂Measure.pi ν ≤
      ((q : ℝ) ^ (2 * q) * M ^ q) * V ^ q := by
    simp_rw [← hsum_eq]
    refine h1.trans ?_
    rw [ha'_sq]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hvar q) (by positivity)
  have hmk := measureReal_ge_le_of_integral_norm_pow_le hint_sum ht
  refine (measureReal_mono (fun v hv ↦ Set.mem_ofPred.mpr (Set.mem_ofPred.mp hv).le)
    (measure_ne_top _ _)).trans ?_
  exact hmk.trans (div_le_div_of_nonneg_right hint_le (pow_pos ht _).le)

/-- High-probability local law for the off-diagonal `(Sum.inl i, Sum.inr μ)` and
`(Sum.inr μ, Sum.inl i)` linear forms on product entry measures. -/
private lemma product_entry_linearizedResolvent_offBlock_law {γMin γMax τ ε D : ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (n p : ℕ), N₀ ≤ n → 1 ≤ p →
      γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
      ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
      let P := Measure.pi (entryRowMeasure ν)
      let γ : ℝ := (p : ℝ) / n
      let Ψ := mpControl 1 γ n w
      P.real {X : Fin p → Fin n → ℂ |
        ∀ (i : Fin p) (μ₁ : Fin n),
          ‖∑ j : Fin p, linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl i) (Sum.inl j) *
            X j μ₁‖ ≤ (n : ℝ) ^ ε * Ψ ∧
          ‖∑ j : Fin p, star (X j μ₁) *
            linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl j) (Sum.inl i)‖ ≤
            (n : ℝ) ^ ε * Ψ}ᶜ ≤ (n : ℝ) ^ (-D) := by
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  set τ' : ℝ := τ / 2
  have hτ' : τ' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp only [τ']; linarith [hτ.1], by dsimp only [τ']; linarith [hτ.2]⟩
  obtain ⟨N_law, _, hlaw⟩ := product_entry_local_marchenko_pastur_law
    (γMin := γMin) (γMax := 2 * γMax) (τ := τ') (ε := ε / 4) (D := D + 4)
    hγMin (by linarith) hτ' (by linarith) (by linarith) μ
  obtain ⟨C_pert, N_pert, _, _, hpert⟩ :=
    norm_colDrop_mpStieltjesScaled_sub_le hγMin hγ_le hτ
  set q : ℕ := Nat.ceil ((D + 4) / ε) + 1
  have hq : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le _)
  set c_m := mpMinStieltjes γMax τ
  have hc_m : 0 < c_m := mpMinStieltjes_pos hγMax hτ.1
  set C_v : ℝ := 1 + C_pert / c_m + 2 * (Real.sqrt (1 + C_pert / c_m) + 1)
  set M_q : ℝ := 1 + ∑ r ∈ Finset.Icc 1 (2 * q), max 0 (μ r)
  have hM_q : 1 ≤ M_q := by
    dsimp only [M_q]
    linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.Icc 1 (2 * q)) ↦ le_max_left (0 : ℝ) (μ r)]
  set C_mom : ℝ := (q : ℝ) ^ (2 * q) * M_q ^ q * C_v ^ q
  obtain ⟨N_s, _, hNs⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := (2 : ℝ) ^ (D + 4)) (α := 1) one_pos
  obtain ⟨N_m, _, hNm⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 2 * γMax * C_mom + 2) (α := 1) one_pos
  obtain ⟨N_dom, _, hNdom⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := (2 : ℝ)) (α := τ / 2) (by linarith [hτ.1])
  set N₀ : ℕ := max (max (max (N_law + 2) N_pert) (max N_s N_m)) N_dom
  refine ⟨N₀, le_trans (by omega : 2 ≤ N_law + 2)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun n p hn hp hγ_lo hγ_hi ν _ hmean hvar hmom w hw ↦ ?_⟩
  intro P γ Ψ
  have hw_unp := (mpSpectralDomain_def n τ w).mp hw
  have hn2 : 2 ≤ n := le_trans (by omega : 2 ≤ N_law + 2)
    (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hn)
  have hnm1_ge : N_law ≤ n - 1 := by
    have : N_law + 2 ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
    omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnm1_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hnm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n); simpa using this
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hγ_pos : 0 < γ := hγMin.trans_le hγ_lo
  have hΨ_pos : 0 < Ψ := by
    dsimp only [Ψ]; rw [mpControl_def]
    exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (inv_pos.mpr (mul_pos hn_pos hw_unp.1))
  set s : ℝ := (n : ℝ) / (n - 1 : ℕ)
  set c : ℝ := Real.sqrt s
  have hs_pos : 0 < s := div_pos hn_pos hnm1_pos
  have hs_ge1 : 1 ≤ s := by dsimp only [s]; rw [one_le_div hnm1_pos, hnm1_cast]; linarith
  have hs_le2 : s ≤ 2 := by
    dsimp only [s]; rw [div_le_iff₀ hnm1_pos, hnm1_cast]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hs_pos
  have hcol_bound (μ₁ : Fin n) :
      P.real {X : Fin p → Fin n → ℂ |
        ∀ i : Fin p,
          ‖∑ j : Fin p, linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl i) (Sum.inl j) *
            X j μ₁‖ ≤ (n : ℝ) ^ ε * Ψ ∧
          ‖∑ j : Fin p, star (X j μ₁) *
            linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl j) (Sum.inl i)‖ ≤
            (n : ℝ) ^ ε * Ψ}ᶜ ≤
        (2 * (p : ℝ) * C_mom + 2) * (n : ℝ) ^ (-(D + 3)) := by
    let f : ℂ → ℂ := fun z ↦ (c : ℂ) * z
    have hf : Measurable f := (continuous_const.mul continuous_id).measurable
    let ν' : Fin p → Fin (n - 1) → Measure ℂ :=
      fun i k ↦ (ν i (colInsertEquiv hn2 μ₁ (Sum.inr k))).map f
    let Q := Measure.pi (fun i : Fin p ↦ ν i μ₁)
    let P' := Measure.pi (entryRowMeasure ν')
    have hprob' (i : Fin p) (k : Fin (n - 1)) : IsProbabilityMeasure (ν' i k) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    have hP'_prob : IsProbabilityMeasure P' :=
      @isProbabilityMeasure_pi_entryRowMeasure p (n - 1) ν' hprob'
    have hmean' (i : Fin p) (k : Fin (n - 1)) : ∫ z, z ∂(ν' i k) = 0 := by
      dsimp only [ν']
      change ∫ z, id z ∂((ν i (colInsertEquiv hn2 μ₁ (Sum.inr k))).map f) = 0
      rw [integral_map hf.aemeasurable aestronglyMeasurable_id]
      change ∫ z, (c : ℂ) * z ∂(ν i (colInsertEquiv hn2 μ₁ (Sum.inr k))) = 0
      rw [integral_const_mul, hmean, mul_zero]
    have hvar' (i : Fin p) (k : Fin (n - 1)) : ∫ z, ‖z‖ ^ 2 ∂(ν' i k) = ((n - 1 : ℕ) : ℝ)⁻¹ := by
      dsimp only [ν']
      have hc2 : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) := continuous_norm.pow 2
      rw [integral_map hf.aemeasurable hc2.aestronglyMeasurable]
      have heq : (fun z : ℂ ↦ ‖f z‖ ^ 2) = fun z ↦ s * ‖z‖ ^ 2 := by
        ext z; dsimp only [f]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow,
          Real.sq_sqrt hs_pos.le]
      rw [heq, integral_const_mul, hvar]
      dsimp only [s]; field_simp [hn_pos.ne', hnm1_pos.ne']
    have hmom' (i : Fin p) (k : Fin (n - 1)) (r : ℕ) (hr : 1 ≤ r) :
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt (n - 1 : ℕ) : ℝ) : ℂ) * z‖ ^ r) (ν' i k) ∧
        ∫ z : ℂ, ‖((Real.sqrt (n - 1 : ℕ) : ℝ) : ℂ) * z‖ ^ r ∂(ν' i k) ≤ μ r := by
      have hcont : Continuous (fun z : ℂ ↦ ‖((Real.sqrt (n - 1 : ℕ) : ℝ) : ℂ) * z‖ ^ r) :=
        ((continuous_const.mul continuous_id).norm).pow r
      have hcomp : (fun z : ℂ ↦ ‖((Real.sqrt (n - 1 : ℕ) : ℝ) : ℂ) * f z‖ ^ r) =
          fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r := by
        ext z; dsimp only [f]
        rw [← mul_assoc, ← Complex.ofReal_mul, norm_mul, norm_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hc_pos.le),
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        congr 2; dsimp only [c, s]
        rw [Real.sqrt_div hn_pos.le, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hnm1_pos).ne']
      have horig := hmom i (colInsertEquiv hn2 μ₁ (Sum.inr k)) r hr
      refine ⟨(integrable_map_measure hcont.aestronglyMeasurable hf.aemeasurable).mpr
        (by simpa only [Function.comp_def, hcomp] using horig.1), ?_⟩
      dsimp only [ν']
      rw [integral_map hf.aemeasurable hcont.aestronglyMeasurable]
      simpa only [hcomp] using horig.2
    have hγ'_lo : γMin ≤ (p : ℝ) / (n - 1 : ℕ) :=
      hγ_lo.trans (div_le_div_of_nonneg_left hp_pos.le hnm1_pos (by linarith))
    have hγ'_hi : (p : ℝ) / (n - 1 : ℕ) ≤ 2 * γMax := by
      have heq : (p : ℝ) / (n - 1 : ℕ) = s * γ := by
        dsimp only [s, γ]; field_simp [hn_pos.ne', hnm1_pos.ne']
      rw [heq]; nlinarith
    have hw' : (s : ℂ) * w ∈ mpSpectralDomain (n - 1) τ' := by
      rw [mpSpectralDomain_def]
      have him : ((s : ℂ) * w).im = s * w.im := Complex.im_ofReal_mul s w
      have hnm : ‖(s : ℂ) * w‖ = s * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      refine ⟨by rw [him]; exact mul_pos hs_pos hw_unp.1, ?_, ?_, ?_, ?_⟩
      · rw [hnm]; calc τ' ≤ τ := by dsimp only [τ']; linarith [hτ.1]
          _ ≤ 1 * ‖w‖ := by rw [one_mul]; exact hw_unp.2.1
          _ ≤ s * ‖w‖ := mul_le_mul_of_nonneg_right hs_ge1 (norm_nonneg w)
      · rw [hnm]
        have hinv : 2 * τ⁻¹ = τ'⁻¹ := by dsimp only [τ']; field_simp [hτ.1.ne']
        rw [← hinv]; exact mul_le_mul hs_le2 hw_unp.2.2.1 (norm_nonneg w) (by norm_num)
      · rw [him]
        have hnd := hNdom n (le_trans (le_max_right _ _) hn)
        have hle_n : ((n - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) + τ') ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) + τ') := by
          have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
            rw [hnm1_cast]
            have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn2
            linarith
          calc ((n - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) + τ')
              ≤ ((n : ℝ) / 2) ^ (-(1 : ℝ) + τ') :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith [hτ'.2])
            _ = (n : ℝ) ^ (-(1 : ℝ) + τ') / (2 : ℝ) ^ (-(1 : ℝ) + τ') :=
                Real.div_rpow hn_pos.le (by norm_num) _
            _ ≤ (n : ℝ) ^ (-(1 : ℝ) + τ') / (2 : ℝ) ^ (-(1 : ℝ)) :=
                div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _) (by positivity)
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hτ'.1]))
            _ = 2 * (n : ℝ) ^ (-(1 : ℝ) + τ') := by rw [Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
        calc ((n - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) + τ') ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) + τ') := hle_n
          _ = (2 * (n : ℝ) ^ (-(τ / 2))) * (n : ℝ) ^ (-(1 : ℝ) + τ) := by
              rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; dsimp only [τ']; ring
          _ ≤ 1 * (n : ℝ) ^ (-(1 : ℝ) + τ) :=
              mul_le_mul_of_nonneg_right hnd (Real.rpow_nonneg hn_pos.le _)
          _ ≤ s * w.im :=
              mul_le_mul hs_ge1 hw_unp.2.2.2.1 (Real.rpow_nonneg hn_pos.le _) hs_pos.le
      · rw [him]
        have hinv : 2 * τ⁻¹ = τ'⁻¹ := by dsimp only [τ']; field_simp [hτ.1.ne']
        rw [← hinv]; exact mul_le_mul hs_le2 hw_unp.2.2.2.2 hw_unp.1.le (by norm_num)
    have hw'_unp := (mpSpectralDomain_def (n - 1) τ' ((s : ℂ) * w)).mp hw'
    have hlaw' := @hlaw (n - 1) p hnm1_ge hp hγ'_lo hγ'_hi ν' hprob' hmean' hvar' hmom'
      ((s : ℂ) * w) hw'
    let S_Y : Set (Fin p → Fin (n - 1) → ℂ) := {Y |
      (∀ i j : Fin p,
        ‖sampleCovResolvent (Matrix.of Y) ((s : ℂ) * w) i j -
          (if i = j then mpStieltjesScaled 1 ((p : ℝ) / (n - 1 : ℕ)) ((s : ℂ) * w) else 0)‖ ≤
          ((n - 1 : ℕ) : ℝ) ^ (ε / 4) * mpControl 1 ((p : ℝ) / (n - 1 : ℕ)) (n - 1) ((s : ℂ) * w)) ∧
      ‖((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) ((s : ℂ) * w)).trace -
        mpStieltjesScaled 1 ((p : ℝ) / (n - 1 : ℕ)) ((s : ℂ) * w)‖ ≤
          ((n - 1 : ℕ) : ℝ) ^ (ε / 4) / (((n - 1 : ℕ) : ℝ) * ((s : ℂ) * w).im) ∧
      ‖(((n - 1 : ℕ) : ℂ)⁻¹) * (companionResolvent (Matrix.of Y) ((s : ℂ) * w)).trace -
        mpCompanionStieltjesScaled 1 ((p : ℝ) / (n - 1 : ℕ)) ((s : ℂ) * w)‖ ≤
          ((n - 1 : ℕ) : ℝ) ^ (ε / 4) / (((n - 1 : ℕ) : ℝ) * ((s : ℂ) * w).im) ∧
      (((n - 1 : ℕ) : ℝ) ^ (ε / 4 / 2) * mpControl 1 ((p : ℝ) / (n - 1 : ℕ)) (n - 1) ((s : ℂ) * w) ≤
          ‖mpStabilityDenom 1 ((p : ℝ) / (n - 1 : ℕ)) ((s : ℂ) * w)‖ →
        ‖((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) ((s : ℂ) * w)).trace -
          mpStieltjesScaled 1 ((p : ℝ) / (n - 1 : ℕ)) ((s : ℂ) * w)‖ ≤
          ((n - 1 : ℕ) : ℝ) ^ (ε / 4) *
            mpControl 1 ((p : ℝ) / (n - 1 : ℕ)) (n - 1) ((s : ℂ) * w) ^ 2 /
            ‖mpStabilityDenom 1 ((p : ℝ) / (n - 1 : ℕ)) ((s : ℂ) * w)‖)}
    have hSY_meas : MeasurableSet S_Y :=
      measurableSet_localLaw_event hp (by omega : 1 ≤ n - 1) hw'_unp.1.ne' (ε / 4)
    have hP'_bad : P'.real S_Yᶜ ≤ 2 * (n : ℝ) ^ (-(D + 3)) := by
      have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [hnm1_cast]
        have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      have hns := hNs n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) hn))
      have hstep : ((n - 1 : ℕ) : ℝ) ^ (-(D + 4)) ≤ (n : ℝ) ^ (-(D + 3)) := by
        calc ((n - 1 : ℕ) : ℝ) ^ (-(D + 4))
            ≤ ((n : ℝ) / 2) ^ (-(D + 4)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
          _ = (2 : ℝ) ^ (D + 4) * (n : ℝ) ^ (-(D + 4)) := by
              rw [Real.div_rpow hn_pos.le (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
          _ = ((2 : ℝ) ^ (D + 4) * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ (-(D + 3)) := by
              rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
          _ ≤ 1 * (n : ℝ) ^ (-(D + 3)) :=
              mul_le_mul_of_nonneg_right hns (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ (-(D + 3)) := one_mul _
      calc P'.real S_Yᶜ ≤ (n : ℝ) ^ (-(D + 3)) := hlaw'.trans hstep
        _ ≤ 2 * (n : ℝ) ^ (-(D + 3)) := by linarith [Real.rpow_nonneg hn_pos.le (-(D + 3))]
    have hward_good (Y : Fin p → Fin (n - 1) → ℂ) (hY : Y ∈ S_Y) (i : Fin p) :
        let G0 := linearizedResolvent (zeroCol (Matrix.of (insertCol hn2 μ₁ c 0 Y)) μ₁) w
        (n : ℝ)⁻¹ * ∑ j : Fin p, ‖G0 (Sum.inl i) (Sum.inl j)‖ ^ 2 ≤
          C_v * (n : ℝ) ^ (ε / 4) * Ψ ^ 2 ∧
        (n : ℝ)⁻¹ * ∑ j : Fin p, ‖G0 (Sum.inl j) (Sum.inl i)‖ ^ 2 ≤
          C_v * (n : ℝ) ^ (ε / 4) * Ψ ^ 2 := by
      intro G0
      have hdom := mpDomainBounds hγMin hγ_lo hγ_hi hτ (by omega : 1 ≤ n) hw_unp.1 hw_unp.2.1
        (hw_unp.2.2.1.trans (inv_le_mpMaxNorm_self hτ.1))
      have hΨ_lb_n : c_m / Real.sqrt n ≤ Ψ := hdom.2.2.2.2.2.1
      have hΨ_lb_inv : ((n : ℝ) * w.im)⁻¹ ≤ Ψ := hdom.2.2.2.2.2.2.1
      have hΨ_sq_im : (mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im) ≤ Ψ ^ 2 := by
        have h1 : Real.sqrt ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) ≤ Ψ := by
          dsimp only [Ψ]; rw [mpControl_def]; linarith [inv_nonneg.mpr (mul_pos hn_pos hw_unp.1).le]
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (div_nonneg (im_mpStieltjesScaled_pos zero_lt_one hw_unp.1).le
          (mul_pos hn_pos hw_unp.1).le)] at hsq
      have hpert_n := hpert n p (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))) hp hγ_lo hγ_hi hw
      have hG0_eq : sampleCovResolvent (zeroCol (Matrix.of (insertCol hn2 μ₁ c 0 Y)) μ₁) w =
          (s : ℂ) • sampleCovResolvent (Matrix.of Y) ((s : ℂ) * w) :=
        sampleCovResolvent_zeroCol_insertCol hn2 μ₁ 0 Y hw_unp.1.ne'
      have hnm1_im : ((n - 1 : ℕ) : ℝ) * ((s : ℂ) * w).im = (n : ℝ) * w.im := by
        rw [Complex.im_ofReal_mul]; dsimp only [s]; field_simp [hn_pos.ne', hnm1_pos.ne']
      have him_m'_le : ((s : ℂ) * mpStieltjesScaled 1 ((p : ℝ) / (n - 1 : ℕ)) ((s : ℂ) * w)).im ≤
          (mpStieltjesScaled 1 γ w).im + C_pert / Real.sqrt n := by
        have h1 := Complex.im_le_norm
          ((s : ℂ) * mpStieltjesScaled 1 ((p : ℝ) / (n - 1 : ℕ)) ((s : ℂ) * w) -
            mpStieltjesScaled 1 γ w)
        simp only [Complex.sub_im] at h1; linarith
      have him_pert_div : (C_pert / Real.sqrt n) / ((n : ℝ) * w.im) ≤ (C_pert / c_m) * Ψ ^ 2 := by
        have hprod : (c_m / Real.sqrt n) * ((n : ℝ) * w.im)⁻¹ ≤ Ψ * Ψ :=
          mul_le_mul hΨ_lb_n hΨ_lb_inv (inv_nonneg.mpr (mul_pos hn_pos hw_unp.1).le) hΨ_pos.le
        have hrew : (C_pert / Real.sqrt n) / ((n : ℝ) * w.im) =
            (C_pert / c_m) * ((c_m / Real.sqrt n) * ((n : ℝ) * w.im)⁻¹) := by
          field_simp [hc_m.ne', (Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne', hw_unp.1.ne']
        rw [hrew, sq]; exact mul_le_mul_of_nonneg_left hprod (by positivity)
      have hΨ'_le : mpControl 1 ((p : ℝ) / (n - 1 : ℕ)) (n - 1) ((s : ℂ) * w) ≤
          (Real.sqrt (1 + C_pert / c_m) + 1) * Ψ := by
        rw [mpControl_def, hnm1_im]
        have him_pos : (mpStieltjesScaled 1 ((p : ℝ) / (n - 1 : ℕ)) ((s : ℂ) * w)).im ≤
            ((s : ℂ) * mpStieltjesScaled 1 ((p : ℝ) / (n - 1 : ℕ)) ((s : ℂ) * w)).im := by
          rw [Complex.im_ofReal_mul]
          exact le_mul_of_one_le_left (im_mpStieltjesScaled_pos zero_lt_one hw'_unp.1).le hs_ge1
        have hdiv : (mpStieltjesScaled 1 ((p : ℝ) / (n - 1 : ℕ)) ((s : ℂ) * w)).im /
            ((n : ℝ) * w.im) ≤ (1 + C_pert / c_m) * Ψ ^ 2 := by
          calc _ ≤ ((mpStieltjesScaled 1 γ w).im + C_pert / Real.sqrt n) / ((n : ℝ) * w.im) :=
                div_le_div_of_nonneg_right (him_pos.trans him_m'_le) (mul_pos hn_pos hw_unp.1).le
            _ = (mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im) +
                  (C_pert / Real.sqrt n) / ((n : ℝ) * w.im) := add_div _ _ _
            _ ≤ Ψ ^ 2 + (C_pert / c_m) * Ψ ^ 2 := add_le_add hΨ_sq_im him_pert_div
            _ = (1 + C_pert / c_m) * Ψ ^ 2 := by ring
        have hrt : Real.sqrt ((mpStieltjesScaled 1 ((p : ℝ) / (n - 1 : ℕ)) ((s : ℂ) * w)).im /
            ((n : ℝ) * w.im)) ≤ Real.sqrt (1 + C_pert / c_m) * Ψ := by
          calc _ ≤ Real.sqrt ((1 + C_pert / c_m) * Ψ ^ 2) := Real.sqrt_le_sqrt hdiv
            _ = Real.sqrt (1 + C_pert / c_m) * Ψ := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hΨ_pos.le]
        linarith
      have hG0_im : (G0 (Sum.inl i) (Sum.inl i)).im / ((n : ℝ) * w.im) ≤
          C_v * (n : ℝ) ^ (ε / 4) * Ψ ^ 2 := by
        have h1 : G0 (Sum.inl i) (Sum.inl i) =
            (s : ℂ) * sampleCovResolvent (Matrix.of Y) ((s : ℂ) * w) i i := by
          dsimp only [G0]; rw [linearizedResolvent_inl_inl _ hw_unp.1.ne', hG0_eq,
            Matrix.smul_apply, smul_eq_mul]
        have hdiff_ii : ‖G0 (Sum.inl i) (Sum.inl i) -
            (s : ℂ) * mpStieltjesScaled 1 ((p : ℝ) / (n - 1 : ℕ)) ((s : ℂ) * w)‖ ≤
            2 * (Real.sqrt (1 + C_pert / c_m) + 1) * (n : ℝ) ^ (ε / 4) * Ψ := by
          rw [h1, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          have hY1 := hY.1 i i; simp only [↓reduceIte] at hY1
          have hnm1_pow : ((n - 1 : ℕ) : ℝ) ^ (ε / 4) ≤ (n : ℝ) ^ (ε / 4) :=
            Real.rpow_le_rpow hnm1_pos.le (by rw [hnm1_cast]; linarith) (by linarith)
          calc s * ‖sampleCovResolvent (Matrix.of Y) ((s : ℂ) * w) i i -
                mpStieltjesScaled 1 ((p : ℝ) / (n - 1 : ℕ)) ((s : ℂ) * w)‖
              ≤ 2 * (((n - 1 : ℕ) : ℝ) ^ (ε / 4) *
                  mpControl 1 ((p : ℝ) / (n - 1 : ℕ)) (n - 1) ((s : ℂ) * w)) :=
                mul_le_mul hs_le2 hY1 (norm_nonneg _) (by norm_num)
            _ ≤ 2 * ((n : ℝ) ^ (ε / 4) * ((Real.sqrt (1 + C_pert / c_m) + 1) * Ψ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hnm1_pow hΨ'_le
                  (mpControl_nonneg _ _ _ hw'_unp.1.le) (by positivity)) (by norm_num)
            _ = _ := by ring
        have hG0_im_le : (G0 (Sum.inl i) (Sum.inl i)).im ≤
            (mpStieltjesScaled 1 γ w).im + C_pert / Real.sqrt n +
              2 * (Real.sqrt (1 + C_pert / c_m) + 1) * (n : ℝ) ^ (ε / 4) * Ψ := by
          have := Complex.im_le_norm (G0 (Sum.inl i) (Sum.inl i) -
            (s : ℂ) * mpStieltjesScaled 1 ((p : ℝ) / (n - 1 : ℕ)) ((s : ℂ) * w))
          simp only [Complex.sub_im] at this; linarith
        have herr_div : (2 * (Real.sqrt (1 + C_pert / c_m) + 1) * (n : ℝ) ^ (ε / 4) * Ψ) /
            ((n : ℝ) * w.im) ≤
              2 * (Real.sqrt (1 + C_pert / c_m) + 1) * (n : ℝ) ^ (ε / 4) * Ψ ^ 2 := by
          rw [div_eq_mul_inv, mul_assoc, sq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΨ_lb_inv hΨ_pos.le)
            (by positivity)
        have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 4) := Real.one_le_rpow hn_ge1 (by linarith)
        calc (G0 (Sum.inl i) (Sum.inl i)).im / ((n : ℝ) * w.im)
            ≤ ((mpStieltjesScaled 1 γ w).im + C_pert / Real.sqrt n +
                2 * (Real.sqrt (1 + C_pert / c_m) + 1) * (n : ℝ) ^ (ε / 4) * Ψ) /
                ((n : ℝ) * w.im) :=
                div_le_div_of_nonneg_right hG0_im_le (mul_pos hn_pos hw_unp.1).le
          _ ≤ Ψ ^ 2 + (C_pert / c_m) * Ψ ^ 2 +
                2 * (Real.sqrt (1 + C_pert / c_m) + 1) * (n : ℝ) ^ (ε / 4) * Ψ ^ 2 := by
              rw [add_div, add_div]; linarith [hΨ_sq_im, him_pert_div, herr_div]
          _ ≤ (1 + C_pert / c_m) * (n : ℝ) ^ (ε / 4) * Ψ ^ 2 +
                2 * (Real.sqrt (1 + C_pert / c_m) + 1) * (n : ℝ) ^ (ε / 4) * Ψ ^ 2 := by
              have h1 := mul_le_mul_of_nonneg_left hpow_ge1 (by positivity : 0 ≤ 1 + C_pert / c_m)
              have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg Ψ)
              linarith
          _ = C_v * (n : ℝ) ^ (ε / 4) * Ψ ^ 2 := by dsimp only [C_v]; ring
      have hrow_sum : (n : ℝ)⁻¹ * ∑ j : Fin p, ‖G0 (Sum.inl i) (Sum.inl j)‖ ^ 2 =
          (G0 (Sum.inl i) (Sum.inl i)).im / ((n : ℝ) * w.im) := by
        dsimp only [G0]; rw [sum_norm_linearizedResolvent_inl_inl_sq _ hw_unp.1.ne' i]
        field_simp [hn_pos.ne', hw_unp.1.ne']
      have hcol_sum : (n : ℝ)⁻¹ * ∑ j : Fin p, ‖G0 (Sum.inl j) (Sum.inl i)‖ ^ 2 =
          (G0 (Sum.inl i) (Sum.inl i)).im / ((n : ℝ) * w.im) := by
        dsimp only [G0]; rw [sum_norm_linearizedResolvent_inl_inl_col_sq _ hw_unp.1.ne' i]
        field_simp [hn_pos.ne', hw_unp.1.ne']
      exact ⟨hrow_sum.le.trans hG0_im, hcol_sum.le.trans hG0_im⟩
    have hQ_tail (Y : Fin p → Fin (n - 1) → ℂ) (hY : Y ∈ S_Y) (i : Fin p) :
        let G0 := linearizedResolvent (zeroCol (Matrix.of (insertCol hn2 μ₁ c 0 Y)) μ₁) w
        Q.real {v : Fin p → ℂ |
          (n : ℝ) ^ ε * Ψ < ‖∑ j : Fin p, G0 (Sum.inl i) (Sum.inl j) * v j‖} ≤
            C_mom * (n : ℝ) ^ (-(D + 3)) ∧
        Q.real {v : Fin p → ℂ |
          (n : ℝ) ^ ε * Ψ < ‖∑ j : Fin p, star (v j) * G0 (Sum.inl j) (Sum.inl i)‖} ≤
            C_mom * (n : ℝ) ^ (-(D + 3)) := by
      intro G0
      have hwg := hward_good Y hY i
      have hratio : ((n : ℝ) ^ (ε / 4) * Ψ ^ 2) ^ q / ((n : ℝ) ^ ε * Ψ) ^ (2 * q) ≤
          (n : ℝ) ^ (-(D + 3)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((n : ℝ) ^ (ε / 4)),
          ← Real.rpow_natCast ((n : ℝ) ^ ε), ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le,
          mul_div_mul_right _ _ (pow_pos hΨ_pos _).ne', ← Real.rpow_sub hn_pos]
        refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
        have hq_ge : (D + 4) / ε ≤ (q : ℝ) := by
          dsimp only [q]; have := Nat.le_ceil ((D + 4) / ε); push_cast; linarith
        have hq_mul : D + 4 ≤ (q : ℝ) * ε := (div_le_iff₀ hε).mp hq_ge
        push_cast; nlinarith
      have hmom_Mq (j : Fin p) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * q) :
          Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν j μ₁) ∧
          ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν j μ₁) ≤ M_q := by
        have h0 := hmom j μ₁ r hr1
        refine ⟨h0.1, h0.2.trans ?_⟩
        have hle_sum : max 0 (μ r) ≤ ∑ k ∈ Finset.Icc 1 (2 * q), max 0 (μ k) :=
          Finset.single_le_sum (f := fun k ↦ max (0 : ℝ) (μ k))
            (fun k _ ↦ le_max_left 0 (μ k)) (Finset.mem_Icc.mpr ⟨hr1, hr2⟩)
        dsimp only [M_q]
        linarith [le_max_right (0 : ℝ) (μ r)]
      have hstep_le (a : Fin p → ℂ) (ha : (n : ℝ)⁻¹ * ∑ j : Fin p, ‖a j‖ ^ 2 ≤
          C_v * (n : ℝ) ^ (ε / 4) * Ψ ^ 2) :
          Q.real {v : Fin p → ℂ | (n : ℝ) ^ ε * Ψ < ‖∑ j : Fin p, a j * v j‖} ≤
            C_mom * (n : ℝ) ^ (-(D + 3)) := by
        have hmk := measureReal_linearForm_gt_of_var_le (by omega : 1 ≤ n) hq
          (fun j ↦ hmean j μ₁) hM_q hmom_Mq
          (V := C_v * ((n : ℝ) ^ (ε / 4) * Ψ ^ 2)) (t := (n : ℝ) ^ ε * Ψ)
          (by positivity) (by linarith [ha])
        refine hmk.trans ?_
        rw [mul_pow, ← mul_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hratio (by positivity)
      refine ⟨hstep_le _ hwg.1, ?_⟩
      have hconj_eq (v : Fin p → ℂ) :
          ‖∑ j : Fin p, star (v j) * G0 (Sum.inl j) (Sum.inl i)‖ =
          ‖∑ j : Fin p, star (G0 (Sum.inl j) (Sum.inl i)) * v j‖ := by
        rw [← Complex.norm_conj, map_sum]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
      simp_rw [hconj_eq]
      exact hstep_le (fun j ↦ star (G0 (Sum.inl j) (Sum.inl i)))
        (by simp_rw [norm_star]; exact hwg.2)
    let ψ : (Fin p → ℂ) × (Fin p → Fin (n - 1) → ℂ) → (Fin p → Fin n → ℂ) :=
      fun q' ↦ insertCol hn2 μ₁ c q'.1 q'.2
    have hψ_cont : Continuous ψ := continuous_pi fun i ↦ continuous_pi fun μ' ↦ by
      change Continuous (fun q' : (Fin p → ℂ) × (Fin p → Fin (n - 1) → ℂ) ↦
        insertCol hn2 μ₁ c q'.1 q'.2 i μ')
      simp_rw [insertCol_def]
      cases (colInsertEquiv hn2 μ₁).symm μ' with
      | inl u => simp only [Sum.elim_inl]; exact (continuous_apply i).comp continuous_fst
      | inr k =>
        simp only [Sum.elim_inr]
        exact continuous_const.mul
          ((continuous_apply k).comp ((continuous_apply i).comp continuous_snd))
    have hmapψ : (Q.prod P').map ψ = P := map_insertCol_prod hn2 ν μ₁ hc_pos
    let E_good : Set (Fin p → Fin n → ℂ) := {X |
      ∀ i : Fin p,
        ‖∑ j : Fin p, linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl i) (Sum.inl j) *
          X j μ₁‖ ≤ (n : ℝ) ^ ε * Ψ ∧
        ‖∑ j : Fin p, star (X j μ₁) *
          linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl j) (Sum.inl i)‖ ≤
          (n : ℝ) ^ ε * Ψ}
    have hE_meas : MeasurableSet E_good := by
      have hcont_zero : Continuous (fun X : Fin p → Fin n → ℂ ↦
          fun i μ' ↦ if μ' = μ₁ then (0 : ℂ) else X i μ') :=
        continuous_pi fun i ↦ continuous_pi fun μ' ↦ by
          by_cases hμ' : μ' = μ₁
          · simp only [hμ', ↓reduceIte]; exact continuous_const
          · simp only [hμ', ↓reduceIte]; exact (continuous_apply μ').comp (continuous_apply i)
      have hcont_G0 (a b : Fin p) : Continuous (fun X : Fin p → Fin n → ℂ ↦
          linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl a) (Sum.inl b)) := by
        have hrew : (fun X : Fin p → Fin n → ℂ ↦
            linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl a) (Sum.inl b)) =
            (fun Z : Fin p → Fin n → ℂ ↦
              linearizedResolvent (zeroRows (Matrix.of Z) ∅) w (Sum.inl a) (Sum.inl b)) ∘
            (fun X i μ' ↦ if μ' = μ₁ then 0 else X i μ') := by
          ext X; simp only [Function.comp_apply, zeroRows_empty]
          congr 2; ext i μ'; simp
        rw [hrew]
        exact (continuous_linearizedResolvent_entry hw_unp.1.ne' ∅ (Sum.inl a) (Sum.inl b)).comp
          hcont_zero
      have hcont_L1 (i : Fin p) : Continuous (fun X : Fin p → Fin n → ℂ ↦
          ∑ j : Fin p, linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl i) (Sum.inl j) *
            X j μ₁) :=
        continuous_finset_sum_complex Finset.univ fun j _ ↦
          (hcont_G0 i j).mul ((continuous_apply μ₁).comp (continuous_apply j))
      have hcont_L2 (i : Fin p) : Continuous (fun X : Fin p → Fin n → ℂ ↦
          ∑ j : Fin p, star (X j μ₁) *
            linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl j) (Sum.inl i)) :=
        continuous_finset_sum_complex Finset.univ fun j _ ↦
          (Complex.continuous_conj.comp ((continuous_apply μ₁).comp (continuous_apply j))).mul
            (hcont_G0 j i)
      have heq : E_good = ⋂ i : Fin p,
          ({X | ‖∑ j : Fin p, linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl i)
              (Sum.inl j) * X j μ₁‖ ≤ (n : ℝ) ^ ε * Ψ} ∩
           {X | ‖∑ j : Fin p, star (X j μ₁) * linearizedResolvent (zeroCol (Matrix.of X) μ₁) w
              (Sum.inl j) (Sum.inl i)‖ ≤ (n : ℝ) ^ ε * Ψ}) := by ext X; simp [E_good]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        (isClosed_le (hcont_L1 i).norm continuous_const).measurableSet.inter
          (isClosed_le (hcont_L2 i).norm continuous_const).measurableSet
    have hP_eq : P.real E_goodᶜ = (Q.prod P').real (ψ ⁻¹' E_goodᶜ) := by
      rw [← hmapψ, measureReal_def, measureReal_def,
        Measure.map_apply hψ_cont.measurable hE_meas.compl]
    rw [hP_eq]
    let B₁ (i : Fin p) : Set ((Fin p → ℂ) × (Fin p → Fin (n - 1) → ℂ)) :=
      {q' | q'.2 ∈ S_Y ∧ (n : ℝ) ^ ε * Ψ <
        ‖∑ j : Fin p, linearizedResolvent (zeroCol (Matrix.of (insertCol hn2 μ₁ c 0 q'.2)) μ₁) w
          (Sum.inl i) (Sum.inl j) * q'.1 j‖}
    let B₂ (i : Fin p) : Set ((Fin p → ℂ) × (Fin p → Fin (n - 1) → ℂ)) :=
      {q' | q'.2 ∈ S_Y ∧ (n : ℝ) ^ ε * Ψ <
        ‖∑ j : Fin p, star (q'.1 j) *
          linearizedResolvent (zeroCol (Matrix.of (insertCol hn2 μ₁ c 0 q'.2)) μ₁) w
            (Sum.inl j) (Sum.inl i)‖}
    have hB_sub : ψ ⁻¹' E_goodᶜ ⊆ (Set.univ ×ˢ S_Yᶜ) ∪ (⋃ i : Fin p, (B₁ i ∪ B₂ i)) := by
      intro ⟨v, Y⟩ hq'
      by_cases hY : Y ∈ S_Y
      · right
        have hnot : ¬ ∀ i : Fin p,
            ‖∑ j : Fin p, linearizedResolvent (zeroCol (Matrix.of (insertCol hn2 μ₁ c 0 Y)) μ₁) w
              (Sum.inl i) (Sum.inl j) * v j‖ ≤ (n : ℝ) ^ ε * Ψ ∧
            ‖∑ j : Fin p, star (v j) *
              linearizedResolvent (zeroCol (Matrix.of (insertCol hn2 μ₁ c 0 Y)) μ₁) w
                (Sum.inl j) (Sum.inl i)‖ ≤ (n : ℝ) ^ ε * Ψ := by
          intro hall; apply hq'; intro i
          simp only [ψ, zeroCol_insertCol_indep, insertCol_self]; exact hall i
        push Not at hnot; obtain ⟨i, hi⟩ := hnot
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        by_cases h1 : ‖∑ j : Fin p,
            linearizedResolvent (zeroCol (Matrix.of (insertCol hn2 μ₁ c 0 Y)) μ₁) w
              (Sum.inl i) (Sum.inl j) * v j‖ ≤ (n : ℝ) ^ ε * Ψ
        · exact Or.inr ⟨hY, hi h1⟩
        · exact Or.inl ⟨hY, lt_of_not_ge h1⟩
      · exact Or.inl ⟨Set.mem_univ _, hY⟩
    have hB₁_meas (i : Fin p) : MeasurableSet (B₁ i) :=
      (measurable_snd hSY_meas).inter (isOpen_lt continuous_const
        (continuous_finset_sum_complex Finset.univ fun j _ ↦
          (continuous_zeroCol_insertCol_entry hn2 μ₁ c hw_unp.1.ne' i j).mul
            ((continuous_apply j).comp continuous_fst)).norm).measurableSet
    have hB₂_meas (i : Fin p) : MeasurableSet (B₂ i) :=
      (measurable_snd hSY_meas).inter (isOpen_lt continuous_const
        (continuous_finset_sum_complex Finset.univ fun j _ ↦
          (Complex.continuous_conj.comp ((continuous_apply j).comp continuous_fst)).mul
            (continuous_zeroCol_insertCol_entry hn2 μ₁ c hw_unp.1.ne' j i)).norm).measurableSet
    have hB₁_le (i : Fin p) : (Q.prod P').real (B₁ i) ≤ C_mom * (n : ℝ) ^ (-(D + 3)) :=
      @prod_real_le_of_section_le _ _ _ _ Q P' _ hP'_prob S_Y (B₁ i) (hB₁_meas i) _ (by positivity)
        (fun Y hY ↦ by
          have heq : ((Prod.mk · Y) ⁻¹' B₁ i) = {v : Fin p → ℂ | (n : ℝ) ^ ε * Ψ <
              ‖∑ j : Fin p, linearizedResolvent (zeroCol (Matrix.of (insertCol hn2 μ₁ c 0 Y)) μ₁) w
                (Sum.inl i) (Sum.inl j) * v j‖} := by ext v; simp [B₁, hY]
          rw [heq]; exact (hQ_tail Y hY i).1)
        (fun _ _ h ↦ h.1)
    have hB₂_le (i : Fin p) : (Q.prod P').real (B₂ i) ≤ C_mom * (n : ℝ) ^ (-(D + 3)) :=
      @prod_real_le_of_section_le _ _ _ _ Q P' _ hP'_prob S_Y (B₂ i) (hB₂_meas i) _ (by positivity)
        (fun Y hY ↦ by
          have heq : ((Prod.mk · Y) ⁻¹' B₂ i) = {v : Fin p → ℂ | (n : ℝ) ^ ε * Ψ <
              ‖∑ j : Fin p, star (v j) *
                linearizedResolvent (zeroCol (Matrix.of (insertCol hn2 μ₁ c 0 Y)) μ₁) w
                  (Sum.inl j) (Sum.inl i)‖} := by ext v; simp [B₂, hY]
          rw [heq]; exact (hQ_tail Y hY i).2)
        (fun _ _ h ↦ h.1)
    have hprod_prob : IsProbabilityMeasure (Q.prod P') :=
      @Measure.prod.instIsProbabilityMeasure _ _ _ _ Q P' _ hP'_prob
    have hfin_prod : IsFiniteMeasure (Q.prod P') :=
      @isFiniteMeasure_of_isProbabilityMeasure _ _ _ hprod_prob
    have h1 : (Q.prod P').real (Set.univ ×ˢ S_Yᶜ) = P'.real S_Yᶜ := by
      rw [measureReal_def, measureReal_def,
        @prod_prod_of_isProb _ _ _ _ Q P' hP'_prob, measure_univ, one_mul]
    have h2 : (Q.prod P').real (⋃ i : Fin p, (B₁ i ∪ B₂ i)) ≤
        2 * (p : ℝ) * C_mom * (n : ℝ) ^ (-(D + 3)) := by
      have heq_u : (⋃ i : Fin p, (B₁ i ∪ B₂ i)) =
          ⋃ i ∈ (Finset.univ : Finset (Fin p)), (B₁ i ∪ B₂ i) := by ext x; simp
      rw [heq_u]
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      calc ∑ i : Fin p, (Q.prod P').real (B₁ i ∪ B₂ i)
          ≤ ∑ i : Fin p, ((Q.prod P').real (B₁ i) + (Q.prod P').real (B₂ i)) :=
            Finset.sum_le_sum fun i _ ↦ measureReal_union_le _ _
        _ ≤ ∑ _i : Fin p, (C_mom * (n : ℝ) ^ (-(D + 3)) + C_mom * (n : ℝ) ^ (-(D + 3))) :=
            Finset.sum_le_sum fun i _ ↦ add_le_add (hB₁_le i) (hB₂_le i)
        _ = 2 * (p : ℝ) * C_mom * (n : ℝ) ^ (-(D + 3)) := by simp; ring
    calc (Q.prod P').real (ψ ⁻¹' E_goodᶜ)
        ≤ (Q.prod P').real ((Set.univ ×ˢ S_Yᶜ) ∪ (⋃ i : Fin p, (B₁ i ∪ B₂ i))) :=
          @measureReal_mono _ _ (Q.prod P') _ _ hB_sub (@measure_ne_top _ _ _ hfin_prod _)
      _ ≤ (Q.prod P').real (Set.univ ×ˢ S_Yᶜ) + (Q.prod P').real (⋃ i : Fin p, (B₁ i ∪ B₂ i)) :=
          measureReal_union_le _ _
      _ ≤ 2 * (n : ℝ) ^ (-(D + 3)) + 2 * (p : ℝ) * C_mom * (n : ℝ) ^ (-(D + 3)) :=
          add_le_add (h1.le.trans hP'_bad) h2
      _ = (2 * (p : ℝ) * C_mom + 2) * (n : ℝ) ^ (-(D + 3)) := by ring
  have hrowP : entryRowMeasure ν = fun i ↦ Measure.pi (ν i) :=
    funext fun i ↦ entryRowMeasure_def ν i
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; rw [hrowP]; infer_instance
  have hP_fin : IsFiniteMeasure P := @isFiniteMeasure_of_isProbabilityMeasure _ _ _ hP_prob
  have hsub_all : {X : Fin p → Fin n → ℂ |
      ∀ (i : Fin p) (μ₁ : Fin n),
        ‖∑ j : Fin p, linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl i) (Sum.inl j) *
          X j μ₁‖ ≤ (n : ℝ) ^ ε * Ψ ∧
        ‖∑ j : Fin p, star (X j μ₁) *
          linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl j) (Sum.inl i)‖ ≤
          (n : ℝ) ^ ε * Ψ}ᶜ ⊆
      ⋃ μ₁ ∈ (Finset.univ : Finset (Fin n)),
        {X : Fin p → Fin n → ℂ |
          ∀ i : Fin p,
            ‖∑ j : Fin p, linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl i) (Sum.inl j) *
              X j μ₁‖ ≤ (n : ℝ) ^ ε * Ψ ∧
            ‖∑ j : Fin p, star (X j μ₁) *
              linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl j) (Sum.inl i)‖ ≤
              (n : ℝ) ^ ε * Ψ}ᶜ := by
    intro X hX; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hX
    push Not at hX; obtain ⟨i, μ₁, h⟩ := hX
    refine Set.mem_iUnion₂.mpr ⟨μ₁, Finset.mem_univ _, fun hall ↦ ?_⟩
    exact not_le.mpr (h (hall i).1) (hall i).2
  have hnm := hNm n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hn))
  have hp_le : (p : ℝ) ≤ γMax * n := (div_le_iff₀ hn_pos).mp hγ_hi
  calc P.real _ ≤ P.real (⋃ μ₁ ∈ (Finset.univ : Finset (Fin n)), _) :=
        @measureReal_mono _ _ P _ _ hsub_all (@measure_ne_top _ _ _ hP_fin _)
    _ ≤ ∑ μ₁ : Fin n, P.real _ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _μ₁ : Fin n, (2 * (p : ℝ) * C_mom + 2) * (n : ℝ) ^ (-(D + 3)) :=
        Finset.sum_le_sum fun μ₁ _ ↦ hcol_bound μ₁
    _ = (n : ℝ) * ((2 * (p : ℝ) * C_mom + 2) * (n : ℝ) ^ (-(D + 3))) := by simp
    _ ≤ (n : ℝ) * ((2 * (γMax * n) * C_mom + 2 * n) * (n : ℝ) ^ (-(D + 3))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hn_pos.le
        have h1 : 2 * (p : ℝ) * C_mom ≤ 2 * (γMax * n) * C_mom := by
          have hcm : 0 ≤ 2 * C_mom := by positivity
          nlinarith
        linarith
    _ = ((2 * γMax * C_mom + 2) * (n : ℝ) ^ (-(1 : ℝ))) *
          ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(D + 3)) * (n : ℝ) ^ (1 : ℝ)) := by
        rw [Real.rpow_one, Real.rpow_neg_one, Real.rpow_two]; field_simp [hn_pos.ne']
    _ = ((2 * γMax * C_mom + 2) * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ (-D) := by
        congr 1; rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    _ ≤ 1 * (n : ℝ) ^ (-D) := mul_le_mul_of_nonneg_right hnm (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (-D) := one_mul _

/-- **All-Four-Block Local Law on Product Entry Measures.**
For `X ~ Measure.pi (entryRowMeasure ν)` with independent centered entries of variance `n⁻¹` and
uniform rescaled moment bounds `μ`, with threshold `N₀` depending ONLY on `(γMin, γMax, μ, τ, ε, D)`
(uniform across matrix interpolations), all four blocks of `linearizedResolvent (Matrix.of X) w`
satisfy the sharp local law on `w ∈ mpSpectralDomain n τ` with failure probability `≤ n ^ (-D)`. -/
theorem product_entry_linearizedResolvent_local_law {γMin γMax τ ε D : ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n p : ℕ), N₀ ≤ n → 1 ≤ p →
      γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
      ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
      let P := Measure.pi (entryRowMeasure ν)
      let γ : ℝ := (p : ℝ) / n
      let m := mpStieltjesScaled 1 γ w
      let m_c := mpCompanionStieltjesScaled 1 γ w
      let Ψ := mpControl 1 γ n w
      P.real {X : Fin p → Fin n → ℂ |
        (∀ i j : Fin p,
          ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl j) -
            (if i = j then m else 0)‖ ≤ (n : ℝ) ^ ε * Ψ) ∧
        (∀ μ₁ ν₁ : Fin n,
          ‖linearizedResolvent (Matrix.of X) w (Sum.inr μ₁) (Sum.inr ν₁) -
            (if μ₁ = ν₁ then w * m_c else 0)‖ ≤ (n : ℝ) ^ ε * Ψ) ∧
        (∀ (i : Fin p) (μ₁ : Fin n),
          ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inr μ₁)‖ ≤ (n : ℝ) ^ ε * Ψ ∧
          ‖linearizedResolvent (Matrix.of X) w (Sum.inr μ₁) (Sum.inl i)‖ ≤ (n : ℝ) ^ ε * Ψ)}ᶜ ≤
        (n : ℝ) ^ (-D) := by
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  set ε' : ℝ := min (ε / 2) (τ / 8)
  have hε' : 0 < ε' := lt_min (by linarith) (by linarith [hτ.1])
  obtain ⟨N₁, hN₁, hlaw1⟩ := product_entry_local_marchenko_pastur_law hγMin hγ_le hτ hε
    (by linarith : 0 < D + 1) μ
  obtain ⟨N₂, _, hlaw2⟩ := product_entry_linearizedResolvent_inr_inr_law hγMin hγ_le hτ hε'
    (by linarith : 0 < D + 1) μ
  obtain ⟨N₃, _, hlaw3⟩ := product_entry_linearizedResolvent_offBlock_law hγMin hγ_le hτ
    (by linarith : 0 < ε / 2) (by linarith : 0 < D + 1) μ
  set C_mc : ℝ := mpMaxNorm γMax τ * mpMaxStieltjes γMin τ * γMax + 1 + γMax + 1
  obtain ⟨N_c, _, hNc⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := C_mc) (α := ε / 2) (by linarith)
  obtain ⟨N_3, _, hN3'⟩ := exists_nat_const_mul_rpow_neg_le_one (C := 3) (α := 1) one_pos
  obtain ⟨N_ψ, _, hNψ⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := Real.sqrt (mpMaxStieltjes γMin τ) + 1) (α := τ / 4) (by linarith [hτ.1])
  set N₀ : ℕ := max (max (max N₁ N₂) (max N₃ N_c)) (max N_3 N_ψ)
  refine ⟨N₀,
    le_trans hN₁ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun n p hn hp hγ_lo hγ_hi ν _ hmean hvar hmom w hw ↦ ?_⟩
  intro P γ m m_c Ψ
  have hw_unp := (mpSpectralDomain_def n τ w).mp hw
  have hn1 : 1 ≤ n := le_trans (le_trans hN₁ (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _)))) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hΨ_nn : 0 ≤ Ψ := mpControl_nonneg 1 γ n hw_unp.1.le
  have h1 := hlaw1 n p (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hn)) hp hγ_lo hγ_hi ν hmean hvar hmom hw
  have h2 := hlaw2 n p (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hn)) hp hγ_lo hγ_hi ν hmean hvar hmom hw
  have h3 := hlaw3 n p (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hn)) hp hγ_lo hγ_hi ν hmean hvar hmom hw
  have hdom := mpDomainBounds hγMin hγ_lo hγ_hi hτ hn1 hw_unp.1 hw_unp.2.1
    (hw_unp.2.2.1.trans (inv_le_mpMaxNorm_self hτ.1))
  have hC_mc_nn : 0 ≤ C_mc := by
    dsimp only [C_mc]
    have hmn := mpMaxNorm_pos hγMax hτ.1
    have hms := mpMaxStieltjes_pos hγMin hτ.1
    positivity
  have hmc_le : ‖w * m_c‖ ≤ C_mc - 1 := by
    have hrew : w * m_c = (γ : ℂ) * (w * m) - (1 - (γ : ℂ)) := by
      dsimp only [m_c, m]; rw [mpCompanionStieltjesScaled_def]
      have hw_ne : w ≠ 0 := fun h ↦ by
        rw [h, Complex.zero_im] at hw_unp; exact lt_irrefl 0 hw_unp.1
      field_simp [hw_ne]
    rw [hrew]
    calc ‖(γ : ℂ) * (w * m) - (1 - (γ : ℂ))‖
        ≤ ‖(γ : ℂ) * (w * m)‖ + ‖(1 : ℂ) - (γ : ℂ)‖ := norm_sub_le _ _
      _ ≤ γ * (‖w‖ * ‖m‖) + (1 + γ) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hγMin.trans_le hγ_lo).le]
          have h1γ : ‖(1 : ℂ) - (γ : ℂ)‖ ≤ 1 + γ := by
            calc ‖(1 : ℂ) - (γ : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖(γ : ℂ)‖ := norm_sub_le _ _
              _ = 1 + γ := by rw [norm_one, Complex.norm_real,
                    Real.norm_of_nonneg (hγMin.trans_le hγ_lo).le]
          linarith
      _ ≤ γMax * (mpMaxNorm γMax τ * mpMaxStieltjes γMin τ) + (1 + γMax) := by
          have hw_le : ‖w‖ ≤ mpMaxNorm γMax τ := hw_unp.2.2.1.trans (inv_le_mpMaxNorm_self hτ.1)
          have hm_le : ‖m‖ ≤ mpMaxStieltjes γMin τ := hdom.1
          nlinarith [mul_le_mul hw_le hm_le (norm_nonneg m) (mpMaxNorm_pos hγMax hτ.1).le,
            mul_le_mul hγ_hi (mul_le_mul hw_le hm_le (norm_nonneg m) (mpMaxNorm_pos hγMax hτ.1).le)
              (by positivity) hγMax.le]
      _ = C_mc - 1 := by dsimp only [C_mc]; ring
  have hΨ_small : (n : ℝ) ^ ε' * Ψ ≤ 1 := by
    have hnη_ge : (n : ℝ) ^ τ ≤ (n : ℝ) * w.im := by
      calc (n : ℝ) ^ τ = (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) + τ) := by
            rw [← Real.rpow_one_add' hn_pos.le (by linarith [hτ.1])]; congr 1; ring
        _ ≤ (n : ℝ) * w.im := mul_le_mul_of_nonneg_left hw_unp.2.2.2.1 hn_pos.le
    have hΨ_le : Ψ ≤ (Real.sqrt (mpMaxStieltjes γMin τ) + 1) * (n : ℝ) ^ (-(τ / 2)) := by
      dsimp only [Ψ]; rw [mpControl_def]
      have him_le : (mpStieltjesScaled 1 γ w).im ≤ mpMaxStieltjes γMin τ :=
        (Complex.im_le_norm _).trans hdom.1
      have h1' : Real.sqrt ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) ≤
          Real.sqrt (mpMaxStieltjes γMin τ) * (n : ℝ) ^ (-(τ / 2)) := by
        calc _ ≤ Real.sqrt (mpMaxStieltjes γMin τ / (n : ℝ) ^ τ) :=
              Real.sqrt_le_sqrt (div_le_div₀ (mpMaxStieltjes_pos hγMin hτ.1).le him_le
                (Real.rpow_pos_of_pos hn_pos τ) hnη_ge)
          _ = Real.sqrt (mpMaxStieltjes γMin τ) / Real.sqrt ((n : ℝ) ^ τ) :=
              Real.sqrt_div (mpMaxStieltjes_pos hγMin hτ.1).le _
          _ = Real.sqrt (mpMaxStieltjes γMin τ) * (n : ℝ) ^ (-(τ / 2)) := by
              rw [Real.sqrt_eq_rpow ((n : ℝ) ^ τ), ← Real.rpow_mul hn_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hn_pos.le]; congr 2; ring
      have h2' : ((n : ℝ) * w.im)⁻¹ ≤ (n : ℝ) ^ (-(τ / 2)) := by
        calc ((n : ℝ) * w.im)⁻¹ ≤ ((n : ℝ) ^ τ)⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos hn_pos τ) hnη_ge
          _ = (n : ℝ) ^ (-τ) := (Real.rpow_neg hn_pos.le τ).symm
          _ ≤ (n : ℝ) ^ (-(τ / 2)) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hτ.1])
      linarith
    have hpow_le : (n : ℝ) ^ ε' ≤ (n : ℝ) ^ (τ / 4) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 ((min_le_right _ _).trans (by linarith [hτ.1]))
    have hnψ := hNψ n (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hn)
    calc (n : ℝ) ^ ε' * Ψ
        ≤ (n : ℝ) ^ (τ / 4) * ((Real.sqrt (mpMaxStieltjes γMin τ) + 1) * (n : ℝ) ^ (-(τ / 2))) :=
          mul_le_mul hpow_le hΨ_le hΨ_nn (by positivity)
      _ = (Real.sqrt (mpMaxStieltjes γMin τ) + 1) * (n : ℝ) ^ (-(τ / 4)) := by
          rw [mul_left_comm, ← Real.rpow_add hn_pos]; congr 2; ring
      _ ≤ 1 := hnψ
  have hrowP : entryRowMeasure ν = fun i ↦ Measure.pi (ν i) :=
    funext fun i ↦ entryRowMeasure_def ν i
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; rw [hrowP]; infer_instance
  have hP_fin : IsFiniteMeasure P := @isFiniteMeasure_of_isProbabilityMeasure _ _ _ hP_prob
  have hsub : {X : Fin p → Fin n → ℂ |
      (∀ i j : Fin p,
        ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl j) -
          (if i = j then m else 0)‖ ≤ (n : ℝ) ^ ε * Ψ) ∧
      (∀ μ₁ ν₁ : Fin n,
        ‖linearizedResolvent (Matrix.of X) w (Sum.inr μ₁) (Sum.inr ν₁) -
          (if μ₁ = ν₁ then w * m_c else 0)‖ ≤ (n : ℝ) ^ ε * Ψ) ∧
      (∀ (i : Fin p) (μ₁ : Fin n),
        ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inr μ₁)‖ ≤ (n : ℝ) ^ ε * Ψ ∧
        ‖linearizedResolvent (Matrix.of X) w (Sum.inr μ₁) (Sum.inl i)‖ ≤ (n : ℝ) ^ ε * Ψ)}ᶜ ⊆
      ({X : Fin p → Fin n → ℂ |
        (∀ i j : Fin p,
          ‖sampleCovResolvent (Matrix.of X) w i j - (if i = j then m else 0)‖ ≤ (n : ℝ) ^ ε * Ψ) ∧
        ‖((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w).trace - m‖ ≤
          (n : ℝ) ^ ε / ((n : ℝ) * w.im) ∧
        ‖((n : ℂ)⁻¹) * (companionResolvent (Matrix.of X) w).trace - m_c‖ ≤
          (n : ℝ) ^ ε / ((n : ℝ) * w.im) ∧
        ((n : ℝ) ^ (ε / 2) * Ψ ≤ ‖mpStabilityDenom 1 γ w‖ →
          ‖((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w).trace - m‖ ≤
            (n : ℝ) ^ ε * Ψ ^ 2 / ‖mpStabilityDenom 1 γ w‖)}ᶜ ∪
       {X : Fin p → Fin n → ℂ |
        ∀ μ₁ ν₁ : Fin n,
          ‖linearizedResolvent (Matrix.of X) w (Sum.inr μ₁) (Sum.inr ν₁) -
            (if μ₁ = ν₁ then w * m_c else 0)‖ ≤ (n : ℝ) ^ ε' * Ψ}ᶜ) ∪
      {X : Fin p → Fin n → ℂ |
        ∀ (i : Fin p) (μ₁ : Fin n),
          ‖∑ j : Fin p, linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl i) (Sum.inl j) *
            X j μ₁‖ ≤ (n : ℝ) ^ (ε / 2) * Ψ ∧
          ‖∑ j : Fin p, star (X j μ₁) *
            linearizedResolvent (zeroCol (Matrix.of X) μ₁) w (Sum.inl j) (Sum.inl i)‖ ≤
            (n : ℝ) ^ (ε / 2) * Ψ}ᶜ := by
    intro X hX; by_contra hmem
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hmem
    obtain ⟨⟨hG1, hG2⟩, hG3⟩ := hmem
    apply hX
    refine ⟨fun i j ↦ ?_, fun μ₁ ν₁ ↦ ?_, fun i μ₁ ↦ ?_⟩
    · rw [linearizedResolvent_inl_inl _ hw_unp.1.ne']; exact hG1.1 i j
    · exact (hG2 μ₁ ν₁).trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 ((min_le_left _ _).trans (by linarith))) hΨ_nn)
    · have hdiag_le : ‖linearizedResolvent (Matrix.of X) w (Sum.inr μ₁) (Sum.inr μ₁)‖ ≤ C_mc := by
        have hd := hG2 μ₁ μ₁; simp only [↓reduceIte] at hd
        have htri := norm_le_norm_sub_add
          (linearizedResolvent (Matrix.of X) w (Sum.inr μ₁) (Sum.inr μ₁)) (w * m_c)
        linarith [htri, hd, hΨ_small, hmc_le]
      have hnc := hNc n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) hn))
      have hprod_le : C_mc * ((n : ℝ) ^ (ε / 2) * Ψ) ≤ (n : ℝ) ^ ε * Ψ := by
        have hadd : (n : ℝ) ^ (-(ε / 2)) * (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        have hrew : C_mc * ((n : ℝ) ^ (ε / 2) * Ψ) =
            (C_mc * (n : ℝ) ^ (-(ε / 2))) * ((n : ℝ) ^ ε * Ψ) := by rw [← hadd]; ring
        rw [hrew]; exact (mul_le_mul_of_nonneg_right hnc (by positivity)).trans_eq (one_mul _)
      constructor
      · rw [linearizedResolvent_apply_inr_of_ne _ hw_unp.1.ne' μ₁ (Sum.inl_ne_inr), norm_neg,
          norm_mul]
        exact (mul_le_mul (hG3 i μ₁).1 hdiag_le (norm_nonneg _) (by positivity)).trans
          (by rw [mul_comm]; exact hprod_le)
      · rw [linearizedResolvent_inr_apply_of_ne _ hw_unp.1.ne' μ₁ (Sum.inl_ne_inr), norm_neg,
          norm_mul]
        exact (mul_le_mul hdiag_le (hG3 i μ₁).2 (norm_nonneg _) hC_mc_nn).trans hprod_le
  have h3le := hN3' n (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hn)
  calc P.real _ ≤ P.real ((_ ∪ _) ∪ _) :=
        @measureReal_mono _ _ P _ _ hsub (@measure_ne_top _ _ _ hP_fin _)
    _ ≤ (P.real _ + P.real _) + P.real _ :=
        (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ ((n : ℝ) ^ (-(D + 1)) + (n : ℝ) ^ (-(D + 1))) + (n : ℝ) ^ (-(D + 1)) :=
        add_le_add (add_le_add h1 h2) h3
    _ = (3 * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ (-D) := by
        have hadd : (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D) = (n : ℝ) ^ (-(D + 1)) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        rw [← hadd]; ring
    _ ≤ 1 * (n : ℝ) ^ (-D) := mul_le_mul_of_nonneg_right h3le (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (-D) := one_mul _

/-- **All-Four-Block Local Law for General Sample Covariance Data Ensembles.**
Transfers `product_entry_linearizedResolvent_local_law` via product-measure pushforward to any
`IsSampleCovarianceDataEnsemble P pDim X μ` with aspect ratio `pDim n / n ∈ [γMin, γMax]`. -/
theorem sampleCovariance_linearizedResolvent_local_law {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {γMin γMax τ ε D : ℝ} {μ : ℕ → ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hdata : IsSampleCovarianceDataEnsemble P pDim X μ)
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
      let γ : ℝ := (pDim n : ℝ) / n
      let m := mpStieltjesScaled 1 γ w
      let m_c := mpCompanionStieltjesScaled 1 γ w
      let Ψ := mpControl 1 γ n w
      (P n).real {ω : Ω n |
        (∀ i j : Fin (pDim n),
          ‖linearizedResolvent (X n ω) w (Sum.inl i) (Sum.inl j) -
            (if i = j then m else 0)‖ ≤ (n : ℝ) ^ ε * Ψ) ∧
        (∀ μ₁ ν₁ : Fin n,
          ‖linearizedResolvent (X n ω) w (Sum.inr μ₁) (Sum.inr ν₁) -
            (if μ₁ = ν₁ then w * m_c else 0)‖ ≤ (n : ℝ) ^ ε * Ψ) ∧
        (∀ (i : Fin (pDim n)) (μ₁ : Fin n),
          ‖linearizedResolvent (X n ω) w (Sum.inl i) (Sum.inr μ₁)‖ ≤ (n : ℝ) ^ ε * Ψ ∧
          ‖linearizedResolvent (X n ω) w (Sum.inr μ₁) (Sum.inl i)‖ ≤ (n : ℝ) ^ ε * Ψ)}ᶜ ≤
        (n : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀, hprod⟩ :=
    product_entry_linearizedResolvent_local_law hγMin hγ_le hτ hε hD μ
  refine ⟨N₀, hN₀, fun n hn w hw ↦ ?_⟩
  intro γ m m_c Ψ
  have hn1 : 1 ≤ n := le_trans hN₀ hn
  obtain ⟨hp, haem, hind, hmean, hvar, hmom⟩ :=
    (isSampleCovarianceDataEnsemble_def P pDim X μ).mp hdata n hn1
  obtain ⟨hγ_lo, hγ_hi⟩ := hγ_bounds n hn1
  let ν : Fin (pDim n) → Fin n → Measure ℂ := fun i j ↦ (P n).map (fun ω ↦ X n ω i j)
  have hmean_ν (i : Fin (pDim n)) (j : Fin n) : ∫ z, z ∂(ν i j) = 0 := by
    change ∫ z, id z ∂((P n).map (fun ω ↦ X n ω i j)) = 0
    rw [integral_map (haem i j) aestronglyMeasurable_id]; exact hmean i j
  have hvar_ν (i : Fin (pDim n)) (j : Fin n) : ∫ z, ‖z‖ ^ 2 ∂(ν i j) = (n : ℝ)⁻¹ := by
    dsimp only [ν]
    have hc : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) := continuous_norm.pow 2
    rw [integral_map (haem i j) hc.aestronglyMeasurable]; exact hvar i j
  have hmom_ν (i : Fin (pDim n)) (j : Fin n) (r : ℕ) (hr : 1 ≤ r) :
      Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i j) ∧
      ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i j) ≤ μ r := by
    obtain ⟨_, hmem_r⟩ := hmom r hr
    have hcont : Continuous (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) :=
      ((continuous_const.mul continuous_id).norm).pow r
    have hint_P : Integrable (fun ω ↦ ‖((Real.sqrt n : ℝ) : ℂ) * X n ω i j‖ ^ r) (P n) :=
      (hmem_r i j).1.integrable_norm_pow (Nat.cast_ne_zero.mpr (by omega))
    refine ⟨(integrable_map_measure hcont.aestronglyMeasurable (haem i j)).mpr hint_P, ?_⟩
    dsimp only [ν]; rw [integral_map (haem i j) hcont.aestronglyMeasurable]
    exact (hmem_r i j).2
  have hlaw := @hprod n (pDim n) hn hp hγ_lo hγ_hi ν
    (fun i j ↦ (Measure.isProbabilityMeasure_map_iff (haem i j)).mpr inferInstance)
    hmean_ν hvar_ν hmom_ν w hw
  let Φ : Ω n → Fin (pDim n) → Fin n → ℂ := fun ω i j ↦ X n ω i j
  have hΦ_aem : AEMeasurable Φ (P n) :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ haem i j
  have hmap_eq : (P n).map Φ = Measure.pi (entryRowMeasure ν) := by
    refine @eq_pi_entryRowMeasure_of_map_uncurry (pDim n) n _ ν
      (fun i j ↦ (Measure.isProbabilityMeasure_map_iff (haem i j)).mpr inferInstance) ?_
    let g : (Fin (pDim n) → Fin n → ℂ) → (Fin (pDim n) × Fin n → ℂ) := fun Y idx ↦ Y idx.1 idx.2
    have hg : Measurable g :=
      measurable_pi_iff.mpr fun idx ↦ (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1)
    rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hΦ_aem]
    exact (iIndepFun_iff_map_fun_eq_pi_map (fun idx : Fin (pDim n) × Fin n ↦
      haem idx.1 idx.2)).mp hind
  let S : Set (Fin (pDim n) → Fin n → ℂ) := {Y |
    (∀ i j : Fin (pDim n),
      ‖linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl j) -
        (if i = j then m else 0)‖ ≤ (n : ℝ) ^ ε * Ψ) ∧
    (∀ μ₁ ν₁ : Fin n,
      ‖linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inr ν₁) -
        (if μ₁ = ν₁ then w * m_c else 0)‖ ≤ (n : ℝ) ^ ε * Ψ) ∧
    (∀ (i : Fin (pDim n)) (μ₁ : Fin n),
      ‖linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inr μ₁)‖ ≤ (n : ℝ) ^ ε * Ψ ∧
      ‖linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inl i)‖ ≤ (n : ℝ) ^ ε * Ψ)}
  have hS_meas : MeasurableSet S := by
    have hcont (a b : Fin (pDim n) ⊕ Fin n) : Continuous (fun Y : Fin (pDim n) → Fin n → ℂ ↦
        linearizedResolvent (Matrix.of Y) w a b) := by
      have hrew : (fun Y : Fin (pDim n) → Fin n → ℂ ↦ linearizedResolvent (Matrix.of Y) w a b) =
          fun Y ↦ linearizedResolvent (zeroRows (Matrix.of Y) ∅) w a b := by
        ext Y; rw [zeroRows_empty]
      rw [hrew]
      exact continuous_linearizedResolvent_entry ((mpSpectralDomain_def n τ w).mp hw).1.ne' ∅ a b
    have h1 : MeasurableSet {Y : Fin (pDim n) → Fin n → ℂ | ∀ i j : Fin (pDim n),
        ‖linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl j) -
          (if i = j then m else 0)‖ ≤ (n : ℝ) ^ ε * Ψ} := by
      have heq : {Y : Fin (pDim n) → Fin n → ℂ | ∀ i j : Fin (pDim n),
          ‖linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl j) -
            (if i = j then m else 0)‖ ≤ (n : ℝ) ^ ε * Ψ} =
          ⋂ i : Fin (pDim n), ⋂ j : Fin (pDim n),
            {Y | ‖linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl j) -
              (if i = j then m else 0)‖ ≤ (n : ℝ) ^ ε * Ψ} := by ext Y; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        (isClosed_le ((hcont _ _).sub continuous_const).norm continuous_const).measurableSet
    have h2 : MeasurableSet {Y : Fin (pDim n) → Fin n → ℂ | ∀ μ₁ ν₁ : Fin n,
        ‖linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inr ν₁) -
          (if μ₁ = ν₁ then w * m_c else 0)‖ ≤ (n : ℝ) ^ ε * Ψ} := by
      have heq : {Y : Fin (pDim n) → Fin n → ℂ | ∀ μ₁ ν₁ : Fin n,
          ‖linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inr ν₁) -
            (if μ₁ = ν₁ then w * m_c else 0)‖ ≤ (n : ℝ) ^ ε * Ψ} =
          ⋂ μ₁ : Fin n, ⋂ ν₁ : Fin n,
            {Y | ‖linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inr ν₁) -
              (if μ₁ = ν₁ then w * m_c else 0)‖ ≤ (n : ℝ) ^ ε * Ψ} := by ext Y; simp
      rw [heq]
      exact MeasurableSet.iInter fun μ₁ ↦ MeasurableSet.iInter fun ν₁ ↦
        (isClosed_le ((hcont _ _).sub continuous_const).norm continuous_const).measurableSet
    have h3 : MeasurableSet {Y : Fin (pDim n) → Fin n → ℂ | ∀ (i : Fin (pDim n)) (μ₁ : Fin n),
        ‖linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inr μ₁)‖ ≤ (n : ℝ) ^ ε * Ψ ∧
        ‖linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inl i)‖ ≤ (n : ℝ) ^ ε * Ψ} := by
      have heq : {Y : Fin (pDim n) → Fin n → ℂ | ∀ (i : Fin (pDim n)) (μ₁ : Fin n),
          ‖linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inr μ₁)‖ ≤ (n : ℝ) ^ ε * Ψ ∧
          ‖linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inl i)‖ ≤ (n : ℝ) ^ ε * Ψ} =
          ⋂ i : Fin (pDim n), ⋂ μ₁ : Fin n,
            ({Y | ‖linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inr μ₁)‖ ≤
              (n : ℝ) ^ ε * Ψ} ∩
             {Y | ‖linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inl i)‖ ≤
              (n : ℝ) ^ ε * Ψ}) := by ext Y; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun μ₁ ↦
        (isClosed_le (hcont _ _).norm continuous_const).measurableSet.inter
          (isClosed_le (hcont _ _).norm continuous_const).measurableSet
    exact h1.inter (h2.inter h3)
  have hpre : {ω : Ω n |
      (∀ i j : Fin (pDim n),
        ‖linearizedResolvent (X n ω) w (Sum.inl i) (Sum.inl j) -
          (if i = j then m else 0)‖ ≤ (n : ℝ) ^ ε * Ψ) ∧
      (∀ μ₁ ν₁ : Fin n,
        ‖linearizedResolvent (X n ω) w (Sum.inr μ₁) (Sum.inr ν₁) -
          (if μ₁ = ν₁ then w * m_c else 0)‖ ≤ (n : ℝ) ^ ε * Ψ) ∧
      (∀ (i : Fin (pDim n)) (μ₁ : Fin n),
        ‖linearizedResolvent (X n ω) w (Sum.inl i) (Sum.inr μ₁)‖ ≤ (n : ℝ) ^ ε * Ψ ∧
        ‖linearizedResolvent (X n ω) w (Sum.inr μ₁) (Sum.inl i)‖ ≤ (n : ℝ) ^ ε * Ψ)}ᶜ =
      Φ ⁻¹' Sᶜ := by
    ext ω
    have hof : Matrix.of (Φ ω) = X n ω := rfl
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, S, hof]
  rw [hpre]
  have hmeas_eq : (P n).real (Φ ⁻¹' Sᶜ) = (Measure.pi (entryRowMeasure ν)).real Sᶜ := by
    rw [← hmap_eq, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hΦ_aem hS_meas.compl]
  rw [hmeas_eq]; exact hlaw

end AllBlockLocalLaw

end ProbabilityTheory
