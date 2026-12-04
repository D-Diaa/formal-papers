module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceContinuity

/-!
# Phase 2A: Single-Point Fluctuation-Averaging Tail Bound

Under standard Lean axioms, single-point fluctuation-averaging machinery for the local
Marchenko--Pastur law:

* `strong_stage_var_and_trace_bounds`: deterministic variance (`V^{(T)}_i`, `W_{ij}`) and sharp
  Ward trace-difference bounds on the input good event `Θ_in`.
* `strong_stage_point_prob`: given `P.real G_in(w)ᶜ ≤ n ^ (-D_in)`, constructs the measurable
  good event `Ξ` over all removed row sets `T.card ≤ 2 * q_FA`, invokes
  `integral_norm_avg_rowFluct_inv_diag_pow_le`, and obtains the `≤ n ^ (-(D_out + 6))` tail bound
  for `‖p⁻¹ ∑ Z_i‖`, `‖Z_i‖`, and `‖G_{ij}‖` (`i ≠ j`).
-/

public section
noncomputable section

open Complex Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

section FluctuationTail

private lemma continuous_finset_sum_complex {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the centered row quadratic form `X ↦ centeredRowQuadForm T w i X`. -/
theorem continuous_centeredRowQuadForm {p n : ℕ} (T : Finset (Fin p)) {w : ℂ}
    (hw : w.im ≠ 0) (i : Fin p) :
    Continuous (fun X : Fin p → Fin n → ℂ ↦ centeredRowQuadForm T w i X) := by
  have hrew : (fun X : Fin p → Fin n → ℂ ↦ centeredRowQuadForm T w i X) = fun X ↦
      (∑ μ : Fin n, ∑ ν' : Fin n,
        X i μ * linearizedResolvent (zeroRows (Matrix.of X) (insert i T)) w
          (Sum.inr μ) (Sum.inr ν') * star (X i ν')) -
      ((n : ℂ)⁻¹) * ∑ μ : Fin n,
        linearizedResolvent (zeroRows (Matrix.of X) (insert i T)) w (Sum.inr μ) (Sum.inr μ) := by
    ext X; rw [centeredRowQuadForm_def]
  rw [hrew]
  refine Continuous.sub ?_ ?_
  · refine continuous_finset_sum_complex _ _ fun μ _ ↦
      continuous_finset_sum_complex _ _ fun ν' _ ↦ ?_
    have hX1 : Continuous (fun X : Fin p → Fin n → ℂ ↦ X i μ) :=
      (continuous_apply μ).comp (continuous_apply i)
    have hX2 : Continuous (fun X : Fin p → Fin n → ℂ ↦ star (X i ν')) :=
      continuous_star.comp ((continuous_apply ν').comp (continuous_apply i))
    exact (hX1.mul (continuous_linearizedResolvent_entry hw (insert i T) (Sum.inr μ)
      (Sum.inr ν'))).mul hX2
  · exact continuous_const.mul (continuous_finset_sum_complex _ _ fun μ _ ↦
      continuous_linearizedResolvent_entry hw (insert i T) (Sum.inr μ) (Sum.inr μ))

/-- Surjection from `Fin m → Option (Fin p)` onto subsets `T ⊆ Fin p` of cardinality `≤ m`,
giving an elementary `(p + 1) ^ m` union bound without binomial arithmetic. -/
private lemma exists_option_tuple_of_card_le {p m : ℕ} (T : Finset (Fin p)) (hT : T.card ≤ m) :
    ∃ s : Fin m → Option (Fin p),
      Finset.univ.biUnion (fun r : Fin m ↦ (s r).toFinset) = T := by
  classical
  let e : Fin T.card ≃ T := T.equivFin.symm
  refine ⟨fun r ↦ if hr : r.1 < T.card then some (e ⟨r.1, hr⟩).1 else none, ?_⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset]
  constructor
  · rintro ⟨r, hr⟩
    split_ifs at hr with hlt
    · have hEq := Option.some.inj hr; subst hEq; exact (e ⟨r.1, hlt⟩).2
    · simp at hr
  · intro hx
    let j := e.symm ⟨x, hx⟩
    refine ⟨⟨j.1, lt_of_lt_of_le j.2 hT⟩, ?_⟩
    simp only [j.2, ↓reduceDIte]
    have h1 : e ⟨j.1, j.2⟩ = ⟨x, hx⟩ := by
      have : (⟨j.1, j.2⟩ : Fin T.card) = j := rfl
      rw [this]; exact e.apply_symm_apply ⟨x, hx⟩
    exact congrArg some (congrArg Subtype.val h1)

/-- Deterministic variance (`V^{(T)}_i`, `W_{ij}`), resolvent minor, and sharp Ward
trace-difference bounds on the input good event `∀ a b, ‖G_{ab} - δ_{ab} m‖ ≤ Θ_in`. -/
theorem strong_stage_var_and_trace_bounds {p n q_FA : ℕ} (hn : 1 ≤ n)
    {γMin γMax τ ε₀ r_in : ℝ} (hγMin : 0 < γMin) (hγ_lo : γMin ≤ (p : ℝ) / n)
    (hγ_hi : (p : ℝ) / n ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hε₀ : 0 < ε₀) (hr_nn : 0 ≤ r_in)
    {w : ℂ} (hη_lo : (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ w.im)
    (hw_lo : τ ≤ ‖w‖) (hw_hi : ‖w‖ ≤ mpMaxNorm γMax τ)
    (hsmall_m : 8 * ((2 * q_FA + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-τ / 8) ≤ mpMinStieltjes γMax τ / 4)
    (X : Fin p → Fin n → ℂ)
    (hgood : ∀ a b : Fin p,
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl b) -
        (if a = b then mpStieltjesScaled 1 ((p : ℝ) / n) w else 0)‖ ≤
        min ((n : ℝ) ^ (-τ / 8)) ((n : ℝ) ^ (ε₀ + r_in) * mpControl 1 ((p : ℝ) / n) n w)) :
    let γ : ℝ := (p : ℝ) / n
    let W := mpMaxNorm γMax τ
    let C_m := mpMaxStieltjes γMin τ
    let c_m := mpMinStieltjes γMax τ
    let Ψ := mpControl 1 γ n w
    let V_bd := min ((n : ℝ) ^ (-τ)) ((n : ℝ) ^ (ε₀ + r_in) * Ψ ^ 2)
    let C_V2 : ℝ := γMax * W ^ 2 * (C_m + 3) + ((2 * q_FA + 3 : ℕ) : ℝ) * (c_m⁻¹ ^ 2 + 1)
    let C_W2 : ℝ := (c_m⁻¹ ^ 2 / γMin) * (C_m + 1) + 2 * W
    let C_tr : ℝ := (2 / c_m) * ((c_m⁻¹ ^ 2 / γMin) * (C_m + 1) + W)
    (∀ a : Fin p, c_m / 2 ≤ ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a)‖ ∧
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a)‖ ≤ 2 * C_m) ∧
    (∀ T : Finset (Fin p), T.card ≤ 2 * q_FA → ∀ i ∉ T,
      ((n : ℝ) ^ 2)⁻¹ * ∑ μ : Fin n, ∑ ν' : Fin n,
        ‖linearizedResolvent (zeroRows (Matrix.of X) (insert i T)) w
          (Sum.inr μ) (Sum.inr ν')‖ ^ 2 ≤ C_V2 * V_bd) ∧
    (∀ i j : Fin p, i ≠ j →
      ((n : ℝ) * w.im)⁻¹ *
        (w * linearizedResolvent (zeroRows (Matrix.of X) {i}) w
          (Sum.inl j) (Sum.inl j)).im ≤ C_W2 * V_bd) ∧
    (∀ i : Fin p,
      ‖((n : ℂ)⁻¹) * ∑ μ : Fin n,
        (linearizedResolvent (Matrix.of X) w (Sum.inr μ) (Sum.inr μ) -
          linearizedResolvent (zeroRows (Matrix.of X) {i}) w (Sum.inr μ) (Sum.inr μ))‖ ≤
        C_tr * V_bd) := by
  intro γ W C_m c_m Ψ V_bd C_V2 C_W2 C_tr
  set Θ_in := min ((n : ℝ) ^ (-τ / 8)) ((n : ℝ) ^ (ε₀ + r_in) * Ψ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hγ : 0 < γ := hγMin.trans_le hγ_lo
  have hγMax : 0 < γMax := hγ.trans_le hγ_hi
  have hw_im : 0 < w.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hη_lo
  have hW_pos : 0 < W := mpMaxNorm_pos hγMax hτ.1
  have hCm_pos : 0 < C_m := mpMaxStieltjes_pos hγMin hτ.1
  have hcm_pos : 0 < c_m := mpMinStieltjes_pos hγMax hτ.1
  have hdom := mpDomainBounds hγMin hγ_lo hγ_hi hτ hn hw_im hw_lo hw_hi
  have hp_le : (p : ℝ) ≤ γMax * n := (div_le_iff₀ hn_pos).mp hγ_hi
  have hΨ_pos : 0 < Ψ := lt_of_lt_of_le (by positivity) hdom.2.2.2.2.2.2.1
  have hΘ_nn : 0 ≤ Θ_in := le_min (Real.rpow_nonneg hn_pos.le _) (by positivity)
  have hΘ_le_τ : Θ_in ≤ (n : ℝ) ^ (-τ / 8) := min_le_left _ _
  have hΘ_le_Ψ : Θ_in ≤ (n : ℝ) ^ (ε₀ + r_in) * Ψ := min_le_right _ _
  have hΘ_le1 : Θ_in ≤ 1 := hΘ_le_τ.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith [hτ.1]))
  have hn_er_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (ε₀ + r_in) := Real.one_le_rpow hn_ge1 (by linarith)
  have hΘ_le_cm : Θ_in ≤ c_m / 2 := by
    have h1 : (1 : ℝ) ≤ ((2 * q_FA + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * q_FA + 1)
    have h2 : (n : ℝ) ^ (-τ / 8) ≤ 8 * ((2 * q_FA + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-τ / 8) :=
      le_mul_of_one_le_left (Real.rpow_nonneg hn_pos.le _) (by linarith)
    linarith
  have hdiag_bd (a : Fin p) :
      c_m / 2 ≤ ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a)‖ ∧
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a)‖ ≤ 2 * C_m := by
    have ha := hgood a a; simp only [↓reduceIte] at ha
    have hcm_le_Cm : c_m ≤ C_m := hdom.2.1.trans hdom.1
    refine ⟨?_, ?_⟩
    · have htri := norm_sub_norm_le (mpStieltjesScaled 1 γ w)
        (mpStieltjesScaled 1 γ w - linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a))
      rw [sub_sub_cancel, norm_sub_rev] at htri; linarith [hdom.2.1]
    · have htri := norm_add_le
        (linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a) - mpStieltjesScaled 1 γ w)
        (mpStieltjesScaled 1 γ w)
      rw [sub_add_cancel] at htri; linarith [hdom.1]
  have hminor (S : Finset (Fin p)) (hS : S.card ≤ 2 * q_FA + 1) :
      ∀ a : Fin p, a ∉ S →
        ‖linearizedResolvent (zeroRows (Matrix.of X) S) w (Sum.inl a) (Sum.inl a) -
          mpStieltjesScaled 1 γ w‖ ≤ 2 * Θ_in := by
    have hmin := linearizedResolvent_zeroRows_inl_bounds_of_good (Matrix.of X) hw_im.ne'
      (c₁ := c_m / 4) (Φ_o := Θ_in) (m := 2 * q_FA + 1) (by positivity) hΘ_nn (by omega)
      ((mul_le_mul_of_nonneg_left hΘ_le_τ (by positivity)).trans hsmall_m)
      (fun a ↦ by linarith [(hdiag_bd a).1])
      (fun a b hab ↦ by simpa only [hab, ↓reduceIte, sub_zero] using hgood a b) S hS
    intro a ha
    have h1 := hmin.2 a ha
    have hfrac : (S.card : ℝ) / ((2 * q_FA + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast hS)
    have h2 : ‖linearizedResolvent (zeroRows (Matrix.of X) S) w (Sum.inl a) (Sum.inl a) -
        linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a)‖ ≤ Θ_in :=
      h1.trans (mul_le_of_le_one_left hΘ_nn hfrac)
    have h3 : ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a) -
        mpStieltjesScaled 1 γ w‖ ≤ Θ_in := by simpa only [↓reduceIte] using hgood a a
    have htri := norm_add_le
      (linearizedResolvent (zeroRows (Matrix.of X) S) w (Sum.inl a) (Sum.inl a) -
        linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a))
      (linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a) - mpStieltjesScaled 1 γ w)
    rw [sub_add_sub_cancel] at htri; linarith
  have hnη_ge : (n : ℝ) ^ τ ≤ (n : ℝ) * w.im := by
    calc (n : ℝ) ^ τ = (n : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) + τ)) := by congr 1; ring
      _ = (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) + τ) := by rw [Real.rpow_add hn_pos, Real.rpow_one]
      _ ≤ (n : ℝ) * w.im := mul_le_mul_of_nonneg_left hη_lo hn_pos.le
  have hinv_le_τ : ((n : ℝ) * w.im)⁻¹ ≤ (n : ℝ) ^ (-τ) := by
    rw [Real.rpow_neg hn_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos τ) hnη_ge
  have hinvn_le_τ : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-τ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hτ.2])
  have hinvn_le_Ψ2 : (n : ℝ)⁻¹ ≤ c_m⁻¹ ^ 2 * Ψ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hdom.2.2.2.2.2.1 2
    rw [div_pow, Real.sq_sqrt hn_pos.le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg c_m⁻¹)
    have hlhs : c_m⁻¹ ^ 2 * (c_m ^ 2 / (n : ℝ)) = (n : ℝ)⁻¹ := by
      field_simp [hcm_pos.ne', hn_pos.ne']
    linarith
  have hm_im_div_le_Ψ2 : (mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im) ≤ Ψ ^ 2 := by
    have h1 : Real.sqrt ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) ≤ Ψ := by
      dsimp only [Ψ]; rw [mpControl_def]; linarith [inv_nonneg.mpr (mul_pos hn_pos hw_im).le]
    have hnn : 0 ≤ (mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im) :=
      div_nonneg (im_mpStieltjesScaled_pos one_pos hw_im).le (mul_pos hn_pos hw_im).le
    calc _ = Real.sqrt ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) ^ 2 :=
          (Real.sq_sqrt hnn).symm
      _ ≤ Ψ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hm_im_le_Cm : (mpStieltjesScaled 1 γ w).im ≤ C_m :=
    (Complex.im_le_norm _).trans hdom.1
  have hm_div_le_Cm1 : (mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im) ≤ (C_m + 1) * V_bd := by
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ C_m + 1)]
    refine le_min ?_ ?_
    · rw [div_eq_mul_inv]
      exact mul_le_mul (by linarith) hinv_le_τ (by positivity) (by positivity)
    · exact (hm_im_div_le_Ψ2.trans (le_mul_of_one_le_left (sq_nonneg _) hn_er_ge1)).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
  have hΘ_div_le_V : Θ_in / ((n : ℝ) * w.im) ≤ V_bd := by
    refine le_min ?_ ?_
    · rw [div_eq_mul_inv]
      exact (mul_le_mul hΘ_le1 hinv_le_τ (by positivity) zero_le_one).trans_eq (one_mul _)
    · rw [div_eq_mul_inv]
      exact (mul_le_mul hΘ_le_Ψ hdom.2.2.2.2.2.2.1 (by positivity) (by positivity)).trans_eq
        (by ring)
  refine ⟨hdiag_bd, fun T hT i hi ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · set S := insert i T
    have hScard : S.card ≤ 2 * q_FA + 1 := by
      rw [Finset.card_insert_of_notMem hi]; omega
    rw [sum_norm_linearizedResolvent_inr_inr_sq_eq _ hw_im.ne']
    have hsplit : ∑ a : Fin p,
        (linearizedResolvent (zeroRows (Matrix.of X) S) w (Sum.inl a) (Sum.inl a)).im =
        (∑ a ∈ S,
          (linearizedResolvent (zeroRows (Matrix.of X) S) w (Sum.inl a) (Sum.inl a)).im) +
        (∑ a ∈ Finset.univ \ S,
          (linearizedResolvent (zeroRows (Matrix.of X) S) w (Sum.inl a) (Sum.inl a)).im) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
        (Finset.subset_univ S)]
    have hmem_sum : (‖w‖ ^ 2 / w.im) * ∑ a ∈ S,
        (linearizedResolvent (zeroRows (Matrix.of X) S) w (Sum.inl a) (Sum.inl a)).im =
        (S.card : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ a ∈ S, (‖w‖ ^ 2 / w.im) *
              (linearizedResolvent (zeroRows (Matrix.of X) S) w (Sum.inl a) (Sum.inl a)).im
          = ∑ _a ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun a ha ↦
              im_linearizedResolvent_zeroRows_inl_of_mem _ hw_im.ne' ha
        _ = (S.card : ℝ) := by simp
    rw [hsplit, mul_add (‖w‖ ^ 2 / w.im), hmem_sum]
    have hout_sum : ∑ a ∈ Finset.univ \ S,
        (linearizedResolvent (zeroRows (Matrix.of X) S) w (Sum.inl a) (Sum.inl a)).im ≤
        (p : ℝ) * ((mpStieltjesScaled 1 γ w).im + 2 * Θ_in) := by
      calc _ ≤ ∑ _a ∈ Finset.univ \ S, ((mpStieltjesScaled 1 γ w).im + 2 * Θ_in) := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
            have h1 := Complex.im_le_norm (linearizedResolvent (zeroRows (Matrix.of X) S) w
              (Sum.inl a) (Sum.inl a) - mpStieltjesScaled 1 γ w)
            rw [Complex.sub_im] at h1
            linarith [hminor S hScard a haS]
        _ ≤ (p : ℝ) * ((mpStieltjesScaled 1 γ w).im + 2 * Θ_in) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (add_nonneg
              (im_mpStieltjesScaled_pos one_pos hw_im).le (by linarith))
            exact_mod_cast (Finset.card_le_card (Finset.subset_univ _)).trans_eq
              (by simp : (Finset.univ : Finset (Fin p)).card = p)
    have hout_nn : 0 ≤ ∑ a ∈ Finset.univ \ S,
        (linearizedResolvent (zeroRows (Matrix.of X) S) w (Sum.inl a) (Sum.inl a)).im :=
      Finset.sum_nonneg fun a _ ↦ (im_linearizedResolvent_inl_pos _ hw_im a).le
    have hV_step : ((n : ℝ) ^ 2)⁻¹ * ((S.card : ℝ) +
        (‖w‖ ^ 2 / w.im) * ∑ a ∈ Finset.univ \ S,
          (linearizedResolvent (zeroRows (Matrix.of X) S) w (Sum.inl a) (Sum.inl a)).im +
        ((n : ℝ) - p)) ≤
        γMax * W ^ 2 * ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im) +
          2 * (Θ_in / ((n : ℝ) * w.im))) +
        ((2 * q_FA + 3 : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
      have hterm : (‖w‖ ^ 2 / w.im) * ∑ a ∈ Finset.univ \ S,
          (linearizedResolvent (zeroRows (Matrix.of X) S) w (Sum.inl a) (Sum.inl a)).im ≤
          (W ^ 2 / w.im) * ((γMax * n) * ((mpStieltjesScaled 1 γ w).im + 2 * Θ_in)) :=
        mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw_hi 2) hw_im.le)
          (hout_sum.trans (mul_le_mul_of_nonneg_right hp_le
            (add_nonneg (im_mpStieltjesScaled_pos one_pos hw_im).le (by linarith))))
          hout_nn (by positivity)
      have hS_le : (S.card : ℝ) + ((n : ℝ) - p) ≤ ((2 * q_FA + 3 : ℕ) : ℝ) * (n : ℝ) := by
        have h1 : (S.card : ℝ) ≤ ((2 * q_FA + 1 : ℕ) : ℝ) := by exact_mod_cast hScard
        have h2 : ((2 * q_FA + 1 : ℕ) : ℝ) ≤ ((2 * q_FA + 1 : ℕ) : ℝ) * (n : ℝ) :=
          le_mul_of_one_le_right (by positivity) hn_ge1
        have h3 : ((2 * q_FA + 1 : ℕ) : ℝ) + 1 ≤ ((2 * q_FA + 3 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) p]
      calc _ ≤ ((n : ℝ) ^ 2)⁻¹ * ((W ^ 2 / w.im) *
              ((γMax * n) * ((mpStieltjesScaled 1 γ w).im + 2 * Θ_in)) +
              ((2 * q_FA + 3 : ℕ) : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = γMax * W ^ 2 * ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im) +
              2 * (Θ_in / ((n : ℝ) * w.im))) + ((2 * q_FA + 3 : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
            field_simp [hn_pos.ne', hw_im.ne']
    have hinvn_le_V : (n : ℝ)⁻¹ ≤ (c_m⁻¹ ^ 2 + 1) * V_bd := by
      rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ c_m⁻¹ ^ 2 + 1)]
      refine le_min ?_ ?_
      · exact hinvn_le_τ.trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hn_pos.le _) (by linarith [sq_nonneg c_m⁻¹]))
      · have h1 : c_m⁻¹ ^ 2 * Ψ ^ 2 ≤ (c_m⁻¹ ^ 2 + 1) * Ψ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        exact hinvn_le_Ψ2.trans (h1.trans (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (sq_nonneg _) hn_er_ge1) (by positivity)))
    have hinner : (mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im) +
        2 * (Θ_in / ((n : ℝ) * w.im)) ≤ (C_m + 3) * V_bd := by linarith [hm_div_le_Cm1, hΘ_div_le_V]
    exact hV_step.trans ((add_le_add (mul_le_mul_of_nonneg_left hinner (by positivity))
      (mul_le_mul_of_nonneg_left hinvn_le_V (by positivity))).trans_eq (by dsimp only [C_V2]; ring))
  · have hj_not : j ∉ ({i} : Finset (Fin p)) := by simp [hij.symm]
    have hmin_j := hminor {i} (by simp) j hj_not
    have him_le : (w * linearizedResolvent (zeroRows (Matrix.of X) {i}) w
        (Sum.inl j) (Sum.inl j)).im ≤
        (c_m⁻¹ ^ 2 / γMin) * (mpStieltjesScaled 1 γ w).im + 2 * W * Θ_in := by
      have hnorm : ‖w * (linearizedResolvent (zeroRows (Matrix.of X) {i}) w
          (Sum.inl j) (Sum.inl j) - mpStieltjesScaled 1 γ w)‖ ≤ 2 * W * Θ_in := by
        rw [norm_mul]
        exact (mul_le_mul hw_hi hmin_j (norm_nonneg _) hW_pos.le).trans_eq (by ring)
      have hsub := (Complex.im_le_norm (w * (linearizedResolvent (zeroRows (Matrix.of X) {i}) w
        (Sum.inl j) (Sum.inl j) - mpStieltjesScaled 1 γ w))).trans hnorm
      rw [mul_sub, Complex.sub_im] at hsub
      have hwm : (w * mpStieltjesScaled 1 γ w).im ≤
          c_m⁻¹ ^ 2 / γMin * (mpStieltjesScaled 1 γ w).im := hdom.2.2.2.2.1
      linarith [hwm, hsub]
    have hstep : ((n : ℝ) * w.im)⁻¹ * (w * linearizedResolvent (zeroRows (Matrix.of X) {i}) w
        (Sum.inl j) (Sum.inl j)).im ≤
        (c_m⁻¹ ^ 2 / γMin) * ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) +
          2 * W * (Θ_in / ((n : ℝ) * w.im)) :=
      (mul_le_mul_of_nonneg_left him_le (inv_nonneg.mpr (mul_pos hn_pos hw_im).le)).trans_eq
        (by ring)
    exact hstep.trans ((add_le_add (mul_le_mul_of_nonneg_left hm_div_le_Cm1 (by positivity))
      (mul_le_mul_of_nonneg_left hΘ_div_le_V (by positivity))).trans_eq
      (by dsimp only [C_W2]; ring))
  · have hward := norm_avg_trace_inr_sub_zeroRows_le_im_div_norm hn (Matrix.of X) hw_im i
    have hi_diff : ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) -
        mpStieltjesScaled 1 γ w‖ ≤ Θ_in := by simpa only [↓reduceIte] using hgood i i
    have him_le : (w * linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i)).im ≤
        (c_m⁻¹ ^ 2 / γMin) * (mpStieltjesScaled 1 γ w).im + W * Θ_in := by
      have hnorm : ‖w * (linearizedResolvent (Matrix.of X) w
          (Sum.inl i) (Sum.inl i) - mpStieltjesScaled 1 γ w)‖ ≤ W * Θ_in := by
        rw [norm_mul]; exact mul_le_mul hw_hi hi_diff (norm_nonneg _) hW_pos.le
      have hsub := (Complex.im_le_norm (w * (linearizedResolvent (Matrix.of X) w
        (Sum.inl i) (Sum.inl i) - mpStieltjesScaled 1 γ w))).trans hnorm
      rw [mul_sub, Complex.sub_im] at hsub
      have hwm : (w * mpStieltjesScaled 1 γ w).im ≤
          c_m⁻¹ ^ 2 / γMin * (mpStieltjesScaled 1 γ w).im := hdom.2.2.2.2.1
      linarith [hwm, hsub]
    have him_nn : 0 ≤ (w * linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i)).im := by
      rw [linearizedResolvent_inl_inl _ hw_im.ne']
      exact im_mul_sampleCovResolvent_self_nonneg _ hw_im i
    have hstep : (w * linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i)).im /
        ((n : ℝ) * w.im * ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i)‖) ≤
        (2 / c_m) * ((c_m⁻¹ ^ 2 / γMin) * ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) +
          W * (Θ_in / ((n : ℝ) * w.im))) := by
      have hden : (n : ℝ) * w.im * (c_m / 2) ≤
          (n : ℝ) * w.im * ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i)‖ :=
        mul_le_mul_of_nonneg_left (hdiag_bd i).1 (mul_pos hn_pos hw_im).le
      calc _ ≤ ((c_m⁻¹ ^ 2 / γMin) * (mpStieltjesScaled 1 γ w).im + W * Θ_in) /
              ((n : ℝ) * w.im * (c_m / 2)) :=
            div_le_div₀ (by linarith) him_le (by positivity) hden
        _ = (2 / c_m) * ((c_m⁻¹ ^ 2 / γMin) * ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) +
              W * (Θ_in / ((n : ℝ) * w.im))) := by field_simp [hcm_pos.ne', hn_pos.ne', hw_im.ne']
    have hinner : (c_m⁻¹ ^ 2 / γMin) * ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) +
        W * (Θ_in / ((n : ℝ) * w.im)) ≤ ((c_m⁻¹ ^ 2 / γMin) * (C_m + 1) + W) * V_bd :=
      (add_le_add (mul_le_mul_of_nonneg_left hm_div_le_Cm1 (by positivity))
        (mul_le_mul_of_nonneg_left hΘ_div_le_V hW_pos.le)).trans_eq (by ring)
    exact (hward.trans hstep).trans
      ((mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by dsimp only [C_tr]; ring))

/-- Integrability of `‖p⁻¹ ∑ i, centeredRowQuadForm ∅ w i X‖ ^ (2 * q)` on `Measure.pi`. -/
private lemma integrable_norm_avg_centeredRowQuadForm_pow {p n q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')]
    (hmean : ∀ i μ', ∫ z, z ∂(ν i μ') = 0)
    (hvar : ∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹)
    (hmom2 : ∀ i μ', Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (ν i μ'))
    {w : ℂ} (hw : w.im ≠ 0)
    (hmem : ∀ i : Fin p, MemLp (fun Y : Fin p → Fin n → ℂ ↦
      (linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl i))⁻¹)
      ((2 * q : ℕ) : ℝ≥0∞) (Measure.pi (entryRowMeasure ν))) :
    Integrable (fun X : Fin p → Fin n → ℂ ↦
      ‖((p : ℂ)⁻¹) * ∑ i : Fin p, centeredRowQuadForm ∅ w i X‖ ^ (2 * q))
      (Measure.pi (entryRowMeasure ν)) := by
  set P := Measure.pi (entryRowMeasure ν)
  have h1 (i : Fin p) : Integrable (fun X ↦ ‖centeredRowQuadForm ∅ w i X‖ ^ (2 * q)) P := by
    have hr := (integral_norm_rowFluct_pow_le (entryRowMeasure ν) i (by omega) (hmem i)).1
    have heq : (fun X ↦ ‖centeredRowQuadForm ∅ w i X‖ ^ (2 * q)) =
        fun X ↦ ‖bbpRFlct (entryRowMeasure ν) i (fun Y ↦
          (linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl i))⁻¹) X‖ ^ (2 * q) := by
      ext X
      have h := rowFluct_inv_diag_eq_neg_centeredRowQuadForm ν hmean hvar hmom2 hw ∅
        (Finset.notMem_empty i) X
      simp only [zeroRows_empty] at h; rw [h, norm_neg]
    rwa [heq]
  have hcont : Continuous (fun X : Fin p → Fin n → ℂ ↦
      ‖((p : ℂ)⁻¹) * ∑ i : Fin p, centeredRowQuadForm ∅ w i X‖ ^ (2 * q)) :=
    (continuous_const.mul (continuous_finset_sum_complex _ _ fun i _ ↦
      continuous_centeredRowQuadForm ∅ hw i)).norm.pow (2 * q)
  have hdom : Integrable (fun X ↦ ∑ i : Fin p, ‖centeredRowQuadForm ∅ w i X‖ ^ (2 * q)) P := by
    have haux (s : Finset (Fin p)) :
        Integrable (fun X ↦ ∑ i ∈ s, ‖centeredRowQuadForm ∅ w i X‖ ^ (2 * q)) P := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (h1 a).add ih
    exact haux Finset.univ
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all P fun X ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), norm_mul, norm_inv, Complex.norm_natCast]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hle_max : ‖∑ i : Fin p, centeredRowQuadForm ∅ w i X‖ ^ (2 * q) ≤
      ((p : ℝ) ^ (2 * q)) * ∑ i : Fin p, ‖centeredRowQuadForm ∅ w i X‖ ^ (2 * q) := by
    have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i ↦ ‖centeredRowQuadForm ∅ w i X‖) hne
    have h1le : ‖∑ i : Fin p, centeredRowQuadForm ∅ w i X‖ ≤
        (p : ℝ) * ‖centeredRowQuadForm ∅ w i₀ X‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin p, ‖centeredRowQuadForm ∅ w i X‖
          ≤ ∑ _i : Fin p, ‖centeredRowQuadForm ∅ w i₀ X‖ :=
            Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)
        _ = (p : ℝ) * ‖centeredRowQuadForm ∅ w i₀ X‖ := by simp
    calc ‖∑ i : Fin p, centeredRowQuadForm ∅ w i X‖ ^ (2 * q)
        ≤ ((p : ℝ) * ‖centeredRowQuadForm ∅ w i₀ X‖) ^ (2 * q) :=
          pow_le_pow_left₀ (norm_nonneg _) h1le _
      _ = (p : ℝ) ^ (2 * q) * ‖centeredRowQuadForm ∅ w i₀ X‖ ^ (2 * q) := mul_pow _ _ _
      _ ≤ (p : ℝ) ^ (2 * q) * ∑ i : Fin p, ‖centeredRowQuadForm ∅ w i X‖ ^ (2 * q) :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun i ↦ ‖centeredRowQuadForm ∅ w i X‖ ^ (2 * q))
              (fun i _ ↦ pow_nonneg (norm_nonneg _) _) (Finset.mem_univ i₀)) (by positivity)
  rw [mul_pow, inv_pow]
  calc ((p : ℝ) ^ (2 * q))⁻¹ * ‖∑ i : Fin p, centeredRowQuadForm ∅ w i X‖ ^ (2 * q)
      ≤ ((p : ℝ) ^ (2 * q))⁻¹ *
          ((p : ℝ) ^ (2 * q) * ∑ i : Fin p, ‖centeredRowQuadForm ∅ w i X‖ ^ (2 * q)) :=
        mul_le_mul_of_nonneg_left hle_max (by positivity)
    _ = ∑ i : Fin p, ‖centeredRowQuadForm ∅ w i X‖ ^ (2 * q) := by field_simp [hp_pos.ne']

/-- Algebraic bound crushing the `P.real Ξᶜ` tail term in
`integral_norm_avg_rowFluct_inv_diag_pow_le`. -/
private lemma strong_stage_fa_tail_le {n q_FA : ℕ} (hn : 1 ≤ n)
    {τ ε₀ r_in D_out W c_m M Ψ Φ₀ pXc : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hε₀ : 0 < ε₀) (hr_nn : 0 ≤ r_in) (hD_out : 0 < D_out)
    (hW : 0 < W) (hcm : 0 < c_m) (hM : 1 ≤ M) (hΨ_lb0 : c_m / Real.sqrt n ≤ Ψ)
    (hΦ_ge : c_m / Real.sqrt n ≤ Φ₀) (hΦ_half : 2 * Φ₀ ≤ 1)
    {w : ℂ} (hη_lo : (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ w.im) (hw_hi : ‖w‖ ≤ W)
    (hpXc : pXc ≤ 2 * (n : ℝ) ^ (-(4 * (q_FA : ℝ) ^ 2 + 14 * (q_FA : ℝ) + 2 * D_out + 20)))
    (hNd : (8 * (2 : ℝ) ^ (2 * q_FA) * (W + W * M) / (c_m ^ (2 * q_FA + 1))) ^ (2 * q_FA) *
      Real.sqrt 2 * (c_m⁻¹) ^ (4 * q_FA) * (n : ℝ) ^ (-(1 : ℝ)) ≤ 1) :
    let Bmom : ℝ := 2 * (‖w‖ + (‖w‖ / w.im) * M)
    (4 * (2 : ℝ) ^ (2 * q_FA) * Bmom / min Φ₀ ((2 * Φ₀) ^ (2 * q_FA + 1))) ^ (2 * q_FA) *
      Real.sqrt pXc * (max Φ₀ (2 * Φ₀)) ^ (2 * q_FA) ≤
    ((n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2) ^ (2 * q_FA) := by
  intro Bmom
  set D_in : ℝ := 4 * (q_FA : ℝ) ^ 2 + 14 * (q_FA : ℝ) + 2 * D_out + 20
  set C_tail : ℝ := 8 * (2 : ℝ) ^ (2 * q_FA) * (W + W * M) / (c_m ^ (2 * q_FA + 1))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw_im : 0 < w.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hη_lo
  have hM_nn : 0 ≤ M := by linarith
  have hΦ_pos : 0 < Φ₀ := lt_of_lt_of_le (by positivity) hΦ_ge
  have hBmom_le : Bmom ≤ 2 * (W + W * M) * n := by
    have hinv_im : w.im⁻¹ ≤ n := by
      have h1 : (n : ℝ)⁻¹ ≤ w.im :=
        (Real.rpow_neg_one n).symm.trans_le
          ((Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hτ.1])).trans hη_lo)
      calc w.im⁻¹ ≤ ((n : ℝ)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hn_pos) h1
        _ = n := inv_inv _
    have hterm1 : ‖w‖ ≤ W * n := hw_hi.trans (le_mul_of_one_le_right hW.le hn_ge1)
    have hterm2 : (‖w‖ / w.im) * M ≤ W * M * n := by
      rw [div_eq_mul_inv]
      have h1 := mul_le_mul hw_hi hinv_im (inv_nonneg.mpr hw_im.le) hW.le
      have h2 := mul_le_mul_of_nonneg_right h1 hM_nn
      exact h2.trans_eq (by ring)
    dsimp only [Bmom]; linarith [hterm1, hterm2]
  have hmin_ge : c_m ^ (2 * q_FA + 1) * (n : ℝ) ^ (-((q_FA : ℝ) + 1 / 2)) ≤
      min Φ₀ ((2 * Φ₀) ^ (2 * q_FA + 1)) := by
    have h1 : (c_m / Real.sqrt n) ^ (2 * q_FA + 1) =
        c_m ^ (2 * q_FA + 1) * (n : ℝ) ^ (-((q_FA : ℝ) + 1 / 2)) := by
      rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ _),
        ← Real.rpow_mul hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      congr 2; push_cast; ring
    rw [← h1]
    have hle1 : c_m / Real.sqrt n ≤ 1 := hΦ_ge.trans (by linarith [hΦ_half])
    refine le_min ?_ ?_
    · exact (pow_le_of_le_one (by positivity) hle1 (by omega)).trans hΦ_ge
    · exact pow_le_pow_left₀ (by positivity) (by linarith [hΦ_ge, hΦ_pos]) _
  have hfrac_le : 4 * (2 : ℝ) ^ (2 * q_FA) * Bmom / min Φ₀ ((2 * Φ₀) ^ (2 * q_FA + 1)) ≤
      C_tail * (n : ℝ) ^ ((q_FA : ℝ) + 3 / 2) := by
    have hnum : 4 * (2 : ℝ) ^ (2 * q_FA) * Bmom ≤
        8 * (2 : ℝ) ^ (2 * q_FA) * (W + W * M) * n := by
      have h := mul_le_mul_of_nonneg_left hBmom_le (by positivity : 0 ≤ 4 * (2 : ℝ) ^ (2 * q_FA))
      linarith
    calc _ ≤ (8 * (2 : ℝ) ^ (2 * q_FA) * (W + W * M) * n) /
            (c_m ^ (2 * q_FA + 1) * (n : ℝ) ^ (-((q_FA : ℝ) + 1 / 2))) :=
          div_le_div₀ (by positivity) hnum (by positivity) hmin_ge
      _ = C_tail * ((n : ℝ) / (n : ℝ) ^ (-((q_FA : ℝ) + 1 / 2))) := by
          dsimp only [C_tail]; ring
      _ = C_tail * (n : ℝ) ^ ((q_FA : ℝ) + 3 / 2) := by
          congr 1; rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg,
            ← Real.rpow_one_add' hn_pos.le (by positivity)]; congr 1; ring
  have hmax_le1 : (max Φ₀ (2 * Φ₀)) ^ (2 * q_FA) ≤ 1 :=
    pow_le_one₀ (by positivity) (max_le (by linarith) hΦ_half)
  have hsqrt_le : Real.sqrt pXc ≤ Real.sqrt 2 * (n : ℝ) ^ (-D_in / 2) := by
    calc Real.sqrt pXc ≤ Real.sqrt (2 * (n : ℝ) ^ (-D_in)) := Real.sqrt_le_sqrt hpXc
      _ = Real.sqrt 2 * Real.sqrt ((n : ℝ) ^ (-D_in)) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * (n : ℝ) ^ (-D_in / 2) := by
          congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hΨ_lb : (c_m ^ (4 * q_FA)) * (n : ℝ) ^ (-(2 * (q_FA : ℝ))) ≤
      ((n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2) ^ (2 * q_FA) := by
    have h1 : c_m ^ 2 * (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hΨ_lb0 2
      rw [div_pow, Real.sq_sqrt hn_pos.le, div_eq_mul_inv] at hsq
      exact hsq.trans (le_mul_of_one_le_left (sq_nonneg _)
        (Real.one_le_rpow hn_ge1 (by linarith)))
    have h2 := pow_le_pow_left₀ (by positivity) h1 (2 * q_FA)
    rw [mul_pow, ← pow_mul, show 2 * (2 * q_FA) = 4 * q_FA by ring,
      ← Real.rpow_neg_one, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ))),
      ← Real.rpow_mul hn_pos.le] at h2
    simpa only [Nat.cast_mul, Nat.cast_ofNat, neg_one_mul] using h2
  have hCtail_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
  have hpow_comb : ((n : ℝ) ^ ((q_FA : ℝ) + 3 / 2)) ^ (2 * q_FA) * (n : ℝ) ^ (-D_in / 2) ≤
      (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(2 * (q_FA : ℝ))) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
    dsimp only [D_in]; push_cast; nlinarith
  have hBmom_nn : 0 ≤ Bmom := by dsimp only [Bmom]; positivity
  calc _ ≤ (C_tail * (n : ℝ) ^ ((q_FA : ℝ) + 3 / 2)) ^ (2 * q_FA) *
          (Real.sqrt 2 * (n : ℝ) ^ (-D_in / 2)) * 1 :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hfrac_le _) hsqrt_le
          (Real.sqrt_nonneg _) (by positivity)) hmax_le1 (by positivity) (by positivity)
    _ = C_tail ^ (2 * q_FA) * Real.sqrt 2 *
          (((n : ℝ) ^ ((q_FA : ℝ) + 3 / 2)) ^ (2 * q_FA) * (n : ℝ) ^ (-D_in / 2)) := by
        rw [mul_pow]; ring
    _ ≤ C_tail ^ (2 * q_FA) * Real.sqrt 2 *
          ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(2 * (q_FA : ℝ)))) :=
        mul_le_mul_of_nonneg_left hpow_comb (by positivity)
    _ = (C_tail ^ (2 * q_FA) * Real.sqrt 2 * (c_m⁻¹) ^ (4 * q_FA) * (n : ℝ) ^ (-(1 : ℝ))) *
          (c_m ^ (4 * q_FA) * (n : ℝ) ^ (-(2 * (q_FA : ℝ)))) := by
        rw [inv_pow]; field_simp [hcm.ne']
    _ ≤ 1 * (c_m ^ (4 * q_FA) * (n : ℝ) ^ (-(2 * (q_FA : ℝ)))) :=
        mul_le_mul_of_nonneg_right hNd (by positivity)
    _ ≤ ((n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2) ^ (2 * q_FA) := by
        rw [one_mul]; exact hΨ_lb

/-- Algebraic bound on the `M_base` term in `integral_norm_avg_rowFluct_inv_diag_pow_le`. -/
private lemma strong_stage_mbase_le {p n : ℕ} (hn : 1 ≤ n)
    {γMin ε₀ r_in c_m Ψ Φ₀ : ℝ} (hγMin : 0 < γMin) (hγ_lo : γMin ≤ (p : ℝ) / n)
    (hε₀ : 0 < ε₀) (hr_nn : 0 ≤ r_in) (hcm : 0 < c_m) (hΨ_lb : c_m / Real.sqrt n ≤ Ψ)
    (hΦ_pos : 0 < Φ₀) (hΦ_le : Φ₀ ≤ (n : ℝ) ^ (5 * ε₀ / 8 + r_in / 2) * Ψ) :
    max (max ((Real.sqrt p)⁻¹ * Φ₀) ((Real.sqrt p)⁻¹ * (2 * Φ₀)))
      (max (Φ₀ * (2 * Φ₀)) ((2 * Φ₀) ^ 2)) ≤
    max (2 / (Real.sqrt γMin * c_m)) 4 * (n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2 := by
  set C_base : ℝ := max (2 / (Real.sqrt γMin * c_m)) 4
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hΨ_pos : 0 < Ψ := lt_of_lt_of_le (by positivity) hΨ_lb
  have hsqrtp : (Real.sqrt p)⁻¹ ≤ (Real.sqrt γMin * c_m)⁻¹ * Ψ := by
    have hp_ge : γMin * n ≤ p := (le_div_iff₀ hn_pos).mp hγ_lo
    have h1 : Real.sqrt γMin * Real.sqrt n ≤ Real.sqrt p := by
      rw [← Real.sqrt_mul hγMin.le]; exact Real.sqrt_le_sqrt hp_ge
    have h2 : (Real.sqrt p)⁻¹ ≤ (Real.sqrt γMin)⁻¹ * (Real.sqrt n)⁻¹ := by
      rw [← mul_inv]; exact inv_anti₀ (by positivity) h1
    have h3 : (Real.sqrt n)⁻¹ ≤ c_m⁻¹ * Ψ := by
      have h := mul_le_mul_of_nonneg_left hΨ_lb (inv_nonneg.mpr hcm.le)
      have : c_m⁻¹ * (c_m / Real.sqrt n) = (Real.sqrt n)⁻¹ := by field_simp [hcm.ne']
      linarith
    calc (Real.sqrt p)⁻¹ ≤ (Real.sqrt γMin)⁻¹ * (c_m⁻¹ * Ψ) :=
          h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = (Real.sqrt γMin * c_m)⁻¹ * Ψ := by rw [mul_inv]; ring
  have hpow_le : (n : ℝ) ^ (5 * ε₀ / 8 + r_in / 2) ≤ (n : ℝ) ^ (5 * ε₀ / 4 + r_in) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hPhi_sq : Φ₀ ^ 2 ≤ (n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2 := by
    calc Φ₀ ^ 2 ≤ ((n : ℝ) ^ (5 * ε₀ / 8 + r_in / 2) * Ψ) ^ 2 :=
          pow_le_pow_left₀ hΦ_pos.le hΦ_le 2
      _ = (n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
          congr 2; push_cast; ring
  have hC1 : 2 / (Real.sqrt γMin * c_m) ≤ C_base := le_max_left _ _
  have hC2 : 4 ≤ C_base := le_max_right _ _
  have ht1 : (Real.sqrt p)⁻¹ * (2 * Φ₀) ≤ C_base * (n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2 := by
    calc (Real.sqrt p)⁻¹ * (2 * Φ₀)
        ≤ ((Real.sqrt γMin * c_m)⁻¹ * Ψ) * (2 * ((n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ)) :=
          mul_le_mul hsqrtp (mul_le_mul_of_nonneg_left
            (hΦ_le.trans (mul_le_mul_of_nonneg_right hpow_le hΨ_pos.le)) (by norm_num))
            (by positivity) (by positivity)
      _ = (2 / (Real.sqrt γMin * c_m)) * (n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2 := by ring
      _ ≤ C_base * (n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (by positivity))
            (sq_nonneg _)
  have ht2 : (2 * Φ₀) ^ 2 ≤ C_base * (n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2 := by
    calc (2 * Φ₀) ^ 2 = 4 * Φ₀ ^ 2 := by ring
      _ ≤ C_base * ((n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2) :=
          mul_le_mul hC2 hPhi_sq (sq_nonneg _) (by positivity)
      _ = C_base * (n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2 := by ring
  refine max_le (max_le ?_ ht1) (max_le ?_ ht2)
  · exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans ht1
  · exact ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq
      (sq (2 * Φ₀)).symm).trans ht2

/-- Deterministic minor diagonal lower bound and off-diagonal upper bound on `Ξ`. -/
private lemma strong_stage_xi_minor_bounds {p n q_FA : ℕ} (hn : 1 ≤ n)
    {γMin γMax τ ε₀ r_in : ℝ} (hγMin : 0 < γMin) (hγ_lo : γMin ≤ (p : ℝ) / n)
    (hγ_hi : (p : ℝ) / n ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ τ / 32) (hr_nn : 0 ≤ r_in)
    {w : ℂ} (hη_lo : (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ w.im)
    (hw_lo : τ ≤ ‖w‖) (hw_hi : ‖w‖ ≤ mpMaxNorm γMax τ)
    (hsmall_m : 8 * ((2 * q_FA + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-τ / 8) ≤ mpMinStieltjes γMax τ / 4)
    (X : Fin p → Fin n → ℂ)
    (hgood : ∀ a b : Fin p,
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl b) -
        (if a = b then mpStieltjesScaled 1 ((p : ℝ) / n) w else 0)‖ ≤
        min ((n : ℝ) ^ (-τ / 8)) ((n : ℝ) ^ (ε₀ + r_in) * mpControl 1 ((p : ℝ) / n) n w))
    (hoff : ∀ a b : Fin p, a ≠ b →
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl b)‖ ≤
        (n : ℝ) ^ (ε₀ / 8) * min ((n : ℝ) ^ (-τ / 2))
          ((n : ℝ) ^ ((ε₀ + r_in) / 2) * mpControl 1 ((p : ℝ) / n) n w)) :
    let Φ₀ := (n : ℝ) ^ (ε₀ / 8) * min ((n : ℝ) ^ (-τ / 2))
      ((n : ℝ) ^ ((ε₀ + r_in) / 2) * mpControl 1 ((p : ℝ) / n) n w)
    (∀ T : Finset (Fin p), T.card ≤ 2 * q_FA → ∀ k ∉ T,
      mpMinStieltjes γMax τ / 4 ≤
        ‖linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl k) (Sum.inl k)‖) ∧
    (∀ T : Finset (Fin p), T.card ≤ 2 * q_FA → ∀ a b : Fin p, a ≠ b → a ∉ T → b ∉ T →
      ‖linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl a) (Sum.inl b)‖ ≤ 2 * Φ₀) := by
  intro Φ₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hγMax : 0 < γMax := hγMin.trans_le (hγ_lo.trans hγ_hi)
  have hw_im : 0 < w.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hη_lo
  have hcm_pos : 0 < mpMinStieltjes γMax τ := mpMinStieltjes_pos hγMax hτ.1
  have hvb := strong_stage_var_and_trace_bounds hn hγMin hγ_lo hγ_hi hτ hε₀ hr_nn
    hη_lo hw_lo hw_hi hsmall_m X hgood
  have hΦ_nn : 0 ≤ Φ₀ := by
    have hΨ_nn : 0 ≤ mpControl 1 ((p : ℝ) / n) n w := by rw [mpControl_def]; positivity
    exact mul_nonneg (Real.rpow_nonneg hn_pos.le _)
      (le_min (Real.rpow_nonneg hn_pos.le _) (mul_nonneg (Real.rpow_nonneg hn_pos.le _) hΨ_nn))
  have hΦ_le_τ8 : Φ₀ ≤ (n : ℝ) ^ (-τ / 8) := by
    dsimp only [Φ₀]
    calc _ ≤ (n : ℝ) ^ (ε₀ / 8) * (n : ℝ) ^ (-τ / 2) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (ε₀ / 8 + -τ / 2) := (Real.rpow_add hn_pos _ _).symm
      _ ≤ (n : ℝ) ^ (-τ / 8) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hε₀_le])
  have hmin_all (T : Finset (Fin p)) (hT : T.card ≤ 2 * q_FA) :=
    linearizedResolvent_zeroRows_inl_bounds_of_good (Matrix.of X) hw_im.ne'
      (c₁ := mpMinStieltjes γMax τ / 4) (Φ_o := Φ₀) (m := 2 * q_FA + 1) (by positivity) hΦ_nn
      (by omega) ((mul_le_mul_of_nonneg_left hΦ_le_τ8 (by positivity)).trans hsmall_m)
      (fun a ↦ by linarith [(hvb.1 a).1]) hoff T (by omega)
  refine ⟨fun T hT k hk ↦ ?_, fun T hT a b hab ha hb ↦ ?_⟩
  · have hfrac : (T.card : ℝ) / ((2 * q_FA + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : T.card ≤ 2 * q_FA + 1))
    have h8 : (1 : ℝ) ≤ 8 * ((2 * q_FA + 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((2 * q_FA + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 * q_FA + 1)
      linarith
    have hΦ_le_c1 : Φ₀ ≤ mpMinStieltjes γMax τ / 4 :=
      hΦ_le_τ8.trans ((le_mul_of_one_le_left (Real.rpow_nonneg hn_pos.le _) h8).trans hsmall_m)
    have hdiff : ‖linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl k) (Sum.inl k) -
        linearizedResolvent (Matrix.of X) w (Sum.inl k) (Sum.inl k)‖ ≤
        mpMinStieltjes γMax τ / 4 :=
      ((hmin_all T hT).2 k hk).trans ((mul_le_of_le_one_left hΦ_nn hfrac).trans hΦ_le_c1)
    have htri := norm_sub_norm_le (linearizedResolvent (Matrix.of X) w (Sum.inl k) (Sum.inl k))
      (linearizedResolvent (Matrix.of X) w (Sum.inl k) (Sum.inl k) -
        linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl k) (Sum.inl k))
    rw [sub_sub_cancel, norm_sub_rev] at htri
    linarith [(hvb.1 k).1]
  · have hfrac : (T.card : ℝ) / ((2 * q_FA + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : T.card ≤ 2 * q_FA + 1))
    exact ((hmin_all T hT).1 a b ha hb hab).trans (mul_le_mul_of_nonneg_right (by linarith) hΦ_nn)

/-- Single-point fluctuation-averaging + LD tail bound for Phase 2:
given that `G_in(w)` fails with probability `≤ n ^ (-D_in)`, proves that the combined bad event
(`‖p⁻¹ ∑ Z_i‖ > n ^ (3 ε₀ / 2 + r_in) * Ψ²` or `∃ i, ‖Z_i‖ > Φ₀` or `∃ i ≠ j, ‖G_{ij}‖ > Φ₀`)
has probability `≤ n ^ (-(D_out + 6))`. -/
theorem strong_stage_point_prob {γMin γMax τ ε₀ r_in D_out : ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ τ / 32) (hr_nn : 0 ≤ r_in) (hD_out : 0 < D_out)
    (μ : ℕ → ℝ) :
    let q_FA : ℕ := Nat.ceil ((D_out + 10) / (ε₀ / 2)) + 1
    let D_in : ℝ := (4 * (q_FA : ℝ) ^ 2 + 14 * (q_FA : ℝ) + 2 * D_out + 20)
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ (n p : ℕ), N₁ ≤ n → 1 ≤ p →
      γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
      ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      ∀ {w : ℂ}, (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ w.im → τ ≤ ‖w‖ → ‖w‖ ≤ mpMaxNorm γMax τ →
      let P := Measure.pi (entryRowMeasure ν)
      let γ : ℝ := (p : ℝ) / n
      let Ψ := mpControl 1 γ n w
      let Θ_in := min ((n : ℝ) ^ (-τ / 8)) ((n : ℝ) ^ (ε₀ + r_in) * Ψ)
      let Φ₀ := (n : ℝ) ^ (ε₀ / 8) *
        min ((n : ℝ) ^ (-τ / 2)) ((n : ℝ) ^ ((ε₀ + r_in) / 2) * Ψ)
      P.real {X : Fin p → Fin n → ℂ | ∀ a b : Fin p,
        ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl b) -
          (if a = b then mpStieltjesScaled 1 γ w else 0)‖ ≤ Θ_in}ᶜ ≤ (n : ℝ) ^ (-D_in) →
      P.real {X : Fin p → Fin n → ℂ |
        (n : ℝ) ^ (3 * ε₀ / 2 + r_in) * Ψ ^ 2 <
          ‖((p : ℂ)⁻¹) * ∑ i : Fin p, centeredRowQuadForm ∅ w i X‖ ∨
        (∃ i : Fin p, Φ₀ < ‖centeredRowQuadForm ∅ w i X‖) ∨
        (∃ i j : Fin p, i ≠ j ∧
          Φ₀ < ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl j)‖)} ≤
        (n : ℝ) ^ (-(D_out + 6)) := by
  intro q_FA D_in
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  set W := mpMaxNorm γMax τ
  set C_m := mpMaxStieltjes γMin τ
  set c_m := mpMinStieltjes γMax τ
  have hW_pos : 0 < W := mpMaxNorm_pos hγMax hτ.1
  have hCm_pos : 0 < C_m := mpMaxStieltjes_pos hγMin hτ.1
  have hcm_pos : 0 < c_m := mpMinStieltjes_pos hγMax hτ.1
  have hq_FA : 1 ≤ q_FA := by omega
  have hqFA_exp : D_out + 10 ≤ (q_FA : ℝ) * (ε₀ / 2) := by
    have h1 : (D_out + 10) / (ε₀ / 2) ≤ (q_FA : ℝ) := by
      dsimp only [q_FA]; push_cast; linarith [Nat.le_ceil ((D_out + 10) / (ε₀ / 2))]
    exact (div_le_iff₀ (by linarith)).mp h1
  set q_LD : ℕ := Nat.ceil ((D_in + (2 * q_FA : ℝ) + 8) / (ε₀ / 4)) + 1
  have hq_LD : 1 ≤ q_LD := by omega
  have hqLD_exp : D_in + (2 * q_FA : ℝ) + 8 ≤ (q_LD : ℝ) * (ε₀ / 4) := by
    have h1 : (D_in + (2 * q_FA : ℝ) + 8) / (ε₀ / 4) ≤ (q_LD : ℝ) := by
      dsimp only [q_LD]; push_cast; linarith [Nat.le_ceil ((D_in + (2 * q_FA : ℝ) + 8) / (ε₀ / 4))]
    exact (div_le_iff₀ (by linarith)).mp h1
  set r_max : ℕ := max (8 * q_FA) (4 * q_LD)
  set M : ℝ := max 1 (Finset.sup' (Finset.Icc 1 r_max) ⟨1, by simp; omega⟩ μ)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_ge (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ r_max) : μ r ≤ M :=
    (Finset.le_sup' μ (Finset.mem_Icc.mpr ⟨hr1, hr2⟩)).trans (le_max_right _ _)
  set C_V2 : ℝ := γMax * W ^ 2 * (C_m + 3) + ((2 * q_FA + 3 : ℕ) : ℝ) * (c_m⁻¹ ^ 2 + 1)
  set C_W2 : ℝ := (c_m⁻¹ ^ 2 / γMin) * (C_m + 1) + 2 * W
  set C_qLD : ℝ := (2 : ℝ) ^ (2 * q_LD) *
    ((q_LD : ℝ) ^ (2 * q_LD) * ((2 : ℝ) ^ (2 * q_LD) * (M + 2)) ^ q_LD +
      (4 : ℝ) ^ (2 * q_LD) * ((q_LD : ℝ) ^ (2 * q_LD) * M ^ q_LD) ^ 2)
  set C_linLD : ℝ := (q_LD : ℝ) ^ (2 * q_LD) * M ^ q_LD
  set C_LD_tot : ℝ := (γMax + 1) ^ (2 * q_FA) * γMax * C_qLD * C_V2 ^ q_LD +
    γMax ^ 2 * C_linLD * ((2 * C_m) ^ 2 * C_W2) ^ q_LD
  set c₁ : ℝ := c_m / 4
  set C_FA : ℝ := (2 * q_FA + 1 : ℝ) ^ 2 * (2 * q_FA : ℝ) ^ (2 * q_FA) *
    (4 : ℝ) ^ (4 * q_FA ^ 2) * (2 * q_FA : ℝ) * (2 : ℝ) ^ (2 * q_FA + 1) *
    ((4 * max 1 c₁⁻¹) ^ (8 * q_FA ^ 2 + 4 * q_FA + 1)) ^ (2 * q_FA)
  set C_base : ℝ := max (2 / (Real.sqrt γMin * c_m)) 4
  set C_tail : ℝ := 8 * (2 : ℝ) ^ (2 * q_FA) * (W + W * M) / (c_m ^ (2 * q_FA + 1))
  obtain ⟨N_a, _, hN_a⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 8 * ((2 * q_FA + 1 : ℕ) : ℝ) / c₁) (α := τ / 8) (by linarith [hτ.1])
  obtain ⟨N_b, _, hN_b⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 2) (α := τ / 2 - ε₀ / 8) (by linarith [hτ.1, hε₀_le])
  obtain ⟨N_c, _, hN_c⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := C_LD_tot) (α := 1) one_pos
  obtain ⟨N_d, _, hN_d⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := C_tail ^ (2 * q_FA) * Real.sqrt 2 * (c_m⁻¹) ^ (4 * q_FA)) (α := 1) one_pos
  obtain ⟨N_e, _, hN_e⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 4 * (C_FA * (C_base ^ (2 * q_FA) + 1) + 1)) (α := 1) one_pos
  set N₁ : ℕ := max 2 (max (max (max N_a N_b) (max N_c N_d)) N_e)
  refine ⟨N₁, by omega, fun n p hn hp hγ_lo hγ_hi ν _ hmean hvar hmom w hη_lo hw_lo hw_hi ↦ ?_⟩
  intro P γ Ψ Θ_in Φ₀ hGin_prob
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp_le : (p : ℝ) ≤ γMax * n := (div_le_iff₀ hn_pos).mp hγ_hi
  have hw_im : 0 < w.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hη_lo
  have hdom := mpDomainBounds hγMin hγ_lo hγ_hi hτ hn1 hw_im hw_lo hw_hi
  have hΨ_pos : 0 < Ψ := lt_of_lt_of_le (by positivity) hdom.2.2.2.2.2.2.1
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hsmall_m : 8 * ((2 * q_FA + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-τ / 8) ≤ c₁ := by
    have h := hN_a n (by omega)
    rw [← neg_div, div_mul_eq_mul_div, div_le_one hc₁_pos] at h; exact h
  set V_bd := min ((n : ℝ) ^ (-τ)) ((n : ℝ) ^ (ε₀ + r_in) * Ψ ^ 2)
  have hV_bd_pos : 0 < V_bd := lt_min (Real.rpow_pos_of_pos hn_pos _) (by positivity)
  have hΦ₀_eq : Φ₀ = (n : ℝ) ^ (ε₀ / 8) * Real.sqrt V_bd := by
    dsimp only [Φ₀, V_bd]
    congr 1
    have hmin_sqrt : Real.sqrt (min ((n : ℝ) ^ (-τ)) ((n : ℝ) ^ (ε₀ + r_in) * Ψ ^ 2)) =
        min (Real.sqrt ((n : ℝ) ^ (-τ))) (Real.sqrt ((n : ℝ) ^ (ε₀ + r_in) * Ψ ^ 2)) := by
      rcases le_total ((n : ℝ) ^ (-τ)) ((n : ℝ) ^ (ε₀ + r_in) * Ψ ^ 2) with h | h
      · rw [min_eq_left h, min_eq_left (Real.sqrt_le_sqrt h)]
      · rw [min_eq_right h, min_eq_right (Real.sqrt_le_sqrt h)]
    rw [hmin_sqrt]
    congr 1
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    · rw [Real.sqrt_mul (Real.rpow_nonneg hn_pos.le _), Real.sqrt_sq hΨ_pos.le,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 2; ring
  have hΦ₀_pos : 0 < Φ₀ := by rw [hΦ₀_eq]; positivity
  have hΦ₀_le_half : 2 * Φ₀ ≤ 1 := by
    have h1 : Φ₀ ≤ (n : ℝ) ^ (-(τ / 2 - ε₀ / 8)) := by
      dsimp only [Φ₀]
      calc _ ≤ (n : ℝ) ^ (ε₀ / 8) * (n : ℝ) ^ (-τ / 2) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-(τ / 2 - ε₀ / 8)) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h2 := hN_b n (by omega)
    linarith
  have hΦ₀_ge_cm : c_m / Real.sqrt n ≤ Φ₀ := by
    have h1 : c_m / Real.sqrt n ≤ (n : ℝ) ^ (-τ / 2) := by
      have hcm_le1 : c_m ≤ 1 := by
        dsimp only [c_m]; rw [mpMinStieltjes_def]
        have hW1 := one_le_mpMaxNorm hγMax hτ.1
        have hsr := Real.sqrt_nonneg γMax
        exact (inv_le_one₀ (by linarith)).mpr (by linarith)
      have hinv : (Real.sqrt n)⁻¹ ≤ (n : ℝ) ^ (-τ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hτ.2])
      rw [div_eq_mul_inv]
      exact (mul_le_mul hcm_le1 hinv (by positivity) zero_le_one).trans_eq (one_mul _)
    have h2 : c_m / Real.sqrt n ≤ (n : ℝ) ^ ((ε₀ + r_in) / 2) * Ψ :=
      hdom.2.2.2.2.2.1.trans (le_mul_of_one_le_left hΨ_pos.le
        (Real.one_le_rpow hn_ge1 (by linarith)))
    dsimp only [Φ₀]
    exact (le_min h1 h2).trans (le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow hn_ge1 (by linarith)))
  -- Build measurable high-probability event `Ξ`
  let G_in : Set (Fin p → Fin n → ℂ) := {X | ∀ a b : Fin p,
    ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl b) -
      (if a = b then mpStieltjesScaled 1 γ w else 0)‖ ≤ Θ_in}
  let B_off (ij : Fin p × Fin p) : Set (Fin p → Fin n → ℂ) :=
    {X | X ∈ G_in ∧ ij.1 ≠ ij.2 ∧
      Φ₀ < ‖linearizedResolvent (Matrix.of X) w (Sum.inl ij.1) (Sum.inl ij.2)‖}
  let Tof (s : Fin (2 * q_FA) → Option (Fin p)) : Finset (Fin p) :=
    Finset.univ.biUnion fun r : Fin (2 * q_FA) ↦ (s r).toFinset
  let B_Z (si : (Fin (2 * q_FA) → Option (Fin p)) × Fin p) : Set (Fin p → Fin n → ℂ) :=
    {X | X ∈ G_in ∧ si.2 ∉ Tof si.1 ∧ Φ₀ < ‖centeredRowQuadForm (Tof si.1) w si.2 X‖}
  let Ξ : Set (Fin p → Fin n → ℂ) :=
    {X | X ∈ G_in ∧
      (∀ a b : Fin p, a ≠ b →
        ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl b)‖ ≤ Φ₀) ∧
      (∀ T : Finset (Fin p), T.card ≤ 2 * q_FA → ∀ i ∉ T,
        ‖centeredRowQuadForm T w i X‖ ≤ Φ₀)}
  have hΞ_meas : MeasurableSet Ξ := by
    have h1 : MeasurableSet G_in := by
      have heq : G_in = ⋂ a : Fin p, ⋂ b : Fin p,
          {X : Fin p → Fin n → ℂ |
            ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl b) -
              (if a = b then mpStieltjesScaled 1 γ w else 0)‖ ≤ Θ_in} := by ext X; simp [G_in]
      rw [heq]
      refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_
      have hc : Continuous (fun X : Fin p → Fin n → ℂ ↦
          linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl b)) := by
        simpa only [zeroRows_empty] using
          continuous_linearizedResolvent_entry (p := p) (n := n) hw_im.ne' ∅ (Sum.inl a) (Sum.inl b)
      exact (isClosed_le (hc.sub continuous_const).norm continuous_const).measurableSet
    have h2 : MeasurableSet {X : Fin p → Fin n → ℂ | ∀ a b : Fin p, a ≠ b →
        ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl b)‖ ≤ Φ₀} := by
      have heq : {X : Fin p → Fin n → ℂ | ∀ a b : Fin p, a ≠ b →
          ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl b)‖ ≤ Φ₀} =
          ⋂ a : Fin p, ⋂ b : Fin p, ⋂ (_ : a ≠ b),
            {X | ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl b)‖ ≤ Φ₀} := by
        ext X; simp
      rw [heq]
      refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
        MeasurableSet.iInter fun _ ↦ ?_
      have hc : Continuous (fun X : Fin p → Fin n → ℂ ↦
          linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl b)) := by
        simpa only [zeroRows_empty] using
          continuous_linearizedResolvent_entry (p := p) (n := n) hw_im.ne' ∅ (Sum.inl a) (Sum.inl b)
      exact (isClosed_le hc.norm continuous_const).measurableSet
    have h3 : MeasurableSet {X : Fin p → Fin n → ℂ | ∀ T : Finset (Fin p),
        T.card ≤ 2 * q_FA → ∀ i ∉ T, ‖centeredRowQuadForm T w i X‖ ≤ Φ₀} := by
      have heq : {X : Fin p → Fin n → ℂ | ∀ T : Finset (Fin p),
          T.card ≤ 2 * q_FA → ∀ i ∉ T, ‖centeredRowQuadForm T w i X‖ ≤ Φ₀} =
          ⋂ T : Finset (Fin p), ⋂ (_ : T.card ≤ 2 * q_FA), ⋂ i : Fin p, ⋂ (_ : i ∉ T),
            {X | ‖centeredRowQuadForm T w i X‖ ≤ Φ₀} := by ext X; simp
      rw [heq]
      exact MeasurableSet.iInter fun T ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
          isClosed_le (continuous_centeredRowQuadForm T hw_im.ne' i).norm
            continuous_const |>.measurableSet
    exact h1.inter (h2.inter h3)
  have hmom_all (i : Fin p) (μ' : Fin n) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ r_max) :
      Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
      ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ M :=
    ⟨(hmom i μ' r hr1).1, (hmom i μ' r hr1).2.trans (hM_ge r hr1 hr2)⟩
  have hM_nn : 0 ≤ M := by linarith
  have hCV2_nn : 0 ≤ C_V2 := by dsimp only [C_V2]; positivity
  have hCW2_nn : 0 ≤ C_W2 := by dsimp only [C_W2]; positivity
  have hCqLD_nn : 0 ≤ C_qLD := by dsimp only [C_qLD]; positivity
  have hClinLD_nn : 0 ≤ C_linLD := by dsimp only [C_linLD]; positivity
  have hBoff_le (ij : Fin p × Fin p) :
      P.real (B_off ij) ≤ C_linLD * ((2 * C_m) ^ 2 * C_W2) ^ q_LD /
        (n : ℝ) ^ ((q_LD : ℝ) * (ε₀ / 4)) := by
    by_cases hij : ij.1 = ij.2
    · have hemp : B_off ij = ∅ := by ext X; simp [B_off, hij]
      rw [hemp, measureReal_empty]; positivity
    · have hsub : B_off ij ⊆ {X |
          ‖linearizedResolvent (Matrix.of X) w (Sum.inl ij.1) (Sum.inl ij.1)‖ ≤ 2 * C_m ∧
          ((n : ℝ) * w.im)⁻¹ * (w * linearizedResolvent (zeroRows (Matrix.of X) {ij.1}) w
            (Sum.inl ij.2) (Sum.inl ij.2)).im ≤ C_W2 * V_bd ∧
          Φ₀ < ‖linearizedResolvent (Matrix.of X) w (Sum.inl ij.1) (Sum.inl ij.2)‖} := by
        intro X ⟨hX, _, hlt⟩
        have hvb := strong_stage_var_and_trace_bounds hn1 hγMin hγ_lo hγ_hi hτ hε₀ hr_nn
          hη_lo hw_lo hw_hi hsmall_m X hX
        exact ⟨(hvb.1 ij.1).2, hvb.2.2.1 ij.1 ij.2 hij, hlt⟩
      have hld := measureReal_offDiag_gt_of_var_le hn1 hq_LD ν hM_ge1 hmean
        (fun i μ' r hr1 hr2 ↦ hmom_all i μ' r hr1 (by omega))
        hw_im hij (by positivity : 0 < 2 * C_m)
        (mul_nonneg hCW2_nn hV_bd_pos.le) hΦ₀_pos
      refine (measureReal_mono hsub (measure_ne_top P _)).trans (hld.trans_eq ?_)
      have hrat : V_bd ^ q_LD / Φ₀ ^ (2 * q_LD) = ((n : ℝ) ^ ((q_LD : ℝ) * (ε₀ / 4)))⁻¹ := by
        rw [hΦ₀_eq, mul_pow, pow_mul (Real.sqrt V_bd) 2 q_LD, Real.sq_sqrt hV_bd_pos.le,
          ← Real.rpow_natCast ((n : ℝ) ^ (ε₀ / 8)), ← Real.rpow_mul hn_pos.le]
        have h1 : V_bd ^ q_LD / ((n : ℝ) ^ (ε₀ / 8 * ((2 * q_LD : ℕ) : ℝ)) * V_bd ^ q_LD) =
            ((n : ℝ) ^ (ε₀ / 8 * ((2 * q_LD : ℕ) : ℝ)))⁻¹ := by
          field_simp [(pow_pos hV_bd_pos q_LD).ne']
        rw [h1]; congr 2; push_cast; ring
      change C_linLD * ((2 * C_m) ^ 2 * (C_W2 * V_bd)) ^ q_LD / Φ₀ ^ (2 * q_LD) = _
      rw [← mul_assoc ((2 * C_m) ^ 2), mul_pow ((2 * C_m) ^ 2 * C_W2), ← mul_assoc,
        mul_div_assoc (C_linLD * ((2 * C_m) ^ 2 * C_W2) ^ q_LD), hrat, ← div_eq_mul_inv]
  have hBZ_le (si : (Fin (2 * q_FA) → Option (Fin p)) × Fin p) :
      P.real (B_Z si) ≤ C_qLD * C_V2 ^ q_LD / (n : ℝ) ^ ((q_LD : ℝ) * (ε₀ / 4)) := by
    by_cases hmem : si.2 ∈ Tof si.1
    · have hemp : B_Z si = ∅ := by ext X; simp [B_Z, hmem]
      rw [hemp, measureReal_empty]; positivity
    · have hcard : (Tof si.1).card ≤ 2 * q_FA := by
        calc (Tof si.1).card ≤ ∑ r : Fin (2 * q_FA), ((si.1 r).toFinset).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _r : Fin (2 * q_FA), 1 := Finset.sum_le_sum fun r _ ↦ by
              cases si.1 r <;> simp
          _ = 2 * q_FA := by simp
      have hsub : B_Z si ⊆ {X |
          ((n : ℝ) ^ 2)⁻¹ * ∑ μ : Fin n, ∑ ν' : Fin n,
            ‖linearizedResolvent (zeroRows (Matrix.of X) (insert si.2 (Tof si.1))) w
              (Sum.inr μ) (Sum.inr ν')‖ ^ 2 ≤ C_V2 * V_bd ∧
          Φ₀ < ‖centeredRowQuadForm (Tof si.1) w si.2 X‖} := by
        intro X ⟨hX, _, hlt⟩
        have hvb := strong_stage_var_and_trace_bounds hn1 hγMin hγ_lo hγ_hi hτ hε₀ hr_nn
          hη_lo hw_lo hw_hi hsmall_m X hX
        exact ⟨hvb.2.1 (Tof si.1) hcard si.2 hmem, hlt⟩
      have hld := measureReal_centeredRowQuadForm_gt_of_var_le hn1 hq_LD ν hM_ge1 hmean hvar
        (fun i μ' r hr1 hr2 ↦ hmom_all i μ' r hr1 (by omega))
        hw_im (Tof si.1) si.2 (mul_nonneg hCV2_nn hV_bd_pos.le) hΦ₀_pos
      refine (measureReal_mono hsub (measure_ne_top P _)).trans (hld.trans_eq ?_)
      have hrat : V_bd ^ q_LD / Φ₀ ^ (2 * q_LD) = ((n : ℝ) ^ ((q_LD : ℝ) * (ε₀ / 4)))⁻¹ := by
        rw [hΦ₀_eq, mul_pow, pow_mul (Real.sqrt V_bd) 2 q_LD, Real.sq_sqrt hV_bd_pos.le,
          ← Real.rpow_natCast ((n : ℝ) ^ (ε₀ / 8)), ← Real.rpow_mul hn_pos.le]
        have h1 : V_bd ^ q_LD / ((n : ℝ) ^ (ε₀ / 8 * ((2 * q_LD : ℕ) : ℝ)) * V_bd ^ q_LD) =
            ((n : ℝ) ^ (ε₀ / 8 * ((2 * q_LD : ℕ) : ℝ)))⁻¹ := by
          field_simp [(pow_pos hV_bd_pos q_LD).ne']
        rw [h1]; congr 2; push_cast; ring
      change C_qLD * (C_V2 * V_bd) ^ q_LD / Φ₀ ^ (2 * q_LD) = _
      rw [mul_pow C_V2, ← mul_assoc, mul_div_assoc (C_qLD * C_V2 ^ q_LD), hrat, ← div_eq_mul_inv]
  let B_LD : Set (Fin p → Fin n → ℂ) :=
    (⋃ ij ∈ (Finset.univ : Finset (Fin p × Fin p)), B_off ij) ∪
    (⋃ si ∈ (Finset.univ : Finset ((Fin (2 * q_FA) → Option (Fin p)) × Fin p)), B_Z si)
  have hB_LD_prob : P.real B_LD ≤ (n : ℝ) ^ (-D_in) := by
    have h1 : P.real (⋃ ij ∈ (Finset.univ : Finset (Fin p × Fin p)), B_off ij) ≤
        γMax ^ 2 * C_linLD * ((2 * C_m) ^ 2 * C_W2) ^ q_LD *
          (n : ℝ) ^ (2 - (q_LD : ℝ) * (ε₀ / 4)) := by
      refine (measureReal_le_sum_of_subset_biUnion subset_rfl).trans ?_
      calc ∑ ij : Fin p × Fin p, P.real (B_off ij)
          ≤ ∑ _ij : Fin p × Fin p, (C_linLD * ((2 * C_m) ^ 2 * C_W2) ^ q_LD /
              (n : ℝ) ^ ((q_LD : ℝ) * (ε₀ / 4))) := Finset.sum_le_sum fun ij _ ↦ hBoff_le ij
        _ = (p : ℝ) ^ 2 * (C_linLD * ((2 * C_m) ^ 2 * C_W2) ^ q_LD *
              (n : ℝ) ^ (-((q_LD : ℝ) * (ε₀ / 4)))) := by
            simp [Finset.sum_const, Fintype.card_prod, ← sq, div_eq_mul_inv,
              ← Real.rpow_neg hn_pos.le]
        _ ≤ (γMax * n) ^ 2 * (C_linLD * ((2 * C_m) ^ 2 * C_W2) ^ q_LD *
              (n : ℝ) ^ (-((q_LD : ℝ) * (ε₀ / 4)))) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp_pos.le hp_le 2) (by positivity)
        _ = γMax ^ 2 * C_linLD * ((2 * C_m) ^ 2 * C_W2) ^ q_LD *
              (n : ℝ) ^ (2 - (q_LD : ℝ) * (ε₀ / 4)) := by
            rw [mul_pow, sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_two]; ring
    have h2 : P.real (⋃ si ∈ (Finset.univ : Finset ((Fin (2 * q_FA) → Option (Fin p)) × Fin p)),
          B_Z si) ≤
        (γMax + 1) ^ (2 * q_FA) * γMax * C_qLD * C_V2 ^ q_LD *
          (n : ℝ) ^ ((2 * q_FA : ℝ) + 1 - (q_LD : ℝ) * (ε₀ / 4)) := by
      refine (measureReal_le_sum_of_subset_biUnion subset_rfl).trans ?_
      have hcard_si : (Fintype.card ((Fin (2 * q_FA) → Option (Fin p)) × Fin p) : ℝ) =
          ((p : ℝ) + 1) ^ (2 * q_FA) * (p : ℝ) := by
        simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_option, Nat.cast_pow, Nat.cast_add]
      have hp1_le : (p : ℝ) + 1 ≤ (γMax + 1) * n := by linarith
      calc ∑ si : (Fin (2 * q_FA) → Option (Fin p)) × Fin p, P.real (B_Z si)
          ≤ ∑ _si : (Fin (2 * q_FA) → Option (Fin p)) × Fin p,
              (C_qLD * C_V2 ^ q_LD / (n : ℝ) ^ ((q_LD : ℝ) * (ε₀ / 4))) :=
            Finset.sum_le_sum fun si _ ↦ hBZ_le si
        _ = (((p : ℝ) + 1) ^ (2 * q_FA) * (p : ℝ)) *
              (C_qLD * C_V2 ^ q_LD * (n : ℝ) ^ (-((q_LD : ℝ) * (ε₀ / 4)))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_si,
              div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
        _ ≤ (((γMax + 1) * n) ^ (2 * q_FA) * (γMax * n)) *
              (C_qLD * C_V2 ^ q_LD * (n : ℝ) ^ (-((q_LD : ℝ) * (ε₀ / 4)))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (pow_le_pow_left₀ (by positivity) hp1_le _) hp_le hp_pos.le
                (by positivity)) (by positivity)
        _ = (γMax + 1) ^ (2 * q_FA) * γMax * C_qLD * C_V2 ^ q_LD *
              (n : ℝ) ^ ((2 * q_FA : ℝ) + 1 - (q_LD : ℝ) * (ε₀ / 4)) := by
            rw [mul_pow, sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_add hn_pos,
              Real.rpow_one, show ((2 * q_FA : ℝ)) = ((2 * q_FA : ℕ) : ℝ) by push_cast; rfl,
              Real.rpow_natCast]; ring
    have hexp1 : (n : ℝ) ^ (2 - (q_LD : ℝ) * (ε₀ / 4)) ≤
        (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D_in) := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hexp2 : (n : ℝ) ^ ((2 * q_FA : ℝ) + 1 - (q_LD : ℝ) * (ε₀ / 4)) ≤
        (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D_in) := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have h1' := h1.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
    have h2' := h2.trans (mul_le_mul_of_nonneg_left hexp2 (by positivity))
    have hNc := hN_c n (by omega)
    calc P.real B_LD ≤ _ := measureReal_union_le _ _
      _ ≤ C_LD_tot * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D_in)) := by
          dsimp only [C_LD_tot]; linarith
      _ = (C_LD_tot * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ (-D_in) := by ring
      _ ≤ 1 * (n : ℝ) ^ (-D_in) :=
          mul_le_mul_of_nonneg_right hNc (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-D_in) := one_mul _
  have hΞc_sub : Ξᶜ ⊆ G_inᶜ ∪ B_LD := by
    intro X hX; by_cases hG : X ∈ G_in
    · refine Or.inr ?_; by_contra hnot
      simp only [B_LD, Set.mem_union, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and,
        not_or, not_exists] at hnot
      refine hX ⟨hG, fun a b hab ↦ ?_, fun T hT i hi ↦ ?_⟩
      · have h := hnot.1 (a, b); simp only [B_off, Set.mem_ofPred_eq, not_and, not_lt] at h
        exact h hG hab
      · obtain ⟨s, hs⟩ := exists_option_tuple_of_card_le T hT
        have h := hnot.2 (s, i)
        simp only [B_Z, Set.mem_ofPred_eq, not_and, not_lt] at h
        have hTof : Tof s = T := hs
        rw [hTof] at h; exact h hG hi
    · exact Or.inl hG
  have hΞc_prob : P.real Ξᶜ ≤ 2 * (n : ℝ) ^ (-D_in) := by
    calc P.real Ξᶜ ≤ P.real (G_inᶜ ∪ B_LD) := measureReal_mono hΞc_sub (measure_ne_top P _)
      _ ≤ P.real G_inᶜ + P.real B_LD := measureReal_union_le _ _
      _ ≤ 2 * (n : ℝ) ^ (-D_in) := by linarith [hGin_prob, hB_LD_prob]
  have hΞ_diag (X : Fin p → Fin n → ℂ) (hX : X ∈ Ξ) (T : Finset (Fin p)) (hT : T.card ≤ 2 * q_FA)
      (k : Fin p) (hk : k ∉ T) :
      c₁ ≤ ‖linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl k) (Sum.inl k)‖ :=
    (strong_stage_xi_minor_bounds hn1 hγMin hγ_lo hγ_hi hτ hε₀ hε₀_le hr_nn
      hη_lo hw_lo hw_hi hsmall_m X hX.1 hX.2.1).1 T hT k hk
  have hΞ_off (X : Fin p → Fin n → ℂ) (hX : X ∈ Ξ) (T : Finset (Fin p)) (hT : T.card ≤ 2 * q_FA)
      (a b : Fin p) (hab : a ≠ b) (ha : a ∉ T) (hb : b ∉ T) :
      ‖linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl a) (Sum.inl b)‖ ≤ 2 * Φ₀ :=
    (strong_stage_xi_minor_bounds hn1 hγMin hγ_lo hγ_hi hτ hε₀ hε₀_le hr_nn
      hη_lo hw_lo hw_hi hsmall_m X hX.1 hX.2.1).2 T hT a b hab ha hb
  have hmom2 (i : Fin p) (μ' : Fin n) : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (ν i μ') := by
    have h2 := (hmom i μ' 2 (by norm_num)).1
    have hrew : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z ↦ (n : ℝ)⁻¹ * ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ 2 := by
      ext z; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg n), mul_pow,
        Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    rw [hrew]; exact h2.const_mul _
  have hΞ_fluct (X : Fin p → Fin n → ℂ) (hX : X ∈ Ξ) (T : Finset (Fin p)) (hT : T.card ≤ 2 * q_FA)
      (k : Fin p) (hk : k ∉ T) :
      ‖bbpRFlct (entryRowMeasure ν) k (fun Y ↦
        (linearizedResolvent (zeroRows (Matrix.of Y) T) w (Sum.inl k) (Sum.inl k))⁻¹) X‖ ≤ Φ₀ := by
    rw [rowFluct_inv_diag_eq_neg_centeredRowQuadForm ν hmean hvar hmom2 hw_im.ne' T hk X, norm_neg]
    exact hX.2.2 T hT k hk
  set Bmom : ℝ := 2 * (‖w‖ + (‖w‖ / w.im) * M)
  have hmem (T : Finset (Fin p)) (_ : T.card ≤ 2 * q_FA) (k : Fin p) :=
    memLp_and_integral_inv_diag_pow_le hn1 hq_FA ν hM_ge1
      (fun i μ' ↦ hmom_all i μ' (8 * q_FA) (by omega) (by omega)) hw_im T k
  have hBmom_nn : 0 ≤ Bmom := by dsimp only [Bmom]; positivity
  have hFA := integral_norm_avg_rowFluct_inv_diag_pow_le hp hq_FA (entryRowMeasure ν) hw_im.ne'
    hc₁_pos hΦ₀_pos (by positivity : 0 < 2 * Φ₀) hΦ₀_le_half hBmom_nn
    Ξ hΞ_meas hΞ_diag hΞ_off hΞ_fluct hmem
  have hΦ₀_le_Ψ : Φ₀ ≤ (n : ℝ) ^ (5 * ε₀ / 8 + r_in / 2) * Ψ := by
    dsimp only [Φ₀]
    calc _ ≤ (n : ℝ) ^ (ε₀ / 8) * ((n : ℝ) ^ ((ε₀ + r_in) / 2) * Ψ) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg hn_pos.le _)
      _ = ((n : ℝ) ^ (ε₀ / 8) * (n : ℝ) ^ ((ε₀ + r_in) / 2)) * Ψ := by ring
      _ = (n : ℝ) ^ (5 * ε₀ / 8 + r_in / 2) * Ψ := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
  have hMbase_le := strong_stage_mbase_le hn1 hγMin hγ_lo hε₀ hr_nn hcm_pos
    hdom.2.2.2.2.2.1 hΦ₀_pos hΦ₀_le_Ψ
  have htail_le := strong_stage_fa_tail_le hn1 hτ hε₀ hr_nn hD_out hW_pos hcm_pos hM_ge1
    hdom.2.2.2.2.2.1 hΦ₀_ge_cm hΦ₀_le_half hη_lo hw_hi hΞc_prob (hN_d n (by omega))
  have havg_eq (X : Fin p → Fin n → ℂ) :
      ‖((p : ℂ)⁻¹) * ∑ i : Fin p, centeredRowQuadForm ∅ w i X‖ =
      ‖((p : ℝ) : ℂ)⁻¹ * ∑ i : Fin p, bbpRFlct (entryRowMeasure ν) i (fun Y ↦
        (linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl i))⁻¹) X‖ := by
    have hsum : ∑ i : Fin p, bbpRFlct (entryRowMeasure ν) i (fun Y ↦
        (linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl i))⁻¹) X =
        -(∑ i : Fin p, centeredRowQuadForm ∅ w i X) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h := rowFluct_inv_diag_eq_neg_centeredRowQuadForm ν hmean hvar hmom2 hw_im.ne' ∅
        (Finset.notMem_empty i) X
      simpa only [zeroRows_empty] using h
    rw [hsum, mul_neg, norm_neg, Complex.ofReal_natCast]
  have hint_avg : Integrable (fun X : Fin p → Fin n → ℂ ↦
      ‖((p : ℂ)⁻¹) * ∑ i : Fin p, centeredRowQuadForm ∅ w i X‖ ^ (2 * q_FA)) P :=
    integrable_norm_avg_centeredRowQuadForm_pow hp hq_FA ν hmean hvar hmom2 hw_im.ne' fun i ↦ by
      have h4 := (hmem ∅ (by simp) i).1
      simpa only [zeroRows_empty] using h4.mono_exponent
        (by exact_mod_cast (by omega : 2 * q_FA ≤ 4 * q_FA))
  have hFA_clean :
      ∫ X : Fin p → Fin n → ℂ,
        ‖((p : ℂ)⁻¹) * ∑ i : Fin p, centeredRowQuadForm ∅ w i X‖ ^ (2 * q_FA) ∂P ≤
      C_FA * (C_base ^ (2 * q_FA) + 1) *
        ((n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2) ^ (2 * q_FA) := by
    simp_rw [havg_eq]
    have h1 : (max (max ((Real.sqrt p)⁻¹ * Φ₀) ((Real.sqrt p)⁻¹ * (2 * Φ₀)))
        (max (Φ₀ * (2 * Φ₀)) ((2 * Φ₀) ^ 2))) ^ (2 * q_FA) ≤
        C_base ^ (2 * q_FA) * ((n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2) ^ (2 * q_FA) := by
      calc _ ≤ (C_base * ((n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2)) ^ (2 * q_FA) :=
            pow_le_pow_left₀ (by positivity) (hMbase_le.trans_eq (by ring)) _
        _ = C_base ^ (2 * q_FA) * ((n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2) ^ (2 * q_FA) :=
            mul_pow _ _ _
    have hCFA_nn : 0 ≤ C_FA := by dsimp only [C_FA]; positivity
    exact hFA.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 htail_le) hCFA_nn).trans_eq
      (by ring))
  have hMarkov : P.real {X : Fin p → Fin n → ℂ |
      (n : ℝ) ^ (3 * ε₀ / 2 + r_in) * Ψ ^ 2 <
        ‖((p : ℂ)⁻¹) * ∑ i : Fin p, centeredRowQuadForm ∅ w i X‖} ≤
      C_FA * (C_base ^ (2 * q_FA) + 1) * (n : ℝ) ^ (-((q_FA : ℝ) * (ε₀ / 2))) := by
    have hsub : {X : Fin p → Fin n → ℂ | (n : ℝ) ^ (3 * ε₀ / 2 + r_in) * Ψ ^ 2 <
        ‖((p : ℂ)⁻¹) * ∑ i : Fin p, centeredRowQuadForm ∅ w i X‖} ⊆
        {X | (n : ℝ) ^ (3 * ε₀ / 2 + r_in) * Ψ ^ 2 ≤
          ‖((p : ℂ)⁻¹) * ∑ i : Fin p, centeredRowQuadForm ∅ w i X‖} :=
      fun _ hX ↦ Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hX))
    have hm := measureReal_ge_le_of_integral_norm_pow_le hint_avg
      (by positivity : 0 < (n : ℝ) ^ (3 * ε₀ / 2 + r_in) * Ψ ^ 2)
    refine (measureReal_mono hsub (measure_ne_top P _)).trans (hm.trans ?_)
    have hrat : ((n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2) ^ (2 * q_FA) /
        ((n : ℝ) ^ (3 * ε₀ / 2 + r_in) * Ψ ^ 2) ^ (2 * q_FA) =
        (n : ℝ) ^ (-((q_FA : ℝ) * (ε₀ / 2))) := by
      rw [mul_pow, mul_pow, mul_div_mul_right _ _ (pow_pos (sq_pos_of_pos hΨ_pos) _).ne',
        ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_sub hn_pos]
      congr 1; push_cast; ring
    calc _ ≤ (C_FA * (C_base ^ (2 * q_FA) + 1) *
            ((n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2) ^ (2 * q_FA)) /
            ((n : ℝ) ^ (3 * ε₀ / 2 + r_in) * Ψ ^ 2) ^ (2 * q_FA) :=
          div_le_div_of_nonneg_right hFA_clean (by positivity)
      _ = C_FA * (C_base ^ (2 * q_FA) + 1) * (n : ℝ) ^ (-((q_FA : ℝ) * (ε₀ / 2))) := by
          rw [mul_div_assoc, hrat]
  have hsub_final : {X : Fin p → Fin n → ℂ |
      (n : ℝ) ^ (3 * ε₀ / 2 + r_in) * Ψ ^ 2 <
        ‖((p : ℂ)⁻¹) * ∑ i : Fin p, centeredRowQuadForm ∅ w i X‖ ∨
      (∃ i : Fin p, Φ₀ < ‖centeredRowQuadForm ∅ w i X‖) ∨
      (∃ i j : Fin p, i ≠ j ∧
        Φ₀ < ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl j)‖)} ⊆
      {X | (n : ℝ) ^ (3 * ε₀ / 2 + r_in) * Ψ ^ 2 <
        ‖((p : ℂ)⁻¹) * ∑ i : Fin p, centeredRowQuadForm ∅ w i X‖} ∪ Ξᶜ := by
    rintro X (h1 | ⟨i, hi⟩ | ⟨i, j, hij, hlt⟩)
    · exact Or.inl h1
    · exact Or.inr fun hΞ ↦ not_le.mpr hi (hΞ.2.2 ∅ (by simp) i (Finset.notMem_empty i))
    · exact Or.inr fun hΞ ↦ not_le.mpr hlt (hΞ.2.1 i j hij)
  have hexp_M : (n : ℝ) ^ (-((q_FA : ℝ) * (ε₀ / 2))) ≤
      (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(D_out + 6)) := by
    rw [← Real.rpow_add hn_pos]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hexp_D : (n : ℝ) ^ (-D_in) ≤ (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(D_out + 6)) := by
    rw [← Real.rpow_add hn_pos]
    refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
    dsimp only [D_in]
    linarith [sq_nonneg (q_FA : ℝ), Nat.cast_nonneg (α := ℝ) q_FA, hD_out]
  have hNe := hN_e n (by omega)
  have hCFA_nn : 0 ≤ C_FA * (C_base ^ (2 * q_FA) + 1) := by
    dsimp only [C_FA, C_base]; positivity
  have hcoeff : C_FA * (C_base ^ (2 * q_FA) + 1) + 2 ≤
      4 * (C_FA * (C_base ^ (2 * q_FA) + 1) + 1) := by linarith
  calc P.real _ ≤ P.real _ + P.real Ξᶜ :=
        (measureReal_mono hsub_final (measure_ne_top P _)).trans (measureReal_union_le _ _)
    _ ≤ C_FA * (C_base ^ (2 * q_FA) + 1) * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(D_out + 6))) +
          2 * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(D_out + 6))) :=
        add_le_add (hMarkov.trans (mul_le_mul_of_nonneg_left hexp_M hCFA_nn))
          (hΞc_prob.trans (mul_le_mul_of_nonneg_left hexp_D (by norm_num)))
    _ = (C_FA * (C_base ^ (2 * q_FA) + 1) + 2) *
          ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(D_out + 6))) := by ring
    _ ≤ (4 * (C_FA * (C_base ^ (2 * q_FA) + 1) + 1) * (n : ℝ) ^ (-(1 : ℝ))) *
          (n : ℝ) ^ (-(D_out + 6)) :=
        (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq (by ring)
    _ ≤ 1 * (n : ℝ) ^ (-(D_out + 6)) :=
        mul_le_mul_of_nonneg_right hNe (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (-(D_out + 6)) := one_mul _

end FluctuationTail

end ProbabilityTheory
