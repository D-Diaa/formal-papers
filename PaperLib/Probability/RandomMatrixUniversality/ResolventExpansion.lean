module

public import PaperLib.Probability.RandomMatrixUniversality.RowColMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Resolvent Expansion Algebra for Fluctuation Averaging

This module provides the symbolic resolvent expansion algebra (`ResAtom`, `ResFactor`) and
telescoping decoupling identities used in the Benaych-Georges–Knowles (2016) Appendix B
fluctuation averaging proof.

## Main Definitions and Results
* `ProbabilityTheory.diagOffGoodEvent`: deterministic good event controlling diagonal and
  off-diagonal resolvent entries at `z`.
* `ProbabilityTheory.ResAtom`, `ProbabilityTheory.ResFactor`: symbolic representation of minor
  resolvent products wrapped in `Q_i`.
* `ProbabilityTheory.evalBody_eq_addT_add_sum_rem`: exact Schur decoupling decomposition of a
  resolvent factor at an off-index `j`.
-/

open MeasureTheory ProbabilityTheory Matrix BigOperators
open scoped ENNReal NNReal

namespace ProbabilityTheory

@[expose] public section

variable {N : ℕ}

/-- Good event on the Wigner product space where diagonal resolvent entries are bounded below by
`c₀`, bounded above by `B_diag`, have imaginary part `≤ A_bd`, and all off-diagonal entries have
norm `≤ Φ`. -/
def diagOffGoodEvent (N : ℕ) (z : ℂ) (c₀ B_diag A_bd Φ : ℝ) : Set (UpperIdx N → ℂ) :=
  {x | (∀ a : Fin N,
      c₀ ≤ ‖minorResEntry (hermOfUpper x) z ∅ a a‖ ∧
      ‖minorResEntry (hermOfUpper x) z ∅ a a‖ ≤ B_diag ∧
      (minorResEntry (hermOfUpper x) z ∅ a a).im ≤ A_bd) ∧
    (∀ a b : Fin N, a ≠ b → ‖minorResEntry (hermOfUpper x) z ∅ a b‖ ≤ Φ)}

/-- Definitional expansion of `ProbabilityTheory.diagOffGoodEvent`. -/
theorem diagOffGoodEvent_def (N : ℕ) (z : ℂ) (c₀ B_diag A_bd Φ : ℝ) :
    diagOffGoodEvent N z c₀ B_diag A_bd Φ =
      {x | (∀ a : Fin N,
          c₀ ≤ ‖minorResEntry (hermOfUpper x) z ∅ a a‖ ∧
          ‖minorResEntry (hermOfUpper x) z ∅ a a‖ ≤ B_diag ∧
          (minorResEntry (hermOfUpper x) z ∅ a a).im ≤ A_bd) ∧
        (∀ a b : Fin N, a ≠ b → ‖minorResEntry (hermOfUpper x) z ∅ a b‖ ≤ Φ)} := (rfl)

/-- `diagOffGoodEvent` is measurable. -/
theorem measurableSet_diagOffGoodEvent (N : ℕ) (z : ℂ) (c₀ B_diag A_bd Φ : ℝ) :
    MeasurableSet (diagOffGoodEvent N z c₀ B_diag A_bd Φ) := by
  have heq : diagOffGoodEvent N z c₀ B_diag A_bd Φ =
      (⋂ a : Fin N,
        ({x | c₀ ≤ ‖minorResEntry (hermOfUpper x) z ∅ a a‖} ∩
          {x | ‖minorResEntry (hermOfUpper x) z ∅ a a‖ ≤ B_diag} ∩
          {x | (minorResEntry (hermOfUpper x) z ∅ a a).im ≤ A_bd})) ∩
      (⋂ a : Fin N, ⋂ b : Fin N, ⋂ (_ : a ≠ b),
        {x | ‖minorResEntry (hermOfUpper x) z ∅ a b‖ ≤ Φ}) := by
    ext x
    simp [diagOffGoodEvent_def, and_assoc]
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun a ↦ ?_
    have hm := measurable_minorResEntry_hermOfUpper (N := N) z ∅ a a
    exact ((measurableSet_le measurable_const hm.norm).inter
      (measurableSet_le hm.norm measurable_const)).inter
      (measurableSet_le (Complex.continuous_im.measurable.comp hm) measurable_const)
  · refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le (measurable_minorResEntry_hermOfUpper (N := N) z ∅ a b).norm
      measurable_const

/-! ### Algebraic, Measure, and Moment Helpers -/

theorem mom_le_of_higher {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {m r : ℕ} (hm : 1 ≤ m) (hmr : m ≤ r) {M : ℝ} (hN : 1 ≤ N)
    (hlp : MemLp (id : ℂ → ℂ) ((2 * r : ℕ) : ℝ≥0∞) μ)
    (hmom : ∫ c : ℂ, ‖c‖ ^ (2 * r) ∂μ ≤ M * (N : ℝ)⁻¹ ^ r) :
    MemLp (id : ℂ → ℂ) ((2 * m : ℕ) : ℝ≥0∞) μ ∧
      ∫ c : ℂ, ‖c‖ ^ (2 * m) ∂μ ≤ (1 + M) * (N : ℝ)⁻¹ ^ m := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlp_m : MemLp (id : ℂ → ℂ) ((2 * m : ℕ) : ℝ≥0∞) μ :=
    hlp.mono_exponent (by norm_cast; omega)
  have hint_m : Integrable (fun c : ℂ ↦ ‖c‖ ^ (2 * m)) μ :=
    hlp_m.integrable_norm_pow (by omega)
  have hint_r : Integrable (fun c : ℂ ↦ ‖c‖ ^ (2 * r)) μ :=
    hlp.integrable_norm_pow (by omega)
  have hpt (c : ℂ) :
      ‖c‖ ^ (2 * m) ≤ (N : ℝ)⁻¹ ^ m + (N : ℝ) ^ (r - m) * ‖c‖ ^ (2 * r) := by
    set x := (N : ℝ) * ‖c‖ ^ 2
    have hx_nonneg : 0 ≤ x := by positivity
    have hx_pow : x ^ m ≤ 1 + x ^ r := by
      by_cases h1 : x ≤ 1
      · have := pow_le_one₀ hx_nonneg h1 (n := m)
        linarith [pow_nonneg hx_nonneg r]
      · push Not at h1
        have := pow_le_pow_right₀ h1.le hmr
        linarith
    have hxm : x ^ m = (N : ℝ) ^ m * ‖c‖ ^ (2 * m) := by
      rw [mul_pow, ← pow_mul, mul_comm 2 m]
    have hxr : x ^ r = (N : ℝ) ^ r * ‖c‖ ^ (2 * r) := by
      rw [mul_pow, ← pow_mul, mul_comm 2 r]
    rw [hxm, hxr] at hx_pow
    have hdiv := mul_le_mul_of_nonneg_left hx_pow (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹ ^ m)
    have hL : (N : ℝ)⁻¹ ^ m * ((N : ℝ) ^ m * ‖c‖ ^ (2 * m)) = ‖c‖ ^ (2 * m) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hNpos.ne', one_pow, one_mul]
    have hR : (N : ℝ)⁻¹ ^ m * (1 + (N : ℝ) ^ r * ‖c‖ ^ (2 * r)) =
        (N : ℝ)⁻¹ ^ m + (N : ℝ) ^ (r - m) * ‖c‖ ^ (2 * r) := by
      rw [mul_add, mul_one, ← mul_assoc]
      congr 1
      have hr : (N : ℝ) ^ r = (N : ℝ) ^ m * (N : ℝ) ^ (r - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmr]
      rw [hr, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hNpos.ne', one_pow, one_mul]
    linarith
  refine ⟨hlp_m, ?_⟩
  have hdom_int : Integrable (fun c : ℂ ↦ (N : ℝ)⁻¹ ^ m + (N : ℝ) ^ (r - m) * ‖c‖ ^ (2 * r)) μ :=
    (integrable_const _).add (hint_r.const_mul _)
  calc ∫ c : ℂ, ‖c‖ ^ (2 * m) ∂μ
      ≤ ∫ c : ℂ, ((N : ℝ)⁻¹ ^ m + (N : ℝ) ^ (r - m) * ‖c‖ ^ (2 * r)) ∂μ :=
        integral_mono hint_m hdom_int hpt
    _ = (N : ℝ)⁻¹ ^ m + (N : ℝ) ^ (r - m) * ∫ c : ℂ, ‖c‖ ^ (2 * r) ∂μ := by
        rw [integral_add (integrable_const _) (hint_r.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul]
    _ ≤ (N : ℝ)⁻¹ ^ m + (N : ℝ) ^ (r - m) * (M * (N : ℝ)⁻¹ ^ r) := by
        gcongr
    _ = (1 + M) * (N : ℝ)⁻¹ ^ m := by
        have hinv : (N : ℝ)⁻¹ ^ r = (N : ℝ)⁻¹ ^ (r - m) * (N : ℝ)⁻¹ ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hmr]
        rw [hinv]
        have hcanc : (N : ℝ) ^ (r - m) * (N : ℝ)⁻¹ ^ (r - m) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hNpos.ne', one_pow]
        linear_combination M * (N : ℝ)⁻¹ ^ m * hcanc

/-- Optional complex conjugation controlled by a Boolean flag. -/
def conjBool (b : Bool) (c : ℂ) : ℂ :=
  if b then star c else c

theorem norm_conjBool (b : Bool) (c : ℂ) : ‖conjBool b c‖ = ‖c‖ := by
  cases b <;> simp [conjBool]

theorem conjBool_add (b : Bool) (c d : ℂ) :
    conjBool b (c + d) = conjBool b c + conjBool b d := by
  cases b <;> simp [conjBool]

theorem conjBool_listSum (b : Bool) (L : List ℂ) :
    conjBool b L.sum = (L.map (conjBool b)).sum := by
  induction L with
  | nil => cases b <;> simp [conjBool]
  | cons a rest ih => simp [conjBool_add, ih]

theorem measurable_conjBool (b : Bool) : Measurable (conjBool b) := by
  cases b
  · exact measurable_id
  · exact Complex.continuous_conj.measurable

theorem indepOfRowCol_conjBool {j : Fin N} (b : Bool) {g : (UpperIdx N → ℂ) → ℂ}
    (hg : IndepOfRowCol j g) : IndepOfRowCol j (fun x ↦ conjBool b (g x)) := by
  rw [indepOfRowCol_def] at hg ⊢
  intro x x' h
  rw [hg x x' h]

theorem conjBool_rowColFluct (μ : UpperIdx N → Measure ℂ) (i : Fin N) (b : Bool)
    (f : (UpperIdx N → ℂ) → ℂ) (x : UpperIdx N → ℂ) :
    conjBool b (rowColFluct μ i f x) =
      rowColFluct μ i (fun y ↦ conjBool b (f y)) x := by
  cases b
  · rfl
  · exact (rowColFluct_star μ i f x).symm

theorem rowColExp_add_ae {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    (i : Fin N) {f₁ f₂ : (UpperIdx N → ℂ) → ℂ}
    (hf₁ : Integrable f₁ (Measure.pi μ)) (hf₂ : Integrable f₂ (Measure.pi μ)) :
    rowColExp μ i (fun x ↦ f₁ x + f₂ x) =ᵐ[Measure.pi μ]
      fun x ↦ rowColExp μ i f₁ x + rowColExp μ i f₂ x := by
  have hmpe := measurePreserving_rowColEquiv μ i
  have hF₁ : Integrable (fun u ↦ f₁ ((rowColEquiv N i).symm u))
      ((rowColInMeasure μ i).prod (rowColOutMeasure μ i)) :=
    (hmpe.integrable_comp_emb (rowColEquiv N i).measurableEmbedding).mp
      (by simpa [Function.comp_def] using hf₁)
  have hF₂ : Integrable (fun u ↦ f₂ ((rowColEquiv N i).symm u))
      ((rowColInMeasure μ i).prod (rowColOutMeasure μ i)) :=
    (hmpe.integrable_comp_emb (rowColEquiv N i).measurableEmbedding).mp
      (by simpa [Function.comp_def] using hf₂)
  have hae_out : ∀ᵐ y ∂rowColOutMeasure μ i,
      Integrable (fun w ↦ f₁ ((rowColEquiv N i).symm (w, y))) (rowColInMeasure μ i) ∧
      Integrable (fun w ↦ f₂ ((rowColEquiv N i).symm (w, y))) (rowColInMeasure μ i) :=
    hF₁.prod_left_ae.and hF₂.prod_left_ae
  have hae_prod : ∀ᵐ u ∂(rowColInMeasure μ i).prod (rowColOutMeasure μ i),
      Integrable (fun w ↦ f₁ ((rowColEquiv N i).symm (w, u.2))) (rowColInMeasure μ i) ∧
      Integrable (fun w ↦ f₂ ((rowColEquiv N i).symm (w, u.2))) (rowColInMeasure μ i) :=
    Measure.quasiMeasurePreserving_snd.ae hae_out
  have hae_x := hmpe.quasiMeasurePreserving.ae hae_prod
  filter_upwards [hae_x] with x hx
  rw [rowColExp_def, rowColExp_def, rowColExp_def]
  exact integral_add hx.1 hx.2

theorem rowColFluct_add_ae {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    (i : Fin N) {f₁ f₂ : (UpperIdx N → ℂ) → ℂ}
    (hf₁ : Integrable f₁ (Measure.pi μ)) (hf₂ : Integrable f₂ (Measure.pi μ)) :
    rowColFluct μ i (fun x ↦ f₁ x + f₂ x) =ᵐ[Measure.pi μ]
      fun x ↦ rowColFluct μ i f₁ x + rowColFluct μ i f₂ x := by
  filter_upwards [rowColExp_add_ae i hf₁ hf₂] with x hx
  rw [rowColFluct_def, rowColFluct_def, rowColFluct_def, hx]
  ring

theorem rowColFluct_listSum_ae {μ : UpperIdx N → Measure ℂ}
    [∀ q, IsProbabilityMeasure (μ q)] (i : Fin N) (fs : List ((UpperIdx N → ℂ) → ℂ))
    (hfs : ∀ f ∈ fs, Integrable f (Measure.pi μ)) :
    rowColFluct μ i (fun x ↦ (fs.map (fun f ↦ f x)).sum) =ᵐ[Measure.pi μ]
      fun x ↦ (fs.map (fun f ↦ rowColFluct μ i f x)).sum := by
  have hint_list : ∀ gs : List ((UpperIdx N → ℂ) → ℂ),
      (∀ g ∈ gs, Integrable g (Measure.pi μ)) →
      Integrable (fun x ↦ (gs.map (fun g ↦ g x)).sum) (Measure.pi μ) := by
    intro gs
    induction gs with
    | nil => intro _; simp
    | cons g rest ihg =>
      intro hgs
      have h1 := (hgs g (List.mem_cons_self ..)).add
        (ihg fun u hu ↦ hgs u (List.mem_cons_of_mem g hu))
      exact h1.congr (ae_of_all _ fun x ↦ by simp)
  induction fs with
  | nil =>
    filter_upwards with x
    simp [rowColFluct_def, rowColExp_def]
  | cons f rest ih =>
    have hf : Integrable f (Measure.pi μ) := hfs f (List.mem_cons_self ..)
    have hrest_mem : ∀ g ∈ rest, Integrable g (Measure.pi μ) :=
      fun g hg ↦ hfs g (List.mem_cons_of_mem f hg)
    have hadd := rowColFluct_add_ae i hf (hint_list rest hrest_mem)
    filter_upwards [hadd, ih hrest_mem] with x hx1 hx2
    simpa [hx2] using hx1

theorem prod_add_le_prod_add_err {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℝ} {A b : ℝ}
    (ha0 : ∀ r, 0 ≤ a r) (haA : ∀ r, a r ≤ A) (hb : 0 ≤ b) :
    ∏ r : Fin k, (a r + b) ≤ (∏ r : Fin k, a r) + (k : ℝ) * (A + b) ^ (k - 1) * b := by
  have hA0 : 0 ≤ A := (ha0 ⟨0, hk⟩).trans (haA ⟨0, hk⟩)
  suffices h : ∀ (m : ℕ) (a' : Fin m → ℝ),
      (∀ r, 0 ≤ a' r) → (∀ r, a' r ≤ A) →
      ∏ r : Fin m, (a' r + b) ≤
        (∏ r : Fin m, a' r) + (m : ℝ) * (A + b) ^ (m - 1) * b from h k a ha0 haA
  intro m
  induction m with
  | zero => intro _ _ _; simp
  | succ n ih =>
    intro a' ha0' haA'
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hih := ih (fun r : Fin n ↦ a' r.castSucc) (fun r ↦ ha0' _) (fun r ↦ haA' _)
    have hlast0 : 0 ≤ a' (Fin.last n) := ha0' _
    have hlastA : a' (Fin.last n) ≤ A := haA' _
    have hprod_le : ∏ r : Fin n, (a' r.castSucc + b) ≤ (A + b) ^ n := by
      have hsub : ∀ s : Finset (Fin n),
          ∏ r ∈ s, (a' r.castSucc + b) ≤ (A + b) ^ s.card := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert r s hr ihs =>
          rw [Finset.prod_insert hr, Finset.card_insert_of_notMem hr, pow_succ']
          exact mul_le_mul (by linarith [haA' r.castSucc]) ihs
            (Finset.prod_nonneg fun u _ ↦ by linarith [ha0' u.castSucc]) (by linarith)
      simpa using hsub Finset.univ
    have hstep : (∏ r : Fin n, (a' r.castSucc + b)) * (a' (Fin.last n) + b) =
        (∏ r : Fin n, (a' r.castSucc + b)) * a' (Fin.last n) +
          (∏ r : Fin n, (a' r.castSucc + b)) * b := by ring
    rw [hstep]
    have h1 : (∏ r : Fin n, (a' r.castSucc + b)) * a' (Fin.last n) ≤
        (∏ r : Fin n, a' r.castSucc) * a' (Fin.last n) +
          (n : ℝ) * (A + b) ^ (n - 1) * b * A := by
      have hm := mul_le_mul_of_nonneg_right hih hlast0
      have hA_mul : (n : ℝ) * (A + b) ^ (n - 1) * b * a' (Fin.last n) ≤
          (n : ℝ) * (A + b) ^ (n - 1) * b * A :=
        mul_le_mul_of_nonneg_left hlastA (by positivity)
      linarith
    have h2 : (∏ r : Fin n, (a' r.castSucc + b)) * b ≤ (A + b) ^ n * b :=
      mul_le_mul_of_nonneg_right hprod_le hb
    have h3 : (n : ℝ) * (A + b) ^ (n - 1) * b * A ≤ (n : ℝ) * (A + b) ^ n * b := by
      cases n with
      | zero => simp
      | succ n' =>
        simp only [Nat.add_sub_cancel, pow_succ]
        have hAle : A ≤ A + b := by linarith
        have : (n' + 1 : ℝ) * (A + b) ^ n' * b * A ≤ (n' + 1 : ℝ) * (A + b) ^ n' * b * (A + b) :=
          mul_le_mul_of_nonneg_left hAle (by positivity)
        push_cast
        linarith
    have h4 : (n : ℝ) * (A + b) ^ n * b + (A + b) ^ n * b =
        ((n + 1 : ℕ) : ℝ) * (A + b) ^ ((n + 1) - 1) * b := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    linarith

theorem integral_indicator_compl_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) {f : Ω → ℝ}
    (hf_nonneg : ∀ ω, 0 ≤ f ω) (hf_meas : AEStronglyMeasurable f P)
    (hf_sq : Integrable (fun ω ↦ f ω ^ 2) P) :
    Integrable (Eᶜ.indicator f) P ∧
      ∫ ω, Eᶜ.indicator f ω ∂P ≤
        Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (P.real Eᶜ) := by
  have hint_ind : Integrable (Eᶜ.indicator f) P := by
    have hdom : Integrable (fun ω ↦ 1 + f ω ^ 2) P := (integrable_const 1).add hf_sq
    refine hdom.mono' (hf_meas.indicator hE.compl) (ae_of_all P fun ω ↦ ?_)
    by_cases hω : ω ∈ Eᶜ
    · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (hf_nonneg ω)]
      nlinarith [sq_nonneg (f ω - 1)]
    · rw [Set.indicator_of_notMem hω, norm_zero]
      linarith [sq_nonneg (f ω)]
  refine ⟨hint_ind, ?_⟩
  by_cases hP0 : P.real Eᶜ = 0
  · rw [hP0, Real.sqrt_zero, mul_zero]
    have hzero : P Eᶜ = 0 := by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hP0
      exact hP0.resolve_right (measure_ne_top P _)
    have hae : Eᶜ.indicator f =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [compl_mem_ae_iff.mpr (by simpa using hzero)] with ω hω
      exact Set.indicator_of_notMem hω f
    rw [integral_congr_ae hae, integral_zero]
  have hPpos : 0 < P.real Eᶜ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hP0)
  set I := ∫ ω, f ω ^ 2 ∂P
  have hI0 : 0 ≤ I := integral_nonneg fun ω ↦ sq_nonneg (f ω)
  by_cases hIpos : I = 0
  · rw [hIpos, Real.sqrt_zero, zero_mul]
    have hae0 : (fun ω ↦ f ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (f ω)) hf_sq).mp hIpos
    have hae_ind : Eᶜ.indicator f =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae0] with ω hω
      have hf0 : f ω = 0 := sq_eq_zero_iff.mp hω
      by_cases hmem : ω ∈ Eᶜ
      · rw [Set.indicator_of_mem hmem, hf0]
      · rw [Set.indicator_of_notMem hmem]
    rw [integral_congr_ae hae_ind, integral_zero]
  have hIpos' : 0 < I := lt_of_le_of_ne hI0 (Ne.symm hIpos)
  set t := Real.sqrt (I / P.real Eᶜ)
  have htpos : 0 < t := Real.sqrt_pos.mpr (div_pos hIpos' hPpos)
  have hpt (ω : Ω) : Eᶜ.indicator f ω ≤
      (2 * t)⁻¹ * f ω ^ 2 + (t / 2) * Eᶜ.indicator (1 : Ω → ℝ) ω := by
    by_cases hω : ω ∈ Eᶜ
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      have hsq : 0 ≤ (f ω - t) ^ 2 := sq_nonneg _
      have hmul : 2 * t * f ω ≤ f ω ^ 2 + t ^ 2 := by nlinarith
      have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ (2 * t)⁻¹)
      have hL : (2 * t)⁻¹ * (2 * t * f ω) = f ω := by field_simp [htpos.ne']
      have hR : (2 * t)⁻¹ * (f ω ^ 2 + t ^ 2) = (2 * t)⁻¹ * f ω ^ 2 + t / 2 := by
        field_simp [htpos.ne']
      linarith
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero, add_zero]
      positivity
  have hind1 : Integrable (Eᶜ.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hE.compl
  have hdom : Integrable (fun ω ↦ (2 * t)⁻¹ * f ω ^ 2 +
      (t / 2) * Eᶜ.indicator (1 : Ω → ℝ) ω) P :=
    (hf_sq.const_mul _).add (hind1.const_mul _)
  calc ∫ ω, Eᶜ.indicator f ω ∂P
      ≤ ∫ ω, ((2 * t)⁻¹ * f ω ^ 2 + (t / 2) * Eᶜ.indicator (1 : Ω → ℝ) ω) ∂P :=
        integral_mono hint_ind hdom hpt
    _ = (2 * t)⁻¹ * I + (t / 2) * P.real Eᶜ := by
        rw [integral_add (hf_sq.const_mul _) (hind1.const_mul _), integral_const_mul,
          integral_const_mul, integral_indicator_one hE.compl]
    _ = Real.sqrt I * Real.sqrt (P.real Eᶜ) := by
        have ht_eq : t = Real.sqrt I / Real.sqrt (P.real Eᶜ) := Real.sqrt_div hI0 _
        have hsI : Real.sqrt I ≠ 0 := (Real.sqrt_pos.mpr hIpos').ne'
        have hsP : Real.sqrt (P.real Eᶜ) ≠ 0 := (Real.sqrt_pos.mpr hPpos).ne'
        rw [ht_eq]
        have hI_sq : Real.sqrt I * Real.sqrt I = I := Real.mul_self_sqrt hI0
        have hP_sq : Real.sqrt (P.real Eᶜ) * Real.sqrt (P.real Eᶜ) = P.real Eᶜ :=
          Real.mul_self_sqrt hPpos.le
        field_simp [hsI, hsP]
        nlinarith [hI_sq, hP_sq]

/-! ### Resolvent Expansion AST and Algebraic Telescoping -/

/-- Elementary resolvent atom: either a minor entry `G^{(T)}_{ab}` or `(G^{(T)}_{aa})⁻¹`. -/
inductive ResAtom (N : ℕ) : Type
  | entry (T : Finset (Fin N)) (a b : Fin N)
  | invDiag (T : Finset (Fin N)) (a : Fin N)

/-- Evaluate a resolvent atom at spectral parameter `z` and upper-triangular coordinates `x`. -/
noncomputable def evalAtom (z : ℂ) (x : UpperIdx N → ℂ) : ResAtom N → ℂ
  | .entry T a b => minorResEntry (hermOfUpper x) z T a b
  | .invDiag T a => (minorResEntry (hermOfUpper x) z T a a)⁻¹

/-- Predicate indicating whether a resolvent atom is an off-diagonal entry `G^{(T)}_{ab}`
(`a ≠ b`). -/
def isOffDiagAtom : ResAtom N → Bool
  | .entry _ a b => decide (a ≠ b)
  | .invDiag _ _ => false

/-- Evaluation of `isOffDiagAtom` on an entry atom. -/
@[simp] theorem isOffDiagAtom_entry (T : Finset (Fin N)) (a b : Fin N) :
    isOffDiagAtom (.entry T a b) = decide (a ≠ b) := rfl

/-- Evaluation of `isOffDiagAtom` on a reciprocal-diagonal atom. -/
@[simp] theorem isOffDiagAtom_invDiag (T : Finset (Fin N)) (a : Fin N) :
    isOffDiagAtom (.invDiag T a) = false := rfl

/-- Predicate indicating whether a resolvent atom is a reciprocal diagonal `(G^{(T)}_{aa})⁻¹`. -/
def isInvDiagAtom : ResAtom N → Bool
  | .entry _ _ _ => false
  | .invDiag _ _ => true

/-- Well-formedness of a resolvent atom with minor index set cardinality at most `d`. -/
def AtomWF (d : ℕ) : ResAtom N → Prop
  | .entry T a b => a ∉ T ∧ b ∉ T ∧ T.card ≤ d
  | .invDiag T a => a ∉ T ∧ T.card ≤ d

/-- Predicate asserting that index `j` is not an endpoint of the resolvent atom. -/
def AtomNoEndpoint (j : Fin N) : ResAtom N → Prop
  | .entry _ a b => a ≠ j ∧ b ≠ j
  | .invDiag _ a => a ≠ j

/-- Predicate asserting that index `j` lies in the removed minor index set `T` of the atom. -/
def AtomHasInT (j : Fin N) : ResAtom N → Prop
  | .entry T _ _ => j ∈ T
  | .invDiag T _ => j ∈ T

theorem atomWF_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {a : ResAtom N} (ha : AtomWF d₁ a) :
    AtomWF d₂ a := by
  cases a with
  | entry T a b => exact ⟨ha.1, ha.2.1, ha.2.2.trans hd⟩
  | invDiag T a => exact ⟨ha.1, ha.2.trans hd⟩

theorem measurable_evalAtom (z : ℂ) (a : ResAtom N) :
    Measurable (fun x : UpperIdx N → ℂ ↦ evalAtom z x a) := by
  cases a with
  | entry T a b => exact measurable_minorResEntry_hermOfUpper z T a b
  | invDiag T a => exact (measurable_minorResEntry_hermOfUpper z T a a).inv

theorem indepOfRowCol_evalAtom (z : ℂ) {j : Fin N} {a : ResAtom N} (h : AtomHasInT j a) :
    IndepOfRowCol j (fun x ↦ evalAtom z x a) := by
  cases a with
  | entry T a b => exact indepOfRowCol_minorResEntry z h a b
  | invDiag T a =>
    have h1 := indepOfRowCol_minorResEntry z h a a
    rw [indepOfRowCol_def] at h1 ⊢
    intro x x' heq
    simp only [evalAtom, h1 x x' heq]

/-- Insert index `j` into the minor index set of a resolvent atom. -/
def atomAddT (j : Fin N) : ResAtom N → ResAtom N
  | .entry T a b => .entry (insert j T) a b
  | .invDiag T a => .invDiag (insert j T) a

/-- Remainder term from inserting index `j` into a resolvent atom via the minor identity. -/
def atomExpandRem (j : Fin N) : ResAtom N → Option (ℂ × List (ResAtom N))
  | .entry T a b =>
    if j ∈ T then none
    else some (1, [.entry T a j, .entry T j b, .invDiag T j])
  | .invDiag T a =>
    if j ∈ T then none
    else some (-1, [.entry T a j, .entry T j a, .invDiag T a,
      .invDiag (insert j T) a, .invDiag T j])

theorem atomAddT_hasInT (j : Fin N) (a : ResAtom N) : AtomHasInT j (atomAddT j a) := by
  cases a <;> exact Finset.mem_insert_self j _

theorem atomAddT_isOffDiag (j : Fin N) (a : ResAtom N) :
    isOffDiagAtom (atomAddT j a) = isOffDiagAtom a := by
  cases a <;> rfl

theorem atomAddT_isInvDiag (j : Fin N) (a : ResAtom N) :
    isInvDiagAtom (atomAddT j a) = isInvDiagAtom a := by
  cases a <;> rfl

theorem atomAddT_wf {d : ℕ} {j : Fin N} {a : ResAtom N}
    (hwf : AtomWF d a) (hne : AtomNoEndpoint j a) : AtomWF (d + 1) (atomAddT j a) := by
  cases a with
  | entry T a b =>
    refine ⟨?_, ?_, (Finset.card_insert_le j T).trans (Nat.add_le_add_right hwf.2.2 1)⟩
    · simp only [Finset.mem_insert, not_or]; exact ⟨hne.1, hwf.1⟩
    · simp only [Finset.mem_insert, not_or]; exact ⟨hne.2, hwf.2.1⟩
  | invDiag T a =>
    refine ⟨?_, (Finset.card_insert_le j T).trans (Nat.add_le_add_right hwf.2 1)⟩
    simp only [Finset.mem_insert, not_or]; exact ⟨hne, hwf.1⟩

theorem atomAddT_noEndpoint {j j' : Fin N} {a : ResAtom N} (hne : AtomNoEndpoint j' a) :
    AtomNoEndpoint j' (atomAddT j a) := by
  cases a <;> exact hne

theorem atomExpandRem_props {d : ℕ} {j : Fin N} {a : ResAtom N}
    (hwf : AtomWF d a) (hne : AtomNoEndpoint j a) {s : ℂ} {L : List (ResAtom N)}
    (hrem : atomExpandRem j a = some (s, L)) :
    ‖s‖ = 1 ∧ (∀ b ∈ L, AtomWF (d + 1) b) ∧
      (∀ j' : Fin N, j' ≠ j → AtomNoEndpoint j' a → ∀ b ∈ L, AtomNoEndpoint j' b) ∧
      L.countP isOffDiagAtom ≥ (if isOffDiagAtom a then 1 else 0) + 1 ∧
      L.countP isInvDiagAtom ≤ (if isInvDiagAtom a then 1 else 0) + 2 ∧
      L.length ≤ 5 := by
  cases a with
  | entry T u v =>
    simp only [atomExpandRem] at hrem
    by_cases hjT : j ∈ T
    · simp [hjT] at hrem
    · simp only [hjT, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrem
      rcases hrem with ⟨rfl, rfl⟩
      have hd1 : T.card ≤ d + 1 := Nat.le_succ_of_le hwf.2.2
      have hoff_u : decide (u ≠ j) = true := decide_eq_true hne.1
      have hoff_v : decide (j ≠ v) = true := decide_eq_true hne.2.symm
      refine ⟨by simp, ?_, ?_, ?_, ?_, by simp⟩
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact ⟨hwf.1, hjT, hd1⟩
        · exact ⟨hjT, hwf.2.1, hd1⟩
        · exact ⟨hjT, hd1⟩
      · intro j' hj' hne' b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact ⟨hne'.1, hj'.symm⟩
        · exact ⟨hj'.symm, hne'.2⟩
        · exact hj'.symm
      · simp only [List.countP_cons, List.countP_nil, isOffDiagAtom, hoff_u, hoff_v,
          Bool.false_eq_true, ↓reduceIte]
        by_cases huv : u ≠ v <;> simp [huv]
      · simp [List.countP_cons, isInvDiagAtom]
  | invDiag T u =>
    simp only [atomExpandRem] at hrem
    by_cases hjT : j ∈ T
    · simp [hjT] at hrem
    · simp only [hjT, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrem
      rcases hrem with ⟨rfl, rfl⟩
      have hd1 : T.card ≤ d + 1 := Nat.le_succ_of_le hwf.2
      have hd_ins : (insert j T).card ≤ d + 1 :=
        (Finset.card_insert_le j T).trans (Nat.add_le_add_right hwf.2 1)
      have hu_ins : u ∉ insert j T := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hne, hwf.1⟩
      have hoff_u : decide (u ≠ j) = true := decide_eq_true hne
      have hoff_u' : decide (j ≠ u) = true := decide_eq_true hne.symm
      refine ⟨by simp, ?_, ?_, ?_, ?_, by simp⟩
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hwf.1, hjT, hd1⟩
        · exact ⟨hjT, hwf.1, hd1⟩
        · exact ⟨hwf.1, hd1⟩
        · exact ⟨hu_ins, hd_ins⟩
        · exact ⟨hjT, hd1⟩
      · intro j' hj' hne' b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hne', hj'.symm⟩
        · exact ⟨hj'.symm, hne'⟩
        · exact hne'
        · exact hne'
        · exact hj'.symm
      · simp [isOffDiagAtom, hoff_u, hoff_u']
      · simp [List.countP_cons, isInvDiagAtom]

theorem evalAtom_eq_addT_add_rem {z : ℂ} (hz : z.im ≠ 0) (x : UpperIdx N → ℂ)
    {d : ℕ} {j : Fin N} {a : ResAtom N} (hwf : AtomWF d a) (hne : AtomNoEndpoint j a) :
    evalAtom z x a = evalAtom z x (atomAddT j a) +
      match atomExpandRem j a with
      | none => 0
      | some (s, L) => s * (L.map (evalAtom z x)).prod := by
  have hH := isHermitian_hermOfUpper x
  cases a with
  | entry T u v =>
    simp only [atomExpandRem]
    split_ifs with hjT
    · simp only [atomAddT, Finset.insert_eq_of_mem hjT, add_zero]
    · have hu : u ∉ insert j T := by simp only [Finset.mem_insert, not_or]; exact ⟨hne.1, hwf.1⟩
      have hv : v ∉ insert j T := by simp only [Finset.mem_insert, not_or]; exact ⟨hne.2, hwf.2.1⟩
      have h := minorResEntry_insert hH hz hjT hu hv
      simp only [evalAtom, atomAddT, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, one_mul]
      rw [h, div_eq_mul_inv, mul_assoc]
  | invDiag T u =>
    simp only [atomExpandRem]
    split_ifs with hjT
    · simp only [atomAddT, Finset.insert_eq_of_mem hjT, add_zero]
    · have hu : u ∉ insert j T := by simp only [Finset.mem_insert, not_or]; exact ⟨hne, hwf.1⟩
      have h := inv_minorResEntry_self_insert hH hz hjT hu
      simp only [evalAtom, atomAddT, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one]
      conv_lhs => rw [h]
      rw [sub_eq_add_neg, div_eq_mul_inv, mul_inv, mul_inv]
      ring

/-- Telescoping remainder list for expanding index `j` out of a product of resolvent atoms. -/
def expandListRem (j : Fin N) : List (ResAtom N) → List (ℂ × List (ResAtom N))
  | [] => []
  | a :: rest =>
    let tail := (expandListRem j rest).map fun p ↦ (p.1, atomAddT j a :: p.2)
    match atomExpandRem j a with
    | none => tail
    | some (s, L) => (s, L ++ rest) :: tail

theorem list_evalAtom_prod_eq {z : ℂ} (hz : z.im ≠ 0) (x : UpperIdx N → ℂ)
    {d : ℕ} {j : Fin N} (L : List (ResAtom N))
    (hwf : ∀ a ∈ L, AtomWF d a) (hne : ∀ a ∈ L, AtomNoEndpoint j a) :
    (L.map (evalAtom z x)).prod =
      ((L.map (atomAddT j)).map (evalAtom z x)).prod +
        ((expandListRem j L).map fun p ↦ p.1 * (p.2.map (evalAtom z x)).prod).sum := by
  induction L with
  | nil => simp [expandListRem]
  | cons a rest ih =>
    have ha_wf : AtomWF d a := hwf a (List.mem_cons_self ..)
    have ha_ne : AtomNoEndpoint j a := hne a (List.mem_cons_self ..)
    have hrest_wf : ∀ b ∈ rest, AtomWF d b := fun b hb ↦ hwf b (List.mem_cons_of_mem a hb)
    have hrest_ne : ∀ b ∈ rest, AtomNoEndpoint j b :=
      fun b hb ↦ hne b (List.mem_cons_of_mem a hb)
    have hih := ih hrest_wf hrest_ne
    have ha_eq := evalAtom_eq_addT_add_rem hz x ha_wf ha_ne
    have htail_sum :
        (((expandListRem j rest).map fun p ↦ (p.1, atomAddT j a :: p.2)).map
          fun p ↦ p.1 * (p.2.map (evalAtom z x)).prod).sum =
        evalAtom z x (atomAddT j a) *
          ((expandListRem j rest).map fun p ↦ p.1 * (p.2.map (evalAtom z x)).prod).sum := by
      rw [List.map_map]
      induction expandListRem j rest with
      | nil => simp
      | cons q qs ihq =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.prod_cons, mul_add]
        rw [← ihq]
        ring
    simp only [List.map_cons, List.prod_cons, expandListRem]
    cases hrem : atomExpandRem j a with
    | none =>
      rw [hrem] at ha_eq
      simp only [add_zero] at ha_eq
      rw [ha_eq, hih, mul_add, htail_sum]
    | some p =>
      rcases p with ⟨s, rem⟩
      rw [hrem] at ha_eq
      simp only [List.map_cons, List.sum_cons, List.map_append, List.prod_append]
      rw [ha_eq, add_mul, hih, mul_add, htail_sum]
      ring

theorem expandListRem_props {d : ℕ} {j : Fin N} (L : List (ResAtom N))
    (hwf : ∀ a ∈ L, AtomWF d a) (hne : ∀ a ∈ L, AtomNoEndpoint j a) :
    (expandListRem j L).length ≤ L.length ∧
    ∀ p ∈ expandListRem j L,
      ‖p.1‖ = 1 ∧ (∀ b ∈ p.2, AtomWF (d + 1) b) ∧
      (∀ j' : Fin N, j' ≠ j → (∀ a ∈ L, AtomNoEndpoint j' a) → ∀ b ∈ p.2, AtomNoEndpoint j' b) ∧
      p.2.countP isOffDiagAtom ≥ L.countP isOffDiagAtom + 1 ∧
      p.2.countP isInvDiagAtom ≤ L.countP isInvDiagAtom + 2 ∧
      p.2.length ≤ L.length + 4 := by
  induction L with
  | nil => simp [expandListRem]
  | cons a rest ih =>
    have ha_wf : AtomWF d a := hwf a (List.mem_cons_self ..)
    have ha_ne : AtomNoEndpoint j a := hne a (List.mem_cons_self ..)
    have hrest_wf : ∀ b ∈ rest, AtomWF d b := fun b hb ↦ hwf b (List.mem_cons_of_mem a hb)
    have hrest_ne : ∀ b ∈ rest, AtomNoEndpoint j b :=
      fun b hb ↦ hne b (List.mem_cons_of_mem a hb)
    obtain ⟨hlen_r, hmem_r⟩ := ih hrest_wf hrest_ne
    have htail_prop : ∀ q ∈ (expandListRem j rest).map (fun p ↦ (p.1, atomAddT j a :: p.2)),
        ‖q.1‖ = 1 ∧ (∀ b ∈ q.2, AtomWF (d + 1) b) ∧
        (∀ j' : Fin N, j' ≠ j → (∀ c ∈ a :: rest, AtomNoEndpoint j' c) →
          ∀ b ∈ q.2, AtomNoEndpoint j' b) ∧
        q.2.countP isOffDiagAtom ≥ (a :: rest).countP isOffDiagAtom + 1 ∧
        q.2.countP isInvDiagAtom ≤ (a :: rest).countP isInvDiagAtom + 2 ∧
        q.2.length ≤ (a :: rest).length + 4 := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      obtain ⟨hs, hwf_p, hne_p, hoff_p, hinv_p, hlen_p⟩ := hmem_r p hp
      refine ⟨hs, ?_, ?_, ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact atomAddT_wf ha_wf ha_ne
        · exact hwf_p b hb'
      · intro j' hj' hne' b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact atomAddT_noEndpoint (hne' a (List.mem_cons_self ..))
        · exact hne_p j' hj' (fun c hc ↦ hne' c (List.mem_cons_of_mem a hc)) b hb'
      · simp only [List.countP_cons, atomAddT_isOffDiag]; omega
      · simp only [List.countP_cons, atomAddT_isInvDiag]; omega
      · simp only [List.length_cons]; omega
    simp only [expandListRem]
    cases hrem : atomExpandRem j a with
    | none =>
      refine ⟨?_, htail_prop⟩
      simp only [List.length_map, List.length_cons]; omega
    | some pair =>
      rcases pair with ⟨s, rem⟩
      obtain ⟨hs, hwf_rem, hne_rem, hoff_rem, hinv_rem, hlen_rem⟩ :=
        atomExpandRem_props ha_wf ha_ne hrem
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, List.length_map]; omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq_tail
        · refine ⟨hs, ?_, ?_, ?_, ?_, ?_⟩
          · intro b hb
            rcases List.mem_append.mp hb with hb1 | hb2
            · exact hwf_rem b hb1
            · exact atomWF_mono (Nat.le_succ d) (hrest_wf b hb2)
          · intro j' hj' hne' b hb
            rcases List.mem_append.mp hb with hb1 | hb2
            · exact hne_rem j' hj' (hne' a (List.mem_cons_self ..)) b hb1
            · exact hne' b (List.mem_cons_of_mem a hb2)
          · simp only [List.countP_append, List.countP_cons]; omega
          · simp only [List.countP_append, List.countP_cons]; omega
          · simp only [List.length_append, List.length_cons]; omega
        · exact htail_prop q hq_tail

/-- Body kind of a fluctuation-averaging factor: either base `(G^{(T)}_{ii})⁻¹` or an expanded
product of resolvent atoms. -/
inductive ResFactorKind (N : ℕ) : Type
  | base (T : Finset (Fin N))
  | expanded (sign : ℂ) (atoms : List (ResAtom N))

/-- A single fluctuation factor `conjBool conj (Q_{idx} body)` in the `2p`-th moment expansion. -/
structure ResFactor (N : ℕ) : Type where
  /-- Fluctuation row/column index `i` of `Q_i`. -/
  idx : Fin N
  /-- Whether complex conjugation is applied to the factor. -/
  conj : Bool
  /-- Underlying resolvent body before applying `Q_{idx}`. -/
  kind : ResFactorKind N

/-- Evaluate the inner resolvent body of a factor before applying `Q_{idx}`. -/
noncomputable def evalBody (z : ℂ) (x : UpperIdx N → ℂ) (f : ResFactor N) : ℂ :=
  match f.kind with
  | .base T => (minorResEntry (hermOfUpper x) z T f.idx f.idx)⁻¹
  | .expanded s atoms => s * (atoms.map (evalAtom z x)).prod

/-- Evaluate a fluctuation factor `conjBool f.conj (Q_{f.idx} (evalBody z · f) x)`. -/
noncomputable def evalFactor (μ : UpperIdx N → Measure ℂ) (z : ℂ)
    (f : ResFactor N) (x : UpperIdx N → ℂ) : ℂ :=
  conjBool f.conj (rowColFluct μ f.idx (fun y ↦ evalBody z y f) x)

/-- Effective smallness degree of a factor in powers of `Φ`. -/
def factorEffDeg (f : ResFactor N) : ℕ :=
  match f.kind with
  | .base _ => 1
  | .expanded _ atoms => atoms.countP isOffDiagAtom

/-- Number of reciprocal-diagonal atoms inside a factor. -/
def factorInvCount (f : ResFactor N) : ℕ :=
  match f.kind with
  | .base _ => 1
  | .expanded _ atoms => atoms.countP isInvDiagAtom

/-- Total atom list length of a factor (`1` for a base factor). -/
def factorAtomLen (f : ResFactor N) : ℕ :=
  match f.kind with
  | .base _ => 1
  | .expanded _ atoms => atoms.length

/-- Well-formedness of a factor with minor index set cardinality bounded by `d`. -/
def FactorWF (d : ℕ) (f : ResFactor N) : Prop :=
  match f.kind with
  | .base T => f.idx ∉ T ∧ T.card ≤ d
  | .expanded s atoms => ‖s‖ = 1 ∧ (∀ a ∈ atoms, AtomWF d a) ∧ 2 ≤ atoms.countP isOffDiagAtom

/-- Predicate asserting that index `j` is neither `f.idx` nor an endpoint of any atom in `f`. -/
def FactorNoEndpoint (j : Fin N) (f : ResFactor N) : Prop :=
  f.idx ≠ j ∧
  match f.kind with
  | .base _ => True
  | .expanded _ atoms => ∀ a ∈ atoms, AtomNoEndpoint j a

/-- Predicate asserting that index `j` belongs to the minor set of every atom in `f`. -/
def FactorHasInT (j : Fin N) (f : ResFactor N) : Prop :=
  match f.kind with
  | .base T => j ∈ T
  | .expanded _ atoms => ∀ a ∈ atoms, AtomHasInT j a

theorem factorWF_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {f : ResFactor N} (hf : FactorWF d₁ f) :
    FactorWF d₂ f := by
  cases hk : f.kind with
  | base T =>
    simp only [FactorWF, hk] at hf ⊢
    exact ⟨hf.1, hf.2.trans hd⟩
  | expanded s atoms =>
    simp only [FactorWF, hk] at hf ⊢
    exact ⟨hf.1, fun a ha ↦ atomWF_mono hd (hf.2.1 a ha), hf.2.2⟩

theorem measurable_evalBody (z : ℂ) (f : ResFactor N) :
    Measurable (fun x : UpperIdx N → ℂ ↦ evalBody z x f) := by
  cases hk : f.kind with
  | base T =>
    have heq : (fun x : UpperIdx N → ℂ ↦ evalBody z x f) =
        fun x ↦ (minorResEntry (hermOfUpper x) z T f.idx f.idx)⁻¹ := by
      ext x; simp [evalBody, hk]
    rw [heq]
    exact (measurable_minorResEntry_hermOfUpper z T f.idx f.idx).inv
  | expanded s atoms =>
    have heq : (fun x : UpperIdx N → ℂ ↦ evalBody z x f) =
        fun x ↦ s * (atoms.map (evalAtom z x)).prod := by
      ext x; simp [evalBody, hk]
    rw [heq]
    clear hk heq
    refine measurable_const.mul ?_
    induction atoms with
    | nil => simp
    | cons a rest ih =>
      convert (measurable_evalAtom z a).mul ih using 1
      ext x
      simp [List.map_cons, List.prod_cons]

theorem stronglyMeasurable_evalFactor (μ : UpperIdx N → Measure ℂ)
    [∀ q, SigmaFinite (μ q)] (z : ℂ) (f : ResFactor N) :
    StronglyMeasurable (evalFactor μ z f) := by
  have hfl := stronglyMeasurable_rowColFluct μ f.idx (measurable_evalBody z f).stronglyMeasurable
  cases hc : f.conj with
  | false =>
    have heq : evalFactor μ z f = rowColFluct μ f.idx (fun y ↦ evalBody z y f) := by
      ext x; simp [evalFactor, conjBool, hc]
    rwa [heq]
  | true =>
    have heq : evalFactor μ z f =
        fun x ↦ star (rowColFluct μ f.idx (fun y ↦ evalBody z y f) x) := by
      ext x; simp [evalFactor, conjBool, hc]
    rw [heq]
    exact Complex.continuous_conj.comp_stronglyMeasurable hfl

theorem indepOfRowCol_evalFactor (μ : UpperIdx N → Measure ℂ) (z : ℂ) {j : Fin N}
    {f : ResFactor N} (h : FactorHasInT j f) :
    IndepOfRowCol j (evalFactor μ z f) := by
  have hbody : IndepOfRowCol j (fun y ↦ evalBody z y f) := by
    cases hk : f.kind with
    | base T =>
      simp only [FactorHasInT, hk] at h
      have h1 := indepOfRowCol_minorResEntry z h f.idx f.idx
      rw [indepOfRowCol_def] at h1 ⊢
      intro x x' heq
      simp only [evalBody, hk, h1 x x' heq]
    | expanded s atoms =>
      simp only [FactorHasInT, hk] at h
      rw [indepOfRowCol_def]
      intro x x' heq
      simp only [evalBody, hk]
      congr 1
      refine congrArg List.prod (List.map_congr_left fun a ha ↦ ?_)
      exact (indepOfRowCol_def j _).mp (indepOfRowCol_evalAtom z (h a ha)) x x' heq
  exact indepOfRowCol_conjBool f.conj (indepOfRowCol_rowColFluct_of_indep μ f.idx j hbody)

/-- Insert index `j` into the minor index set of every atom inside a factor. -/
def factorAddT (j : Fin N) (f : ResFactor N) : ResFactor N :=
  match f.kind with
  | .base T => { f with kind := .base (insert j T) }
  | .expanded s atoms => { f with kind := .expanded s (atoms.map (atomAddT j)) }

/-- Remainder factor list produced when expanding index `j` out of a factor. -/
def expandFactorRem (j : Fin N) (f : ResFactor N) : List (ResFactor N) :=
  match f.kind with
  | .base T =>
    if j ∈ T then []
    else [⟨f.idx, f.conj, .expanded (-1)
      [.entry T f.idx j, .entry T j f.idx, .invDiag T f.idx,
        .invDiag (insert j T) f.idx, .invDiag T j]⟩]
  | .expanded s atoms =>
    (expandListRem j atoms).map fun p ↦ ⟨f.idx, f.conj, .expanded (s * p.1) p.2⟩

theorem factorAddT_props {d : ℕ} {j : Fin N} {f : ResFactor N}
    (hwf : FactorWF d f) (hne : FactorNoEndpoint j f) :
    FactorHasInT j (factorAddT j f) ∧ FactorWF (d + 1) (factorAddT j f) ∧
    (∀ j' : Fin N, FactorNoEndpoint j' f → FactorNoEndpoint j' (factorAddT j f)) ∧
    factorEffDeg (factorAddT j f) = factorEffDeg f ∧
    factorInvCount (factorAddT j f) = factorInvCount f ∧
    factorAtomLen (factorAddT j f) = factorAtomLen f := by
  cases hk : f.kind with
  | base T =>
    simp only [FactorWF, FactorNoEndpoint, hk] at hwf hne
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [factorAddT, FactorHasInT, hk]
    · simp only [factorAddT, FactorWF, hk]
      refine ⟨?_, (Finset.card_insert_le j T).trans (Nat.add_le_add_right hwf.2 1)⟩
      simp only [Finset.mem_insert, not_or]; exact ⟨hne.1, hwf.1⟩
    · intro j' hne'
      simp only [FactorNoEndpoint, hk] at hne'
      simp [factorAddT, FactorNoEndpoint, hk, hne'.1]
    · simp [factorAddT, factorEffDeg, hk]
    · simp [factorAddT, factorInvCount, hk]
    · simp [factorAddT, factorAtomLen, hk]
  | expanded s atoms =>
    simp only [FactorWF, FactorNoEndpoint, hk] at hwf hne
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [factorAddT, FactorHasInT, hk]
      intro a ha
      rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
      exact atomAddT_hasInT j b
    · simp only [factorAddT, FactorWF, hk]
      refine ⟨hwf.1, ?_, ?_⟩
      · intro a ha
        rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
        exact atomAddT_wf (hwf.2.1 b hb) (hne.2 b hb)
      · rw [List.countP_map]
        have heq : isOffDiagAtom ∘ atomAddT j = isOffDiagAtom := funext (atomAddT_isOffDiag j)
        rw [heq]; exact hwf.2.2
    · intro j' hne'
      simp only [FactorNoEndpoint, hk] at hne'
      simp only [factorAddT, FactorNoEndpoint, hk]
      refine ⟨hne'.1, fun a ha ↦ ?_⟩
      rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
      exact atomAddT_noEndpoint (hne'.2 b hb)
    · simp only [factorAddT, factorEffDeg, hk, List.countP_map]
      have heq : isOffDiagAtom ∘ atomAddT j = isOffDiagAtom := funext (atomAddT_isOffDiag j)
      rw [heq]
    · simp only [factorAddT, factorInvCount, hk, List.countP_map]
      have heq : isInvDiagAtom ∘ atomAddT j = isInvDiagAtom := funext (atomAddT_isInvDiag j)
      rw [heq]
    · simp [factorAddT, factorAtomLen, hk]

theorem expandFactorRem_props {d : ℕ} {j : Fin N} {f : ResFactor N}
    (hwf : FactorWF d f) (hne : FactorNoEndpoint j f) :
    (expandFactorRem j f).length ≤ factorAtomLen f ∧
    ∀ g ∈ expandFactorRem j f,
      FactorWF (d + 1) g ∧
      (∀ j' : Fin N, j' ≠ j → FactorNoEndpoint j' f → FactorNoEndpoint j' g) ∧
      factorEffDeg g ≥ factorEffDeg f + 1 ∧
      factorInvCount g ≤ factorInvCount f + 2 ∧
      factorAtomLen g ≤ factorAtomLen f + 4 := by
  cases hk : f.kind with
  | base T =>
    simp only [FactorWF, FactorNoEndpoint, hk] at hwf hne
    simp only [expandFactorRem, factorAtomLen, hk]
    split_ifs with hjT
    · simp
    · refine ⟨by simp, ?_⟩
      intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      have hd1 : T.card ≤ d + 1 := Nat.le_succ_of_le hwf.2
      have hd_ins : (insert j T).card ≤ d + 1 :=
        (Finset.card_insert_le j T).trans (Nat.add_le_add_right hwf.2 1)
      have hi_ins : f.idx ∉ insert j T := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hne.1, hwf.1⟩
      have hne1 : decide (f.idx ≠ j) = true := decide_eq_true hne.1
      have hne2 : decide (j ≠ f.idx) = true := decide_eq_true hne.1.symm
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [FactorWF]
        refine ⟨by simp, ?_, by simp [isOffDiagAtom, hne1, hne2]⟩
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hwf.1, hjT, hd1⟩
        · exact ⟨hjT, hwf.1, hd1⟩
        · exact ⟨hwf.1, hd1⟩
        · exact ⟨hi_ins, hd_ins⟩
        · exact ⟨hjT, hd1⟩
      · intro j' hj' hne'
        simp only [FactorNoEndpoint, hk] at hne'
        simp only [FactorNoEndpoint]
        refine ⟨hne'.1, fun b hb ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hne'.1, hj'.symm⟩
        · exact ⟨hj'.symm, hne'.1⟩
        · exact hne'.1
        · exact hne'.1
        · exact hj'.symm
      · simp [factorEffDeg, hk, isOffDiagAtom, hne1, hne2]
      · simp [List.countP_cons, factorInvCount, hk, isInvDiagAtom]
      · simp
  | expanded s atoms =>
    simp only [FactorWF, FactorNoEndpoint, hk] at hwf hne
    obtain ⟨hlen, hmem⟩ := expandListRem_props atoms hwf.2.1 hne.2
    simp only [expandFactorRem, factorAtomLen, hk]
    refine ⟨by simpa using hlen, ?_⟩
    intro g hg
    rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
    obtain ⟨hs, hwf_p, hne_p, hoff_p, hinv_p, hlen_p⟩ := hmem p hp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [FactorWF]
      exact ⟨by rw [norm_mul, hwf.1, hs, mul_one], hwf_p, by omega⟩
    · intro j' hj' hne'
      simp only [FactorNoEndpoint, hk] at hne'
      exact ⟨hne'.1, hne_p j' hj' hne'.2⟩
    · simp only [factorEffDeg, hk]; omega
    · simp only [factorInvCount, hk]; omega
    · omega

theorem evalBody_eq_addT_add_sum_rem {z : ℂ} (hz : z.im ≠ 0) (x : UpperIdx N → ℂ)
    {d : ℕ} {j : Fin N} {f : ResFactor N} (hwf : FactorWF d f) (hne : FactorNoEndpoint j f) :
    evalBody z x f = evalBody z x (factorAddT j f) +
      ((expandFactorRem j f).map (fun g ↦ evalBody z x g)).sum := by
  cases hk : f.kind with
  | base T =>
    simp only [FactorWF, FactorNoEndpoint, hk] at hwf hne
    simp only [evalBody, factorAddT, expandFactorRem, hk]
    split_ifs with hjT
    · simp [Finset.insert_eq_of_mem hjT]
    · have hi : f.idx ∉ insert j T := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hne.1, hwf.1⟩
      have h := inv_minorResEntry_self_insert (isHermitian_hermOfUpper x) hz hjT hi
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.prod_cons, List.prod_nil, mul_one, evalAtom]
      conv_lhs => rw [h]
      rw [sub_eq_add_neg, div_eq_mul_inv, mul_inv, mul_inv]
      ring
  | expanded s atoms =>
    simp only [FactorWF, FactorNoEndpoint, hk] at hwf hne
    have hl := list_evalAtom_prod_eq hz x atoms hwf.2.1 hne.2
    simp only [evalBody, factorAddT, expandFactorRem, hk, hl, mul_add]
    congr 1
    rw [List.map_map]
    induction expandListRem j atoms with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_add]
      rw [← ih]
      ring


@[simp] theorem conjBool_false (c : ℂ) : conjBool false c = c := rfl

@[simp] theorem conjBool_true (c : ℂ) : conjBool true c = star c := rfl

theorem evalAtom_entry (z : ℂ) (x : UpperIdx N → ℂ) (T : Finset (Fin N)) (a b : Fin N) :
    evalAtom z x (.entry T a b) = minorResEntry (hermOfUpper x) z T a b := rfl

theorem evalAtom_invDiag (z : ℂ) (x : UpperIdx N → ℂ) (T : Finset (Fin N)) (a : Fin N) :
    evalAtom z x (.invDiag T a) = (minorResEntry (hermOfUpper x) z T a a)⁻¹ := rfl

theorem evalBody_base (z : ℂ) (x : UpperIdx N → ℂ) (i : Fin N) (c : Bool) (T : Finset (Fin N)) :
    evalBody z x ⟨i, c, .base T⟩ = (minorResEntry (hermOfUpper x) z T i i)⁻¹ := rfl

theorem evalBody_expanded (z : ℂ) (x : UpperIdx N → ℂ) (i : Fin N) (c : Bool)
    (s : ℂ) (atoms : List (ResAtom N)) :
    evalBody z x ⟨i, c, .expanded s atoms⟩ = s * (atoms.map (evalAtom z x)).prod := rfl

theorem evalFactor_def (μ : UpperIdx N → Measure ℂ) (z : ℂ)
    (f : ResFactor N) (x : UpperIdx N → ℂ) :
    evalFactor μ z f x = conjBool f.conj (rowColFluct μ f.idx (fun y ↦ evalBody z y f) x) := rfl

@[simp] theorem factorEffDeg_base (i : Fin N) (c : Bool) (T : Finset (Fin N)) :
    factorEffDeg ⟨i, c, .base T⟩ = 1 := rfl

@[simp] theorem factorEffDeg_expanded (i : Fin N) (c : Bool)
    (s : ℂ) (atoms : List (ResAtom N)) :
    factorEffDeg ⟨i, c, .expanded s atoms⟩ = atoms.countP isOffDiagAtom := rfl

@[simp] theorem factorInvCount_base (i : Fin N) (c : Bool) (T : Finset (Fin N)) :
    factorInvCount ⟨i, c, .base T⟩ = 1 := rfl

@[simp] theorem factorInvCount_expanded (i : Fin N) (c : Bool)
    (s : ℂ) (atoms : List (ResAtom N)) :
    factorInvCount ⟨i, c, .expanded s atoms⟩ = atoms.countP isInvDiagAtom := rfl

@[simp] theorem factorAtomLen_base (i : Fin N) (c : Bool) (T : Finset (Fin N)) :
    factorAtomLen ⟨i, c, .base T⟩ = 1 := rfl

@[simp] theorem factorAtomLen_expanded (i : Fin N) (c : Bool)
    (s : ℂ) (atoms : List (ResAtom N)) :
    factorAtomLen ⟨i, c, .expanded s atoms⟩ = atoms.length := rfl

theorem factorWF_base (d : ℕ) (i : Fin N) (c : Bool) (T : Finset (Fin N)) :
    FactorWF d ⟨i, c, .base T⟩ ↔ i ∉ T ∧ T.card ≤ d := Iff.rfl

theorem factorWF_expanded (d : ℕ) (i : Fin N) (c : Bool) (s : ℂ) (atoms : List (ResAtom N)) :
    FactorWF d ⟨i, c, .expanded s atoms⟩ ↔
      ‖s‖ = 1 ∧ (∀ a ∈ atoms, AtomWF d a) ∧ 2 ≤ atoms.countP isOffDiagAtom := Iff.rfl

theorem factorNoEndpoint_base (j i : Fin N) (c : Bool) (T : Finset (Fin N)) :
    FactorNoEndpoint j ⟨i, c, .base T⟩ ↔ i ≠ j := by simp [FactorNoEndpoint]

theorem factorAddT_idx (j : Fin N) (f : ResFactor N) : (factorAddT j f).idx = f.idx := by
  cases hk : f.kind <;> simp [factorAddT, hk]

theorem factorAddT_conj (j : Fin N) (f : ResFactor N) : (factorAddT j f).conj = f.conj := by
  cases hk : f.kind <;> simp [factorAddT, hk]

theorem expandFactorRem_idx {j : Fin N} {f g : ResFactor N} (hg : g ∈ expandFactorRem j f) :
    g.idx = f.idx := by
  cases hk : f.kind with
  | base T =>
    simp only [expandFactorRem, hk] at hg
    split_ifs at hg
    · simp at hg
    · simp only [List.mem_singleton] at hg; subst hg; rfl
  | expanded s atoms =>
    simp only [expandFactorRem, hk] at hg
    rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl

theorem expandFactorRem_conj {j : Fin N} {f g : ResFactor N} (hg : g ∈ expandFactorRem j f) :
    g.conj = f.conj := by
  cases hk : f.kind with
  | base T =>
    simp only [expandFactorRem, hk] at hg
    split_ifs at hg
    · simp at hg
    · simp only [List.mem_singleton] at hg; subst hg; rfl
  | expanded s atoms =>
    simp only [expandFactorRem, hk] at hg
    rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl

end

end ProbabilityTheory
