module

public import PaperLib.Probability.Independence.NegativeAssociation

import PaperLib.Probability.Concentration.Bennett

/-!
# Multinomial Negative Association and Chernoff–Hoeffding Lower-Tail Concentration

This module extends the Joag-Dev–Proschan theory of negatively associated random families
(`ProbabilityTheory.IsNegAssociated`) to categorical trial indicators, multinomial bin occupancy
counts, doubly-occupied bin indicators, Chernoff–Hoeffding lower-tail concentration bounds for
negatively associated `[0, 1]`-valued random variables, and an explicit finite multinomial
separation witness:

* **Single-trial categorical indicators**: for any measurable map `Z : Ω → ι` into a space with
  measurable singletons on a probability space `(Ω, P)`, the indicator family
  `c ↦ (ω ↦ if Z ω = c then (1 : ℝ) else 0)` is negatively associated
  (`ProbabilityTheory.isNegAssociated_indicator_eq`).
* **Independent trials and multinomial counts**: for mutually independent measurable variables
  `Z : Fin n → Ω → ι`, the joint trial-category indicator family
  `(i, c) ↦ (ω ↦ if Z i ω = c then (1 : ℝ) else 0)` is negatively associated
  (`ProbabilityTheory.isNegAssociated_pi_indicator_eq`), and summing across trials over disjoint
  bin blocks establishes negative association of the multinomial occupancy counts
  `c ↦ #{i : Z i ω = c}` (`ProbabilityTheory.isNegAssociated_multinomialCounts`).
* **Doubly-occupied bin indicators**: composing bin counts with the monotone threshold indicator
  `t ↦ 1_{t ≥ 2}` proves negative association of the doubly-occupied bin indicator family
  (`ProbabilityTheory.isNegAssociated_multinomialDoubleOccupancy`).
* **Chernoff–Hoeffding lower tail under negative association**: Laplace-transform
  sub-multiplicativity
  `∫ ω, ∏ i ∈ s, exp (-lam * X i ω) ∂P ≤ ∏ i ∈ s, ∫ ω, exp (-lam * X i ω) ∂P` for `0 ≤ lam`
  (`ProbabilityTheory.IsNegAssociated.integral_prod_exp_neg_mul_le`), unit-interval chord
  convexity (`ProbabilityTheory.exp_neg_mul_le_of_mem_Icc`), general `δ ∈ [0, 1)` and `δ = 1 / 2`
  lower-tail Chernoff–Hoeffding bounds
  (`ProbabilityTheory.IsNegAssociated.measureReal_finsetSum_le_chernoff`,
  `ProbabilityTheory.IsNegAssociated.measureReal_finsetSum_le_half_mean`), and lower-tail bounds
  for doubly-occupied multinomial bins
  (`ProbabilityTheory.measureReal_multinomialDoubleOccupancy_le_chernoff`,
  `ProbabilityTheory.measureReal_multinomialDoubleOccupancy_le`).
* **Non-vacuity and separation witness**: on the uniform product space `Fin 3 → Fin 2`, the
  multinomial bin counts and double-occupancy indicators are negatively associated with exact
  off-diagonal bin covariance `cov[N 0, N 1; P] = -3 / 4 < 0`, separating negative association
  from independence (`ProbabilityTheory.exists_nontrivial_multinomial_negative_association`).

## Main declarations

* `ProbabilityTheory.isNegAssociated_indicator_eq`
* `ProbabilityTheory.isNegAssociated_pi_indicator_eq`
* `ProbabilityTheory.isNegAssociated_multinomialCounts`
* `ProbabilityTheory.isNegAssociated_multinomialDoubleOccupancy`
* `ProbabilityTheory.IsNegAssociated.integral_prod_exp_neg_mul_le`
* `ProbabilityTheory.exp_neg_mul_le_of_mem_Icc`
* `ProbabilityTheory.IsNegAssociated.measureReal_finsetSum_le_chernoff`
* `ProbabilityTheory.IsNegAssociated.measureReal_finsetSum_le_half_mean`
* `ProbabilityTheory.measureReal_multinomialDoubleOccupancy_le_chernoff`
* `ProbabilityTheory.measureReal_multinomialDoubleOccupancy_le`
* `ProbabilityTheory.exists_nontrivial_multinomial_negative_association`
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Single-trial categorical indicators and multinomial occupancy counts -/

section MultinomialCounts

/-- **Single-trial categorical indicator negative association**: for any function
`Z : Ω → ι` into a type with decidable equality on a probability space
`(Ω, P)`, the indicator family `fun c ω ↦ if Z ω = c then (1 : ℝ) else 0` is negatively
associated under `P`. -/
theorem isNegAssociated_indicator_eq {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → ι) :
    IsNegAssociated (fun (c : ι) (ω : Ω) ↦ if Z ω = c then (1 : ℝ) else 0) P := by
  rw [isNegAssociated_iff]
  intro A B hAB f g hf hg _ _ hf2 hg2
  let X : ι → Ω → ℝ := fun c ω ↦ if Z ω = c then (1 : ℝ) else 0
  let F : Ω → ℝ := fun ω ↦ f (fun i : A ↦ X i.1 ω)
  let G : Ω → ℝ := fun ω ↦ g (fun j : B ↦ X j.1 ω)
  let f₀ : ℝ := f 0
  let g₀ : ℝ := g 0
  have hF_ge : ∀ ω, f₀ ≤ F ω := fun ω ↦ hf fun i ↦ by
    change (0 : ℝ) ≤ if Z ω = i.1 then 1 else 0
    split_ifs <;> norm_num
  have hG_ge : ∀ ω, g₀ ≤ G ω := fun ω ↦ hg fun j ↦ by
    change (0 : ℝ) ≤ if Z ω = j.1 then 1 else 0
    split_ifs <;> norm_num
  have hprod_zero : ∀ ω, (F ω - f₀) * (G ω - g₀) = 0 := fun ω ↦ by
    by_cases hωA : Z ω ∈ A
    · have hωB : Z ω ∉ B := Finset.disjoint_left.mp hAB hωA
      have hG_eq : G ω = g₀ := by
        refine congrArg g (funext fun j ↦ ?_)
        have hne : Z ω ≠ j.1 := fun heq ↦ hωB (heq ▸ j.2)
        simp [X, hne]
      rw [hG_eq, sub_self, mul_zero]
    · have hF_eq : F ω = f₀ := by
        refine congrArg f (funext fun i ↦ ?_)
        have hne : Z ω ≠ i.1 := fun heq ↦ hωA (heq ▸ i.2)
        simp [X, hne]
      rw [hF_eq, sub_self, zero_mul]
  have hFi : Integrable F P := hf2.integrable one_le_two
  have hGi : Integrable G P := hg2.integrable one_le_two
  have hFGi : Integrable (fun ω ↦ F ω * G ω) P := hf2.integrable_mul hg2
  have hint_prod :
      ∫ ω, (F ω * G ω - F ω * g₀ - f₀ * G ω + f₀ * g₀) ∂P =
        ∫ ω, F ω * G ω ∂P - (∫ ω, F ω ∂P) * g₀ - f₀ * (∫ ω, G ω ∂P) + f₀ * g₀ := by
    have h1 : Integrable (fun ω ↦ F ω * G ω - F ω * g₀) P := hFGi.sub (hFi.mul_const g₀)
    have h2 : Integrable (fun ω ↦ F ω * G ω - F ω * g₀ - f₀ * G ω) P :=
      h1.sub (hGi.const_mul f₀)
    rw [integral_add h2 (integrable_const (f₀ * g₀)),
      integral_sub h1 (hGi.const_mul f₀), integral_sub hFGi (hFi.mul_const g₀),
      integral_mul_const, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hzero_eq : ∫ ω, (F ω * G ω - F ω * g₀ - f₀ * G ω + f₀ * g₀) ∂P = 0 := by
    have hfun : (fun ω ↦ F ω * G ω - F ω * g₀ - f₀ * G ω + f₀ * g₀) = fun _ ↦ (0 : ℝ) := by
      ext ω
      have h0 := hprod_zero ω
      linarith
    rw [hfun, integral_zero]
  have hF_sub_nn : 0 ≤ ∫ ω, F ω ∂P - f₀ := by
    have h := integral_sub hFi (integrable_const f₀)
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    rw [← h]
    exact integral_nonneg fun ω ↦ sub_nonneg.mpr (hF_ge ω)
  have hG_sub_nn : 0 ≤ ∫ ω, G ω ∂P - g₀ := by
    have h := integral_sub hGi (integrable_const g₀)
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    rw [← h]
    exact integral_nonneg fun ω ↦ sub_nonneg.mpr (hG_ge ω)
  rw [covariance_eq_sub hf2 hg2]
  simp only [Pi.mul_apply]
  nlinarith

/-- **Independent-trials categorical indicator negative association**: for `n : ℕ` mutually
independent measurable random elements `Z : Fin n → Ω → ι` into a space with measurable
singletons on a probability space `(Ω, P)`, the joint trial-category indicator family
`fun (p : Fin n × ι) ω ↦ if Z p.1 ω = p.2 then (1 : ℝ) else 0` is negatively associated under
`P`. -/
theorem isNegAssociated_pi_indicator_eq {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) {Z : Fin n → Ω → ι} (hZ_indep : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i)) :
    IsNegAssociated (fun (p : Fin n × ι) (ω : Ω) ↦ if Z p.1 ω = p.2 then (1 : ℝ) else 0) P := by
  induction n with
  | zero =>
    exact isNegAssociated_of_subsingleton _
  | succ n ih =>
    let Zinit : Fin n → Ω → ι := fun i ↦ Z i.castSucc
    let Zlast : Ω → ι := Z (Fin.last n)
    have hZinit_indep : iIndepFun Zinit P :=
      hZ_indep.precomp (Fin.castSucc_injective n)
    have hZinit_meas : ∀ i : Fin n, Measurable (Zinit i) := fun i ↦ hZ_meas i.castSucc
    have hNA_init :
        IsNegAssociated (fun (p : Fin n × ι) (ω : Ω) ↦
          if Zinit p.1 ω = p.2 then (1 : ℝ) else 0) P :=
      ih hZinit_indep hZinit_meas
    have hNA_last :
        IsNegAssociated (fun (c : ι) (ω : Ω) ↦ if Zlast ω = c then (1 : ℝ) else 0) P :=
      isNegAssociated_indicator_eq Zlast
    let X : (Fin n × ι) → Ω → ℝ := fun p ω ↦ if Zinit p.1 ω = p.2 then (1 : ℝ) else 0
    let Y : ι → Ω → ℝ := fun c ω ↦ if Zlast ω = c then (1 : ℝ) else 0
    let S : Finset (Fin (n + 1)) := Finset.univ.image Fin.castSucc
    let T : Finset (Fin (n + 1)) := {Fin.last n}
    have hST : Disjoint S T := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨i, _, hi⟩
      exact Fin.castSucc_ne_last i hi
    have h_ind_ST : IndepFun (fun ω (i : S) ↦ Z i.1 ω) (fun ω (j : T) ↦ Z j.1 ω) P :=
      hZ_indep.indepFun_finset S T hST hZ_meas
    let φ₁ : ((i : S) → ι) → (Fin n × ι → ℝ) := fun u p ↦
      if u ⟨p.1.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ = p.2 then 1 else 0
    let φ₂ : ((j : T) → ι) → (ι → ℝ) := fun v c ↦
      if v ⟨Fin.last n, Finset.mem_singleton_self _⟩ = c then 1 else 0
    have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun p ↦
      (Measurable.ite (measurableSet_singleton p.2) measurable_const measurable_const).comp
        (measurable_pi_apply _)
    have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun c ↦
      (Measurable.ite (measurableSet_singleton c) measurable_const measurable_const).comp
        (measurable_pi_apply _)
    have h_ind_XY : IndepFun (fun ω (p : Fin n × ι) ↦ X p ω) (fun ω (c : ι) ↦ Y c ω) P :=
      h_ind_ST.comp hφ₁ hφ₂
    have hX_meas : ∀ p : Fin n × ι, AEMeasurable (X p) P := fun p ↦
      (Measurable.ite (hZinit_meas p.1 (measurableSet_singleton p.2))
        measurable_const measurable_const).aemeasurable
    have hY_meas : ∀ c : ι, AEMeasurable (Y c) P := fun c ↦
      (Measurable.ite (hZ_meas (Fin.last n) (measurableSet_singleton c))
        measurable_const measurable_const).aemeasurable
    have hSum :
        IsNegAssociated (α := Sum.elim (fun _ : Fin n × ι ↦ ℝ) (fun _ : ι ↦ ℝ))
          (Sum.rec X Y) P :=
      h_ind_XY.isNegAssociated_sumElim hNA_init hNA_last hX_meas hY_meas
    let castSum :
        ∀ s : (Fin n × ι) ⊕ ι, Sum.elim (fun _ : Fin n × ι ↦ ℝ) (fun _ : ι ↦ ℝ) s → ℝ :=
      Sum.rec (fun _ x ↦ x) (fun _ x ↦ x)
    have hSum_real : IsNegAssociated (fun s ω ↦ castSum s (Sum.rec X Y s ω)) P :=
      hSum.comp_monotone_coord castSum
        (by rintro (p | c) <;> exact monotone_id)
        (by rintro (p | c) <;> exact measurable_id)
    let σ : Fin (n + 1) × ι → (Fin n × ι) ⊕ ι := fun p ↦
      if h : p.1.1 < n then Sum.inl (⟨p.1.1, h⟩, p.2) else Sum.inr p.2
    have hσ : Injective σ := by
      rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h
      change (if h : i₁.1 < n then Sum.inl ((⟨i₁.1, h⟩ : Fin n), c₁) else Sum.inr c₁) =
        (if h : i₂.1 < n then Sum.inl ((⟨i₂.1, h⟩ : Fin n), c₂) else Sum.inr c₂) at h
      by_cases h₁ : i₁.1 < n <;> by_cases h₂ : i₂.1 < n
      · simp only [h₁, h₂, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext (Fin.mk.inj h.1)) h.2
      · simp [h₁, h₂] at h
      · simp [h₁, h₂] at h
      · simp only [h₁, h₂, ↓reduceDIte, Sum.inr.injEq] at h
        have hi1 : i₁.1 = n := Nat.le_antisymm (Nat.lt_succ_iff.mp i₁.isLt) (not_lt.mp h₁)
        have hi2 : i₂.1 = n := Nat.le_antisymm (Nat.lt_succ_iff.mp i₂.isLt) (not_lt.mp h₂)
        exact Prod.ext (Fin.ext (hi1.trans hi2.symm)) h
    refine (hSum_real.reindex hσ).congr fun ⟨i, c⟩ ↦ Eventually.of_forall fun ω ↦ ?_
    dsimp [σ]
    by_cases hi : (i : ℕ) < n
    · rw [dite_eq_left hi]
      have hj : (⟨(i : ℕ), hi⟩ : Fin n).castSucc = i := Fin.ext rfl
      change X (⟨(i : ℕ), hi⟩, c) ω = if Z i ω = c then 1 else 0
      simp only [X, Zinit, hj]
    · rw [dite_eq_right hi]
      have hi_lt : (i : ℕ) < n + 1 := i.isLt
      have hvn : (Fin.last n : ℕ) = n := Fin.val_last n
      have hlast : Fin.last n = i := Fin.ext (by omega)
      change Y c ω = if Z i ω = c then 1 else 0
      simp only [Y, Zlast, hlast]

/-- **Multinomial occupancy count negative association**: for `n : ℕ` mutually independent
measurable random elements `Z : Fin n → Ω → ι` into a measurable space with measurable singletons
on a probability space `(Ω, P)`, the bin occupancy count family
`fun c ω ↦ ((Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card : ℝ)` is negatively associated
under `P`. -/
theorem isNegAssociated_multinomialCounts {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) {Z : Fin n → Ω → ι} (hZ_indep : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i)) :
    IsNegAssociated
      (fun (c : ι) (ω : Ω) ↦ ((Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card : ℝ)) P := by
  let W : (Fin n × ι) → Ω → ℝ := fun p ω ↦ if Z p.1 ω = p.2 then (1 : ℝ) else 0
  have hW : IsNegAssociated W P := isNegAssociated_pi_indicator_eq n hZ_indep hZ_meas
  let S : ι → Finset (Fin n × ι) := fun c ↦
    (Finset.univ : Finset (Fin n)).image (fun i ↦ (i, c))
  have hS : Pairwise (Disjoint on S) := fun c₁ c₂ hc ↦
    Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      rcases Finset.mem_image.mp hp₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨i₂, _, h2⟩
      exact hc (Prod.mk.inj h2).2.symm
  refine (hW.finsetSum_disjoint hS).congr fun c ↦ Eventually.of_forall fun ω ↦ ?_
  have hinj : Injective (fun i : Fin n ↦ (i, c)) := fun _ _ h ↦ (Prod.mk.inj h).1
  dsimp [S]
  rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ hinj h)]
  simp only [W, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end MultinomialCounts

/-! ### Doubly-occupied bin indicators -/

section DoubleOccupancy

private lemma measurable_multinomialCount {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι] (n : ℕ) {Z : Fin n → Ω → ι}
    (hZ_meas : ∀ i, Measurable (Z i)) (c : ι) :
    Measurable (fun ω ↦ ((Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card : ℝ)) := by
  have h_eq : (fun ω ↦ ((Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card : ℝ)) =
      fun ω ↦ ∑ i : Fin n, (if Z i ω = c then (1 : ℝ) else 0) := by
    ext ω
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [h_eq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite (hZ_meas i (measurableSet_singleton c)) measurable_const measurable_const

private lemma measurableSet_multinomialDoubleOccupancy {Ω ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι] (n : ℕ) {Z : Fin n → Ω → ι}
    (hZ_meas : ∀ i, Measurable (Z i)) (c : ι) :
    MeasurableSet {ω | 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card} := by
  have hset : {ω | 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card} =
      {ω | (2 : ℝ) ≤ ((Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact_mod_cast Iff.rfl
  rw [hset]
  exact measurableSet_le measurable_const (measurable_multinomialCount n hZ_meas c)

/-- **Doubly-occupied multinomial bin indicators**: for `n : ℕ` mutually independent measurable
random elements `Z : Fin n → Ω → ι` into a measurable space with measurable singletons on a
probability space `(Ω, P)`, the indicator family
`fun c ω ↦ if 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card then (1 : ℝ) else 0`
of bins receiving at least two balls is negatively associated under `P`. -/
theorem isNegAssociated_multinomialDoubleOccupancy {Ω ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) {Z : Fin n → Ω → ι} (hZ_indep : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i)) :
    IsNegAssociated
      (fun (c : ι) (ω : Ω) ↦
        if 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card then (1 : ℝ) else 0) P := by
  have hCounts := isNegAssociated_multinomialCounts n hZ_indep hZ_meas
  let φ : ι → ℝ → ℝ := fun _ t ↦ if (2 : ℝ) ≤ t then (1 : ℝ) else 0
  have hφ_mono : ∀ c, Monotone (φ c) := fun _ t₁ t₂ ht ↦ by
    dsimp [φ]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (h1.trans ht)).elim
    · exact zero_le_one
    · exact le_rfl
  have hφ_meas : ∀ c, Measurable (φ c) := fun _ ↦
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  refine (hCounts.comp_monotone_coord φ hφ_mono hφ_meas).congr fun c ↦
    Eventually.of_forall fun ω ↦ ?_
  dsimp [φ]
  have hiff : (2 : ℝ) ≤ ((Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card : ℝ) ↔
      2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card := by
    exact_mod_cast Iff.rfl
  simp only [hiff]

end DoubleOccupancy

/-! ### Chernoff–Hoeffding lower tail for negatively associated `[0, 1]` variables -/

section ChernoffLowerTail

/-- **Negative-tilt Laplace sub-multiplicativity under negative association**: for a negatively
associated family `X : ι → Ω → ℝ` on a probability space `(Ω, P)`, any finite index subset
`s : Finset ι` of measurable `[0, 1]`-valued variables, and any `0 ≤ lam`,
`∫ ω, (∏ i ∈ s, Real.exp (-lam * X i ω)) ∂P ≤ ∏ i ∈ s, ∫ ω, Real.exp (-lam * X i ω) ∂P`. -/
theorem IsNegAssociated.integral_prod_exp_neg_mul_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (s : Finset ι) (hXm : ∀ i ∈ s, Measurable (X i))
    (hX01 : ∀ i ∈ s, ∀ ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, (∏ i ∈ s, Real.exp (-lam * X i ω)) ∂P ≤ ∏ i ∈ s, ∫ ω, Real.exp (-lam * X i ω) ∂P := by
  classical
  have hY : IsNegAssociated (fun i ω ↦ -X i ω) P := hX.neg
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t hat ih =>
    have hma : Measurable (X a) := hXm a (Finset.mem_insert_self a t)
    have hmt : ∀ i ∈ t, Measurable (X i) := fun i hi ↦ hXm i (Finset.mem_insert_of_mem hi)
    have h01a : ∀ ω, X a ω ∈ Set.Icc (0 : ℝ) 1 := hX01 a (Finset.mem_insert_self a t)
    have h01t : ∀ i ∈ t, ∀ ω, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
      fun i hi ↦ hX01 i (Finset.mem_insert_of_mem hi)
    let pt : ({a} : Finset ι) := ⟨a, Finset.mem_singleton_self a⟩
    let f : (({a} : Finset ι) → ℝ) → ℝ := fun u ↦ Real.exp (lam * u pt)
    let g : (t → ℝ) → ℝ := fun v ↦ ∏ i : t, Real.exp (lam * v i)
    have hf_mono : Monotone f := fun u₁ u₂ hu ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu pt) hlam)
    have hg_mono : Monotone g := fun v₁ v₂ hv ↦
      Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le) fun i _ ↦
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hv i) hlam)
    have hf_meas : Measurable f :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_apply pt))).measurable
    have hg_meas : Measurable g :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        (Real.continuous_exp.comp (continuous_const.mul (continuous_apply i))).measurable
    have hf_eq : (fun ω ↦ f (fun u ↦ -X u.1 ω)) = fun ω ↦ Real.exp (-lam * X a ω) := by
      ext ω; simp [f, pt, mul_comm]
    have hg_eq : (fun ω ↦ g (fun v ↦ -X v.1 ω)) = fun ω ↦ ∏ i ∈ t, Real.exp (-lam * X i ω) := by
      ext ω
      dsimp [g]
      simp_rw [mul_neg, ← neg_mul]
      exact Finset.prod_attach t (fun i ↦ Real.exp (-lam * X i ω))
    have hf2 : MemLp (fun ω ↦ f (fun u ↦ -X u.1 ω)) 2 P := by
      rw [hf_eq]
      refine MemLp.of_bound
        (Real.continuous_exp.measurable.comp (hma.const_mul (-lam))).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (h01a ω).1
    have hg2 : MemLp (fun ω ↦ g (fun v ↦ -X v.1 ω)) 2 P := by
      rw [hg_eq]
      refine MemLp.of_bound
        (Finset.measurable_prod t fun i hi ↦
          Real.continuous_exp.measurable.comp ((hmt i hi).const_mul (-lam))).aestronglyMeasurable
        1 (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)]
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i hi ↦ ?_).trans_eq
        Finset.prod_const_one
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam)
        (h01t i hi ω).1)
    have hcov := hY.covariance_comp_disjoint_nonpos (Finset.disjoint_singleton_left.mpr hat)
      hf_mono hg_mono hf_meas hg_meas hf2 hg2
    rw [covariance_eq_sub hf2 hg2, hf_eq, hg_eq] at hcov
    simp only [Pi.mul_apply] at hcov
    have hprod_eq : (fun ω ↦ Real.exp (-lam * X a ω) * ∏ i ∈ t, Real.exp (-lam * X i ω)) =
        fun ω ↦ ∏ i ∈ insert a t, Real.exp (-lam * X i ω) := by
      ext ω; rw [Finset.prod_insert hat]
    rw [hprod_eq] at hcov
    rw [Finset.prod_insert hat]
    have ha_nn : 0 ≤ ∫ ω, Real.exp (-lam * X a ω) ∂P :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    exact (sub_nonpos.mp hcov).trans (mul_le_mul_of_nonneg_left (ih hmt h01t) ha_nn)

/-- **Unit-interval chord bound for negative exponential tilts**: for every `x ∈ [0, 1]` and
`0 ≤ lam`, `Real.exp (-lam * x) ≤ 1 - (1 - Real.exp (-lam)) * x`. -/
theorem exp_neg_mul_le_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (lam : ℝ) :
    Real.exp (-lam * x) ≤ 1 - (1 - Real.exp (-lam)) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-lam))
    (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have h_arg : Real.exp (x * -lam) = Real.exp (-lam * x) := by ring_nf
  rw [h_arg] at hconv
  linarith

/-- **Chernoff–Hoeffding lower-tail inequality under negative association**: for a negatively
associated family `X : ι → Ω → ℝ` on a probability space `(Ω, P)`, any finite index subset
`s : Finset ι` of measurable `[0, 1]`-valued variables with total expectation
`μ = ∑ i ∈ s, ∫ x, X i x ∂P`, and any `δ ∈ [0, 1)`,
`P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * μ} ≤ Real.exp (-δ ^ 2 * μ / 2)`. -/
theorem IsNegAssociated.measureReal_finsetSum_le_chernoff {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (s : Finset ι) (hXm : ∀ i ∈ s, Measurable (X i))
    (hX01 : ∀ i ∈ s, ∀ ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, ∫ x, X i x ∂P)} ≤
      Real.exp (-δ ^ 2 * (∑ i ∈ s, ∫ x, X i x ∂P) / 2) := by
  set μ : ℝ := ∑ i ∈ s, ∫ x, X i x ∂P
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i hi ↦ integral_nonneg fun ω ↦ (hX01 i hi ω).1
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  set lam : ℝ := -Real.log (1 - δ)
  have hlam : 0 ≤ lam := neg_nonneg.mpr (Real.log_nonpos h1d.le (by linarith))
  have hexp_neg_lam : Real.exp (-lam) = 1 - δ := by
    dsimp [lam]; rw [neg_neg, Real.exp_log h1d]
  let E : Set Ω := {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * μ}
  let Y : Ω → ℝ := fun ω ↦ Real.exp (-lam * ∑ i ∈ s, X i ω)
  have hY_meas : Measurable Y :=
    Real.continuous_exp.measurable.comp ((Finset.measurable_sum s hXm).const_mul (-lam))
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ (Real.exp_pos _).le
  have hY_le_one : ∀ ω, Y ω ≤ 1 := fun ω ↦ Real.exp_le_one_iff.mpr <|
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam)
      (Finset.sum_nonneg fun i hi ↦ (hX01 i hi ω).1)
  have hY_int : Integrable Y P :=
    Integrable.of_bound hY_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hY_nn ω)]; exact hY_le_one ω)
  set c : ℝ := Real.exp (-lam * ((1 - δ) * μ))
  have hc_pos : 0 < c := Real.exp_pos _
  have hE_sub : E ⊆ {ω | c ≤ Y ω} := fun ω hω ↦ by
    simp only [E, Set.mem_ofPred_eq] at hω
    simp only [Y, c, Set.mem_ofPred_eq, Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left hω (neg_nonpos.mpr hlam)
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hY_nn) hY_int c
  have hE_le_Y : c * P.real E ≤ ∫ ω, Y ω ∂P :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hE_sub) hc_pos.le).trans hMarkov
  have hP_le : P.real E ≤ Real.exp (lam * ((1 - δ) * μ)) * ∫ ω, Y ω ∂P := by
    have hinv : c⁻¹ = Real.exp (lam * ((1 - δ) * μ)) := by
      dsimp [c]; rw [← Real.exp_neg]; ring_nf
    calc
      P.real E = c⁻¹ * (c * P.real E) := by field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * ∫ ω, Y ω ∂P := mul_le_mul_of_nonneg_left hE_le_Y (inv_nonneg.mpr hc_pos.le)
      _ = Real.exp (lam * ((1 - δ) * μ)) * ∫ ω, Y ω ∂P := by rw [hinv]
  have hY_eq_prod : Y = fun ω ↦ ∏ i ∈ s, Real.exp (-lam * X i ω) := by
    ext ω; dsimp [Y]; rw [Finset.mul_sum, Real.exp_sum]
  have hInt_prod : ∫ ω, Y ω ∂P ≤ ∏ i ∈ s, ∫ ω, Real.exp (-lam * X i ω) ∂P := by
    rw [hY_eq_prod]; exact hX.integral_prod_exp_neg_mul_le s hXm hX01 hlam
  have h_factor (i : ι) (hi : i ∈ s) :
      ∫ ω, Real.exp (-lam * X i ω) ∂P ≤ Real.exp (-δ * ∫ x, X i x ∂P) := by
    have hXi : Integrable (X i) P :=
      Integrable.of_mem_Icc 0 1 (hXm i hi).aemeasurable (Eventually.of_forall (hX01 i hi))
    have hexp_i : Integrable (fun ω ↦ Real.exp (-lam * X i ω)) P :=
      Integrable.of_bound
        (Real.continuous_exp.measurable.comp ((hXm i hi).const_mul (-lam))).aestronglyMeasurable
        1 (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (hX01 i hi ω).1)
    have h_lin : ∫ ω, Real.exp (-lam * X i ω) ∂P ≤ 1 - δ * ∫ x, X i x ∂P := by
      have hpt : ∀ ω, Real.exp (-lam * X i ω) ≤ 1 - δ * X i ω := fun ω ↦ by
        have h := exp_neg_mul_le_of_mem_Icc (hX01 i hi ω) lam
        rw [hexp_neg_lam] at h
        linarith
      calc
        ∫ ω, Real.exp (-lam * X i ω) ∂P
          ≤ ∫ ω, (1 - δ * X i ω) ∂P :=
              integral_mono hexp_i ((integrable_const 1).sub (hXi.const_mul δ)) hpt
        _ = 1 - δ * ∫ x, X i x ∂P := by
              rw [integral_sub (integrable_const 1) (hXi.const_mul δ),
                integral_const, integral_const_mul, probReal_univ, smul_eq_mul, mul_one]
    exact h_lin.trans (by linarith [Real.add_one_le_exp (-δ * ∫ x, X i x ∂P)])
  have hProd_le : ∏ i ∈ s, ∫ ω, Real.exp (-lam * X i ω) ∂P ≤ Real.exp (-δ * μ) := by
    calc
      ∏ i ∈ s, ∫ ω, Real.exp (-lam * X i ω) ∂P
        ≤ ∏ i ∈ s, Real.exp (-δ * ∫ x, X i x ∂P) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le) h_factor
      _ = Real.exp (∑ i ∈ s, -δ * ∫ x, X i x ∂P) := (Real.exp_sum s _).symm
      _ = Real.exp (-δ * μ) := by rw [← Finset.mul_sum]
  have hrate : δ ^ 2 / 2 ≤ (1 - δ) * Real.log (1 - δ) + δ := by
    have hr := sq_div_two_le_bennettRate_neg hδ0 hδ1
    rw [bennettRate_def] at hr
    have harg : (1 : ℝ) + -δ = 1 - δ := by ring
    rw [harg] at hr
    linarith
  have hexp_le :
      Real.exp (lam * ((1 - δ) * μ)) * Real.exp (-δ * μ) ≤ Real.exp (-δ ^ 2 * μ / 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have halg : lam * ((1 - δ) * μ) + -δ * μ = -μ * ((1 - δ) * Real.log (1 - δ) + δ) := by
      dsimp [lam]; ring
    rw [halg]
    have hmul := mul_le_mul_of_nonneg_left hrate hμ
    linarith
  exact hP_le.trans ((mul_le_mul_of_nonneg_left (hInt_prod.trans hProd_le)
    (Real.exp_pos _).le).trans hexp_le)

/-- **Half-mean Chernoff–Hoeffding lower-tail inequality under negative association**:
specializing `IsNegAssociated.measureReal_finsetSum_le_chernoff` at `δ = 1 / 2` gives
`P.real {ω | ∑ i ∈ s, X i ω ≤ (1 / 2 : ℝ) * (∑ i ∈ s, ∫ x, X i x ∂P)} ≤
  Real.exp (-(∑ i ∈ s, ∫ x, X i x ∂P) / 8)`. -/
theorem IsNegAssociated.measureReal_finsetSum_le_half_mean {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (s : Finset ι) (hXm : ∀ i ∈ s, Measurable (X i))
    (hX01 : ∀ i ∈ s, ∀ ω, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 / 2 : ℝ) * (∑ i ∈ s, ∫ x, X i x ∂P)} ≤
      Real.exp (-(∑ i ∈ s, ∫ x, X i x ∂P) / 8) := by
  have h := hX.measureReal_finsetSum_le_chernoff s hXm hX01
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 : (1 - (1 / 2 : ℝ)) * (∑ i ∈ s, ∫ x, X i x ∂P) =
      (1 / 2 : ℝ) * (∑ i ∈ s, ∫ x, X i x ∂P) := by ring
  have h2 : -(1 / 2 : ℝ) ^ 2 * (∑ i ∈ s, ∫ x, X i x ∂P) / 2 =
      -(∑ i ∈ s, ∫ x, X i x ∂P) / 8 := by ring
  rwa [h1, h2] at h

/-- **Chernoff–Hoeffding lower tail for doubly-occupied multinomial bins**: for `n : ℕ` mutually
independent measurable random elements `Z : Fin n → Ω → ι` into a measurable space with measurable
singletons on a probability space `(Ω, P)`, any finite subset of bins `s : Finset ι`, and any
`δ ∈ [0, 1)`, the number of bins in `s` receiving at least two balls satisfies the lower-tail
bound `P.real {ω | ∑ c ∈ s, D c ω ≤ (1 - δ) * μ} ≤ Real.exp (-δ ^ 2 * μ / 2)`, where
`μ = ∑ c ∈ s, P.real {ω | 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card}`. -/
theorem measureReal_multinomialDoubleOccupancy_le_chernoff {Ω ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) {Z : Fin n → Ω → ι} (hZ_indep : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i))
    (s : Finset ι) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    P.real {ω | ∑ c ∈ s, (if 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card
        then (1 : ℝ) else 0) ≤
      (1 - δ) * ∑ c ∈ s, P.real {ω | 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card}} ≤
      Real.exp (-δ ^ 2 *
        (∑ c ∈ s, P.real {ω | 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card}) / 2) := by
  let D : ι → Ω → ℝ := fun c ω ↦
    if 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card then (1 : ℝ) else 0
  have hNA : IsNegAssociated D P := isNegAssociated_multinomialDoubleOccupancy n hZ_indep hZ_meas
  have hDm : ∀ c ∈ s, Measurable (D c) := fun c _ ↦
    Measurable.ite (measurableSet_multinomialDoubleOccupancy n hZ_meas c)
      measurable_const measurable_const
  have hD01 : ∀ c ∈ s, ∀ ω, D c ω ∈ Set.Icc (0 : ℝ) 1 := fun c _ ω ↦ by
    dsimp [D]
    split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hMean : ∀ c : ι, ∫ x, D c x ∂P =
      P.real {ω | 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card} := fun c ↦ by
    let E : Set Ω := {ω | 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card}
    have hD_ind : D c = E.indicator (fun _ : Ω ↦ (1 : ℝ)) := by
      ext ω
      dsimp [D, E]
      split_ifs with hω
      · exact (Set.indicator_of_mem (M := ℝ) (s := E) (a := ω) hω (fun _ ↦ 1)).symm
      · exact (Set.indicator_of_notMem (M := ℝ) (s := E) (a := ω) hω (fun _ ↦ 1)).symm
    rw [hD_ind, integral_indicator_const (1 : ℝ)
      (measurableSet_multinomialDoubleOccupancy n hZ_meas c), smul_eq_mul, mul_one]
  have h := hNA.measureReal_finsetSum_le_chernoff s hDm hD01 hδ0 hδ1
  have hsum : (∑ c ∈ s, ∫ x, D c x ∂P) =
      ∑ c ∈ s, P.real {ω | 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card} :=
    Finset.sum_congr rfl fun c _ ↦ hMean c
  rw [hsum] at h
  exact h

/-- **Half-mean lower tail for doubly-occupied multinomial bins**: specializing
`measureReal_multinomialDoubleOccupancy_le_chernoff` at `δ = 1 / 2` bounds the probability that
at most half the expected number of bins in `s : Finset ι` receive two or more balls by
`Real.exp (-μ / 8)`, where
`μ = ∑ c ∈ s, P.real {ω | 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card}`. -/
theorem measureReal_multinomialDoubleOccupancy_le {Ω ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) {Z : Fin n → Ω → ι} (hZ_indep : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i))
    (s : Finset ι) :
    P.real {ω | ∑ c ∈ s, (if 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card
        then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) *
        ∑ c ∈ s, P.real {ω | 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card}} ≤
      Real.exp
        (-(∑ c ∈ s, P.real {ω | 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card}) / 8) := by
  have h := measureReal_multinomialDoubleOccupancy_le_chernoff n hZ_indep hZ_meas s
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  set μ : ℝ := ∑ c ∈ s, P.real {ω | 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Z i ω = c).card}
  have h1 : (1 - (1 / 2 : ℝ)) * μ = (1 / 2 : ℝ) * μ := by ring
  have h2 : -(1 / 2 : ℝ) ^ 2 * μ / 2 = -μ / 8 := by ring
  rwa [h1, h2] at h

end ChernoffLowerTail

/-! ### Non-vacuity and separation witness -/

section Witnesses

/-- **Non-vacuity and independence-separation witness for multinomial negative association**:
on the uniform product probability space `(Fin 3 → Fin 2, P)` modeling three independent fair
coin throws into two bins, both the multinomial bin count family `N` and the doubly-occupied bin
indicator family `D` are negatively associated, yet the two distinct bin counts `N 0` and `N 1`
have strictly negative covariance `cov[N 0, N 1; P] = -3 / 4 < 0` and therefore fail
independence (`¬ IndepFun (N 0) (N 1) P`). -/
theorem exists_nontrivial_multinomial_negative_association :
    ∃ (P : Measure (Fin 3 → Fin 2)),
      IsProbabilityMeasure P ∧
      let N : Fin 2 → (Fin 3 → Fin 2) → ℝ := fun c ω ↦
        ((Finset.univ.filter fun i : Fin 3 ↦ ω i = c).card : ℝ)
      let D : Fin 2 → (Fin 3 → Fin 2) → ℝ := fun c ω ↦
        if 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ ω i = c).card then (1 : ℝ) else 0
      IsNegAssociated N P ∧
      IsNegAssociated D P ∧
      cov[N 0, N 1; P] = -3 / 4 ∧
      cov[N 0, N 1; P] < 0 ∧
      ¬ IndepFun (N 0) (N 1) P := by
  let μ₀ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, one_div]
    exact ENNReal.inv_mul_cancel (a := 2) (by simp) (by simp)⟩
  let P : Measure (Fin 3 → Fin 2) := Measure.pi fun _ : Fin 3 ↦ μ₀
  have hP : IsProbabilityMeasure P := inferInstance
  let Z : Fin 3 → (Fin 3 → Fin 2) → Fin 2 := fun i ω ↦ ω i
  have hZ_indep : iIndepFun Z P := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hZ_meas : ∀ i : Fin 3, Measurable (Z i) := fun i ↦ measurable_pi_apply i
  let N : Fin 2 → (Fin 3 → Fin 2) → ℝ := fun c ω ↦
    ((Finset.univ.filter fun i : Fin 3 ↦ ω i = c).card : ℝ)
  let D : Fin 2 → (Fin 3 → Fin 2) → ℝ := fun c ω ↦
    if 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ ω i = c).card then (1 : ℝ) else 0
  have hNA_N : IsNegAssociated N P := isNegAssociated_multinomialCounts 3 hZ_indep hZ_meas
  have hNA_D : IsNegAssociated D P :=
    isNegAssociated_multinomialDoubleOccupancy 3 hZ_indep hZ_meas
  have h_singleton : ∀ ω : Fin 3 → Fin 2, P.real {ω} = 1 / 8 := fun ω ↦ by
    rw [measureReal_def, Measure.pi_singleton]
    have hμ₀ : ∀ b : Fin 2, μ₀ {b} = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
      simp [μ₀]
    simp only [hμ₀, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have h_int (f : (Fin 3 → Fin 2) → ℝ) :
      ∫ ω, f ω ∂P = ∑ ω : Fin 3 → Fin 2, (1 / 8 : ℝ) * f ω := by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [smul_eq_mul, h_singleton ω]
  have hN0_int : ∫ ω, N 0 ω ∂P = 3 / 2 := by
    rw [h_int]
    have hnat : (∑ ω : Fin 3 → Fin 2, (Finset.univ.filter fun i : Fin 3 ↦ ω i = 0).card) = 12 := by
      decide
    have hcast : (∑ ω : Fin 3 → Fin 2, N 0 ω) = 12 := by
      dsimp [N]
      norm_cast
    rw [← Finset.mul_sum, hcast]
    norm_num
  have hN1_int : ∫ ω, N 1 ω ∂P = 3 / 2 := by
    rw [h_int]
    have hnat : (∑ ω : Fin 3 → Fin 2, (Finset.univ.filter fun i : Fin 3 ↦ ω i = 1).card) = 12 := by
      decide
    have hcast : (∑ ω : Fin 3 → Fin 2, N 1 ω) = 12 := by
      dsimp [N]
      norm_cast
    rw [← Finset.mul_sum, hcast]
    norm_num
  have hN01_int : ∫ ω, N 0 ω * N 1 ω ∂P = 3 / 2 := by
    rw [h_int]
    have hnat :
        (∑ ω : Fin 3 → Fin 2,
          (Finset.univ.filter fun i : Fin 3 ↦ ω i = 0).card *
          (Finset.univ.filter fun i : Fin 3 ↦ ω i = 1).card) = 12 := by
      decide
    have hcast : (∑ ω : Fin 3 → Fin 2, N 0 ω * N 1 ω) = 12 := by
      dsimp [N]
      norm_cast
    rw [← Finset.mul_sum, hcast]
    norm_num
  have hN0_mem : MemLp (N 0) 2 P :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      Integrable.of_finite
  have hN1_mem : MemLp (N 1) 2 P :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      Integrable.of_finite
  have hcov_eq : cov[N 0, N 1; P] = -3 / 4 := by
    rw [covariance_eq_sub hN0_mem hN1_mem]
    simp only [Pi.mul_apply]
    rw [hN01_int, hN0_int, hN1_int]
    norm_num
  have hcov_neg : cov[N 0, N 1; P] < 0 := by linarith
  have hnot_indep : ¬ IndepFun (N 0) (N 1) P := fun hInd ↦ by
    have h0 := hInd.covariance_eq_zero hN0_mem hN1_mem
    linarith
  exact ⟨P, hP, hNA_N, hNA_D, hcov_eq, hcov_neg, hnot_indep⟩

end Witnesses

end ProbabilityTheory
