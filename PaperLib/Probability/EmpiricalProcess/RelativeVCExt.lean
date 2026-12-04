module

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Relative Vapnik–Chervonenkis Lower-Tail Uniform Deviation Inequalities

Non-asymptotic relative lower-tail uniform deviation bounds for countable measurable VC set
classes $\mathcal{C} \subseteq \mathcal{P}(\alpha)$ over i.i.d. product probability spaces
$(\alpha^M, P^{\otimes M})$:

1. **Chebyshev lower-tail bound for i.i.d. set hits**: when $P_{\mathbb{R}}(A) \ge t > 0$ and
   $M t \ge 1250$ (in particular $M t \ge 3000$), the probability that fewer than
   $\frac{96}{100} t M$ samples hit $A$ is at most $1 / 2$.
2. **Symmetrized Binomial Hoeffding–Chernoff bound**: over uniform coins on
   $\mathrm{Fin}\,s \to \mathrm{Bool}$ (and `Bin(s, 1 / 2)`), the probability that
   $c + B < \frac{1}{2} t M$ and $c + (s - B) \ge \frac{96}{100} t M$ is at most
   $\exp(-t M / 16)$.
3. **Ghost-sample VC relative lower-tail inequality**: combining ghost-sample Chebyshev
   desymmetrization, coordinatewise sign-swap invariance on $(\alpha^M)^2$, the
   Sauer–Shelah–Perles trace ceiling on $2M$ points, and the symmetrized Hoeffding bound yields
   `ProbabilityTheory.HasVCDimLe.measureReal_exists_count_lt_half_le` (bounded by $1 / 100$ for
   $1 \le V$, $0 < t \le 1 / 4$, and $M \ge \frac{3000 + 1200 |\log t|}{t} V$, as well as
   sharper $(320 + 32 |\log t|)$ and $V / 36$ sample-complexity variants).
   (Continuous and discrete non-vacuity and sharpness witnesses live in
   `PaperLib.Probability.EmpiricalProcess.RelativeVCSharpness`.)

## Main declarations

- `ProbabilityTheory.measureReal_pi_card_filter_lt_le_of_chebyshev`,
  `ProbabilityTheory.measureReal_pi_card_filter_lt_le`: Chebyshev lower-tail bounds for i.i.d.
  binomial hit counts.
- `ProbabilityTheory.card_filter_symm_binomial_div_two_pow_le`,
  `ProbabilityTheory.measureReal_pi_uniformBool_symm_binomial_le`,
  `ProbabilityTheory.binomial_real_symm_binomial_le`: symmetrized `2M`-sample Hoeffding–Chernoff
  bounds on `Fin s → Bool` and `Bin(s, 1 / 2)`.
- `ProbabilityTheory.HasVCDimLe.measureReal_exists_count_lt_half_le_exp_bound`,
  `ProbabilityTheory.HasVCDimLe.measureReal_exists_count_lt_half_le`,
  `ProbabilityTheory.HasVCDimLe.measureReal_exists_count_lt_half_le_of_chebyshev`,
  `ProbabilityTheory.HasVCDimLe.measureReal_exists_count_lt_half_le_of_thirtySix_le`,
  `ProbabilityTheory.HasVCDimLe.measureReal_exists_count_lt_half_le_floor`: relative VC lower-tail
  uniform deviation inequalities.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Chebyshev Lower-Tail Bound for I.I.D. Set Hit Counts -/

section ChebyshevLowerTail

private lemma sum_indicator_eq_card_filter {α : Type*} {M : ℕ} (x : Fin M → α) (A : Set α) :
    (∑ j : Fin M, A.indicator (1 : α → ℝ) (x j)) =
      ((let _ := Classical.propDecidable; Finset.univ.filter fun j : Fin M ↦ x j ∈ A).card :
        ℝ) := by
  classical
  rw [Finset.filter_congr_decidable, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : x j ∈ A <;> simp [hj]

private lemma measurable_card_filter_mem {α : Type*} [MeasurableSpace α] {M : ℕ} {A : Set α}
    (hA : MeasurableSet A) :
    Measurable fun x : Fin M → α ↦
      ((let _ := Classical.propDecidable; Finset.univ.filter fun j : Fin M ↦ x j ∈ A).card :
        ℝ) := by
  have hEq : (fun x : Fin M → α ↦
      ((let _ := Classical.propDecidable; Finset.univ.filter fun j : Fin M ↦ x j ∈ A).card :
        ℝ)) = fun x : Fin M → α ↦ ∑ j : Fin M, A.indicator (1 : α → ℝ) (x j) :=
    funext fun x ↦ (sum_indicator_eq_card_filter x A).symm
  rw [hEq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_one.indicator hA).comp (measurable_pi_apply j)

/-- **Chebyshev lower-tail bound for i.i.d. set hit counts**: if `P` is a probability measure on
`α`, `A` is measurable with `t ≤ P.real A`, `0 < t`, and `1250 ≤ M * t`, then the probability under
`P ^⊗ M` that fewer than `(96 / 100) * t * M` coordinates hit `A` is at most `1 / 2`. -/
theorem measureReal_pi_card_filter_lt_le_of_chebyshev {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {M : ℕ} {A : Set α} (hA : MeasurableSet A) {t : ℝ}
    (ht0 : 0 < t) (hPA : t ≤ P.real A) (hMt : 1250 ≤ (M : ℝ) * t) :
    (Measure.pi fun _ : Fin M ↦ P).real
        {x : Fin M → α |
          ((let _ := Classical.propDecidable
            Finset.univ.filter fun j : Fin M ↦ x j ∈ A).card : ℝ) <
            (96 / 100 : ℝ) * t * M} ≤ 1 / 2 := by
  let μ : Measure (Fin M → α) := Measure.pi fun _ : Fin M ↦ P
  let f : α → ℝ := A.indicator (1 : α → ℝ)
  let S : (Fin M → α) → ℝ := fun x ↦ ∑ j : Fin M, f (x j)
  have hM_pos : 0 < M := by
    by_contra hM0; obtain rfl := Nat.eq_zero_of_not_pos hM0; norm_num at hMt
  have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hf_meas : Measurable f := measurable_one.indicator hA
  have hf_icc : ∀ a : α, f a ∈ Set.Icc (0 : ℝ) 1 := fun a ↦ by
    dsimp only [f]; by_cases ha : a ∈ A <;> simp [ha]
  have hf_memLp : MemLp f 2 P :=
    memLp_of_bounded (ae_of_all P hf_icc) hf_meas.aestronglyMeasurable 2
  have hf_int_eq : P[f] = P.real A := integral_indicator_one hA
  have hS_eq : ∀ x : Fin M → α, S x = ((let _ := Classical.propDecidable
        Finset.univ.filter fun j : Fin M ↦ x j ∈ A).card : ℝ) :=
    fun x ↦ sum_indicator_eq_card_filter x A
  have hS_memLp : MemLp S 2 μ := memLp_finsetSum Finset.univ fun j _ ↦
    hf_memLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin M ↦ P) j)
  have hS_mean : μ[S] = (M : ℝ) * P.real A := by
    have hcoord : ∀ j : Fin M, μ[fun x : Fin M → α ↦ f (x j)] = P.real A := fun j ↦ by
      have hmp := (measurePreserving_eval (fun _ : Fin M ↦ P) j).map_eq
      rw [← integral_map (measurable_pi_apply j).aemeasurable
        (hmp.symm ▸ hf_meas.aestronglyMeasurable), hmp, hf_int_eq]
    have hf_int : ∀ j : Fin M, Integrable (fun x : Fin M → α ↦ f (x j)) μ := fun j ↦
      (hf_memLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin M ↦ P) j)).integrable
        one_le_two
    change ∫ x : Fin M → α, ∑ j : Fin M, f (x j) ∂μ = (M : ℝ) * P.real A
    rw [integral_finsetSum Finset.univ fun j _ ↦ hf_int j]
    simp [hcoord]
  have hS_var : Var[S; μ] ≤ (M : ℝ) * P.real A := by
    have hvar_pi : Var[S; μ] = ∑ _ : Fin M, Var[f; P] := by
      have hS_sum : S = ∑ j : Fin M, fun x : Fin M → α ↦ f (x j) := by ext x; simp [S]
      rw [hS_sum]; exact variance_sum_pi (μ := fun _ : Fin M ↦ P) (fun _ ↦ hf_memLp)
    have hvar_f : Var[f; P] ≤ P.real A := by
      have hbd := variance_le_sub_mul_sub (ae_of_all P hf_icc) hf_meas.aemeasurable
      rw [hf_int_eq, sub_zero] at hbd
      exact hbd.trans (mul_le_of_le_one_left measureReal_nonneg (sub_le_self 1 measureReal_nonneg))
    rw [hvar_pi, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hvar_f hM_posR.le
  have hp_pos : 0 < P.real A := lt_of_lt_of_le ht0 hPA
  let c : ℝ := (4 / 100 : ℝ) * (M : ℝ) * P.real A
  have hc_pos : 0 < c := by positivity
  have hsub : {x : Fin M → α | ((let _ := Classical.propDecidable
      Finset.univ.filter fun j : Fin M ↦ x j ∈ A).card : ℝ) < (96 / 100 : ℝ) * t * M} ⊆
      {x : Fin M → α | c ≤ |S x - μ[S]|} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [← hS_eq x] at hx
    have h96 : (96 / 100 : ℝ) * t * M ≤ (96 / 100 : ℝ) * P.real A * M := by gcongr
    have hge : c ≤ μ[S] - S x := by rw [hS_mean]; dsimp only [c]; linarith
    exact hge.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  have hcheb_real : μ.real {x : Fin M → α | c ≤ |S x - μ[S]|} ≤ Var[S; μ] / c ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      (meas_ge_le_variance_div_sq hS_memLp hc_pos)
  refine (measureReal_mono hsub).trans (hcheb_real.trans ?_)
  have hnum : Var[S; μ] / c ^ 2 ≤ ((M : ℝ) * P.real A) / c ^ 2 :=
    div_le_div_of_nonneg_right hS_var (sq_nonneg c)
  have halg : ((M : ℝ) * P.real A) / c ^ 2 = 625 / ((M : ℝ) * P.real A) := by
    dsimp only [c]; have hM0 : (M : ℝ) ≠ 0 := hM_posR.ne'; have hp0 : P.real A ≠ 0 := hp_pos.ne'
    field_simp; norm_num
  have hMt_p : 1250 ≤ (M : ℝ) * P.real A :=
    hMt.trans (mul_le_mul_of_nonneg_left hPA hM_posR.le)
  exact hnum.trans ((halg ▸ div_le_div_of_nonneg_left (by norm_num) (by positivity)
    hMt_p).trans_eq (by norm_num))

/-- **Chebyshev lower-tail bound (`M * t ≥ 3000` specialization)**: if `P` is a probability measure
on `α`, `A` is measurable with `t ≤ P.real A`, `0 < t`, and `3000 ≤ M * t`, then the probability
under `P ^⊗ M` that fewer than `(96 / 100) * t * M` coordinates hit `A` is at most `1 / 2`. -/
theorem measureReal_pi_card_filter_lt_le {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {M : ℕ} {A : Set α} (hA : MeasurableSet A) {t : ℝ} (ht0 : 0 < t)
    (hPA : t ≤ P.real A) (hMt : 3000 ≤ (M : ℝ) * t) :
    (Measure.pi fun _ : Fin M ↦ P).real
        {x : Fin M → α |
          ((let _ := Classical.propDecidable
            Finset.univ.filter fun j : Fin M ↦ x j ∈ A).card : ℝ) <
            (96 / 100 : ℝ) * t * M} ≤ 1 / 2 :=
  measureReal_pi_card_filter_lt_le_of_chebyshev P hA ht0 hPA (by linarith)

end ChebyshevLowerTail

/-! ### 2. Symmetrized Binomial Hoeffding–Chernoff Bounds -/

section BinomialHoeffding

private lemma sum_exp_signed_le {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (f : ι → Bool → ℝ) (hf_out : ∀ i ∉ S, ∀ b : Bool, f i b = 0)
    (hf_in : ∀ i ∈ S, (∀ b : Bool, f i b = if b then 1 else -1) ∨
      (∀ b : Bool, f i b = if b then -1 else 1)) (θ : ℝ) :
    (∑ σ : ι → Bool, Real.exp (θ * ∑ i : ι, f i (σ i))) ≤
      (2 : ℝ) ^ Fintype.card ι * Real.exp ((S.card : ℝ) * θ ^ 2 / 2) := by
  have hprod : (∑ σ : ι → Bool, Real.exp (θ * ∑ i : ι, f i (σ i))) =
      ∏ i : ι, ∑ b : Bool, Real.exp (θ * f i b) := by
    simp_rw [Finset.mul_sum, Real.exp_sum]
    simpa only [Fintype.piFinset_univ] using
      (Finset.prod_univ_sum (t := fun _ : ι ↦ (Finset.univ : Finset Bool))
        (f := fun i b ↦ Real.exp (θ * f i b))).symm
  have hcoord : ∀ i : ι, 0 ≤ ∑ b : Bool, Real.exp (θ * f i b) := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hcoord_le : ∀ i : ι, (∑ b : Bool, Real.exp (θ * f i b)) ≤
      2 * Real.exp (if i ∈ S then θ ^ 2 / 2 else 0) := fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [hi, ite_true, Fintype.sum_bool]
      rcases hf_in i hi with h1 | h2
      · simp only [h1 true, h1 false, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
        rw [show Real.exp θ + Real.exp (-θ) = 2 * Real.cosh θ by rw [Real.cosh_eq]; ring]
        exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq θ) zero_le_two
      · simp only [h2 true, h2 false, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
        rw [show Real.exp (-θ) + Real.exp θ = 2 * Real.cosh θ by rw [Real.cosh_eq]; ring]
        exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq θ) zero_le_two
    · simp only [hi, ite_false, Fintype.sum_bool, hf_out i hi true, hf_out i hi false]
      norm_num
  rw [hprod]
  calc
    ∏ i : ι, ∑ b : Bool, Real.exp (θ * f i b)
      ≤ ∏ i : ι, (2 * Real.exp (if i ∈ S then θ ^ 2 / 2 else 0)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ hcoord i) (fun i _ ↦ hcoord_le i)
    _ = (∏ _ : ι, (2 : ℝ)) * ∏ i : ι, Real.exp (if i ∈ S then θ ^ 2 / 2 else 0) :=
        Finset.prod_mul_distrib
    _ = (2 : ℝ) ^ Fintype.card ι * Real.exp ((S.card : ℝ) * θ ^ 2 / 2) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
        congr 2; rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring

private lemma card_filter_signedSum_ge_div_two_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f : ι → Bool → ℝ) (hf_out : ∀ i ∉ S, ∀ b : Bool, f i b = 0)
    (hf_in : ∀ i ∈ S, (∀ b : Bool, f i b = if b then 1 else -1) ∨
      (∀ b : Bool, f i b = if b then -1 else 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ((Finset.univ.filter fun σ : ι → Bool ↦ δ ≤ ∑ i : ι, f i (σ i)).card : ℝ) /
        (2 : ℝ) ^ Fintype.card ι ≤
      if S.card = 0 then 0 else Real.exp (-δ ^ 2 / (2 * (S.card : ℝ))) := by
  split_ifs with hS0
  · have hS_emp : S = ∅ := Finset.card_eq_zero.mp hS0
    have hzero : ∀ σ : ι → Bool, ∑ i : ι, f i (σ i) = 0 := fun σ ↦
      Finset.sum_eq_zero fun i _ ↦ hf_out i (hS_emp ▸ Finset.notMem_empty i) (σ i)
    have hemp : (Finset.univ.filter fun σ : ι → Bool ↦ δ ≤ ∑ i : ι, f i (σ i)) = ∅ := by
      ext σ; simp [hzero σ, hδ.not_ge]
    simp [hemp]
  · have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
    let θ : ℝ := δ / (S.card : ℝ)
    have hθ_nn : 0 ≤ θ := div_nonneg hδ.le hS_pos.le
    have hmarkov :
        ((Finset.univ.filter fun σ : ι → Bool ↦ δ ≤ ∑ i : ι, f i (σ i)).card : ℝ) *
            Real.exp (θ * δ) ≤
          ∑ σ : ι → Bool, Real.exp (θ * ∑ i : ι, f i (σ i)) := by
      calc
        ((Finset.univ.filter fun σ : ι → Bool ↦ δ ≤ ∑ i : ι, f i (σ i)).card : ℝ) *
            Real.exp (θ * δ)
          = ∑ _σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ δ ≤ ∑ i : ι, f i (σ i)),
              Real.exp (θ * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ δ ≤ ∑ i : ι, f i (σ i)),
              Real.exp (θ * ∑ i : ι, f i (σ i)) :=
            Finset.sum_le_sum fun σ hσ ↦ Real.exp_le_exp.mpr <|
              mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hσ).2 hθ_nn
        _ ≤ ∑ σ : ι → Bool, Real.exp (θ * ∑ i : ι, f i (σ i)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
    have hcomb := hmarkov.trans (sum_exp_signed_le S f hf_out hf_in θ)
    have hdiv :
        ((Finset.univ.filter fun σ : ι → Bool ↦ δ ≤ ∑ i : ι, f i (σ i)).card : ℝ) /
            (2 : ℝ) ^ Fintype.card ι ≤
          Real.exp ((S.card : ℝ) * θ ^ 2 / 2 - θ * δ) := by
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
      have hexp_pos : 0 < Real.exp (θ * δ) := Real.exp_pos _
      rw [div_le_iff₀ h2_pos]
      have hmul := (le_div_iff₀ hexp_pos).mpr hcomb
      have heq : (2 : ℝ) ^ Fintype.card ι * Real.exp ((S.card : ℝ) * θ ^ 2 / 2) /
          Real.exp (θ * δ) =
          Real.exp ((S.card : ℝ) * θ ^ 2 / 2 - θ * δ) * (2 : ℝ) ^ Fintype.card ι := by
        rw [Real.exp_sub]; ring
      exact hmul.trans_eq heq
    refine hdiv.trans_eq ?_
    congr 1; dsimp only [θ]; have hS_ne : (S.card : ℝ) ≠ 0 := hS_pos.ne'; field_simp; ring

private lemma sq_div_two_mul_ge_div_sixteen {a : ℝ} (ha : 0 < a) {s : ℕ} (hs : 0 < s) :
    (1 / 16 : ℝ) * a ≤ (max ((46 / 100 : ℝ) * a) ((s : ℝ) - a)) ^ 2 / (2 * (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  rw [le_div_iff₀ (by positivity)]
  set δ := max ((46 / 100 : ℝ) * a) ((s : ℝ) - a)
  have h1 : (46 / 100 : ℝ) * a ≤ δ := le_max_left _ _
  have h2 : (s : ℝ) - a ≤ δ := le_max_right _ _
  rcases le_or_gt (s : ℝ) ((146 / 100 : ℝ) * a) with hs_le | hs_gt
  · nlinarith [sq_nonneg a]
  · have h2_pos : 0 < (s : ℝ) - a := by linarith
    have hsq : ((s : ℝ) - a) ^ 2 ≤ δ ^ 2 := by nlinarith
    have hquad : 0 ≤ 8 * ((s : ℝ) - a) ^ 2 - a * (s : ℝ) := by
      have hid : 8 * ((s : ℝ) - a) ^ 2 - a * (s : ℝ) =
          8 * ((s : ℝ) - (17 / 16 : ℝ) * a) ^ 2 - (33 / 32 : ℝ) * a ^ 2 := by ring
      rw [hid]
      have hlin : (3975 / 10000 : ℝ) * a ≤ (s : ℝ) - (17 / 16 : ℝ) * a := by linarith
      nlinarith [sq_nonneg a]
    linarith

/-- **Symmetrized `2M`-sample Binomial Hoeffding–Chernoff bound (counting form)**: over uniform
coin flips `β : Fin s → Bool`, writing `B β` for the number of `true` coordinates, the fraction of
outcomes satisfying `c + B β < (1 / 2) * t * M` and `c + (s - B β) ≥ (96 / 100) * t * M` is at
most `exp (- (1 / 16) * t * M)`. -/
theorem card_filter_symm_binomial_div_two_pow_le (c s M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((Finset.univ.filter fun β : Fin s → Bool ↦
        (c : ℝ) + ((Finset.univ.filter fun k : Fin s ↦ β k = true).card : ℝ) <
          (1 / 2 : ℝ) * t * M ∧
        (96 / 100 : ℝ) * t * M ≤
          (c : ℝ) + ((s - (Finset.univ.filter fun k : Fin s ↦ β k = true).card : ℕ) : ℝ)).card :
        ℝ) / (2 : ℝ) ^ s ≤
      Real.exp (- (1 / 16 : ℝ) * t * M) := by
  let B : (Fin s → Bool) → ℕ := fun β ↦ (Finset.univ.filter fun k : Fin s ↦ β k = true).card
  have hB_le : ∀ β : Fin s → Bool, B β ≤ s := fun β ↦ by
    simpa [B] using Finset.card_filter_le (Finset.univ : Finset (Fin s)) (fun k ↦ β k = true)
  rcases eq_or_lt_of_le (mul_nonneg ht (Nat.cast_nonneg M)) with ha0 | ha_pos
  · have hemp : (Finset.univ.filter fun β : Fin s → Bool ↦
        (c : ℝ) + (B β : ℝ) < (1 / 2 : ℝ) * t * M ∧
        (96 / 100 : ℝ) * t * M ≤ (c : ℝ) + ((s - B β : ℕ) : ℝ)) = ∅ := by
      ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]; intro hlt _
      have ha' : (1 / 2 : ℝ) * t * M = 0 := by linarith
      have hnn : (0 : ℝ) ≤ (c : ℝ) + (B β : ℝ) := by positivity
      linarith
    rw [hemp]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le
  · rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · have hemp : (Finset.univ.filter fun β : Fin 0 → Bool ↦
          (c : ℝ) + (B β : ℝ) < (1 / 2 : ℝ) * t * M ∧
          (96 / 100 : ℝ) * t * M ≤ (c : ℝ) + ((0 - B β : ℕ) : ℝ)) = ∅ := by
        ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; intro hlt hge
        have hB0 : B β = 0 := by simp [B]
        rw [hB0] at hlt hge; simp only [Nat.cast_zero, add_zero, tsub_zero] at hlt hge; linarith
      rw [hemp]
      simp only [Finset.card_empty, Nat.cast_zero, zero_div]
      exact (Real.exp_pos _).le
    · let a : ℝ := t * (M : ℝ)
      let δ : ℝ := max ((46 / 100 : ℝ) * a) ((s : ℝ) - a)
      have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      let f : Fin s → Bool → ℝ := fun _ b ↦ if b then -1 else 1
      have hsum_f : ∀ β : Fin s → Bool, ∑ k : Fin s, f k (β k) = (s : ℝ) - 2 * (B β : ℝ) := by
        intro β
        have hid : ∀ k : Fin s, f k (β k) = 1 - 2 * (if β k = true then (1 : ℝ) else 0) :=
          fun k ↦ by cases h : β k with
          | true => simp [f]; norm_num
          | false => simp [f]
        simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_one, ← Finset.mul_sum, B, Finset.card_filter, Nat.cast_sum]
        simp
      have hsub :
          Finset.univ.filter (fun β : Fin s → Bool ↦
            (c : ℝ) + (B β : ℝ) < (1 / 2 : ℝ) * t * M ∧
            (96 / 100 : ℝ) * t * M ≤ (c : ℝ) + ((s - B β : ℕ) : ℝ)) ⊆
          Finset.univ.filter (fun β : Fin s → Bool ↦ δ ≤ ∑ k : Fin s, f k (β k)) := by
        intro β hβ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
        rw [hsum_f β]
        have hcast : ((s - B β : ℕ) : ℝ) = (s : ℝ) - (B β : ℝ) := by
          exact_mod_cast Nat.cast_sub (hB_le β)
        rw [hcast] at hβ
        have h1 : (46 / 100 : ℝ) * a ≤ (s : ℝ) - 2 * (B β : ℝ) := by dsimp only [a]; linarith
        have hc_nn : (0 : ℝ) ≤ c := Nat.cast_nonneg c
        have h2 : (s : ℝ) - a ≤ (s : ℝ) - 2 * (B β : ℝ) := by dsimp only [a]; linarith
        exact max_le h1 h2
      have hcard_le :
          ((Finset.univ.filter fun β : Fin s → Bool ↦
              (c : ℝ) + (B β : ℝ) < (1 / 2 : ℝ) * t * M ∧
              (96 / 100 : ℝ) * t * M ≤ (c : ℝ) + ((s - B β : ℕ) : ℝ)).card : ℝ) /
              (2 : ℝ) ^ s ≤
            ((Finset.univ.filter fun β : Fin s → Bool ↦ δ ≤ ∑ k : Fin s, f k (β k)).card : ℝ) /
              (2 : ℝ) ^ Fintype.card (Fin s) := by
        rw [Fintype.card_fin]
        exact div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
      have hhoeff := card_filter_signedSum_ge_div_two_pow_le (Finset.univ : Finset (Fin s)) f
        (fun _ hi ↦ absurd (Finset.mem_univ _) hi) (fun _ _ ↦ Or.inr fun _ ↦ rfl) hδ_pos
      rw [Finset.card_fin] at hhoeff
      simp only [hs_pos.ne', ↓reduceIte] at hhoeff
      refine hcard_le.trans (hhoeff.trans (Real.exp_le_exp.mpr ?_))
      have hquad := sq_div_two_mul_ge_div_sixteen ha_pos hs_pos
      calc -δ ^ 2 / (2 * (s : ℝ)) = -(δ ^ 2 / (2 * (s : ℝ))) := by ring
        _ ≤ -((1 / 16 : ℝ) * a) := neg_le_neg hquad
        _ = -(1 / 16 : ℝ) * t * (M : ℝ) := by dsimp only [a]; ring

private lemma isProbabilityMeasure_uniformBool :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
  ⟨by simp [Measure.uniformOfFinset, ENNReal.inv_two_add_inv_two]⟩

private lemma measureReal_pi_uniformBool_eq_card_div_two_pow {s : ℕ} (A : Set (Fin s → Bool)) :
    (Measure.pi fun _ : Fin s ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)).real A =
      ((let _ := Classical.decPred (· ∈ A)
        Finset.univ.filter fun β : Fin s → Bool ↦ β ∈ A).card : ℝ) / (2 : ℝ) ^ s := by
  let _ := Classical.decPred (· ∈ A)
  let u : Measure Bool := Measure.uniformOfFinset (Finset.univ : Finset Bool)
  let μ : Measure (Fin s → Bool) := Measure.pi fun _ : Fin s ↦ u
  have hu_prob : IsProbabilityMeasure u := isProbabilityMeasure_uniformBool
  have hsingle : ∀ β : Fin s → Bool, μ.real {β} = (2 : ℝ)⁻¹ ^ s := fun β ↦ by
    rw [measureReal_def, Measure.pi_singleton]
    have hcoord : ∀ k : Fin s, u {β k} = (2 : ℝ≥0∞)⁻¹ := fun k ↦ by
      rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_bool]
      norm_num
    simp_rw [hcoord, Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow]
    norm_num
  have hA_eq : A = ⋃ β ∈ Finset.univ.filter (fun β : Fin s → Bool ↦ β ∈ A), ({β} : Set _) := by
    ext β; simp
  have hdisj :
      (↑(Finset.univ.filter fun β : Fin s → Bool ↦ β ∈ A) : Set (Fin s → Bool)).PairwiseDisjoint
        (fun β : Fin s → Bool ↦ ({β} : Set _)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  conv_lhs => rw [hA_eq]
  rw [measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
    Finset.sum_congr rfl fun β _ ↦ hsingle β, Finset.sum_const, nsmul_eq_mul, inv_pow,
    div_eq_mul_inv]

/-- **Symmetrized `2M`-sample Binomial Hoeffding–Chernoff bound (`Measure.pi` Bernoulli(1/2)
form)**: over `Fin s → Bool` equipped with `Measure.pi` of uniform `Bool` coins, the probability
that `c + B < (1 / 2) * t * M` and `c + (s - B) ≥ (96 / 100) * t * M` is at most
`exp (- (1 / 16) * t * M)`. -/
theorem measureReal_pi_uniformBool_symm_binomial_le (c s M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin s ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)).real
        {β : Fin s → Bool |
          (c : ℝ) + ((Finset.univ.filter fun k : Fin s ↦ β k = true).card : ℝ) <
            (1 / 2 : ℝ) * t * M ∧
          (96 / 100 : ℝ) * t * M ≤
            (c : ℝ) + ((s - (Finset.univ.filter fun k : Fin s ↦ β k = true).card : ℕ) : ℝ)} ≤
      Real.exp (- (1 / 16 : ℝ) * t * M) := by
  rw [measureReal_pi_uniformBool_eq_card_div_two_pow]
  have hfilter_eq : (let _ := Classical.decPred (· ∈ {β : Fin s → Bool |
        (c : ℝ) + ((Finset.univ.filter fun k : Fin s ↦ β k = true).card : ℝ) <
          (1 / 2 : ℝ) * t * M ∧
        (96 / 100 : ℝ) * t * M ≤
          (c : ℝ) + ((s - (Finset.univ.filter fun k : Fin s ↦ β k = true).card : ℕ) : ℝ)})
      Finset.univ.filter fun β : Fin s → Bool ↦
      β ∈ {β : Fin s → Bool |
        (c : ℝ) + ((Finset.univ.filter fun k : Fin s ↦ β k = true).card : ℝ) <
          (1 / 2 : ℝ) * t * M ∧
        (96 / 100 : ℝ) * t * M ≤
          (c : ℝ) + ((s - (Finset.univ.filter fun k : Fin s ↦ β k = true).card : ℕ) : ℝ)}) =
      Finset.univ.filter fun β : Fin s → Bool ↦
        (c : ℝ) + ((Finset.univ.filter fun k : Fin s ↦ β k = true).card : ℝ) <
          (1 / 2 : ℝ) * t * M ∧
        (96 / 100 : ℝ) * t * M ≤
          (c : ℝ) + ((s - (Finset.univ.filter fun k : Fin s ↦ β k = true).card : ℕ) : ℝ) := by
    rw [Finset.filter_congr_decidable]
    ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [hfilter_eq]
  exact card_filter_symm_binomial_div_two_pow_le c s M ht

/-- **Symmetrized `2M`-sample Binomial Hoeffding–Chernoff bound (`Bin(s, 1 / 2)` form)**: under
`Bin(s, 1 / 2)`, the probability that `c + B < (1 / 2) * t * M` and
`c + (s - B) ≥ (96 / 100) * t * M` is at most `exp (- (1 / 16) * t * M)`. -/
theorem binomial_real_symm_binomial_le (c s M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Bin(s, (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)).real
        {B : ℕ |
          (c : ℝ) + (B : ℝ) < (1 / 2 : ℝ) * t * M ∧
          (96 / 100 : ℝ) * t * M ≤ (c : ℝ) + ((s - B : ℕ) : ℝ)} ≤
      Real.exp (- (1 / 16 : ℝ) * t * M) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let u : Measure Bool := Measure.uniformOfFinset (Finset.univ : Finset Bool)
  let μB : Measure (Fin s → Bool) := Measure.pi fun _ : Fin s ↦ u
  let toNat : Bool → ℕ := fun b ↦ if b then 1 else 0
  let sumTrue : (Fin s → Bool) → ℕ := fun β ↦ (Finset.univ.filter fun k : Fin s ↦ β k = true).card
  have hu_prob : IsProbabilityMeasure u := isProbabilityMeasure_uniformBool
  have hmap_coord : u.map toNat = Ber((1 : ℕ), 0, half) := by
    have hu_eq : u = (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false := by
      have h2inv : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
      ext E hE
      simp only [u, Measure.uniformOfFinset, Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat,
        Fintype.sum_bool, add_apply, smul_apply, Measure.dirac_apply' _ hE, ENNReal.smul_def,
        h2inv]
    have hhalf_eq : unitInterval.toNNReal half = (2⁻¹ : ℝ≥0) := by ext; norm_num [half]
    have hsig_eq : unitInterval.toNNReal (unitInterval.symm half) = (2⁻¹ : ℝ≥0) := by
      ext; norm_num [half]
    rw [hu_eq, Measure.map_add, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' Measurable.of_discrete, Measure.map_dirac' Measurable.of_discrete,
      bernoulliMeasure_def, hhalf_eq, hsig_eq]
    · simp [toNat]
    · exact Measurable.of_discrete.aemeasurable
    · exact Measurable.of_discrete.aemeasurable
    · exact Measurable.of_discrete
  have hpi_map : μB.map (fun β k ↦ toNat (β k)) =
      Measure.pi fun _ : Fin s ↦ Ber((1 : ℕ), 0, half) :=
    (measurePreserving_pi (fun _ : Fin s ↦ u) (fun _ : Fin s ↦ Ber((1 : ℕ), 0, half))
      fun _ ↦ ⟨Measurable.of_discrete, hmap_coord⟩).map_eq
  have hindep : iIndepFun (fun (k : Fin s) (ω : Fin s → ℕ) ↦ ω k)
      (Measure.pi fun _ : Fin s ↦ Ber((1 : ℕ), 0, half)) := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hsum_law : HasLaw (fun ω : Fin s → ℕ ↦ ∑ k : Fin s, ω k) Bin(s, half)
      (Measure.pi fun _ : Fin s ↦ Ber((1 : ℕ), 0, half)) := by
    simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep
      fun k ↦ (measurePreserving_eval (fun _ : Fin s ↦ Ber((1 : ℕ), 0, half)) k).hasLaw
  have hsum_eq : ∀ β : Fin s → Bool, (∑ k : Fin s, toNat (β k)) = sumTrue β := fun β ↦ by
    dsimp only [sumTrue, toNat]; rw [Finset.card_filter]
  have hlaw_bool : HasLaw sumTrue Bin(s, half) μB := by
    refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
    rw [show sumTrue = (fun ω : Fin s → ℕ ↦ ∑ k : Fin s, ω k) ∘ (fun β k ↦ toNat (β k)) by
      ext β; exact (hsum_eq β).symm,
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hpi_map, hsum_law.map_eq]
  rw [← hlaw_bool.measureReal_eq (p := fun B : ℕ ↦
      (c : ℝ) + (B : ℝ) < (1 / 2 : ℝ) * t * M ∧
      (96 / 100 : ℝ) * t * M ≤ (c : ℝ) + ((s - B : ℕ) : ℝ)) MeasurableSet.of_discrete]
  exact measureReal_pi_uniformBool_symm_binomial_le c s M ht

end BinomialHoeffding

/-! ### 3. Ghost-Sample Desymmetrization and VC Relative Lower-Tail Bound -/

section VCRelativeLowerTail

private lemma measurableSet_exists_count_lt {α : Type*} [MeasurableSpace α] {M : ℕ}
    {𝒞 : Set (Set α)} (hcount : 𝒞.Countable) (hmeas : ∀ X ∈ 𝒞, MeasurableSet X) (r : ℝ) :
    MeasurableSet
      {x : Fin M → α | ∃ X ∈ 𝒞,
        ((let _ := Classical.propDecidable
          Finset.univ.filter fun j : Fin M ↦ x j ∈ X).card : ℝ) < r} := by
  have hEq :
      {x : Fin M → α | ∃ X ∈ 𝒞,
        ((let _ := Classical.propDecidable
          Finset.univ.filter fun j : Fin M ↦ x j ∈ X).card : ℝ) < r} =
      ⋃ X ∈ 𝒞,
        {x : Fin M → α |
          ((let _ := Classical.propDecidable
            Finset.univ.filter fun j : Fin M ↦ x j ∈ X).card : ℝ) < r} := by
    ext x; simp
  rw [hEq]
  exact MeasurableSet.biUnion hcount fun X hX ↦
    measurableSet_lt (measurable_card_filter_mem (hmeas X hX)) measurable_const

private lemma measurableSet_exists_count_lt_and_ge {α : Type*} [MeasurableSpace α] {M : ℕ}
    {𝒞 : Set (Set α)} (hcount : 𝒞.Countable) (hmeas : ∀ X ∈ 𝒞, MeasurableSet X) (r₁ r₂ : ℝ) :
    MeasurableSet
      {p : (Fin M → α) × (Fin M → α) | ∃ X ∈ 𝒞,
        ((let _ := Classical.propDecidable
          Finset.univ.filter fun j : Fin M ↦ p.1 j ∈ X).card : ℝ) < r₁ ∧
        r₂ ≤ ((let _ := Classical.propDecidable
          Finset.univ.filter fun j : Fin M ↦ p.2 j ∈ X).card : ℝ)} := by
  have hEq :
      {p : (Fin M → α) × (Fin M → α) | ∃ X ∈ 𝒞,
        ((let _ := Classical.propDecidable
          Finset.univ.filter fun j : Fin M ↦ p.1 j ∈ X).card : ℝ) < r₁ ∧
        r₂ ≤ ((let _ := Classical.propDecidable
          Finset.univ.filter fun j : Fin M ↦ p.2 j ∈ X).card : ℝ)} =
      ⋃ X ∈ 𝒞,
        ({x : Fin M → α |
          ((let _ := Classical.propDecidable
            Finset.univ.filter fun j : Fin M ↦ x j ∈ X).card : ℝ) < r₁} ×ˢ
         {y : Fin M → α |
          r₂ ≤ ((let _ := Classical.propDecidable
            Finset.univ.filter fun j : Fin M ↦ y j ∈ X).card : ℝ)}) := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, exists_prop]
  rw [hEq]
  exact MeasurableSet.biUnion hcount fun X hX ↦
    (measurableSet_lt (measurable_card_filter_mem (hmeas X hX)) measurable_const).prod
      (measurableSet_le measurable_const (measurable_card_filter_mem (hmeas X hX)))

private lemma measureReal_exists_count_lt_le_two_mul_prod {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {M : ℕ} {t : ℝ} (ht0 : 0 < t)
    {𝒞 : Set (Set α)} (hcount : 𝒞.Countable) (hmeas : ∀ X ∈ 𝒞, MeasurableSet X)
    (hp : ∀ X ∈ 𝒞, t ≤ P.real X) (hMt : 1250 ≤ (M : ℝ) * t) :
    let μ : Measure (Fin M → α) := Measure.pi fun _ : Fin M ↦ P
    μ.real {x : Fin M → α | ∃ X ∈ 𝒞,
        ((let _ := Classical.propDecidable
          Finset.univ.filter fun j : Fin M ↦ x j ∈ X).card : ℝ) < (t / 2) * M} ≤
      2 * (μ.prod μ).real {p : (Fin M → α) × (Fin M → α) | ∃ X ∈ 𝒞,
        ((let _ := Classical.propDecidable
          Finset.univ.filter fun j : Fin M ↦ p.1 j ∈ X).card : ℝ) < (t / 2) * M ∧
        (96 / 100 : ℝ) * t * M ≤ ((let _ := Classical.propDecidable
          Finset.univ.filter fun j : Fin M ↦ p.2 j ∈ X).card : ℝ)} := by
  intro μ
  let E₁ : Set (Fin M → α) := {x : Fin M → α | ∃ X ∈ 𝒞,
    ((let _ := Classical.propDecidable
      Finset.univ.filter fun j : Fin M ↦ x j ∈ X).card : ℝ) < (t / 2) * M}
  let E₂ : Set ((Fin M → α) × (Fin M → α)) := {p : (Fin M → α) × (Fin M → α) | ∃ X ∈ 𝒞,
    ((let _ := Classical.propDecidable
      Finset.univ.filter fun j : Fin M ↦ p.1 j ∈ X).card : ℝ) < (t / 2) * M ∧
    (96 / 100 : ℝ) * t * M ≤ ((let _ := Classical.propDecidable
      Finset.univ.filter fun j : Fin M ↦ p.2 j ∈ X).card : ℝ)}
  have hE₁ : MeasurableSet E₁ := measurableSet_exists_count_lt hcount hmeas _
  have hE₂ : MeasurableSet E₂ := measurableSet_exists_count_lt_and_ge hcount hmeas _ _
  have hslice : ∀ x ∈ E₁, (2⁻¹ : ℝ≥0∞) ≤ μ (Prod.mk x ⁻¹' E₂) := fun x hx ↦ by
    obtain ⟨X, hX, hx_lt⟩ := hx
    let G : Set (Fin M → α) := {y : Fin M → α |
      (96 / 100 : ℝ) * t * M ≤ ((let _ := Classical.propDecidable
        Finset.univ.filter fun j : Fin M ↦ y j ∈ X).card : ℝ)}
    have hG_meas : MeasurableSet G :=
      measurableSet_le measurable_const (measurable_card_filter_mem (hmeas X hX))
    have hsub_G : G ⊆ Prod.mk x ⁻¹' E₂ := fun y hy ↦ ⟨X, hX, hx_lt, hy⟩
    have hcompl : μ Gᶜ ≤ 2⁻¹ := by
      have hG_compl : Gᶜ = {y : Fin M → α |
          ((let _ := Classical.propDecidable
            Finset.univ.filter fun j : Fin M ↦ y j ∈ X).card : ℝ) <
            (96 / 100 : ℝ) * t * M} := by ext y; simp [G]
      have hreal := measureReal_pi_card_filter_lt_le_of_chebyshev P (hmeas X hX) ht0
        (hp X hX) hMt
      rw [← hG_compl] at hreal
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ Gᶜ), ← measureReal_def]
      exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (by
        rw [show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) from (ENNReal.coe_inv two_ne_zero).symm,
          ← ENNReal.ofReal_coe_nnreal]; norm_num)
    have hG_ge : (2⁻¹ : ℝ≥0∞) ≤ μ G := by
      have hsum : μ G + μ Gᶜ = 1 := by rw [measure_add_measure_compl hG_meas, measure_univ]
      rw [ENNReal.eq_sub_of_add_eq (measure_ne_top μ Gᶜ) hsum]
      calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := by
            rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_right (by norm_num)]
        _ ≤ 1 - μ Gᶜ := tsub_le_tsub_left hcompl 1
    exact hG_ge.trans (measure_mono hsub_G)
  have hprod_ge : (2⁻¹ : ℝ≥0∞) * μ E₁ ≤ (μ.prod μ) E₂ := by
    rw [Measure.prod_apply hE₂]
    calc
      (2⁻¹ : ℝ≥0∞) * μ E₁
        = ∫⁻ x, E₁.indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) x ∂μ := by
          rw [lintegral_indicator hE₁, setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x, μ (Prod.mk x ⁻¹' E₂) ∂μ := lintegral_mono fun x ↦ by
          by_cases hx : x ∈ E₁
          · rw [Set.indicator_of_mem hx]; exact hslice x hx
          · rw [Set.indicator_of_notMem hx]; exact bot_le
  have hreal_ge : (1 / 2 : ℝ) * μ.real E₁ ≤ (μ.prod μ).real E₂ := by
    have htoReal := ENNReal.toReal_mono (measure_ne_top (μ.prod μ) E₂) hprod_ge
    simpa [ENNReal.toReal_mul, measureReal_def] using htoReal
  change μ.real E₁ ≤ 2 * (μ.prod μ).real E₂
  linarith

private def swapSample {α : Type*} {M : ℕ} (σ : Fin M → Bool)
    (p : (Fin M → α) × (Fin M → α)) : (Fin M → α) × (Fin M → α) :=
  (fun j ↦ if σ j then p.1 j else p.2 j, fun j ↦ if σ j then p.2 j else p.1 j)

private lemma measurePreserving_swapSample {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {M : ℕ} (σ : Fin M → Bool) :
    MeasurePreserving (swapSample (α := α) σ)
      ((Measure.pi fun _ : Fin M ↦ P).prod (Measure.pi fun _ : Fin M ↦ P))
      ((Measure.pi fun _ : Fin M ↦ P).prod (Measure.pi fun _ : Fin M ↦ P)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α α (Fin M)
  let f : Fin M → α × α → α × α := fun j ↦ if σ j then id else Prod.swap
  have hmp_f : ∀ j : Fin M, MeasurePreserving (f j) (P.prod P) (P.prod P) := fun j ↦ by
    by_cases hj : σ j = true
    · simp [f, hj, MeasurePreserving.id]
    · simp [f, hj, Measure.measurePreserving_swap]
  have hmp_e := measurePreserving_arrowProdEquivProdArrow α α (Fin M) (fun _ ↦ P) (fun _ ↦ P)
  have heq : (e ∘ (fun (z : Fin M → α × α) j ↦ f j (z j)) ∘ e.symm) = swapSample σ := by
    ext p j <;> by_cases hj : σ j = true <;> simp [e, f, swapSample, hj,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rw [← heq]
  exact hmp_e.comp ((measurePreserving_pi _ _ hmp_f).comp hmp_e.symm)

private lemma card_filter_swapSample_trace_le {α : Type*} {M : ℕ} {𝒞 : Set (Set α)}
    (x y : Fin M → α) {t : ℝ} (ht : 0 ≤ t) :
    let E₂ : Set ((Fin M → α) × (Fin M → α)) := {p : (Fin M → α) × (Fin M → α) | ∃ X ∈ 𝒞,
      ((let _ := Classical.propDecidable
        Finset.univ.filter fun j : Fin M ↦ p.1 j ∈ X).card : ℝ) < (t / 2) * M ∧
      (96 / 100 : ℝ) * t * M ≤ ((let _ := Classical.propDecidable
        Finset.univ.filter fun j : Fin M ↦ p.2 j ∈ X).card : ℝ)}
    ((let _ := Classical.decPred fun σ : Fin M → Bool ↦ swapSample σ (x, y) ∈ E₂
      Finset.univ.filter fun σ : Fin M → Bool ↦ swapSample σ (x, y) ∈ E₂).card : ℝ) /
        (2 : ℝ) ^ M ≤
      ((tupleTrace 𝒞 (Sum.elim x y)).card : ℝ) * Real.exp (- (1 / 16 : ℝ) * t * M) := by
  intro E₂
  classical
  let z : Fin M ⊕ Fin M → α := Sum.elim x y
  let leftCount : Finset (Fin M ⊕ Fin M) → (Fin M → Bool) → ℕ := fun T σ ↦
    (Finset.univ.filter fun j : Fin M ↦ if σ j then Sum.inl j ∈ T else Sum.inr j ∈ T).card
  let rightCount : Finset (Fin M ⊕ Fin M) → (Fin M → Bool) → ℕ := fun T σ ↦
    (Finset.univ.filter fun j : Fin M ↦ if σ j then Sum.inr j ∈ T else Sum.inl j ∈ T).card
  let badT : Finset (Fin M ⊕ Fin M) → Finset (Fin M → Bool) := fun T ↦
    Finset.univ.filter fun σ : Fin M → Bool ↦
      (leftCount T σ : ℝ) < (1 / 2 : ℝ) * t * M ∧
      (96 / 100 : ℝ) * t * M ≤ (rightCount T σ : ℝ)
  have hsub : (Finset.univ.filter fun σ : Fin M → Bool ↦ swapSample σ (x, y) ∈ E₂) ⊆
      (tupleTrace 𝒞 z).biUnion badT := by
    intro σ hσ
    obtain ⟨X, hX, hlt, hge⟩ := (Finset.mem_filter.mp hσ).2
    let T : Finset (Fin M ⊕ Fin M) := Finset.univ.filter fun w : Fin M ⊕ Fin M ↦ z w ∈ X
    have hT_mem : T ∈ tupleTrace 𝒞 z := by simpa [T] using filter_mem_tupleTrace hX z
    have hL : (leftCount T σ : ℝ) = ((let _ := Classical.propDecidable
        Finset.univ.filter fun j : Fin M ↦ (swapSample σ (x, y)).1 j ∈ X).card : ℝ) := by
      congr 1; rw [Finset.filter_congr_decidable]
      refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
      cases hσj : σ j <;> simp [T, z, swapSample, hσj]
    have hR : (rightCount T σ : ℝ) = ((let _ := Classical.propDecidable
        Finset.univ.filter fun j : Fin M ↦ (swapSample σ (x, y)).2 j ∈ X).card : ℝ) := by
      congr 1; rw [Finset.filter_congr_decidable]
      refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
      cases hσj : σ j <;> simp [T, z, swapSample, hσj]
    refine Finset.mem_biUnion.mpr ⟨T, hT_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · rw [hL]; linarith
    · rw [hR]; exact hge
  have hsingleT : ∀ T : Finset (Fin M ⊕ Fin M),
      ((badT T).card : ℝ) / (2 : ℝ) ^ M ≤ Real.exp (- (1 / 16 : ℝ) * t * M) := fun T ↦ by
    rcases eq_or_lt_of_le (mul_nonneg ht (Nat.cast_nonneg M)) with ha0 | ha_pos
    · have hemp : badT T = ∅ := by
        ext σ; simp only [badT, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]; intro hlt _
        have ha' : (1 / 2 : ℝ) * t * M = 0 := by linarith
        have hnn : (0 : ℝ) ≤ leftCount T σ := Nat.cast_nonneg _
        linarith
      rw [hemp]; simp only [Finset.card_empty, Nat.cast_zero, zero_div]; exact (Real.exp_pos _).le
    · let Jboth : Finset (Fin M) :=
        Finset.univ.filter fun j : Fin M ↦ Sum.inl j ∈ T ∧ Sum.inr j ∈ T
      let Jxor : Finset (Fin M) :=
        Finset.univ.filter fun j : Fin M ↦ decide (Sum.inl j ∈ T) ≠ decide (Sum.inr j ∈ T)
      let c : ℕ := Jboth.card
      let s : ℕ := Jxor.card
      have hsum_LR : ∀ σ : Fin M → Bool, leftCount T σ + rightCount T σ = 2 * c + s := fun σ ↦ by
        let g : Fin M → ℕ := fun j ↦
          (if (if σ j then Sum.inl j ∈ T else Sum.inr j ∈ T) then 1 else 0) +
          (if (if σ j then Sum.inr j ∈ T else Sum.inl j ∈ T) then 1 else 0)
        have hLHS : leftCount T σ + rightCount T σ = ∑ j : Fin M, g j := by
          simp only [leftCount, rightCount, Finset.card_filter, g, Finset.sum_add_distrib]
        have hcoord : ∀ j : Fin M,
            g j = (if j ∈ Jboth then 2 else 0) + (if j ∈ Jxor then 1 else 0) := fun j ↦ by
          dsimp only [g, Jboth, Jxor]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hL : Sum.inl j ∈ T <;> by_cases hR : Sum.inr j ∈ T <;>
            cases σ j <;> simp [hL, hR]
        rw [hLHS]; simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_ite_mem,
          Finset.univ_inter, Finset.sum_const, smul_eq_mul]; dsimp only [c, s]; ring
      rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
      · have hJxor_emp : Jxor = ∅ := Finset.card_eq_zero.mp hs0
        have hLR_eq : ∀ σ : Fin M → Bool, leftCount T σ = rightCount T σ := fun σ ↦ by
          have hmem : ∀ j : Fin M, (Sum.inl j ∈ T ↔ Sum.inr j ∈ T) := fun j ↦ by
            have hj_not : j ∉ Jxor := hJxor_emp ▸ Finset.notMem_empty j
            simpa [Jxor] using hj_not
          dsimp only [leftCount, rightCount]; congr 1
          refine Finset.filter_congr fun j _ ↦ by cases σ j <;> simp [hmem j]
        have hbad_emp : badT T = ∅ := by
          ext σ; simp only [badT, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and]; intro hlt hge
          rw [hLR_eq σ] at hlt; linarith
        rw [hbad_emp]; simp only [Finset.card_empty, Nat.cast_zero, zero_div]
        exact (Real.exp_pos _).le
      · let a : ℝ := t * (M : ℝ)
        let δ : ℝ := max ((46 / 100 : ℝ) * a) ((s : ℝ) - a)
        have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
        let f : Fin M → Bool → ℝ := fun j b ↦
          (if (if b then Sum.inr j ∈ T else Sum.inl j ∈ T) then (1 : ℝ) else 0) -
          (if (if b then Sum.inl j ∈ T else Sum.inr j ∈ T) then (1 : ℝ) else 0)
        have hf_out : ∀ j ∉ Jxor, ∀ b : Bool, f j b = 0 := fun j hj b ↦ by
          simp only [Jxor, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not,
            decide_eq_decide] at hj
          cases b <;> simp [f, hj]
        have hf_in : ∀ j ∈ Jxor, (∀ b : Bool, f j b = if b then 1 else -1) ∨
            (∀ b : Bool, f j b = if b then -1 else 1) := fun j hj ↦ by
          simp only [Jxor, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            decide_eq_decide] at hj
          by_cases hL : Sum.inl j ∈ T
          · have hR : Sum.inr j ∉ T := fun hR ↦ hj ⟨fun _ ↦ hR, fun _ ↦ hL⟩
            right; intro b; cases b <;> simp [f, hL, hR]
          · have hR : Sum.inr j ∈ T := by
              by_contra hRn; exact hj ⟨fun h ↦ absurd h hL, fun h ↦ absurd h hRn⟩
            left; intro b; cases b <;> simp [f, hL, hR]
        have hsum_f : ∀ σ : Fin M → Bool,
            ∑ j : Fin M, f j (σ j) = (rightCount T σ : ℝ) - (leftCount T σ : ℝ) := fun σ ↦ by
          simp only [f, Finset.sum_sub_distrib, rightCount, leftCount, Finset.card_filter,
            Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        have hbad_sub : badT T ⊆
            Finset.univ.filter fun σ : Fin M → Bool ↦ δ ≤ ∑ j : Fin M, f j (σ j) := by
          intro σ hσ
          simp only [badT, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          rw [hsum_f σ]
          have h1 : (46 / 100 : ℝ) * a ≤ (rightCount T σ : ℝ) - (leftCount T σ : ℝ) := by
            dsimp only [a]; linarith
          have hsumR : (leftCount T σ : ℝ) + (rightCount T σ : ℝ) = 2 * (c : ℝ) + (s : ℝ) := by
            exact_mod_cast hsum_LR σ
          have hc_nn : (0 : ℝ) ≤ c := Nat.cast_nonneg c
          have h2 : (s : ℝ) - a ≤ (rightCount T σ : ℝ) - (leftCount T σ : ℝ) := by
            dsimp only [a]; linarith
          exact max_le h1 h2
        have hcard_le :
            ((badT T).card : ℝ) / (2 : ℝ) ^ M ≤
              ((Finset.univ.filter fun σ : Fin M → Bool ↦ δ ≤ ∑ j : Fin M, f j (σ j)).card : ℝ) /
                (2 : ℝ) ^ Fintype.card (Fin M) := by
          rw [Fintype.card_fin]
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hbad_sub))
            (by positivity)
        have hhoeff := card_filter_signedSum_ge_div_two_pow_le Jxor f hf_out hf_in hδ_pos
        simp only [show Jxor.card ≠ 0 from hs_pos.ne', ↓reduceIte] at hhoeff
        refine hcard_le.trans (hhoeff.trans (Real.exp_le_exp.mpr ?_))
        have hquad := sq_div_two_mul_ge_div_sixteen ha_pos hs_pos
        calc -δ ^ 2 / (2 * (Jxor.card : ℝ)) = -(δ ^ 2 / (2 * (s : ℝ))) := by ring
          _ ≤ -((1 / 16 : ℝ) * a) := neg_le_neg hquad
          _ = -(1 / 16 : ℝ) * t * (M : ℝ) := by dsimp only [a]; ring
  have hcard_sum :
      ((let _ := Classical.decPred fun σ : Fin M → Bool ↦ swapSample σ (x, y) ∈ E₂;
        Finset.univ.filter fun σ : Fin M → Bool ↦ swapSample σ (x, y) ∈ E₂).card : ℝ) ≤
        ∑ T ∈ tupleTrace 𝒞 z, ((badT T).card : ℝ) := by
    rw [Finset.filter_congr_decidable]
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    ((let _ := Classical.decPred fun σ : Fin M → Bool ↦ swapSample σ (x, y) ∈ E₂;
        Finset.univ.filter fun σ : Fin M → Bool ↦ swapSample σ (x, y) ∈ E₂).card : ℝ) /
        (2 : ℝ) ^ M
      ≤ (∑ T ∈ tupleTrace 𝒞 z, ((badT T).card : ℝ)) / (2 : ℝ) ^ M :=
        div_le_div_of_nonneg_right hcard_sum (by positivity)
    _ = ∑ T ∈ tupleTrace 𝒞 z, ((badT T).card : ℝ) / (2 : ℝ) ^ M := Finset.sum_div _ _ _
    _ ≤ ∑ _T ∈ tupleTrace 𝒞 z, Real.exp (- (1 / 16 : ℝ) * t * M) :=
        Finset.sum_le_sum fun T _ ↦ hsingleT T
    _ = ((tupleTrace 𝒞 z).card : ℝ) * Real.exp (- (1 / 16 : ℝ) * t * M) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma measureReal_prod_exists_count_lt_and_ge_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {V M : ℕ} (hV : 1 ≤ V) (hVM : V ≤ 2 * M)
    {t : ℝ} (ht : 0 ≤ t) {𝒞 : Set (Set α)} (hcount : 𝒞.Countable)
    (hmeas : ∀ X ∈ 𝒞, MeasurableSet X) (hvc : HasVCDimLe 𝒞 V) :
    let μ : Measure (Fin M → α) := Measure.pi fun _ : Fin M ↦ P
    (μ.prod μ).real {p : (Fin M → α) × (Fin M → α) | ∃ X ∈ 𝒞,
        ((let _ := Classical.propDecidable
          Finset.univ.filter fun j : Fin M ↦ p.1 j ∈ X).card : ℝ) < (t / 2) * M ∧
        (96 / 100 : ℝ) * t * M ≤ ((let _ := Classical.propDecidable
          Finset.univ.filter fun j : Fin M ↦ p.2 j ∈ X).card : ℝ)} ≤
      ((2 * Real.exp 1 * M / V) ^ V) * Real.exp (-t * M / 16) := by
  intro μ
  let E₂ : Set ((Fin M → α) × (Fin M → α)) := {p : (Fin M → α) × (Fin M → α) | ∃ X ∈ 𝒞,
    ((let _ := Classical.propDecidable
      Finset.univ.filter fun j : Fin M ↦ p.1 j ∈ X).card : ℝ) < (t / 2) * M ∧
    (96 / 100 : ℝ) * t * M ≤ ((let _ := Classical.propDecidable
      Finset.univ.filter fun j : Fin M ↦ p.2 j ∈ X).card : ℝ)}
  have hE₂ : MeasurableSet E₂ := measurableSet_exists_count_lt_and_ge hcount hmeas _ _
  have hterm_eq : ∀ σ : Fin M → Bool,
      (μ.prod μ).real E₂ =
        ∫ p, E₂.indicator (fun _ ↦ (1 : ℝ)) (swapSample σ p) ∂(μ.prod μ) := fun σ ↦ by
    have hmp := measurePreserving_swapSample P σ
    have hpre : (μ.prod μ).real E₂ = (μ.prod μ).real (swapSample σ ⁻¹' E₂) := by
      rw [measureReal_def, measureReal_def, hmp.measure_preimage hE₂.nullMeasurableSet]
    rw [hpre, ← integral_indicator_one (hE₂.preimage hmp.measurable)]
    rfl
  have hint_term : ∀ σ : Fin M → Bool,
      Integrable (fun p ↦ E₂.indicator (fun _ ↦ (1 : ℝ)) (swapSample σ p)) (μ.prod μ) :=
    fun σ ↦ (integrable_indicator_iff
      (hE₂.preimage (measurePreserving_swapSample P σ).measurable)).mpr
        (integrableOn_const (by simp))
  have havg_eq : (μ.prod μ).real E₂ =
      ∫ p, ((2 : ℝ) ^ M)⁻¹ * ∑ σ : Fin M → Bool,
        E₂.indicator (fun _ ↦ (1 : ℝ)) (swapSample σ p) ∂(μ.prod μ) := by
    have hsum_term : (∑ σ : Fin M → Bool, (μ.prod μ).real E₂) =
        ∫ p, ∑ σ : Fin M → Bool, E₂.indicator (fun _ ↦ (1 : ℝ)) (swapSample σ p) ∂(μ.prod μ) := by
      rw [integral_finsetSum Finset.univ fun σ _ ↦ hint_term σ]
      exact Finset.sum_congr rfl fun σ _ ↦ hterm_eq σ
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum_term
    have h2M : ((2 : ℝ) ^ M) ≠ 0 := pow_ne_zero M two_ne_zero
    calc
      (μ.prod μ).real E₂
        = ((2 : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M * (μ.prod μ).real E₂) := by
          rw [inv_mul_cancel_left₀ h2M]
      _ = ((2 : ℝ) ^ M)⁻¹ * ∫ p, ∑ σ : Fin M → Bool,
            E₂.indicator (fun _ ↦ (1 : ℝ)) (swapSample σ p) ∂(μ.prod μ) := by rw [hsum_term]
      _ = ∫ p, ((2 : ℝ) ^ M)⁻¹ * ∑ σ : Fin M → Bool,
            E₂.indicator (fun _ ↦ (1 : ℝ)) (swapSample σ p) ∂(μ.prod μ) :=
          (integral_const_mul _ _).symm
  have hpt : ∀ p : (Fin M → α) × (Fin M → α),
      ((2 : ℝ) ^ M)⁻¹ * ∑ σ : Fin M → Bool, E₂.indicator (fun _ ↦ (1 : ℝ)) (swapSample σ p) ≤
        ((2 * Real.exp 1 * M / V) ^ V) * Real.exp (-t * M / 16) := fun p ↦ by
    let _ := Classical.decPred fun σ : Fin M → Bool ↦ swapSample σ p ∈ E₂
    have hind_sum : (∑ σ : Fin M → Bool, E₂.indicator (fun _ ↦ (1 : ℝ)) (swapSample σ p)) =
        ((Finset.univ.filter fun σ : Fin M → Bool ↦ swapSample σ p ∈ E₂).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hmem : swapSample σ p ∈ E₂ <;> simp [hmem]
    rw [hind_sum, inv_mul_eq_div]
    have hcard_le := card_filter_swapSample_trace_le (𝒞 := 𝒞) p.1 p.2 ht
    have htrace_le :
        ((tupleTrace 𝒞 (Sum.elim p.1 p.2)).card : ℝ) ≤ (2 * Real.exp 1 * M / V) ^ V := by
      have hbin : (tupleTrace 𝒞 (Sum.elim p.1 p.2)).card ≤
          ∑ k ∈ Finset.range (V + 1), (2 * M).choose k := by
        simpa [Fintype.card_sum, Fintype.card_fin, two_mul] using
          hvc.card_tupleTrace_le_sum_choose (Sum.elim p.1 p.2)
      have hbinR : ((tupleTrace 𝒞 (Sum.elim p.1 p.2)).card : ℝ) ≤
          ∑ k ∈ Finset.range (V + 1), ((2 * M).choose k : ℝ) := by exact_mod_cast hbin
      refine hbinR.trans ((sum_choose_le_exp_mul_div_pow hV hVM).trans_eq ?_)
      congr 1; push_cast; ring
    have hexp_eq : - (1 / 16 : ℝ) * t * M = -t * M / 16 := by ring
    refine hcard_le.trans ?_
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_right htrace_le (Real.exp_pos _).le
  have hint_avg : Integrable (fun p : (Fin M → α) × (Fin M → α) ↦ ((2 : ℝ) ^ M)⁻¹ *
      ∑ σ : Fin M → Bool, E₂.indicator (fun _ ↦ (1 : ℝ)) (swapSample σ p)) (μ.prod μ) :=
    (integrable_finsetSum Finset.univ fun σ _ ↦ hint_term σ).const_mul _
  change (μ.prod μ).real E₂ ≤ ((2 * Real.exp 1 * M / V) ^ V) * Real.exp (-t * M / 16)
  rw [havg_eq]
  exact (integral_mono hint_avg (integrable_const _) hpt).trans_eq (by
    rw [integral_const, probReal_univ, one_smul])

/-- **Exponential relative VC lower-tail bound (without sample-size magic constants)**: for any
probability measure `P`, VC dimension bound `1 ≤ V ≤ 2 * M`, `0 < t` with `1250 ≤ M * t`,
and countable measurable VC class `𝒞` satisfying `∀ X ∈ 𝒞, t ≤ P.real X`,
`(Measure.pi fun _ : Fin M ↦ P).real {x | ∃ X ∈ 𝒞, count x X < (t / 2) * M} ≤
  2 * ((2 * Real.exp 1 * M / V) ^ V) * Real.exp (-t * M / 16)`. -/
theorem HasVCDimLe.measureReal_exists_count_lt_half_le_exp_bound {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {V M : ℕ} (hV : 1 ≤ V) (hVM : V ≤ 2 * M)
    {t : ℝ} (ht0 : 0 < t) (hMt : 1250 ≤ (M : ℝ) * t) {𝒞 : Set (Set α)}
    (hcount : 𝒞.Countable) (hmeas : ∀ X ∈ 𝒞, MeasurableSet X) (hvc : HasVCDimLe 𝒞 V)
    (hp : ∀ X ∈ 𝒞, t ≤ P.real X) :
    (Measure.pi fun _ : Fin M ↦ P).real
        {x : Fin M → α | ∃ X ∈ 𝒞,
          ((let _ := Classical.propDecidable
            Finset.univ.filter fun j : Fin M ↦ x j ∈ X).card : ℝ) < (t / 2) * M} ≤
      2 * ((2 * Real.exp 1 * M / V) ^ V) * Real.exp (-t * M / 16) := by
  have h1 := measureReal_exists_count_lt_le_two_mul_prod P ht0 hcount hmeas hp hMt
  have h2 := measureReal_prod_exists_count_lt_and_ge_le P hV hVM ht0.le hcount hmeas hvc
  linarith

end VCRelativeLowerTail

/-! ### 4. Sample-Complexity Arithmetic and Main Relative VC Theorems -/

section MainTheorems

private lemma log_eight_mul_vc_bound_le {V M : ℕ} (hV : 1 ≤ V) {t : ℝ} (ht0 : 0 < t)
    (ht14 : t ≤ 1 / 4) (hM : (320 + 32 * |Real.log t|) / t * V ≤ M) :
    8 * ((2 * Real.exp 1 * M / V) ^ V) * Real.exp (-t * M / 16) ≤ 1 / 100 := by
  have hV_pos : (0 : ℝ) < V := Nat.cast_pos.mpr hV
  have hlog_t_neg : Real.log t < 0 := Real.log_neg ht0 (by linarith)
  have hlog_abs : |Real.log t| = -Real.log t := abs_of_neg hlog_t_neg
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hneg := Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.exp_neg] at hneg
    have hlt : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
    exact (lt_inv_comm₀ (by positivity) (Real.exp_pos _)).mp hlt |>.trans_eq (by norm_num)
  have hexp_lt4 : Real.exp 1 < 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h1_lt_log_abs : 1 < |Real.log t| := by
    have ht14' : t ≤ (4 : ℝ)⁻¹ := by linarith
    have h4_le_inv : (4 : ℝ) ≤ t⁻¹ := (le_inv_comm₀ (by norm_num) ht0).mpr ht14'
    have hlog4 : Real.log 4 ≤ |Real.log t| := by
      rw [hlog_abs, ← Real.log_inv]; exact Real.log_le_log (by norm_num) h4_le_inv
    have h1_lt_log4 : 1 < Real.log 4 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp_lt4
    exact h1_lt_log4.trans_le hlog4
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    rw [← Real.log_exp 1]; exact Real.log_lt_log (by norm_num) h2
  let u : ℝ := t * (M : ℝ) / (16 * (V : ℝ))
  have hu_ge : 20 + 2 * |Real.log t| ≤ u := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hM ht0.le
    have heq : t * ((320 + 32 * |Real.log t|) / t * V) = (20 + 2 * |Real.log t|) * (16 * V) := by
      field_simp [ht0.ne']; ring
    linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  have hlog_u : Real.log u ≤ Real.log 8 + u / 8 - 1 := by
    have hu8_pos : 0 < u / 8 := by positivity
    conv_lhs => rw [show u = 8 * (u / 8) by ring, Real.log_mul (by norm_num) hu8_pos.ne']
    linarith [Real.log_le_sub_one_of_pos hu8_pos]
  have hM_pos : 0 < (M : ℝ) := lt_of_lt_of_le (by positivity) hM
  have hbase_pos : 0 < 2 * Real.exp 1 * (M : ℝ) / (V : ℝ) := by positivity
  have hratio_eq : 2 * Real.exp 1 * (M : ℝ) / (V : ℝ) = 32 * Real.exp 1 * u / t := by
    dsimp only [u]; field_simp [ht0.ne', hV_pos.ne']; ring
  have hlog_term : Real.log (2 * Real.exp 1 * (M : ℝ) / (V : ℝ)) - u ≤ -10 := by
    rw [hratio_eq, Real.log_div (by positivity) ht0.ne', Real.log_mul (by positivity) hu_pos.ne',
      Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    have hlog32 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; ring
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; ring
    have hneg_log_t : -Real.log t = |Real.log t| := hlog_abs.symm
    linarith
  have hexp_single : (2 * Real.exp 1 * (M : ℝ) / (V : ℝ)) * Real.exp (-u) ≤ Real.exp (-10) := by
    have hrew : (2 * Real.exp 1 * (M : ℝ) / (V : ℝ)) * Real.exp (-u) =
        Real.exp (Real.log (2 * Real.exp 1 * (M : ℝ) / (V : ℝ)) - u) := by
      conv_rhs => rw [Real.exp_sub, Real.exp_log hbase_pos, div_eq_mul_inv, ← Real.exp_neg]
    exact hrew ▸ Real.exp_le_exp.mpr hlog_term
  have hpow : ((2 * Real.exp 1 * (M : ℝ) / (V : ℝ)) ^ V) * Real.exp (-t * M / 16) ≤
      Real.exp (-10 * (V : ℝ)) := by
    have htm : -t * (M : ℝ) / 16 = (V : ℝ) * (-u) := by
      dsimp only [u]; field_simp [hV_pos.ne']
    rw [htm, Real.exp_nat_mul, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hexp_single V).trans_eq
      (by rw [← Real.exp_nat_mul, mul_comm])
  have hV_ge1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
  have hexp10 : Real.exp (-10 * (V : ℝ)) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith)
  have hexp_num : 8 * Real.exp (-10) ≤ 1 / 100 := by
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hpow2 : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h2_le_e 10
    have h800 : (800 : ℝ) ≤ Real.exp 10 := (by norm_num : (800 : ℝ) ≤ 2 ^ 10).trans hpow2
    rw [Real.exp_neg]
    have hinv : (Real.exp 10)⁻¹ ≤ (800 : ℝ)⁻¹ := inv_anti₀ (by positivity) h800
    linarith
  calc
    8 * ((2 * Real.exp 1 * M / V) ^ V) * Real.exp (-t * M / 16)
      = 8 * (((2 * Real.exp 1 * M / V) ^ V) * Real.exp (-t * M / 16)) := by ring
    _ ≤ 8 * Real.exp (-10 * (V : ℝ)) := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ ≤ 8 * Real.exp (-10) := mul_le_mul_of_nonneg_left hexp10 (by norm_num)
    _ ≤ 1 / 100 := hexp_num

/-- Quantitative sample-complexity inequality `8 * (2 e M / V)^V * exp (-t M / 16) ≤ 1 / 100`
whenever `1 ≤ V`, `0 < t ≤ 1 / 4`, and `M ≥ (320 + 32 * |log t|) / t * V`. -/
theorem eight_mul_exp_vc_bound_le {V M : ℕ} (hV : 1 ≤ V) {t : ℝ} (ht0 : 0 < t)
    (ht14 : t ≤ 1 / 4) (hM : (320 + 32 * |Real.log t|) / t * V ≤ M) :
    8 * ((2 * Real.exp 1 * M / V) ^ V) * Real.exp (-t * M / 16) ≤ 1 / 100 :=
  log_eight_mul_vc_bound_le hV ht0 ht14 hM

private lemma two_mul_exp_vc_bound_le_of_thirtySix_le {V M : ℕ} (hV : 36 ≤ V) {t : ℝ}
    (ht0 : 0 < t) (ht14 : t ≤ 1 / 4) (hM : (2999 + 1200 * |Real.log t|) / t * ((V : ℝ) / 36) ≤ M) :
    2 * ((2 * Real.exp 1 * M / V) ^ V) * Real.exp (-t * M / 16) ≤ 1 / 100 := by
  have hV_pos : (0 : ℝ) < V := by exact_mod_cast (by omega : 0 < V)
  have hlog_t_neg : Real.log t < 0 := Real.log_neg ht0 (by linarith)
  have hlog_abs : |Real.log t| = -Real.log t := abs_of_neg hlog_t_neg
  let u : ℝ := t * (M : ℝ) / (16 * (V : ℝ))
  have hu_ge : (2999 / 576 : ℝ) + (25 / 12 : ℝ) * |Real.log t| ≤ u := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hM ht0.le
    have heq : t * ((2999 + 1200 * |Real.log t|) / t * ((V : ℝ) / 36)) =
        ((2999 / 576 : ℝ) + (25 / 12 : ℝ) * |Real.log t|) * (16 * (V : ℝ)) := by
      field_simp [ht0.ne']; ring
    linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  have hlog_u : Real.log u ≤ Real.log 8 + u / 8 - 1 := by
    have hu8_pos : 0 < u / 8 := by positivity
    conv_lhs => rw [show u = 8 * (u / 8) by ring, Real.log_mul (by norm_num) hu8_pos.ne']
    linarith [Real.log_le_sub_one_of_pos hu8_pos]
  have hlog_abs_ge : 2 * Real.log 2 ≤ |Real.log t| := by
    have ht14' : t ≤ (4 : ℝ)⁻¹ := by linarith
    have h4_le_inv : (4 : ℝ) ≤ t⁻¹ := (le_inv_comm₀ (by norm_num) ht0).mpr ht14'
    rw [hlog_abs, ← Real.log_inv, ← Real.log_four_eq]
    exact Real.log_le_log (by norm_num) h4_le_inv
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hM_pos : 0 < (M : ℝ) := lt_of_lt_of_le (by positivity) hM
  have hbase_pos : 0 < 2 * Real.exp 1 * (M : ℝ) / (V : ℝ) := by positivity
  have hratio_eq : 2 * Real.exp 1 * (M : ℝ) / (V : ℝ) = 32 * Real.exp 1 * u / t := by
    dsimp only [u]; field_simp [ht0.ne', hV_pos.ne']; ring
  have hlog_term : Real.log (2 * Real.exp 1 * (M : ℝ) / (V : ℝ)) - u ≤ -1513 / 10000 := by
    rw [hratio_eq, Real.log_div (by positivity) ht0.ne', Real.log_mul (by positivity) hu_pos.ne',
      Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    have hlog32 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; ring
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; ring
    have hneg_log_t : -Real.log t = |Real.log t| := hlog_abs.symm
    linarith
  have hexp_single : (2 * Real.exp 1 * (M : ℝ) / (V : ℝ)) * Real.exp (-u) ≤
      Real.exp (-1513 / 10000) := by
    have hrew : (2 * Real.exp 1 * (M : ℝ) / (V : ℝ)) * Real.exp (-u) =
        Real.exp (Real.log (2 * Real.exp 1 * (M : ℝ) / (V : ℝ)) - u) := by
      conv_rhs => rw [Real.exp_sub, Real.exp_log hbase_pos, div_eq_mul_inv, ← Real.exp_neg]
    exact hrew ▸ Real.exp_le_exp.mpr hlog_term
  have hpow : ((2 * Real.exp 1 * (M : ℝ) / (V : ℝ)) ^ V) * Real.exp (-t * M / 16) ≤
      Real.exp ((-1513 / 10000) * (V : ℝ)) := by
    have htm : -t * (M : ℝ) / 16 = (V : ℝ) * (-u) := by
      dsimp only [u]; field_simp [hV_pos.ne']
    rw [htm, Real.exp_nat_mul, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hexp_single V).trans_eq
      (by rw [← Real.exp_nat_mul, mul_comm])
  have hV_ge36 : (36 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
  have hlog5_lt : Real.log 5 < 1609437913 / 1000000000 := by
    have hsub := (abs_sub_le_iff.mp Real.log_five_near_10).1; linarith
  have hlog200_lt : Real.log 200 ≤ 54468 / 10000 := by
    have h200 : (200 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (5 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h200, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; linarith
  have hexp_le_200 : Real.exp ((-1513 / 10000) * (V : ℝ)) ≤ (1 / 200 : ℝ) := by
    have hle1 : (-1513 / 10000 : ℝ) * (V : ℝ) ≤ -Real.log 200 := by nlinarith
    calc Real.exp ((-1513 / 10000 : ℝ) * (V : ℝ)) ≤ Real.exp (-Real.log 200) :=
          Real.exp_le_exp.mpr hle1
      _ = 1 / 200 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  calc
    2 * ((2 * Real.exp 1 * M / V) ^ V) * Real.exp (-t * M / 16)
      = 2 * (((2 * Real.exp 1 * M / V) ^ V) * Real.exp (-t * M / 16)) := by ring
    _ ≤ 2 * Real.exp ((-1513 / 10000) * (V : ℝ)) := mul_le_mul_of_nonneg_left hpow zero_le_two
    _ ≤ 2 * (1 / 200 : ℝ) := mul_le_mul_of_nonneg_left hexp_le_200 zero_le_two
    _ = 1 / 100 := by norm_num

private lemma v_le_two_mul_M_of_le {V M : ℕ} (hV : 1 ≤ V) {t : ℝ} (ht0 : 0 < t)
    (ht14 : t ≤ 1 / 4) {c : ℝ} (hc : 1 ≤ c) (hM : c / t * V ≤ M) : V ≤ 2 * M := by
  have hV_pos : (0 : ℝ) < V := Nat.cast_pos.mpr hV
  have h1 : (V : ℝ) ≤ c / t * V :=
    le_mul_of_one_le_left hV_pos.le ((one_le_div ht0).mpr (by linarith))
  have hVM_nat : V ≤ M := by exact_mod_cast h1.trans hM
  omega

/-- **Relative VC lower-tail uniform deviation bound (sharper Chebyshev + `320 + 32 |log t|`
threshold)**: if `P` is a probability measure on `α`, `1 ≤ V`, `0 < t ≤ 1 / 4`, `1250 ≤ M * t`,
`(320 + 32 * |log t|) / t * V ≤ M`, and `𝒞` is a countable measurable VC class with
`HasVCDimLe 𝒞 V` and `∀ X ∈ 𝒞, t ≤ P.real X`, then
`(Measure.pi fun _ : Fin M ↦ P).real {x | ∃ X ∈ 𝒞, count x X < (t / 2) * M} ≤ 1 / 100`. -/
theorem HasVCDimLe.measureReal_exists_count_lt_half_le_of_chebyshev {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {V M : ℕ} (hV : 1 ≤ V)
    {t : ℝ} (ht0 : 0 < t) (ht14 : t ≤ 1 / 4) (hMt : 1250 ≤ (M : ℝ) * t)
    {𝒞 : Set (Set α)} (hcount : 𝒞.Countable) (hmeas : ∀ X ∈ 𝒞, MeasurableSet X)
    (hvc : HasVCDimLe 𝒞 V) (hp : ∀ X ∈ 𝒞, t ≤ P.real X)
    (hM : (320 + 32 * |Real.log t|) / t * V ≤ M) :
    (Measure.pi fun _ : Fin M ↦ P).real
        {x : Fin M → α | ∃ X ∈ 𝒞,
          ((let _ := Classical.propDecidable
            Finset.univ.filter fun j : Fin M ↦ x j ∈ X).card : ℝ) < (t / 2) * M} ≤
      1 / 100 := by
  have hc : 1 ≤ 320 + 32 * |Real.log t| := by linarith [abs_nonneg (Real.log t)]
  have hVM : V ≤ 2 * M := v_le_two_mul_M_of_le hV ht0 ht14 hc hM
  have hmain := hvc.measureReal_exists_count_lt_half_le_exp_bound P hV hVM ht0 hMt hcount hmeas hp
  have hnum := eight_mul_exp_vc_bound_le hV ht0 ht14 hM
  have h2_le_8 : 2 * ((2 * Real.exp 1 * M / V) ^ V) * Real.exp (-t * M / 16) ≤
      8 * ((2 * Real.exp 1 * M / V) ^ V) * Real.exp (-t * M / 16) := by
    have hnn : 0 ≤ ((2 * Real.exp 1 * M / V) ^ V) * Real.exp (-t * M / 16) := by positivity
    linarith
  exact hmain.trans (h2_le_8.trans hnum)

/-- **Relative VC lower-tail uniform deviation bound**: if `P` is a probability measure on `α`,
`1 ≤ V`, `0 < t ≤ 1 / 4`, `𝒞` is a countable measurable VC class with `HasVCDimLe 𝒞 V` and
`∀ X ∈ 𝒞, t ≤ P.real X`, and `M ≥ (3000 + 1200 * |Real.log t|) / t * V`, then
`(Measure.pi fun _ : Fin M ↦ P).real {x | ∃ X ∈ 𝒞, count x X < (t / 2) * M} ≤ 1 / 100`. -/
theorem HasVCDimLe.measureReal_exists_count_lt_half_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {V M : ℕ} (hV : 1 ≤ V) {t : ℝ} (ht0 : 0 < t)
    (ht14 : t ≤ 1 / 4) {𝒞 : Set (Set α)} (hcount : 𝒞.Countable)
    (hmeas : ∀ X ∈ 𝒞, MeasurableSet X) (hvc : HasVCDimLe 𝒞 V) (hp : ∀ X ∈ 𝒞, t ≤ P.real X)
    (hM : (3000 + 1200 * |Real.log t|) / t * V ≤ M) :
    (Measure.pi fun _ : Fin M ↦ P).real
        {x : Fin M → α | ∃ X ∈ 𝒞,
          ((let _ := Classical.propDecidable
            Finset.univ.filter fun j : Fin M ↦ x j ∈ X).card : ℝ) < (t / 2) * M} ≤
      1 / 100 := by
  have hV_ge1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
  have hM_sharp : (320 + 32 * |Real.log t|) / t * V ≤ M := by
    have hle : (320 + 32 * |Real.log t|) / t * V ≤ (3000 + 1200 * |Real.log t|) / t * V := by
      gcongr <;> norm_num
    exact hle.trans hM
  have hMt : 1250 ≤ (M : ℝ) * t := by
    have hmul := mul_le_mul_of_nonneg_left hM ht0.le
    have h3000 : 3000 ≤ t * ((3000 + 1200 * |Real.log t|) / t * V) := by
      have heq : t * ((3000 + 1200 * |Real.log t|) / t * V) =
          (3000 + 1200 * |Real.log t|) * V := by field_simp [ht0.ne']
      rw [heq]; nlinarith [abs_nonneg (Real.log t)]
    linarith
  exact hvc.measureReal_exists_count_lt_half_le_of_chebyshev P hV ht0 ht14 hMt hcount hmeas hp
    hM_sharp

/-- **Relative VC lower-tail uniform deviation bound (`V ≥ 36` scaled threshold)**: when `36 ≤ V`,
`0 < t ≤ 1 / 4`, and `(2999 + 1200 * |Real.log t|) / t * (V / 36) ≤ M`, the uniform relative
lower-tail probability is at most `1 / 100`. -/
theorem HasVCDimLe.measureReal_exists_count_lt_half_le_of_thirtySix_le {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {V M : ℕ} (hV36 : 36 ≤ V)
    {t : ℝ} (ht0 : 0 < t) (ht14 : t ≤ 1 / 4) {𝒞 : Set (Set α)} (hcount : 𝒞.Countable)
    (hmeas : ∀ X ∈ 𝒞, MeasurableSet X) (hvc : HasVCDimLe 𝒞 V) (hp : ∀ X ∈ 𝒞, t ≤ P.real X)
    (hM : (2999 + 1200 * |Real.log t|) / t * ((V : ℝ) / 36) ≤ M) :
    (Measure.pi fun _ : Fin M ↦ P).real
        {x : Fin M → α | ∃ X ∈ 𝒞,
          ((let _ := Classical.propDecidable
            Finset.univ.filter fun j : Fin M ↦ x j ∈ X).card : ℝ) < (t / 2) * M} ≤
      1 / 100 := by
  have hV : 1 ≤ V := le_trans (by omega) hV36
  have hV36R : (1 : ℝ) ≤ (V : ℝ) / 36 := by
    have : (36 : ℝ) ≤ V := by exact_mod_cast hV36
    linarith
  have hMt : 1250 ≤ (M : ℝ) * t := by
    have hmul := mul_le_mul_of_nonneg_left hM ht0.le
    have h2999 : 2999 ≤ t * ((2999 + 1200 * |Real.log t|) / t * ((V : ℝ) / 36)) := by
      have heq : t * ((2999 + 1200 * |Real.log t|) / t * ((V : ℝ) / 36)) =
          (2999 + 1200 * |Real.log t|) * ((V : ℝ) / 36) := by field_simp [ht0.ne']
      rw [heq]; nlinarith [abs_nonneg (Real.log t)]
    linarith
  have hVM : V ≤ 2 * M := by
    have h1 : (V : ℝ) ≤ M := by
      have ht_inv : (4 : ℝ) ≤ 1 / t := (le_div_iff₀ ht0).mpr (by linarith)
      have hcoef : (1 : ℝ) ≤ (2999 + 1200 * |Real.log t|) / t / 36 := by
        have h2999 : (2999 : ℝ) ≤ 2999 + 1200 * |Real.log t| := by
          linarith [abs_nonneg (Real.log t)]
        rw [div_div, le_div_iff₀ (by positivity)]; nlinarith
      have hmul := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg V)
      have heq : ((2999 + 1200 * |Real.log t|) / t / 36) * (V : ℝ) =
          (2999 + 1200 * |Real.log t|) / t * ((V : ℝ) / 36) := by ring
      linarith
    have hVM_nat : V ≤ M := by exact_mod_cast h1
    omega
  have hmain := hvc.measureReal_exists_count_lt_half_le_exp_bound P hV hVM ht0 hMt hcount hmeas hp
  exact hmain.trans (two_mul_exp_vc_bound_le_of_thirtySix_le hV36 ht0 ht14 hM)

/-- **Relative VC lower-tail uniform deviation bound (floor sample-size `N ≥ V / 36` form)**: for
`1 ≤ N`, `V ≤ 36 * N`, `0 < t ≤ 1 / 4`, and `M = Nat.floor ((3000 + 1200 * |Real.log t|) / t * N)`
(or any larger `M`), the relative VC lower-tail probability is at most `1 / 100`. -/
theorem HasVCDimLe.measureReal_exists_count_lt_half_le_floor {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {V N M : ℕ} (hN : 1 ≤ N) (hVN : V ≤ 36 * N)
    {t : ℝ} (ht0 : 0 < t) (ht14 : t ≤ 1 / 4) {𝒞 : Set (Set α)} (hcount : 𝒞.Countable)
    (hmeas : ∀ X ∈ 𝒞, MeasurableSet X) (hvc : HasVCDimLe 𝒞 V) (hp : ∀ X ∈ 𝒞, t ≤ P.real X)
    (hM : Nat.floor ((3000 + 1200 * |Real.log t|) / t * N) ≤ M) :
    (Measure.pi fun _ : Fin M ↦ P).real
        {x : Fin M → α | ∃ X ∈ 𝒞,
          ((let _ := Classical.propDecidable
            Finset.univ.filter fun j : Fin M ↦ x j ∈ X).card : ℝ) < (t / 2) * M} ≤
      1 / 100 := by
  have hN_pos : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h36N : 36 ≤ 36 * N := by omega
  have hvc' : HasVCDimLe 𝒞 (36 * N) := hvc.mono_dim hVN
  have hfloor : (2999 + 1200 * |Real.log t|) / t * (((36 * N : ℕ) : ℝ) / 36) ≤ M := by
    have hdiv36 : (((36 * N : ℕ) : ℝ) / 36) = (N : ℝ) := by push_cast; ring
    rw [hdiv36]
    have hsub1 : (3000 + 1200 * |Real.log t|) / t * N - 1 <
        (Nat.floor ((3000 + 1200 * |Real.log t|) / t * N) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hgap : (1 : ℝ) ≤ (1 / t) * N := by
      have : 4 ≤ 1 / t := (le_div_iff₀ ht0).mpr (by linarith)
      nlinarith
    have hdiff : (2999 + 1200 * |Real.log t|) / t * N ≤
        (3000 + 1200 * |Real.log t|) / t * N - 1 := by
      have hid : (3000 + 1200 * |Real.log t|) / t * N - (2999 + 1200 * |Real.log t|) / t * N =
          (1 / t) * N := by ring
      linarith
    have hM_ge : (Nat.floor ((3000 + 1200 * |Real.log t|) / t * N) : ℝ) ≤ M := by
      exact_mod_cast hM
    linarith
  exact hvc'.measureReal_exists_count_lt_half_le_of_thirtySix_le P h36N ht0 ht14 hcount hmeas hp
    hfloor

end MainTheorems

end ProbabilityTheory
