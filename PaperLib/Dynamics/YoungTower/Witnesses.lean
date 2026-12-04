module

public import PaperLib.Dynamics.YoungTower.SymbolicProduct

import PaperLib.Dynamics.BirkhoffSum.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Fourth-Moment Non-Coboundary Criterion, Base Cases, and Sharpness Witnesses

Fourth-moment non-`L¹`-coboundary criterion for column-sum observables on two-sided
symbolic-product hyperbolic Young towers, together with base cases and hypothesis-sharpness
counterexamples for correlation decay and local large deviations.

## Main declarations

- `Dynamics.not_isL1Coboundary_of_coordColumnSum`: fourth-moment non-`L¹`-coboundary criterion.
- `Dynamics.correlationDefect_singleton_gibbsMarkovTower_eq_zero`: singleton Gibbs–Markov base case.
- `Dynamics.integral_mul_iterate_fairBoolShift_eq_mul`: fair binary shift 1-step decorrelation.
- `Dynamics.not_decay_of_correlations_without_gcd_one`: sharpness of `gcd {R_j} = 1`.
- `Dynamics.not_hasLocalLDP_coboundary_fairBoolShift`: sharpness of non-coboundary in local LDP.
-/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

open PaperLib.Dynamics

namespace Dynamics

private lemma measurable_of_discrete' {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] (f : α → β) : Measurable f := fun _ _ ↦ MeasurableSet.of_discrete

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)]

/-! ### Fourth-Moment Non-`L¹`-Coboundary Criterion -/

section NonCoboundary

private lemma integral_sq_le_mul_abs_mul_cube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hZm : Measurable Z) (hZB : ∀ ω, |Z ω| ≤ B) :
    (∫ ω, (Z ω) ^ 2 ∂μ) ^ 3 ≤ (∫ ω, |Z ω| ∂μ) ^ 2 * (∫ ω, (Z ω) ^ 4 ∂μ) := by
  have hcs : ∀ {u v : Ω → ℝ}, Measurable u → Measurable v →
      (∃ C ≥ 0, ∀ ω, |u ω| ≤ C) → (∃ C ≥ 0, ∀ ω, |v ω| ≤ C) →
      (∫ ω, u ω * v ω ∂μ) ^ 2 ≤ (∫ ω, (u ω) ^ 2 ∂μ) * (∫ ω, (v ω) ^ 2 ∂μ) := by
    intro u v hum hvm ⟨Cu, hCu0, hCu⟩ ⟨Cv, _, hCv⟩
    have hsqInt : ∀ {f : Ω → ℝ} {C : ℝ}, Measurable f → (∀ ω, |f ω| ≤ C) →
        Integrable (fun ω ↦ (f ω) ^ 2) μ := fun {f C} hf hC ↦
      Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (C ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2)
    have hu2 := hsqInt hum hCu; have hv2 := hsqInt hvm hCv
    have huv : Integrable (fun ω ↦ u ω * v ω) μ :=
      Integrable.of_bound (hum.mul hvm).aestronglyMeasurable (Cu * Cv) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hCu ω) (hCv ω) (abs_nonneg _) hCu0)
    have hquad : ∀ t : ℝ, 0 ≤ (∫ ω, (u ω) ^ 2 ∂μ) * t ^ 2 +
        2 * (∫ ω, u ω * v ω ∂μ) * t + (∫ ω, (v ω) ^ 2 ∂μ) := fun t ↦ by
      have hnn : 0 ≤ ∫ ω, (t * u ω + v ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∫ ω, (t * u ω + v ω) ^ 2 ∂μ =
          (∫ ω, t ^ 2 * (u ω) ^ 2 ∂μ) + (∫ ω, 2 * t * (u ω * v ω) ∂μ) + (∫ ω, (v ω) ^ 2 ∂μ) := by
        have h12 : Integrable (fun ω ↦ t ^ 2 * (u ω) ^ 2 + 2 * t * (u ω * v ω)) μ :=
          (hu2.const_mul (t ^ 2)).add (huv.const_mul (2 * t))
        calc ∫ ω, (t * u ω + v ω) ^ 2 ∂μ
            = ∫ ω, ((t ^ 2 * (u ω) ^ 2 + 2 * t * (u ω * v ω)) + (v ω) ^ 2) ∂μ :=
              integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
          _ = (∫ ω, (t ^ 2 * (u ω) ^ 2 + 2 * t * (u ω * v ω)) ∂μ) + (∫ ω, (v ω) ^ 2 ∂μ) :=
              integral_add h12 hv2
          _ = _ := by rw [integral_add (hu2.const_mul (t ^ 2)) (huv.const_mul (2 * t))]
      rw [hexp, integral_const_mul, integral_const_mul] at hnn; linarith
    set A := ∫ ω, (u ω) ^ 2 ∂μ; set P := ∫ ω, u ω * v ω ∂μ; set C := ∫ ω, (v ω) ^ 2 ∂μ
    rcases eq_or_lt_of_le (show 0 ≤ A from integral_nonneg fun _ ↦ sq_nonneg _) with hA | hA
    · have hP0 : P = 0 := by
        by_contra hPne
        have h1 := hquad (-(C + 1) / (2 * P)); rw [← hA, zero_mul, zero_add] at h1
        have : 2 * P * (-(C + 1) / (2 * P)) + C = -1 := by field_simp; ring
        linarith
      rw [hP0, ← hA]; norm_num
    · have h1 := hquad (-P / A)
      rw [show A * (-P / A) ^ 2 + 2 * P * (-P / A) + C = (A * C - P ^ 2) / A by
        field_simp [hA.ne']; ring, div_nonneg_iff] at h1
      rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hZabs : Measurable fun ω ↦ |Z ω| := continuous_abs.measurable.comp hZm
  have hZsqrt : Measurable fun ω ↦ Real.sqrt |Z ω| := Real.continuous_sqrt.measurable.comp hZabs
  have hcs1 : (∫ ω, (Z ω) ^ 2 ∂μ) ^ 2 ≤ (∫ ω, |Z ω| ∂μ) * (∫ ω, |Z ω| ^ 3 ∂μ) := by
    have h := hcs (u := fun ω ↦ Real.sqrt |Z ω|) (v := fun ω ↦ |Z ω| * Real.sqrt |Z ω|)
      hZsqrt (hZabs.mul hZsqrt)
      ⟨Real.sqrt B, Real.sqrt_nonneg B, fun ω ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hZB ω)⟩
      ⟨B * Real.sqrt B, mul_nonneg hB0 (Real.sqrt_nonneg B), fun ω ↦ by
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
        exact mul_le_mul (hZB ω) (Real.sqrt_le_sqrt (hZB ω)) (Real.sqrt_nonneg _) hB0⟩
    rwa [show (fun ω ↦ Real.sqrt |Z ω| * (|Z ω| * Real.sqrt |Z ω|)) = fun ω ↦ (Z ω) ^ 2 from
        funext fun ω ↦ by
          rw [show Real.sqrt |Z ω| * (|Z ω| * Real.sqrt |Z ω|) =
            |Z ω| * (Real.sqrt |Z ω| * Real.sqrt |Z ω|) by ring,
            Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs],
      show (fun ω ↦ (Real.sqrt |Z ω|) ^ 2) = fun ω ↦ |Z ω| from
        funext fun ω ↦ Real.sq_sqrt (abs_nonneg _),
      show (fun ω ↦ (|Z ω| * Real.sqrt |Z ω|) ^ 2) = fun ω ↦ |Z ω| ^ 3 from
        funext fun ω ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring] at h
  have hcs2 : (∫ ω, |Z ω| ^ 3 ∂μ) ^ 2 ≤ (∫ ω, (Z ω) ^ 2 ∂μ) * (∫ ω, (Z ω) ^ 4 ∂μ) := by
    have h := hcs (u := fun ω ↦ |Z ω|) (v := fun ω ↦ (Z ω) ^ 2)
      hZabs (hZm.pow_const 2) ⟨B, hB0, fun ω ↦ by rw [abs_abs]; exact hZB ω⟩
      ⟨B ^ 2, sq_nonneg B, fun ω ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hZB ω) 2⟩
    rwa [show (fun ω ↦ |Z ω| * (Z ω) ^ 2) = fun ω ↦ |Z ω| ^ 3 from
        funext fun ω ↦ by rw [← sq_abs (Z ω)]; ring,
      show (fun ω ↦ |Z ω| ^ 2) = fun ω ↦ (Z ω) ^ 2 from funext fun ω ↦ sq_abs _,
      show (fun ω ↦ ((Z ω) ^ 2) ^ 2) = fun ω ↦ (Z ω) ^ 4 from funext fun ω ↦ by ring] at h
  rcases eq_or_lt_of_le (show 0 ≤ ∫ ω, (Z ω) ^ 2 ∂μ from integral_nonneg fun _ ↦ sq_nonneg _)
    with h0 | hpos
  · rw [← h0, zero_pow (by norm_num)]
    exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ by positivity)
  · have hcomb : (∫ ω, (Z ω) ^ 2 ∂μ) ^ 4 ≤
        (∫ ω, |Z ω| ∂μ) ^ 2 * ((∫ ω, (Z ω) ^ 2 ∂μ) * (∫ ω, (Z ω) ^ 4 ∂μ)) := by
      calc (∫ ω, (Z ω) ^ 2 ∂μ) ^ 4 = ((∫ ω, (Z ω) ^ 2 ∂μ) ^ 2) ^ 2 := by ring
        _ ≤ ((∫ ω, |Z ω| ∂μ) * (∫ ω, |Z ω| ^ 3 ∂μ)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = (∫ ω, |Z ω| ∂μ) ^ 2 * (∫ ω, |Z ω| ^ 3 ∂μ) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    nlinarith

private lemma integral_add_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₀ f₁ f₂ f₃ f₄ : Ω → ℝ} (h₀ : Integrable f₀ μ) (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ ω, (f₀ ω + f₁ ω + f₂ ω + f₃ ω + f₄ ω) ∂μ =
      (∫ ω, f₀ ω ∂μ) + (∫ ω, f₁ ω ∂μ) + (∫ ω, f₂ ω ∂μ) + (∫ ω, f₃ ω ∂μ) + (∫ ω, f₄ ω ∂μ) := by
  have h01 : Integrable (fun ω ↦ f₀ ω + f₁ ω) μ := h₀.add h₁
  have h012 : Integrable (fun ω ↦ f₀ ω + f₁ ω + f₂ ω) μ := h01.add h₂
  have h0123 : Integrable (fun ω ↦ f₀ ω + f₁ ω + f₂ ω + f₃ ω) μ := h012.add h₃
  rw [integral_add h0123 h₄, integral_add h012 h₃, integral_add h01 h₂, integral_add h₀ h₁]

private lemma iid_second_and_fourth_moment {J : Type*} [MeasurableSpace J]
    [DiscreteMeasurableSpace J] {β : Set.Ioo (0 : ℝ) 1} {w : J → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hsum : HasSum w 1) {g : J → ℝ} {B : ℝ} (hB : ∀ j, |g j| ≤ B)
    (hmean : ∫ ξ : TwoSidedSym J β, g (ξ.seq 0) ∂(twoSidedProdMeasure w) = 0) (n : ℕ) :
    let ν := twoSidedProdMeasure (β := β) w
    let S : TwoSidedSym J β → ℝ := fun ξ ↦ ∑ k ∈ Finset.range n, g (ξ.seq k)
    (∫ ξ, (S ξ) ^ 2 ∂ν = (n : ℝ) * ∫ ξ, (g (ξ.seq 0)) ^ 2 ∂ν) ∧
      (∫ ξ, (S ξ) ^ 4 ∂ν ≤ 3 * B ^ 4 * (n : ℝ) ^ 2) := by
  intro ν S
  have := isProbabilityMeasure_discreteProbMeasure hw hsum
  have := isProbabilityMeasure_twoSidedProdMeasure (β := β) hw hsum
  let Y : ℕ → TwoSidedSym J β → ℝ := fun k ξ ↦ g (ξ.seq k)
  have hYm : ∀ k : ℕ, Measurable (Y k) := fun k ↦
    (measurable_of_discrete' g).comp (TwoSidedSym.measurable_eval (k : ℤ))
  have hY_indep : iIndepFun Y ν := by
    have hind_nat : iIndepFun (fun (k : ℕ) (ξ : ℤ → J) ↦ g (ξ (k : ℤ)))
        (Measure.infinitePi (fun _ : ℤ ↦ discreteProbMeasure w)) :=
      (iIndepFun_infinitePi (P := fun _ : ℤ ↦ discreteProbMeasure w)
        (X := fun _ j ↦ g j) fun _ ↦ measurable_of_discrete' g).precomp Nat.cast_injective
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hYm,
      show ν = (Measure.infinitePi (fun _ : ℤ ↦ discreteProbMeasure w)).map TwoSidedSym.mk from rfl,
      Measure.map_map (Measurable.of_eval hYm) TwoSidedSym.measurable_mk]
    refine (hind_nat.map_fun_eq_infinitePi_map (fun k : ℕ ↦
      (measurable_of_discrete' g).comp (measurable_pi_apply (k : ℤ)))).trans ?_
    exact congrArg Measure.infinitePi (funext fun k ↦ by
      rw [Measure.map_map (hYm k) TwoSidedSym.measurable_mk]; rfl)
  have hmp_k : ∀ k : ℕ, MeasurePreserving (fun ξ : TwoSidedSym J β ↦ ξ.seq k) ν
      (discreteProbMeasure w) := fun k ↦
    ⟨TwoSidedSym.measurable_eval (k : ℤ), by
      rw [show ν = (Measure.infinitePi (fun _ : ℤ ↦ discreteProbMeasure w)).map TwoSidedSym.mk
          from rfl, Measure.map_map (TwoSidedSym.measurable_eval (k : ℤ)) TwoSidedSym.measurable_mk]
      exact Measure.infinitePi_map_eval _ (k : ℤ)⟩
  have hY_mean : ∀ k : ℕ, ∫ ξ, Y k ξ ∂ν = 0 := fun k ↦ by
    change ∫ ξ, g (ξ.seq k) ∂ν = 0
    rw [integral_comp_measurePreserving (hmp_k k) (measurable_of_discrete' g).aestronglyMeasurable,
      ← integral_comp_measurePreserving (hmp_k 0) (measurable_of_discrete' g).aestronglyMeasurable]
    simpa using hmean
  have hY_sq : ∀ k : ℕ, ∫ ξ, (Y k ξ) ^ 2 ∂ν = ∫ ξ, (g (ξ.seq 0)) ^ 2 ∂ν := fun k ↦ by
    change ∫ ξ, (g (ξ.seq k)) ^ 2 ∂ν = ∫ ξ, (g (ξ.seq 0)) ^ 2 ∂ν
    rw [integral_comp_measurePreserving (hmp_k k)
        (measurable_of_discrete' (fun j ↦ (g j) ^ 2)).aestronglyMeasurable,
      ← integral_comp_measurePreserving (hmp_k 0)
        (measurable_of_discrete' (fun j ↦ (g j) ^ 2)).aestronglyMeasurable]; rfl
  have hY_int : ∀ (k p : ℕ), Integrable (fun ξ ↦ (Y k ξ) ^ p) ν := fun k p ↦
    Integrable.of_bound ((hYm k).pow_const p).aestronglyMeasurable (B ^ p) (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB _) p)
  have hS_int : ∀ (p m : ℕ), Integrable (fun ξ ↦ (∑ k ∈ Finset.range m, Y k ξ) ^ p) ν := fun p m ↦
    Integrable.of_bound ((Finset.measurable_sum _ fun k _ ↦ hYm k).pow_const p).aestronglyMeasurable
      ((m * B) ^ p) (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun k _ ↦ hB _).trans (by simp))) p)
  have hY_indep_prev : ∀ m : ℕ, IndepFun (Y m) (fun ξ ↦ ∑ k ∈ Finset.range m, Y k ξ) ν := fun m ↦ by
    have hcomp := (hY_indep.indepFun_finset {m} (Finset.range m)
      (Finset.disjoint_singleton_left.mpr Finset.notMem_range_self) hYm).comp
      (show Measurable fun v : ({m} : Finset ℕ) → ℝ ↦ v ⟨m, Finset.mem_singleton_self m⟩ from
        measurable_pi_apply _)
      (show Measurable fun v : (Finset.range m) → ℝ ↦ ∑ k : Finset.range m, v k from
        Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)
    rwa [show ((fun v : (Finset.range m) → ℝ ↦ ∑ k : Finset.range m, v k) ∘
        fun ξ (k : Finset.range m) ↦ Y k.1 ξ) = fun ξ ↦ ∑ k ∈ Finset.range m, Y k ξ from
      funext fun ξ ↦ Finset.sum_coe_sort (Finset.range m) fun k ↦ Y k ξ] at hcomp
  have hS_mean : ∀ m : ℕ, ∫ ξ, ∑ k ∈ Finset.range m, Y k ξ ∂ν = 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [(integral_congr_ae (ae_of_all _ fun ξ ↦ Finset.sum_range_succ _ m)).trans
        (integral_add (by simpa using hS_int 1 m) (by simpa using hY_int m 1)), ih, hY_mean m,
        add_zero]
  have hrec : ∀ m : ℕ,
      (∫ ξ, (∑ k ∈ Finset.range m, Y k ξ) ^ 2 ∂ν = (m : ℝ) * ∫ ξ, (g (ξ.seq 0)) ^ 2 ∂ν) ∧
      (∫ ξ, (∑ k ∈ Finset.range m, Y k ξ) ^ 4 ∂ν ≤ 3 * B ^ 4 * (m : ℝ) ^ 2) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      set Sm : TwoSidedSym J β → ℝ := fun ξ ↦ ∑ k ∈ Finset.range m, Y k ξ
      have hSm_m : Measurable Sm := Finset.measurable_sum _ fun k _ ↦ hYm k
      have hind := hY_indep_prev m
      have hsum_pt : ∀ ξ, ∑ k ∈ Finset.range (m + 1), Y k ξ = Sm ξ + Y m ξ := fun ξ ↦
        Finset.sum_range_succ (fun k ↦ Y k ξ) m
      have hsq : ∫ ξ, (Sm ξ + Y m ξ) ^ 2 ∂ν = ((m + 1 : ℕ) : ℝ) * ∫ ξ, (g (ξ.seq 0)) ^ 2 ∂ν := by
        have h1 : Integrable (fun ξ ↦ (Sm ξ) ^ 2) ν := hS_int 2 m
        have h2 : Integrable (fun ξ ↦ 2 * (Y m ξ * Sm ξ)) ν :=
          (hind.integrable_mul (by simpa using hY_int m 1) (by simpa using hS_int 1 m)).const_mul 2
        have h12 : Integrable (fun ξ ↦ (Sm ξ) ^ 2 + 2 * (Y m ξ * Sm ξ)) ν := h1.add h2
        rw [(integral_congr_ae (ae_of_all _ fun ξ ↦ show (Sm ξ + Y m ξ) ^ 2 =
              ((Sm ξ) ^ 2 + 2 * (Y m ξ * Sm ξ)) + (Y m ξ) ^ 2 by ring)).trans
            (by rw [integral_add h12 (hY_int m 2), integral_add h1 h2]),
          integral_const_mul, hind.integral_fun_mul_eq_mul_integral (hYm m).aestronglyMeasurable
          hSm_m.aestronglyMeasurable, hY_mean m, zero_mul, mul_zero, add_zero, ih.1, hY_sq m]
        push_cast; ring
      have h4 : ∫ ξ, (Sm ξ + Y m ξ) ^ 4 ∂ν ≤ 3 * B ^ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        have hi31 : IndepFun (Y m) (fun ξ ↦ (Sm ξ) ^ 3) ν :=
          hind.comp measurable_id (measurable_id.pow_const 3)
        have hi22 : IndepFun (fun ξ ↦ (Y m ξ) ^ 2) (fun ξ ↦ (Sm ξ) ^ 2) ν :=
          hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        have hi13 : IndepFun (fun ξ ↦ (Y m ξ) ^ 3) Sm ν :=
          hind.comp (measurable_id.pow_const 3) measurable_id
        have hf0 : Integrable (fun ξ ↦ (Sm ξ) ^ 4) ν := hS_int 4 m
        have hf1 : Integrable (fun ξ ↦ 4 * (Y m ξ * (Sm ξ) ^ 3)) ν :=
          (hi31.integrable_mul (by simpa using hY_int m 1) (hS_int 3 m)).const_mul 4
        have hf2 : Integrable (fun ξ ↦ 6 * ((Y m ξ) ^ 2 * (Sm ξ) ^ 2)) ν :=
          (hi22.integrable_mul (hY_int m 2) (hS_int 2 m)).const_mul 6
        have hf3 : Integrable (fun ξ ↦ 4 * ((Y m ξ) ^ 3 * Sm ξ)) ν :=
          (hi13.integrable_mul (hY_int m 3) (by simpa using hS_int 1 m)).const_mul 4
        have hexp4 : ∫ ξ, (Sm ξ + Y m ξ) ^ 4 ∂ν =
            (∫ ξ, (Sm ξ) ^ 4 ∂ν) + 4 * (∫ ξ, Y m ξ * (Sm ξ) ^ 3 ∂ν) +
              6 * (∫ ξ, (Y m ξ) ^ 2 * (Sm ξ) ^ 2 ∂ν) + 4 * (∫ ξ, (Y m ξ) ^ 3 * Sm ξ ∂ν) +
              (∫ ξ, (Y m ξ) ^ 4 ∂ν) := by
          rw [(integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)).trans
            (integral_add_four hf0 hf1 hf2 hf3 (hY_int m 4)), integral_const_mul,
            integral_const_mul, integral_const_mul]
        have hc31 : ∫ ξ, Y m ξ * (Sm ξ) ^ 3 ∂ν = 0 := by
          rw [hi31.integral_fun_mul_eq_mul_integral (hYm m).aestronglyMeasurable
            (hSm_m.pow_const 3).aestronglyMeasurable, hY_mean m, zero_mul]
        have hc22 : ∫ ξ, (Y m ξ) ^ 2 * (Sm ξ) ^ 2 ∂ν =
            (∫ ξ, (Y m ξ) ^ 2 ∂ν) * (∫ ξ, (Sm ξ) ^ 2 ∂ν) :=
          hi22.integral_fun_mul_eq_mul_integral ((hYm m).pow_const 2).aestronglyMeasurable
            (hSm_m.pow_const 2).aestronglyMeasurable
        have hc13 : ∫ ξ, (Y m ξ) ^ 3 * Sm ξ ∂ν = 0 := by
          rw [hi13.integral_fun_mul_eq_mul_integral ((hYm m).pow_const 3).aestronglyMeasurable
            hSm_m.aestronglyMeasurable, hS_mean m, mul_zero]
        have hY2_le : ∫ ξ, (Y m ξ) ^ 2 ∂ν ≤ B ^ 2 :=
          (integral_mono (hY_int m 2) (integrable_const _) fun ξ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2).trans_eq (by simp)
        have hY4_le : ∫ ξ, (Y m ξ) ^ 4 ∂ν ≤ B ^ 4 :=
          (integral_mono (hY_int m 4) (integrable_const _) fun ξ ↦ by
            rw [show (Y m ξ) ^ 4 = |Y m ξ| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
            exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 4).trans_eq (by simp)
        have hcross22_le : (∫ ξ, (Y m ξ) ^ 2 ∂ν) * (∫ ξ, (Sm ξ) ^ 2 ∂ν) ≤ (m : ℝ) * B ^ 4 := by
          have hSm2 : ∫ ξ, (Sm ξ) ^ 2 ∂ν ≤ (m : ℝ) * B ^ 2 := by
            rw [ih.1, ← hY_sq m]; exact mul_le_mul_of_nonneg_left hY2_le (Nat.cast_nonneg m)
          have hprod := mul_le_mul hY2_le hSm2 (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg B)
          exact hprod.trans_eq (by ring)
        rw [hexp4, hc31, hc22, hc13]; have hB4_nn : 0 ≤ B ^ 4 := by positivity
        push_cast; nlinarith [ih.2, hcross22_le, hY4_le, hB4_nn]
      exact ⟨by simpa only [hsum_pt] using hsq, by simpa only [hsum_pt] using h4⟩
  exact hrec n

/-- **Fourth-moment non-`L¹`-coboundary criterion** on the two-sided countable symbolic-product
Young tower: if the column sum `Φ ξ = ∑_{ℓ < R ξ} φ (ξ, ℓ)` depends only on `ξ.seq 0`, is
uniformly bounded, has mean `0`, and has strictly positive variance, then `φ` is not an a.e.
`L¹`-coboundary for the tower map. -/
public theorem not_isL1Coboundary_of_coordColumnSum {J : Type*}
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    {β : Set.Ioo (0 : ℝ) 1} {w : J → ℝ} (hw : ∀ j, 0 < w j) (hsum : HasSum w 1)
    {Rj : J → ℕ} (hR : ∀ j, 1 ≤ Rj j) (hRsum : Summable fun j : J ↦ w j * (Rj j : ℝ))
    {φ : YoungTower (symbolicRoof (β := β) Rj) → ℝ}
    {g : J → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ j, |g j| ≤ B)
    (hcol : ∀ ξ : TwoSidedSym J β,
      (∑ ℓ : Fin (Rj (ξ.seq 0)), φ ⟨ξ, ℓ.1, ℓ.2⟩) = g (ξ.seq 0))
    (hmean : ∫ ξ : TwoSidedSym J β, g (ξ.seq 0) ∂(twoSidedProdMeasure w) = 0)
    (hvar : 0 < ∫ ξ : TwoSidedSym J β, (g (ξ.seq 0)) ^ 2 ∂(twoSidedProdMeasure w)) :
    let R := symbolicRoof (β := β) Rj
    let F := YoungTower.map (R := R) TwoSidedSym.shift (fun ξ ↦ hR (ξ.seq 0))
    let μ := YoungTower.measure (twoSidedProdMeasure (β := β) w) R
    ¬ ∃ ψ : YoungTower R → ℝ, Integrable ψ μ ∧ φ =ᵐ[μ] fun p ↦ ψ (F p) - ψ p := by
  intro R F μ ⟨ψ, hψ_int, hcob⟩
  have := isProbabilityMeasure_twoSidedProdMeasure (β := β) (fun j ↦ (hw j).le) hsum
  let ν := twoSidedProdMeasure (β := β) w
  have hRm := measurable_twoSidedRoof (β := β) Rj
  have hIntR := integrable_twoSidedRoof (β := β) (fun j ↦ (hw j).le) hsum hRsum
  have hRpos : 0 < ∫⁻ ξ, (R ξ : ℝ≥0∞) ∂ν :=
    zero_lt_one.trans_le ((by simp : (1 : ℝ≥0∞) = ∫⁻ _ξ, (1 : ℝ≥0∞) ∂ν).trans_le
      (lintegral_mono fun ξ ↦ by exact_mod_cast hR (ξ.seq 0)))
  have hRtop : ∫⁻ ξ, (R ξ : ℝ≥0∞) ∂ν ≠ ⊤ := by
    have heq := ofReal_integral_eq_lintegral_ofReal hIntR
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    simp only [ENNReal.ofReal_natCast] at heq; rw [← heq]; exact ENNReal.ofReal_ne_top
  let ι₀ : TwoSidedSym J β → YoungTower R := YoungTower.baseIncl (fun ξ ↦ hR (ξ.seq 0))
  let g₀ : TwoSidedSym J β → ℝ := fun ξ ↦ ψ (ι₀ ξ)
  have hbase_le : ν.map ι₀ ≤ (∫⁻ ξ, (R ξ : ℝ≥0∞) ∂ν) • μ := Measure.le_iff.mpr fun S hS ↦ by
    rw [Measure.map_apply
        (YoungTower.measurable_baseIncl (fun (ξ : TwoSidedSym J β) ↦ hR (ξ.seq 0))) hS,
      smul_apply, smul_eq_mul,
      show μ S = (∫⁻ ξ, (R ξ : ℝ≥0∞) ∂ν)⁻¹ * YoungTower.rawMeasure ν R S from by
        simp [μ, ν, YoungTower.measure_def], ← mul_assoc,
      ENNReal.mul_inv_cancel hRpos.ne' hRtop, one_mul, YoungTower.rawMeasure_apply hRm hS,
      show ν (ι₀ ⁻¹' S) = ν { ξ : TwoSidedSym J β | ∃ h : 0 < R ξ,
          (⟨ξ, 0, h⟩ : YoungTower R) ∈ S } from
        congrArg ν (Set.ext fun ξ ↦ ⟨fun h ↦ ⟨hR (ξ.seq 0), h⟩, fun ⟨_, h⟩ ↦ h⟩)]
    exact le_tsum (fun k : ℕ ↦ ν { ξ : TwoSidedSym J β | ∃ h : k < R ξ,
      (⟨ξ, k, h⟩ : YoungTower R) ∈ S }) 0
  have hg₀_int : Integrable g₀ ν := by
    have h1 : Integrable ψ (ν.map ι₀) := (hψ_int.smul_measure hRtop).mono_measure hbase_le
    exact (integrable_map_measure h1.1 (YoungTower.measurable_baseIncl _).aemeasurable).mp h1
  have hcob_ae_base : ∀ᵐ ξ ∂ν, ∀ (ℓ : ℕ) (hℓ : ℓ < R ξ),
      φ ⟨ξ, ℓ, hℓ⟩ = ψ (F ⟨ξ, ℓ, hℓ⟩) - ψ ⟨ξ, ℓ, hℓ⟩ := by
    let N : Set (YoungTower R) := toMeasurable μ { p | φ p ≠ ψ (F p) - ψ p }
    have hraw0 : YoungTower.rawMeasure ν R N = 0 := by
      have hsm : (∫⁻ ξ, (R ξ : ℝ≥0∞) ∂ν)⁻¹ * YoungTower.rawMeasure ν R N = 0 := by
        have hμN : μ N = 0 := by rw [measure_toMeasurable, ← ae_iff]; exact hcob
        simpa [μ, YoungTower.measure_def] using hμN
      rcases mul_eq_zero.mp hsm with hinv | hraw
      · exact absurd (ENNReal.inv_eq_zero.mp hinv) hRtop
      · exact hraw
    rw [YoungTower.rawMeasure_apply hRm (measurableSet_toMeasurable μ _), tsum_eq_zero_iff] at hraw0
    have hall : ∀ᵐ ξ ∂ν, ∀ ℓ : ℕ, ¬ ∃ hℓ : ℓ < R ξ, (⟨ξ, ℓ, hℓ⟩ : YoungTower R) ∈ N :=
      ae_all_iff.mpr fun ℓ ↦ by rw [ae_iff]; simpa only [Classical.not_not] using hraw0 ℓ
    filter_upwards [hall] with ξ hξ ℓ hℓ
    by_contra hne; exact hξ ℓ ⟨hℓ, subset_toMeasurable μ _ hne⟩
  have hbase_cob : ∀ᵐ ξ ∂ν, g₀ (TwoSidedSym.shift ξ) - g₀ ξ = g (ξ.seq 0) := by
    filter_upwards [hcob_ae_base] with ξ hξ; rw [← hcol ξ]
    have htele : ∀ m (hm : m ≤ R ξ),
        (∑ ℓ : Fin m, φ ⟨ξ, ℓ.1, lt_of_lt_of_le ℓ.2 hm⟩) = ψ (F^[m] (ι₀ ξ)) - ψ (ι₀ ξ) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hstep : ∑ ℓ : Fin (m + 1), φ ⟨ξ, ℓ.1, lt_of_lt_of_le ℓ.2 hm⟩ =
            (∑ i : Fin m, φ ⟨ξ, i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩) +
              φ ⟨ξ, m, hm⟩ := Fin.sum_univ_castSucc _
        have hiter_m : F^[m] (ι₀ ξ) = ⟨ξ, m, hm⟩ :=
          YoungTower.map_iterate_of_lt TwoSidedSym.shift (fun η ↦ hR (η.seq 0)) hm
        rw [hstep, ih (Nat.le_of_succ_le hm), hξ m hm, ← hiter_m,
          ← Function.iterate_succ_apply' F m (ι₀ ξ)]; ring
    have hfull := htele (R ξ) le_rfl
    rw [show F^[R ξ] (ι₀ ξ) = ι₀ (TwoSidedSym.shift ξ) from
      YoungTower.map_iterate_return TwoSidedSym.shift (fun η ↦ hR (η.seq 0)) ξ] at hfull
    exact hfull.symm
  have hmp_sh := measurePreserving_twoSidedShift (β := β) (fun j ↦ (hw j).le) hsum
  have hL1_bound : ∀ n : ℕ,
      ∫ ξ, |∑ k ∈ Finset.range n, g (ξ.seq k)| ∂ν ≤ 2 * ∫ ξ, |g₀ ξ| ∂ν := fun n ↦ by
    have hall : ∀ᵐ ξ ∂ν, ∀ k : ℕ,
        g₀ (TwoSidedSym.shift^[k + 1] ξ) - g₀ (TwoSidedSym.shift^[k] ξ) = g (ξ.seq k) :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [(hmp_sh.iterate k).quasiMeasurePreserving.ae hbase_cob] with ξ hξ
        simpa [Function.iterate_succ_apply', TwoSidedSym.shift_iterate_seq] using hξ
    have hsum_ae : (fun ξ : TwoSidedSym J β ↦ |∑ k ∈ Finset.range n, g (ξ.seq k)|) =ᵐ[ν]
        fun ξ ↦ |g₀ (TwoSidedSym.shift^[n] ξ) - g₀ ξ| := by
      filter_upwards [hall] with ξ hξ; congr 1
      have htele : ∀ m : ℕ, ∑ k ∈ Finset.range m, g (ξ.seq k) =
          g₀ (TwoSidedSym.shift^[m] ξ) - g₀ ξ := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih, ← hξ m]; ring
      exact htele n
    have hcomp_int : Integrable (fun ξ ↦ |g₀ (TwoSidedSym.shift^[n] ξ)|) ν :=
      (hmp_sh.iterate n).integrable_comp_of_integrable hg₀_int.abs
    calc ∫ ξ, |∑ k ∈ Finset.range n, g (ξ.seq k)| ∂ν
        = ∫ ξ, |g₀ (TwoSidedSym.shift^[n] ξ) - g₀ ξ| ∂ν := integral_congr_ae hsum_ae
      _ ≤ ∫ ξ, (|g₀ (TwoSidedSym.shift^[n] ξ)| + |g₀ ξ|) ∂ν :=
          integral_mono (((hmp_sh.iterate n).integrable_comp_of_integrable hg₀_int).sub hg₀_int).abs
            (hcomp_int.add hg₀_int.abs) fun ξ ↦ abs_sub _ _
      _ = 2 * ∫ ξ, |g₀ ξ| ∂ν := by
          rw [integral_add hcomp_int hg₀_int.abs,
            integral_comp_measurePreserving (hmp_sh.iterate n) hg₀_int.abs.aestronglyMeasurable]
          ring
  set σ2 : ℝ := ∫ ξ, (g (ξ.seq 0)) ^ 2 ∂ν; set C₀ : ℝ := ∫ ξ, |g₀ ξ| ∂ν
  have hbound : ∀ n : ℕ, (n : ℝ) ^ 3 * σ2 ^ 3 ≤ (2 * C₀) ^ 2 * (3 * B ^ 4 * (n : ℝ) ^ 2) :=
      fun n ↦ by
    obtain ⟨h2, h4⟩ := iid_second_and_fourth_moment (β := β) (fun j ↦ (hw j).le) hsum hB hmean n
    let S : TwoSidedSym J β → ℝ := fun ξ ↦ ∑ k ∈ Finset.range n, g (ξ.seq k)
    have hcs : (∫ ξ, (S ξ) ^ 2 ∂ν) ^ 3 ≤ (∫ ξ, |S ξ| ∂ν) ^ 2 * (∫ ξ, (S ξ) ^ 4 ∂ν) :=
      integral_sq_le_mul_abs_mul_cube (mul_nonneg (Nat.cast_nonneg n) hB0)
        (Finset.measurable_sum _ fun k _ ↦
          (measurable_of_discrete' g).comp (TwoSidedSym.measurable_eval (k : ℤ)))
        fun ξ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun k _ ↦ hB _).trans (by simp))
    have h1sq : (∫ ξ, |S ξ| ∂ν) ^ 2 ≤ (2 * C₀) ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) (hL1_bound n) 2
    have h2' : ∫ ξ, (S ξ) ^ 2 ∂ν = (n : ℝ) * σ2 := h2
    have h4' : ∫ ξ, (S ξ) ^ 4 ∂ν ≤ 3 * B ^ 4 * (n : ℝ) ^ 2 := h4
    calc (n : ℝ) ^ 3 * σ2 ^ 3 = ((n : ℝ) * σ2) ^ 3 := by ring
      _ = (∫ ξ, (S ξ) ^ 2 ∂ν) ^ 3 := by rw [h2']
      _ ≤ (∫ ξ, |S ξ| ∂ν) ^ 2 * (∫ ξ, (S ξ) ^ 4 ∂ν) := hcs
      _ ≤ (2 * C₀) ^ 2 * (3 * B ^ 4 * (n : ℝ) ^ 2) :=
          mul_le_mul h1sq h4' (integral_nonneg fun _ ↦ by positivity) (sq_nonneg _)
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * C₀) ^ 2 * (3 * B ^ 4) / σ2 ^ 3)
  have hσ3 : 0 < σ2 ^ 3 := pow_pos hvar 3
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hlt : (2 * C₀) ^ 2 * (3 * B ^ 4) < (n : ℝ) * σ2 ^ 3 := (div_lt_iff₀ hσ3).mp hn
  have hcontr := hbound n; have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  nlinarith

end NonCoboundary

/-! ### Base Cases and Hypothesis-Sharpness Counterexamples -/

section BaseAndSharpness

private lemma hasSum_fairBool : HasSum (fun _ : Bool ↦ (1 / 2 : ℝ)) 1 := by
  have h := hasSum_fintype (fun _ : Bool ↦ (1 / 2 : ℝ))
  rwa [show ∑ _ : Bool, (1 / 2 : ℝ) = 1 by norm_num] at h

/-- On the singleton full-branch Gibbs–Markov tower (`J = Unit`, `Rbar ≡ 1`), the correlation
defect vanishes identically for every pair of observables and every time `j`. -/
public theorem correlationDefect_singleton_gibbsMarkovTower_eq_zero
    (β : Set.Ioo (0 : ℝ) 1) (φ ψ : YoungTower (fun _ : OneSidedSym Unit β ↦ (1 : ℕ)) → ℝ)
    (j : ℕ) :
    let w : Unit → ℝ := fun _ ↦ 1
    let νbar : Measure (OneSidedSym Unit β) := oneSidedProdMeasure (β := β) w
    let Rbar : OneSidedSym Unit β → ℕ := fun _ ↦ 1
    let Fbar := YoungTower.map (R := Rbar) OneSidedSym.shift (fun _ ↦ le_rfl)
    let μ := YoungTower.measure νbar Rbar
    |∫ p, φ p * ψ (Fbar^[j] p) ∂μ - (∫ p, φ p ∂μ) * (∫ p, ψ p ∂μ)| = 0 := by
  intro w νbar Rbar Fbar μ
  have := isProbabilityMeasure_oneSidedProdMeasure (β := β) (fun (_ : Unit) ↦ zero_le_one)
    (by simp)
  have := YoungTower.isProbabilityMeasure_measure (μX := νbar) (R := Rbar) measurable_const
    (fun _ ↦ le_rfl) (by simp [Rbar])
  have : Subsingleton (YoungTower Rbar) := ⟨fun p q ↦
    YoungTower.ext (OneSidedSym.ext (funext fun _ ↦ Subsingleton.elim _ _))
      (by have hp := p.level_lt; have hq := q.level_lt; change p.level < 1 at hp
          change q.level < 1 at hq; omega)⟩
  let p₀ : YoungTower Rbar := YoungTower.baseIncl (fun _ ↦ le_rfl) ⟨fun _ ↦ ()⟩
  have hconst : ∀ f : YoungTower Rbar → ℝ, ∫ p, f p ∂μ = f p₀ := fun f ↦ by
    rw [show f = fun _ ↦ f p₀ from funext fun p ↦ congrArg f (Subsingleton.elim p p₀)]; simp
  rw [hconst (fun p ↦ φ p * ψ (Fbar^[j] p)), hconst φ, hconst ψ,
    Subsingleton.elim (Fbar^[j] p₀) p₀, sub_self, abs_zero]

/-- On the fair binary Bernoulli shift (`J = Bool`, `w ≡ 1/2`), every time-0 coordinate
observable `φ ω = a (ω.seq 0)` enjoys exact one-step decorrelation against every measurable
observable `ψ` for all `j ≥ 1`. -/
public theorem integral_mul_iterate_fairBoolShift_eq_mul
    (β : Set.Ioo (0 : ℝ) 1) (a : Bool → ℝ) {ψ : OneSidedSym Bool β → ℝ}
    (hψm : Measurable ψ) {j : ℕ} (hj : 1 ≤ j) :
    let w : Bool → ℝ := fun _ ↦ 1 / 2
    let νbar : Measure (OneSidedSym Bool β) := oneSidedProdMeasure (β := β) w
    ∫ ω, a (ω.seq 0) * ψ (OneSidedSym.shift^[j] ω) ∂νbar =
      (∫ ω, a (ω.seq 0) ∂νbar) * (∫ ω, ψ ω ∂νbar) := by
  intro w νbar
  have hw : ∀ b : Bool, 0 < w b := fun _ ↦ by norm_num [w]
  have := isProbabilityMeasure_discreteProbMeasure (fun b ↦ (hw b).le) hasSum_fairBool
  have := isProbabilityMeasure_oneSidedProdMeasure (β := β) (fun b ↦ (hw b).le) hasSum_fairBool
  have hgm := isFullBranchGibbsMarkov_oneSidedSym β hw hasSum_fairBool
  have hma : Measurable fun ω : OneSidedSym Bool β ↦ a (ω.seq 0) :=
    (measurable_of_discrete' a).comp (OneSidedSym.measurable_eval 0)
  have hmψj : Measurable fun ω : OneSidedSym Bool β ↦ ψ (OneSidedSym.shift^[j] ω) :=
    hψm.comp (OneSidedSym.measurable_shift.iterate j)
  have hind : IndepFun (fun ω : OneSidedSym Bool β ↦ a (ω.seq 0))
      (fun ω : OneSidedSym Bool β ↦ ψ (OneSidedSym.shift^[j] ω)) νbar := by
    let μ := Measure.infinitePi (fun _ : ℕ ↦ discreteProbMeasure w)
    have hdisj : Disjoint ({0} : Set ℕ) { k : ℕ | j ≤ k } :=
      Set.disjoint_left.mpr fun k hk1 hk2 ↦ by simp at hk1 hk2; omega
    have hind_fun : IndepFun (fun ω : ℕ → Bool ↦ a (ω 0))
        (fun ω : ℕ → Bool ↦ ψ ⟨fun k ↦ ω (k + j)⟩) μ :=
      ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ discreteProbMeasure w) (X := fun _ x ↦ x)
          fun _ ↦ measurable_id).indepFun_set ({0} : Set ℕ) { k : ℕ | j ≤ k } hdisj fun _ ↦
        measurable_pi_apply _).comp
        (φ := fun g : ({0} : Set ℕ) → Bool ↦ a (g ⟨0, rfl⟩))
        (ψ := fun g : ({ k : ℕ | j ≤ k } : Set ℕ) → Bool ↦
          ψ ⟨fun k ↦ g ⟨k + j, Nat.le_add_left j k⟩⟩)
        ((measurable_of_discrete' a).comp (measurable_pi_apply _))
        (hψm.comp (OneSidedSym.measurable_mk.comp
          (Measurable.of_eval fun k ↦ measurable_pi_apply _)))
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
    rw [show νbar = μ.map OneSidedSym.mk from rfl,
      Measure.map_apply OneSidedSym.measurable_mk ((hma hs).inter (hmψj ht)),
      Measure.map_apply OneSidedSym.measurable_mk (hma hs),
      Measure.map_apply OneSidedSym.measurable_mk (hmψj ht)]
    have hsh_eq : ∀ ω : ℕ → Bool,
        OneSidedSym.shift^[j] (⟨ω⟩ : OneSidedSym Bool β) = ⟨fun k ↦ ω (k + j)⟩ := fun ω ↦
      OneSidedSym.ext (funext fun k ↦ OneSidedSym.shift_iterate_seq ⟨ω⟩ j k)
    rw [Set.preimage_inter, show OneSidedSym.mk (J := Bool) (β := β) ⁻¹'
        ((fun ω ↦ ψ (OneSidedSym.shift^[j] ω)) ⁻¹' t) =
        (fun ω : ℕ → Bool ↦ ψ ⟨fun k ↦ ω (k + j)⟩) ⁻¹' t from
      Set.ext fun ω ↦ by simp only [Set.mem_preimage, hsh_eq]]
    exact hind_fun.measure_inter_preimage_eq_mul s t hs ht
  rw [hind.integral_fun_mul_eq_mul_integral hma.aestronglyMeasurable hmψj.aestronglyMeasurable,
    integral_comp_measurePreserving (hgm.measurePreserving_inv.iterate j) hψm.aestronglyMeasurable]

/-- **Sharpness of arithmetic mixing (`gcd {R_j} = 1`)**: on the fair binary Bernoulli shift with
constant roof `Rbar ≡ 2` (satisfying every hypothesis of Gibbs–Markov tower exponential correlation
decay except `gcd {2} = 1`), the bounded symbolic-Lipschitz mean-zero observable
`φ(y, ℓ) = (-1)^ℓ` satisfies `|∫ φ * (φ ∘ Fbar^[j]) - (∫ φ) * (∫ φ)| = 1` for every `j : ℕ`,
refuting correlation decay. -/
public theorem not_decay_of_correlations_without_gcd_one (β : Set.Ioo (0 : ℝ) 1) :
    let w : Bool → ℝ := fun _ ↦ 1 / 2
    let νbar : Measure (OneSidedSym Bool β) := oneSidedProdMeasure (β := β) w
    let Rbar : OneSidedSym Bool β → ℕ := fun _ ↦ 2
    let hR : ∀ y, 1 ≤ Rbar y := fun _ ↦ by norm_num [Rbar]
    let Fbar := YoungTower.map (R := Rbar) OneSidedSym.shift hR
    let μ := YoungTower.measure νbar Rbar
    IsFullBranchGibbsMarkov (OneSidedSym.shift (J := Bool) (β := β)) νbar νbar
        (OneSidedSym.cyl (J := Bool) (β := β)) β.1 ∧
      (∀ j : ℕ, μ.real { p | j < Rbar p.baseProj } ≤ 4 * (1 / 2 : ℝ) ^ j) ∧
      ∃ φ : YoungTower Rbar → ℝ,
        IsTowerBounded φ ∧ IsTowerSymbolicLip φ ∧ Measurable φ ∧ (∫ p, φ p ∂μ = 0) ∧
        (∀ j : ℕ, |∫ p, φ p * φ (Fbar^[j] p) ∂μ - (∫ p, φ p ∂μ) * (∫ p, φ p ∂μ)| = 1) ∧
        ¬ ∃ C₃ > 0, ∃ β₃ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ j : ℕ, |∫ p, φ p * φ (Fbar^[j] p) ∂μ - (∫ p, φ p ∂μ) * (∫ p, φ p ∂μ)| ≤
            C₃ * towerSymbolicNorm φ * towerSupNorm φ * β₃ ^ j := by
  intro w νbar Rbar hR Fbar μ
  have hw : ∀ b : Bool, 0 < w b := fun _ ↦ by norm_num [w]
  have := isProbabilityMeasure_oneSidedProdMeasure (β := β) (fun b ↦ (hw b).le) hasSum_fairBool
  have hgm := isFullBranchGibbsMarkov_oneSidedSym β hw hasSum_fairBool
  have := YoungTower.isProbabilityMeasure_measure (μX := νbar) (R := Rbar) measurable_const hR
    (by simp [Rbar])
  have htail : ∀ j : ℕ, μ.real { p | j < Rbar p.baseProj } ≤ 4 * (1 / 2 : ℝ) ^ j := fun j ↦ by
    by_cases hj : j < 2
    · exact ((by rw [measureReal_def]; exact (ENNReal.toReal_mono ENNReal.one_ne_top
        prob_le_one).trans_eq ENNReal.toReal_one : μ.real _ ≤ 1).trans
        (by interval_cases j <;> norm_num))
    · rw [show { p : YoungTower Rbar | j < Rbar p.baseProj } = ∅ from Set.ext fun p ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Rbar]; omega,
        measureReal_empty]; positivity
  let φ : YoungTower Rbar → ℝ := fun p ↦ (-1 : ℝ) ^ p.level
  have hφ_meas : Measurable φ := measurable_from_top.comp YoungTower.measurable_level
  have hφ_step : ∀ p : YoungTower Rbar, φ (Fbar p) = -φ p := fun p ↦ by
    have hlt := p.level_lt; change p.level < 2 at hlt
    rcases (by omega : p.level = 0 ∨ p.level = 1) with h0 | h1
    · have hlt1 : p.level + 1 < Rbar p.baseProj := by simp [Rbar, h0]
      rw [show Fbar p = ⟨p.baseProj, p.level + 1, hlt1⟩ from
        YoungTower.map_of_lt OneSidedSym.shift hR hlt1]; simp [φ, h0]
    · have hnot : ¬ p.level + 1 < Rbar p.baseProj := by simp [Rbar, h1]
      rw [show Fbar p = YoungTower.baseIncl hR (OneSidedSym.shift p.baseProj) from
        YoungTower.map_of_not_lt OneSidedSym.shift hR hnot]; simp [φ, h1]
  have hφ_iter : ∀ (j : ℕ) (p : YoungTower Rbar), φ (Fbar^[j] p) = (-1 : ℝ) ^ j * φ p := fun j ↦ by
    induction j with
    | zero => intro p; simp
    | succ j ih => intro p; rw [Function.iterate_succ_apply', hφ_step, ih p, pow_succ']; ring
  have hφ_int : ∫ p, φ p ∂μ = 0 := by
    have hmpF := YoungTower.measurePreserving_map hgm.measurePreserving_inv measurable_const hR
    have heq := integral_comp_measurePreserving hmpF hφ_meas.aestronglyMeasurable
    have hneg : ∫ p, φ (Fbar p) ∂μ = -(∫ p, φ p ∂μ) := by simp_rw [hφ_step]; exact integral_neg φ
    linarith
  have hcorr : ∀ j : ℕ, |∫ p, φ p * φ (Fbar^[j] p) ∂μ - (∫ p, φ p ∂μ) * (∫ p, φ p ∂μ)| = 1 := by
    intro j; rw [hφ_int, mul_zero, sub_zero]
    have hprod : (fun p : YoungTower Rbar ↦ φ p * φ (Fbar^[j] p)) = fun _ ↦ (-1 : ℝ) ^ j := by
      ext p; rw [hφ_iter j p]; simp only [φ]
      calc (-1 : ℝ) ^ p.level * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ p.level)
          = (-1 : ℝ) ^ j * ((-1 : ℝ) ^ p.level * (-1 : ℝ) ^ p.level) := by ring
        _ = (-1 : ℝ) ^ j * (((-1 : ℝ) * (-1 : ℝ)) ^ p.level) := by rw [← mul_pow]
        _ = (-1 : ℝ) ^ j := by norm_num
    rw [hprod, integral_const, smul_eq_mul, probReal_univ, one_mul, abs_pow, abs_neg, abs_one,
      one_pow]
  refine ⟨hgm, htail, φ, ⟨1, zero_le_one, fun p ↦ by simp [φ]⟩, ⟨2, by norm_num, fun p q ↦ by
    by_cases hlv : p.level = q.level
    · simp [φ, hlv, towerSymbolicDist_nonneg]
    · rw [show towerSymbolicDist Rbar p q = 1 by simp [towerSymbolicDist_def, hlv], mul_one]
      exact (abs_sub _ _).trans (by simp [φ]; norm_num)⟩, hφ_meas, hφ_int, hcorr, ?_⟩
  rintro ⟨C₃, _, β₃, hβ₃, hdec⟩
  have htend : Filter.Tendsto (fun j : ℕ ↦ C₃ * towerSymbolicNorm φ * towerSupNorm φ * β₃ ^ j)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₃.1.le hβ₃.2).const_mul _
  obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists; linarith [hdec j, hcorr j]

/-- **Sharpness of the non-coboundary hypothesis in local large deviations**: on the two-sided fair
binary Bernoulli shift (`R ≡ 1`, which satisfies every hypothesis of a bounded hyperbolic Young
tower with exponential return-time tails), the bounded Lipschitz centered coboundary
`φ(ξ) = ψ(shift ξ) - ψ(ξ)` (with `ψ(ξ) = if ξ.seq 0 then 1 else 0`) satisfies `|S_n φ| ≤ 1`
everywhere, so it admits no local large deviation principle. -/
public theorem not_hasLocalLDP_coboundary_fairBoolShift (β : Set.Ioo (0 : ℝ) 1) :
    let w : Bool → ℝ := fun _ ↦ 1 / 2
    let Rj : Bool → ℕ := fun _ ↦ 1
    let hR : ∀ b : Bool, 1 ≤ Rj b := fun _ ↦ le_rfl
    let T := SymbolicTower.towerMap (β := β) hR
    let ν := twoSidedProdMeasure (β := β) w
    let μ := (YoungTower.measure ν (symbolicRoof Rj)).map SymbolicTower.mk
    let ψ : SymbolicTower (β := β) Rj → ℝ := fun p ↦ if p.toTower.baseProj.seq 0 then 1 else 0
    let φ : SymbolicTower (β := β) Rj → ℝ := fun p ↦ ψ (T p) - ψ p
    (∃ p, φ p ≠ 0) ∧ (∀ p, |φ p| ≤ 1) ∧ (∀ p q, |φ p - φ q| ≤ (2 / β.1) * dist p q) ∧
      (∫ p, φ p ∂μ = 0) ∧ (∀ n p, |birkhoffSum T φ n p| ≤ 1) ∧
      ¬ ∃ (U : Set ℝ) (I : ℝ → ℝ), HasLocalLDP T μ φ U I := by
  intro w Rj hR T ν μ ψ φ
  have hw : ∀ b : Bool, 0 < w b := fun _ ↦ by norm_num [w]
  have := isProbabilityMeasure_twoSidedProdMeasure (β := β) (fun b ↦ (hw b).le) hasSum_fairBool
  have hRm := measurable_twoSidedRoof (β := β) Rj
  have hmp_F := YoungTower.measurePreserving_map
    (measurePreserving_twoSidedShift (β := β) (fun b ↦ (hw b).le) hasSum_fairBool) hRm
    (fun ξ ↦ hR (ξ.seq 0))
  have hmp_T : MeasurePreserving T μ μ := by
    have hTm : Measurable T :=
      SymbolicTower.measurable_mk.comp (hmp_F.measurable.comp SymbolicTower.measurable_toTower)
    refine ⟨hTm, ?_⟩
    change ((YoungTower.measure ν (symbolicRoof Rj)).map SymbolicTower.mk).map T =
      (YoungTower.measure ν (symbolicRoof Rj)).map SymbolicTower.mk
    rw [Measure.map_map hTm SymbolicTower.measurable_mk,
      show T ∘ SymbolicTower.mk = SymbolicTower.mk ∘
        YoungTower.map (R := symbolicRoof (β := β) Rj) TwoSidedSym.shift (fun ξ ↦ hR (ξ.seq 0))
        from rfl, ← Measure.map_map SymbolicTower.measurable_mk hmp_F.measurable, hmp_F.map_eq]
  have hT_bp : ∀ p : SymbolicTower (β := β) Rj,
      (T p).toTower.baseProj = TwoSidedSym.shift p.toTower.baseProj := fun p ↦ by
    have hnot : ¬ p.toTower.level + 1 < symbolicRoof Rj p.toTower.baseProj := by
      have := p.toTower.level_lt; change p.toTower.level < 1 at this
      change ¬ p.toTower.level + 1 < 1; omega
    change (YoungTower.map TwoSidedSym.shift (fun ξ ↦ hR (ξ.seq 0)) p.toTower).baseProj = _
    rw [YoungTower.map_of_not_lt (R := symbolicRoof (β := β) Rj) TwoSidedSym.shift _ hnot]; rfl
  have hψ_bdd : ∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1 := fun p ↦ by simp only [ψ]; split_ifs <;> norm_num
  have hφ_bdd : ∀ p, |φ p| ≤ 1 := fun p ↦ by
    rcases hψ_bdd (T p) with ⟨_, _⟩; rcases hψ_bdd p with ⟨_, _⟩
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hψ_int : Integrable ψ μ := by
    have := YoungTower.isProbabilityMeasure_measure (μX := ν) (R := symbolicRoof Rj) hRm
      (fun ξ ↦ hR (ξ.seq 0))
      (by simpa only [show ∀ x : TwoSidedSym Bool β, (symbolicRoof Rj x : ℝ) = 1 from
            fun _ ↦ Nat.cast_one] using integrable_const (1 : ℝ))
    have : IsProbabilityMeasure μ :=
      ⟨by rw [show μ = (YoungTower.measure ν (symbolicRoof Rj)).map SymbolicTower.mk from rfl,
        Measure.map_apply SymbolicTower.measurable_mk MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hψm : Measurable ψ :=
      (measurable_of_discrete' (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        ((TwoSidedSym.measurable_eval 0).comp
          (YoungTower.measurable_baseProj.comp SymbolicTower.measurable_toTower))
    exact Integrable.of_bound hψm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hψ_bdd p).1]; exact (hψ_bdd p).2)
  have hbirk : ∀ n p, |birkhoffSum T φ n p| ≤ 1 := fun n p ↦ by
    rw [birkhoffSum_sub_comp_apply T ψ n p]
    rcases hψ_bdd (T^[n] p) with ⟨_, _⟩; rcases hψ_bdd p with ⟨_, _⟩
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  refine ⟨⟨⟨⟨⟨fun k : ℤ ↦ k == 1⟩, 0, Nat.zero_lt_one⟩⟩, by
      simp only [φ, ψ, hT_bp, TwoSidedSym.shift_seq, zero_add]
      norm_num⟩,
    hφ_bdd, fun p q ↦ by
      by_cases hlt : dist p q < β.1 ^ 1
      · have hlv : p.toTower.level = q.toTower.level := by
          have hp := p.toTower.level_lt; have hq := q.toTower.level_lt
          change p.toTower.level < 1 at hp; change q.toTower.level < 1 at hq; omega
        have hdb : dist p.toTower.baseProj q.toTower.baseProj < β.1 ^ 1 := by
          rwa [SymbolicTower.dist_eq_if, ite_eq_left_of_eq_true _ _ (eq_true hlv)] at hlt
        have h0 : p.toTower.baseProj.seq 0 = q.toTower.baseProj.seq 0 :=
          (TwoSidedSym.seq_eq_of_dist_lt hdb 0 (by omega)).1
        have h1 : p.toTower.baseProj.seq 1 = q.toTower.baseProj.seq 1 :=
          (TwoSidedSym.seq_eq_of_dist_lt hdb 1 le_rfl).1
        rw [show φ p = φ q by simp only [φ, ψ, hT_bp, TwoSidedSym.shift_seq, zero_add, h0, h1],
          sub_self, abs_zero]
        exact mul_nonneg (div_nonneg (by norm_num) β.2.1.le) dist_nonneg
      · have hge : β.1 ≤ dist p q := by simpa [pow_one] using not_lt.mp hlt
        calc |φ p - φ q| ≤ |φ p| + |φ q| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (hφ_bdd p) (hφ_bdd q)
          _ = (2 / β.1) * β.1 := by field_simp [β.2.1.ne']; ring
          _ ≤ (2 / β.1) * dist p q :=
              mul_le_mul_of_nonneg_left hge (div_nonneg (by norm_num) β.2.1.le),
    by
      have hsub : ∫ p, (ψ (T p) - ψ p) ∂μ = (∫ p, ψ (T p) ∂μ) - (∫ p, ψ p ∂μ) :=
        integral_sub (hmp_T.integrable_comp_of_integrable hψ_int) hψ_int
      change ∫ p, (ψ (T p) - ψ p) ∂μ = 0
      rw [hsub, integral_comp_measurePreserving hmp_T hψ_int.aestronglyMeasurable, sub_self],
    hbirk, ?_⟩
  rintro ⟨U, I, hldp⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hldp.isOpen_U 0 hldp.zero_mem_U
  set α : ℝ := δ / 2; have hα_pos : 0 < α := half_pos hδ
  have hαU : α ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα_pos]; exact half_lt_self hδ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hldp.pos_tail_pos α hαU hα_pos)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / α)
  set n : ℕ := max N₀ N₁
  have hlt : 1 < (n : ℝ) * α :=
    (div_lt_iff₀ hα_pos).mp (hN₁.trans_le (by exact_mod_cast le_max_right N₀ N₁))
  have hpos := hN₀ n (le_max_left N₀ N₁)
  rw [show { p : SymbolicTower (β := β) Rj | (n : ℝ) * α ≤ birkhoffSum T φ n p } = ∅ from
    Set.ext fun p ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact ((le_abs_self _).trans (hbirk n p)).trans_lt hlt, measureReal_empty] at hpos
  exact lt_irrefl 0 hpos

end BaseAndSharpness

end Dynamics
