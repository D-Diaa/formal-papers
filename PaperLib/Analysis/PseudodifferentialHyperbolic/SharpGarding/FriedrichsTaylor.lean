module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SharpGarding.FriedrichsSymbol

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Spatial Taylor Decomposition for Friedrichs Symmetrization

Provides the general 1D Taylor expansion, bracket-weighted Leibniz, and symbol-calculus helper
lemmas used in the `S⁰_{0,0}` remainder analysis of `friedrichsSymbol a - a`, and establishes the
pointwise and `η`-integrated second-order spatial Taylor decomposition of `friedrichsSlice a η`
and `friedrichsSymbol a - a` into its frequency-averaging (`t0Slice`), first-order spatial
(`t1SliceTerm`), and second-order spatial remainder (`t2SliceTerm`) pieces.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set Filter
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap Topology

namespace TauCeti.Symbol

section TaylorAndIntegralHelpers

variable {n : ℕ}

private theorem one_add_norm_sq_pos'' (ζ : CoordinateSpace n) : (0 : ℝ) < 1 + ‖ζ‖ ^ 2 := by
  positivity

/-- Wrapper around `isUniformSymbol_zero_zero_zero_integral` accepting per-multiindex integrable
dominators `bound α β t`. -/
theorem isUniformSymbol_zero_zero_zero_integral_list
    {Ω V W : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {u : Ω → CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    {bound : List (Fin n) → List (Fin n) → Ω → ℝ}
    (hu_smooth : ∀ᵐ t ∂μ, ContDiff ℝ ∞ (u t))
    (hu_meas : ∀ (k : ℕ) (p : CoordinateSpace n × CoordinateSpace n),
      AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ k (u t) p) μ)
    (hbound_int : ∀ α β : List (Fin n), Integrable (bound α β) μ)
    (hbound_nonneg : ∀ α β : List (Fin n), ∀ t, 0 ≤ bound α β t)
    (hbound : ∀ α β : List (Fin n), ∀ᵐ t ∂μ, ∀ x ζ, ‖mixedDeriv α β (u t) x ζ‖ ≤ bound α β t) :
    IsUniformSymbol 0 0 0 (fun p ↦ ∫ t, u t p ∂μ) := by
  let B : ℕ → Ω → ℝ := fun k t ↦
    ∑ r : Fin k → Fin n ⊕ Fin n,
      bound ((List.ofFn r).filterMap Sum.getLeft?) ((List.ofFn r).filterMap Sum.getRight?) t
  refine isUniformSymbol_zero_zero_zero_integral (μ := μ) (u := u) (bound := B) hu_smooth hu_meas
    (fun k ↦ integrable_finsetSum Finset.univ fun r _ ↦ hbound_int _ _) fun α β ↦ ?_
  filter_upwards [hbound α β] with t ht x ζ
  refine (ht x ζ).trans ?_
  let l : List (Fin n ⊕ Fin n) := α.map Sum.inl ++ β.map Sum.inr
  have hl_len : l.length = α.length + β.length := by simp [l]
  let r : Fin (α.length + β.length) → Fin n ⊕ Fin n := fun i ↦ l.get (i.cast hl_len.symm)
  have hofFn : List.ofFn r = l := by
    refine List.ext_get (by simp [hl_len]) fun i hi1 hi2 ↦ ?_
    simp [r]
  have hL : (List.ofFn r).filterMap Sum.getLeft? = α := by
    rw [hofFn]; simp [l, List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hR : (List.ofFn r).filterMap Sum.getRight? = β := by
    rw [hofFn]; simp [l, List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hle := Finset.single_le_sum
    (f := fun r' : Fin (α.length + β.length) → Fin n ⊕ Fin n ↦
      bound ((List.ofFn r').filterMap Sum.getLeft?)
        ((List.ofFn r').filterMap Sum.getRight?) t)
    (fun _ _ ↦ hbound_nonneg _ _ t) (Finset.mem_univ r)
  simpa only [B, hL, hR] using hle

/-- Second-order 1D Taylor expansion with integral remainder on `Ioc 0 1`. -/
theorem taylor_second_order_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    f 1 = f 0 + deriv f 0 + ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) • deriv (deriv f) t := by
  let H : ℝ → E := fun t ↦ f t + (1 - t) • deriv f t
  have hf1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hf2 : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.1 hf1).2
  have hH : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H ((1 - t) • deriv (deriv f) t) t := by
    intro t _
    have hd0 : HasDerivAt f (deriv f t) t := (hf.differentiable (by simp) t).hasDerivAt
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hd2 : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
      (hf1.differentiable (by simp) t).hasDerivAt
    have hsm := hd1.fun_smul hd2
    have hadd := hd0.fun_add hsm
    convert hadd using 1
    rw [neg_one_smul]
    abel
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t) • deriv (deriv f) t) volume 0 1 :=
    ((continuous_const.sub continuous_id).smul hf2.continuous).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH hint
  rw [intervalIntegral.integral_of_le zero_le_one] at hftc
  have hH1 : H 1 = f 1 := by simp [H]
  have hH0 : H 0 = f 0 + deriv f 0 := by simp [H]
  rw [hH1, hH0] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- Symmetric second-order 1D Taylor expansion cancelling the first derivative. -/
theorem taylor_second_order_symmetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    (1 / 2 : ℝ) • (f 1 + f (-1)) - f 0 =
      (1 / 2 : ℝ) • ∫ t in Set.Ioc (0 : ℝ) 1,
        (1 - t) • (deriv (deriv f) t + deriv (deriv f) (-t)) := by
  have h1 := taylor_second_order_integral hf
  let g : ℝ → E := fun t ↦ f (-t)
  have hg : ContDiff ℝ ∞ g := hf.comp contDiff_neg
  have h2 := taylor_second_order_integral hg
  have hf1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hf2 : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.1 hf1).2
  have hdg : deriv g = fun t ↦ -deriv f (-t) := by
    ext t
    have hd : HasDerivAt g (-(deriv f (-t))) t := by
      have hcomp := ((hf.differentiable (by simp) (-t)).hasDerivAt).scomp t (hasDerivAt_neg t)
      simpa [g, Function.comp_def] using hcomp
    exact hd.deriv
  have hd2g : ∀ t, deriv (deriv g) t = deriv (deriv f) (-t) := by
    intro t
    rw [hdg]
    have hd : HasDerivAt (fun s ↦ -deriv f (-s)) (deriv (deriv f) (-t)) t := by
      have hcomp := (((hf1.differentiable (by simp) (-t)).hasDerivAt).scomp t
        (hasDerivAt_neg t)).fun_neg
      simpa [Function.comp_def] using hcomp
    exact hd.deriv
  have hg1 : g 1 = f (-1) := rfl
  have hg0 : g 0 = f 0 := by simp [g]
  have hdg0 : deriv g 0 = -deriv f 0 := by rw [hdg]; simp
  rw [hg1, hg0, hdg0] at h2
  have hint1 : IntegrableOn (fun t : ℝ ↦ (1 - t) • deriv (deriv f) t) (Set.Ioc 0 1) volume :=
    (((continuous_const.sub continuous_id).smul
      hf2.continuous).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun t : ℝ ↦ (1 - t) • deriv (deriv f) (-t)) (Set.Ioc 0 1) volume :=
    (((continuous_const.sub continuous_id).smul
      (hf2.continuous.comp continuous_neg)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have h2' : f (-1) = f 0 - deriv f 0 +
      ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) • deriv (deriv f) (-t) := by
    simpa [hd2g, sub_eq_add_neg] using h2
  have hsum : f 1 + f (-1) = (2 : ℝ) • f 0 +
      ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) • (deriv (deriv f) t + deriv (deriv f) (-t)) := by
    have hcomb : (∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) • deriv (deriv f) t) +
        (∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) • deriv (deriv f) (-t)) =
        ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) • (deriv (deriv f) t + deriv (deriv f) (-t)) := by
      rw [← integral_add hint1 hint2]
      refine integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [smul_add])
    rw [h1, h2', ← hcomb, two_smul]
    abel
  rw [hsum, smul_add, smul_smul]
  norm_num

/-- Uniform bracket-weighted Leibniz bound for products of parametric scalar functions. -/
theorem exists_iteratedFDeriv_mul_bracket_bound {S : Type*}
    {g₁ g₂ : S → CoordinateSpace n → ℝ} {m₁ m₂ : ℝ}
    (hg₁_sm : ∀ p, ContDiff ℝ ∞ (g₁ p)) (hg₂_sm : ∀ p, ContDiff ℝ ∞ (g₂ p))
    (hg₁ : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ζ,
      ‖iteratedFDeriv ℝ i (g₁ p) ζ‖ ≤ M * (1 + ‖ζ‖ ^ 2) ^ (m₁ - (i : ℝ) / 2))
    (hg₂ : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ζ,
      ‖iteratedFDeriv ℝ i (g₂ p) ζ‖ ≤ M * (1 + ‖ζ‖ ^ 2) ^ (m₂ - (i : ℝ) / 2))
    (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ζ,
      ‖iteratedFDeriv ℝ k (fun y ↦ g₁ p y * g₂ p y) ζ‖ ≤
        M * (1 + ‖ζ‖ ^ 2) ^ ((m₁ + m₂) - (k : ℝ) / 2) := by
  choose M₁ hM₁0 hM₁ using hg₁
  choose M₂ hM₂0 hM₂ using hg₂
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M₁ i * M₂ (k - i),
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM₁0 i)) (hM₂0 _),
    fun p ζ ↦ ?_⟩
  refine (norm_iteratedFDeriv_mul_le (hg₁_sm p) (hg₂_sm p) ζ (by simp)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hexp : (1 + ‖ζ‖ ^ 2) ^ (m₁ - (i : ℝ) / 2) *
      (1 + ‖ζ‖ ^ 2) ^ (m₂ - ((k - i : ℕ) : ℝ) / 2) =
      (1 + ‖ζ‖ ^ 2) ^ ((m₁ + m₂) - (k : ℝ) / 2) := by
    rw [← Real.rpow_add (one_add_norm_sq_pos'' ζ), Nat.cast_sub hi_le]
    congr 1; ring
  have h1 := hM₁ i p ζ
  have h2 := hM₂ (k - i) p ζ
  have hM1i : 0 ≤ M₁ i := hM₁0 i
  have hM2i : 0 ≤ M₂ (k - i) := hM₂0 (k - i)
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (g₁ p) ζ‖ * ‖iteratedFDeriv ℝ (k - i) (g₂ p) ζ‖
      ≤ (k.choose i : ℝ) * (M₁ i * (1 + ‖ζ‖ ^ 2) ^ (m₁ - (i : ℝ) / 2)) *
          (M₂ (k - i) * (1 + ‖ζ‖ ^ 2) ^ (m₂ - ((k - i : ℕ) : ℝ) / 2)) := by gcongr
    _ = (k.choose i : ℝ) * M₁ i * M₂ (k - i) *
          ((1 + ‖ζ‖ ^ 2) ^ (m₁ - (i : ℝ) / 2) *
            (1 + ‖ζ‖ ^ 2) ^ (m₂ - ((k - i : ℕ) : ℝ) / 2)) := by ring
    _ = _ := by rw [hexp]

/-- Leibniz bound for a complex-valued smooth frequency weight acting on a complex-normed symbol. -/
theorem norm_mixedDeriv_comp_snd_complex_smul_le
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {ψ : CoordinateSpace n → ℂ} {a : CoordinateSpace n × CoordinateSpace n → A}
    (hψ : ContDiff ℝ ∞ ψ) (ha : ContDiff ℝ ∞ a)
    (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    ‖mixedDeriv α β (fun p ↦ ψ p.2 • a p) x ξ‖ ≤
      2 * ∑ i ∈ Finset.range (β.length + 1),
        (β.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ ξ‖ *
          ∑ w : Fin (β.length - i) → Fin n, ‖mixedDeriv α (List.ofFn w) a x ξ‖ := by
  have hre : ContDiff ℝ ∞ (fun y ↦ (ψ y).re) := Complex.reCLM.contDiff.comp hψ
  have him : ContDiff ℝ ∞ (fun y ↦ (ψ y).im) := Complex.imCLM.contDiff.comp hψ
  have hIa : ContDiff ℝ ∞ (fun p ↦ Complex.I • a p) := ha.const_smul Complex.I
  have h1sm : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦ (ψ p.2).re • a p) :=
    (hre.comp contDiff_snd).smul ha
  have h2sm : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
      (ψ p.2).im • (Complex.I • a p)) :=
    (him.comp contDiff_snd).smul hIa
  have hsplit : (fun p : CoordinateSpace n × CoordinateSpace n ↦ ψ p.2 • a p) =
      (fun p ↦ (ψ p.2).re • a p) + (fun p ↦ (ψ p.2).im • (Complex.I • a p)) := by
    ext p
    dsimp only [Pi.add_apply]
    rw [← Complex.coe_smul (ψ p.2).re, ← Complex.coe_smul (ψ p.2).im, smul_smul, ← add_smul,
      Complex.re_add_im]
  rw [hsplit, mixedDeriv_add h1sm h2sm]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_mixedDeriv_comp_snd_smul_le hre ha α β x ξ
  have h2 := norm_mixedDeriv_comp_snd_smul_le him hIa α β x ξ
  have hre_norm : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using Complex.abs_re_le_norm z
  have him_norm : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using Complex.abs_im_le_norm z
  have hre_le (i : ℕ) : ‖iteratedFDeriv ℝ i (fun y ↦ (ψ y).re) ξ‖ ≤ ‖iteratedFDeriv ℝ i ψ ξ‖ := by
    have h := Complex.reCLM.norm_iteratedFDeriv_comp_left (n := i) (x := ξ) hψ.contDiffAt (by simp)
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hre_norm)
  have him_le (i : ℕ) : ‖iteratedFDeriv ℝ i (fun y ↦ (ψ y).im) ξ‖ ≤ ‖iteratedFDeriv ℝ i ψ ξ‖ := by
    have h := Complex.imCLM.norm_iteratedFDeriv_comp_left (n := i) (x := ξ) hψ.contDiffAt (by simp)
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) him_norm)
  have hIa_norm {m : ℕ} (w : Fin m → Fin n) :
      ‖mixedDeriv α (List.ofFn w) (fun p ↦ Complex.I • a p) x ξ‖ =
        ‖mixedDeriv α (List.ofFn w) a x ξ‖ := by
    have h : mixedDeriv α (List.ofFn w) (fun p ↦ Complex.I • a p) x ξ =
        Complex.I • mixedDeriv α (List.ofFn w) a x ξ :=
      mixedDeriv_const_smul (a := a) Complex.I α (List.ofFn w) x ξ
    rw [h, norm_smul, Complex.norm_I, one_mul]
  have hsum1 : ∑ i ∈ Finset.range (β.length + 1),
        (β.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ (ψ y).re) ξ‖ *
          ∑ w : Fin (β.length - i) → Fin n, ‖mixedDeriv α (List.ofFn w) a x ξ‖ ≤
      ∑ i ∈ Finset.range (β.length + 1),
        (β.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ ξ‖ *
          ∑ w : Fin (β.length - i) → Fin n, ‖mixedDeriv α (List.ofFn w) a x ξ‖ :=
    Finset.sum_le_sum fun i _ ↦ by
      have := hre_le i
      have hnn : 0 ≤ ∑ w : Fin (β.length - i) → Fin n,
        ‖mixedDeriv α (List.ofFn w) a x ξ‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      gcongr
  have hsum2 : ∑ i ∈ Finset.range (β.length + 1),
        (β.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ (ψ y).im) ξ‖ *
          ∑ w : Fin (β.length - i) → Fin n,
            ‖mixedDeriv α (List.ofFn w) (fun p ↦ Complex.I • a p) x ξ‖ ≤
      ∑ i ∈ Finset.range (β.length + 1),
        (β.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ ξ‖ *
          ∑ w : Fin (β.length - i) → Fin n, ‖mixedDeriv α (List.ofFn w) a x ξ‖ :=
    Finset.sum_le_sum fun i _ ↦ by
      simp_rw [hIa_norm]
      have := him_le i
      have hnn : 0 ≤ ∑ w : Fin (β.length - i) → Fin n,
        ‖mixedDeriv α (List.ofFn w) a x ξ‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      gcongr
  linarith

/-- Spatial coordinate differentiation preserves `S^m_{1,0}`. -/
theorem isUniformSymbol_coord_deriv_fst {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {m : ℝ} {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol m 1 0 a) (γ : List (Fin n)) :
    IsUniformSymbol m 1 0 (fun p ↦ coordinateDeriv γ (fun y ↦ a (y, p.2)) p.1) := by
  obtain ⟨ha_sm, ha_bd⟩ := isUniformSymbol_iff.1 ha
  rw [isUniformSymbol_iff]
  refine ⟨ha_sm.coordinateDeriv_fst γ, fun α β ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := ha_bd (α ++ γ) β
  refine ⟨C, hC0, fun x ξ ↦ ?_⟩
  have hEq : mixedDeriv α β (fun p ↦ coordinateDeriv γ (fun y ↦ a (y, p.2)) p.1) x ξ =
      mixedDeriv (α ++ γ) β a x ξ := by
    rw [mixedDeriv_eq_coordinateDeriv_snd (ha_sm.coordinateDeriv_fst γ),
      mixedDeriv_eq_coordinateDeriv_snd ha_sm]
    simp only [coordinateDeriv_append]
  rw [hEq]
  simpa using hC x ξ

/-- Frequency coordinate differentiation lowers order by `γ.length` in `S^m_{1,0}`. -/
theorem isUniformSymbol_coord_deriv_snd {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {m : ℝ} {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol m 1 0 a) (γ : List (Fin n)) :
    IsUniformSymbol (m - (γ.length : ℝ)) 1 0
      (fun p ↦ coordinateDeriv γ (fun ξ ↦ a (p.1, ξ)) p.2) := by
  obtain ⟨ha_sm, ha_bd⟩ := isUniformSymbol_iff.1 ha
  rw [isUniformSymbol_iff]
  refine ⟨ha_sm.coordinateDeriv_snd γ, fun α β ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := ha_bd α (β ++ γ)
  refine ⟨C, hC0, fun x ξ ↦ ?_⟩
  have hEq : mixedDeriv α β (fun p ↦ coordinateDeriv γ (fun ξ ↦ a (p.1, ξ)) p.2) x ξ =
      mixedDeriv α (β ++ γ) a x ξ := by
    simp only [mixedDeriv_def, coordinateDeriv_append]
  rw [hEq]
  convert hC x ξ using 3
  simp only [List.length_append, Nat.cast_add]
  ring

/-- Multiplying an `S^m_{1,0}` symbol by a smooth frequency scalar of order `m₀` gives
`S^{m + m₀}_{1,0}`. -/
theorem isUniformSymbol_freq_smul {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {m m₀ : ℝ} {g : CoordinateSpace n → ℝ}
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (hg_sm : ContDiff ℝ ∞ g)
    (hg_bd : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ,
      ‖iteratedFDeriv ℝ i g ξ‖ ≤ M * (1 + ‖ξ‖ ^ 2) ^ ((m₀ - (i : ℝ)) / 2))
    (ha : IsUniformSymbol m 1 0 a) :
    IsUniformSymbol (m + m₀) 1 0 (fun p ↦ g p.2 • a p) := by
  obtain ⟨ha_sm, ha_bd⟩ := isUniformSymbol_iff.1 ha
  choose Mg hMg0 hMg using hg_bd
  rw [isUniformSymbol_iff]
  refine ⟨(hg_sm.comp contDiff_snd).smul ha_sm, fun α β ↦ ?_⟩
  have hD : ∀ γ : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
      ‖mixedDeriv α γ a x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - (γ.length : ℝ)) / 2) := fun γ ↦ by
    obtain ⟨C, hC0, hC⟩ := ha_bd α γ
    exact ⟨C, hC0, fun x ξ ↦ by simpa using hC x ξ⟩
  choose Da hDa0 hDa using hD
  refine ⟨∑ i ∈ Finset.range (β.length + 1),
      (β.length.choose i : ℝ) * Mg i * ∑ w : Fin (β.length - i) → Fin n, Da (List.ofFn w),
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMg0 i))
      (Finset.sum_nonneg fun w _ ↦ hDa0 _),
    fun x ξ ↦ ?_⟩
  refine (norm_mixedDeriv_comp_snd_smul_le hg_sm ha_sm α β x ξ).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_le : i ≤ β.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hsum_w : ∑ w : Fin (β.length - i) → Fin n, ‖mixedDeriv α (List.ofFn w) a x ξ‖ ≤
      (∑ w : Fin (β.length - i) → Fin n, Da (List.ofFn w)) *
        (1 + ‖ξ‖ ^ 2) ^ ((m - ((β.length - i : ℕ) : ℝ)) / 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ ↦ by simpa [List.length_ofFn] using hDa (List.ofFn w) x ξ
  have hexp : (1 + ‖ξ‖ ^ 2) ^ ((m₀ - (i : ℝ)) / 2) *
      (1 + ‖ξ‖ ^ 2) ^ ((m - ((β.length - i : ℕ) : ℝ)) / 2) =
      (1 + ‖ξ‖ ^ 2) ^ ((m + m₀ + 0 * (α.length : ℝ) - 1 * (β.length : ℝ)) / 2) := by
    rw [← Real.rpow_add (one_add_norm_sq_pos'' ξ), Nat.cast_sub hi_le]
    congr 1; ring
  have hMgi : 0 ≤ Mg i := hMg0 i
  calc (β.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i g ξ‖ *
          ∑ w : Fin (β.length - i) → Fin n, ‖mixedDeriv α (List.ofFn w) a x ξ‖
      ≤ (β.length.choose i : ℝ) * (Mg i * (1 + ‖ξ‖ ^ 2) ^ ((m₀ - (i : ℝ)) / 2)) *
          ((∑ w : Fin (β.length - i) → Fin n, Da (List.ofFn w)) *
            (1 + ‖ξ‖ ^ 2) ^ ((m - ((β.length - i : ℕ) : ℝ)) / 2)) := by
        have := hMg i ξ; gcongr
    _ = (β.length.choose i : ℝ) * Mg i * (∑ w : Fin (β.length - i) → Fin n, Da (List.ofFn w)) *
          ((1 + ‖ξ‖ ^ 2) ^ ((m₀ - (i : ℝ)) / 2) *
            (1 + ‖ξ‖ ^ 2) ^ ((m - ((β.length - i : ℕ) : ℝ)) / 2)) := by ring
    _ = _ := by rw [hexp]

/-- Uniform order-0 `ζ`-derivative bounds for `(u, s, ζ) ↦ Φ(u, friedrichsRatio u s ζ)`. -/
theorem exists_iteratedFDeriv_comp_friedrichsRatio_le
    {Φ : CoordinateSpace n × ℝ → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
    (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : CoordinateSpace n) (s : ℝ), ‖u‖ ≤ 1 / 4 → |s| ≤ 1 →
      ∀ ζ : CoordinateSpace n,
        ‖iteratedFDeriv ℝ k (fun y ↦ Φ (u, friedrichsRatio u s y)) ζ‖ ≤
          M * (1 + ‖ζ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
  let S : Set (CoordinateSpace n) := Metric.closedBall (0 : CoordinateSpace n) (1 / 4)
  let P : Type := {p : CoordinateSpace n × ℝ // ‖p.1‖ ≤ 1 / 4 ∧ |p.2| ≤ 1}
  obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_comp_bound_of_order_zero
    (U := Set.univ ×ˢ Set.Ioi (0 : ℝ))
    (K := S ×ˢ Set.Icc (1 / 2 : ℝ) 2)
    (isOpen_univ.prod isOpen_Ioi)
    ((isCompact_closedBall _ _).prod isCompact_Icc)
    (fun q hq ↦ ⟨trivial, Set.mem_Ioi.2 (by linarith [hq.2.1])⟩)
    hΦ
    (f := fun (p : P) ζ ↦ (p.1.1, friedrichsRatio p.1.1 p.1.2 ζ))
    (fun p ↦ contDiff_const.prodMk (contDiff_friedrichsRatio p.1.1 p.1.2))
    (fun p ζ ↦ ⟨by simpa [S, Metric.mem_closedBall, dist_zero_right] using p.2.1,
      friedrichsRatio_bounds p.2.1 p.2.2 ζ⟩)
    (fun j hj ↦ by
      obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_friedrichsRatio_le (n := n) j
      refine ⟨M, hM0, fun p ζ ↦ ?_⟩
      have hpair : (fun y : CoordinateSpace n ↦ (p.1.1, friedrichsRatio p.1.1 p.1.2 y)) =
          (fun _ ↦ (p.1.1, (0 : ℝ))) +
            (ContinuousLinearMap.inr ℝ (CoordinateSpace n) ℝ ∘ friedrichsRatio p.1.1 p.1.2) := by
        ext y <;> simp
      have hc_at : ContDiffAt ℝ j (fun _ : CoordinateSpace n ↦ (p.1.1, (0 : ℝ))) ζ :=
        contDiff_const.contDiffAt
      have hr_at : ContDiffAt ℝ j
          (ContinuousLinearMap.inr ℝ (CoordinateSpace n) ℝ ∘ friedrichsRatio p.1.1 p.1.2) ζ :=
        ((ContinuousLinearMap.inr ℝ (CoordinateSpace n) ℝ).contDiff.comp
          ((contDiff_friedrichsRatio p.1.1 p.1.2).of_le (by simp))).contDiffAt
      rw [hpair, iteratedFDeriv_add_apply hc_at hr_at,
        iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.1 hj), Pi.zero_apply, zero_add]
      refine ((ContinuousLinearMap.inr ℝ (CoordinateSpace n) ℝ).norm_iteratedFDeriv_comp_left
        (contDiff_friedrichsRatio p.1.1 p.1.2).contDiffAt (by simp)).trans ?_
      have hinr : ‖ContinuousLinearMap.inr ℝ (CoordinateSpace n) ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp
      calc ‖ContinuousLinearMap.inr ℝ (CoordinateSpace n) ℝ‖ *
              ‖iteratedFDeriv ℝ j (friedrichsRatio p.1.1 p.1.2) ζ‖
          ≤ 1 * (M * (1 + ‖ζ‖ ^ 2) ^ (-(j : ℝ) / 2)) :=
            mul_le_mul hinr (hM p.1.1 p.1.2 p.2.1 p.2.2 ζ) (norm_nonneg _) zero_le_one
        _ = M * (1 + ‖ζ‖ ^ 2) ^ (-(j : ℝ) / 2) := one_mul _)
    k
  exact ⟨M, hM0, fun u s hu hs ζ ↦ hM ⟨(u, s), hu, hs⟩ ζ⟩

/-- Uniform `S⁰_{0,0}` mixed-derivative bound for
`(x, ζ) ↦ g(u, s, ζ) • b(x, friedrichsShift u s ζ)` when `g` has bracket order `m_g`,
`b ∈ S^{m_b}_{1,0}`, and `2 * m_g + m_b ≤ 0`. -/
theorem exists_mixedDeriv_smul_comp_friedrichsShift_bound {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {m_g m_b : ℝ} (hord : 2 * m_g + m_b ≤ 0)
    {g : CoordinateSpace n → ℝ → CoordinateSpace n → ℝ}
    (hg_sm : ∀ u s, ContDiff ℝ ∞ (g u s))
    (hg_bd : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ u s, ‖u‖ ≤ 1 / 4 → |s| ≤ 1 → ∀ ζ,
      ‖iteratedFDeriv ℝ i (g u s) ζ‖ ≤ M * (1 + ‖ζ‖ ^ 2) ^ (m_g - (i : ℝ) / 2))
    {b : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (hb : IsUniformSymbol m_b 1 0 b) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : CoordinateSpace n) (s : ℝ), ‖u‖ ≤ 1 / 4 → |s| ≤ 1 →
      ∀ x ζ : CoordinateSpace n,
        ‖mixedDeriv α β (fun q ↦ g u s q.2 • b (q.1, friedrichsShift u s q.2)) x ζ‖ ≤ C := by
  let P : Type := {p : CoordinateSpace n × ℝ // ‖p.1‖ ≤ 1 / 4 ∧ |p.2| ≤ 1}
  obtain ⟨hb_sm, hb_bd⟩ := isUniformSymbol_iff.1 hb
  choose Mg hMg0 hMg using hg_bd
  have hb_comp : ∀ γ : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : P) (x ζ : CoordinateSpace n),
      ‖mixedDeriv α γ (fun q ↦ b (q.1, friedrichsShift p.1.1 p.1.2 q.2)) x ζ‖ ≤
        C * (1 + ‖ζ‖ ^ 2) ^ ((m_b - (γ.length : ℝ)) / 2) := fun γ ↦
    exists_mixedDeriv_comp_eta (S := P) (η := fun p ↦ friedrichsShift p.1.1 p.1.2)
      (fun p ↦ contDiff_friedrichsShift p.1.1 p.1.2)
      (fun p ζ ↦ by
        have hlo := (friedrichsRatio_bounds p.2.1 p.2.2 ζ).1
        rw [friedrichsRatio_def, le_div_iff₀ (one_add_norm_sq_pos'' ζ)] at hlo
        exact hlo)
      (fun p ζ ↦ by
        have hhi := (friedrichsRatio_bounds p.2.1 p.2.2 ζ).2
        rw [friedrichsRatio_def, div_le_iff₀ (one_add_norm_sq_pos'' ζ)] at hhi
        exact hhi)
      (fun j _ ↦ by
        obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_friedrichsShift_le (n := n) j
        exact ⟨M, hM0, fun p ζ ↦ hM p.1.1 p.1.2 p.2.1 p.2.2 ζ⟩)
      γ.length α γ rfl m_b b hb_sm
      (fun α' β' ↦ by
        obtain ⟨C, hC0, hC⟩ := hb_bd α' β'
        exact ⟨C, hC0, fun x ξ ↦ by simpa using hC x ξ⟩)
  choose Cb hCb0 hCb using hb_comp
  refine ⟨∑ i ∈ Finset.range (β.length + 1),
      (β.length.choose i : ℝ) * Mg i * ∑ w : Fin (β.length - i) → Fin n, Cb (List.ofFn w),
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMg0 i))
      (Finset.sum_nonneg fun w _ ↦ hCb0 _),
    fun u s hu hs x ζ ↦ ?_⟩
  have hbu_sm : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      b (q.1, friedrichsShift u s q.2)) :=
    hb_sm.comp (contDiff_fst.prodMk ((contDiff_friedrichsShift u s).comp contDiff_snd))
  refine (norm_mixedDeriv_comp_snd_smul_le (hg_sm u s) hbu_sm α β x ζ).trans ?_
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_le : i ≤ β.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : (1 : ℝ) ≤ 1 + ‖ζ‖ ^ 2 := by nlinarith [sq_nonneg ‖ζ‖]
  have hsum_w : ∑ w : Fin (β.length - i) → Fin n,
        ‖mixedDeriv α (List.ofFn w) (fun q ↦ b (q.1, friedrichsShift u s q.2)) x ζ‖ ≤
      (∑ w : Fin (β.length - i) → Fin n, Cb (List.ofFn w)) *
        (1 + ‖ζ‖ ^ 2) ^ ((m_b - ((β.length - i : ℕ) : ℝ)) / 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ ↦ by
      simpa [List.length_ofFn] using hCb (List.ofFn w) ⟨(u, s), hu, hs⟩ x ζ
  have hexp : (1 + ‖ζ‖ ^ 2) ^ (m_g - (i : ℝ) / 2) *
      (1 + ‖ζ‖ ^ 2) ^ ((m_b - ((β.length - i : ℕ) : ℝ)) / 2) ≤ 1 := by
    rw [← Real.rpow_add (one_add_norm_sq_pos'' ζ), Nat.cast_sub hi_le]
    have hle : m_g - (i : ℝ) / 2 + (m_b - ((β.length : ℝ) - (i : ℝ))) / 2 ≤ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) β.length]
    simpa using Real.rpow_le_rpow_of_exponent_le h1 hle
  have hMgi : 0 ≤ Mg i := hMg0 i
  have hCsum : 0 ≤ ∑ w : Fin (β.length - i) → Fin n, Cb (List.ofFn w) :=
    Finset.sum_nonneg fun w _ ↦ hCb0 _
  calc (β.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i (g u s) ζ‖ *
          ∑ w : Fin (β.length - i) → Fin n,
            ‖mixedDeriv α (List.ofFn w) (fun q ↦ b (q.1, friedrichsShift u s q.2)) x ζ‖
      ≤ (β.length.choose i : ℝ) * (Mg i * (1 + ‖ζ‖ ^ 2) ^ (m_g - (i : ℝ) / 2)) *
          ((∑ w : Fin (β.length - i) → Fin n, Cb (List.ofFn w)) *
            (1 + ‖ζ‖ ^ 2) ^ ((m_b - ((β.length - i : ℕ) : ℝ)) / 2)) := by
        have := hMg i u s hu hs ζ; gcongr
    _ = (β.length.choose i : ℝ) * Mg i * (∑ w : Fin (β.length - i) → Fin n, Cb (List.ofFn w)) *
          ((1 + ‖ζ‖ ^ 2) ^ (m_g - (i : ℝ) / 2) *
            (1 + ‖ζ‖ ^ 2) ^ ((m_b - ((β.length - i : ℕ) : ℝ)) / 2)) := by ring
    _ ≤ (β.length.choose i : ℝ) * Mg i * (∑ w : Fin (β.length - i) → Fin n, Cb (List.ofFn w)) *
          1 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := mul_one _

end TaylorAndIntegralHelpers

section SpatialTaylorDecomposition

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Zeroth-order spatial Taylor piece `T₀` of the Friedrichs slice `friedrichsSlice a η`. -/
def t0Slice (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (η : CoordinateSpace n) (p : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
      (friedrichsMollifier n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) ^ 2) •
    a (p.1, η)

/-- Definitional unfolding of `t0Slice`. -/
theorem t0Slice_def (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (η : CoordinateSpace n) (p : CoordinateSpace n × CoordinateSpace n) :
    t0Slice a η p =
      ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
          (friedrichsMollifier n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) ^ 2) •
        a (p.1, η) := by
  rfl

/-- First-order spatial Taylor term `T₁,j` of `friedrichsSlice a η`. -/
def t1SliceTerm (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (j : Fin n) (η : CoordinateSpace n) (p : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) *
      (friedrichsMollifier n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2)) *
        coordinateDeriv [j] (⇑(friedrichsMollifier n))
          ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2)))) •
    coordinateDeriv [j] (fun y ↦ a (y, η)) p.1

/-- Definitional unfolding of `t1SliceTerm`. -/
theorem t1SliceTerm_def (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (j : Fin n) (η : CoordinateSpace n) (p : CoordinateSpace n × CoordinateSpace n) :
    t1SliceTerm a j η p =
      ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) *
          (friedrichsMollifier n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2)) *
            coordinateDeriv [j] (⇑(friedrichsMollifier n))
              ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2)))) •
        coordinateDeriv [j] (fun y ↦ a (y, η)) p.1 := by
  rfl

/-- Rescaled second spatial derivative `(1 + ‖ξ‖²) ^ (-1/2) • ∂_{x_k} ∂_{x_j} a ∈ S⁰_{1,0}`. -/
def a2Symbol (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (j k : Fin n) (p : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  (1 + ‖p.2‖ ^ 2) ^ (-1 / 2 : ℝ) • coordinateDeriv [k, j] (fun y ↦ a (y, p.2)) p.1

/-- Definitional unfolding of `a2Symbol`. -/
theorem a2Symbol_def (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (j k : Fin n) (p : CoordinateSpace n × CoordinateSpace n) :
    a2Symbol a j k p =
      (1 + ‖p.2‖ ^ 2) ^ (-1 / 2 : ℝ) • coordinateDeriv [k, j] (fun y ↦ a (y, p.2)) p.1 := by
  rfl

/-- Second-order spatial Taylor remainder term `T₂,j,k` of `friedrichsSlice a η`. -/
def t2SliceTerm (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (j k : Fin n) (η : CoordinateSpace n) (p : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
      friedrichsMollifier n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) •
    ∫ w : CoordinateSpace n,
      (𝐞 ⟪(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2), w⟫ •
        (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) •
        ∫ t in Set.Ioc (0 : ℝ) 1,
          (1 - t) • a2Symbol a j k (p.1 - (t * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)) • w, η)

/-- Definitional unfolding of `t2SliceTerm`. -/
theorem t2SliceTerm_def (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (j k : Fin n) (η : CoordinateSpace n) (p : CoordinateSpace n × CoordinateSpace n) :
    t2SliceTerm a j k η p =
      ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
          friedrichsMollifier n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) •
        ∫ w : CoordinateSpace n,
          (𝐞 ⟪(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2), w⟫ •
            (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) •
            ∫ t in Set.Ioc (0 : ℝ) 1,
              (1 - t) • a2Symbol a j k (p.1 - (t * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)) • w, η) := by
  rfl

/-- `t0Slice` vanishes for the zero symbol. -/
@[simp]
theorem t0Slice_zero (η : CoordinateSpace n) (p : CoordinateSpace n × CoordinateSpace n) :
    t0Slice (0 : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) η p = 0 := by
  simp [t0Slice]

/-- `t1SliceTerm` vanishes for the zero symbol. -/
@[simp]
theorem t1SliceTerm_zero (j : Fin n) (η : CoordinateSpace n)
    (p : CoordinateSpace n × CoordinateSpace n) :
    t1SliceTerm (0 : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) j η p = 0 := by
  simp only [t1SliceTerm, Pi.zero_apply]
  rw [← Pi.zero_def, coordinateDeriv_zero, Pi.zero_apply, smul_zero]

/-- `a2Symbol` vanishes for the zero symbol. -/
@[simp]
theorem a2Symbol_zero (j k : Fin n) (p : CoordinateSpace n × CoordinateSpace n) :
    a2Symbol (0 : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) j k p = 0 := by
  simp only [a2Symbol, Pi.zero_apply]
  rw [← Pi.zero_def, coordinateDeriv_zero, Pi.zero_apply, smul_zero]

/-- `t2SliceTerm` vanishes for the zero symbol. -/
@[simp]
theorem t2SliceTerm_zero (j k : Fin n) (η : CoordinateSpace n)
    (p : CoordinateSpace n × CoordinateSpace n) :
    t2SliceTerm (0 : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) j k η p = 0 := by
  simp [t2SliceTerm]

/-- `a2Symbol a j k` belongs to `S⁰_{1,0}` whenever `a ∈ S¹_{1,0}`. -/
theorem a2Symbol_isUniformSymbol
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) (j k : Fin n) :
    IsUniformSymbol 0 1 0 (a2Symbol a j k) := by
  have h1 := isUniformSymbol_freq_smul (m := 1) (m₀ := -1)
    (g := fun ξ : CoordinateSpace n ↦ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ))
    ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
      fun ξ ↦ (one_add_norm_sq_pos'' ξ).ne')
    (fun i ↦ by
      obtain ⟨C, hC⟩ :=
        TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := CoordinateSpace n)
          (-1 / 2 : ℝ) i
      refine ⟨max C 0, le_max_right _ _, fun ξ ↦ ?_⟩
      refine (hC ξ).trans ?_
      have heq : (-1 / 2 : ℝ) - (i : ℝ) / 2 = (-1 - (i : ℝ)) / 2 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (isUniformSymbol_coord_deriv_fst ha [k, j])
  have hfn : a2Symbol a j k = fun p ↦
      (1 + ‖p.2‖ ^ 2) ^ (-1 / 2 : ℝ) • coordinateDeriv [k, j] (fun y ↦ a (y, p.2)) p.1 := rfl
  rw [hfn]
  convert h1 using 1
  norm_num

/-- Pointwise second-order spatial Taylor decomposition of `friedrichsSlice a η`. -/
theorem friedrichsSlice_eq_decomposition [CompleteSpace W]
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) (η : CoordinateSpace n)
    (p : CoordinateSpace n × CoordinateSpace n) :
    friedrichsSlice a η p =
      t0Slice a η p +
        (-(2 * π * Complex.I)⁻¹) • (∑ j : Fin n, t1SliceTerm a j η p) +
        ∑ j : Fin n, ∑ k : Fin n, t2SliceTerm a j k η p := by
  obtain ⟨ha_sm, _⟩ := isUniformSymbol_iff.1 ha
  rcases p with ⟨x, ζ⟩
  set r : ℝ := (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)
  set θ : CoordinateSpace n := r • (η - ζ)
  set c_pre : ℝ := (1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) * friedrichsMollifier n θ
  have hr_sq : r ^ 2 = (1 + ‖η‖ ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul (one_add_norm_sq_pos'' η).le]
    congr 1; norm_num
  have ha2_bd : ∀ j k : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ y η' : CoordinateSpace n,
      ‖a2Symbol a j k (y, η')‖ ≤ C := fun j k ↦ by
    obtain ⟨C, hC0, hC⟩ := (isUniformSymbol_iff.1 (a2Symbol_isUniformSymbol ha j k)).2 [] []
    exact ⟨C, hC0, fun y η' ↦ by simpa [mixedDeriv_nil_nil] using hC y η'⟩
  choose C2 hC20 hC2 using ha2_bd
  have htaylor : ∀ w : CoordinateSpace n,
      a (x - r • w, η) =
        a (x, η) +
        (∑ j : Fin n, (-r * w j) • coordinateDeriv [j] (fun y ↦ a (y, η)) x) +
        ∑ j : Fin n, ∑ k : Fin n, (w j * w k) •
          ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) • a2Symbol a j k (x - (t * r) • w, η) := by
    intro w
    let path : ℝ → CoordinateSpace n := fun t ↦ x - (t * r) • w
    have hpath_sm : ContDiff ℝ ∞ path :=
      contDiff_const.sub ((contDiff_id.mul contDiff_const).smul contDiff_const)
    have hpath_deriv (t : ℝ) : HasDerivAt path ((-r) • w) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * r) r t := by
        simpa using (hasDerivAt_id t).mul_const r
      have h2 : HasDerivAt (fun s : ℝ ↦ (s * r) • w) (r • w) t := h1.smul_const w
      have h3 := (hasDerivAt_const t x).fun_sub h2
      simpa [path, neg_smul] using h3
    have hw_basis : (-r) • w = ∑ j : Fin n, (-r * w j) • EuclideanSpace.single j (1 : ℝ) := by
      have hrep : w = ∑ j : Fin n, w j • EuclideanSpace.single j (1 : ℝ) := by
        simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w).symm
      conv_lhs => rw [hrep]
      simp [Finset.smul_sum, smul_smul]
    let g : ℝ → V →L[ℂ] W := fun t ↦ a (path t, η)
    have ha_x : ContDiff ℝ ∞ (fun y : CoordinateSpace n ↦ a (y, η)) :=
      ha_sm.comp (contDiff_id.prodMk contDiff_const)
    have hg : ContDiff ℝ ∞ g := ha_x.comp hpath_sm
    have hdg : deriv g = fun t ↦
        ∑ j : Fin n, (-r * w j) • coordinateDeriv [j] (fun y ↦ a (y, η)) (path t) := by
      ext1 t
      have hd : HasDerivAt g (fderiv ℝ (fun y ↦ a (y, η)) (path t) ((-r) • w)) t :=
        (ha_x.differentiable (by simp) (path t)).hasFDerivAt.comp_hasDerivAt t (hpath_deriv t)
      rw [hd.deriv, hw_basis, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, coordinateDeriv_cons, coordinateDeriv_nil]
    have hd2g : ∀ t, deriv (deriv g) t =
        ∑ j : Fin n, ∑ k : Fin n, (w j * w k) • a2Symbol a j k (path t, η) := by
      intro t
      rw [hdg]
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          HasDerivAt (fun s ↦ (-r * w j) • coordinateDeriv [j] (fun y ↦ a (y, η)) (path s))
            (∑ k : Fin n, (w j * w k) • a2Symbol a j k (path t, η)) t := by
        intro j _
        have hdj_sm : ContDiff ℝ ∞ (coordinateDeriv [j] (fun y ↦ a (y, η))) :=
          ha_x.coordinateDeriv [j]
        have hd1 : HasDerivAt (fun s ↦ coordinateDeriv [j] (fun y ↦ a (y, η)) (path s))
            (fderiv ℝ (coordinateDeriv [j] (fun y ↦ a (y, η))) (path t) ((-r) • w)) t :=
          (hdj_sm.differentiable (by simp) (path t)).hasFDerivAt.comp_hasDerivAt t (hpath_deriv t)
        have hd2 := hd1.const_smul (-r * w j)
        convert hd2 using 1
        rw [hw_basis, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_smul, a2Symbol, smul_smul, ← hr_sq, coordinateDeriv_cons]
        congr 1; ring
      exact (HasDerivAt.fun_sum hterm).deriv
    have hT := taylor_second_order_integral hg
    have hg1 : g 1 = a (x - r • w, η) := by simp [g, path]
    have hg0 : g 0 = a (x, η) := by simp [g, path]
    have hdg0 : deriv g 0 =
        ∑ j : Fin n, (-r * w j) • coordinateDeriv [j] (fun y ↦ a (y, η)) x := by
      rw [hdg]; simp [path]
    rw [hg1, hg0, hdg0] at hT
    rw [hT]
    congr 1
    have hcongr : ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) • deriv (deriv g) t =
        ∫ t in Set.Ioc (0 : ℝ) 1,
          ∑ j : Fin n, ∑ k : Fin n, (w j * w k) • ((1 - t) • a2Symbol a j k (path t, η)) := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [hd2g t, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_comm]
    rw [hcongr]
    have ha2_sm : ∀ j k : Fin n, ContDiff ℝ ∞ (a2Symbol a j k) := fun j k ↦
      (isUniformSymbol_iff.1 (a2Symbol_isUniformSymbol ha j k)).1
    have hint_jk : ∀ j k : Fin n, IntegrableOn
        (fun t : ℝ ↦ (w j * w k) • ((1 - t) • a2Symbol a j k (path t, η)))
        (Set.Ioc 0 1) volume := fun j k ↦ by
      have hcont : Continuous fun t : ℝ ↦ (w j * w k) • ((1 - t) • a2Symbol a j k (path t, η)) := by
        have hp : Continuous path := hpath_sm.continuous
        have ha2c : Continuous (a2Symbol a j k) := (ha2_sm j k).continuous
        fun_prop
      exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint_jk j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint_jk j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul]
  have hint_ker0 : Integrable (fun w : CoordinateSpace n ↦ ‖friedrichsKernel n w‖) volume :=
    (friedrichsKernel n).integrable.norm
  have hint_ker1 :
      Integrable (fun w : CoordinateSpace n ↦ ‖w‖ * ‖friedrichsKernel n w‖) volume := by
    simpa [pow_one, norm_iteratedFDeriv_zero] using
      (friedrichsKernel n).integrable_pow_mul_norm_iteratedFDeriv (μ := volume) 1 0
  have hint_ker2 :
      Integrable (fun w : CoordinateSpace n ↦ ‖w‖ ^ 2 * ‖friedrichsKernel n w‖) volume := by
    simpa [norm_iteratedFDeriv_zero] using
      (friedrichsKernel n).integrable_pow_mul_norm_iteratedFDeriv (μ := volume) 2 0
  have hmeas_char : Continuous fun w : CoordinateSpace n ↦
      (𝐞 ⟪θ, w⟫ • friedrichsKernel n w : ℂ) := by
    have h1 : Continuous fun w : CoordinateSpace n ↦ (𝐞 ⟪θ, w⟫ : ℂ) := by
      simp_rw [Real.fourierChar_apply]
      fun_prop
    have hker : Continuous fun w : CoordinateSpace n ↦ friedrichsKernel n w :=
      (friedrichsKernel n).continuous
    simp_rw [Circle.smul_def, smul_eq_mul]
    fun_prop
  have hint0 : Integrable (fun w : CoordinateSpace n ↦
      (𝐞 ⟪θ, w⟫ • friedrichsKernel n w) • a (x, η)) volume :=
    (hint_ker0.mul_const ‖a (x, η)‖).mono' (hmeas_char.smul continuous_const).aestronglyMeasurable
      (.of_forall fun w ↦ by rw [norm_smul, Circle.norm_smul])
  have hint1_j : ∀ j : Fin n, Integrable (fun w : CoordinateSpace n ↦
      (𝐞 ⟪θ, w⟫ • friedrichsKernel n w) •
        ((-r * w j) • coordinateDeriv [j] (fun y ↦ a (y, η)) x)) volume := fun j ↦ by
    have hcont : Continuous fun w : CoordinateSpace n ↦
        (𝐞 ⟪θ, w⟫ • friedrichsKernel n w) •
          ((-r * w j) • coordinateDeriv [j] (fun y ↦ a (y, η)) x) :=
      hmeas_char.smul
        ((continuous_const.mul (EuclideanSpace.proj j).continuous).smul continuous_const)
    refine (hint_ker1.const_mul (r * ‖coordinateDeriv [j] (fun y ↦ a (y, η)) x‖)).mono'
      hcont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
    rw [norm_smul, Circle.norm_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < r)]
    have hwj : |w j| ≤ ‖w‖ := PiLp.norm_apply_le w j
    have hr0 : 0 ≤ r := by positivity
    calc ‖friedrichsKernel n w‖ * (r * |w j| * ‖coordinateDeriv [j] (fun y ↦ a (y, η)) x‖)
        ≤ ‖friedrichsKernel n w‖ * (r * ‖w‖ * ‖coordinateDeriv [j] (fun y ↦ a (y, η)) x‖) := by
          gcongr
      _ = r * ‖coordinateDeriv [j] (fun y ↦ a (y, η)) x‖ * (‖w‖ * ‖friedrichsKernel n w‖) := by
          ring
  have hint2_jk : ∀ j k : Fin n, Integrable (fun w : CoordinateSpace n ↦
      (𝐞 ⟪θ, w⟫ • (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) •
        ∫ t in Set.Ioc (0 : ℝ) 1,
          (1 - t) • a2Symbol a j k (x - (t * r) • w, η)) volume := fun j k ↦ by
    have ha2_sm : ContDiff ℝ ∞ (a2Symbol a j k) :=
      (isUniformSymbol_iff.1 (a2Symbol_isUniformSymbol ha j k)).1
    have ha2c : Continuous (a2Symbol a j k) := ha2_sm.continuous
    have hcont_t : Continuous fun w : CoordinateSpace n ↦
        ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) • a2Symbol a j k (x - (t * r) • w, η) := by
      refine continuous_of_dominated (bound := fun _ ↦ C2 j k)
        (fun w ↦ (by fun_prop : Continuous fun t : ℝ ↦
          (1 - t) • a2Symbol a j k (x - (t * r) • w, η)).aestronglyMeasurable)
        (fun w ↦ (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (.of_forall fun t ↦ by fun_prop)
      rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
      calc (1 - t) * ‖a2Symbol a j k (x - (t * r) • w, η)‖
          ≤ 1 * C2 j k := mul_le_mul (by linarith [ht.1]) (hC2 j k _ _) (norm_nonneg _) zero_le_one
        _ = C2 j k := one_mul _
    have hcont : Continuous fun w : CoordinateSpace n ↦
        (𝐞 ⟪θ, w⟫ • (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) •
          ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) • a2Symbol a j k (x - (t * r) • w, η) := by
      have hscal : Continuous fun w : CoordinateSpace n ↦
          (𝐞 ⟪θ, w⟫ • (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) := by
        have heq : (fun w : CoordinateSpace n ↦
            (𝐞 ⟪θ, w⟫ • (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w))) =
            fun w ↦ (((w j * w k : ℝ) : ℂ) * (𝐞 ⟪θ, w⟫ • friedrichsKernel n w)) := by
          ext w; simp [Circle.smul_def, smul_eq_mul]; ring
        rw [heq]
        have hproj_j : Continuous fun w : CoordinateSpace n ↦ w j :=
          (EuclideanSpace.proj j).continuous
        have hproj_k : Continuous fun w : CoordinateSpace n ↦ w k :=
          (EuclideanSpace.proj k).continuous
        fun_prop
      exact hscal.smul hcont_t
    refine (hint_ker2.const_mul (C2 j k)).mono' hcont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
    rw [norm_smul, Circle.norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hwj : |w j| ≤ ‖w‖ := PiLp.norm_apply_le w j
    have hwk : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
    have hI : ‖∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) • a2Symbol a j k (x - (t * r) • w, η)‖ ≤
        C2 j k := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle : ∫ t in Set.Ioc (0 : ℝ) 1, ‖(1 - t) • a2Symbol a j k (x - (t * r) • w, η)‖ ≤
          ∫ _ in Set.Ioc (0 : ℝ) 1, C2 j k := by
        refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun t ht ↦ ?_
        · exact ((by fun_prop : Continuous fun t : ℝ ↦
            ‖(1 - t) • a2Symbol a j k (x - (t * r) • w, η)‖).continuousOn.integrableOn_Icc).mono_set
            Set.Ioc_subset_Icc_self
        · rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
          calc (1 - t) * ‖a2Symbol a j k (x - (t * r) • w, η)‖
              ≤ 1 * C2 j k :=
                mul_le_mul (by linarith [ht.1]) (hC2 j k _ _) (norm_nonneg _) zero_le_one
            _ = C2 j k := one_mul _
      refine hle.trans_eq ?_
      simp
    have hC20' : 0 ≤ C2 j k := hC20 j k
    calc |w j| * |w k| * ‖friedrichsKernel n w‖ *
            ‖∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) • a2Symbol a j k (x - (t * r) • w, η)‖
        ≤ ‖w‖ * ‖w‖ * ‖friedrichsKernel n w‖ * C2 j k := by gcongr
      _ = C2 j k * (‖w‖ ^ 2 * ‖friedrichsKernel n w‖) := by ring
  have hrewrite : ∫ w : CoordinateSpace n,
        (𝐞 ⟪θ, w⟫ • friedrichsKernel n w) • a (x - r • w, η) =
      (∫ w : CoordinateSpace n, (𝐞 ⟪θ, w⟫ • friedrichsKernel n w) • a (x, η)) +
      (∑ j : Fin n, ∫ w : CoordinateSpace n,
        (𝐞 ⟪θ, w⟫ • friedrichsKernel n w) •
          ((-r * w j) • coordinateDeriv [j] (fun y ↦ a (y, η)) x)) +
      (∑ j : Fin n, ∑ k : Fin n, ∫ w : CoordinateSpace n,
        (𝐞 ⟪θ, w⟫ • (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) •
          ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) • a2Symbol a j k (x - (t * r) • w, η)) := by
    have hpt : (fun w : CoordinateSpace n ↦ (𝐞 ⟪θ, w⟫ • friedrichsKernel n w) • a (x - r • w, η)) =
        fun w ↦
          ((𝐞 ⟪θ, w⟫ • friedrichsKernel n w) • a (x, η) +
            ∑ j : Fin n, (𝐞 ⟪θ, w⟫ • friedrichsKernel n w) •
              ((-r * w j) • coordinateDeriv [j] (fun y ↦ a (y, η)) x)) +
          ∑ j : Fin n, ∑ k : Fin n,
            (𝐞 ⟪θ, w⟫ • (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) •
              ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) • a2Symbol a j k (x - (t * r) • w, η) := by
      ext1 w
      rw [htaylor w, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.coe_smul (w j * w k), smul_smul, Circle.smul_def, Circle.smul_def, smul_eq_mul,
        smul_eq_mul]
      congr 1; ring
    have hint1_sum : Integrable (fun w : CoordinateSpace n ↦
        ∑ j : Fin n, (𝐞 ⟪θ, w⟫ • friedrichsKernel n w) •
          ((-r * w j) • coordinateDeriv [j] (fun y ↦ a (y, η)) x)) volume :=
      integrable_finsetSum Finset.univ fun j _ ↦ hint1_j j
    have hint01 : Integrable (fun w : CoordinateSpace n ↦
        (𝐞 ⟪θ, w⟫ • friedrichsKernel n w) • a (x, η) +
          ∑ j : Fin n, (𝐞 ⟪θ, w⟫ • friedrichsKernel n w) •
            ((-r * w j) • coordinateDeriv [j] (fun y ↦ a (y, η)) x)) volume :=
      hint0.add hint1_sum
    have hint2_sum : Integrable (fun w : CoordinateSpace n ↦
        ∑ j : Fin n, ∑ k : Fin n,
          (𝐞 ⟪θ, w⟫ • (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) •
            ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) • a2Symbol a j k (x - (t * r) • w, η)) volume :=
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hint2_jk j k
    rw [hpt, integral_add hint01 hint2_sum, integral_add hint0 hint1_sum,
      integral_finsetSum Finset.univ fun j _ ↦ hint1_j j,
      integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hint2_jk j k]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦
      integral_finsetSum Finset.univ fun k _ ↦ hint2_jk j k
  have hpiece0 : ∫ w : CoordinateSpace n, (𝐞 ⟪θ, w⟫ • friedrichsKernel n w) • a (x, η) =
      friedrichsMollifier n θ • a (x, η) := by
    rw [integral_smul_const, integral_fourierChar_friedrichsKernel, Complex.coe_smul]
  have hpiece1 : ∀ j : Fin n,
      ∫ w : CoordinateSpace n,
        (𝐞 ⟪θ, w⟫ • friedrichsKernel n w) •
          ((-r * w j) • coordinateDeriv [j] (fun y ↦ a (y, η)) x) =
      (-(2 * π * Complex.I)⁻¹) •
        ((r * coordinateDeriv [j] (⇑(friedrichsMollifier n)) θ) •
          coordinateDeriv [j] (fun y ↦ a (y, η)) x) := by
    intro j
    have heq : (fun w : CoordinateSpace n ↦
        (𝐞 ⟪θ, w⟫ • friedrichsKernel n w) •
          ((-r * w j) • coordinateDeriv [j] (fun y ↦ a (y, η)) x)) =
        fun w ↦ (𝐞 ⟪θ, w⟫ • ((w j : ℂ) * friedrichsKernel n w)) •
          ((-r) • coordinateDeriv [j] (fun y ↦ a (y, η)) x) := by
      ext1 w
      rw [← Complex.coe_smul (-r * w j), ← Complex.coe_smul (-r), smul_smul, smul_smul,
        Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]
      congr 1; ring
    rw [heq, integral_smul_const, integral_fourierChar_coord_mul_friedrichsKernel,
      ← Complex.coe_smul (-r), ← Complex.coe_smul (r * _), smul_smul, smul_smul,
      Complex.ofReal_mul, Complex.ofReal_neg]
    congr 1; ring
  rw [friedrichsSlice_def]
  change c_pre • ∫ w : CoordinateSpace n, (𝐞 ⟪θ, w⟫ • friedrichsKernel n w) • a (x - r • w, η) = _
  rw [hrewrite, hpiece0, smul_add, smul_add]
  have hp0 : c_pre • (friedrichsMollifier n θ • a (x, η)) = t0Slice a η (x, ζ) := by
    rw [smul_smul, t0Slice]
    congr 1; simp only [c_pre, sq, θ, r]; ring
  have hp1 : c_pre • (∑ j : Fin n, ∫ w : CoordinateSpace n,
        (𝐞 ⟪θ, w⟫ • friedrichsKernel n w) •
          ((-r * w j) • coordinateDeriv [j] (fun y ↦ a (y, η)) x)) =
      (-(2 * π * Complex.I)⁻¹) • (∑ j : Fin n, t1SliceTerm a j η (x, ζ)) := by
    simp_rw [hpiece1, ← Finset.smul_sum, smul_comm c_pre (-(2 * π * Complex.I)⁻¹)]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, t1SliceTerm]
    congr 1; simp only [c_pre, r, θ]; ring
  have hp2 : c_pre • (∑ j : Fin n, ∑ k : Fin n, ∫ w : CoordinateSpace n,
        (𝐞 ⟪θ, w⟫ • (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) •
          ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) • a2Symbol a j k (x - (t * r) • w, η)) =
      ∑ j : Fin n, ∑ k : Fin n, t2SliceTerm a j k η (x, ζ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
    rfl
  rw [hp0, hp1, hp2]

private lemma integrable_of_continuous_of_mollifier_zero {E : Type*} [NormedAddCommGroup E]
    {f : CoordinateSpace n → E} (hf : Continuous f) (ζ : CoordinateSpace n)
    (hzero : ∀ η : CoordinateSpace n,
      friedrichsMollifier n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - ζ)) = 0 → f η = 0) :
    Integrable f volume := by
  refine hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall ζ ((1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ))) fun η hη ↦ ?_)
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra hlt
  have h0 := eq_zero_of_lt_quarter_bracket (fun _ hθ ↦ friedrichsMollifier_eq_zero_of_le_norm n hθ)
    (not_le.1 hlt)
  exact hη (hzero η h0)

/-- Integrability of `t0Slice a · p` in `η`. -/
theorem integrable_t0Slice {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) (p : CoordinateSpace n × CoordinateSpace n) :
    Integrable (fun η ↦ t0Slice a η p) volume := by
  obtain ⟨ha_sm, _⟩ := isUniformSymbol_iff.1 ha
  have hbr : Continuous fun η : CoordinateSpace n ↦ (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦
      Or.inl (one_add_norm_sq_pos'' η).ne'
  have hcont : Continuous fun η : CoordinateSpace n ↦ t0Slice a η p := by
    refine (((continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦
      Or.inl (one_add_norm_sq_pos'' η).ne').mul
        (((friedrichsMollifier n).continuous.comp
          (hbr.smul (continuous_id.sub continuous_const))).pow 2)).smul
      (ha_sm.continuous.comp (continuous_const.prodMk continuous_id))
  exact integrable_of_continuous_of_mollifier_zero hcont p.2 fun η h0 ↦ by simp [t0Slice, h0]

/-- Integrability of `t1SliceTerm a j · p` in `η`. -/
theorem integrable_t1SliceTerm {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) (j : Fin n) (p : CoordinateSpace n × CoordinateSpace n) :
    Integrable (fun η ↦ t1SliceTerm a j η p) volume := by
  obtain ⟨ha_sm, _⟩ := isUniformSymbol_iff.1 ha
  have hbr : Continuous fun η : CoordinateSpace n ↦ (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦
      Or.inl (one_add_norm_sq_pos'' η).ne'
  have hθ : Continuous fun η : CoordinateSpace n ↦ (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2) :=
    hbr.smul (continuous_id.sub continuous_const)
  have hcont : Continuous fun η : CoordinateSpace n ↦ t1SliceTerm a j η p := by
    refine ((((continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦
      Or.inl (one_add_norm_sq_pos'' η).ne').mul hbr).mul
        (((friedrichsMollifier n).continuous.comp hθ).mul
          (((friedrichsMollifier n).smooth'.coordinateDeriv [j]).continuous.comp hθ))).smul
      ((ha_sm.coordinateDeriv_fst [j]).continuous.comp (continuous_const.prodMk continuous_id))
  exact integrable_of_continuous_of_mollifier_zero hcont p.2 fun η h0 ↦ by simp [t1SliceTerm, h0]

/-- Integrability of `t2SliceTerm a j k · p` in `η`. -/
theorem integrable_t2SliceTerm
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) (j k : Fin n) (p : CoordinateSpace n × CoordinateSpace n) :
    Integrable (fun η ↦ t2SliceTerm a j k η p) volume := by
  have ha2 := a2Symbol_isUniformSymbol ha j k
  obtain ⟨ha2_sm, ha2_bd⟩ := isUniformSymbol_iff.1 ha2
  obtain ⟨C2, hC20, hC2⟩ := ha2_bd [] []
  have hC2' : ∀ y η' : CoordinateSpace n, ‖a2Symbol a j k (y, η')‖ ≤ C2 := fun y η' ↦ by
    simpa [mixedDeriv_nil_nil] using hC2 y η'
  have ha2c : Continuous (a2Symbol a j k) := ha2_sm.continuous
  have hbr : Continuous fun η : CoordinateSpace n ↦ (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦
      Or.inl (one_add_norm_sq_pos'' η).ne'
  have hθ : Continuous fun η : CoordinateSpace n ↦ (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2) :=
    hbr.smul (continuous_id.sub continuous_const)
  have hint_ker2 :
      Integrable (fun w : CoordinateSpace n ↦ ‖w‖ ^ 2 * ‖friedrichsKernel n w‖) volume := by
    simpa [norm_iteratedFDeriv_zero] using
      (friedrichsKernel n).integrable_pow_mul_norm_iteratedFDeriv (μ := volume) 2 0
  have hcont_t (w : CoordinateSpace n) : Continuous fun η : CoordinateSpace n ↦
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (1 - t) • a2Symbol a j k (p.1 - (t * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)) • w, η) := by
    refine continuous_of_dominated (bound := fun _ ↦ C2)
      (fun η ↦ (by fun_prop : Continuous fun t : ℝ ↦
        (1 - t) • a2Symbol a j k
          (p.1 - (t * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)) • w, η)).aestronglyMeasurable)
      (fun η ↦ (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (.of_forall fun t ↦ by fun_prop)
    rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
    calc (1 - t) * ‖a2Symbol a j k (p.1 - (t * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)) • w, η)‖
        ≤ 1 * C2 := mul_le_mul (by linarith [ht.1]) (hC2' _ _) (norm_nonneg _) zero_le_one
      _ = C2 := one_mul _
  have hcont_w : Continuous fun η : CoordinateSpace n ↦
      ∫ w : CoordinateSpace n,
        (𝐞 ⟪(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2), w⟫ •
          (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) •
          ∫ t in Set.Ioc (0 : ℝ) 1,
            (1 - t) • a2Symbol a j k (p.1 - (t * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)) • w, η) := by
    refine continuous_of_dominated (bound := fun w ↦ C2 * (‖w‖ ^ 2 * ‖friedrichsKernel n w‖))
      (fun η ↦ ?_) (fun η ↦ .of_forall fun w ↦ ?_) (hint_ker2.const_mul C2) (.of_forall fun w ↦ ?_)
    · have h1 : Continuous fun w : CoordinateSpace n ↦
          (𝐞 ⟪(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2), w⟫ : ℂ) := by
        simp_rw [Real.fourierChar_apply]
        fun_prop
      have h2 : Continuous fun w : CoordinateSpace n ↦
          ∫ t in Set.Ioc (0 : ℝ) 1,
            (1 - t) • a2Symbol a j k (p.1 - (t * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)) • w, η) := by
        refine continuous_of_dominated (bound := fun _ ↦ C2)
          (fun w ↦ (by fun_prop : Continuous fun t : ℝ ↦
            (1 - t) • a2Symbol a j k
              (p.1 - (t * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)) • w, η)).aestronglyMeasurable)
          (fun w ↦ (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (.of_forall fun t ↦ by fun_prop)
        rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
        calc (1 - t) * ‖a2Symbol a j k _‖ ≤ 1 * C2 :=
              mul_le_mul (by linarith [ht.1]) (hC2' _ _) (norm_nonneg _) zero_le_one
          _ = C2 := one_mul _
      have h3 : Continuous fun w : CoordinateSpace n ↦
          (𝐞 ⟪(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2), w⟫ •
            (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) := by
        have hproj_j : Continuous fun w : CoordinateSpace n ↦ w j :=
          (EuclideanSpace.proj j).continuous
        have hproj_k : Continuous fun w : CoordinateSpace n ↦ w k :=
          (EuclideanSpace.proj k).continuous
        have hker : Continuous fun w : CoordinateSpace n ↦ friedrichsKernel n w :=
          (friedrichsKernel n).continuous
        simp_rw [Circle.smul_def, smul_eq_mul]
        fun_prop
      exact (h3.smul h2).aestronglyMeasurable
    · rw [norm_smul, Circle.norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hwj : |w j| ≤ ‖w‖ := PiLp.norm_apply_le w j
      have hwk : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
      have hI : ‖∫ t in Set.Ioc (0 : ℝ) 1,
            (1 - t) • a2Symbol a j k (p.1 - (t * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)) • w, η)‖ ≤ C2 := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hle : ∫ t in Set.Ioc (0 : ℝ) 1,
              ‖(1 - t) • a2Symbol a j k (p.1 - (t * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)) • w, η)‖ ≤
            ∫ _ in Set.Ioc (0 : ℝ) 1, C2 := by
          refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun t ht ↦ ?_
          · exact ((by fun_prop : Continuous fun t : ℝ ↦
              ‖(1 - t) • a2Symbol a j k
                (p.1 - (t * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)) • w, η)‖).continuousOn.integrableOn_Icc
              ).mono_set Set.Ioc_subset_Icc_self
          · rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
            calc (1 - t) * ‖a2Symbol a j k _‖ ≤ 1 * C2 :=
                  mul_le_mul (by linarith [ht.1]) (hC2' _ _) (norm_nonneg _) zero_le_one
              _ = C2 := one_mul _
        refine hle.trans_eq ?_; simp
      calc |w j| * |w k| * ‖friedrichsKernel n w‖ *
              ‖∫ t in Set.Ioc (0 : ℝ) 1,
                (1 - t) • a2Symbol a j k (p.1 - (t * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)) • w, η)‖
          ≤ ‖w‖ * ‖w‖ * ‖friedrichsKernel n w‖ * C2 := by gcongr
        _ = C2 * (‖w‖ ^ 2 * ‖friedrichsKernel n w‖) := by ring
    · have h1 : Continuous fun η : CoordinateSpace n ↦
          (𝐞 ⟪(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2), w⟫ : ℂ) := by
        simp_rw [Real.fourierChar_apply]
        fun_prop
      have h3 : Continuous fun η : CoordinateSpace n ↦
          (𝐞 ⟪(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2), w⟫ •
            (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) := by
        simp_rw [Circle.smul_def, smul_eq_mul]
        fun_prop
      exact h3.smul (hcont_t w)
  have hcont : Continuous fun η : CoordinateSpace n ↦ t2SliceTerm a j k η p :=
    (((continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦
      Or.inl (one_add_norm_sq_pos'' η).ne').mul
        ((friedrichsMollifier n).continuous.comp hθ)).smul hcont_w
  exact integrable_of_continuous_of_mollifier_zero hcont p.2 fun η h0 ↦ by simp [t2SliceTerm, h0]

/-- Global spatial Taylor decomposition of `friedrichsSymbol a - a` into its `T₀ - a`, `T₁`, and
`T₂` integral pieces. -/
theorem friedrichsSymbol_sub_eq_decomposition [CompleteSpace W]
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) (p : CoordinateSpace n × CoordinateSpace n) :
    friedrichsSymbol a p - a p =
      ((∫ η : CoordinateSpace n, t0Slice a η p) - a p) +
        (-(2 * π * Complex.I)⁻¹) • (∑ j : Fin n, ∫ η : CoordinateSpace n, t1SliceTerm a j η p) +
        ∑ j : Fin n, ∑ k : Fin n, ∫ η : CoordinateSpace n, t2SliceTerm a j k η p := by
  have h0 := integrable_t0Slice ha p
  have h1 : Integrable (fun η : CoordinateSpace n ↦
      (-(2 * π * Complex.I)⁻¹) • ∑ j : Fin n, t1SliceTerm a j η p) volume := by
    simpa [Pi.smul_def] using
      (integrable_finsetSum Finset.univ fun j _ ↦ integrable_t1SliceTerm ha j p).smul
        (-(2 * π * Complex.I)⁻¹)
  have h01 : Integrable (fun η : CoordinateSpace n ↦
      t0Slice a η p + (-(2 * π * Complex.I)⁻¹) • ∑ j : Fin n, t1SliceTerm a j η p) volume :=
    h0.add h1
  have h2 : Integrable (fun η : CoordinateSpace n ↦
      ∑ j : Fin n, ∑ k : Fin n, t2SliceTerm a j k η p) volume :=
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ integrable_t2SliceTerm ha j k p
  rw [friedrichsSymbol_def]
  have hfun : (fun η : CoordinateSpace n ↦ friedrichsSlice a η p) =
      fun η ↦ (t0Slice a η p + (-(2 * π * Complex.I)⁻¹) • ∑ j : Fin n, t1SliceTerm a j η p) +
        ∑ j : Fin n, ∑ k : Fin n, t2SliceTerm a j k η p := by
    ext1 η; exact friedrichsSlice_eq_decomposition ha η p
  rw [hfun, integral_add h01 h2, integral_add h0 h1, integral_smul,
    integral_finsetSum Finset.univ fun j _ ↦ integrable_t1SliceTerm ha j p,
    integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ integrable_t2SliceTerm ha j k p]
  have h2sum : ∀ j : Fin n,
      ∫ η : CoordinateSpace n, ∑ k : Fin n, t2SliceTerm a j k η p =
        ∑ k : Fin n, ∫ η : CoordinateSpace n, t2SliceTerm a j k η p := fun j ↦
    integral_finsetSum Finset.univ fun k _ ↦ integrable_t2SliceTerm ha j k p
  simp_rw [h2sum]
  abel

end SpatialTaylorDecomposition

end TauCeti.Symbol
