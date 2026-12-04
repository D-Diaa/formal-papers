/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.CircularUnitary.ToeplitzCumulants
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.AddCircle

import PaperLib.Analysis.Fourier.Summability.PeriodicSmooth
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Soshnikov's Szegő–Central Limit Cumulant Theorems on `U(N)`

This module establishes Soshnikov's exact finite-`N` Fourier cumulant formulas, `O(1/N)` Strong
Szegő variance remainder bound, uniform `O(N)` higher-order cumulant bounds (`C¹` / `ℓ¹`), and
unnormalized Central Limit Theorem cumulant vanishing (`κ_ℓ → 0` for `ℓ ≥ 3`) for smooth periodic
linear eigenvalue statistics `∑ j : Fin N, F (θ j)` on the unitary group `U(N)` under the Weyl
integration measure `TauCeti.unitaryWeylMeasure N` (from
`PaperLib.RepresentationTheory.ClassicalGroups.UnitaryWeylIntegration`).

## Main declarations

* **Zero-sum multi-frequency majorants and multilinear expansion**:
  `PaperLib.ProbabilityTheory.summable_zeroSum_majorant_of_fourier`,
  `PaperLib.ProbabilityTheory.jointCumulantℂ_sum_eq_tsum_fourier`.
* **First, second, and higher-order Soshnikov cumulant theorems**:
  `PaperLib.ProbabilityTheory.soshnikov_cumulant_one_complex`,
  `PaperLib.ProbabilityTheory.soshnikov_cumulant_one`,
  `PaperLib.ProbabilityTheory.soshnikov_cumulant_two`,
  `PaperLib.ProbabilityTheory.soshnikov_cumulant_two_tail_bound`,
  `PaperLib.ProbabilityTheory.soshnikov_cumulant_ge_three`,
  `PaperLib.ProbabilityTheory.soshnikov_cumulant_ge_three_contDiff`,
  `PaperLib.ProbabilityTheory.tendsto_soshnikov_cumulant_ge_three`,
  `PaperLib.ProbabilityTheory.tendsto_soshnikov_cumulant_ge_three_contDiff`.
-/

public section

open MeasureTheory Finset Filter
open scoped Real ENNReal

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory
open PaperLib.Fourier

/-! ### 1. Zero-Sum Multi-Frequency Majorants and Multilinear Cumulant Expansion -/

section MultiLinearCumulants

private theorem prod_norm_le_pow {ι : Type*} (s : Finset ι) {f : ι → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∏ i ∈ s, f i‖ ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, norm_mul, Finset.card_insert_of_notMem hx, pow_succ']
    exact mul_le_mul (hf x (Finset.mem_insert_self x s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (norm_nonneg _) hB

private theorem summable_pi_norm_of_summable {β : Type*} {ℓ : ℕ} {c : Fin ℓ → β → ℂ}
    (hc : ∀ i : Fin ℓ, Summable (c i)) :
    Summable fun k : Fin ℓ → β ↦ ∏ i : Fin ℓ, ‖c i (k i)‖ := by
  induction ℓ with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    let e : (Fin (n + 1) → β) ≃ β × (Fin n → β) :=
      (Fin.consEquiv fun _ : Fin (n + 1) ↦ β).symm
    refine e.symm.summable_iff.mp ?_
    have h0 : Summable fun m : β ↦ ‖c 0 m‖ := (hc 0).norm
    have hrest : Summable fun k' : Fin n → β ↦ ∏ i : Fin n, ‖c i.succ (k' i)‖ :=
      ih fun i ↦ hc i.succ
    have hprod := Summable.mul_of_nonneg h0 hrest (fun _ ↦ norm_nonneg _)
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    refine hprod.congr fun p ↦ ?_
    dsimp only [Function.comp_apply, e, Fin.consEquiv, Equiv.symm_symm, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp

private theorem prod_tsum_fin_of_summable_norm {β : Type*} {ℓ : ℕ} {f : Fin ℓ → β → ℂ}
    (hf : ∀ i : Fin ℓ, Summable fun m : β ↦ ‖f i m‖) :
    (∏ i : Fin ℓ, ∑' m : β, f i m) = ∑' k : Fin ℓ → β, ∏ i : Fin ℓ, f i (k i) := by
  induction ℓ with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, tsum_fintype]
    simp
  | succ n ih =>
    let e : (Fin (n + 1) → β) ≃ β × (Fin n → β) :=
      (Fin.consEquiv fun _ : Fin (n + 1) ↦ β).symm
    have hrest_norm : Summable fun k' : Fin n → β ↦ ‖∏ i : Fin n, f i.succ (k' i)‖ := by
      simp_rw [norm_prod]
      exact summable_pi_norm_of_summable fun i ↦ (hf i.succ).of_norm
    rw [Fin.prod_univ_succ, ih fun i ↦ hf i.succ,
      tsum_mul_tsum_of_summable_norm (hf 0) hrest_norm, ← e.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    dsimp only [Function.comp_apply, e, Fin.consEquiv, Equiv.symm_symm, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    rfl

private theorem prod_tsum_finset_of_summable_norm {ι β : Type*} (I : Finset ι) {f : ι → β → ℂ}
    (hf : ∀ i ∈ I, Summable fun m : β ↦ ‖f i m‖) :
    (∏ i ∈ I, ∑' m : β, f i m) = ∑' k : I → β, ∏ i : I, f i.1 (k i) := by
  classical
  let e : (I → β) ≃ (Fin I.card → β) :=
    Equiv.piCongrLeft' (fun _ ↦ β) (Finset.equivFin I)
  have h1 : (∏ i ∈ I, ∑' m : β, f i m) =
      ∏ r : Fin I.card, ∑' m : β, f ((Finset.equivFin I).symm r).1 m := by
    rw [← Finset.prod_attach I]
    exact Fintype.prod_equiv (Finset.equivFin I) _ _ fun i ↦ by simp
  rw [h1, prod_tsum_fin_of_summable_norm fun r ↦ hf _ ((Finset.equivFin I).symm r).2,
    ← e.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  dsimp only [Function.comp_apply, e]
  exact (Fintype.prod_equiv (Finset.equivFin I) _ _ fun i ↦ by simp [Equiv.piCongrLeft']).symm

/-- Summability of the product Fourier-norm majorant `∏ i, ‖c_i(k_i)‖` restricted to the
zero-sum hyperplane `∑ i, k_i = 0`. -/
theorem summable_zeroSum_majorant_of_fourier {ℓ : ℕ} {c : Fin ℓ → ℤ → ℂ}
    (hc : ∀ i : Fin ℓ, Summable (c i)) :
    Summable fun k : {k : Fin ℓ → ℤ // ∑ i : Fin ℓ, k i = 0} ↦ ∏ i : Fin ℓ, ‖c i (k.1 i)‖ :=
  (summable_pi_norm_of_summable hc).subtype _

private theorem hasSum_unitaryPowerSum_of_fourier (N : ℕ) {f : ℝ → ℂ} {c : ℤ → ℂ}
    (hf : ∀ t : ℝ, HasSum (fun k : ℤ ↦ c k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) (f t))
    (θ : Fin N → ℝ) :
    HasSum (fun k : ℤ ↦ c k * unitaryPowerSum N k θ) (∑ j : Fin N, f (θ j)) := by
  have hsum := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) ↦ hf (θ j)
  refine hsum.congr_fun fun k ↦ ?_
  rw [unitaryPowerSum_def, Finset.mul_sum]

private theorem summable_finset_pi_norm {ι : Type*} (I : Finset ι) {c : ι → ℤ → ℂ}
    (hc : ∀ i ∈ I, Summable (c i)) :
    Summable fun k : I → ℤ ↦ ∏ i : I, ‖c i.1 (k i)‖ := by
  classical
  let e : (I → ℤ) ≃ (Fin I.card → ℤ) :=
    Equiv.piCongrLeft' (fun _ ↦ ℤ) (Finset.equivFin I)
  refine e.symm.summable_iff.mp ?_
  let c' : Fin I.card → ℤ → ℂ := fun r ↦ c ((Finset.equivFin I).symm r).1
  have hc' : ∀ r : Fin I.card, Summable (c' r) := fun r ↦
    hc _ ((Finset.equivFin I).symm r).2
  refine (summable_pi_norm_of_summable hc').congr fun k ↦ ?_
  dsimp only [Function.comp_apply, e]
  exact (Fintype.prod_equiv (Finset.equivFin I) _ _ fun i ↦ by simp [c', Equiv.piCongrLeft']).symm

private theorem norm_prod_unitaryPowerSum_le (N : ℕ) {ι : Type*} (s : Finset ι) (k : ι → ℤ)
    (θ : Fin N → ℝ) :
    ‖∏ i ∈ s, unitaryPowerSum N (k i) θ‖ ≤ (N : ℝ) ^ s.card := by
  refine prod_norm_le_pow s (Nat.cast_nonneg N) fun i _ ↦ ?_
  rw [unitaryPowerSum_def]
  calc ‖∑ j : Fin N, Complex.exp (Complex.I * ((k i : ℤ) : ℂ) * (θ j : ℂ))‖
      ≤ ∑ j : Fin N, ‖Complex.exp (Complex.I * ((k i : ℤ) : ℂ) * (θ j : ℂ))‖ := norm_sum_le _ _
    _ = (N : ℝ) := by
        have h1 : ∀ j : Fin N,
            ‖Complex.exp (Complex.I * ((k i : ℤ) : ℂ) * (θ j : ℂ))‖ = 1 := fun j ↦ by
          rw [show Complex.I * ((k i : ℤ) : ℂ) * (θ j : ℂ) =
            (((k i : ℝ) * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        simp [h1]

private theorem integral_prod_sum_eq_tsum_fourier {ι : Type*} (N : ℕ) (I : Finset ι)
    {F : ι → ℝ → ℂ} {c : ι → ℤ → ℂ} (hc : ∀ i ∈ I, Summable (c i))
    (hF : ∀ i ∈ I, ∀ t : ℝ,
      HasSum (fun k : ℤ ↦ c i k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) (F i t)) :
    ∫ θ : Fin N → ℝ, (∏ i ∈ I, ∑ j : Fin N, F i (θ j)) ∂(TauCeti.unitaryWeylMeasure N) =
      ∑' k : I → ℤ, (∏ i : I, c i.1 (k i)) *
        ∫ θ : Fin N → ℝ, (∏ i : I, unitaryPowerSum N (k i) θ)
          ∂(TauCeti.unitaryWeylMeasure N) := by
  classical
  have hpt : ∀ θ : Fin N → ℝ,
      (∏ i ∈ I, ∑ j : Fin N, F i (θ j)) =
        ∑' k : I → ℤ, (∏ i : I, c i.1 (k i)) * (∏ i : I, unitaryPowerSum N (k i) θ) := by
    intro θ
    have hhas : ∀ i ∈ I, HasSum (fun m : ℤ ↦ c i m * unitaryPowerSum N m θ)
        (∑ j : Fin N, F i (θ j)) := fun i hi ↦
      hasSum_unitaryPowerSum_of_fourier N (hF i hi) θ
    have hsum_norm : ∀ i ∈ I, Summable fun m : ℤ ↦ ‖c i m * unitaryPowerSum N m θ‖ :=
      fun i hi ↦ (hhas i hi).summable.norm
    have hprod_tsum : (∏ i ∈ I, ∑ j : Fin N, F i (θ j)) =
        ∏ i ∈ I, ∑' m : ℤ, c i m * unitaryPowerSum N m θ :=
      Finset.prod_congr rfl fun i hi ↦ (hhas i hi).tsum_eq.symm
    rw [hprod_tsum, prod_tsum_finset_of_summable_norm I hsum_norm]
    refine tsum_congr fun k ↦ ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hpt]
  have hmeas : ∀ k : I → ℤ, AEStronglyMeasurable
      (fun θ : Fin N → ℝ ↦ (∏ i : I, c i.1 (k i)) * (∏ i : I, unitaryPowerSum N (k i) θ))
      (TauCeti.unitaryWeylMeasure N) := fun k ↦ by
    have hcont : Continuous
        (fun θ : Fin N → ℝ ↦ (∏ i : I, c i.1 (k i)) * (∏ i : I, unitaryPowerSum N (k i) θ)) := by
      simp_rw [unitaryPowerSum_def]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hbound_term : ∀ (k : I → ℤ) (θ : Fin N → ℝ),
      ‖(∏ i : I, c i.1 (k i)) * (∏ i : I, unitaryPowerSum N (k i) θ)‖ ≤
        (∏ i : I, ‖c i.1 (k i)‖) * ((N : ℝ) ^ I.card) := fun k θ ↦ by
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    simpa using norm_prod_unitaryPowerSum_le N Finset.univ k θ
  have hfin : (∑' k : I → ℤ, ∫⁻ θ : Fin N → ℝ,
      ‖(∏ i : I, c i.1 (k i)) * (∏ i : I, unitaryPowerSum N (k i) θ)‖ₑ
      ∂(TauCeti.unitaryWeylMeasure N)) ≠ ∞ := by
    have hmaj_sum : Summable fun k : I → ℤ ↦
        (∏ i : I, ‖c i.1 (k i)‖) * ((N : ℝ) ^ I.card) :=
      (summable_finset_pi_norm I hc).mul_right _
    have hle : ∀ k : I → ℤ,
        (∫⁻ θ : Fin N → ℝ, ‖(∏ i : I, c i.1 (k i)) * (∏ i : I, unitaryPowerSum N (k i) θ)‖ₑ
          ∂(TauCeti.unitaryWeylMeasure N)) ≤
          ENNReal.ofReal ((∏ i : I, ‖c i.1 (k i)‖) * ((N : ℝ) ^ I.card)) := fun k ↦ by
      calc (∫⁻ θ : Fin N → ℝ, ‖(∏ i : I, c i.1 (k i)) * (∏ i : I, unitaryPowerSum N (k i) θ)‖ₑ
              ∂(TauCeti.unitaryWeylMeasure N))
          ≤ ∫⁻ _θ : Fin N → ℝ, ENNReal.ofReal ((∏ i : I, ‖c i.1 (k i)‖) * ((N : ℝ) ^ I.card))
              ∂(TauCeti.unitaryWeylMeasure N) := by
            refine lintegral_mono fun θ ↦ ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hbound_term k θ)
        _ = ENNReal.ofReal ((∏ i : I, ‖c i.1 (k i)‖) * ((N : ℝ) ^ I.card)) := by simp
    have htop : (∑' k : I → ℤ,
        ENNReal.ofReal ((∏ i : I, ‖c i.1 (k i)‖) * ((N : ℝ) ^ I.card))) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hmaj_sum]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htop (tsum_le_tsum hle)
  rw [MeasureTheory.integral_tsum hmeas hfin]
  refine tsum_congr fun k ↦ ?_
  rw [integral_const_mul]

private theorem norm_integral_prod_unitaryPowerSum_le (N : ℕ) {ι : Type*} (I : Finset ι)
    (k : I → ℤ) :
    ‖∫ θ : Fin N → ℝ, (∏ i : I, unitaryPowerSum N (k i) θ) ∂(TauCeti.unitaryWeylMeasure N)‖ ≤
      (N : ℝ) ^ I.card := by
  calc ‖∫ θ : Fin N → ℝ, (∏ i : I, unitaryPowerSum N (k i) θ) ∂(TauCeti.unitaryWeylMeasure N)‖
      ≤ ∫ θ : Fin N → ℝ, ‖∏ i : I, unitaryPowerSum N (k i) θ‖ ∂(TauCeti.unitaryWeylMeasure N) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _θ : Fin N → ℝ, (N : ℝ) ^ I.card ∂(TauCeti.unitaryWeylMeasure N) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun θ ↦ ?_)
        simpa using norm_prod_unitaryPowerSum_le N Finset.univ k θ
    _ = (N : ℝ) ^ I.card := by simp

private def partitionZeroExtEquiv {ℓ : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin ℓ))) :
    {κ : P.parts → (Fin ℓ → ℤ) // ∀ (B : P.parts) (i : Fin ℓ), i ∉ B.1 → κ B i = 0} ≃
      (Fin ℓ → ℤ) where
  toFun κ i := ∑ B : P.parts, κ.1 B i
  invFun k := ⟨fun B i ↦ if i ∈ B.1 then k i else 0, fun B i hi ↦ by simp [hi]⟩
  left_inv κ := by
    ext ⟨B₀, hB₀⟩ i
    by_cases hi : i ∈ B₀
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨B₀, hB₀⟩]
      · intro B _ hBne
        have hdisj : Disjoint B.1 B₀ := P.disjoint B.2 hB₀ (fun h ↦ hBne (Subtype.ext h))
        exact κ.2 B i (Finset.disjoint_right.mp hdisj hi)
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · simp [hi, κ.2 ⟨B₀, hB₀⟩ i hi]
  right_inv k := by
    funext i
    have hi : i ∈ P.parts.sup id := by rw [P.sup_parts]; exact Finset.mem_univ i
    obtain ⟨B₀, hB₀, hiB₀⟩ := Finset.mem_sup.mp hi
    dsimp only
    rw [Finset.sum_eq_single ⟨B₀, hB₀⟩]
    · simp only [id_eq] at hiB₀; simp [hiB₀]
    · intro B _ hBne
      have hdisj : Disjoint B.1 B₀ := P.disjoint B.2 hB₀ (fun h ↦ hBne (Subtype.ext h))
      simp only [id_eq] at hiB₀
      simp [Finset.disjoint_right.mp hdisj hiB₀]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))

private theorem prod_partition_eq_prod_univ {ℓ : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin ℓ))) (g : Fin ℓ → ℂ) :
    (∏ B : P.parts, ∏ i : B.1, g i.1) = ∏ i : Fin ℓ, g i := by
  classical
  have h1 : (∏ B : P.parts, ∏ i : B.1, g i.1) = ∏ B ∈ P.parts, ∏ i ∈ B, g i := by
    rw [← Finset.prod_attach P.parts]
    exact Finset.prod_congr rfl fun B _ ↦ Finset.prod_attach B.1 g
  have hsup : P.parts.biUnion id = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, id_eq, iff_true]
    have hx : x ∈ P.parts.sup id := by rw [P.sup_parts]; exact Finset.mem_univ x
    exact Finset.mem_sup.mp hx
  have h1' : (∏ B : P.parts, ∏ i : B.1, g i.1) = ∏ B ∈ P.parts, ∏ i ∈ id B, g i := h1
  rw [h1', ← Finset.prod_biUnion (t := id) P.disjoint, hsup]

/-- **Multilinear Fourier cumulant expansion** on `U(N)`: for any family of functions
`F i : ℝ → ℂ` with absolutely summable Fourier expansions `F i t = ∑' k, c i k * exp(i k t)`,
the joint cumulant of `(∑ j, F i (θ j))_{i : Fin ℓ}` equals the zero-sum series
`∑' k : {k : Fin ℓ → ℤ // ∑ i, k i = 0}, (∏ i, c i (k.1 i)) * jointCumulantℂ ...`. -/
theorem jointCumulantℂ_sum_eq_tsum_fourier {ℓ : ℕ} (N : ℕ)
    {F : Fin ℓ → ℝ → ℂ} {c : Fin ℓ → ℤ → ℂ} (hc : ∀ i : Fin ℓ, Summable (c i))
    (hF : ∀ i : Fin ℓ, ∀ t : ℝ,
      HasSum (fun k : ℤ ↦ c i k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) (F i t)) :
    jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
      (fun i θ ↦ ∑ j : Fin N, F i (θ j)) (TauCeti.unitaryWeylMeasure N) =
      ∑' k : {k : Fin ℓ → ℤ // ∑ i : Fin ℓ, k i = 0},
        (∏ i : Fin ℓ, c i (k.1 i)) *
          jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
            (fun i θ ↦ unitaryPowerSum N (k.1 i) θ) (TauCeti.unitaryWeylMeasure N) := by
  classical
  let S : Finset (Fin ℓ) := Finset.univ
  have hpart_prod : ∀ P : Finpartition S,
      (∏ B ∈ P.parts, ∫ θ : Fin N → ℝ, (∏ i ∈ B, ∑ j : Fin N, F i (θ j))
        ∂(TauCeti.unitaryWeylMeasure N)) =
      ∑' k : Fin ℓ → ℤ, (∏ i : Fin ℓ, c i (k i)) *
        ∏ B ∈ P.parts, ∫ θ : Fin N → ℝ, (∏ i ∈ B, unitaryPowerSum N (k i) θ)
          ∂(TauCeti.unitaryWeylMeasure N) := by
    intro P
    let gB : Finset (Fin ℓ) → (Fin ℓ → ℤ) → ℂ := fun B k ↦
      if ∀ i ∉ B, k i = 0 then
        (∏ i ∈ B, c i (k i)) * ∫ θ : Fin N → ℝ, (∏ i ∈ B, unitaryPowerSum N (k i) θ)
          ∂(TauCeti.unitaryWeylMeasure N)
      else 0
    let eB (B : Finset (Fin ℓ)) : (B → ℤ) ≃ {k : Fin ℓ → ℤ // ∀ i ∉ B, k i = 0} :=
      { toFun := fun kB ↦ ⟨fun i ↦ if h : i ∈ B then kB ⟨i, h⟩ else 0, fun i hi ↦ by simp [hi]⟩
        invFun := fun k i ↦ k.1 i.1
        left_inv := fun kB ↦ by funext ⟨i, hi⟩; simp [hi]
        right_inv := fun k ↦ by
          ext i; dsimp only; split_ifs with hi
          · rfl
          · exact (k.2 i hi).symm }
    have hgB_eq : ∀ B ∈ P.parts,
        (∫ θ : Fin N → ℝ, (∏ i ∈ B, ∑ j : Fin N, F i (θ j)) ∂(TauCeti.unitaryWeylMeasure N)) =
          ∑' k : Fin ℓ → ℤ, gB B k := fun B _ ↦ by
      rw [integral_prod_sum_eq_tsum_fourier N B (fun i _ ↦ hc i) (fun i _ ↦ hF i)]
      have h_eq : ∀ kB : B → ℤ,
          (∏ i : B, c i.1 (kB i)) * ∫ θ : Fin N → ℝ, (∏ i : B, unitaryPowerSum N (kB i) θ)
            ∂(TauCeti.unitaryWeylMeasure N) = gB B (eB B kB).1 := fun kB ↦ by
        dsimp only [gB, eB]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun i hi ↦ by simp [hi]) h]
        congr 1
        · rw [← Finset.prod_coe_sort B]
          exact Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
        · congr 1; funext θ
          rw [← Finset.prod_coe_sort B]
          exact Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
      simp_rw [h_eq]
      refine ((eB B).tsum_eq fun k : {k : Fin ℓ → ℤ // ∀ i ∉ B, k i = 0} ↦ gB B k.1).trans ?_
      refine tsum_subtype_eq_of_support_subset (s := {k : Fin ℓ → ℤ | ∀ i ∉ B, k i = 0}) ?_
      intro k hk
      simp only [Function.mem_support, ne_eq, gB] at hk
      by_contra hnot
      exact hk (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
    have hgB_norm : ∀ B ∈ P.parts, Summable fun k : Fin ℓ → ℤ ↦ ‖gB B k‖ := fun B _ ↦ by
      have hsub_sum : Summable fun k : {k : Fin ℓ → ℤ // ∀ i ∉ B, k i = 0} ↦ ‖gB B k.1‖ := by
        rw [← (eB B).summable_iff]
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun kB ↦ ?_)
          ((summable_finset_pi_norm B fun i _ ↦ hc i).mul_right ((N : ℝ) ^ B.card))
        dsimp only [Function.comp_apply, gB, eB, Equiv.coe_fn_mk]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (fun i hi ↦ by simp [hi]) h), norm_mul,
          ← Finset.prod_attach B, norm_prod]
        have h1 : (∏ x ∈ B.attach, ‖c x.1 (if h : x.1 ∈ B then kB ⟨x.1, h⟩ else 0)‖) =
            ∏ x ∈ B.attach, ‖c x.1 (kB x)‖ :=
          Finset.prod_congr rfl fun x _ ↦ by simp [x.2]
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        have h2 : (fun θ : Fin N → ℝ ↦ ∏ i ∈ B, unitaryPowerSum N
            (if h : i ∈ B then kB ⟨i, h⟩ else 0) θ) =
            fun θ ↦ ∏ x : B, unitaryPowerSum N (kB x) θ := by
          funext θ; rw [← Finset.prod_attach B]
          exact Finset.prod_congr rfl fun x _ ↦ by simp [x.2]
        rw [h2]
        exact norm_integral_prod_unitaryPowerSum_le N B kB
      refine ((summable_subtype_iff_indicator (s := {k : Fin ℓ → ℤ | ∀ i ∉ B, k i = 0})
        (f := fun k : Fin ℓ → ℤ ↦ ‖gB B k‖)).mp hsub_sum).congr fun k ↦ ?_
      by_cases hk : ∀ i ∉ B, k i = 0
      · rw [Set.indicator_of_mem hk]
      · rw [Set.indicator_of_notMem hk]; dsimp only [gB]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, norm_zero]
    rw [Finset.prod_congr rfl hgB_eq, prod_tsum_finset_of_summable_norm P.parts hgB_norm]
    refine (tsum_subtype_eq_of_support_subset (s := {κ : P.parts → (Fin ℓ → ℤ) |
        ∀ (B : P.parts) (i : Fin ℓ), i ∉ B.1 → κ B i = 0}) ?_).symm.trans ?_
    · intro κ hκ
      simp only [Function.mem_support, ne_eq] at hκ
      by_contra hnot
      obtain ⟨B, hnot⟩ := Classical.not_forall.mp hnot
      obtain ⟨i, hnot⟩ := Classical.not_forall.mp hnot
      obtain ⟨hi, hne⟩ := Classical.not_imp.mp hnot
      apply hκ
      refine Finset.prod_eq_zero (Finset.mem_univ B) ?_
      dsimp only [gB]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (h i hi) hne]
    · have h_int : ∀ κ : {κ : P.parts → (Fin ℓ → ℤ) //
          ∀ (B : P.parts) (i : Fin ℓ), i ∉ B.1 → κ B i = 0},
          (∏ B : P.parts, gB B.1 (κ.1 B)) =
            (∏ i : Fin ℓ, c i ((partitionZeroExtEquiv P) κ i)) *
              ∏ B ∈ P.parts, ∫ θ : Fin N → ℝ,
                (∏ i ∈ B, unitaryPowerSum N ((partitionZeroExtEquiv P) κ i) θ)
                  ∂(TauCeti.unitaryWeylMeasure N) := fun κ ↦ by
        let k : Fin ℓ → ℤ := (partitionZeroExtEquiv P) κ
        have hk_eq : ∀ (B : P.parts) (i : Fin ℓ), i ∈ B.1 → κ.1 B i = k i := fun B i hi ↦ by
          dsimp only [k, partitionZeroExtEquiv, Equiv.coe_fn_mk]
          rw [Finset.sum_eq_single B]
          · intro B' _ hBne
            have hdisj : Disjoint B'.1 B.1 := P.disjoint B'.2 B.2 (fun h ↦ hBne (Subtype.ext h))
            exact κ.2 B' i (Finset.disjoint_right.mp hdisj hi)
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        have hif : ∀ B : P.parts, gB B.1 (κ.1 B) =
            (∏ i ∈ B.1, c i (k i)) *
              ∫ θ : Fin N → ℝ, (∏ i ∈ B.1, unitaryPowerSum N (k i) θ)
                ∂(TauCeti.unitaryWeylMeasure N) := fun B ↦ by
          dsimp only [gB]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (κ.2 B) h)]
          congr 1
          · exact Finset.prod_congr rfl fun i hi ↦ by rw [hk_eq B i hi]
          · congr 1; funext θ
            exact Finset.prod_congr rfl fun i hi ↦ by rw [hk_eq B i hi]
        simp_rw [hif, Finset.prod_mul_distrib,
          ← Finset.prod_coe_sort _ fun i : Fin ℓ ↦ c i (k i),
          prod_partition_eq_prod_univ P fun i ↦ c i (k i)]
        congr 1
        exact Finset.prod_coe_sort P.parts fun B ↦
          ∫ θ : Fin N → ℝ, (∏ i ∈ B, unitaryPowerSum N (k i) θ) ∂(TauCeti.unitaryWeylMeasure N)
      simp_rw [h_int]
      exact (partitionZeroExtEquiv P).tsum_eq
        (f := fun k : Fin ℓ → ℤ ↦ (∏ i : Fin ℓ, c i (k i)) * ∏ B ∈ P.parts,
          ∫ θ : Fin N → ℝ, (∏ i ∈ B, unitaryPowerSum N (k i) θ) ∂(TauCeti.unitaryWeylMeasure N))
  have hterm_summable : ∀ P : Finpartition S, Summable fun k : Fin ℓ → ℤ ↦
      ((-1 : ℂ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℂ)) *
        ((∏ i : Fin ℓ, c i (k i)) *
          ∏ B ∈ P.parts, ∫ θ : Fin N → ℝ, (∏ i ∈ B, unitaryPowerSum N (k i) θ)
            ∂(TauCeti.unitaryWeylMeasure N)) := fun P ↦ by
    refine Summable.mul_left _ ?_
    refine Summable.of_norm_bounded
      (g := fun k : Fin ℓ → ℤ ↦ (∏ i : Fin ℓ, ‖c i (k i)‖) * ((N : ℝ) ^ ℓ))
      ((summable_pi_norm_of_summable hc).mul_right _) fun k ↦ ?_
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    calc ‖∏ B ∈ P.parts, ∫ θ : Fin N → ℝ, (∏ i ∈ B, unitaryPowerSum N (k i) θ)
            ∂(TauCeti.unitaryWeylMeasure N)‖
        = ∏ B ∈ P.parts, ‖∫ θ : Fin N → ℝ, (∏ i ∈ B, unitaryPowerSum N (k i) θ)
            ∂(TauCeti.unitaryWeylMeasure N)‖ := norm_prod _ _
      _ ≤ ∏ B ∈ P.parts, ((N : ℝ) ^ B.card) := by
          have hB : ∀ B ∈ P.parts,
              ‖∫ θ : Fin N → ℝ, (∏ i ∈ B, unitaryPowerSum N (k i) θ)
                ∂(TauCeti.unitaryWeylMeasure N)‖ ≤ (N : ℝ) ^ B.card := fun B _ ↦ by
            have heq : (fun θ : Fin N → ℝ ↦ ∏ i ∈ B, unitaryPowerSum N (k i) θ) =
                fun θ ↦ ∏ i : B, unitaryPowerSum N (k i.1) θ := by
              funext θ; exact (Finset.prod_attach B _).symm
            rw [heq]
            exact norm_integral_prod_unitaryPowerSum_le N B (fun i : B ↦ k i.1)
          revert hB
          induction P.parts using Finset.induction_on with
          | empty => intro _; simp
          | @insert B s hBs ih =>
            intro hB
            rw [Finset.prod_insert hBs, Finset.prod_insert hBs]
            exact mul_le_mul (hB B (Finset.mem_insert_self B s))
              (ih fun B' hB' ↦ hB B' (Finset.mem_insert_of_mem hB'))
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              (pow_nonneg (Nat.cast_nonneg N) _)
      _ = (N : ℝ) ^ (∑ B ∈ P.parts, B.card) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = (N : ℝ) ^ ℓ := by
          have hcard : ∑ B ∈ P.parts, B.card = S.card := P.sum_card_parts
          rw [hcard, Finset.card_univ, Fintype.card_fin]
  have hfull : jointCumulantℂ S (fun i θ ↦ ∑ j : Fin N, F i (θ j)) (TauCeti.unitaryWeylMeasure N) =
      ∑' k : Fin ℓ → ℤ, (∏ i : Fin ℓ, c i (k i)) *
        jointCumulantℂ S (fun i θ ↦ unitaryPowerSum N (k i) θ) (TauCeti.unitaryWeylMeasure N) := by
    rw [jointCumulantℂ_def, setCumulantℂ_def]
    simp_rw [hpart_prod, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun P _ ↦ hterm_summable P]
    refine tsum_congr fun k ↦ ?_
    rw [jointCumulantℂ_def, setCumulantℂ_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    ring
  rw [hfull]
  refine (tsum_subtype_eq_of_support_subset (s := {k : Fin ℓ → ℤ | ∑ i : Fin ℓ, k i = 0}) ?_).symm
  intro k hk
  simp only [Function.mem_support, ne_eq] at hk
  change ∑ i : Fin ℓ, k i = 0
  by_contra hsum_ne
  apply hk
  rw [jointCumulantℂ_unitaryPowerSum_eq_zero_of_sum_ne_zero N S k hsum_ne, mul_zero]

end MultiLinearCumulants

/-! ### 2. Soshnikov's Szegő–Central Limit Cumulant Theorems -/

section SoshnikovTheorems

/-- **Soshnikov's first cumulant (expectation) formula** for complex-valued `2π`-periodic `C¹`
test functions on `U(N)`: `E[∑ j, F(θ j)] = N * c₀(F)`. -/
theorem soshnikov_cumulant_one_complex (N : ℕ) {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    (hper : Function.Periodic F (2 * Real.pi)) :
    jointCumulantℂ (Finset.univ : Finset (Fin 1))
      (fun _ θ ↦ ∑ j : Fin N, F (θ j)) (TauCeti.unitaryWeylMeasure N) =
      (N : ℂ) * fourierCoeffOn Real.two_pi_pos F 0 := by
  let c : Fin 1 → ℤ → ℂ := fun _ ↦ fourierCoeffOn Real.two_pi_pos F
  rw [jointCumulantℂ_sum_eq_tsum_fourier N (c := c)
    (fun _ ↦ summable_fourierCoeffOn_contDiff hF hper)
    (fun _ t ↦ hasSum_fourierCoeffOn_of_contDiff hF hper t)]
  let e : {k : Fin 1 → ℤ // ∑ i : Fin 1, k i = 0} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨fun _ ↦ 0, by simp⟩
      left_inv := fun k ↦ by
        ext i; fin_cases i; have h0 := k.2; simpa using h0.symm
      right_inv := fun _ ↦ rfl }
  have he : ∀ u : Unit, (e.symm u).1 = fun _ : Fin 1 ↦ 0 := fun _ ↦ rfl
  refine (e.symm.tsum_eq _).symm.trans ?_
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  simp_rw [he]
  simp only [c, Fin.prod_univ_one]
  have hk0 : jointCumulantℂ (Finset.univ : Finset (Fin 1))
      (fun _ θ ↦ unitaryPowerSum N 0 θ) (TauCeti.unitaryWeylMeasure N) = (N : ℂ) := by
    have hps0 : (fun (_ : Fin 1) (θ : Fin N → ℝ) ↦ unitaryPowerSum N 0 θ) =
        fun _ _ ↦ ((N : ℝ) : ℂ) := by
      funext _ θ; rw [unitaryPowerSum_def]; simp
    rw [hps0, jointCumulantℂ_def, show (Finset.univ : Finset (Fin 1)) = {0} by decide,
      setCumulantℂ_singleton]
    simp
  rw [hk0, mul_comm]

/-- **Soshnikov's first cumulant (expectation) formula** for real-valued `2π`-periodic `C¹`
test functions on `U(N)`: `E[∑ j, F(θ j)] = N * Re(c₀(F))`. -/
theorem soshnikov_cumulant_one (N : ℕ) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hper : Function.Periodic F (2 * Real.pi)) :
    (jointCumulantℂ (Finset.univ : Finset (Fin 1))
      (fun _ θ ↦ ∑ j : Fin N, (F (θ j) : ℂ)) (TauCeti.unitaryWeylMeasure N)).re =
      (N : ℝ) * (fourierCoeffOn Real.two_pi_pos (fun t ↦ (F t : ℂ)) 0).re := by
  have hFc : ContDiff ℝ 1 (fun t ↦ (F t : ℂ)) := Complex.ofRealCLM.contDiff.comp hF
  have hperc : Function.Periodic (fun t ↦ (F t : ℂ)) (2 * Real.pi) := fun t ↦ by
    simp [hper t]
  rw [soshnikov_cumulant_one_complex N hFc hperc, Complex.mul_re]
  simp

private theorem fourierCoeffOn_ofReal_neg {F : ℝ → ℝ} (hF : Continuous F) (k : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun t ↦ (F t : ℂ)) (-k) =
      starRingEnd ℂ (fourierCoeffOn Real.two_pi_pos (fun t ↦ (F t : ℂ)) k) := by
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, neg_neg,
    ← Complex.conjCLE_apply, Complex.conjCLE.map_smul, Complex.conjCLE_apply]
  congr 1
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ fourier (-k) (t : AddCircle (2 * Real.pi - 0)) • (F t : ℂ))
      volume 0 (2 * Real.pi) :=
    (((fourier (-k)).continuous.comp
      (AddCircle.continuous_mk' (2 * Real.pi - 0))).continuousOn.smul
      (Complex.continuous_ofReal.comp hF).continuousOn).intervalIntegrable
  have hconj := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hconj
  refine Eq.trans ?_ hconj
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal]
  congr 1
  simp only [fourier_coe_apply, ← Complex.exp_conj, map_div₀, map_mul, Complex.conj_ofReal,
    Complex.conj_I, map_intCast, Complex.conj_ofNat]
  congr 1; push_cast; ring

/-- **Soshnikov's exact finite-`N` variance (second cumulant) formula** for real-valued
`2π`-periodic `C¹` test functions on `U(N)`:
`Var(∑ j, F(θ j)) = ∑' k : ℤ, min |k| N * ‖c_k(F)‖^2`. -/
theorem soshnikov_cumulant_two (N : ℕ) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hper : Function.Periodic F (2 * Real.pi)) :
    jointCumulantℂ (Finset.univ : Finset (Fin 2))
      (fun _ θ ↦ ∑ j : Fin N, (F (θ j) : ℂ)) (TauCeti.unitaryWeylMeasure N) =
      ∑' k : ℤ, ((min k.natAbs N : ℕ) : ℂ) *
        ((‖fourierCoeffOn Real.two_pi_pos (fun t ↦ (F t : ℂ)) k‖ ^ 2 : ℝ) : ℂ) := by
  let Fc : ℝ → ℂ := fun t ↦ (F t : ℂ)
  have hFc : ContDiff ℝ 1 Fc := Complex.ofRealCLM.contDiff.comp hF
  have hperc : Function.Periodic Fc (2 * Real.pi) := fun t ↦ by simp [Fc, hper t]
  let c : Fin 2 → ℤ → ℂ := fun _ ↦ fourierCoeffOn Real.two_pi_pos Fc
  rw [jointCumulantℂ_sum_eq_tsum_fourier N (c := c)
    (fun _ ↦ summable_fourierCoeffOn_contDiff hFc hperc)
    (fun _ t ↦ hasSum_fourierCoeffOn_of_contDiff hFc hperc t)]
  let e : {k : Fin 2 → ℤ // ∑ i : Fin 2, k i = 0} ≃ ℤ :=
    { toFun := fun k ↦ k.1 0
      invFun := fun m ↦ ⟨fun i ↦ if i = 0 then m else -m, by simp [Fin.sum_univ_two]⟩
      left_inv := fun k ↦ by
        ext i; fin_cases i
        · rfl
        · have h0 := k.2; simp only [Fin.sum_univ_two] at h0; dsimp; omega
      right_inv := fun _ ↦ rfl }
  have he : ∀ m : ℤ, (e.symm m).1 = fun i : Fin 2 ↦ if i = 0 then m else -m := fun _ ↦ rfl
  refine (e.symm.tsum_eq _).symm.trans (tsum_congr fun m ↦ ?_)
  simp_rw [he]
  rw [Fin.prod_univ_two]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, c]
  rw [jointCumulantℂ_unitaryPowerSum_pair N m, fourierCoeffOn_ofReal_neg hF.continuous m,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  ring

/-- **Strong Szegő finite-`N` tail bound**: for `1 ≤ N` and any real-valued `2π`-periodic `C¹`
function `F`, the difference between the finite-`N` variance and the limiting Szegő `H^{1/2}`
variance `∑' k : ℤ, |k| * ‖c_k(F)‖^2` is bounded by `(1 / N) * ∑' k : ℤ, k^2 * ‖c_k(F)‖^2`. -/
theorem soshnikov_cumulant_two_tail_bound {N : ℕ} (hN : 1 ≤ N) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hper : Function.Periodic F (2 * Real.pi)) :
    ‖jointCumulantℂ (Finset.univ : Finset (Fin 2))
      (fun _ θ ↦ ∑ j : Fin N, (F (θ j) : ℂ)) (TauCeti.unitaryWeylMeasure N) -
      ∑' k : ℤ, ((k.natAbs : ℕ) : ℂ) *
        ((‖fourierCoeffOn Real.two_pi_pos (fun t ↦ (F t : ℂ)) k‖ ^ 2 : ℝ) : ℂ)‖ ≤
      (1 / (N : ℝ)) * ∑' k : ℤ,
        ((k.natAbs : ℝ) ^ 2) * ‖fourierCoeffOn Real.two_pi_pos (fun t ↦ (F t : ℂ)) k‖ ^ 2 := by
  let Fc : ℝ → ℂ := fun t ↦ (F t : ℂ)
  have hFc : ContDiff ℝ 1 Fc := Complex.ofRealCLM.contDiff.comp hF
  have hperc : Function.Periodic Fc (2 * Real.pi) := fun t ↦ by simp [Fc, hper t]
  let c := fourierCoeffOn Real.two_pi_pos Fc
  have hH1 : Summable fun k : ℤ ↦ ((k.natAbs : ℝ) ^ 2) * ‖c k‖ ^ 2 :=
    summable_natAbs_mul_sq_fourierCoeffOn hFc hperc
  have hHhalf : Summable fun k : ℤ ↦ ((k.natAbs : ℕ) : ℝ) * ‖c k‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hH1
    have hle : ((k.natAbs : ℕ) : ℝ) ≤ (k.natAbs : ℝ) ^ 2 := by
      rcases eq_or_ne k.natAbs 0 with h0 | hpos
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hpos)
        nlinarith
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hs1 : Summable fun k : ℤ ↦ ((min k.natAbs N : ℕ) : ℂ) * ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    refine Summable.of_norm_bounded (g := fun k : ℤ ↦ ((k.natAbs : ℕ) : ℝ) * ‖c k‖ ^ 2) hHhalf
      fun k ↦ ?_
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (sq_nonneg _)
  have hs2 : Summable fun k : ℤ ↦ ((k.natAbs : ℕ) : ℂ) * ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    refine Summable.of_norm_bounded (g := fun k : ℤ ↦ ((k.natAbs : ℕ) : ℝ) * ‖c k‖ ^ 2) hHhalf
      fun k ↦ ?_
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [soshnikov_cumulant_two N hF hper, ← hs1.tsum_sub hs2]
  have hterm_le : ∀ k : ℤ,
      ‖((min k.natAbs N : ℕ) : ℂ) * ((‖c k‖ ^ 2 : ℝ) : ℂ) -
        ((k.natAbs : ℕ) : ℂ) * ((‖c k‖ ^ 2 : ℝ) : ℂ)‖ ≤
        (1 / (N : ℝ)) * (((k.natAbs : ℝ) ^ 2) * ‖c k‖ ^ 2) := fun k ↦ by
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← neg_sub,
      norm_neg, ← Nat.cast_sub (min_le_left k.natAbs N), Complex.norm_natCast]
    by_cases hkN : k.natAbs ≤ N
    · have h0 : k.natAbs - min k.natAbs N = 0 := by omega
      simp only [h0, Nat.cast_zero, zero_mul]
      positivity
    · have hgt : N < k.natAbs := by omega
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hdiff_le : ((k.natAbs - min k.natAbs N : ℕ) : ℝ) ≤
          (1 / (N : ℝ)) * (k.natAbs : ℝ) ^ 2 := by
        have hsub_le : ((k.natAbs - min k.natAbs N : ℕ) : ℝ) ≤ (k.natAbs : ℝ) :=
          Nat.cast_le.mpr (Nat.sub_le _ _)
        have hN_le : (N : ℝ) ≤ (k.natAbs : ℝ) := Nat.cast_le.mpr hgt.le
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hNpos]
        calc ((k.natAbs - min k.natAbs N : ℕ) : ℝ) * (N : ℝ)
            ≤ (k.natAbs : ℝ) * (k.natAbs : ℝ) := by gcongr
          _ = (k.natAbs : ℝ) ^ 2 := (sq (k.natAbs : ℝ)).symm
      calc ((k.natAbs - min k.natAbs N : ℕ) : ℝ) * ‖c k‖ ^ 2
          ≤ ((1 / (N : ℝ)) * (k.natAbs : ℝ) ^ 2) * ‖c k‖ ^ 2 := by gcongr
        _ = (1 / (N : ℝ)) * (((k.natAbs : ℝ) ^ 2) * ‖c k‖ ^ 2) := by ring
  have hmaj_sum : Summable fun k : ℤ ↦ (1 / (N : ℝ)) * (((k.natAbs : ℝ) ^ 2) * ‖c k‖ ^ 2) :=
    hH1.mul_left _
  calc ‖∑' k : ℤ, (((min k.natAbs N : ℕ) : ℂ) * ((‖c k‖ ^ 2 : ℝ) : ℂ) -
          ((k.natAbs : ℕ) : ℂ) * ((‖c k‖ ^ 2 : ℝ) : ℂ))‖
      ≤ ∑' k : ℤ, ‖((min k.natAbs N : ℕ) : ℂ) * ((‖c k‖ ^ 2 : ℝ) : ℂ) -
          ((k.natAbs : ℕ) : ℂ) * ((‖c k‖ ^ 2 : ℝ) : ℂ)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj_sum)
    _ ≤ ∑' k : ℤ, (1 / (N : ℝ)) * (((k.natAbs : ℝ) ^ 2) * ‖c k‖ ^ 2) :=
        Summable.tsum_le_tsum hterm_le
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj_sum) hmaj_sum
    _ = (1 / (N : ℝ)) * ∑' k : ℤ, ((k.natAbs : ℝ) ^ 2) * ‖c k‖ ^ 2 := tsum_mul_left

/-- **Soshnikov's uniform `O(N)` higher-order cumulant growth bound (`ℓ ≥ 3`)** for absolutely
summable Fourier families: there exists `C ≥ 0` independent of `N` such that
`‖κ_ℓ(∑ j, F_1(θ j), ..., ∑ j, F_ℓ(θ j))‖ ≤ C * N` for all `N : ℕ`. -/
theorem soshnikov_cumulant_ge_three {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {F : Fin ℓ → ℝ → ℂ} {c : Fin ℓ → ℤ → ℂ} (hc : ∀ i : Fin ℓ, Summable (c i))
    (hF : ∀ i : Fin ℓ, ∀ t : ℝ,
      HasSum (fun k : ℤ ↦ c i k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) (F i t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ‖jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
        (fun i θ ↦ ∑ j : Fin N, F i (θ j)) (TauCeti.unitaryWeylMeasure N)‖ ≤ C * (N : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := jointCumulantℂ_unitaryPowerSum_norm_le (by omega : 1 ≤ ℓ)
  have hmaj := summable_zeroSum_majorant_of_fourier hc
  refine ⟨C₀ * ∑' k : {k : Fin ℓ → ℤ // ∑ i : Fin ℓ, k i = 0}, ∏ i : Fin ℓ, ‖c i (k.1 i)‖,
    mul_nonneg hC₀_pos.le (tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _),
    fun N ↦ ?_⟩
  rw [jointCumulantℂ_sum_eq_tsum_fourier N hc hF]
  have hterm : ∀ k : {k : Fin ℓ → ℤ // ∑ i : Fin ℓ, k i = 0},
      ‖(∏ i : Fin ℓ, c i (k.1 i)) *
        jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
          (fun i θ ↦ unitaryPowerSum N (k.1 i) θ) (TauCeti.unitaryWeylMeasure N)‖ ≤
        (∏ i : Fin ℓ, ‖c i (k.1 i)‖) * (C₀ * (N : ℝ)) := fun k ↦ by
    rw [norm_mul, norm_prod]
    exact mul_le_mul_of_nonneg_left (hC₀ N k.1) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hmajN := hmaj.mul_right (C₀ * (N : ℝ))
  calc ‖∑' k : {k : Fin ℓ → ℤ // ∑ i : Fin ℓ, k i = 0},
          (∏ i : Fin ℓ, c i (k.1 i)) *
            jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
              (fun i θ ↦ unitaryPowerSum N (k.1 i) θ) (TauCeti.unitaryWeylMeasure N)‖
      ≤ ∑' k : {k : Fin ℓ → ℤ // ∑ i : Fin ℓ, k i = 0},
          ‖(∏ i : Fin ℓ, c i (k.1 i)) *
            jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
              (fun i θ ↦ unitaryPowerSum N (k.1 i) θ) (TauCeti.unitaryWeylMeasure N)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmajN)
    _ ≤ ∑' k : {k : Fin ℓ → ℤ // ∑ i : Fin ℓ, k i = 0},
          (∏ i : Fin ℓ, ‖c i (k.1 i)‖) * (C₀ * (N : ℝ)) :=
        Summable.tsum_le_tsum hterm
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmajN) hmajN
    _ = (C₀ * ∑' k : {k : Fin ℓ → ℤ // ∑ i : Fin ℓ, k i = 0}, ∏ i : Fin ℓ, ‖c i (k.1 i)‖) *
          (N : ℝ) := by
        rw [tsum_mul_right]; ring

/-- **Soshnikov's uniform `O(N)` higher-order cumulant growth bound (`ℓ ≥ 3`) for `2π`-periodic
`C¹` functions** on `U(N)`. -/
theorem soshnikov_cumulant_ge_three_contDiff {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {F : Fin ℓ → ℝ → ℝ} (hF : ∀ i : Fin ℓ, ContDiff ℝ 1 (F i))
    (hper : ∀ i : Fin ℓ, Function.Periodic (F i) (2 * Real.pi)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ‖jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
        (fun i θ ↦ ∑ j : Fin N, (F i (θ j) : ℂ))
        (TauCeti.unitaryWeylMeasure N)‖ ≤ C * (N : ℝ) := by
  let Fc : Fin ℓ → ℝ → ℂ := fun i t ↦ (F i t : ℂ)
  have hFc : ∀ i : Fin ℓ, ContDiff ℝ 1 (Fc i) := fun i ↦ Complex.ofRealCLM.contDiff.comp (hF i)
  have hperc : ∀ i : Fin ℓ, Function.Periodic (Fc i) (2 * Real.pi) := fun i t ↦ by
    simp [Fc, hper i t]
  exact soshnikov_cumulant_ge_three hℓ
    (c := fun i ↦ fourierCoeffOn Real.two_pi_pos (Fc i))
    (fun i ↦ summable_fourierCoeffOn_contDiff (hFc i) (hperc i))
    (fun i t ↦ hasSum_fourierCoeffOn_of_contDiff (hFc i) (hperc i) t)

/-- **Soshnikov's unnormalized Central Limit Theorem cumulant vanishing (`ℓ ≥ 3`)**: for any
`3 ≤ ℓ` and any family `F i : ℝ → ℂ` with Fourier expansions `c i` satisfying
`∑' k, |k| * ‖c i k‖ < ∞`, the unnormalized `ℓ`-th joint cumulant of `∑ j, F i (θ j)` on
`U(N)` converges to `0` as `N → ∞`. -/
theorem tendsto_soshnikov_cumulant_ge_three {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {F : Fin ℓ → ℝ → ℂ} {c : Fin ℓ → ℤ → ℂ} (hc : ∀ i : Fin ℓ, Summable (c i))
    (hc1 : ∀ i : Fin ℓ, Summable fun k : ℤ ↦ (k.natAbs : ℝ) * ‖c i k‖)
    (hF : ∀ i : Fin ℓ, ∀ t : ℝ,
      HasSum (fun k : ℤ ↦ c i k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) (F i t)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
          (fun i θ ↦ ∑ j : Fin N, F i (θ j)) (TauCeti.unitaryWeylMeasure N))
      Filter.atTop (nhds 0) := by
  classical
  have hrew : ∀ N : ℕ,
      jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
        (fun i θ ↦ ∑ j : Fin N, F i (θ j)) (TauCeti.unitaryWeylMeasure N) =
      ∑' k : {k : Fin ℓ → ℤ // ∑ i : Fin ℓ, k i = 0},
        (∏ i : Fin ℓ, c i (k.1 i)) *
          jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
            (fun i θ ↦ unitaryPowerSum N (k.1 i) θ) (TauCeti.unitaryWeylMeasure N) := fun N ↦
    jointCumulantℂ_sum_eq_tsum_fourier N hc hF
  simp_rw [hrew]
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := jointCumulantℂ_unitaryPowerSum_norm_le (ℓ := ℓ) (by omega)
  let bound : {k : Fin ℓ → ℤ // ∑ i : Fin ℓ, k i = 0} → ℝ := fun k ↦
    C₀ * ∑ j : Fin ℓ, ((k.1 j).natAbs : ℝ) * ∏ i : Fin ℓ, ‖c i (k.1 i)‖
  have hbound : Summable bound := by
    refine Summable.mul_left C₀ (summable_sum fun j _ ↦ ?_)
    let cj : Fin ℓ → ℤ → ℂ := fun i n ↦
      if i = j then ((n.natAbs : ℕ) : ℂ) * c i n else c i n
    have hcj : ∀ i : Fin ℓ, Summable (cj i) := fun i ↦ by
      by_cases hij : i = j
      · subst hij
        refine Summable.of_norm ?_
        simpa [cj, norm_mul, Complex.norm_natCast] using hc1 i
      · simpa [cj, hij] using hc i
    refine (summable_zeroSum_majorant_of_fourier hcj).congr fun k ↦ ?_
    calc ∏ i : Fin ℓ, ‖cj i (k.1 i)‖
        = ∏ i : Fin ℓ, ((if i = j then ((k.1 i).natAbs : ℝ) else 1) * ‖c i (k.1 i)‖) :=
          Finset.prod_congr rfl fun i _ ↦ by by_cases hij : i = j <;> simp [cj, hij]
      _ = (∏ i : Fin ℓ, if i = j then ((k.1 i).natAbs : ℝ) else 1) *
            ∏ i : Fin ℓ, ‖c i (k.1 i)‖ := Finset.prod_mul_distrib
      _ = ((k.1 j).natAbs : ℝ) * ∏ i : Fin ℓ, ‖c i (k.1 i)‖ := by simp
  rw [show (0 : ℂ) = ∑' _ : {k : Fin ℓ → ℤ // ∑ i : Fin ℓ, k i = 0}, (0 : ℂ) from tsum_zero.symm]
  refine tendsto_tsum_of_dominated_convergence hbound (fun k ↦ ?_)
    (Filter.Eventually.of_forall fun N k ↦ ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (∑ i : Fin ℓ, (k.1 i).natAbs)] with N hN
    rw [jointCumulantℂ_unitaryPowerSum_eq_zero_of_sum_natAbs_le N Finset.univ
      (by simpa using hℓ) k.1 (by omega), mul_zero]
  · by_cases hdeg : ∑ i : Fin ℓ, (k.1 i).natAbs ≤ 2 * N
    · rw [jointCumulantℂ_unitaryPowerSum_eq_zero_of_sum_natAbs_le N Finset.univ
        (by simpa using hℓ) k.1 hdeg, mul_zero, norm_zero]
      exact mul_nonneg hC₀_pos.le (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    · have hN_le : (N : ℝ) ≤ ∑ j : Fin ℓ, ((k.1 j).natAbs : ℝ) := by
        exact_mod_cast (show N ≤ ∑ j : Fin ℓ, (k.1 j).natAbs by omega)
      calc ‖(∏ i : Fin ℓ, c i (k.1 i)) *
              jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
                (fun i θ ↦ unitaryPowerSum N (k.1 i) θ) (TauCeti.unitaryWeylMeasure N)‖
          = (∏ i : Fin ℓ, ‖c i (k.1 i)‖) *
              ‖jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
                (fun i θ ↦ unitaryPowerSum N (k.1 i) θ) (TauCeti.unitaryWeylMeasure N)‖ := by
            rw [norm_mul, norm_prod]
        _ ≤ (∏ i : Fin ℓ, ‖c i (k.1 i)‖) * (C₀ * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (hC₀ N k.1) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        _ ≤ (∏ i : Fin ℓ, ‖c i (k.1 i)‖) * (C₀ * ∑ j : Fin ℓ, ((k.1 j).natAbs : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_le hC₀_pos.le)
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        _ = bound k := by simp only [bound, ← Finset.sum_mul]; ring

/-- **Soshnikov's unnormalized Central Limit Theorem cumulant vanishing (`ℓ ≥ 3`)** for
real-valued `2π`-periodic `C²` test functions on `U(N)`. -/
theorem tendsto_soshnikov_cumulant_ge_three_contDiff {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {F : Fin ℓ → ℝ → ℝ} (hF : ∀ i : Fin ℓ, ContDiff ℝ 2 (F i))
    (hper : ∀ i : Fin ℓ, Function.Periodic (F i) (2 * Real.pi)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
          (fun i θ ↦ ∑ j : Fin N, (F i (θ j) : ℂ)) (TauCeti.unitaryWeylMeasure N))
      Filter.atTop (nhds 0) := by
  let Fc : Fin ℓ → ℝ → ℂ := fun i t ↦ (F i t : ℂ)
  have hFc : ∀ i : Fin ℓ, ContDiff ℝ 2 (Fc i) := fun i ↦ Complex.ofRealCLM.contDiff.comp (hF i)
  have hFc1 : ∀ i : Fin ℓ, ContDiff ℝ 1 (Fc i) := fun i ↦ (hFc i).of_le (by norm_num)
  have hperc : ∀ i : Fin ℓ, Function.Periodic (Fc i) (2 * Real.pi) := fun i t ↦ by
    simp [Fc, hper i t]
  exact tendsto_soshnikov_cumulant_ge_three hℓ
    (c := fun i ↦ fourierCoeffOn Real.two_pi_pos (Fc i))
    (fun i ↦ summable_fourierCoeffOn_contDiff (hFc1 i) (hperc i))
    (fun i ↦ summable_natAbs_mul_norm_fourierCoeffOn_contDiff_two (hFc i) (hperc i))
    (fun i t ↦ hasSum_fourierCoeffOn_of_contDiff (hFc1 i) (hperc i) t)

end SoshnikovTheorems

end PaperLib.ProbabilityTheory
