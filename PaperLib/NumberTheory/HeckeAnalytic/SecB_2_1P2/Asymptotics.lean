module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.MellinInversion
public import TauCeti.Analysis.Contour.MeromorphicLaurent

import PaperLib.Analysis.MellinTransform.Asymptotics
import PaperLib.Analysis.MellinTransform.Inversion
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.Meromorphic.PrincipalPart

/-!
# Asymptotic Expansions and Mellin Inversion

This module develops the two-way correspondence between small-`t` asymptotic expansions of
`ϕ : ℝ → ℂ` on `(0, ∞)` and the meromorphic continuation of `mellin ϕ` across vertical strips:

1. **Exact residue formula for `f(s) * t ^ (-s)`**: expresses
   `residue (fun s ↦ f s * t ^ (-s)) (-α)` in terms of `TauCeti.Contour.meromorphicPolarCoeffAt`
   and proves nonvanishing of the top coefficient at a pole of exact order `m ≥ 1`.
2. **Meromorphic vertical contour shift**: shifts `mellinInv` across finitely many poles in
   `verticalStrip σ₁ σ₂` under `‖s‖ ^ β * ‖f s‖ ≤ C` (`β > 1`).
3. **Asymptotic expansion from meromorphic continuation**: deduces the `t → 0⁺` asymptotic expansion
   with remainder `O(t ^ (-(A + ε)))` and nonzero leading coefficients.
4. **Meromorphic continuation from asymptotic expansion**: defines `mellinAsymptoticRemainder` and
   `mellinAsymptoticContinuation` and proves meromorphic continuation to `verticalStrip A b` (and
   to `{s | A < s.re}`) with exact pole orders `-(m α : ℤ)` at `-α`.
5. **Example**: verifies the continuation hypotheses on `t ↦ (Real.exp (-t) : ℂ)` at `s = 0`.

## Main declarations

- `MeasureTheory.residue_mul_cpow_neg_eq_sum`, `MeasureTheory.residue_mul_cpow_neg_eq_sum_Icc`,
  `MeasureTheory.meromorphicPolarCoeffAt_top_ne_zero`
- `MeasureTheory.verticalIntegrable_of_poly_decay_off_compact`,
  `MeasureTheory.verticalIntegrable_of_differentiableOn_strip_decay`,
  `MeasureTheory.mellinInv_eq_sum_residue_add_mellinInv`
- `MeasureTheory.asymptotic_expansion_of_meromorphic_mellin`
- `MeasureTheory.mellinAsymptoticRemainder`, `MeasureTheory.mellinAsymptoticContinuation`,
  `MeasureTheory.meromorphic_continuation_of_asymptotic_expansion`,
  `MeasureTheory.meromorphic_continuation_of_asymptotic_expansion_halfPlane`
- `MeasureTheory.exists_asymptotic_mellin_continuation_witness`
-/

public section

noncomputable section

open Filter Asymptotics MeasureTheory Metric Set Real Complex
open scoped Pointwise Topology Interval

namespace MeasureTheory

/-! ### Exact residue formula for `f(s) * t^(-s)` and nonvanishing top Laurent coefficient -/

section ResidueFormula

private lemma hasDerivAt_cpow_neg_const {t : ℝ} (ht : 0 < t) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (t : ℂ) ^ (-z)) (-(Real.log t : ℂ) * (t : ℂ) ^ (-s)) s := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have h := (hasDerivAt_neg s).const_cpow (Or.inl ht0)
  rw [← Complex.ofReal_log ht.le] at h
  convert h using 1
  ring

private lemma iteratedDeriv_cpow_neg_const {t : ℝ} (ht : 0 < t) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun s : ℂ ↦ (t : ℂ) ^ (-s)) z =
      (-(Real.log t : ℂ)) ^ n * (t : ℂ) ^ (-z) := by
  have hderiv : deriv (fun s : ℂ ↦ (t : ℂ) ^ (-s)) =
      fun s : ℂ ↦ -(Real.log t : ℂ) * (t : ℂ) ^ (-s) :=
    funext fun s ↦ (hasDerivAt_cpow_neg_const ht s).deriv
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, ih, pow_succ', mul_assoc]

/-- Exact residue of `s ↦ f s * (t : ℂ) ^ (-s)` at `s = -α` (`t > 0`) expressed via the canonical
Laurent polar coefficients `TauCeti.Contour.meromorphicPolarCoeffAt`. -/
theorem residue_mul_cpow_neg_eq_sum {f : ℂ → ℂ} {α : ℂ}
    (hMero : MeromorphicAt f (-α)) {t : ℝ} (ht : 0 < t) :
    TauCeti.Contour.residue (fun s ↦ f s * (t : ℂ) ^ (-s)) (-α) =
      ∑ k : Fin (TauCeti.Contour.meromorphicPolarOrderAt f (-α)),
        (TauCeti.Contour.meromorphicPolarCoeffAt hMero k * (-1 : ℂ) ^ k.val /
          (k.val.factorial : ℂ)) * ((t : ℂ) ^ α * (Real.log t : ℂ) ^ k.val) := by
  let m : ℕ := TauCeti.Contour.meromorphicPolarOrderAt f (-α)
  let g : ℂ → ℂ := TauCeti.Contour.meromorphicAnalyticPartAt hMero
  have hg_an : AnalyticAt ℂ g (-α) := TauCeti.Contour.meromorphicAnalyticPartAt_analyticAt hMero
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have ht_an : AnalyticAt ℂ (fun s : ℂ ↦ (t : ℂ) ^ (-s)) (-α) :=
    (differentiable_id.neg.const_cpow (Or.inl ht0)).analyticAt (-α)
  let G : ℂ → ℂ := fun s ↦ g s * (t : ℂ) ^ (-s)
  let H : Fin m → ℂ → ℂ := fun k s ↦
    (TauCeti.Contour.meromorphicPolarCoeffAt hMero k * (t : ℂ) ^ (-s)) / (s - (-α)) ^ (k.val + 1)
  have hG_an : AnalyticAt ℂ G (-α) := hg_an.mul ht_an
  have hH_mero : ∀ k : Fin m, MeromorphicAt (H k) (-α) := fun k ↦ by dsimp only [H]; fun_prop
  have hev : (fun s ↦ f s * (t : ℂ) ^ (-s)) =ᶠ[𝓝[≠] (-α)] (G + ∑ k : Fin m, H k) := by
    filter_upwards
      [TauCeti.Contour.eventuallyEq_meromorphicAnalyticPartAt_add_meromorphicPolarPartAt hMero]
      with s hs
    simp only [Pi.add_apply, Finset.sum_apply, G, H]
    rw [hs, TauCeti.Contour.meromorphicPolarPartAt_eq_sum, add_mul, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ div_mul_eq_mul_div _ _ _)
  rw [TauCeti.Contour.residue_congr_nhdsNE hev,
    TauCeti.Contour.residue_add hG_an.meromorphicAt (MeromorphicAt.sum fun k _ ↦ hH_mero k),
    TauCeti.Contour.residue_eq_zero_of_analyticAt hG_an, zero_add,
    TauCeti.Contour.residue_sum _ fun k _ ↦ hH_mero k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hgk_an : AnalyticAt ℂ (fun s ↦ TauCeti.Contour.meromorphicPolarCoeffAt hMero k *
      (t : ℂ) ^ (-s)) (-α) := analyticAt_const.mul ht_an
  rw [TauCeti.Contour.residue_div_sub_pow_of_analyticAt hgk_an k.val,
    iteratedDeriv_const_mul_field, iteratedDeriv_cpow_neg_const ht k.val (-α), neg_neg,
    show -(Real.log t : ℂ) = (-1 : ℂ) * (Real.log t : ℂ) by ring, mul_pow]
  ring

/-- `Finset.Icc 1 m`-indexed form of `MeasureTheory.residue_mul_cpow_neg_eq_sum`. -/
theorem residue_mul_cpow_neg_eq_sum_Icc {f : ℂ → ℂ} {α : ℂ}
    (hMero : MeromorphicAt f (-α)) {t : ℝ} (ht : 0 < t) :
    TauCeti.Contour.residue (fun s ↦ f s * (t : ℂ) ^ (-s)) (-α) =
      ∑ k ∈ Finset.Icc 1 (TauCeti.Contour.meromorphicPolarOrderAt f (-α)),
        ((if hk : k - 1 < TauCeti.Contour.meromorphicPolarOrderAt f (-α) then
            TauCeti.Contour.meromorphicPolarCoeffAt hMero ⟨k - 1, hk⟩
          else 0) * (-1 : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) *
          ((t : ℂ) ^ α * (Real.log t : ℂ) ^ (k - 1)) := by
  rw [residue_mul_cpow_neg_eq_sum hMero ht]
  refine Finset.sum_bij
    (fun (k : Fin (TauCeti.Contour.meromorphicPolarOrderAt f (-α))) _ ↦ k.val + 1)
    (fun k _ ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k.val, k.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun j hj ↦ by
      have hj_mem := Finset.mem_Icc.mp hj
      exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
    (fun k _ ↦ by rw [Nat.add_sub_cancel, dite_eq_left k.isLt])

/-- If `f` is meromorphic at `s₀` with exact pole order `meromorphicOrderAt f s₀ = -(m : ℤ)`
(`1 ≤ m`), then its canonical polar order equals `m` and its top canonical Laurent coefficient
`meromorphicPolarCoeffAt hMero ⟨m - 1, _⟩` is nonzero. -/
theorem meromorphicPolarCoeffAt_top_ne_zero {f : ℂ → ℂ} {s₀ : ℂ} {m : ℕ}
    (hMero : MeromorphicAt f s₀) (hord : meromorphicOrderAt f s₀ = -(m : ℤ)) (hm : 1 ≤ m) :
    TauCeti.Contour.meromorphicPolarOrderAt f s₀ = m ∧
      TauCeti.Contour.meromorphicPolarCoeffAt hMero
        ⟨m - 1, by
          rw [TauCeti.Contour.meromorphicPolarOrderAt_eq_of_order_eq (n := -(m : ℤ)) hord]
          omega⟩ ≠ 0 := by
  have hord' : meromorphicOrderAt f s₀ = ((-(m : ℤ) : ℤ) : WithTop ℤ) := hord
  have hm_eq : TauCeti.Contour.meromorphicPolarOrderAt f s₀ = m := by
    rw [TauCeti.Contour.meromorphicPolarOrderAt_eq_of_order_eq hord']
    omega
  refine ⟨hm_eq, fun h0 ↦ ?_⟩
  let N : ℕ := TauCeti.Contour.meromorphicPolarOrderAt f s₀
  let g : ℂ → ℂ := TauCeti.Contour.meromorphicAnalyticPartAt hMero
  let H : ℂ → ℂ := fun z ↦ (z - s₀) ^ (m - 1) * g z +
    ∑ k : Fin N, if k.val = m - 1 then 0 else
      TauCeti.Contour.meromorphicPolarCoeffAt hMero k * (z - s₀) ^ (m - 1 - (k.val + 1))
  have hH_an : AnalyticAt ℂ H s₀ :=
    (((analyticAt_id.sub analyticAt_const).pow (m - 1)).mul
      (TauCeti.Contour.meromorphicAnalyticPartAt_analyticAt hMero)).add
      (Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ by
        split_ifs
        · exact analyticAt_const
        · exact analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow _))
  have hf_eq : f =ᶠ[𝓝[≠] s₀] fun z ↦ (z - s₀) ^ (-((m - 1 : ℕ) : ℤ)) • H z := by
    filter_upwards
      [TauCeti.Contour.eventuallyEq_meromorphicAnalyticPartAt_add_meromorphicPolarPartAt hMero,
        self_mem_nhdsWithin] with z hz hzne
    have hsub_ne : z - s₀ ≠ 0 := sub_ne_zero.mpr hzne
    rw [hz, TauCeti.Contour.meromorphicPolarPartAt_eq_sum, smul_eq_mul, zpow_neg, zpow_natCast]
    dsimp only [H]
    rw [mul_add, inv_mul_cancel_left₀ (pow_ne_zero _ hsub_ne), Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    by_cases hk : k.val = m - 1
    · rw [ite_eq_left hk, mul_zero, show k = ⟨m - 1, by omega⟩ from Fin.ext hk, h0, zero_div]
    · have hpow_eq : (z - s₀) ^ (m - 1) =
          (z - s₀) ^ (m - 1 - (k.val + 1)) * (z - s₀) ^ (k.val + 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [ite_eq_right hk, div_eq_mul_inv]; field_simp [pow_ne_zero _ hsub_ne]; rw [hpow_eq]; ring
  have hord_f : meromorphicOrderAt f s₀ =
      ((-((m - 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) + meromorphicOrderAt H s₀ := by
    rw [meromorphicOrderAt_congr hf_eq,
      show (fun z ↦ (z - s₀) ^ (-((m - 1 : ℕ) : ℤ)) • H z) =
        ((· - s₀) ^ (-((m - 1 : ℕ) : ℤ))) • H from rfl,
      meromorphicOrderAt_smul (by fun_prop) hH_an.meromorphicAt,
      meromorphicOrderAt_zpow_id_sub_const]
  have hle : -((m - 1 : ℕ) : ℤ) ≤ -(m : ℤ) := WithTop.coe_le_coe.mp (by
    rw [← hord', hord_f]; exact le_add_of_nonneg_right hH_an.meromorphicOrderAt_nonneg)
  omega

end ResidueFormula

/-! ### Vertical integrability and meromorphic contour shift -/

section ContourShift

/-- A function `f : ℂ → ℂ` that is continuous along `Re s = σ` and satisfies
`‖σ + y * I‖ ^ β * ‖f (σ + y * I)‖ ≤ C` (`β > 1`) outside a compact set `|y| < T₀` is
vertically integrable at `σ`. -/
theorem verticalIntegrable_of_poly_decay_off_compact {f : ℂ → ℂ} {σ β T₀ C : ℝ}
    (hcont : Continuous fun y : ℝ ↦ f ((σ : ℂ) + (y : ℂ) * Complex.I))
    (hdecay : ∀ y : ℝ, T₀ ≤ |y| →
      ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ β * ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C)
    (hβ : 1 < β) :
    Complex.VerticalIntegrable f σ := by
  let M : ℝ := max T₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  let g : ℝ → ℂ := fun y ↦ f ((σ : ℂ) + (y : ℂ) * Complex.I)
  have htail_rpow : IntegrableOn (fun y : ℝ ↦ C * y ^ (-β)) (Ici M) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) hM_pos).const_mul C
  have htail_bd : ∀ y : ℝ, M ≤ |y| → ‖g y‖ ≤ C * |y| ^ (-β) := fun y hy ↦ by
    have hy_pos : 0 < |y| := hM_pos.trans_le hy
    have hnorm_le : |y| ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * Complex.I)
    have h1 : |y| ^ β * ‖g y‖ ≤ C := (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg y) hnorm_le (by linarith)) (norm_nonneg _)).trans
      (hdecay y ((le_max_left T₀ 1).trans hy))
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hy_pos.le (-β))
    rwa [← mul_assoc, ← Real.rpow_add hy_pos, neg_add_cancel, Real.rpow_zero, one_mul,
      mul_comm (|y| ^ (-β)) C] at hmul
  have hIci : IntegrableOn g (Ici M) := htail_rpow.mono'
    (hcont.aestronglyMeasurable.mono_set Subset.rfl)
    ((ae_restrict_mem measurableSet_Ici).mono fun y hy ↦ by
      simpa [abs_of_pos (hM_pos.trans_le hy)] using
        htail_bd y (by rwa [abs_of_pos (hM_pos.trans_le hy)]))
  have hIic : IntegrableOn g (Iic (-M)) := by
    have hcomp := htail_rpow.comp_neg
    have hpre : -Ici M = Iic (-M) := by ext y; simp [le_neg]
    rw [hpre] at hcomp
    refine hcomp.mono' (hcont.aestronglyMeasurable.mono_set Subset.rfl)
      ((ae_restrict_mem measurableSet_Iic).mono fun y (hy : y ≤ -M) ↦ ?_)
    simpa [abs_of_nonpos (by linarith : y ≤ 0)] using
      htail_bd y (by rw [abs_of_nonpos (by linarith)]; linarith)
  have huniv : (univ : Set ℝ) = Iic (-M) ∪ Icc (-M) M ∪ Ici M := by
    ext y; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ici, true_iff]
    rcases le_total y (-M) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_total y M with h2 | h2 <;> [exact Or.inl (Or.inr ⟨h1, h2⟩); exact Or.inr h2]
  rw [Complex.VerticalIntegrable, ← integrableOn_univ, huniv]
  exact (hIic.union (hcont.continuousOn.integrableOn_compact isCompact_Icc)).union hIci

private lemma vertical_mem_strip_sdiff {A b σ : ℝ} {S : Finset ℂ}
    (hσ : σ ∈ Ioo A b) (hS : ∀ p ∈ S, p.re ≠ σ) (y : ℝ) :
    (σ : ℂ) + (y : ℂ) * Complex.I ∈
      Complex.HadamardThreeLines.verticalStrip A b \ (S : Set ℂ) := by
  refine ⟨?_, fun hyS ↦ ?_⟩
  · rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]; simpa using hσ
  · have hp := hS _ (Finset.mem_coe.mp hyS); simp at hp

/-- Vertical integrability of a function holomorphic on `verticalStrip A b \ ↑S` (`S` avoiding
the vertical line `Re s = σ`) with `β > 1` polynomial decay off a compact height on
`verticalClosedStrip σ₁ σ₂`. -/
theorem verticalIntegrable_of_differentiableOn_strip_decay
    {A b σ₁ σ₂ σ β T₀ C : ℝ} {S : Finset ℂ} {f : ℂ → ℂ}
    (hσ : σ ∈ Ioo A b) (hσ_strip : σ ∈ Icc σ₁ σ₂) (hS : ∀ p ∈ S, p.re ≠ σ)
    (hdiff : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip A b \ (S : Set ℂ)))
    (hdecay : ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip σ₁ σ₂,
      T₀ ≤ |s.im| → ‖s‖ ^ β * ‖f s‖ ≤ C)
    (hβ : 1 < β) :
    Complex.VerticalIntegrable f σ :=
  verticalIntegrable_of_poly_decay_off_compact
    (hdiff.continuousOn.comp_continuous (by fun_prop) (vertical_mem_strip_sdiff hσ hS))
    (fun y hy ↦ hdecay ((σ : ℂ) + (y : ℂ) * Complex.I)
      (by rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]; simpa using hσ_strip)
      (by simpa using hy)) hβ

private lemma rpow_neg_le_max_of_mem_uIcc {t σ₁ σ₂ x : ℝ} (ht : 0 < t)
    (hx : x ∈ uIcc σ₁ σ₂) :
    t ^ (-x) ≤ max (t ^ (-σ₁)) (t ^ (-σ₂)) := by
  rcases le_total σ₁ σ₂ with h12 | h21 <;> [rw [uIcc_of_le h12] at hx;
    rw [uIcc_comm, uIcc_of_le h21] at hx] <;> rcases le_or_gt 1 t with ht1 | ht1
  · exact (Real.rpow_le_rpow_of_exponent_le ht1 (neg_le_neg hx.1)).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge ht ht1.le (neg_le_neg hx.2)).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_le ht1 (neg_le_neg hx.1)).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge ht ht1.le (neg_le_neg hx.2)).trans (le_max_left _ _)

/-- **Meromorphic vertical contour shift across finitely many poles**: shifting `mellinInv` from
`Re s = σ₂` to `Re s = σ₁` picks up the sum of the residues of `s ↦ f s * t ^ (-s)` at all
poles `-α` (`α ∈ S`) inside `verticalStrip σ₁ σ₂`. -/
theorem mellinInv_eq_sum_residue_add_mellinInv
    {A b σ₁ σ₂ : ℝ} {S : Finset ℂ} {f : ℂ → ℂ}
    (hσ₁ : σ₁ ∈ Set.Ioo A b) (hσ₂ : σ₂ ∈ Set.Ioo A b) (hσ₁₂ : σ₁ < σ₂)
    (hS : ∀ α ∈ S, (-α) ∈ Complex.HadamardThreeLines.verticalStrip σ₁ σ₂)
    (hmero : MeromorphicOn f (Complex.HadamardThreeLines.verticalStrip A b))
    (hdiff : DifferentiableOn ℂ f
      (Complex.HadamardThreeLines.verticalStrip A b \ (S.image (-·) : Set ℂ)))
    (hdecay : ∃ β : ℝ, 1 < β ∧ ∃ T₀ ≥ 0, ∃ C ≥ 0,
      ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip σ₁ σ₂,
        T₀ ≤ |s.im| → ‖s‖ ^ β * ‖f s‖ ≤ C)
    {t : ℝ} (ht : 0 < t) :
    mellinInv σ₂ f t =
      (∑ α ∈ S, TauCeti.Contour.residue (fun s ↦ f s * (t : ℂ) ^ (-s)) (-α)) +
        mellinInv σ₁ f t := by
  obtain ⟨β, hβ, T₀, -, C, hC, hdec⟩ := hdecay
  have hS_ne : ∀ σ : ℝ, (∀ α ∈ S, (-α).re ≠ σ) → ∀ p ∈ S.image (-·), p.re ≠ σ :=
    fun σ hσ p hp heq ↦ by obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hp; exact hσ α hα heq
  have hint₁ : Complex.VerticalIntegrable f σ₁ :=
    verticalIntegrable_of_differentiableOn_strip_decay hσ₁ (left_mem_Icc.mpr hσ₁₂.le)
      (hS_ne σ₁ fun α hα ↦ (hS α hα).1.ne') hdiff hdec hβ
  have hint₂ : Complex.VerticalIntegrable f σ₂ :=
    verticalIntegrable_of_differentiableOn_strip_decay hσ₂ (right_mem_Icc.mpr hσ₁₂.le)
      (hS_ne σ₂ fun α hα ↦ (hS α hα).2.ne) hdiff hdec hβ
  let F : ℂ → ℂ := fun s ↦ f s * (t : ℂ) ^ (-s)
  let U : Set ℂ := Complex.HadamardThreeLines.verticalStrip A b
  let P : Finset ℂ := S.image (-·)
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpow_diff : Differentiable ℂ (fun s : ℂ ↦ (t : ℂ) ^ (-s)) :=
    differentiable_id.neg.const_cpow (Or.inl ht0)
  have hF_diff : DifferentiableOn ℂ F (U \ (↑P : Set ℂ)) := hdiff.mul hpow_diff.differentiableOn
  have hF_mero : ∀ s ∈ P, s ∈ U → MeromorphicAt F s := fun s _ hsU ↦
    (hmero s hsU).mul (hpow_diff.analyticAt s).meromorphicAt
  let T_im : ℝ := (insert (0 : ℝ) (S.image fun α ↦ |(-α).im|)).max' (Finset.insert_nonempty _ _)
  let T_min : ℝ := max (max T₀ 1) (T_im + 1)
  let rectSum : ℝ → ℂ := fun T ↦
    (∫ x in σ₁..σ₂, F (x + ((-T : ℝ) : ℂ) * Complex.I)) -
      (∫ x in σ₁..σ₂, F (x + (T : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-T)..T, F (σ₂ + y * Complex.I)) -
      Complex.I * (∫ y in (-T)..T, F (σ₁ + y * Complex.I))
  have hrect_eq : ∀ T : ℝ, T_min ≤ T →
      rectSum T = 2 * (Real.pi : ℂ) * Complex.I * ∑ α ∈ S, TauCeti.Contour.residue F (-α) := by
    intro T hT
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one
      ((le_max_right T₀ 1).trans ((le_max_left _ _).trans hT))
    let z : ℂ := (σ₁ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
    let w : ℂ := (σ₂ : ℂ) + (T : ℂ) * Complex.I
    have hrect_sub : Complex.Rectangle z w ⊆ U := fun s hs ↦ by
      rw [Complex.Rectangle, mem_reProdIm, show z.re = σ₁ by simp [z],
        show w.re = σ₂ by simp [w], uIcc_of_le hσ₁₂.le] at hs
      exact ⟨hσ₁.1.trans_le hs.1.1, hs.1.2.trans_lt hσ₂.2⟩
    have hP_int : ∀ s ∈ P, s ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := fun s hs ↦ by
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hs
      have hα_im_lt : |(-α).im| < T := lt_of_le_of_lt
        (Finset.le_max' (insert (0 : ℝ) (S.image fun α ↦ |(-α).im|)) |(-α).im|
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun α ↦ |(-α).im|) hα)))
        (lt_of_lt_of_le (lt_add_one T_im) ((le_max_right _ _).trans hT))
      have hre := hS α hα; have him := abs_lt.mp hα_im_lt
      rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff] at hre
      rw [mem_reProdIm]; exact ⟨by simpa [z, w] using hre, by simpa [z, w] using him⟩
    have hP_not_frontier : ∀ s ∈ P, s ∉ frontier (Complex.Rectangle z w) := fun s hs ↦ by
      have hint := hP_int s hs
      rw [← Complex.interior_rectangle (by simp [z, w, hσ₁₂.le]) (by simp [z, w]; linarith)]
        at hint
      exact disjoint_left.1 disjoint_interior_frontier hint
    have hfront_sub : frontier (Complex.Rectangle z w) ⊆ U \ (↑P : Set ℂ) := fun p hp ↦
      ⟨hrect_sub ((Complex.isClosed_rectangle z w).frontier_subset hp),
        fun hpP ↦ hP_not_frontier p (Finset.mem_coe.mp hpP) hp⟩
    have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
      (TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip A b) hF_diff hF_mero
      (Complex.isPiecewiseC1On_rectBoundary z w)
      (fun u _ ↦ hrect_sub (Complex.rectBoundary_mem_rectangle u)) (by simp)
      (fun u _ huP ↦ hP_not_frontier _ (Finset.mem_coe.mp huP)
        (Complex.rectBoundary_mem_frontier u))
      (TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub)
    rw [Complex.integral_rectBoundary (hF_diff.continuousOn.mono hfront_sub), show
      (∑ s ∈ P, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 s *
        TauCeti.Contour.residue F s) = ∑ α ∈ S, TauCeti.Contour.residue F (-α) from by
      rw [Finset.sum_congr rfl fun s hs ↦ by
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (hP_int s hs), one_mul] ]
      exact Finset.sum_image fun _ _ _ _ h ↦ neg_injective h] at hres
    simpa [rectSum, z, w, smul_eq_mul] using hres
  let M_t : ℝ := max (t ^ (-σ₁)) (t ^ (-σ₂))
  have hhoriz : ∀ s_fn : ℝ → ℝ, (∀ T : ℝ, T_min ≤ T → |s_fn T| = T) →
      Tendsto (fun T : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ x in σ₁..σ₂, F (x + (s_fn T : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro s_fn hs_fn
    have hlim : Tendsto (fun T : ℝ ↦ ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
        (M_t * C * |σ₂ - σ₁|) * T ^ (-β)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < β)).const_mul
        (‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * (M_t * C * |σ₂ - σ₁|))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop T_min] with T hT
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one
      ((le_max_right T₀ 1).trans ((le_max_left _ _).trans hT))
    have hTT₀ : T₀ ≤ T := (le_max_left T₀ 1).trans ((le_max_left _ _).trans hT)
    have hbd : ∀ x ∈ uIcc σ₁ σ₂,
        ‖F ((x : ℂ) + (s_fn T : ℂ) * Complex.I)‖ ≤ M_t * C * T ^ (-β) := fun x hx ↦ by
      have hmem : (x : ℂ) + (s_fn T : ℂ) * Complex.I ∈
          Complex.HadamardThreeLines.verticalClosedStrip σ₁ σ₂ := by
        rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]
        rw [uIcc_of_le hσ₁₂.le] at hx; simpa using hx
      have hT_norm : T ≤ ‖(x : ℂ) + (s_fn T : ℂ) * Complex.I‖ := by
        simpa [hs_fn T hT] using Complex.abs_im_le_norm ((x : ℂ) + (s_fn T : ℂ) * Complex.I)
      have hf_le : ‖f ((x : ℂ) + (s_fn T : ℂ) * Complex.I)‖ ≤ C * T ^ (-β) := by
        have h1 := (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hT_pos.le hT_norm (by linarith)) (norm_nonneg _)).trans
          (hdec _ hmem (by simpa [hs_fn T hT] using hTT₀))
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hT_pos.le (-β))
        rwa [← mul_assoc, ← Real.rpow_add hT_pos, neg_add_cancel, Real.rpow_zero, one_mul,
          mul_comm (T ^ (-β)) C] at h2
      have ht_le : ‖(t : ℂ) ^ (-((x : ℂ) + (s_fn T : ℂ) * Complex.I))‖ ≤ M_t := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
        simpa [M_t] using rpow_neg_le_max_of_mem_uIcc ht hx
      calc ‖F ((x : ℂ) + (s_fn T : ℂ) * Complex.I)‖
          = ‖f ((x : ℂ) + (s_fn T : ℂ) * Complex.I)‖ *
              ‖(t : ℂ) ^ (-((x : ℂ) + (s_fn T : ℂ) * Complex.I))‖ := norm_mul _ _
        _ ≤ (C * T ^ (-β)) * M_t :=
            mul_le_mul hf_le ht_le (norm_nonneg _) (mul_nonneg hC (Real.rpow_nonneg hT_pos.le _))
        _ = M_t * C * T ^ (-β) := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ₁) (b := σ₂)
      fun x hx ↦ hbd x (Ioc_subset_Icc_self hx)
    rw [norm_mul]
    calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
          ‖∫ x in σ₁..σ₂, F ((x : ℂ) + (s_fn T : ℂ) * Complex.I)‖
        ≤ ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * (M_t * C * T ^ (-β) * |σ₂ - σ₁|) :=
          mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
      _ = ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * (M_t * C * |σ₂ - σ₁|) * T ^ (-β) := by ring
  have hbot := hhoriz (fun T ↦ -T) fun T hT ↦ by
    rw [abs_neg, abs_of_pos (lt_of_lt_of_le zero_lt_one
      ((le_max_right T₀ 1).trans ((le_max_left _ _).trans hT)))]
  have htop := hhoriz (fun T ↦ T) fun T hT ↦
    abs_of_pos (lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans ((le_max_left _ _).trans hT)))
  have hsum_lim : Tendsto (fun T : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * rectSum T)
      atTop (𝓝 (mellinInv σ₂ f t - mellinInv σ₁ f t)) := by
    have hlim0 := ((hbot.sub htop).add (tendsto_verticalSegmentIntegral_mellinInv ht hint₂)).sub
      (tendsto_verticalSegmentIntegral_mellinInv ht hint₁)
    rw [sub_self, zero_add] at hlim0
    refine hlim0.congr fun T ↦ ?_
    have hI_rw (σ : ℝ) : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (Complex.I * ∫ y in (-T)..T, F ((σ : ℂ) + (y : ℂ) * Complex.I)) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ y in (-T)..T, f ((σ : ℂ) + (y : ℂ) * Complex.I) *
          (t : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) * Complex.I := by
      congr 1; rw [intervalIntegral.integral_mul_const, mul_comm Complex.I]
    dsimp only [rectSum]; rw [mul_sub, mul_add, mul_sub, hI_rw σ₂, hI_rw σ₁]
  have hconst_lim : Tendsto (fun T : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * rectSum T)
      atTop (𝓝 (∑ α ∈ S, TauCeti.Contour.residue F (-α))) :=
    tendsto_const_nhds.congr' (eventually_ge_atTop T_min |>.mono fun T hT ↦ by
      dsimp only
      rw [hrect_eq T hT, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul])
  exact eq_add_of_sub_eq (tendsto_nhds_unique hsum_lim hconst_lim)

end ContourShift

/-! ### Asymptotic expansion as `t → 0⁺` from meromorphic continuation -/

section AsymptoticExpansion

/-- **Asymptotic expansion from meromorphic continuation**: if `ϕ : ℝ → ℂ` is continuous on
`(0, ∞)` and Mellin convergent at `B ∈ (a, b)`, and `mellin ϕ` agrees on `Re s = B` with a
function `f` meromorphic on `verticalStrip A b` with poles of orders `m α ≥ 1` at `-α` (`α ∈ S`)
with `A + ε < (-α).re ≤ a` and polynomial decay `‖s‖ ^ β * ‖f s‖ ≤ C` (`β > 1`) for
`|s.im| ≥ T₀` on `verticalClosedStrip (A + ε) B`, then there exist `c α k` with `c α (m α) ≠ 0`
such that
`ϕ t - ∑ α ∈ S, ∑ k ∈ Icc 1 (m α), c α k * t ^ α * (log t) ^ (k - 1) = O(t ^ (-(A + ε)))`
as `t → 0⁺`. -/
theorem asymptotic_expansion_of_meromorphic_mellin
    {A b a B ε : ℝ} {S : Finset ℂ} {m : ℂ → ℕ} {ϕ : ℝ → ℂ} {f : ℂ → ℂ}
    (hε : 0 < ε) (hεB : A + ε < B) (hB : B ∈ Set.Ioo a b)
    (hS_ord : ∀ α ∈ S, 1 ≤ m α)
    (hS_re : ∀ α ∈ S, A + ε < (-α).re ∧ (-α).re ≤ a)
    (hϕ_cont : ContinuousOn ϕ (Set.Ioi 0))
    (hϕ_conv : MellinConvergent ϕ B)
    (hmero : MeromorphicOn f (Complex.HadamardThreeLines.verticalStrip A b))
    (hdiff : DifferentiableOn ℂ f
      (Complex.HadamardThreeLines.verticalStrip A b \ (S.image (-·) : Set ℂ)))
    (hord : ∀ α ∈ S, meromorphicOrderAt f (-α) = -(m α : ℤ))
    (heq : ∀ y : ℝ, mellin ϕ ((B : ℂ) + (y : ℂ) * Complex.I) =
      f ((B : ℂ) + (y : ℂ) * Complex.I))
    (hdecay : ∃ β : ℝ, 1 < β ∧ ∃ T₀ ≥ 0, ∃ C ≥ 0,
      ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip (A + ε) B,
        T₀ ≤ |s.im| → ‖s‖ ^ β * ‖f s‖ ≤ C) :
    ∃ c : ℂ → ℕ → ℂ,
      (∀ α ∈ S, c α (m α) ≠ 0) ∧
      (fun t : ℝ ↦ ϕ t - ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
        c α k * (t : ℂ) ^ α * (Real.log t : ℂ) ^ (k - 1))
        =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-(A + ε))) := by
  classical
  have hAε_mem : A + ε ∈ Set.Ioo A b := ⟨lt_add_of_pos_right A hε, hεB.trans hB.2⟩
  have hB_mem : B ∈ Set.Ioo A b := ⟨hAε_mem.1.trans hεB, hB.2⟩
  have hS_strip : ∀ α ∈ S, (-α) ∈ Complex.HadamardThreeLines.verticalStrip (A + ε) B :=
    fun α hα ↦ ⟨(hS_re α hα).1, (hS_re α hα).2.trans_lt hB.1⟩
  have hS_U : ∀ α ∈ S, (-α) ∈ Complex.HadamardThreeLines.verticalStrip A b := fun α hα ↦
    ⟨hAε_mem.1.trans (hS_strip α hα).1, (hS_strip α hα).2.trans hB.2⟩
  obtain ⟨β, hβ, T₀, hT₀, C, hC, hdec⟩ := hdecay
  have hS_B : ∀ p ∈ S.image (-·), p.re ≠ B := fun p hp hpB ↦ by
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hp; linarith [(hS_re α hα).2, hB.1]
  have hM_int : Complex.VerticalIntegrable (mellin ϕ) B :=
    (verticalIntegrable_of_differentiableOn_strip_decay (σ₁ := A + ε) (σ₂ := B) hB_mem
      (right_mem_Icc.mpr hεB.le) hS_B hdiff hdec hβ).congr
      (Eventually.of_forall fun y ↦ (heq y).symm)
  have hinv_eq : ∀ t : ℝ, 0 < t → mellinInv B f t = ϕ t := fun t ht ↦ by
    have hinv_m := mellinInv_mellin_eq B ϕ ht hϕ_conv hM_int
      (hϕ_cont.continuousAt (isOpen_Ioi.mem_nhds ht))
    rw [← hinv_m, mellinInv, mellinInv]
    exact congrArg _ (integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [heq y]))
  let c : ℂ → ℕ → ℂ := fun α k ↦ if hα : α ∈ S then
    if hk : k - 1 < TauCeti.Contour.meromorphicPolarOrderAt f (-α) then
      TauCeti.Contour.meromorphicPolarCoeffAt (hmero (-α) (hS_U α hα)) ⟨k - 1, hk⟩ *
        (-1 : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ) else 0 else 0
  refine ⟨c, fun α hα ↦ ?_, IsBigO.of_bound
    ((2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖f (((A + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) ?_⟩
  · have htop := meromorphicPolarCoeffAt_top_ne_zero (hmero (-α) (hS_U α hα)) (hord α hα)
      (hS_ord α hα)
    have hm_lt : m α - 1 < TauCeti.Contour.meromorphicPolarOrderAt f (-α) := by
      rw [htop.1]; have := hS_ord α hα; omega
    simp only [c, dite_eq_left hα, dite_eq_left hm_lt]
    exact div_ne_zero (mul_ne_zero htop.2 (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hshift := mellinInv_eq_sum_residue_add_mellinInv hAε_mem hB_mem hεB hS_strip hmero hdiff
      ⟨β, hβ, T₀, hT₀, C, hC, hdec⟩ ht
    have hres_sum : (∑ α ∈ S, TauCeti.Contour.residue (fun s ↦ f s * (t : ℂ) ^ (-s)) (-α)) =
        ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
          c α k * (t : ℂ) ^ α * (Real.log t : ℂ) ^ (k - 1) := by
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hMero_α := hmero (-α) (hS_U α hα)
      have hm_eq : TauCeti.Contour.meromorphicPolarOrderAt f (-α) = m α :=
        (meromorphicPolarCoeffAt_top_ne_zero hMero_α (hord α hα) (hS_ord α hα)).1
      rw [residue_mul_cpow_neg_eq_sum_Icc hMero_α ht]
      refine Finset.sum_congr (by rw [hm_eq]) fun k hk ↦ ?_
      have hk_mem := Finset.mem_Icc.mp hk
      have hk_lt : k - 1 < TauCeti.Contour.meromorphicPolarOrderAt f (-α) := by rw [hm_eq]; omega
      simp only [c, dite_eq_left hα, dite_eq_left hk_lt]; ring
    rw [show ϕ t - ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
        c α k * (t : ℂ) ^ α * (Real.log t : ℂ) ^ (k - 1) = mellinInv (A + ε) f t by
      rw [← hinv_eq t ht, hshift, hres_sum, add_sub_cancel_left],
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using norm_mellinInv_le (A + ε) f ht

end AsymptoticExpansion

/-! ### Meromorphic continuation from asymptotic expansion at `0⁺` -/

section MeromorphicContinuation

/-- Truncated singular remainder
`ϕ t - (Ioc 0 1).indicator (fun u ↦ ∑ α ∈ S, ∑ k ∈ Icc 1 (m α), c α k * u ^ α * ...) t`
at `0⁺`. -/
noncomputable def mellinAsymptoticRemainder (ϕ : ℝ → ℂ) (S : Finset ℂ) (m : ℂ → ℕ)
    (c : ℂ → ℕ → ℂ) (t : ℝ) : ℂ :=
  ϕ t - (Set.Ioc 0 1).indicator
    (fun u : ℝ ↦ ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
      c α k * (u : ℂ) ^ α * (Real.log u : ℂ) ^ (k - 1)) t

/-- Function-level unfolding equation for `MeasureTheory.mellinAsymptoticRemainder`. -/
theorem mellinAsymptoticRemainder_def (ϕ : ℝ → ℂ) (S : Finset ℂ) (m : ℂ → ℕ) (c : ℂ → ℕ → ℂ) :
    mellinAsymptoticRemainder ϕ S m c = fun t : ℝ ↦
      ϕ t - (Set.Ioc 0 1).indicator
        (fun u : ℝ ↦ ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
          c α k * (u : ℂ) ^ α * (Real.log u : ℂ) ^ (k - 1)) t := by rfl

/-- Pointwise evaluation of `MeasureTheory.mellinAsymptoticRemainder`. -/
@[simp, grind =]
theorem mellinAsymptoticRemainder_apply (ϕ : ℝ → ℂ) (S : Finset ℂ) (m : ℂ → ℕ)
    (c : ℂ → ℕ → ℂ) (t : ℝ) :
    mellinAsymptoticRemainder ϕ S m c t =
      ϕ t - (Set.Ioc 0 1).indicator
        (fun u : ℝ ↦ ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
          c α k * (u : ℂ) ^ α * (Real.log u : ℂ) ^ (k - 1)) t := by rfl

/-- Explicit meromorphic continuation of `mellin ϕ` constructed from a small-`t` asymptotic
expansion of `ϕ` at `0⁺`. -/
noncomputable def mellinAsymptoticContinuation (ϕ : ℝ → ℂ) (S : Finset ℂ) (m : ℂ → ℕ)
    (c : ℂ → ℕ → ℂ) (s : ℂ) : ℂ :=
  mellin (mellinAsymptoticRemainder ϕ S m c) s +
    ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
      c α k * ((-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) / (s + α) ^ k)

/-- Function-level unfolding equation for `MeasureTheory.mellinAsymptoticContinuation`. -/
theorem mellinAsymptoticContinuation_def (ϕ : ℝ → ℂ) (S : Finset ℂ) (m : ℂ → ℕ)
    (c : ℂ → ℕ → ℂ) :
    mellinAsymptoticContinuation ϕ S m c = fun s : ℂ ↦
      mellin (mellinAsymptoticRemainder ϕ S m c) s +
        ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
          c α k * ((-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) / (s + α) ^ k) := by rfl

/-- Pointwise evaluation of `MeasureTheory.mellinAsymptoticContinuation`. -/
@[simp, grind =]
theorem mellinAsymptoticContinuation_apply (ϕ : ℝ → ℂ) (S : Finset ℂ) (m : ℂ → ℕ)
    (c : ℂ → ℕ → ℂ) (s : ℂ) :
    mellinAsymptoticContinuation ϕ S m c s =
      mellin (mellinAsymptoticRemainder ϕ S m c) s +
        ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
          c α k * ((-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) / (s + α) ^ k) := by rfl

private lemma locallyIntegrableOn_indicator_Ioc_rem {ϕ : ℝ → ℂ}
    (hloc : LocallyIntegrableOn ϕ (Ioi 0)) (S : Finset ℂ) (m : ℂ → ℕ) (c : ℂ → ℕ → ℂ) :
    LocallyIntegrableOn ((Ioc 0 1).indicator (mellinAsymptoticRemainder ϕ S m c)) (Ioi 0) := by
  have hsum_cont : ContinuousOn (fun u : ℝ ↦ ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
      c α k * (u : ℂ) ^ α * (Real.log u : ℂ) ^ (k - 1)) (Ioi 0) :=
    continuousOn_finsetSum S fun α _ ↦ continuousOn_finsetSum _ fun k _ ↦
      continuousOn_of_forall_continuousAt fun u hu ↦
        (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu.ne'))).mul
          ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu.ne')).pow _)
  have hrem_loc : LocallyIntegrableOn (mellinAsymptoticRemainder ϕ S m c) (Ioi 0) := by
    rw [mellinAsymptoticRemainder_def]
    exact hloc.sub fun x hx ↦
      let ⟨U, hU, hUint⟩ := (hsum_cont.locallyIntegrableOn measurableSet_Ioi) x hx
      ⟨U, hU, hUint.indicator measurableSet_Ioc⟩
  exact fun x hx ↦ let ⟨U, hU, hUint⟩ := hrem_loc x hx; ⟨U, hU, hUint.indicator measurableSet_Ioc⟩

private lemma isBigO_indicator_Ioc_rem_nhdsGT {A : ℝ} {S : Finset ℂ} {m : ℂ → ℕ}
    {c : ℂ → ℕ → ℂ} {ϕ : ℝ → ℂ}
    (hrem : (fun t : ℝ ↦ ϕ t - ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
        c α k * (t : ℂ) ^ α * (Real.log t : ℂ) ^ (k - 1))
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-A))) :
    (Ioc 0 1).indicator (mellinAsymptoticRemainder ϕ S m c) =O[𝓝[>] (0 : ℝ)] (· ^ (-A)) :=
  hrem.congr' (Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one)
    fun t (ht : t ∈ Ioc (0 : ℝ) 1) ↦ by
      rw [indicator_of_mem ht, mellinAsymptoticRemainder_apply, indicator_of_mem ht])
    EventuallyEq.rfl

private lemma mellinConvergent_indicator_Ioi_of_lt {a b : ℝ} {ϕ : ℝ → ℂ} {s : ℂ}
    (hab : a < b) (hloc : LocallyIntegrableOn ϕ (Ioi 0))
    (hconv : ∀ σ : ℝ, σ ∈ Ioo a b → MellinConvergent ϕ σ) (hs : s.re < b) :
    MellinConvergent ((Ioi 1).indicator ϕ) s := by
  obtain ⟨σ, hσ_lo, hσ_hi⟩ := exists_between (max_lt hab hs)
  have hσ_mem : σ ∈ Ioo a b := ⟨(le_max_left a s.re).trans_lt hσ_lo, hσ_hi⟩
  have hs_lt : s.re < σ := (le_max_right a s.re).trans_lt hσ_lo
  have hM : Integrable (fun t : ℝ ↦ (t : ℂ) ^ ((σ : ℂ) - 1) • ϕ t) (volume.restrict (Ioi 1)) :=
    (hconv σ hσ_mem).mono_set (Ioi_subset_Ioi zero_le_one)
  rw [TauCeti.mellinConvergent_indicator_Ioi_iff zero_le_one, IntegrableOn]
  refine hM.norm.mono' ?_ ?_
  · refine (ContinuousOn.aestronglyMeasurable (f := fun t : ℝ ↦ (t : ℂ) ^ (s - 1))
      (continuousOn_of_forall_continuousAt fun t ht ↦
        Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (zero_lt_one.trans ht).ne'))
      measurableSet_Ioi).smul (hloc.aestronglyMeasurable.mono_set (Ioi_subset_Ioi zero_le_one))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_smul, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [sub_re, one_re, ofReal_re]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) (norm_nonneg _)

private lemma analyticOnNhd_mellin_indicator_Ioi_of_lt {a b : ℝ} {ϕ : ℝ → ℂ}
    (hab : a < b) (hloc : LocallyIntegrableOn ϕ (Ioi 0))
    (hconv : ∀ σ : ℝ, σ ∈ Ioo a b → MellinConvergent ϕ σ) :
    AnalyticOnNhd ℂ (mellin ((Ioi 1).indicator ϕ)) {s : ℂ | s.re < b} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt Complex.continuous_re continuous_const)
  rw [show mellin ((Ioi 1).indicator ϕ) =
      fun s : ℂ ↦ ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * ϕ t from
    funext fun s ↦ by simpa [smul_eq_mul] using TauCeti.mellin_indicator_Ioi ϕ zero_le_one s]
  intro s₀ (hs₀ : s₀.re < b)
  obtain ⟨σ, hσ_lo, hσ_hi⟩ := exists_between (max_lt hab hs₀)
  have hσ_mem : σ ∈ Ioo a b := ⟨(le_max_left a s₀.re).trans_lt hσ_lo, hσ_hi⟩
  let δ : ℝ := (σ - s₀.re) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr ((le_max_right a s₀.re).trans_lt hσ_lo))
  let σ₁ : ℝ := s₀.re + δ
  let F : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ (z - 1) * ϕ t
  let F' : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ (z - 1) * (Real.log t : ℂ) * ϕ t
  let bound : ℝ → ℝ := fun t ↦ (1 / δ) * (t ^ (σ - 1) * ‖ϕ t‖)
  have hϕ_m : AEStronglyMeasurable ϕ (volume.restrict (Ioi 1)) :=
    hloc.aestronglyMeasurable.mono_set (Ioi_subset_Ioi zero_le_one)
  have hF_int : Integrable (F s₀) (volume.restrict (Ioi 1)) := by
    have h := (TauCeti.mellinConvergent_indicator_Ioi_iff zero_le_one).mp
      (mellinConvergent_indicator_Ioi_of_lt hab hloc hconv hs₀)
    simpa [F, smul_eq_mul, IntegrableOn] using h
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds s₀ hδ)
    (Eventually.of_forall fun z ↦ AEStronglyMeasurable.mul
      ((continuousOn_of_forall_continuousAt fun t ht ↦
        Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (zero_lt_one.trans ht).ne'))
        |>.aestronglyMeasurable measurableSet_Ioi) hϕ_m)
    hF_int
    (AEStronglyMeasurable.mul ((continuousOn_of_forall_continuousAt fun t ht ↦
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (zero_lt_one.trans ht).ne')).mul
        (Complex.continuous_ofReal.continuousAt.comp
          (Real.continuousAt_log (zero_lt_one.trans ht).ne'))).aestronglyMeasurable
      measurableSet_Ioi) hϕ_m)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht z hz ↦ ?_)
    ((((mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hloc.aestronglyMeasurable).mp
      (hconv σ hσ_mem)).mono_set (Ioi_subset_Ioi zero_le_one)).const_mul (1 / δ))
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht z _ ↦ ?_)).2.differentiableAt
      |>.differentiableWithinAt
  · have ht0 : 0 < t := zero_lt_one.trans ht
    have hz_re : z.re ≤ σ₁ := by
      have h1 := Complex.re_le_norm (z - s₀); have h2 := mem_ball_iff_norm.mp hz
      dsimp only [σ₁]; linarith [Complex.sub_re z s₀]
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
    have hlog_le : Real.log t ≤ (1 / δ) * t ^ δ := by
      have h2 := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 δ)).trans
        (sub_le_self _ zero_le_one)
      rw [Real.log_rpow ht0 δ] at h2
      calc Real.log t = (1 / δ) * (δ * Real.log t) := by field_simp [hδ.ne']
        _ ≤ (1 / δ) * t ^ δ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hmul_pow : t ^ (σ₁ - 1) * t ^ δ = t ^ (σ - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; dsimp only [σ₁, δ]; ring
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
      Real.norm_of_nonneg hlog_nn, sub_re, one_re]
    calc t ^ (z.re - 1) * Real.log t * ‖ϕ t‖
        ≤ (t ^ (σ₁ - 1) * ((1 / δ) * t ^ δ)) * ‖ϕ t‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) hlog_le hlog_nn
            (Real.rpow_pos_of_pos ht0 _).le) (norm_nonneg _)
      _ = (1 / δ) * (t ^ (σ - 1) * ‖ϕ t‖) := by rw [mul_left_comm, hmul_pow]; ring
  · have ht0 : 0 < t := zero_lt_one.trans ht
    refine (HasDerivAt.mul_const ?_ (ϕ t))
    convert ((hasDerivAt_id' z).sub_const 1).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr ht0.ne')) using 1
    rw [Complex.ofReal_log ht0.le]; ring

private lemma hasMellin_mellinAsymptoticRemainder {A : ℝ} {S : Finset ℂ}
    {m : ℂ → ℕ} {c : ℂ → ℕ → ℂ} {ϕ : ℝ → ℂ}
    (hloc : LocallyIntegrableOn ϕ (Ioi 0))
    (hrem : (fun t : ℝ ↦ ϕ t - ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
        c α k * (t : ℂ) ^ α * (Real.log t : ℂ) ^ (k - 1))
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-A)))
    {s : ℂ} (hsA : A < s.re) (hIoi : MellinConvergent ((Ioi 1).indicator ϕ) s) :
    HasMellin (mellinAsymptoticRemainder ϕ S m c) s
      (mellin ((Ioc 0 1).indicator (mellinAsymptoticRemainder ϕ S m c)) s +
        mellin ((Ioi 1).indicator ϕ) s) := by
  let ψ := mellinAsymptoticRemainder ϕ S m c
  have hIoc_top : (Ioc 0 1).indicator ψ =O[atTop] (· ^ (-(s.re + 1))) := by
    refine IsBigO.of_bound 0 ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
    simp [indicator_of_notMem (fun h : t ∈ Ioc (0 : ℝ) 1 ↦ not_lt_of_ge h.2 ht)]
  have hIoc_conv := mellinConvergent_of_isBigO_rpow
    (locallyIntegrableOn_indicator_Ioc_rem hloc S m c) hIoc_top (lt_add_one s.re)
    (isBigO_indicator_Ioc_rem_nhdsGT hrem) hsA
  have hadd := hasMellin_add hIoc_conv hIoi
  have hpt : EqOn (fun t : ℝ ↦
      (Ioc 0 1).indicator (mellinAsymptoticRemainder ϕ S m c) t + (Ioi 1).indicator ϕ t)
      (mellinAsymptoticRemainder ϕ S m c) (Ioi 0) := fun t ht ↦ by
    dsimp only
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [indicator_of_mem (mem_Ioc.mpr ⟨ht, ht1⟩), indicator_of_notMem (not_lt_of_ge ht1),
        add_zero]
    · rw [indicator_of_notMem (fun h : t ∈ Ioc (0 : ℝ) 1 ↦ h.2.not_gt ht1),
        indicator_of_mem (mem_Ioi.mpr ht1), zero_add, mellinAsymptoticRemainder_apply,
        indicator_of_notMem (fun h : t ∈ Ioc (0 : ℝ) 1 ↦ h.2.not_gt ht1), sub_zero]
  refine ⟨hadd.1.congr_fun (fun t ht ↦ by simp [hpt ht]) measurableSet_Ioi, ?_⟩
  rw [← hadd.2, mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [hpt ht]

private lemma analyticOnNhd_mellin_mellinAsymptoticRemainder {A a b : ℝ} {S : Finset ℂ}
    {m : ℂ → ℕ} {c : ℂ → ℕ → ℂ} {ϕ : ℝ → ℂ}
    (hab : a < b) (hloc : LocallyIntegrableOn ϕ (Ioi 0))
    (hconv : ∀ σ : ℝ, σ ∈ Ioo a b → MellinConvergent ϕ σ)
    (hrem : (fun t : ℝ ↦ ϕ t - ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
        c α k * (t : ℂ) ^ α * (Real.log t : ℂ) ^ (k - 1))
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-A))) :
    AnalyticOnNhd ℂ (mellin (mellinAsymptoticRemainder ϕ S m c))
      (Complex.HadamardThreeLines.verticalStrip A b) := by
  have hIoc_top : (Ioc 0 1).indicator (mellinAsymptoticRemainder ϕ S m c) =O[atTop] (· ^ (-b)) :=
    IsBigO.of_bound 0 ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ by
      simp [indicator_of_notMem (fun h : t ∈ Ioc (0 : ℝ) 1 ↦ not_lt_of_ge h.2 ht)])
  have hAn_sum := (analyticOnNhd_mellin_verticalStrip
    (locallyIntegrableOn_indicator_Ioc_rem hloc S m c) hIoc_top
    (isBigO_indicator_Ioc_rem_nhdsGT hrem)).add
    ((analyticOnNhd_mellin_indicator_Ioi_of_lt hab hloc hconv).mono fun _ hs ↦ hs.2)
  exact fun s hs ↦ (hAn_sum s hs).congr
    (Filter.Eventually.mono ((TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip A b).mem_nhds
      hs) fun z hz ↦ (hasMellin_mellinAsymptoticRemainder hloc hrem hz.1
        (mellinConvergent_indicator_Ioi_of_lt hab hloc hconv hz.2)).2.symm)

private lemma hasMellin_congr_Ioi_aux {f₁ f₂ : ℝ → ℂ} {s : ℂ} {v : ℂ}
    (h : EqOn f₁ f₂ (Ioi 0)) (hf₁ : HasMellin f₁ s v) : HasMellin f₂ s v := by
  refine ⟨hf₁.1.congr_fun (fun t ht ↦ congr_arg _ (h ht)) measurableSet_Ioi, ?_⟩
  rw [← hf₁.2, mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congr_arg _ (h ht).symm

private lemma hasMellin_finset_sum_aux {κ : Type*} (T : Finset κ) {g : κ → ℝ → ℂ} {v : κ → ℂ}
    {s : ℂ} (hg : ∀ k ∈ T, HasMellin (g k) s (v k)) :
    HasMellin (fun t : ℝ ↦ ∑ k ∈ T, g k t) s (∑ k ∈ T, v k) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨by simp [MellinConvergent, IntegrableOn], by simp [mellin]⟩
  | insert k₀ T hk₀ ih =>
    have h0 := hg k₀ (Finset.mem_insert_self k₀ T)
    have hT := ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
    have hadd := hasMellin_add h0.1 hT.1
    rw [h0.2, hT.2, ← Finset.sum_insert hk₀] at hadd
    exact hasMellin_congr_Ioi_aux (fun t _ ↦ (Finset.sum_insert hk₀).symm) hadd

private lemma hasMellin_polar_sum {S : Finset ℂ} {m : ℂ → ℕ} {c : ℂ → ℕ → ℂ} {s : ℂ}
    (hs_α : ∀ α ∈ S, 0 < (s + α).re) :
    HasMellin ((Ioc 0 1).indicator fun u : ℝ ↦
      ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α), c α k * (u : ℂ) ^ α * (Real.log u : ℂ) ^ (k - 1)) s
      (∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
        c α k * ((-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) / (s + α) ^ k)) := by
  refine hasMellin_congr_Ioi_aux (f₁ := fun u : ℝ ↦ ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
      (Ioc 0 1).indicator (fun t : ℝ ↦ c α k * (t : ℂ) ^ α * (Real.log t : ℂ) ^ (k - 1)) u)
    (fun u _ ↦ by by_cases hu : u ∈ Ioc (0 : ℝ) 1 <;> simp [hu])
    (hasMellin_finset_sum_aux S fun α hα ↦ hasMellin_finset_sum_aux (Finset.Icc 1 (m α))
      fun k hk ↦ ?_)
  have hterm := hasMellin_indicator_Ioc_cpow_mul_log_pow α (k - 1) (hs_α α hα)
  have hsm := hasMellin_const_smul hterm.1 (c α k)
  rw [hterm.2, smul_eq_mul, Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1] at hsm
  exact hasMellin_congr_Ioi_aux
    (fun u _ ↦ by by_cases hu : u ∈ Ioc (0 : ℝ) 1 <;> simp [hu, smul_eq_mul, mul_assoc]) hsm

/-- **Meromorphic continuation from asymptotic expansion at `0⁺`**: if `ϕ : ℝ → ℂ` is locally
integrable on `(0, ∞)`, Mellin convergent on `(a, b)` (`A ≤ a < b`), and admits a small-`t`
asymptotic expansion with remainder `O(t ^ (-A))` as `t → 0⁺`, then
`mellinAsymptoticContinuation ϕ S m c` continues `mellin ϕ` meromorphically to `verticalStrip A b`,
holomorphically away from `-S`, with exact pole order `-(m α : ℤ)` at every `-α` (`α ∈ S`). -/
theorem meromorphic_continuation_of_asymptotic_expansion
    {A a b : ℝ} (hAa : A ≤ a) (hab : a < b)
    {S : Finset ℂ} {m : ℂ → ℕ} {c : ℂ → ℕ → ℂ}
    (hS_re : ∀ α ∈ S, A < (-α).re ∧ (-α).re ≤ a)
    (hS_ord : ∀ α ∈ S, 1 ≤ m α)
    (hc_ne : ∀ α ∈ S, c α (m α) ≠ 0)
    {ϕ : ℝ → ℂ}
    (hloc : LocallyIntegrableOn ϕ (Set.Ioi 0))
    (hconv : ∀ σ : ℝ, σ ∈ Set.Ioo a b → MellinConvergent ϕ σ)
    (hrem : (fun t : ℝ ↦ ϕ t - ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
        c α k * (t : ℂ) ^ α * (Real.log t : ℂ) ^ (k - 1))
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-A))) :
    let F := mellinAsymptoticContinuation ϕ S m c
    MeromorphicOn F (Complex.HadamardThreeLines.verticalStrip A b) ∧
    DifferentiableOn ℂ F
      (Complex.HadamardThreeLines.verticalStrip A b \ (S.image (-·) : Set ℂ)) ∧
    (∀ α ∈ S, meromorphicOrderAt F (-α) = -(m α : ℤ)) ∧
    (∀ s ∈ Complex.HadamardThreeLines.verticalStrip a b, HasMellin ϕ s (F s)) := by
  classical
  dsimp only
  have hAn_rem := analyticOnNhd_mellin_mellinAsymptoticRemainder hab hloc hconv hrem
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs; rw [mellinAsymptoticContinuation_def]
    exact (hAn_rem s hs).meromorphicAt.add
      (MeromorphicAt.fun_sum fun α _ ↦ MeromorphicAt.fun_sum fun k _ ↦ by fun_prop)
  · rw [mellinAsymptoticContinuation_def]
    refine (hAn_rem.differentiableOn.mono sdiff_subset).add fun s hs ↦
      (DifferentiableAt.fun_sum fun α hα ↦ DifferentiableAt.fun_sum fun k _ ↦
        (differentiableAt_const _).mul ((differentiableAt_const _).div
          ((differentiableAt_id.add_const α).pow k) (pow_ne_zero k fun h0 ↦
            hs.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨α, hα, (eq_neg_of_add_eq_zero_left h0).symm⟩))))).differentiableWithinAt
  · intro α hα
    have hα_mem : (-α) ∈ Complex.HadamardThreeLines.verticalStrip A b :=
      ⟨(hS_re α hα).1, (hS_re α hα).2.trans_lt hab⟩
    let R : ℂ → ℂ := fun s ↦ mellin (mellinAsymptoticRemainder ϕ S m c) s +
      ∑ α' ∈ S.erase α, ∑ k ∈ Finset.Icc 1 (m α'),
        c α' k * ((-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) / (s + α') ^ k)
    let P : ℂ → ℂ := fun s ↦ ∑ k ∈ Finset.Icc 1 (m α),
      c α k * ((-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) / (s + α) ^ k)
    have hRP_eq : mellinAsymptoticContinuation ϕ S m c = R + P := by
      ext s; rw [Pi.add_apply, mellinAsymptoticContinuation_apply, ← Finset.add_sum_erase S _ hα]
      dsimp only [R, P]; ring
    have hR_an : AnalyticAt ℂ R (-α) := (hAn_rem (-α) hα_mem).add
      (Finset.analyticAt_fun_sum _ fun α' hα' ↦ Finset.analyticAt_fun_sum _ fun k _ ↦
        analyticAt_const.mul (analyticAt_const.div ((analyticAt_id.add analyticAt_const).pow k)
          (pow_ne_zero k fun h0 ↦ Finset.ne_of_mem_erase hα' (neg_add_eq_zero.mp h0).symm)))
    let Q : Polynomial ℂ := ∑ k ∈ Finset.Icc 1 (m α),
      Polynomial.C (c α k * ((-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ))) * Polynomial.X ^ k
    have hPQ : P = fun s ↦ Q.eval (s - (-α))⁻¹ := funext fun s ↦ by
      dsimp only [P, Q]; rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        sub_neg_eq_add, inv_pow, ← div_eq_mul_inv]; ring
    have hQ_coeff : Q.coeff (m α) =
        c α (m α) * ((-1 : ℂ) ^ (m α - 1) * ((m α - 1).factorial : ℂ)) := by
      dsimp only [Q]; rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single (m α) (fun _ _ hk ↦ ite_eq_right hk.symm)
        (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hS_ord α hα, le_rfl⟩) h), ite_eq_left rfl]
    have hQ_coeff_ne : Q.coeff (m α) ≠ 0 := by
      rw [hQ_coeff]
      exact mul_ne_zero (hc_ne α hα) (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    have hQ_deg : Q.natDegree = m α := le_antisymm
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_Icc.mp hk).2)
      (Polynomial.le_natDegree_of_ne_zero hQ_coeff_ne)
    have hP_ord : meromorphicOrderAt P (-α) = -(m α : ℤ) := by
      rw [hPQ, TauCeti.meromorphicOrderAt_eval_inv_sub (fun h0 ↦ hQ_coeff_ne (by simp [h0])) (-α),
        hQ_deg]; rfl
    have hlt : meromorphicOrderAt P (-α) < meromorphicOrderAt R (-α) := by
      rw [hP_ord]
      exact (WithTop.coe_lt_coe.mpr (by have := hS_ord α hα; omega) :
        ((-(m α : ℤ) : ℤ) : WithTop ℤ) < 0).trans_le hR_an.meromorphicOrderAt_nonneg
    rw [hRP_eq, meromorphicOrderAt_add_eq_right_of_lt hR_an.meromorphicAt hlt, hP_ord]
  · intro s hs
    have hs_α : ∀ α ∈ S, 0 < (s + α).re := fun α hα ↦ by
      rw [Complex.add_re]
      have hre := (hS_re α hα).2; simp only [Complex.neg_re] at hre; linarith [hs.1]
    have hrem_has := hasMellin_mellinAsymptoticRemainder hloc hrem (hAa.trans_lt hs.1)
      (mellinConvergent_indicator_Ioi_of_lt hab hloc hconv hs.2)
    have hpol := hasMellin_polar_sum (m := m) (c := c) hs_α
    have htot := hasMellin_add hrem_has.1 hpol.1
    rw [hpol.2, ← mellinAsymptoticContinuation_apply] at htot
    exact hasMellin_congr_Ioi_aux (fun t _ ↦ by simp [mellinAsymptoticRemainder_apply]) htot

/-- Half-plane (`b = +∞`) corollary of
`MeasureTheory.meromorphic_continuation_of_asymptotic_expansion`: when `ϕ` is Mellin convergent
on all `σ > a`, `mellinAsymptoticContinuation ϕ S m c` continues `mellin ϕ` meromorphically to
`{s : ℂ | A < s.re}` with exact pole orders `-(m α : ℤ)` at `-α` (`α ∈ S`). -/
theorem meromorphic_continuation_of_asymptotic_expansion_halfPlane
    {A a : ℝ} (hAa : A ≤ a)
    {S : Finset ℂ} {m : ℂ → ℕ} {c : ℂ → ℕ → ℂ}
    (hS_re : ∀ α ∈ S, A < (-α).re ∧ (-α).re ≤ a)
    (hS_ord : ∀ α ∈ S, 1 ≤ m α)
    (hc_ne : ∀ α ∈ S, c α (m α) ≠ 0)
    {ϕ : ℝ → ℂ}
    (hloc : LocallyIntegrableOn ϕ (Set.Ioi 0))
    (hconv : ∀ σ : ℝ, a < σ → MellinConvergent ϕ σ)
    (hrem : (fun t : ℝ ↦ ϕ t - ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
        c α k * (t : ℂ) ^ α * (Real.log t : ℂ) ^ (k - 1))
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-A))) :
    let F := mellinAsymptoticContinuation ϕ S m c
    MeromorphicOn F {s : ℂ | A < s.re} ∧
    DifferentiableOn ℂ F ({s : ℂ | A < s.re} \ (S.image (-·) : Set ℂ)) ∧
    (∀ α ∈ S, meromorphicOrderAt F (-α) = -(m α : ℤ)) ∧
    (∀ s : ℂ, a < s.re → HasMellin ϕ s (F s)) := by
  dsimp only
  have hstrip : ∀ b : ℝ, a < b →
      MeromorphicOn (mellinAsymptoticContinuation ϕ S m c)
        (Complex.HadamardThreeLines.verticalStrip A b) ∧
      DifferentiableOn ℂ (mellinAsymptoticContinuation ϕ S m c)
        (Complex.HadamardThreeLines.verticalStrip A b \ (S.image (-·) : Set ℂ)) ∧
      (∀ α ∈ S, meromorphicOrderAt (mellinAsymptoticContinuation ϕ S m c) (-α) = -(m α : ℤ)) ∧
      (∀ s ∈ Complex.HadamardThreeLines.verticalStrip a b,
        HasMellin ϕ s (mellinAsymptoticContinuation ϕ S m c s)) := fun b hab ↦
    meromorphic_continuation_of_asymptotic_expansion hAa hab hS_re hS_ord hc_ne hloc
      (fun σ hσ ↦ hconv σ hσ.1) hrem
  refine ⟨fun s hs ↦ (hstrip (max (a + 1) (s.re + 1))
    (lt_of_lt_of_le (lt_add_one a) (le_max_left _ _))).1 s
      ⟨hs, lt_of_lt_of_le (lt_add_one s.re) (le_max_right _ _)⟩, ?_,
    (hstrip (a + 1) (lt_add_one a)).2.2.1, fun s hs ↦
      (hstrip (s.re + 1) (hs.trans (lt_add_one s.re))).2.2.2 s ⟨hs, lt_add_one s.re⟩⟩
  intro s hs
  let b : ℝ := max (a + 1) (s.re + 1)
  have hopen_b : IsOpen (Complex.HadamardThreeLines.verticalStrip A b \ (S.image (-·) : Set ℂ)) :=
    (TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip A b).sdiff
      (Finset.finite_toSet _).isClosed
  exact ((hstrip b (lt_of_lt_of_le (lt_add_one a) (le_max_left _ _))).2.1.differentiableAt
    (hopen_b.mem_nhds ⟨⟨hs.1, lt_of_lt_of_le (lt_add_one s.re) (le_max_right _ _)⟩, hs.2⟩))
      |>.differentiableWithinAt

end MeromorphicContinuation

/-! ### Example -/

section Witness

/-- Concrete example of meromorphic continuation from a small-`t` asymptotic expansion:
`ϕ(t) = (Real.exp (-t) : ℂ)` satisfies `exp (-t) - 1 = O(t ^ (1 / 2))` as `t → 0⁺`, so
`mellinAsymptoticContinuation ϕ {0} (fun _ ↦ 1) (fun _ _ ↦ 1)` continues `mellin ϕ`
meromorphically to `verticalStrip (-1 / 2) 2` with a simple pole at `0` of residue `1` and value
`1` at `s = 1`. -/
theorem exists_asymptotic_mellin_continuation_witness :
    let ϕ : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
    let F : ℂ → ℂ := mellinAsymptoticContinuation ϕ {0} (fun _ ↦ 1) (fun _ _ ↦ 1)
    MeromorphicOn F (Complex.HadamardThreeLines.verticalStrip (-(1 / 2 : ℝ)) 2) ∧
    DifferentiableOn ℂ F
      (Complex.HadamardThreeLines.verticalStrip (-(1 / 2 : ℝ)) 2 \ {0}) ∧
    meromorphicOrderAt F 0 = (-1 : ℤ) ∧
    (∀ s ∈ Complex.HadamardThreeLines.verticalStrip (1 / 2 : ℝ) 2, HasMellin ϕ s (F s)) ∧
    TauCeti.Contour.residue F 0 = 1 ∧
    F 1 = 1 := by
  dsimp only
  let ϕ : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
  let F : ℂ → ℂ := mellinAsymptoticContinuation ϕ {0} (fun _ ↦ 1) (fun _ _ ↦ 1)
  have hloc : LocallyIntegrableOn ϕ (Ioi 0) :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp continuous_neg)).locallyIntegrable.locallyIntegrableOn _
  have hconv : ∀ σ : ℝ, σ ∈ Ioo (1 / 2 : ℝ) 2 → MellinConvergent ϕ σ := fun σ hσ ↦ by
    simpa [ϕ] using TauCeti.mellinConvergent_exp_neg_mul zero_lt_one
      (show 0 < (σ : ℂ).re by simp only [Complex.ofReal_re]; linarith [hσ.1])
  have hrem : (fun t : ℝ ↦ ϕ t - ∑ α ∈ ({0} : Finset ℂ), ∑ k ∈ Finset.Icc 1 1,
      (1 : ℂ) * (t : ℂ) ^ α * (Real.log t : ℂ) ^ (k - 1))
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-(-(1 / 2 : ℝ)))) := by
    refine IsBigO.of_bound 1 (Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
    have hle1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)
    rw [show ϕ t - ∑ α ∈ ({0} : Finset ℂ), ∑ k ∈ Finset.Icc 1 1,
        (1 : ℂ) * (t : ℂ) ^ α * (Real.log t : ℂ) ^ (k - 1) = ((Real.exp (-t) - 1 : ℝ) : ℂ)
        from by simp [ϕ],
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle1),
      neg_sub, neg_neg, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact (by linarith [Real.add_one_le_exp (-t)] : 1 - Real.exp (-t) ≤ t).trans (by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num : (1 / 2 : ℝ) ≤ 1))
  obtain ⟨hmero, hdiff, hord, hhasM⟩ := meromorphic_continuation_of_asymptotic_expansion
    (A := -(1 / 2 : ℝ)) (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
    (S := {0}) (m := fun _ ↦ 1) (c := fun _ _ ↦ 1)
    (fun α hα ↦ by rw [Finset.mem_singleton.mp hα]; norm_num)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ one_ne_zero) hloc hconv hrem
  have hAn_rem := analyticOnNhd_mellin_mellinAsymptoticRemainder
    (by norm_num : (1 / 2 : ℝ) < 2) hloc hconv hrem
  have hres : TauCeti.Contour.residue F 0 = 1 := by
    have hFeq : F = (mellin (mellinAsymptoticRemainder ϕ {0} (fun _ ↦ 1) (fun _ _ ↦ 1))) +
        fun s : ℂ ↦ (1 : ℂ) / (s - 0) ^ (0 + 1) := by
      ext s; simp [F, mellinAsymptoticContinuation_apply]
    have hrem_an := hAn_rem 0
      (by rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]; norm_num)
    rw [hFeq, TauCeti.Contour.residue_add hrem_an.meromorphicAt (by fun_prop),
      TauCeti.Contour.residue_eq_zero_of_analyticAt hrem_an, zero_add,
      TauCeti.Contour.residue_const_div_sub_pow]
    simp
  have hF1 : F 1 = 1 := by
    have h1 := (hhasM 1
      (by rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]; norm_num)).2
    have hm1 : mellin ϕ 1 = 1 := by
      rw [show mellin ϕ 1 = Complex.Gamma 1 from by
        rw [Complex.Gamma_eq_integral (by norm_num : 0 < (1 : ℂ).re), Complex.GammaIntegral, mellin]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _, Complex.Gamma_one]
    exact h1.symm.trans hm1
  refine ⟨hmero, ?_, ?_, hhasM, hres, hF1⟩
  · simpa [F, ϕ] using hdiff
  · simpa [F, ϕ] using hord 0 (Finset.mem_singleton_self 0)

end Witness

end MeasureTheory
