/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BooleanFunction.NoiseOperator
public import PaperLib.Analysis.BooleanFunction.Tribes
public import PaperLib.Analysis.BooleanFunction.Majority

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Monotone Boolean Noise Stability, Recursive Majority, Tribes, and Hybrid Rerandomization

Monotone Boolean noise stability, recursive $3$-majority amplification, exact and asymptotic noise
stability for Ben-Or--Linial tribes and balanced tribes, and coupled product-measure Cauchy--Schwarz
and hybrid rerandomization bounds under standard Lean axioms.

## References

- Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  DOI `10.1017/cbo9781139814782`.
- Michael Ben-Or and Nathan Linial, *A Robust Noncryptographic Protocol for Collective Coin
  Flipping*, SIAM J. Discrete Math. 2 (1989), 159--165, DOI `10.1137/0402020`.
-/

public section
noncomputable section

open BooleanFunction
open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true boolSign_not boolSign_mul_self
  boolSign_sq boolSign_eq_one_or_neg_one)

namespace PaperLib.BooleanFunction

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

private lemma sum_pi_prod {α β : Type*} [Fintype α] [Fintype β] [inst : Fintype (α → β)]
    (f : α → β → ℝ) :
    (@Finset.univ (α → β) inst).sum (fun g ↦ ∏ i : α, f i (g i)) = ∏ i : α, ∑ b : β, f i b := by
  classical
  rw [show (@Finset.univ (α → β) inst) = (@Finset.univ (α → β) Pi.instFintype) by
    ext x; simp [@Finset.mem_univ _ Pi.instFintype], ← Fintype.prod_sum f]
private lemma bool_eq_true_of_true_le {b : Bool} (h : true ≤ b) : b = true := by
  cases b <;> [exact absurd h (by decide); rfl]

/-! ### Section 1: Noise-Stability Monotonicity and Balanced Monotone Lower Bounds -/

section MonotoneBounds

variable {ι : Type*}

private lemma antitone_boolSign_comp {g : Ω[ι] → Bool} (hg : Monotone g) :
    Antitone (fun x ↦ σ (g x)) := fun x y hxy ↦ by
  have hle : g x ≤ g y := hg hxy
  cases hx : g x <;> cases hy : g y <;> dsimp only
  · rw [hx, hy]
  · rw [hx, hy, boolSign_false, boolSign_true]; norm_num
  · rw [hx, hy] at hle; exact absurd (bool_eq_true_of_true_le hle) (by decide)
  · rw [hx, hy]
private lemma isBoolValued_neg {f : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    IsBoolValued (fun x ↦ -f x) := isBoolValued_iff.mpr fun x ↦ by
  rcases isBoolValued_iff.mp hf x with h | h <;> [right; left] <;> linarith

variable [Fintype ι]

/-- Noise stability is monotone nondecreasing on $\rho \ge 0$. -/
@[gcongr] theorem noiseStab_mono_of_nonneg {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂)
    (f : Ω[ι] → ℝ) : noiseStab ρ₁ f ≤ noiseStab ρ₂ f := by
  rw [noiseStab_eq_sum_fourierCoeff_sq, noiseStab_eq_sum_fourierCoeff_sq]
  exact Finset.sum_le_sum fun S _ ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ₁ hρ₁₂ S.card) (sq_nonneg _)
/-- For $0 \le \delta \le 1 / 2$, $\mathrm{Stab}_{1-2\delta}(f) \le \mathrm{Stab}_{1-\delta}(f)$. -/
theorem noiseStab_one_sub_two_mul_le {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) (f : Ω[ι] → ℝ) :
    noiseStab (1 - 2 * δ) f ≤ noiseStab (1 - δ) f :=
  noiseStab_mono_of_nonneg (by linarith) (by linarith) f

/-- For an antitone $\pm 1$-valued function $f$, $\widehat{f}(\{i\}) = \mathrm{Inf}_i(f)$. -/
theorem fourierCoeff_singleton_eq_coordInf_of_antitone {f : Ω[ι] → ℝ}
    (hf_bool : IsBoolValued f) (hf_anti : Antitone f) (i : ι) :
    fourierCoeff f {i} = coordInf i f := by classical
  rw [show fourierCoeff f {i} = cubeExpect (fun x ↦ coordDiff i f x) by
    rw [fourierCoeff_def, cubeInner_def]; simp_rw [walshChar_singleton]
    rw [cubeExpect_split_coord i]; congr 1; ext x
    simp only [coordDiff_apply, Function.update_self, boolSign_false, boolSign_true]; ring,
    coordInf_def]; congr 1; ext x
  have hle : Function.update x i false ≤ Function.update x i true := fun j ↦ by
    by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
  have hge : 0 ≤ coordDiff i f x := by rw [coordDiff_apply]; linarith [hf_anti hle]
  rcases hf_bool.coordDiff_mem i x with h0 | h1 | hm1 <;> [rw [h0]; rw [h1]; linarith] <;> norm_num

private lemma coordInf_neg (i : ι) (f : Ω[ι] → ℝ) :
    coordInf i (fun x ↦ -f x) = coordInf i f := by classical
  rw [coordInf_def, coordInf_def]; congr 1; ext x; simp only [coordDiff_apply]; ring

/-- For a monotone $\pm 1$-valued function $f$, $\widehat{f}(\{i\}) = -\mathrm{Inf}_i(f)$. -/
theorem fourierCoeff_singleton_eq_neg_coordInf_of_monotone {f : Ω[ι] → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f) (i : ι) :
    fourierCoeff f {i} = -coordInf i f := by
  have h1 := fourierCoeff_singleton_eq_coordInf_of_antitone (isBoolValued_neg hf_bool)
    (fun _ _ h ↦ neg_le_neg (hf_mono h)) i
  rw [fourierCoeff_neg, coordInf_neg] at h1; linarith
/-- For monotone $g$, $\widehat{\sigma \circ g}(\{i\}) = \mathrm{Inf}_i(\sigma \circ g)$. -/
theorem fourierCoeff_boolSign_comp_singleton_of_monotone {g : Ω[ι] → Bool} (hg : Monotone g)
    (i : ι) : fourierCoeff (fun x ↦ σ (g x)) {i} = coordInf i (fun x ↦ σ (g x)) :=
  fourierCoeff_singleton_eq_coordInf_of_antitone
    (isBoolValued_iff.mpr fun x ↦ boolSign_eq_one_or_neg_one (g x)) (antitone_boolSign_comp hg) i

private lemma fourierWeight_one_eq_sum_singleton (f : Ω[ι] → ℝ) :
    fourierWeight 1 f = ∑ i : ι, fourierCoeff f {i} ^ 2 := by classical
  rw [fourierWeight_def]; symm
  refine Finset.sum_bij (fun i _ ↦ ({i} : Finset ι))
    (fun i _ ↦ by simp [Finset.mem_powersetCard]) (fun _ _ _ _ h ↦ Finset.singleton_injective h)
    (fun S hS ↦ by
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).right
      exact ⟨a, Finset.mem_univ a, rfl⟩) (fun _ _ ↦ rfl)

/-- Cauchy--Schwarz inequality $\mathbf{I}[f]^2 \le |\iota| \cdot W^1[f]$ for antitone $f$. -/
theorem totalInf_sq_le_card_mul_fourierWeight_one_of_antitone {f : Ω[ι] → ℝ}
    (hf_bool : IsBoolValued f) (hf_anti : Antitone f) :
    totalInf f ^ 2 ≤ (Fintype.card ι : ℝ) * fourierWeight 1 f := by
  rw [show totalInf f = ∑ i : ι, (1 : ℝ) * fourierCoeff f {i} by
    rw [totalInf_def]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [one_mul, fourierCoeff_singleton_eq_coordInf_of_antitone hf_bool hf_anti i],
    fourierWeight_one_eq_sum_singleton]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ ↦ (1 : ℝ)) (fun i ↦ fourierCoeff f {i})

/-- Cauchy--Schwarz bound $\mathbf{I}[f] \le \sqrt{|\iota|}$ for antitone Boolean-valued $f$. -/
theorem totalInf_le_sqrt_card_of_antitone {f : Ω[ι] → ℝ}
    (hf_bool : IsBoolValued f) (hf_anti : Antitone f) :
    totalInf f ≤ Real.sqrt (Fintype.card ι : ℝ) := by
  have hw1 : fourierWeight 1 f ≤ 1 := by
    by_cases hcard : Fintype.card ι = 0
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
      rw [fourierWeight_one_eq_sum_singleton, Finset.sum_eq_zero fun i _ ↦ isEmptyElim i]; norm_num
    · rw [← hf_bool.cubeExpect_sq, ← sum_fourierWeight_eq f]
      exact Finset.single_le_sum (fun k _ ↦ fourierWeight_nonneg k f)
        (Finset.mem_range.mpr (by omega))
  exact Real.le_sqrt_of_sq_le <|
    (totalInf_sq_le_card_mul_fourierWeight_one_of_antitone hf_bool hf_anti).trans <|
      (mul_le_mul_of_nonneg_left hw1 (Nat.cast_nonneg _)).trans_eq (mul_one _)

/-- Cauchy--Schwarz bound $\mathbf{I}[f] \le \sqrt{|\iota|}$ for monotone Boolean-valued $f$. -/
theorem totalInf_le_sqrt_card_of_monotone {f : Ω[ι] → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f) :
    totalInf f ≤ Real.sqrt (Fintype.card ι : ℝ) := by
  rw [show totalInf f = totalInf (fun x ↦ -f x) by
    rw [totalInf_def, totalInf_def]; exact Finset.sum_congr rfl fun i _ ↦ (coordInf_neg i f).symm]
  exact totalInf_le_sqrt_card_of_antitone (isBoolValued_neg hf_bool)
    (fun _ _ h ↦ neg_le_neg (hf_mono h))

/-- Cauchy--Schwarz bound $\mathbf{I}[\sigma \circ g] \le \sqrt{|\iota|}$ for monotone $g$. -/
theorem totalInf_boolSign_comp_le_sqrt_card_of_monotone {g : Ω[ι] → Bool} (hg : Monotone g) :
    totalInf (fun x ↦ σ (g x)) ≤ Real.sqrt (Fintype.card ι : ℝ) :=
  totalInf_le_sqrt_card_of_antitone
    (isBoolValued_iff.mpr fun x ↦ boolSign_eq_one_or_neg_one (g x)) (antitone_boolSign_comp hg)

/-- Every balanced Boolean-valued function ($\mathbb{E}[f] = 0$) satisfies $\mathbf{I}[f] \ge 1$. -/
theorem one_le_totalInf_of_cubeExpect_eq_zero {f : Ω[ι] → ℝ}
    (hf_bool : IsBoolValued f) (hf_bal : cubeExpect f = 0) : 1 ≤ totalInf f :=
  (show cubeVar f = 1 by rw [hf_bool.cubeVar_eq, hf_bal]; norm_num) ▸ cubeVar_le_totalInf f

private lemma card_pos_of_isBoolValued_cubeExpect_eq_zero {f : Ω[ι] → ℝ}
    (hf_bool : IsBoolValued f) (hf_bal : cubeExpect f = 0) : 0 < Fintype.card ι := by
  by_contra h; have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
  rw [show f = fun _ ↦ f (fun i ↦ isEmptyElim i) from funext fun _ ↦ congrArg f
    (funext fun i ↦ isEmptyElim i), cubeExpect_const] at hf_bal
  rcases isBoolValued_iff.mp hf_bool (fun i ↦ isEmptyElim i) with h1 | hm1 <;> linarith

/-- Balanced antitone degree-one weight lower bound $W^1[f] \ge 1 / |\iota|$. -/
theorem inv_card_le_fourierWeight_one_of_antitone {f : Ω[ι] → ℝ}
    (hf_bool : IsBoolValued f) (hf_anti : Antitone f) (hf_bal : cubeExpect f = 0) :
    (1 : ℝ) / (Fintype.card ι : ℝ) ≤ fourierWeight 1 f := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast card_pos_of_isBoolValued_cubeExpect_eq_zero hf_bool hf_bal
  have hinf := one_le_totalInf_of_cubeExpect_eq_zero hf_bool hf_bal
  have hcs := totalInf_sq_le_card_mul_fourierWeight_one_of_antitone hf_bool hf_anti
  rw [div_le_iff₀ hcard]; nlinarith

/-- Balanced monotone degree-one weight lower bound $W^1[f] \ge 1 / |\iota|$. -/
theorem inv_card_le_fourierWeight_one_of_monotone {f : Ω[ι] → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f) (hf_bal : cubeExpect f = 0) :
    (1 : ℝ) / (Fintype.card ι : ℝ) ≤ fourierWeight 1 f := by
  rw [show fourierWeight 1 f = fourierWeight 1 (fun x ↦ -f x) by
    rw [fourierWeight_def, fourierWeight_def]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [fourierCoeff_neg, neg_sq]]
  exact inv_card_le_fourierWeight_one_of_antitone (isBoolValued_neg hf_bool)
    (fun _ _ h ↦ neg_le_neg (hf_mono h)) (by rw [cubeExpect_neg, hf_bal, neg_zero])

/-- Balanced antitone noise-stability lower bound $\mathrm{Stab}_\rho(f) \ge \rho / |\iota|$. -/
theorem div_card_le_noiseStab_of_antitone {f : Ω[ι] → ℝ}
    (hf_bool : IsBoolValued f) (hf_anti : Antitone f) (hf_bal : cubeExpect f = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : ρ / (Fintype.card ι : ℝ) ≤ noiseStab ρ f := by
  have hcard := card_pos_of_isBoolValued_cubeExpect_eq_zero hf_bool hf_bal
  have hw := inv_card_le_fourierWeight_one_of_antitone hf_bool hf_anti hf_bal
  rw [noiseStab_eq_sum_fourierWeight, show ρ / (Fintype.card ι : ℝ) =
    ρ * ((1 : ℝ) / (Fintype.card ι : ℝ)) by ring]
  exact ((mul_le_mul_of_nonneg_left hw hρ).trans_eq (by rw [pow_one])).trans <|
    Finset.single_le_sum (fun k _ ↦ mul_nonneg (pow_nonneg hρ k) (fourierWeight_nonneg k f))
      (Finset.mem_range.mpr (by omega))

/-- Balanced monotone noise-stability lower bound $\mathrm{Stab}_\rho(f) \ge \rho / |\iota|$. -/
theorem div_card_le_noiseStab_of_monotone {f : Ω[ι] → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f) (hf_bal : cubeExpect f = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : ρ / (Fintype.card ι : ℝ) ≤ noiseStab ρ f := by
  rw [show noiseStab ρ f = noiseStab ρ (fun x ↦ -f x) by
    rw [noiseStab_eq_sum_fourierCoeff_sq, noiseStab_eq_sum_fourierCoeff_sq]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [fourierCoeff_neg, neg_sq]]
  exact div_card_le_noiseStab_of_antitone (isBoolValued_neg hf_bool)
    (fun _ _ h ↦ neg_le_neg (hf_mono h)) (by rw [cubeExpect_neg, hf_bal, neg_zero]) hρ

/-- Balanced monotone predicate noise-stability bound $\mathrm{Stab}_\rho \ge \rho / |\iota|$. -/
theorem div_card_le_noiseStab_boolSign_comp_of_monotone {g : Ω[ι] → Bool}
    (hg : Monotone g) (hg_bal : cubeExpect (fun x ↦ σ (g x)) = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : ρ / (Fintype.card ι : ℝ) ≤ noiseStab ρ (fun x ↦ σ (g x)) :=
  div_card_le_noiseStab_of_antitone
    (isBoolValued_iff.mpr fun x ↦ boolSign_eq_one_or_neg_one (g x))
    (antitone_boolSign_comp hg) hg_bal hρ

end MonotoneBounds

/-! ### Section 2: Block Composition and Recursive 3-Majority -/

section BlockCompose

variable {ι κ : Type*}

/-- Disjoint-block Boolean composition $(g \circ_{\mathrm{blk}} h)(x)$. -/
def blockComposeBool (g : Ω[ι] → Bool) (h : Ω[κ] → Bool) (x : Ω[ι × κ]) : Bool :=
  g (fun i ↦ h (fun j ↦ x (i, j)))
/-- Disjoint-block real-valued composition $(G \circ_{\mathrm{blk}} h)(x)$. -/
def blockComposeFun (G : Ω[ι] → ℝ) (h : Ω[κ] → Bool) (x : Ω[ι × κ]) : ℝ :=
  G (fun i ↦ h (fun j ↦ x (i, j)))
/-- Pointwise evaluation of `blockComposeBool`. -/
@[simp] lemma blockComposeBool_apply (g : Ω[ι] → Bool) (h : Ω[κ] → Bool) (x : Ω[ι × κ]) :
    blockComposeBool g h x = g (fun i ↦ h (fun j ↦ x (i, j))) := by rfl
/-- Pointwise evaluation of `blockComposeFun`. -/
@[simp] lemma blockComposeFun_apply (G : Ω[ι] → ℝ) (h : Ω[κ] → Bool) (x : Ω[ι × κ]) :
    blockComposeFun G h x = G (fun i ↦ h (fun j ↦ x (i, j))) := by rfl

/-- Block composition preserves monotonicity of Boolean predicates. -/
theorem monotone_blockComposeBool {g : Ω[ι] → Bool} {h : Ω[κ] → Bool}
    (hg : Monotone g) (hh : Monotone h) : Monotone (blockComposeBool g h) :=
  fun _ _ hxy ↦ hg fun i ↦ hh fun j ↦ hxy (i, j)
/-- Block composition of an antitone outer function with a monotone inner predicate is antitone. -/
theorem antitone_blockComposeFun {G : Ω[ι] → ℝ} {h : Ω[κ] → Bool}
    (hG : Antitone G) (hh : Monotone h) : Antitone (blockComposeFun G h) :=
  fun _ _ hxy ↦ hG fun i ↦ hh fun j ↦ hxy (i, j)

private lemma sum_prod_boolCube [Fintype ι] [Fintype κ] (F : ι → Ω[κ] → ℝ) :
    (∑ x : Ω[ι × κ], ∏ i : ι, F i (fun j ↦ x (i, j))) = ∏ i : ι, ∑ y : Ω[κ], F i y := by classical
  let e : (ι → Ω[κ]) ≃ Ω[ι × κ] := (Equiv.curry ι κ Bool).symm
  have h1 : (@Finset.univ Ω[ι × κ] instFintypeBoolCube).sum
        (fun x ↦ ∏ i : ι, F i (fun j ↦ x (i, j))) =
      (@Finset.univ (ι → Ω[κ]) Pi.instFintype).sum (fun f ↦ ∏ i : ι, F i (f i)) :=
    (Finset.sum_congr (by ext; simp [@Finset.mem_univ _ Pi.instFintype]) fun _ _ ↦ rfl).trans
      (Fintype.sum_equiv e (fun f ↦ ∏ i : ι, F i (f i))
        (fun x ↦ ∏ i : ι, F i (fun j ↦ x (i, j))) (fun _ ↦ rfl)).symm
  exact h1.trans ((sum_pi_prod F).trans (Finset.prod_congr rfl fun _ _ ↦
    Finset.sum_congr (by ext; simp [@Finset.mem_univ _ Pi.instFintype]) fun _ _ ↦ rfl))

private lemma cubeExpect_prod_blocks [Fintype ι] [Fintype κ] (F : ι → Ω[κ] → ℝ) :
    cubeExpect (fun x : Ω[ι × κ] ↦ ∏ i : ι, F i (fun j ↦ x (i, j))) =
      ∏ i : ι, cubeExpect (F i) := by
  rw [cubeExpect_def, sum_prod_boolCube]; simp_rw [cubeExpect_def]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, Fintype.card_prod,
    mul_comm]

private lemma noiseOp_prod_blocks [Fintype ι] [Fintype κ] (ρ : ℝ)
    (F : ι → Ω[κ] → ℝ) (x : Ω[ι × κ]) :
    noiseOp ρ (fun y : Ω[ι × κ] ↦ ∏ i : ι, F i (fun j ↦ y (i, j))) x =
      ∏ i : ι, noiseOp ρ (F i) (fun j ↦ x (i, j)) := by
  rw [noiseOp_eq_sum_noiseKernel]; simp_rw [noiseOp_eq_sum_noiseKernel]
  simp_rw [show ∀ y : Ω[ι × κ], noiseKernel ρ x y * (∏ i : ι, F i (fun j ↦ y (i, j))) =
    ∏ i : ι, (noiseKernel ρ (fun j ↦ x (i, j)) (fun j ↦ y (i, j)) * F i (fun j ↦ y (i, j))) from
      fun y ↦ by rw [noiseKernel_def, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]; rfl]
  exact sum_prod_boolCube fun i y ↦ noiseKernel ρ (fun j ↦ x (i, j)) y * F i y

private lemma blockComposeFun_eq_sum_fourier [Fintype ι] [DecidableEq ι]
    (G : Ω[ι] → ℝ) (h : Ω[κ] → Bool) :
    blockComposeFun G h = fun x ↦ ∑ S : Finset ι, fourierCoeff G S *
      ∏ i : ι, (if i ∈ S then σ (h (fun j ↦ x (i, j))) else 1) := by
  ext x; rw [blockComposeFun_apply, fourier_inversion G]
  refine Finset.sum_congr rfl fun S _ ↦ congrArg (fourierCoeff G S * ·) ?_
  rw [walshChar_def, Finset.prod_ite, Finset.prod_const_one, mul_one]
  exact Finset.prod_congr (by ext i; simp) fun _ _ ↦ rfl

/-- Balanced block composition preserves uniform expectation. -/
theorem cubeExpect_blockComposeFun [Fintype ι] [Fintype κ]
    (G : Ω[ι] → ℝ) {h : Ω[κ] → Bool} (hh_bal : cubeExpect (fun y ↦ σ (h y)) = 0) :
    cubeExpect (blockComposeFun G h) = cubeExpect G := by classical
  rw [blockComposeFun_eq_sum_fourier, cubeExpect_sum]
  simp_rw [cubeExpect_smul, show ∀ S : Finset ι,
    cubeExpect (fun x : Ω[ι × κ] ↦ ∏ i : ι, if i ∈ S then σ (h (fun j ↦ x (i, j))) else 1) =
      ∏ i : ι, cubeExpect (fun y : Ω[κ] ↦ if i ∈ S then σ (h y) else 1) from
    fun S ↦ cubeExpect_prod_blocks (fun i y ↦ if i ∈ S then σ (h y) else 1)]
  rw [Finset.sum_eq_single (∅ : Finset ι)
    (fun S _ hSne ↦ by
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ite_true]; exact hh_bal),
        mul_zero]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp only [Finset.notMem_empty, ite_false, cubeExpect_const, Finset.prod_const_one, mul_one,
    fourierCoeff_empty]

/-- Block-composition noise-stability identity when $\mathbb{E}[\sigma \circ h] = 0$. -/
theorem noiseStab_blockComposeFun [Fintype ι] [Fintype κ]
    (ρ : ℝ) (G : Ω[ι] → ℝ) {h : Ω[κ] → Bool}
    (hh_bal : cubeExpect (fun y ↦ σ (h y)) = 0) :
    noiseStab ρ (blockComposeFun G h) = noiseStab (noiseStab ρ (fun y ↦ σ (h y))) G := by classical
  let H : Ω[κ] → ℝ := fun y ↦ σ (h y)
  have hnoise : noiseOp ρ (blockComposeFun G h) = fun x ↦ ∑ T : Finset ι, fourierCoeff G T *
      ∏ i : ι, (if i ∈ T then noiseOp ρ H (fun j ↦ x (i, j)) else 1) := by
    rw [blockComposeFun_eq_sum_fourier, noiseOp_sum]; ext x
    refine Finset.sum_congr rfl fun T _ ↦ ?_; rw [noiseOp_smul]; dsimp only; congr 1
    rw [noiseOp_prod_blocks ρ (fun i z ↦ if i ∈ T then H z else 1) x]
    exact Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ T <;> simp [hi]
  rw [noiseStab_def, hnoise, blockComposeFun_eq_sum_fourier, cubeInner_sum_left]
  simp_rw [cubeInner_sum_right, cubeInner_smul_left, cubeInner_smul_right]
  rw [noiseStab_eq_sum_fourierCoeff_sq]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.sum_eq_single S]
  · rw [cubeInner_def]; simp_rw [← Finset.prod_mul_distrib]
    rw [cubeExpect_prod_blocks
      (F := fun i y ↦ (if i ∈ S then H y else 1) * (if i ∈ S then noiseOp ρ H y else 1))]
    simp_rw [show ∀ i : ι, cubeExpect (fun y : Ω[κ] ↦ (if i ∈ S then H y else 1) *
        (if i ∈ S then noiseOp ρ H y else 1)) = if i ∈ S then noiseStab ρ H else 1 from
      fun i ↦ by by_cases hi : i ∈ S <;> simp [hi, ← cubeInner_def, ← noiseStab_def],
      Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      show (Finset.univ.filter fun i : ι ↦ i ∈ S) = S by ext i; simp]; ring
  · intro T _ hTS
    rw [show cubeInner
        (fun x : Ω[ι × κ] ↦ ∏ i : ι, (if i ∈ S then H (fun j ↦ x (i, j)) else 1))
        (fun x : Ω[ι × κ] ↦ ∏ i : ι, (if i ∈ T then noiseOp ρ H (fun j ↦ x (i, j)) else 1)) = 0 by
      rw [cubeInner_def]; simp_rw [← Finset.prod_mul_distrib]
      rw [cubeExpect_prod_blocks
        (F := fun i y ↦ (if i ∈ S then H y else 1) * (if i ∈ T then noiseOp ρ H y else 1))]
      have hdiff : ∃ i : ι, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
        by_contra hall; apply hTS; ext i; by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp_all
      rcases hdiff with ⟨i₀, ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩⟩
      · exact Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by simp only [hiS, hiT, ite_true, ite_false, mul_one]; exact hh_bal)
      · exact Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by simp only [hiS, hiT, ite_true, ite_false, one_mul, cubeExpect_noiseOp]; exact hh_bal),
      mul_zero, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ S) hm

end BlockCompose

/-- The $3$-bit Boolean majority function $\mathrm{Maj}_3^{\mathrm{Bool}}$. -/
def maj3Bool (x : Fin 3 → Bool) : Bool := majorityBool 1 x
/-- The $\pm 1$-valued $3$-bit majority function $\mathrm{Maj}_3$. -/
def maj3Fun (x : Fin 3 → Bool) : ℝ := σ (maj3Bool x)

/-- Monotonicity of `maj3Bool`. -/
theorem monotone_maj3Bool : Monotone maj3Bool := fun x y hxy ↦ by
  rw [maj3Bool, maj3Bool, majorityBool_def, majorityBool_def]
  have hcard : (boolSupport x).card ≤ (boolSupport y).card := Finset.card_le_card fun i hi ↦ by
    rw [mem_boolSupport_iff] at hi ⊢; exact bool_eq_true_of_true_le (hi ▸ hxy i)
  by_cases hx : 2 ≤ (boolSupport x).card <;> [simp [hx, le_trans hx hcard]; simp [hx]]

/-- Exact Walsh--Fourier expansion of $\mathrm{Maj}_3$. -/
theorem maj3Fun_eq_walsh (x : Fin 3 → Bool) :
    maj3Fun x = (1 / 2 : ℝ) * (σ (x 0) + σ (x 1) + σ (x 2) - σ (x 0) * σ (x 1) * σ (x 2)) := by
  have hcard : (boolSupport x).card =
      (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0) := by
    rw [boolSupport_def, Finset.card_filter, Fin.sum_univ_three]
  rw [maj3Fun, maj3Bool, majorityBool_def, hcard]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num

/-- Exact noise stability of $\mathrm{Maj}_3$: $\frac{3}{4}\rho + \frac{1}{4}\rho^3$. -/
theorem noiseStab_maj3Fun (ρ : ℝ) :
    noiseStab ρ maj3Fun = (3 / 4 : ℝ) * ρ + (1 / 4 : ℝ) * ρ ^ 3 := by
  have hexp : maj3Fun = fun x ↦ (1 / 2 : ℝ) * walshChar ({0} : Finset (Fin 3)) x +
      (1 / 2 : ℝ) * walshChar ({1} : Finset (Fin 3)) x +
      (1 / 2 : ℝ) * walshChar ({2} : Finset (Fin 3)) x +
      (-(1 / 2 : ℝ)) * walshChar ({0, 1, 2} : Finset (Fin 3)) x := by
    ext x; rw [maj3Fun_eq_walsh, walshChar_singleton, walshChar_singleton, walshChar_singleton,
      walshChar_def]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.prod_singleton]; ring
  have hcoeff : ∀ S : Finset (Fin 3), fourierCoeff maj3Fun S ^ 2 =
      (if S = {0} then (1 / 4 : ℝ) else 0) + (if S = {1} then (1 / 4 : ℝ) else 0) +
      (if S = {2} then (1 / 4 : ℝ) else 0) + (if S = {0, 1, 2} then (1 / 4 : ℝ) else 0) := by
    intro S
    rw [hexp, fourierCoeff_add, fourierCoeff_add, fourierCoeff_add, fourierCoeff_smul,
      fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_walshChar,
      fourierCoeff_walshChar, fourierCoeff_walshChar, fourierCoeff_walshChar]; simp only [eq_comm]
    rcases eq_or_ne S {0} with rfl | h0
    · norm_num [show ({0} : Finset (Fin 3)) ≠ {1} by decide,
        show ({0} : Finset (Fin 3)) ≠ {2} by decide,
        show ({0} : Finset (Fin 3)) ≠ {0, 1, 2} by decide]
    · rcases eq_or_ne S {1} with rfl | h1
      · norm_num [h0, show ({1} : Finset (Fin 3)) ≠ {2} by decide,
          show ({1} : Finset (Fin 3)) ≠ {0, 1, 2} by decide]
      · rcases eq_or_ne S {2} with rfl | h2
        · norm_num [h0, h1, show ({2} : Finset (Fin 3)) ≠ {0, 1, 2} by decide]
        · rcases eq_or_ne S {0, 1, 2} with rfl | h3
          · norm_num [h0, h1, h2]
          · simp [h0, h1, h2, h3]
  rw [noiseStab_eq_sum_fourierCoeff_sq]
  simp_rw [hcoeff, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.card_singleton, Finset.card_singleton, Finset.card_singleton,
    show ({0, 1, 2} : Finset (Fin 3)).card = 3 by decide]; ring

/-- Exact noise stability of `BooleanFunction.majorityFun 1`. -/
theorem noiseStab_majorityFun_one (ρ : ℝ) :
    noiseStab ρ (majorityFun 1) = (3 / 4 : ℝ) * ρ + (1 / 4 : ℝ) * ρ ^ 3 :=
  (show majorityFun 1 = maj3Fun from funext fun x ↦ majorityFun_def 1 x) ▸ noiseStab_maj3Fun ρ

/-- Leaf index type $\mathrm{Tree}_3(d)$ of the complete ternary tree of depth $d$. -/
@[expose] def Tree3 : ℕ → Type
  | 0 => Unit
  | d + 1 => Fin 3 × Tree3 d

instance instFintypeTree3 : (d : ℕ) → Fintype (Tree3 d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d + 1 => @instFintypeProd (Fin 3) (Tree3 d) inferInstance (instFintypeTree3 d)

instance instDecidableEqTree3 : (d : ℕ) → DecidableEq (Tree3 d)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d + 1 => @instDecidableEqProd (Fin 3) (Tree3 d) inferInstance (instDecidableEqTree3 d)

/-- Cardinality of $\mathrm{Tree}_3(d)$ equals $3^d$. -/
@[simp] theorem card_tree3 : ∀ d : ℕ, Fintype.card (Tree3 d) = 3 ^ d
  | 0 => by change Fintype.card Unit = 1; exact Fintype.card_unit
  | d + 1 => by
      change Fintype.card (Fin 3 × Tree3 d) = 3 ^ (d + 1)
      rw [Fintype.card_prod, Fintype.card_fin, card_tree3 d, pow_succ']

/-- Recursive $3$-majority Boolean predicate $\mathrm{RecMaj}_3^{\mathrm{Bool}}(d)$. -/
def recMaj3Bool : (d : ℕ) → (Tree3 d → Bool) → Bool
  | 0, x => x ()
  | d + 1, x => maj3Bool (fun i : Fin 3 ↦ recMaj3Bool d (fun t : Tree3 d ↦ x (i, t)))

/-- The $\pm 1$-valued recursive $3$-majority function $\mathrm{RecMaj}_3(d)$. -/
def recMaj3Fun (d : ℕ) (x : Tree3 d → Bool) : ℝ := σ (recMaj3Bool d x)

/-- Base-case evaluation of `recMaj3Bool`. -/
@[simp] lemma recMaj3Bool_zero (x : Tree3 0 → Bool) : recMaj3Bool 0 x = x () := by rfl
/-- Recursive step of `recMaj3Bool`. -/
@[simp] lemma recMaj3Bool_succ (d : ℕ) (x : Tree3 (d + 1) → Bool) :
    recMaj3Bool (d + 1) x = blockComposeBool maj3Bool (recMaj3Bool d) x := by rfl
/-- Base-case evaluation of `recMaj3Fun`. -/
@[simp] lemma recMaj3Fun_zero (x : Tree3 0 → Bool) : recMaj3Fun 0 x = σ (x ()) := by rfl
/-- Recursive step of `recMaj3Fun`. -/
@[simp] lemma recMaj3Fun_succ (d : ℕ) (x : Tree3 (d + 1) → Bool) :
    recMaj3Fun (d + 1) x = blockComposeFun maj3Fun (recMaj3Bool d) x := by rfl

/-- `recMaj3Fun d` takes values in $\{+1, -1\}$. -/
theorem isBoolValued_recMaj3Fun (d : ℕ) : IsBoolValued (recMaj3Fun d) :=
  isBoolValued_iff.mpr fun x ↦ boolSign_eq_one_or_neg_one (recMaj3Bool d x)

/-- `recMaj3Bool d` is monotone for every depth $d \in \mathbb{N}$. -/
theorem monotone_recMaj3Bool : ∀ d : ℕ, Monotone (recMaj3Bool d)
  | 0 => fun _ _ hxy ↦ hxy ()
  | d + 1 => monotone_blockComposeBool monotone_maj3Bool (monotone_recMaj3Bool d)

/-- `recMaj3Fun d` is antitone for every depth $d \in \mathbb{N}$. -/
theorem antitone_recMaj3Fun (d : ℕ) : Antitone (recMaj3Fun d) :=
  antitone_boolSign_comp (monotone_recMaj3Bool d)

/-- `recMaj3Fun d` is balanced ($\mathbb{E}[\mathrm{RecMaj}_3(d)] = 0$) for every $d$. -/
@[simp] theorem cubeExpect_recMaj3Fun : ∀ d : ℕ, cubeExpect (recMaj3Fun d) = 0
  | 0 => by
      let u : Tree3 0 := ()
      rw [show recMaj3Fun 0 = walshChar ({u} : Finset (Tree3 0)) from
        funext fun x ↦ by rw [recMaj3Fun_zero, walshChar_singleton], cubeExpect_walshChar]
      simp only [Finset.singleton_nonempty, ite_true]
  | d + 1 => by
      change cubeExpect (blockComposeFun maj3Fun (recMaj3Bool d)) = 0
      rw [cubeExpect_blockComposeFun maj3Fun (cubeExpect_recMaj3Fun d),
        show maj3Fun = majorityFun 1 from funext fun x ↦ (majorityFun_def 1 x).symm]
      exact cubeExpect_majorityFun 1

/-- `recMaj3Fun d` has unit variance for every $d \in \mathbb{N}$. -/
@[simp] theorem cubeVar_recMaj3Fun (d : ℕ) : cubeVar (recMaj3Fun d) = 1 := by
  rw [(isBoolValued_recMaj3Fun d).cubeVar_eq, cubeExpect_recMaj3Fun d]; norm_num

/-- At depth $0$, $\mathrm{Stab}_\rho(\mathrm{RecMaj}_3(0)) = \rho$. -/
@[simp] theorem noiseStab_recMaj3Fun_zero (ρ : ℝ) : noiseStab ρ (recMaj3Fun 0) = ρ := by
  let u : Tree3 0 := ()
  rw [show recMaj3Fun 0 = walshChar ({u} : Finset (Tree3 0)) from
    funext fun x ↦ by rw [recMaj3Fun_zero, walshChar_singleton], noiseStab_eq_sum_fourierCoeff_sq]
  simp_rw [fourierCoeff_walshChar]
  rw [Finset.sum_eq_single ({u} : Finset (Tree3 0)) (fun _ _ hne ↦ by simp [Ne.symm hne])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp only [Finset.card_singleton, pow_one, ite_true, one_pow, mul_one]

/-- Exact noise-stability recursion for recursive $3$-majority. -/
theorem noiseStab_recMaj3Fun_succ (d : ℕ) (ρ : ℝ) :
    noiseStab ρ (recMaj3Fun (d + 1)) =
      (3 / 4 : ℝ) * noiseStab ρ (recMaj3Fun d) +
        (1 / 4 : ℝ) * (noiseStab ρ (recMaj3Fun d)) ^ 3 := by
  change noiseStab ρ (blockComposeFun maj3Fun (recMaj3Bool d)) = _
  rw [noiseStab_blockComposeFun ρ maj3Fun (cubeExpect_recMaj3Fun d), noiseStab_maj3Fun]; rfl

/-- Cubic stability transfer map $g(s) = \frac{3}{4} s + \frac{1}{4} s^3$ of $\mathrm{Maj}_3$. -/
def recMaj3Step (s : ℝ) : ℝ := (3 / 4 : ℝ) * s + (1 / 4 : ℝ) * s ^ 3

/-- Gap amplification on $[1/2, 1]$: $1 - g(s) \ge \frac{19}{16}(1 - s)$. -/
theorem one_sub_recMaj3Step_ge_nineteen_sixteenths {s : ℝ} (hs₀ : 1 / 2 ≤ s) (hs₁ : s ≤ 1) :
    (19 / 16 : ℝ) * (1 - s) ≤ 1 - recMaj3Step s := by
  rw [recMaj3Step]; nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr hs₀)]

/-- Gap amplification on $[5/8, 1]$: $1 - g(s) \ge \frac{5}{4}(1 - s)$. -/
theorem one_sub_recMaj3Step_ge_five_fourths {s : ℝ} (hs₀ : 5 / 8 ≤ s) (hs₁ : s ≤ 1) :
    (5 / 4 : ℝ) * (1 - s) ≤ 1 - recMaj3Step s := by
  rw [recMaj3Step]; have hq : 0 ≤ s ^ 2 + s - 1 := by nlinarith
  nlinarith

/-- Exponential contraction step on $[0, 1/2]$: $g(s) \le \frac{13}{16} s$. -/
theorem recMaj3Step_le_thirteen_sixteenths_mul {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1 / 2) :
    recMaj3Step s ≤ (13 / 16 : ℝ) * s := by
  rw [recMaj3Step]; nlinarith [sq_nonneg s]

/-- Contraction by $(13 / 16)^k$ once $\mathrm{Stab}_\rho(\mathrm{RecMaj}_3(d_0)) \le 1/2$. -/
theorem noiseStab_recMaj3Fun_le_pow_mul {ρ : ℝ} (hρ : 0 ≤ ρ) {d₀ : ℕ}
    (hd₀ : noiseStab ρ (recMaj3Fun d₀) ≤ 1 / 2) :
    ∀ k : ℕ, noiseStab ρ (recMaj3Fun (d₀ + k)) ≤ (13 / 16 : ℝ) ^ k * noiseStab ρ (recMaj3Fun d₀)
  | 0 => by simp
  | k + 1 => by
      have ih := noiseStab_recMaj3Fun_le_pow_mul hρ hd₀ k
      have hnn := noiseStab_nonneg_of_nonneg hρ (recMaj3Fun (d₀ + k))
      have hp : (13 / 16 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hstep := recMaj3Step_le_thirteen_sixteenths_mul hnn
        (by nlinarith [noiseStab_nonneg_of_nonneg hρ (recMaj3Fun d₀)])
      rw [← Nat.add_assoc, noiseStab_recMaj3Fun_succ]; rw [recMaj3Step] at hstep
      exact hstep.trans <| (mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq
        (by rw [pow_succ']; ring)

private lemma exists_pow_ge {r : ℝ} (hr : 1 < r) (M : ℝ) : ∃ k : ℕ, M ≤ r ^ k := by
  obtain ⟨k, hk⟩ := exists_nat_gt (M / (r - 1))
  have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) k
  have hM : M < (k : ℝ) * (r - 1) := (div_lt_iff₀ (by linarith)).mp hk
  exact ⟨k, by linarith [show (1 + (r - 1)) ^ k = r ^ k by ring]⟩

private lemma pow_three_le_of_find {r B : ℝ} {e : ℕ} (hr1 : 1 < r) (hr2 : r ≤ 2) (hB : 1 ≤ B)
    (h3 : (3 : ℝ) ≤ r ^ e) (hex : ∃ k : ℕ, B / 2 ≤ r ^ k) :
    (3 : ℝ) ^ (by classical exact Nat.find hex) ≤ B ^ e := by classical
  set d := Nat.find hex
  have hpow : r ^ d ≤ B := by
    by_cases h0 : d = 0
    · rwa [h0, pow_zero]
    · have hlt := lt_of_not_ge
        (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one))
      have hmul : r ^ d = r * r ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
      nlinarith
  exact (pow_le_pow_left₀ (by norm_num) h3 d).trans <|
    (by rw [← pow_mul, ← pow_mul, mul_comm] : (r ^ e) ^ d = (r ^ d) ^ e) ▸
      pow_le_pow_left₀ (pow_nonneg (by linarith) d) hpow e

/-- Polynomial noise-stability decay for $\mathrm{RecMaj}_3$: $3^d \le (2\delta)^{-7}\eta^{-6}$. -/
theorem exists_recMaj3_noiseStab_le {δ η : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2) :
    ∃ d : ℕ, (Fintype.card (Tree3 d) : ℝ) ≤ (1 / (2 * δ)) ^ 7 * (1 / η) ^ 6 ∧
      noiseStab (1 - 2 * δ) (recMaj3Fun d) ≤ η := by classical
  set ρ : ℝ := 1 - 2 * δ
  have hρ₀ : 0 ≤ ρ := by linarith
  have hρ₁ : ρ ≤ 1 := by linarith
  have hanti : ∀ {a b : ℕ}, a ≤ b → noiseStab ρ (recMaj3Fun b) ≤ noiseStab ρ (recMaj3Fun a) := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | step _ ih =>
      rename_i m _
      have hle1 := (le_abs_self _).trans ((isBoolValued_recMaj3Fun m).abs_noiseStab_le_one
        (abs_le.mpr ⟨by linarith, hρ₁⟩))
      have hnn := noiseStab_nonneg_of_nonneg hρ₀ (recMaj3Fun m)
      rw [noiseStab_recMaj3Fun_succ]; nlinarith [sq_nonneg (noiseStab ρ (recMaj3Fun m))]
  have hex1 : ∃ k : ℕ, (1 / (2 * δ)) / 2 ≤ (19 / 16 : ℝ) ^ k :=
    exists_pow_ge (r := (19 / 16 : ℝ)) (by norm_num) _
  let d₁ : ℕ := Nat.find hex1
  have hd₁_spec : 1 / 2 ≤ (19 / 16 : ℝ) ^ d₁ * (2 * δ) := by
    have h : (1 / (2 * δ)) / 2 ≤ (19 / 16 : ℝ) ^ d₁ := Nat.find_spec hex1
    rw [div_div, div_le_iff₀ (by linarith)] at h; linarith
  have hd₁_half : noiseStab ρ (recMaj3Fun d₁) ≤ 1 / 2 := by
    by_contra hgt; push Not at hgt
    have hgap : ∀ j ≤ d₁, (19 / 16 : ℝ) ^ j * (2 * δ) ≤ 1 - noiseStab ρ (recMaj3Fun j) := by
      intro j hj; induction j with
      | zero => rw [pow_zero, one_mul, noiseStab_recMaj3Fun_zero]; simp only [ρ]; linarith
      | succ j ih =>
        have hamp := one_sub_recMaj3Step_ge_nineteen_sixteenths
          (le_of_lt (lt_of_lt_of_le hgt (hanti (Nat.le_of_succ_le hj))))
          ((le_abs_self _).trans ((isBoolValued_recMaj3Fun j).abs_noiseStab_le_one
            (abs_le.mpr ⟨by linarith, hρ₁⟩)))
        rw [recMaj3Step, ← noiseStab_recMaj3Fun_succ] at hamp; rw [pow_succ']
        nlinarith [ih (Nat.le_of_succ_le hj)]
    linarith [hgap d₁ le_rfl]
  have h3d₁ : (3 : ℝ) ^ d₁ ≤ (1 / (2 * δ)) ^ 7 := pow_three_le_of_find (by norm_num) (by norm_num)
    ((one_le_div (by linarith)).mpr (by linarith)) (by norm_num) hex1
  have hex2 : ∃ k : ℕ, (1 / η) / 2 ≤ (16 / 13 : ℝ) ^ k :=
    exists_pow_ge (r := (16 / 13 : ℝ)) (by norm_num) _
  let d₂ : ℕ := Nat.find hex2
  have hdecay : noiseStab ρ (recMaj3Fun (d₁ + d₂)) ≤ η := by
    have h1 := noiseStab_recMaj3Fun_le_pow_mul hρ₀ hd₁_half d₂
    have hprod : 1 ≤ (16 / 13 : ℝ) ^ d₂ * (2 * η) := by
      have h : (1 / η) / 2 ≤ (16 / 13 : ℝ) ^ d₂ := Nat.find_spec hex2
      rw [div_div, div_le_iff₀ (by linarith)] at h; linarith
    have h2 : (13 / 16 : ℝ) ^ d₂ * (1 / 2 : ℝ) ≤ η := by
      rw [show (13 / 16 : ℝ) ^ d₂ = ((16 / 13 : ℝ) ^ d₂)⁻¹ by rw [← inv_pow]; norm_num,
        inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
    have hnn : (0 : ℝ) ≤ (13 / 16 : ℝ) ^ d₂ := by positivity
    nlinarith
  have h3d₂ : (3 : ℝ) ^ d₂ ≤ (1 / η) ^ 6 := pow_three_le_of_find (by norm_num) (by norm_num)
    ((one_le_div hη₀).mpr (by linarith)) (by norm_num) hex2
  exact ⟨d₁ + d₂, by
    rw [card_tree3, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    exact mul_le_mul h3d₁ h3d₂ (by positivity) (by positivity), hdecay⟩

/-! ### Section 3: Exact Noise Stability of Tribes, Balanced Tribes, and Composed Tribes -/

/-- Generalized $(m, w)$-tribes Boolean predicate on $\mathrm{Fin}\,m \times \mathrm{Fin}\,w$. -/
def generalTribesBool (m w : ℕ) (x : Fin m × Fin w → Bool) : Bool :=
  decide (∃ r : Fin m, ∀ c : Fin w, x (r, c) = true)
/-- The $\pm 1$-valued generalized $(m, w)$-tribes function. -/
def generalTribesFun (m w : ℕ) (x : Fin m × Fin w → Bool) : ℝ := σ (generalTribesBool m w x)

/-- Monotonicity of `generalTribesBool`. -/
theorem monotone_generalTribesBool (m w : ℕ) : Monotone (generalTribesBool m w) := fun x y hxy ↦ by
  rw [generalTribesBool, generalTribesBool]
  by_cases hx : ∃ r : Fin m, ∀ c : Fin w, x (r, c) = true
  · obtain ⟨r, hr⟩ := hx
    simp [show ∃ r : Fin m, ∀ c : Fin w, x (r, c) = true from ⟨r, hr⟩,
      show ∃ r : Fin m, ∀ c : Fin w, y (r, c) = true from
        ⟨r, fun c ↦ bool_eq_true_of_true_le (hr c ▸ hxy (r, c))⟩]
  · simp [hx]

/-- Antitonicity of `generalTribesFun`. -/
theorem antitone_generalTribesFun (m w : ℕ) : Antitone (generalTribesFun m w) :=
  antitone_boolSign_comp (monotone_generalTribesBool m w)
/-- `generalTribesFun m w` takes values in $\{+1, -1\}$. -/
theorem isBoolValued_generalTribesFun (m w : ℕ) : IsBoolValued (generalTribesFun m w) :=
  isBoolValued_iff.mpr fun x ↦ boolSign_eq_one_or_neg_one (generalTribesBool m w x)

private lemma generalTribesFun_eq_prod_toReal (m w : ℕ) (x : Fin m × Fin w → Bool) :
    generalTribesFun m w x = 2 * (∏ r : Fin m, (1 - ∏ c : Fin w, (x (r, c)).toReal)) - 1 := by
  have hrow : ∀ y : Fin w → Bool, (∏ c : Fin w, (y c).toReal) = if ∀ c, y c = true then 1 else 0 :=
    fun y ↦ by
      by_cases h : ∀ c : Fin w, y c = true
      · simp [h]
      · simp only [h, ite_false]; push Not at h; obtain ⟨c₀, hc₀⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ c₀) (by simp [Bool.eq_false_iff.mpr hc₀])
  have hprod : (∏ r : Fin m, (1 - ∏ c : Fin w, (x (r, c)).toReal)) =
      if generalTribesBool m w x = true then 0 else 1 := by
    rw [generalTribesBool]
    by_cases h : ∃ r : Fin m, ∀ c : Fin w, x (r, c) = true
    · obtain ⟨r₀, hr₀⟩ := h
      simp only [decide_eq_true_eq, ite_true, show ∃ r, ∀ c, x (r, c) = true from ⟨r₀, hr₀⟩]
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [hrow]; simp [hr₀])
    · simp only [decide_eq_true_eq, h, ite_false]; push Not at h
      refine Finset.prod_eq_one fun r _ ↦ ?_; rw [hrow]; obtain ⟨c₀, hc₀⟩ := h r
      simp [show ¬ ∀ c : Fin w, x (r, c) = true from fun hall ↦ hc₀ (hall c₀)]
  rw [hprod, generalTribesFun]; cases generalTribesBool m w x <;> norm_num

/-- Exact uniform expectation $\mathbb{E}[\mathrm{Tribes}_{m, w}] = 2(1 - 2^{-w})^m - 1$. -/
theorem cubeExpect_generalTribesFun (m w : ℕ) :
    cubeExpect (generalTribesFun m w) = 2 * (1 - (2 : ℝ)⁻¹ ^ w) ^ m - 1 := by
  rw [show generalTribesFun m w =
      fun x ↦ 2 * (∏ r : Fin m, (1 - ∏ c : Fin w, (x (r, c)).toReal)) - 1 from
      funext (generalTribesFun_eq_prod_toReal m w),
    cubeExpect_sub, cubeExpect_smul, cubeExpect_const,
    cubeExpect_prod_blocks (F := fun _ (y : Fin w → Bool) ↦ 1 - ∏ c : Fin w, (y c).toReal)]
  simp only [cubeExpect_one_sub_prod_toReal_fin, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma noiseStab_prod_toReal_fin (ρ : ℝ) (w : ℕ) :
    noiseStab ρ (fun y : Fin w → Bool ↦ ∏ c : Fin w, (y c).toReal) =
      (2 : ℝ)⁻¹ ^ w * ((1 + ρ) / 2) ^ w := by
  rw [noiseStab_eq_cubeExpect_sum_noiseKernel]
  have hinner : ∀ x : Fin w → Bool, (∑ y : Fin w → Bool, noiseKernel ρ x y *
        ((∏ c : Fin w, (x c).toReal) * (∏ c : Fin w, (y c).toReal))) =
      ((1 + ρ) / 2) ^ w * (∏ c : Fin w, (x c).toReal) := fun x ↦ by
    simp_rw [show ∀ y : Fin w → Bool, noiseKernel ρ x y *
        ((∏ c : Fin w, (x c).toReal) * (∏ c : Fin w, (y c).toReal)) =
        ∏ c : Fin w, (((1 + ρ * σ (x c) * σ (y c)) / 2) * ((x c).toReal * (y c).toReal)) from
      fun y ↦ by rw [noiseKernel_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]]
    rw [sum_pi_prod (fun (c : Fin w) (b : Bool) ↦
      ((1 + ρ * σ (x c) * σ b) / 2) * ((x c).toReal * b.toReal))]
    simp_rw [show ∀ c : Fin w, (∑ b : Bool, ((1 + ρ * σ (x c) * σ b) / 2) *
          ((x c).toReal * b.toReal)) = ((1 + ρ) / 2) * (x c).toReal from fun c ↦ by
        rw [Fintype.sum_bool]
        cases x c <;> simp only [Bool.toReal_true, Bool.toReal_false, boolSign_true,
          boolSign_false] <;> ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show (fun x : Fin w → Bool ↦ (@Finset.univ (Fin w → Bool) instFintypeBoolCube).sum
        fun y ↦ noiseKernel ρ x y * ((∏ c : Fin w, (x c).toReal) * (∏ c : Fin w, (y c).toReal))) =
      fun x : Fin w → Bool ↦ ((1 + ρ) / 2) ^ w * (∏ c : Fin w, (x c).toReal) from
    funext fun x ↦ (Finset.sum_congr (by ext; simp [@Finset.mem_univ _ Pi.instFintype])
      fun _ _ ↦ rfl).trans (hinner x), cubeExpect_smul, cubeExpect_prod_toReal_fin]; ring

/-- Exact noise stability of generalized $(m, w)$-tribes. -/
theorem noiseStab_generalTribesFun (m w : ℕ) (ρ : ℝ) :
    noiseStab ρ (generalTribesFun m w) =
      4 * (1 - 2 * (2 : ℝ)⁻¹ ^ w + (2 : ℝ)⁻¹ ^ w * ((1 + ρ) / 2) ^ w) ^ m -
        4 * (1 - (2 : ℝ)⁻¹ ^ w) ^ m + 1 := by
  let u : (Fin w → Bool) → ℝ := fun y ↦ ∏ c : Fin w, (y c).toReal
  let v : (Fin w → Bool) → ℝ := fun y ↦ 1 - u y
  let P : (Fin m × Fin w → Bool) → ℝ := fun x ↦ ∏ r : Fin m, v (fun c ↦ x (r, c))
  have hfun : generalTribesFun m w = fun x ↦ 2 * P x - 1 :=
    funext (generalTribesFun_eq_prod_toReal m w)
  have hP_exp : cubeExpect P = (1 - (2 : ℝ)⁻¹ ^ w) ^ m := by
    rw [cubeExpect_prod_blocks]
    simp only [v, u, cubeExpect_one_sub_prod_toReal_fin, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hv_stab : noiseStab ρ v = 1 - 2 * (2 : ℝ)⁻¹ ^ w + (2 : ℝ)⁻¹ ^ w * ((1 + ρ) / 2) ^ w := by
    rw [noiseStab_def, show noiseOp ρ v = fun y ↦ 1 - noiseOp ρ u y by
      simp only [v, noiseOp_sub, noiseOp_const]]
    change cubeInner (fun y ↦ 1 - u y) (fun y ↦ 1 - noiseOp ρ u y) = _
    rw [cubeInner_sub_left, cubeInner_sub_right, cubeInner_sub_right, ← noiseStab_def,
      noiseStab_prod_toReal_fin,
      show cubeInner (fun _ : Fin w → Bool ↦ (1 : ℝ)) (fun _ ↦ 1) = 1 by simp [cubeInner_def],
      show cubeInner (fun _ : Fin w → Bool ↦ (1 : ℝ)) (noiseOp ρ u) = (2 : ℝ)⁻¹ ^ w by
        simp [cubeInner_def, cubeExpect_noiseOp, u, cubeExpect_prod_toReal_fin],
      show cubeInner u (fun _ : Fin w → Bool ↦ (1 : ℝ)) = (2 : ℝ)⁻¹ ^ w by
        simp [cubeInner_def, u, cubeExpect_prod_toReal_fin]]; ring
  have hP_stab : noiseStab ρ P = (noiseStab ρ v) ^ m := by
    rw [noiseStab_def, cubeInner_def,
      show noiseOp ρ P = fun x ↦ ∏ r : Fin m, noiseOp ρ v (fun c ↦ x (r, c)) from
        funext fun x ↦ noiseOp_prod_blocks ρ (fun _ ↦ v) x]
    simp_rw [P, ← Finset.prod_mul_distrib]
    rw [cubeExpect_prod_blocks (F := fun _ y ↦ v y * noiseOp ρ v y)]
    simp only [← cubeInner_def, ← noiseStab_def, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [noiseStab_def, show noiseOp ρ (generalTribesFun m w) = fun x ↦ 2 * noiseOp ρ P x - 1 by
    rw [hfun, noiseOp_sub, noiseOp_smul, noiseOp_const], hfun, cubeInner_sub_left,
    cubeInner_sub_right, cubeInner_sub_right, cubeInner_smul_left, cubeInner_smul_right,
    cubeInner_smul_left, cubeInner_smul_right, ← noiseStab_def, hP_stab, hv_stab,
    show cubeInner (fun _ : Fin m × Fin w → Bool ↦ (1 : ℝ)) (fun _ ↦ 1) = 1 by
      simp [cubeInner_def],
    show cubeInner P (fun _ : Fin m × Fin w → Bool ↦ (1 : ℝ)) = cubeExpect P by
      simp [cubeInner_def],
    show cubeInner (fun _ : Fin m × Fin w → Bool ↦ (1 : ℝ)) (noiseOp ρ P) = cubeExpect P by
      simp [cubeInner_def, cubeExpect_noiseOp], hP_exp]; ring

private lemma pow_sub_pow_le_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∀ m : ℕ, b ^ m - a ^ m ≤ (m : ℝ) * (b - a)
  | 0 => by simp
  | m + 1 => by
      have ih := pow_sub_pow_le_mul ha hab hb m
      have h1 : b * (b ^ m - a ^ m) ≤ 1 * ((m : ℝ) * (b - a)) :=
        mul_le_mul hb ih (sub_nonneg.mpr (pow_le_pow_left₀ ha hab m)) zero_le_one
      have h2 : (b - a) * a ^ m ≤ (b - a) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (n := m) ha (hab.trans hb)) (sub_nonneg.mpr hab)
      rw [show b ^ (m + 1) - a ^ (m + 1) = b * (b ^ m - a ^ m) + (b - a) * a ^ m by
        rw [pow_succ', pow_succ']; ring, Nat.cast_add, Nat.cast_one]; linarith

/-- Noise-stability upper bound for generalized $(m, w)$-tribes when $0 \le \rho \le 1$. -/
theorem noiseStab_generalTribesFun_le (m w : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    noiseStab ρ (generalTribesFun m w) ≤ (cubeExpect (generalTribesFun m w)) ^ 2 +
      4 * (m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * w) * ((1 + ρ) ^ w - 1) := by
  rw [noiseStab_generalTribesFun, cubeExpect_generalTribesFun]
  set p : ℝ := (1 - (2 : ℝ)⁻¹ ^ w) ^ m; set a : ℝ := (1 - (2 : ℝ)⁻¹ ^ w) ^ 2
  set b : ℝ := 1 - 2 * (2 : ℝ)⁻¹ ^ w + (2 : ℝ)⁻¹ ^ w * ((1 + ρ) / 2) ^ w
  have hdiff : b - a = (2 : ℝ)⁻¹ ^ (2 * w) * ((1 + ρ) ^ w - 1) := by
    have hsq : ((2 : ℝ)⁻¹ ^ w) ^ 2 = (2 : ℝ)⁻¹ ^ (2 * w) := by rw [← pow_mul, mul_comm]
    have hmul : (2 : ℝ)⁻¹ ^ w * ((1 + ρ) / 2) ^ w = (2 : ℝ)⁻¹ ^ (2 * w) * (1 + ρ) ^ w := by
      rw [div_eq_mul_inv, mul_pow, ← hsq]; ring
    simp only [a, b, hmul]; linarith [hsq]
  have hab : a ≤ b := by
    rw [← sub_nonneg, hdiff]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
  have hb_le : b ≤ 1 := by
    have hle1 : ((1 + ρ) / 2) ^ w ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hnn2 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ w := by positivity
    simp only [b]; nlinarith
  have h4 : 4 * (b ^ m - a ^ m) ≤ 4 * ((m : ℝ) * (b - a)) :=
    mul_le_mul_of_nonneg_left (pow_sub_pow_le_mul (sq_nonneg _) hab hb_le m) (by norm_num)
  rw [hdiff] at h4
  rw [show 4 * b ^ m - 4 * p + 1 = (2 * p - 1) ^ 2 + 4 * (b ^ m - a ^ m) by
    rw [show a ^ m = p ^ 2 by simp only [a, p, ← pow_mul, mul_comm]]; ring]; linarith

private lemma tribesFun_eq_generalTribesFun (w : ℕ) : tribesFun w = generalTribesFun (2 ^ w) w :=
  funext fun x ↦ by rw [tribesFun_eq_prod_toReal, generalTribesFun_eq_prod_toReal]

/-- Monotonicity of `BooleanFunction.tribesBool`. -/
theorem monotone_tribesBool (w : ℕ) : Monotone (tribesBool w) :=
  (funext fun x ↦ by rw [tribesBool_def, generalTribesBool]; simp only [tribeAllTrue_eq_true_iff] :
    tribesBool w = generalTribesBool (2 ^ w) w) ▸ monotone_generalTribesBool (2 ^ w) w
/-- Antitonicity of `BooleanFunction.tribesFun`. -/
theorem antitone_tribesFun (w : ℕ) : Antitone (tribesFun w) :=
  tribesFun_eq_generalTribesFun w ▸ antitone_generalTribesFun (2 ^ w) w
/-- Exact noise stability of `BooleanFunction.tribesFun` $w$. -/
theorem noiseStab_tribesFun (w : ℕ) (ρ : ℝ) :
    noiseStab ρ (tribesFun w) =
      4 * (1 - 2 * (2 : ℝ)⁻¹ ^ w + (2 : ℝ)⁻¹ ^ w * ((1 + ρ) / 2) ^ w) ^ (2 ^ w) -
        4 * (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) + 1 :=
  tribesFun_eq_generalTribesFun w ▸ noiseStab_generalTribesFun (2 ^ w) w ρ
/-- Noise-stability upper bound for `BooleanFunction.tribesFun` $w$ when $0 \le \rho \le 1$. -/
theorem noiseStab_tribesFun_le (w : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    noiseStab ρ (tribesFun w) ≤ (2 * (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) - 1) ^ 2 +
      4 * (2 : ℝ) ^ w * (2 : ℝ)⁻¹ ^ (2 * w) * ((1 + ρ) ^ w - 1) := by
  rw [tribesFun_eq_generalTribesFun]
  have h := noiseStab_generalTribesFun_le (2 ^ w) w hρ₀ hρ₁
  rwa [cubeExpect_generalTribesFun, Nat.cast_pow, Nat.cast_ofNat] at h

private lemma one_add_pow_sub_one_le_two {w : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hwρ : (w : ℝ) * ρ ≤ 1) :
    (1 + ρ) ^ w - 1 ≤ 2 := by
  have h1 : (1 + ρ) ^ w ≤ Real.exp 1 :=
    (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ρ]) w).trans <|
      (Real.exp_nat_mul ρ w).symm ▸ Real.exp_le_exp.mpr hwρ
  linarith [Real.exp_one_lt_d9]

/-- Logarithmic stability bound for `tribesFun` $w$ ($w \ge 1$) when $0 \le \rho \le 1 / w$. -/
theorem noiseStab_tribesFun_le_log_div_card {w : ℕ} (hw : 1 ≤ w) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρw : ρ ≤ 1 / (w : ℝ)) :
    noiseStab ρ (tribesFun w) ≤ (2 * (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) - 1) ^ 2 +
      (8 / Real.log 2) *
        (Real.log (Fintype.card (TribesIdx w) : ℝ) / (Fintype.card (TribesIdx w) : ℝ)) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hwρ : (w : ℝ) * ρ ≤ 1 := by have h := (le_div_iff₀ hw_pos).mp hρw; linarith
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have h2pow : (2 : ℝ) ^ w * (2 : ℝ)⁻¹ ^ (2 * w) = (2 : ℝ)⁻¹ ^ w := by
    rw [two_mul, pow_add, ← mul_assoc, ← mul_pow]; norm_num
  have hcard_eq : 8 * (2 : ℝ)⁻¹ ^ w = 4 * (2 * (w : ℝ) / (Fintype.card (TribesIdx w) : ℝ)) := by
    rw [card_tribesIdx, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
    field_simp [hw_pos.ne']; ring
  have hbase := noiseStab_tribesFun_le w hρ₀ (by nlinarith)
  have hstep : 4 * (2 : ℝ) ^ w * (2 : ℝ)⁻¹ ^ (2 * w) * ((1 + ρ) ^ w - 1) ≤
      4 * (2 * (w : ℝ) / (Fintype.card (TribesIdx w) : ℝ)) :=
    (mul_le_mul_of_nonneg_left (one_add_pow_sub_one_le_two hρ₀ hwρ) (by positivity)).trans_eq
      (by rw [← hcard_eq, mul_assoc (4 : ℝ), h2pow]; ring)
  have hlog := two_mul_div_card_tribesIdx_le_log_div_card hw
  have h8 : 4 * ((2 / Real.log 2) * (Real.log (Fintype.card (TribesIdx w) : ℝ) /
      (Fintype.card (TribesIdx w) : ℝ))) = (8 / Real.log 2) *
      (Real.log (Fintype.card (TribesIdx w) : ℝ) / (Fintype.card (TribesIdx w) : ℝ)) := by ring
  linarith

private lemma exists_tribes_pow_lt_half (w : ℕ) :
    ∃ m : ℕ, (1 - (2 : ℝ)⁻¹ ^ w) ^ (m + 1) < 1 / 2 := by
  have hlt1 : 1 - (2 : ℝ)⁻¹ ^ w < 1 := by linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ w by positivity]
  have hnn : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ w := sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hlt1
  have := mul_le_mul_of_nonneg_left (le_of_lt hlt1) (pow_nonneg hnn m)
  exact ⟨m, by rw [pow_succ]; linarith⟩
private def balancedTribesBase (w : ℕ) : ℕ := by
  classical exact Nat.find (exists_tribes_pow_lt_half w)
/-- Number of tribes $m_{\mathrm{bal}}(w)$ minimizing $|2(1 - 2^{-w})^m - 1|$ for $w \ge 1$. -/
def balancedTribesCount (w : ℕ) : ℕ := by
  classical exact if 1 ≤ w then
    let m₀ := balancedTribesBase w; let q : ℝ := 1 - (2 : ℝ)⁻¹ ^ w
    if |2 * q ^ m₀ - 1| ≤ |2 * q ^ (m₀ + 1) - 1| then m₀ else m₀ + 1
  else 1
/-- Product index space $\mathrm{Fin}(m_{\mathrm{bal}}(w)) \times \mathrm{Fin}\,w$. -/
abbrev BalancedTribesIdx (w : ℕ) : Type := Fin (balancedTribesCount w) × Fin w
/-- Near-balanced tribes Boolean predicate $\mathrm{BalancedTribes}_w^{\mathrm{Bool}}$. -/
def balancedTribesBool (w : ℕ) (x : BalancedTribesIdx w → Bool) : Bool :=
  generalTribesBool (balancedTribesCount w) w x
/-- Near-balanced $\pm 1$-valued tribes function $\mathrm{BalancedTribes}_w$. -/
def balancedTribesFun (w : ℕ) (x : BalancedTribesIdx w → Bool) : ℝ :=
  generalTribesFun (balancedTribesCount w) w x

private lemma balancedTribesBase_spec (w : ℕ) :
    (1 - (2 : ℝ)⁻¹ ^ w) ^ (balancedTribesBase w + 1) < 1 / 2 := by
  classical exact Nat.find_spec (exists_tribes_pow_lt_half w)
private lemma one_le_balancedTribesBase {w : ℕ} (hw : 1 ≤ w) : 1 ≤ balancedTribesBase w := by
  by_contra h; have hspec := balancedTribesBase_spec w
  rw [show balancedTribesBase w = 0 by omega, zero_add, pow_one] at hspec
  have h2le : (2 : ℝ)⁻¹ ^ w ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hw).trans_eq (by norm_num)
  linarith
private lemma half_le_pow_balancedTribesBase {w : ℕ} (hw : 1 ≤ w) :
    (1 / 2 : ℝ) ≤ (1 - (2 : ℝ)⁻¹ ^ w) ^ (balancedTribesBase w) := by classical
  have hpos : 0 < balancedTribesBase w := one_le_balancedTribesBase hw
  have hmin : ¬ (1 - (2 : ℝ)⁻¹ ^ w) ^ (balancedTribesBase w - 1 + 1) < 1 / 2 :=
    Nat.find_min (exists_tribes_pow_lt_half w) (Nat.sub_lt hpos Nat.zero_lt_one)
  rw [Nat.sub_add_cancel hpos] at hmin; exact le_of_not_gt hmin

/-- For every $w \ge 1$, `balancedTribesCount w ≥ 1`. -/
theorem one_le_balancedTribesCount {w : ℕ} (hw : 1 ≤ w) : 1 ≤ balancedTribesCount w := by classical
  rw [balancedTribesCount]; simp only [hw, ite_true]
  split_ifs <;> [exact one_le_balancedTribesBase hw; exact le_trans (one_le_balancedTribesBase hw)
    (Nat.le_succ _)]
/-- For every $w \ge 1$, `balancedTribesCount w ≤ 2 ^ w`. -/
theorem balancedTribesCount_le_two_pow {w : ℕ} (hw : 1 ≤ w) :
    balancedTribesCount w ≤ 2 ^ w := by classical
  have hm₀_lt : balancedTribesBase w < 2 ^ w := by
    by_contra hge; push Not at hge
    have hnn : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ w := sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))
    have h1 := pow_le_pow_of_le_one hnn (sub_le_self 1 (by positivity)) hge
    linarith [prob_tribesFun_lt_one_half w, half_le_pow_balancedTribesBase hw]
  rw [balancedTribesCount]; simp only [hw, ite_true]
  split_ifs <;> [exact le_of_lt hm₀_lt; exact Nat.succ_le_of_lt hm₀_lt]

/-- Lower bound $\frac{\log 2}{4} 2^w \le m_{\mathrm{bal}}(w)$ for every $w \ge 1$. -/
theorem log_two_div_four_mul_two_pow_le_balancedTribesCount {w : ℕ} (hw : 1 ≤ w) :
    (Real.log 2 / 4) * (2 : ℝ) ^ w ≤ (balancedTribesCount w : ℝ) := by classical
  set x : ℝ := (2 : ℝ)⁻¹ ^ w
  have hx₀ : 0 ≤ x := by positivity
  have hx₁ : x ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hw).trans_eq (by norm_num)
  have hbase_le : Real.exp (-2 * x) ≤ 1 - x := by
    have hexp : (1 + x) ^ 2 ≤ Real.exp (2 * x) :=
      (show Real.exp (2 * x) = Real.exp x ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring) ▸
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) 2
    have hmul := (by nlinarith [sq_nonneg x] : (1 : ℝ) ≤ (1 + x) ^ 2 * (1 - x)).trans
      (mul_le_mul_of_nonneg_right hexp (by linarith))
    rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
    linarith
  have hm₀_pos := one_le_balancedTribesBase hw
  have hlog_lt := Real.log_lt_log (Real.exp_pos _) <|
    ((by rw [← Real.exp_nat_mul]; congr 1; ring :
        Real.exp (-(2 * ((balancedTribesBase w + 1 : ℕ) : ℝ) * x)) =
          (Real.exp (-2 * x)) ^ (balancedTribesBase w + 1)) ▸
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hbase_le _).trans_lt (balancedTribesBase_spec w)
  rw [Real.log_exp, one_div, Real.log_inv] at hlog_lt
  have hcancel : x * (2 : ℝ) ^ w = 1 := by simp only [x]; rw [← mul_pow]; norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  have htwo_m₀ : ((balancedTribesBase w + 1 : ℕ) : ℝ) ≤ 2 * (balancedTribesBase w : ℝ) := by
    exact_mod_cast (show balancedTribesBase w + 1 ≤ 2 * balancedTribesBase w by omega)
  have hbal_cast : (balancedTribesBase w : ℝ) ≤ (balancedTribesCount w : ℝ) := by
    exact_mod_cast (by
      rw [balancedTribesCount]; simp only [hw, ite_true]
      split_ifs <;> [exact le_rfl; exact Nat.le_succ _] :
      balancedTribesBase w ≤ balancedTribesCount w)
  nlinarith

/-- Near-balance of `balancedTribesFun`: $|\mathbb{E}[\mathrm{BalancedTribes}_w]| \le 2^{-w}$. -/
theorem abs_cubeExpect_balancedTribesFun_le {w : ℕ} (hw : 1 ≤ w) :
    |cubeExpect (balancedTribesFun w)| ≤ (2 : ℝ)⁻¹ ^ w := by classical
  change |cubeExpect (generalTribesFun (balancedTribesCount w) w)| ≤ _
  rw [cubeExpect_generalTribesFun]
  set q : ℝ := 1 - (2 : ℝ)⁻¹ ^ w; set m₀ : ℕ := balancedTribesBase w
  have hge : (1 / 2 : ℝ) ≤ q ^ m₀ := half_le_pow_balancedTribesBase hw
  have hlt : q ^ (m₀ + 1) < 1 / 2 := balancedTribesBase_spec w
  have hle1_pow : q ^ m₀ ≤ 1 := pow_le_one₀
    (sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))) (sub_le_self 1 (by positivity))
  have hsum : |2 * q ^ m₀ - 1| + |2 * q ^ (m₀ + 1) - 1| ≤ 2 * (2 : ℝ)⁻¹ ^ w := by
    rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith), pow_succ]
    have hnn2 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ w := by positivity
    have hid : (2 * q ^ m₀ - 1) + -(2 * (q ^ m₀ * q) - 1) = 2 * q ^ m₀ * (2 : ℝ)⁻¹ ^ w := by
      simp only [q]; ring
    nlinarith
  rw [show balancedTribesCount w = if |2 * q ^ m₀ - 1| ≤ |2 * q ^ (m₀ + 1) - 1| then m₀ else m₀ + 1
    by rw [balancedTribesCount]; simp only [hw, ite_true]; rfl]; split_ifs <;> linarith

/-- Noise-stability bound $\mathrm{Stab}_\rho(\mathrm{BalancedTribes}_w) \le 9 \cdot 2^{-w}$. -/
theorem noiseStab_balancedTribesFun_le {w : ℕ} (hw : 1 ≤ w) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρw : ρ ≤ 1 / (w : ℝ)) :
    noiseStab ρ (balancedTribesFun w) ≤ 9 * (2 : ℝ)⁻¹ ^ w := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hwρ : (w : ℝ) * ρ ≤ 1 := by have h := (le_div_iff₀ hw_pos).mp hρw; linarith
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hmean : (cubeExpect (balancedTribesFun w)) ^ 2 ≤ (2 : ℝ)⁻¹ ^ w := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_cubeExpect_balancedTribesFun_le hw) 2
    rw [sq_abs] at hsq
    have hle1 : (2 : ℝ)⁻¹ ^ w ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hnn2 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ w := by positivity
    nlinarith
  have hm_le : (balancedTribesCount w : ℝ) ≤ (2 : ℝ) ^ w := by
    exact_mod_cast balancedTribesCount_le_two_pow hw
  have h2pow : (2 : ℝ) ^ w * (2 : ℝ)⁻¹ ^ (2 * w) = (2 : ℝ)⁻¹ ^ w := by
    rw [two_mul, pow_add, ← mul_assoc, ← mul_pow]; norm_num
  have hbase : noiseStab ρ (balancedTribesFun w) ≤ (cubeExpect (balancedTribesFun w)) ^ 2 +
      4 * (balancedTribesCount w : ℝ) * (2 : ℝ)⁻¹ ^ (2 * w) * ((1 + ρ) ^ w - 1) :=
    noiseStab_generalTribesFun_le (balancedTribesCount w) w hρ₀ (by nlinarith)
  have hstep : 4 * (balancedTribesCount w : ℝ) * (2 : ℝ)⁻¹ ^ (2 * w) * ((1 + ρ) ^ w - 1) ≤
      8 * (2 : ℝ)⁻¹ ^ w :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le (by norm_num))
      (by positivity)) (one_add_pow_sub_one_le_two hρ₀ hwρ)
      (sub_nonneg.mpr (one_le_pow₀ (by linarith))) (by positivity)).trans_eq
      (by rw [mul_assoc (4 : ℝ), h2pow]; ring)
  linarith

/-- Logarithmic bound for `balancedTribesFun` $w$ ($w \ge 2$): $O(\log k / k)$. -/
theorem noiseStab_balancedTribesFun_le_log_div_card {w : ℕ} (hw : 2 ≤ w) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρw : ρ ≤ 1 / (w : ℝ)) :
    noiseStab ρ (balancedTribesFun w) ≤ (27 / Real.log 2) *
      (Real.log (Fintype.card (BalancedTribesIdx w) : ℝ) /
        (Fintype.card (BalancedTribesIdx w) : ℝ)) := by
  have hw1 : 1 ≤ w := le_trans (by norm_num) hw
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hm_ge2 : 2 ≤ balancedTribesCount w := by classical
    have hbase2 : 2 ≤ balancedTribesBase w := by
      by_contra hlt; have hspec := balancedTribesBase_spec w
      rw [le_antisymm (by omega) (one_le_balancedTribesBase hw1)] at hspec
      have h2le : (2 : ℝ)⁻¹ ^ w ≤ 1 / 4 :=
        (pow_le_pow_of_le_one (by positivity) (by norm_num) hw).trans_eq (by norm_num)
      nlinarith
    rw [balancedTribesCount]; simp only [hw1, ite_true]
    split_ifs <;> [exact hbase2; exact le_trans hbase2 (Nat.le_succ _)]
  set k : ℝ := (Fintype.card (BalancedTribesIdx w) : ℝ)
  have hk_eq : k = (balancedTribesCount w : ℝ) * (w : ℝ) := by
    simp only [k, BalancedTribesIdx, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hk_ge4 : 4 ≤ k := by
    have hm2 : (2 : ℝ) ≤ (balancedTribesCount w : ℝ) := by exact_mod_cast hm_ge2
    have hw2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    rw [hk_eq]; nlinarith
  have hk_pos : 0 < k := by linarith
  have hw_le_log : (w : ℝ) ≤ (3 / Real.log 2) * Real.log k := by
    have h2pow_le : (2 : ℝ) ^ w ≤ (4 / Real.log 2) * (balancedTribesCount w : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      linarith [log_two_div_four_mul_two_pow_le_balancedTribesCount hw1]
    have hm_le_k : (balancedTribesCount w : ℝ) ≤ k := by
      have hw1' : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
      rw [hk_eq]; nlinarith
    have h8 : 4 / Real.log 2 < 8 := by rw [div_lt_iff₀ hlog2_pos]; linarith
    have hlog := Real.log_le_log (by positivity) <|
      h2pow_le.trans <| (mul_le_mul (by nlinarith : 4 / Real.log 2 ≤ k ^ 2) hm_le_k
        (by positivity) (by positivity)).trans_eq (by ring : k ^ 2 * k = k ^ 3)
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; simpa only [Nat.cast_ofNat] using hlog
  have hinv_le : (2 : ℝ)⁻¹ ^ w ≤ (w : ℝ) / k := by
    rw [le_div_iff₀ hk_pos, hk_eq]
    have hle : (balancedTribesCount w : ℝ) ≤ (2 : ℝ) ^ w := by
      exact_mod_cast balancedTribesCount_le_two_pow hw1
    have h1 : (2 : ℝ)⁻¹ ^ w * (balancedTribesCount w : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)
    exact (by ring : (2 : ℝ)⁻¹ ^ w * ((balancedTribesCount w : ℝ) * (w : ℝ)) =
      ((2 : ℝ)⁻¹ ^ w * (balancedTribesCount w : ℝ)) * (w : ℝ)) ▸
        (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (one_mul _)
  exact (noiseStab_balancedTribesFun_le hw1 hρ₀ hρw).trans <|
    (mul_le_mul_of_nonneg_left (hinv_le.trans (div_le_div_of_nonneg_right hw_le_log hk_pos.le))
      (by norm_num)).trans_eq (by ring)

/-- Exact stability of $\mathrm{BalancedTribes}_w \circ_{\mathrm{blk}} \mathrm{RecMaj}_3(d)$. -/
theorem noiseStab_blockCompose_balancedTribes_recMaj3 (w d : ℕ) (ρ : ℝ) :
    noiseStab ρ (blockComposeFun (balancedTribesFun w) (recMaj3Bool d)) =
      noiseStab (noiseStab ρ (recMaj3Fun d)) (balancedTribesFun w) :=
  noiseStab_blockComposeFun ρ (balancedTribesFun w) (cubeExpect_recMaj3Fun d)

/-- Amplified stability upper bound for $\mathrm{BalancedTribes}_w \circ \mathrm{RecMaj}_3$. -/
theorem exists_recMaj3_balancedTribes_noiseStab_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    {w : ℕ} (hw : 2 ≤ w) :
    ∃ d : ℕ, (Fintype.card (Tree3 d) : ℝ) ≤ (1 / (2 * δ)) ^ 7 * (w : ℝ) ^ 6 ∧
      noiseStab (1 - 2 * δ) (blockComposeFun (balancedTribesFun w) (recMaj3Bool d)) ≤
        9 * (2 : ℝ)⁻¹ ^ w := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (le_trans (by norm_num) hw : 1 ≤ w)
  have hw2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  obtain ⟨d, hcard, hstab⟩ := exists_recMaj3_noiseStab_le hδ₀ hδ₁ (div_pos one_pos hw_pos)
    (by rw [div_le_div_iff₀ hw_pos zero_lt_two]; linarith)
  exact ⟨d, by simpa only [one_div, inv_inv] using hcard, by
    rw [noiseStab_blockCompose_balancedTribes_recMaj3]
    exact noiseStab_balancedTribesFun_le (le_trans (by norm_num) hw)
      (noiseStab_nonneg_of_nonneg (by linarith) _) hstab⟩

/-! ### Section 4: Product-Measure Cauchy--Schwarz and Hybrid Rerandomization Lemma -/

section HybridRerandomization

variable {Ω : Type*}

/-- Coordinate rerandomization $y(x, H, r)_i$: replaces $f(x_i)$ by $r_i$ for $i \in H$. -/
def rerandomize {k : ℕ} (f : Ω → Bool) (x : Fin k → Ω) (H : Finset (Fin k))
    (r : Fin k → Bool) : Fin k → Bool := fun i ↦ if i ∈ H then r i else f (x i)
/-- Coupled product-mixture weight induced by $U = \eta P_\mu + (1 - \eta) P_\nu$. -/
def coupledWeight {k : ℕ} (Pμ Pν : Ω → ℝ) (η : ℝ) (x : Fin k → Ω) (H : Finset (Fin k)) : ℝ :=
  ∏ i : Fin k, if i ∈ H then η * Pμ (x i) else (1 - η) * Pν (x i)
/-- Expectation under the coupled product-mixture distribution `coupledWeight Pμ Pν η`. -/
def coupledExpect [Fintype Ω] {k : ℕ} (Pμ Pν : Ω → ℝ) (η : ℝ)
    (φ : (Fin k → Ω) → Finset (Fin k) → ℝ) : ℝ :=
  ∑ x : Fin k → Ω, ∑ H : Finset (Fin k), coupledWeight Pμ Pν η x H * φ x H
/-- Pointwise evaluation of `rerandomize`. -/
@[simp] lemma rerandomize_apply {k : ℕ} (f : Ω → Bool) (x : Fin k → Ω) (H : Finset (Fin k))
    (r : Fin k → Bool) (i : Fin k) :
    rerandomize f x H r i = if i ∈ H then r i else f (x i) := by rfl
/-- Definitional unfolding of `coupledWeight`. -/
lemma coupledWeight_def {k : ℕ} (Pμ Pν : Ω → ℝ) (η : ℝ) (x : Fin k → Ω) (H : Finset (Fin k)) :
    coupledWeight Pμ Pν η x H =
      ∏ i : Fin k, if i ∈ H then η * Pμ (x i) else (1 - η) * Pν (x i) := by rfl
/-- Definitional unfolding of `coupledExpect`. -/
lemma coupledExpect_def [Fintype Ω] {k : ℕ} (Pμ Pν : Ω → ℝ) (η : ℝ)
    (φ : (Fin k → Ω) → Finset (Fin k) → ℝ) : coupledExpect Pμ Pν η φ =
      ∑ x : Fin k → Ω, ∑ H : Finset (Fin k), coupledWeight Pμ Pν η x H * φ x H := by rfl

/-- Nonnegativity of `coupledWeight` when $\eta \in [0, 1]$ and $P_\mu, P_\nu \ge 0$. -/
theorem coupledWeight_nonneg {k : ℕ} {Pμ Pν : Ω → ℝ} {η : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (hPμ : ∀ ω, 0 ≤ Pμ ω) (hPν : ∀ ω, 0 ≤ Pν ω)
    (x : Fin k → Ω) (H : Finset (Fin k)) : 0 ≤ coupledWeight Pμ Pν η x H :=
  Finset.prod_nonneg fun i _ ↦ by
    split_ifs <;> [exact mul_nonneg hη₀ (hPμ (x i));
      exact mul_nonneg (sub_nonneg.mpr hη₁) (hPν (x i))]

private lemma sum_finset_prod_ite {α : Type*} [Fintype α] [DecidableEq α] (a b : α → ℝ) :
    (∑ H : Finset α, ∏ i : α, if i ∈ H then a i else b i) = ∏ i : α, (a i + b i) := by
  let e : (α → Bool) ≃ Finset α := (boolSupportOrderIso α).toEquiv
  rw [← e.sum_comp]
  simp_rw [show ∀ z : α → Bool, (∏ i : α, if i ∈ e z then a i else b i) =
      ∏ i : α, if z i = true then a i else b i from fun z ↦ Finset.prod_congr rfl fun i _ ↦ by
        simp [e, boolSupportOrderIso_apply, mem_boolSupport_iff]]
  rw [sum_pi_prod (fun i (c : Bool) ↦ if c = true then a i else b i)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Fintype.sum_bool]; simp

/-- Marginal over $H \subseteq \mathrm{Fin}\,k$ of `coupledWeight`. -/
theorem sum_coupledWeight_finset {k : ℕ} (Pμ Pν : Ω → ℝ) (η : ℝ) (x : Fin k → Ω) :
    (∑ H : Finset (Fin k), coupledWeight Pμ Pν η x H) =
      ∏ i : Fin k, (η * Pμ (x i) + (1 - η) * Pν (x i)) :=
  sum_finset_prod_ite (fun i ↦ η * Pμ (x i)) (fun i ↦ (1 - η) * Pν (x i))

/-- Total mass of `coupledWeight` over $(x, H)$ equals $1$. -/
theorem sum_coupledWeight_univ [Fintype Ω] {k : ℕ} {Pμ Pν : Ω → ℝ}
    (hPμ : ∑ ω : Ω, Pμ ω = 1) (hPν : ∑ ω : Ω, Pν ω = 1) (η : ℝ) :
    (∑ x : Fin k → Ω, ∑ H : Finset (Fin k), coupledWeight Pμ Pν η x H) = 1 := by
  simp_rw [sum_coupledWeight_finset]
  rw [sum_pi_prod (fun (_ : Fin k) (ω : Ω) ↦ η * Pμ ω + (1 - η) * Pν ω)]
  exact Finset.prod_eq_one fun _ _ ↦ by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hPμ, hPν]; ring

/-- Marginal over $x \in \Omega^k$ of `coupledWeight` equals $\eta^{|H|} (1 - \eta)^{k - |H|}$. -/
theorem sum_coupledWeight_eval [Fintype Ω] {k : ℕ} {Pμ Pν : Ω → ℝ}
    (hPμ : ∑ ω : Ω, Pμ ω = 1) (hPν : ∑ ω : Ω, Pν ω = 1) (η : ℝ) (H : Finset (Fin k)) :
    (∑ x : Fin k → Ω, coupledWeight Pμ Pν η x H) = η ^ H.card * (1 - η) ^ (k - H.card) := by
  change (∑ x : Fin k → Ω, ∏ i : Fin k, if i ∈ H then η * Pμ (x i) else (1 - η) * Pν (x i)) = _
  rw [sum_pi_prod (fun (i : Fin k) (ω : Ω) ↦ if i ∈ H then η * Pμ ω else (1 - η) * Pν ω)]
  simp_rw [show ∀ i : Fin k, (∑ ω : Ω, if i ∈ H then η * Pμ ω else (1 - η) * Pν ω) =
      if i ∈ H then η else 1 - η from fun i ↦ by
        by_cases hi : i ∈ H <;> simp only [hi, ite_true, ite_false, ← Finset.mul_sum, hPμ, hPν,
          mul_one], Finset.prod_ite, Finset.prod_const]
  rw [show (Finset.univ.filter fun i : Fin k ↦ i ∈ H) = H by ext i; simp,
    show (Finset.univ.filter fun i : Fin k ↦ i ∉ H) = Hᶜ by ext i; simp,
    Finset.card_compl, Fintype.card_fin]

/-- **Product-Measure Cauchy--Schwarz Bound** for coupled rerandomization. -/
theorem sq_coupledExpect_rerand_le [Fintype Ω] {k : ℕ} {Pμ Pν : Ω → ℝ} {η : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (hPμ₀ : ∀ ω, 0 ≤ Pμ ω) (hPμ₁ : ∑ ω : Ω, Pμ ω = 1)
    (hPν₀ : ∀ ω, 0 ≤ Pν ω) (hPν₁ : ∑ ω : Ω, Pν ω = 1)
    (f : Ω → Bool) (gSign : (Fin k → Bool) → ℝ)
    (h : (Fin k → Ω) → Finset (Fin k) → ℝ) (hh : ∀ x H, |h x H| ≤ 1) :
    (coupledExpect Pμ Pν η
        (fun x H ↦ h x H * cubeExpect (fun r ↦ gSign (rerandomize f x H r)))) ^ 2 ≤
      coupledExpect Pμ Pν η
        (fun x H ↦ cubeExpect (fun r ↦ gSign (rerandomize f x H r)) ^ 2) := by
  let W : (Fin k → Ω) × Finset (Fin k) → ℝ := fun p ↦ coupledWeight Pμ Pν η p.fst p.snd
  let A : (Fin k → Ω) × Finset (Fin k) → ℝ := fun p ↦
    cubeExpect (fun r ↦ gSign (rerandomize f p.fst p.snd r))
  have hW_nn : ∀ p, 0 ≤ W p := fun p ↦ coupledWeight_nonneg hη₀ hη₁ hPμ₀ hPν₀ p.fst p.snd
  have hlhs : coupledExpect Pμ Pν η
        (fun x H ↦ h x H * cubeExpect (fun r ↦ gSign (rerandomize f x H r))) =
      ∑ p : (Fin k → Ω) × Finset (Fin k),
        (Real.sqrt (W p) * h p.fst p.snd) * (Real.sqrt (W p) * A p) := by
    rw [coupledExpect, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun H _ ↦ ?_
    have hsq := Real.mul_self_sqrt (hW_nn (x, H)); dsimp only [W, A] at hsq ⊢
    linear_combination h x H * A (x, H) * hsq.symm
  have hsum1 : (∑ p : (Fin k → Ω) × Finset (Fin k), (Real.sqrt (W p) * h p.fst p.snd) ^ 2) ≤ 1 := by
    refine (Finset.sum_le_sum (g := fun p ↦ W p) fun p _ ↦ ?_).trans_eq
      (by rw [Fintype.sum_prod_type]; exact sum_coupledWeight_univ hPμ₁ hPν₁ η)
    rw [mul_pow, Real.sq_sqrt (hW_nn p)]
    exact (mul_le_mul_of_nonneg_left (by nlinarith [abs_le.mp (hh p.fst p.snd)])
      (hW_nn p)).trans_eq (mul_one _)
  have hsum2 : (∑ p : (Fin k → Ω) × Finset (Fin k), (Real.sqrt (W p) * A p) ^ 2) =
      coupledExpect Pμ Pν η (fun x H ↦ cubeExpect (fun r ↦ gSign (rerandomize f x H r)) ^ 2) := by
    rw [coupledExpect, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun H _ ↦ by
      rw [mul_pow, Real.sq_sqrt (hW_nn (x, H))]
  rw [hlhs, ← hsum2]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans <|
    (mul_le_mul_of_nonneg_right hsum1
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (one_mul _)

/-- Specialization of `sq_coupledExpect_rerand_le` to functions of $x$ alone. -/
theorem sq_coupledExpect_rerand_le_of_fun [Fintype Ω] {k : ℕ} {Pμ Pν : Ω → ℝ} {η : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (hPμ₀ : ∀ ω, 0 ≤ Pμ ω) (hPμ₁ : ∑ ω : Ω, Pμ ω = 1)
    (hPν₀ : ∀ ω, 0 ≤ Pν ω) (hPν₁ : ∑ ω : Ω, Pν ω = 1)
    (f : Ω → Bool) (gSign : (Fin k → Bool) → ℝ) (h : (Fin k → Ω) → ℝ) (hh : ∀ x, |h x| ≤ 1) :
    (coupledExpect Pμ Pν η (fun x H ↦ h x * cubeExpect (fun r ↦ gSign (rerandomize f x H r)))) ^ 2 ≤
      coupledExpect Pμ Pν η (fun x H ↦ cubeExpect (fun r ↦ gSign (rerandomize f x H r)) ^ 2) :=
  sq_coupledExpect_rerand_le hη₀ hη₁ hPμ₀ hPμ₁ hPν₀ hPν₁ f gSign (fun x _ ↦ h x) (fun x _ ↦ hh x)

private def berWeight {k : ℕ} (η : ℝ) (H : Finset (Fin k)) : ℝ :=
  ∏ i : Fin k, if i ∈ H then η else 1 - η
private def hybridBitWeight {k : ℕ} (p : ℝ) (t : ℕ) (z : Fin k → Bool) : ℝ :=
  ∏ i : Fin k, if (i : ℕ) < t then (1 / 2 : ℝ) else (if z i then p else 1 - p)
private def hybridPhi {k : ℕ} (gSign : (Fin k → Bool) → ℝ) (H : Finset (Fin k))
    (z : Fin k → Bool) : ℝ :=
  cubeExpect (fun r : Fin k → Bool ↦ gSign (fun i ↦ if i ∈ H then r i else z i)) ^ 2

private lemma sum_berWeight_notMem {k : ℕ} (η : ℝ) (i₀ : Fin k) :
    (∑ H : Finset (Fin k), if i₀ ∈ H then 0 else berWeight η H) = 1 - η := by
  simp_rw [show ∀ H : Finset (Fin k), (if i₀ ∈ H then (0 : ℝ) else berWeight η H) =
      ∏ i : Fin k, if i ∈ H then (if i = i₀ then 0 else η) else 1 - η from fun H ↦ by
    by_cases hi₀ : i₀ ∈ H
    · simp only [hi₀, ite_true]
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
    · simp only [hi₀, ite_false, berWeight]
      exact Finset.prod_congr rfl fun i _ ↦ by
        by_cases hi : i ∈ H <;> [simp [hi, show i ≠ i₀ from fun heq ↦ hi₀ (heq ▸ hi)]; simp [hi]],
    sum_finset_prod_ite]
  rw [Finset.prod_eq_single i₀ (fun _ _ hne ↦ by simp [hne])
    (fun hm ↦ absurd (Finset.mem_univ i₀) hm)]; simp

private lemma hybridPhi_congr {k : ℕ} (gSign : (Fin k → Bool) → ℝ) (H : Finset (Fin k))
    {z₁ z₂ : Fin k → Bool} (hz : ∀ i : Fin k, i ∉ H → z₁ i = z₂ i) :
    hybridPhi gSign H z₁ = hybridPhi gSign H z₂ := by
  simp only [hybridPhi]; congr 2; ext r; congr 1; ext i; by_cases hi : i ∈ H <;> simp [hi, hz]

private lemma coupledExpect_rerand_sq_eq_hybrid_zero [Fintype Ω] {k : ℕ}
    {Pμ Pν : Ω → ℝ} (hPμ₁ : ∑ ω : Ω, Pμ ω = 1) (hPν₁ : ∑ ω : Ω, Pν ω = 1)
    (η : ℝ) (f : Ω → Bool) (gSign : (Fin k → Bool) → ℝ) :
    coupledExpect Pμ Pν η (fun x H ↦ cubeExpect (fun r ↦ gSign (rerandomize f x H r)) ^ 2) =
      ∑ H : Finset (Fin k), berWeight η H * ∑ z : Fin k → Bool,
        hybridBitWeight (∑ ω : Ω, if f ω = true then Pν ω else 0) 0 z * hybridPhi gSign H z := by
  set pν : ℝ := ∑ ω : Ω, if f ω = true then Pν ω else 0
  have hpν_false : (∑ ω : Ω, if f ω = false then Pν ω else 0) = 1 - pν := by
    have hadd : pν + (∑ ω : Ω, if f ω = false then Pν ω else 0) = ∑ ω : Ω, Pν ω := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ ↦ by cases f ω <;> simp
    linarith [hPν₁]
  rw [coupledExpect, Finset.sum_comm]; refine Finset.sum_congr rfl fun H _ ↦ ?_
  have hones : ∀ x : Fin k → Ω, (∑ z : Fin k → Bool, ∏ i : Fin k,
      if i ∈ H then (if z i then pν else 1 - pν) else (if f (x i) = z i then 1 else 0)) = 1 :=
    fun x ↦ (sum_pi_prod (fun (i : Fin k) (b : Bool) ↦
      if i ∈ H then (if b then pν else 1 - pν) else (if f (x i) = b then 1 else 0))).trans <|
      Finset.prod_eq_one fun i _ ↦ by
        rw [Fintype.sum_bool]; by_cases hi : i ∈ H <;> [simp [hi]; (cases f (x i) <;> simp [hi])]
  have hstep1 : (∑ x : Fin k → Ω, coupledWeight Pμ Pν η x H *
          cubeExpect (fun r ↦ gSign (rerandomize f x H r)) ^ 2) =
      ∑ x : Fin k → Ω, ∑ z : Fin k → Bool,
        (∏ i : Fin k, if i ∈ H then η * Pμ (x i) * (if z i then pν else 1 - pν)
          else (1 - η) * Pν (x i) * (if f (x i) = z i then 1 else 0)) * hybridPhi gSign H z := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show coupledWeight Pμ Pν η x H * cubeExpect (fun r ↦ gSign (rerandomize f x H r)) ^ 2 =
        (∑ z : Fin k → Bool, ∏ i : Fin k,
          if i ∈ H then (if z i then pν else 1 - pν) else (if f (x i) = z i then 1 else 0)) *
          (coupledWeight Pμ Pν η x H * hybridPhi gSign H (fun i ↦ f (x i))) by
        rw [hones x, one_mul]; rfl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← mul_assoc, show (∏ i : Fin k, if i ∈ H then (if z i then pν else 1 - pν)
          else (if f (x i) = z i then 1 else 0)) * coupledWeight Pμ Pν η x H =
        ∏ i : Fin k, if i ∈ H then η * Pμ (x i) * (if z i then pν else 1 - pν)
          else (1 - η) * Pν (x i) * (if f (x i) = z i then 1 else 0) by
        rw [coupledWeight, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ H <;> simp [hi, mul_comm]]
    by_cases hmatch : ∀ i : Fin k, i ∉ H → f (x i) = z i
    · rw [hybridPhi_congr gSign H hmatch]
    · push Not at hmatch; obtain ⟨i₀, hi₀, hne⟩ := hmatch
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, hne]), zero_mul, zero_mul]
  rw [hstep1, Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.sum_mul, sum_pi_prod (fun (i : Fin k) (ω : Ω) ↦
    if i ∈ H then η * Pμ ω * (if z i then pν else 1 - pν)
    else (1 - η) * Pν ω * (if f ω = z i then 1 else 0)), ← mul_assoc]
  congr 1; rw [berWeight, hybridBitWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; simp only [Nat.not_lt_zero, ite_false]
  by_cases hi : i ∈ H
  · simp only [hi, ite_true]
    rw [show (∑ ω : Ω, η * Pμ ω * (if z i then pν else 1 - pν)) =
        η * (if z i then pν else 1 - pν) * (∑ ω : Ω, Pμ ω) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hPμ₁, mul_one]
  · simp only [hi, ite_false]
    rw [show (∑ ω : Ω, (1 - η) * Pν ω * (if f ω = z i then 1 else 0)) =
        (1 - η) * (∑ ω : Ω, if f ω = z i then Pν ω else 0) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
    cases z i <;> simp only [Bool.false_eq_true, ite_true, ite_false, hpν_false, pν]

private lemma hybrid_end_eq_noiseStab {k : ℕ} (η p : ℝ) (gSign : (Fin k → Bool) → ℝ) :
    (∑ H : Finset (Fin k), berWeight η H *
      ∑ z : Fin k → Bool, hybridBitWeight p k z * hybridPhi gSign H z) =
    noiseStab (1 - η) gSign := by
  simp_rw [show ∀ z : Fin k → Bool, hybridBitWeight p k z = ((2 : ℝ) ^ k)⁻¹ from fun z ↦ by
    rw [hybridBitWeight]
    simp only [Fin.is_lt, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      one_div, inv_pow]]
  have hinner : ∀ H : Finset (Fin k), (∑ z : Fin k → Bool, ((2 : ℝ) ^ k)⁻¹ * hybridPhi gSign H z) =
      ∑ S : Finset (Fin k), if Disjoint S H then fourierCoeff gSign S ^ 2 else 0 := fun H ↦ by
    rw [show (∑ z : Fin k → Bool, ((2 : ℝ) ^ k)⁻¹ * hybridPhi gSign H z) =
        cubeExpect (fun z : Fin k → Bool ↦ hybridPhi gSign H z) by
      rw [cubeExpect_def, Fintype.card_fin, ← Finset.mul_sum, div_eq_inv_mul]
      exact congrArg _ (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl)]
    have hrerand : ∀ z : Fin k → Bool,
        cubeExpect (fun r : Fin k → Bool ↦ gSign (fun i ↦ if i ∈ H then r i else z i)) =
          ∑ S : Finset (Fin k),
            (if Disjoint S H then fourierCoeff gSign S else 0) * walshChar S z := fun z ↦ by
      rw [show (fun r : Fin k → Bool ↦ gSign (fun i ↦ if i ∈ H then r i else z i)) =
          fun r ↦ ∑ S : Finset (Fin k),
            fourierCoeff gSign S * (walshChar (S \ H) z * walshChar (S ∩ H) r) by
        ext r; rw [fourier_inversion gSign]
        refine Finset.sum_congr rfl fun S _ ↦ congrArg (fourierCoeff gSign S * ·) ?_
        rw [walshChar_def, walshChar_def, walshChar_def]
        conv_lhs =>
          rw [← Finset.sdiff_union_inter S H, Finset.prod_union (Finset.disjoint_sdiff_inter S H)]
        exact congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).right])
          (Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_inter.mp hi).right]),
        cubeExpect_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [cubeExpect_smul, cubeExpect_smul, cubeExpect_walshChar]
      by_cases hd : Disjoint S H
      · simp [hd, Finset.disjoint_iff_inter_eq_empty.mp hd,
          Finset.sdiff_eq_self_iff_disjoint.mpr hd]
      · simp [hd, Finset.nonempty_iff_ne_empty.mpr fun he ↦
          hd (Finset.disjoint_iff_inter_eq_empty.mpr he)]
    rw [congrArg cubeExpect (funext fun z ↦ by rw [hybridPhi, hrerand z]), parseval]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [show fourierCoeff (fun z : Fin k → Bool ↦ ∑ T : Finset (Fin k),
          (if Disjoint T H then fourierCoeff gSign T else 0) * walshChar T z) S =
        if Disjoint S H then fourierCoeff gSign S else 0 by
      rw [fourierCoeff_sum]; simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
      rw [Finset.sum_eq_single S (fun _ _ hTS ↦ by simp [hTS])
        (fun hm ↦ absurd (Finset.mem_univ S) hm)]; simp]; split_ifs <;> norm_num
  simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm, noiseStab_eq_sum_fourierCoeff_sq]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [show (∑ H : Finset (Fin k), berWeight η H *
        (if Disjoint S H then fourierCoeff gSign S ^ 2 else 0)) =
      (∑ H : Finset (Fin k), if Disjoint S H then berWeight η H else 0) *
        fourierCoeff gSign S ^ 2 by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]; congr 1
  simp_rw [show ∀ H : Finset (Fin k), (if Disjoint S H then berWeight η H else 0) =
      ∏ i : Fin k, if i ∈ H then (if i ∈ S then 0 else η) else 1 - η from fun H ↦ by
    by_cases hd : Disjoint S H
    · simp only [hd, ite_true, berWeight]
      exact Finset.prod_congr rfl fun i _ ↦ by
        by_cases hi : i ∈ H <;> [simp [hi, Finset.disjoint_right.mp hd hi]; simp [hi]]
    · simp only [hd, ite_false]; obtain ⟨i₀, hi₀S, hi₀H⟩ := Finset.not_disjoint_iff.mp hd
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀S, hi₀H])).symm,
    sum_finset_prod_ite,
    show ∀ i : Fin k, (if i ∈ S then (0 : ℝ) else η) + (1 - η) = if i ∈ S then 1 - η else 1 from
      fun i ↦ by by_cases hi : i ∈ S <;> simp [hi],
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  exact congrArg ((1 - η) ^ ·) (congrArg Finset.card (by ext i; simp))

private lemma hybrid_step_abs_le {k : ℕ} {η p β : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hβ : |p - 1 / 2| ≤ β)
    {gSign : (Fin k → Bool) → ℝ} (hg : ∀ z, |gSign z| ≤ 1) {t : ℕ} (ht : t < k) :
    |(∑ H : Finset (Fin k), berWeight η H *
        ∑ z : Fin k → Bool, hybridBitWeight p t z * hybridPhi gSign H z) -
      (∑ H : Finset (Fin k), berWeight η H *
        ∑ z : Fin k → Bool, hybridBitWeight p (t + 1) z * hybridPhi gSign H z)| ≤ (1 - η) * β := by
  let i₀ : Fin k := ⟨t, ht⟩
  have hphi_bounds : ∀ H z, 0 ≤ hybridPhi gSign H z ∧ hybridPhi gSign H z ≤ 1 := fun H z ↦ by
    refine ⟨sq_nonneg _, ?_⟩; rw [hybridPhi]
    have habs :
        |cubeExpect (fun r : Fin k → Bool ↦ gSign (fun i ↦ if i ∈ H then r i else z i))| ≤ 1 :=
      (abs_cubeExpect_le _).trans ((cubeExpect_mono fun _ ↦ hg _).trans_eq (cubeExpect_const 1))
    nlinarith [abs_le.mp habs]
  have hdiff_H : ∀ H : Finset (Fin k),
      |(∑ z : Fin k → Bool, hybridBitWeight p t z * hybridPhi gSign H z) -
        (∑ z : Fin k → Bool, hybridBitWeight p (t + 1) z * hybridPhi gSign H z)| ≤
        if i₀ ∈ H then 0 else β := fun H ↦ by
    let e : Bool × ({j : Fin k // j ≠ i₀} → Bool) ≃ (Fin k → Bool) :=
      { toFun := fun q j ↦ if hj : j = i₀ then q.fst else q.snd ⟨j, hj⟩
        invFun := fun z ↦ (z i₀, fun j ↦ z j.val)
        left_inv := fun ⟨b, y⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj])
        right_inv := fun z ↦ funext fun j ↦ by
          by_cases hj : j = i₀ <;> [subst hj; skip] <;> simp [*] }
    let wRest : ({j : Fin k // j ≠ i₀} → Bool) → ℝ := fun y ↦ ∏ j : {j : Fin k // j ≠ i₀},
      if (j.val : ℕ) < t then (1 / 2 : ℝ) else (if y j then p else 1 - p)
    have hwRest_nn : ∀ y, 0 ≤ wRest y := fun y ↦ Finset.prod_nonneg fun _ _ ↦ by
      split_ifs <;> linarith
    have hwRest_sum : (∑ y : {j : Fin k // j ≠ i₀} → Bool, wRest y) = 1 :=
      (sum_pi_prod (fun (j : {j : Fin k // j ≠ i₀}) (b : Bool) ↦
        if (j.val : ℕ) < t then (1 / 2 : ℝ) else (if b then p else 1 - p))).trans <|
        Finset.prod_eq_one fun _ _ ↦ by
          rw [Fintype.sum_bool]; simp only [ite_true, Bool.false_eq_true, ite_false]
          split_ifs <;> ring
    have hsplit : ∀ (s : ℕ) (hs : s = t ∨ s = t + 1) (b : Bool) (y : {j : Fin k // j ≠ i₀} → Bool),
        hybridBitWeight p s (e (b, y)) =
          (if s = t then (if b then p else 1 - p) else 1 / 2) * wRest y := fun s hs b y ↦ by
      rw [hybridBitWeight, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1
      · rcases hs with rfl | rfl <;> simp [i₀, e]
      · rw [Finset.prod_subtype (Finset.univ.erase i₀) (p := fun j : Fin k ↦ j ≠ i₀)
          (fun j ↦ by simp [Finset.mem_erase])]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hne_nat : (j.val : ℕ) ≠ t := fun heq ↦ j.property (Fin.ext heq)
        rcases hs with rfl | rfl <;>
          [simp [e, j.property]; simp [e, j.property, show (j.val : ℕ) < t + 1 ↔ (j.val : ℕ) < t by
            omega]]
    let A : Bool → ℝ := fun b ↦
      ∑ y : {j : Fin k // j ≠ i₀} → Bool, wRest y * hybridPhi gSign H (e (b, y))
    rw [show (∑ z : Fin k → Bool, hybridBitWeight p t z * hybridPhi gSign H z) =
        p * A true + (1 - p) * A false by
          rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
          simp_rw [hsplit t (Or.inl rfl), ite_true, Bool.false_eq_true, ite_false, mul_assoc,
            ← Finset.mul_sum]; rfl,
      show (∑ z : Fin k → Bool, hybridBitWeight p (t + 1) z * hybridPhi gSign H z) =
        (1 / 2 : ℝ) * A true + (1 / 2 : ℝ) * A false by
          rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
          simp_rw [hsplit (t + 1) (Or.inr rfl), show t + 1 ≠ t by omega, ite_false, mul_assoc,
            ← Finset.mul_sum]; rfl,
      show (p * A true + (1 - p) * A false) - ((1 / 2 : ℝ) * A true + (1 / 2 : ℝ) * A false) =
        (p - 1 / 2) * (A true - A false) by ring]
    by_cases hi₀ : i₀ ∈ H
    · simp only [hi₀, ite_true]
      rw [show A true = A false from Finset.sum_congr rfl fun y _ ↦ congrArg _ <|
        hybridPhi_congr gSign H fun j hj ↦ by simp [e, show j ≠ i₀ from fun heq ↦ hj (heq ▸ hi₀)],
        sub_self, mul_zero, abs_zero]
    · simp only [hi₀, ite_false]
      have hAb : ∀ b, 0 ≤ A b ∧ A b ≤ 1 := fun b ↦
        ⟨Finset.sum_nonneg fun y _ ↦ mul_nonneg (hwRest_nn y) (hphi_bounds H (e (b, y))).left,
          (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
            (hphi_bounds H (e (b, y))).right (hwRest_nn y)).trans_eq
            (by simp only [mul_one, hwRest_sum])⟩
      rw [abs_mul]
      exact (mul_le_mul hβ (abs_le.mpr ⟨by linarith [(hAb true).left, (hAb false).right],
        by linarith [(hAb true).right, (hAb false).left]⟩) (abs_nonneg _)
        (le_trans (abs_nonneg _) hβ)).trans_eq (mul_one β)
  have hbw_nn : ∀ H : Finset (Fin k), 0 ≤ berWeight η H := fun H ↦
    Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> [exact hη₀; exact sub_nonneg.mpr hη₁]
  rw [← Finset.sum_sub_distrib]
  have htri : |∑ H : Finset (Fin k),
        (berWeight η H * ∑ z, hybridBitWeight p t z * hybridPhi gSign H z -
          berWeight η H * ∑ z, hybridBitWeight p (t + 1) z * hybridPhi gSign H z)| ≤
      ∑ H : Finset (Fin k), |berWeight η H *
        ((∑ z, hybridBitWeight p t z * hybridPhi gSign H z) -
          (∑ z, hybridBitWeight p (t + 1) z * hybridPhi gSign H z))| := by
    simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
  refine (htri.trans <| Finset.sum_le_sum fun H _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, sum_berWeight_notMem η i₀])
  rw [abs_mul, abs_of_nonneg (hbw_nn H)]
  have hstep := mul_le_mul_of_nonneg_left (hdiff_H H) (hbw_nn H)
  split_ifs at hstep ⊢ <;> simpa using hstep

/-- **Exact Noise-Stability Identity under Exact Balance on $P_\nu$**. -/
theorem coupledExpect_rerand_sq_eq_noiseStab [Fintype Ω] {k : ℕ}
    {Pμ Pν : Ω → ℝ} (hPμ₁ : ∑ ω : Ω, Pμ ω = 1) (hPν₁ : ∑ ω : Ω, Pν ω = 1)
    (η : ℝ) (f : Ω → Bool)
    (hf_bal : (∑ ω : Ω, if f ω = true then Pν ω else 0) = 1 / 2) (gSign : (Fin k → Bool) → ℝ) :
    coupledExpect Pμ Pν η (fun x H ↦ cubeExpect (fun r ↦ gSign (rerandomize f x H r)) ^ 2) =
      noiseStab (1 - η) gSign := by
  rw [coupledExpect_rerand_sq_eq_hybrid_zero hPμ₁ hPν₁ η f gSign, hf_bal]
  simp_rw [show ∀ z : Fin k → Bool, hybridBitWeight (1 / 2) 0 z = hybridBitWeight (1 / 2) k z from
    fun z ↦ Finset.prod_congr rfl fun i _ ↦ by
      simp only [Nat.not_lt_zero, ite_false, i.isLt, ite_true]; cases z i <;> norm_num]
  exact hybrid_end_eq_noiseStab η (1 / 2) gSign

/-- **Hybrid Perturbation Bound** with error $(1 - \eta) k \beta$. -/
theorem abs_coupledExpect_rerand_sq_sub_noiseStab_le [Fintype Ω] {k : ℕ}
    {Pμ Pν : Ω → ℝ} {η β : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hPμ₁ : ∑ ω : Ω, Pμ ω = 1) (hPν₀ : ∀ ω, 0 ≤ Pν ω) (hPν₁ : ∑ ω : Ω, Pν ω = 1)
    (f : Ω → Bool) (hβ : |(∑ ω : Ω, if f ω = true then Pν ω else 0) - 1 / 2| ≤ β)
    (gSign : (Fin k → Bool) → ℝ) (hg : ∀ z, |gSign z| ≤ 1) :
    |coupledExpect Pμ Pν η (fun x H ↦ cubeExpect (fun r ↦ gSign (rerandomize f x H r)) ^ 2) -
        noiseStab (1 - η) gSign| ≤ (1 - η) * (k : ℝ) * β := by
  set pν : ℝ := ∑ ω : Ω, if f ω = true then Pν ω else 0
  have hpν₀ : 0 ≤ pν := Finset.sum_nonneg fun ω _ ↦ by split_ifs <;> [exact hPν₀ ω; exact le_rfl]
  have hpν₁ : pν ≤ 1 := (Finset.sum_le_sum fun ω _ ↦ by
    split_ifs <;> [exact le_rfl; exact hPν₀ ω]).trans_eq hPν₁
  let T : ℕ → ℝ := fun t ↦ ∑ H : Finset (Fin k), berWeight η H *
    ∑ z : Fin k → Bool, hybridBitWeight pν t z * hybridPhi gSign H z
  rw [coupledExpect_rerand_sq_eq_hybrid_zero hPμ₁ hPν₁ η f gSign,
    ← hybrid_end_eq_noiseStab η pν gSign]
  change |T 0 - T k| ≤ (1 - η) * (k : ℝ) * β
  have htele : ∀ n ≤ k, |T 0 - T n| ≤ (n : ℝ) * ((1 - η) * β) := by
    intro n hn; induction n with
    | zero => simp
    | succ n ih =>
      have hstep := hybrid_step_abs_le hη₀ hη₁ hpν₀ hpν₁ hβ hg (Nat.lt_of_succ_le hn)
      have htri : |T 0 - T (n + 1)| ≤ |T 0 - T n| + |T n - T (n + 1)| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (T 0 - T n) (T n - T (n + 1))
      rw [Nat.cast_add, Nat.cast_one]; linarith [ih (Nat.le_of_succ_le hn)]
  linarith [htele k le_rfl]

/-- **Combined Product-Measure Cauchy--Schwarz and Noise-Stability Correlation Bound**. -/
theorem sq_coupledExpect_rerand_le_noiseStab_add [Fintype Ω] {k : ℕ}
    {Pμ Pν : Ω → ℝ} {η β : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hPμ₀ : ∀ ω, 0 ≤ Pμ ω) (hPμ₁ : ∑ ω : Ω, Pμ ω = 1)
    (hPν₀ : ∀ ω, 0 ≤ Pν ω) (hPν₁ : ∑ ω : Ω, Pν ω = 1)
    (f : Ω → Bool) (hβ : |(∑ ω : Ω, if f ω = true then Pν ω else 0) - 1 / 2| ≤ β)
    (gSign : (Fin k → Bool) → ℝ) (hg : ∀ z, |gSign z| ≤ 1)
    (h : (Fin k → Ω) → Finset (Fin k) → ℝ) (hh : ∀ x H, |h x H| ≤ 1) :
    (coupledExpect Pμ Pν η
        (fun x H ↦ h x H * cubeExpect (fun r ↦ gSign (rerandomize f x H r)))) ^ 2 ≤
      noiseStab (1 - η) gSign + 2 * (k : ℝ) * β := by
  have hcs := sq_coupledExpect_rerand_le hη₀ hη₁ hPμ₀ hPμ₁ hPν₀ hPν₁ f gSign h hh
  have hpert := abs_coupledExpect_rerand_sq_sub_noiseStab_le hη₀ hη₁ hPμ₁ hPν₀ hPν₁ f hβ gSign hg
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans hβ
  have h1 : (1 - η) * (k : ℝ) * β ≤ 2 * (k : ℝ) * β := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hβ0]
  linarith [(abs_le.mp hpert).right]

end HybridRerandomization

/-! ### Section 5: Concrete Evaluations and Non-Vacuity Witnesses -/
/-- Concrete evaluation on `Fin 3`: $\mathrm{Stab}_{1/2}(\mathrm{Maj}_3) = 13 / 32$. -/
theorem noiseStab_maj3Fun_half : noiseStab (1 / 2 : ℝ) maj3Fun = 13 / 32 := by
  rw [noiseStab_maj3Fun]; norm_num
/-- Concrete evaluation of depth-$2$ recursive $3$-majority at $\rho = 1 / 2$. -/
theorem noiseStab_recMaj3Fun_two_half : noiseStab (1 / 2 : ℝ) (recMaj3Fun 2) = 42133 / 131072 := by
  rw [noiseStab_recMaj3Fun_succ 1, noiseStab_recMaj3Fun_succ 0, noiseStab_recMaj3Fun_zero]; norm_num
/-- Concrete evaluation at $w = 1$: `balancedTribesCount 1 = 1`. -/
theorem balancedTribesCount_one : balancedTribesCount 1 = 1 := by classical
  have hbase : balancedTribesBase 1 = 1 := le_antisymm
    (Nat.find_min' (exists_tribes_pow_lt_half 1) (by norm_num)) (one_le_balancedTribesBase le_rfl)
  rw [balancedTribesCount]; simp only [le_refl, ite_true, hbase]; norm_num
-- Non-vacuity witnesses (kept private per PaperLib guidelines):
example : (1 / 2 : ℝ) / (Fintype.card (Fin 3) : ℝ) ≤ noiseStab (1 / 2 : ℝ) maj3Fun :=
  div_card_le_noiseStab_boolSign_comp_of_monotone monotone_maj3Bool
    ((show (fun x ↦ σ (maj3Bool x)) = majorityFun 1 from
        funext fun x ↦ (majorityFun_def 1 x).symm) ▸ cubeExpect_majorityFun 1) (by norm_num)
example : |cubeExpect (balancedTribesFun 1)| ≤ (2 : ℝ)⁻¹ ^ 1 ∧
    noiseStab (1 / 2 : ℝ) (balancedTribesFun 1) ≤ 9 * (2 : ℝ)⁻¹ ^ 1 :=
  ⟨abs_cubeExpect_balancedTribesFun_le le_rfl,
    noiseStab_balancedTribesFun_le le_rfl (by norm_num) (by norm_num)⟩
example :
    coupledExpect (Ω := Bool) (k := 1) (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) (1 / 2 : ℝ)
        (fun x H ↦ cubeExpect (fun r ↦ σ (rerandomize id x H r 0)) ^ 2) =
      noiseStab (1 - (1 / 2 : ℝ)) (fun z : Fin 1 → Bool ↦ σ (z 0)) :=
  coupledExpect_rerand_sq_eq_noiseStab (by rw [Fintype.sum_bool]; norm_num)
    (by rw [Fintype.sum_bool]; norm_num) (1 / 2) id
    (by rw [Fintype.sum_bool]; norm_num) (fun z ↦ σ (z 0))

end PaperLib.BooleanFunction
end -- noncomputable section
