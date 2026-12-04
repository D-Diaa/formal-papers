module

public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.Normalization

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Complex.ImplicitFunction

/-!
# Local Branch Immersions and Higher Derivative Identities

Building on the compact Riemann surface normalization `C.Normalization` (`Normalization.lean`), this
module establishes the higher-derivative identities along local holomorphic immersions, constructs
real-analytic local immersions at smooth real points and at real crunodes, and characterizes the
conjugate-tangent splitting at real acnodes.

## Main declarations

* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.det3C`: $3 \times 3$ complex determinant on
  `Fin 3 → ℂ`.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.hasDerivAt_eval_comp`: chain rule for evaluating a
  ternary polynomial along a differentiable curve.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.curve_deriv_identities`: first, second, and third
  derivative identities along a curve in `V(P)`.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodalPlaneCurve.exists_realLocalImmersion_smooth`:
  real-analytic local immersion at every smooth real point.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodalPlaneCurve.exists_nodeBranchImmersion`:
  node-branch local immersion with tangent-cone and reality/acnode characterization.
-/

public section

noncomputable section

open Complex Filter Metric MvPolynomial Set Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization ComplexConjugate

namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

/-- The unit disc of `ℂ`, as a subtype. -/
local notation "𝔻" => Set.Elem (ball (0 : ℂ) 1)

/-- The punctured unit disc of `ℂ`, as a subtype. -/
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-! ### Shared real/conjugation evaluation helpers and $3 \times 3$ determinant -/

/-- Evaluating a real polynomial mapped to `ℂ` on a real vector `Complex.ofRealHom ∘ v`. -/
theorem eval_map_ofReal_comp (P : MvPolynomial (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    eval (Complex.ofRealHom ∘ v) (MvPolynomial.map (algebraMap ℝ ℂ) P) = (eval v P : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Complex conjugation commutes with evaluating a real polynomial mapped to `ℂ`. -/
theorem eval_map_conj (P : MvPolynomial (Fin 3) ℝ) (v : Fin 3 → ℂ) :
    eval (fun k ↦ conj (v k)) (MvPolynomial.map (algebraMap ℝ ℂ) P) =
      conj (eval v (MvPolynomial.map (algebraMap ℝ ℂ) P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Determinant of three vectors in `ℂ³`. -/
def det3C (a b c : Fin 3 → ℂ) : ℂ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

theorem det3C_eq (a b c : Fin 3 → ℂ) :
    det3C a b c = a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
      a 2 * (b 0 * c 1 - b 1 * c 0) := by
  rw [det3C]

theorem det3C_eq_zero_of_mem_span {a b c : Fin 3 → ℂ} {α β : ℂ} (hc : c = α • a + β • b) :
    det3C a b c = 0 := by
  subst hc
  simp only [det3C, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem det3C_eq_zero_of_orthogonal {a b c g : Fin 3 → ℂ} (hg : g ≠ 0)
    (ha : ∑ i : Fin 3, a i * g i = 0) (hb : ∑ i : Fin 3, b i * g i = 0)
    (hc : ∑ i : Fin 3, c i * g i = 0) :
    det3C a b c = 0 := by
  simp only [Fin.sum_univ_three] at ha hb hc
  have hne : g 0 ≠ 0 ∨ g 1 ≠ 0 ∨ g 2 ≠ 0 := by
    by_contra h; push Not at h
    exact hg (funext fun i ↦ by fin_cases i <;> tauto)
  rcases hne with h0 | h1 | h2
  · have hprod : g 0 * det3C a b c = 0 := by
      simp only [det3C]
      linear_combination (b 1 * c 2 - b 2 * c 1) * ha - (a 1 * c 2 - a 2 * c 1) * hb +
        (a 1 * b 2 - a 2 * b 1) * hc
    exact (mul_eq_zero.mp hprod).resolve_left h0
  · have hprod : g 1 * det3C a b c = 0 := by
      simp only [det3C]
      linear_combination -(b 0 * c 2 - b 2 * c 0) * ha + (a 0 * c 2 - a 2 * c 0) * hb -
        (a 0 * b 2 - a 2 * b 0) * hc
    exact (mul_eq_zero.mp hprod).resolve_left h1
  · have hprod : g 2 * det3C a b c = 0 := by
      simp only [det3C]
      linear_combination (b 0 * c 1 - b 1 * c 0) * ha - (a 0 * c 1 - a 1 * c 0) * hb +
        (a 0 * b 1 - a 1 * b 0) * hc
    exact (mul_eq_zero.mp hprod).resolve_left h2

theorem det3C_eq_zero_iff_mem_span {a b c : Fin 3 → ℂ} (hli : LinearIndependent ℂ ![a, b]) :
    det3C a b c = 0 ↔ ∃ α β : ℂ, c = α • a + β • b := by
  refine ⟨fun hdet ↦ ?_, fun ⟨α, β, hc⟩ ↦ det3C_eq_zero_of_mem_span hc⟩
  let cr : Fin 3 → ℂ := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
  have hcr_ne : cr ≠ 0 := by
    intro h0
    have ha_ne : a ≠ 0 := fun ha ↦
      (one_ne_zero (α := ℂ)) (by simpa using
        Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two, ha]) 0)
    have hc0 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [cr] using congr_fun h0 0
    have hc1 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [cr] using congr_fun h0 1
    have hc2 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [cr] using congr_fun h0 2
    by_cases ha0 : a 0 ≠ 0
    · have hcomb : b 0 • a + (-a 0) • b = 0 := by
        ext i; fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        · ring
        · linear_combination -hc2
        · linear_combination hc1
      have := Fintype.linearIndependent_iff.mp hli ![b 0, -a 0]
        (by simpa [Fin.sum_univ_two] using hcomb) 1
      exact ha0 (neg_eq_zero.mp (by simpa using this))
    · by_cases ha1 : a 1 ≠ 0
      · have hcomb : b 1 • a + (-a 1) • b = 0 := by
          ext i; fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          · linear_combination hc2
          · ring
          · linear_combination -hc0
        have := Fintype.linearIndependent_iff.mp hli ![b 1, -a 1]
          (by simpa [Fin.sum_univ_two] using hcomb) 1
        exact ha1 (neg_eq_zero.mp (by simpa using this))
      · have ha2 : a 2 ≠ 0 := fun h2 ↦ ha_ne (funext fun i ↦ by
          fin_cases i <;> [exact not_not.mp ha0; exact not_not.mp ha1; exact h2])
        have hcomb : b 2 • a + (-a 2) • b = 0 := by
          ext i; fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          · linear_combination -hc1
          · linear_combination hc0
          · ring
        have := Fintype.linearIndependent_iff.mp hli ![b 2, -a 2]
          (by simpa [Fin.sum_univ_two] using hcomb) 1
        exact ha2 (neg_eq_zero.mp (by simpa using this))
  have hdot : c 0 * cr 0 + c 1 * cr 1 + c 2 * cr 2 = 0 := by
    simp only [det3C] at hdet
    simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hdet
  by_cases h2 : cr 2 ≠ 0
  · refine ⟨(c 0 * b 1 - c 1 * b 0) / cr 2, (a 0 * c 1 - a 1 * c 0) / cr 2, ?_⟩
    ext i; match i with
    | 0 =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← mul_div_right_comm, ← mul_div_right_comm, ← add_div, eq_div_iff h2]
      simp only [cr, Matrix.cons_val]; ring
    | 1 =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← mul_div_right_comm, ← mul_div_right_comm, ← add_div, eq_div_iff h2]
      simp only [cr, Matrix.cons_val]; ring
    | 2 =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← mul_div_right_comm, ← mul_div_right_comm, ← add_div, eq_div_iff h2]
      simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdot ⊢
      linear_combination hdot
  · by_cases h1 : cr 1 ≠ 0
    · refine ⟨(c 2 * b 0 - c 0 * b 2) / cr 1, (a 2 * c 0 - a 0 * c 2) / cr 1, ?_⟩
      ext i; match i with
      | 0 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← mul_div_right_comm, ← mul_div_right_comm, ← add_div, eq_div_iff h1]
        simp only [cr, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      | 1 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← mul_div_right_comm, ← mul_div_right_comm, ← add_div, eq_div_iff h1]
        simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdot ⊢
        linear_combination hdot
      | 2 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← mul_div_right_comm, ← mul_div_right_comm, ← add_div, eq_div_iff h1]
        simp only [cr, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    · have h0 : cr 0 ≠ 0 := fun hc0 ↦ hcr_ne (funext fun i ↦ by
        fin_cases i <;> [exact hc0; exact not_not.mp h1; exact not_not.mp h2])
      refine ⟨(c 1 * b 2 - c 2 * b 1) / cr 0, (a 1 * c 2 - a 2 * c 1) / cr 0, ?_⟩
      ext i; match i with
      | 0 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← mul_div_right_comm, ← mul_div_right_comm, ← add_div, eq_div_iff h0]
        simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdot ⊢
        linear_combination hdot
      | 1 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← mul_div_right_comm, ← mul_div_right_comm, ← add_div, eq_div_iff h0]
        simp only [cr, Matrix.cons_val_zero]; ring
      | 2 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← mul_div_right_comm, ← mul_div_right_comm, ← add_div, eq_div_iff h0]
        simp only [cr, Matrix.cons_val_zero]; ring

theorem det3C_ne_zero_of_linearIndependent {a b c : Fin 3 → ℂ}
    (hli : LinearIndependent ℂ ![a, b, c]) :
    det3C a b c ≠ 0 := by
  intro h0
  have hli2 : LinearIndependent ℂ ![a, b] := by
    refine Fintype.linearIndependent_iff.mpr fun f hf i ↦ ?_
    have hsum : ∑ k : Fin 3, (![f 0, f 1, 0] k) • (![a, b, c] k) = 0 := by
      simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hf
    have h := Fintype.linearIndependent_iff.mp hli ![f 0, f 1, 0] hsum
    fin_cases i
    · simpa using h 0
    · simpa using h 1
  obtain ⟨α, β, hc⟩ := (det3C_eq_zero_iff_mem_span hli2).mp h0
  have hsum : ∑ k : Fin 3, (![α, β, -1] k) • (![a, b, c] k) = 0 := by
    ext j; simp [Fin.sum_univ_three, hc]
  have h := Fintype.linearIndependent_iff.mp hli ![α, β, -1] hsum 2
  simp at h

/-! ### Higher derivative identities along analytic curves -/

/-- Chain rule for `z ↦ eval (γ z) P` for any complex ternary polynomial `P`. -/
theorem hasDerivAt_eval_comp {P : MvPolynomial (Fin 3) ℂ} {γ : ℂ → Fin 3 → ℂ} {γ' : Fin 3 → ℂ}
    {z : ℂ} (hγ : ∀ k : Fin 3, HasDerivAt (fun w ↦ γ w k) (γ' k) z) :
    HasDerivAt (fun w ↦ eval (γ w) P) (eval (γ z) (firstPolar γ' P)) z := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, eval_firstPolar, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
    exact hasDerivAt_const z a
  | add p q hp hq =>
    simp only [eval_firstPolar, map_add, mul_add, Finset.sum_add_distrib] at hp hq ⊢
    exact hp.fun_add hq
  | mul_X p j hp =>
    simp only [eval_mul, eval_X, eval_firstPolar, pderiv_mul, eval_add] at hp ⊢
    have hmul := hp.fun_mul (hγ j)
    refine hmul.congr_deriv ?_
    have hsum : ∑ i : Fin 3, γ' i * (eval (γ z) (pderiv i p) * γ z j +
        eval (γ z) p * eval (γ z) (pderiv i (X j))) =
        (∑ i : Fin 3, γ' i * eval (γ z) (pderiv i p)) * γ z j +
        eval (γ z) p * γ' j := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro i _ hij; simp [pderiv_X, Ne.symm hij]
        · intro h; exact absurd (Finset.mem_univ j) h
    exact hsum.symm

/-- First, second, and third derivative identities along a curve `γ` with `eval (γ z) P = 0`
near `0`. -/
theorem curve_deriv_identities {P : MvPolynomial (Fin 3) ℂ} {γ : ℂ → Fin 3 → ℂ}
    (hγ : ∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ γ w k) 0)
    (hzero : ∀ᶠ z in 𝓝 (0 : ℂ), eval (γ z) P = 0) :
    eval (γ 0) (firstPolar (deriv γ 0) P) = 0 ∧
    eval (γ 0) (firstPolar (deriv (deriv γ) 0) P) + hessianQuad P (γ 0) (deriv γ 0) = 0 ∧
    eval (γ 0) (firstPolar (deriv (deriv (deriv γ)) 0) P) +
      3 * hessianBilin P (γ 0) (deriv γ 0) (deriv (deriv γ) 0) +
      cubicDirDeriv P (γ 0) (deriv γ 0) = 0 := by
  have h1_ev : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasDerivAt (fun w ↦ eval (γ w) P) (eval (γ z) (firstPolar (deriv γ z) P)) z ∧
      (∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ γ w k) z) := by
    have hanal : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ γ w k) z :=
      Filter.eventually_all.mpr fun k ↦ (hγ k).eventually_analyticAt
    filter_upwards [hanal] with z hz
    refine ⟨hasDerivAt_eval_comp fun k ↦ ?_, hz⟩
    rw [deriv_pi_apply fun j ↦ (hz j).differentiableAt]
    exact (hz k).differentiableAt.hasDerivAt
  have hfirst_ev : ∀ᶠ z in 𝓝 (0 : ℂ), eval (γ z) (firstPolar (deriv γ z) P) = 0 := by
    have hdz : ∀ᶠ z in 𝓝 (0 : ℂ), deriv (fun w ↦ eval (γ w) P) z = 0 := by
      filter_upwards [hzero.eventually_nhds] with z hz
      have heq : (fun w ↦ eval (γ w) P) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := hz
      rw [heq.deriv_eq, deriv_const]
    filter_upwards [h1_ev, hdz] with z h1 h2
    rw [← h1.1.deriv, h2]
  have h1 : eval (γ 0) (firstPolar (deriv γ 0) P) = 0 := hfirst_ev.self_of_nhds
  have h2_ev : ∀ᶠ z in 𝓝 (0 : ℂ),
      eval (γ z) (firstPolar (deriv (deriv γ) z) P) + hessianQuad P (γ z) (deriv γ z) = 0 := by
    have hanal : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ γ w k) z :=
      Filter.eventually_all.mpr fun k ↦ (hγ k).eventually_analyticAt
    have hd_zero : ∀ᶠ z in 𝓝 (0 : ℂ),
        deriv (fun w ↦ eval (γ w) (firstPolar (deriv γ w) P)) z = 0 := by
      filter_upwards [hfirst_ev.eventually_nhds] with z hz
      have heq : (fun w ↦ eval (γ w) (firstPolar (deriv γ w) P)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := hz
      rw [heq.deriv_eq, deriv_const]
    filter_upwards [hanal, hd_zero] with z hz hdz
    have hhd : HasDerivAt (fun w ↦ eval (γ w) (firstPolar (deriv γ w) P))
        (eval (γ z) (firstPolar (deriv (deriv γ) z) P) + hessianQuad P (γ z) (deriv γ z)) z := by
      have hterm : ∀ i : Fin 3, HasDerivAt (fun w ↦ deriv γ w i * eval (γ w) (pderiv i P))
          (deriv (deriv γ) z i * eval (γ z) (pderiv i P) +
            deriv γ z i * eval (γ z) (firstPolar (deriv γ z) (pderiv i P))) z := fun i ↦ by
        have hd_i : HasDerivAt (fun w ↦ deriv γ w i) (deriv (deriv γ) z i) z := by
          have hda : ∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ deriv γ w k) z := fun k ↦ by
            refine ((hz k).deriv).congr ?_
            filter_upwards [Filter.eventually_all.mpr fun j ↦ (hz j).eventually_analyticAt]
              with w hw
            exact (deriv_pi_apply (fun j ↦ (hw j).differentiableAt) k).symm
          rw [deriv_pi_apply fun j ↦ (hda j).differentiableAt]
          exact (hda i).differentiableAt.hasDerivAt
        have hp_i : HasDerivAt (fun w ↦ eval (γ w) (pderiv i P))
            (eval (γ z) (firstPolar (deriv γ z) (pderiv i P))) z :=
          hasDerivAt_eval_comp fun k ↦ by
            rw [deriv_pi_apply fun j ↦ (hz j).differentiableAt]
            exact (hz k).differentiableAt.hasDerivAt
        exact hd_i.fun_mul hp_i
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hterm i)
      refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_) |>.congr_deriv ?_
      · simp [eval_firstPolar]
      · simp only [Finset.sum_add_distrib, eval_firstPolar, hessianQuad_def, hessianBilin_eq_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pderiv_comm]
        ring
    rw [← hhd.deriv, hdz]
  have h2 : eval (γ 0) (firstPolar (deriv (deriv γ) 0) P) + hessianQuad P (γ 0) (deriv γ 0) = 0 :=
    h2_ev.self_of_nhds
  have h3 : eval (γ 0) (firstPolar (deriv (deriv (deriv γ)) 0) P) +
      3 * hessianBilin P (γ 0) (deriv γ 0) (deriv (deriv γ) 0) +
      cubicDirDeriv P (γ 0) (deriv γ 0) = 0 := by
    have hd_zero : deriv (fun w ↦ eval (γ w) (firstPolar (deriv (deriv γ) w) P) +
        hessianQuad P (γ w) (deriv γ w)) 0 = 0 := by
      have heq : (fun w ↦ eval (γ w) (firstPolar (deriv (deriv γ) w) P) +
          hessianQuad P (γ w) (deriv γ w)) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (0 : ℂ) := h2_ev
      rw [heq.deriv_eq, deriv_const]
    have hda1 : ∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ deriv γ w k) 0 := fun k ↦ by
      refine ((hγ k).deriv).congr ?_
      filter_upwards [Filter.eventually_all.mpr fun j ↦ (hγ j).eventually_analyticAt] with w hw
      exact (deriv_pi_apply (fun j ↦ (hw j).differentiableAt) k).symm
    have hda2 : ∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ deriv (deriv γ) w k) 0 := fun k ↦ by
      refine ((hda1 k).deriv).congr ?_
      filter_upwards [Filter.eventually_all.mpr fun j ↦ (hda1 j).eventually_analyticAt] with w hw
      exact (deriv_pi_apply (fun j ↦ (hw j).differentiableAt) k).symm
    have hpart1 : HasDerivAt (fun w ↦ eval (γ w) (firstPolar (deriv (deriv γ) w) P))
        (eval (γ 0) (firstPolar (deriv (deriv (deriv γ)) 0) P) +
          hessianBilin P (γ 0) (deriv γ 0) (deriv (deriv γ) 0)) 0 := by
      have hterm : ∀ i : Fin 3,
          HasDerivAt (fun w ↦ deriv (deriv γ) w i * eval (γ w) (pderiv i P))
            (deriv (deriv (deriv γ)) 0 i * eval (γ 0) (pderiv i P) +
              deriv (deriv γ) 0 i * eval (γ 0) (firstPolar (deriv γ 0) (pderiv i P))) 0 :=
        fun i ↦ by
          have hd_i : HasDerivAt (fun w ↦ deriv (deriv γ) w i) (deriv (deriv (deriv γ)) 0 i) 0 := by
            rw [deriv_pi_apply fun j ↦ (hda2 j).differentiableAt]
            exact (hda2 i).differentiableAt.hasDerivAt
          have hp_i : HasDerivAt (fun w ↦ eval (γ w) (pderiv i P))
              (eval (γ 0) (firstPolar (deriv γ 0) (pderiv i P))) 0 :=
            hasDerivAt_eval_comp fun k ↦ by
              rw [deriv_pi_apply fun j ↦ (hγ j).differentiableAt]
              exact (hγ k).differentiableAt.hasDerivAt
          exact hd_i.fun_mul hp_i
      refine (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hterm i)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [eval_firstPolar]) |>.congr_deriv ?_
      simp only [Finset.sum_add_distrib, eval_firstPolar, hessianBilin_eq_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pderiv_comm]
      ring
    have hpart2 : HasDerivAt (fun w ↦ hessianQuad P (γ w) (deriv γ w))
        (2 * hessianBilin P (γ 0) (deriv γ 0) (deriv (deriv γ) 0) +
          cubicDirDeriv P (γ 0) (deriv γ 0)) 0 := by
      have hterm : ∀ i j : Fin 3,
          HasDerivAt (fun w ↦ deriv γ w i * deriv γ w j * eval (γ w) (pderiv i (pderiv j P)))
            ((deriv (deriv γ) 0 i * deriv γ 0 j + deriv γ 0 i * deriv (deriv γ) 0 j) *
              eval (γ 0) (pderiv i (pderiv j P)) +
              deriv γ 0 i * deriv γ 0 j *
                eval (γ 0) (firstPolar (deriv γ 0) (pderiv i (pderiv j P)))) 0 := fun i j ↦ by
        have hdi : HasDerivAt (fun w ↦ deriv γ w i) (deriv (deriv γ) 0 i) 0 := by
          rw [deriv_pi_apply fun m ↦ (hda1 m).differentiableAt]
          exact (hda1 i).differentiableAt.hasDerivAt
        have hdj : HasDerivAt (fun w ↦ deriv γ w j) (deriv (deriv γ) 0 j) 0 := by
          rw [deriv_pi_apply fun m ↦ (hda1 m).differentiableAt]
          exact (hda1 j).differentiableAt.hasDerivAt
        have hpij : HasDerivAt (fun w ↦ eval (γ w) (pderiv i (pderiv j P)))
            (eval (γ 0) (firstPolar (deriv γ 0) (pderiv i (pderiv j P)))) 0 :=
          hasDerivAt_eval_comp fun k ↦ by
            rw [deriv_pi_apply fun m ↦ (hγ m).differentiableAt]
            exact (hγ k).differentiableAt.hasDerivAt
        exact (hdi.fun_mul hdj).fun_mul hpij
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm i j
      refine hsum.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [hessianQuad_def, hessianBilin_eq_sum])
        |>.congr_deriv ?_
      simp only [add_mul, Finset.sum_add_distrib, eval_firstPolar, cubicDirDeriv_eq_sum,
        hessianBilin_eq_sum]
      have hsym : ∑ i : Fin 3, ∑ j : Fin 3,
            deriv (deriv γ) 0 i * deriv γ 0 j * eval (γ 0) (pderiv i (pderiv j P)) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            deriv γ 0 i * deriv (deriv γ) 0 j * eval (γ 0) (pderiv i (pderiv j P)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pderiv_comm]; ring
      have hcub : ∑ i : Fin 3, ∑ j : Fin 3,
            deriv γ 0 i * deriv γ 0 j *
              ∑ k : Fin 3, deriv γ 0 k * eval (γ 0) (pderiv k (pderiv i (pderiv j P))) =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            deriv γ 0 i * deriv γ 0 j * deriv γ 0 k *
              eval (γ 0) (pderiv i (pderiv j (pderiv k P))) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pderiv_comm (i := k) (j := i), pderiv_comm (i := k) (j := j)]
        ring
      rw [hsym, hcub]
      ring
    have htot := hpart1.fun_add hpart2
    have htot_eq := htot.deriv.symm.trans hd_zero
    linear_combination htot_eq
  exact ⟨h1, h2, h3⟩

/-- Derivative of the Wronskian `z ↦ det3C (γ z) (γ' z) (γ'' z)` at `0`. -/
theorem hasDerivAt_wronskian {γ : ℂ → Fin 3 → ℂ}
    (hγ : ∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ γ w k) 0) :
    HasDerivAt (fun z ↦ det3C (γ z) (deriv γ z) (deriv (deriv γ) z))
      (det3C (γ 0) (deriv γ 0) (deriv (deriv (deriv γ)) 0)) 0 := by
  have hda1 : ∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ deriv γ w k) 0 := fun k ↦ by
    refine ((hγ k).deriv).congr ?_
    filter_upwards [Filter.eventually_all.mpr fun j ↦ (hγ j).eventually_analyticAt] with w hw
    exact (deriv_pi_apply (fun j ↦ (hw j).differentiableAt) k).symm
  have hda2 : ∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ deriv (deriv γ) w k) 0 := fun k ↦ by
    refine ((hda1 k).deriv).congr ?_
    filter_upwards [Filter.eventually_all.mpr fun j ↦ (hda1 j).eventually_analyticAt] with w hw
    exact (deriv_pi_apply (fun j ↦ (hw j).differentiableAt) k).symm
  have hd0 : ∀ k : Fin 3, HasDerivAt (fun w ↦ γ w k) (deriv γ 0 k) 0 := fun k ↦ by
    rw [deriv_pi_apply fun j ↦ (hγ j).differentiableAt]
    exact (hγ k).differentiableAt.hasDerivAt
  have hd1 : ∀ k : Fin 3, HasDerivAt (fun w ↦ deriv γ w k) (deriv (deriv γ) 0 k) 0 := fun k ↦ by
    rw [deriv_pi_apply fun j ↦ (hda1 j).differentiableAt]
    exact (hda1 k).differentiableAt.hasDerivAt
  have hd2 : ∀ k : Fin 3, HasDerivAt (fun w ↦ deriv (deriv γ) w k)
      (deriv (deriv (deriv γ)) 0 k) 0 := fun k ↦ by
    rw [deriv_pi_apply fun j ↦ (hda2 j).differentiableAt]
    exact (hda2 k).differentiableAt.hasDerivAt
  have h :=
    (((hd0 0).fun_mul (((hd1 1).fun_mul (hd2 2)).fun_sub ((hd1 2).fun_mul (hd2 1)))).fun_sub
      ((hd0 1).fun_mul (((hd1 0).fun_mul (hd2 2)).fun_sub ((hd1 2).fun_mul (hd2 0))))).fun_add
      ((hd0 2).fun_mul (((hd1 0).fun_mul (hd2 1)).fun_sub ((hd1 1).fun_mul (hd2 0))))
  refine h.congr_deriv ?_
  simp only [det3C]
  ring

/-! ### Real-analytic smooth local immersions and node-branch immersions -/

/-- Any transition map between two `SmoothLocalChart` charts on `C.SmoothLocus` is holomorphic. -/
private theorem contDiffOn_smoothChartData_trans {C : NodalPlaneCurve} {x₁ x₂ : C.SmoothLocus}
    (D₁ : SmoothLocalChart C x₁) (D₂ : SmoothLocalChart C x₂) :
    ContDiffOn ℂ ∞ (D₁.toChart.symm ≫ₕ D₂.toChart) (D₁.toChart.symm ≫ₕ D₂.toChart).source := by
  intro z hz
  have hz1 : z ∈ ball D₁.z₀ D₁.r := by simpa using hz.1
  have hval : (D₁.toChart.symm z).1 =
      Projectivization.mk ℂ (permVec D₁.σ z (D₁.h z)) (permVec_ne_zero D₁.σ z (D₁.h z)) := by
    rw [D₁.toChart_symm_apply hz1, D₁.pt_val]
  have hden : permVec D₁.σ z (D₁.h z) (D₂.σ 2) ≠ 0 := by
    have hmem_src : (D₁.toChart.symm z).1 ∈ (permAffineChart D₂.σ).source :=
      D₂.toChart_source_subset hz.2
    rw [permAffineChart_source, hval, Projectivization.mk_mem_affineOpen_iff] at hmem_src
    exact hmem_src
  have hch : ContDiffAt ℂ ∞ D₁.h z := (D₁.h_anal z hz1).contDiffAt.of_le le_top
  have hdiv : ContDiffAt ℂ ∞
      (fun z' ↦ permVec D₁.σ z' (D₁.h z') (D₂.σ 0) / permVec D₁.σ z' (D₁.h z') (D₂.σ 2)) z :=
    (contDiffAt_permVec_apply D₁.σ hch (D₂.σ 0)).div
      (contDiffAt_permVec_apply D₁.σ hch (D₂.σ 2)) hden
  refine hdiv.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds ((D₁.toChart.symm ≫ₕ D₂.toChart).open_source.mem_nhds hz)]
      with z' hz'
    have hz1' : z' ∈ ball D₁.z₀ D₁.r := by simpa using hz'.1
    change D₂.toChart (D₁.toChart.symm z') = _
    rw [D₁.toChart_symm_apply hz1', D₂.toChart_apply, D₁.pt_val, permAffineChart_apply_mk]
  · change D₂.toChart (D₁.toChart.symm z) = _
    rw [D₁.toChart_symm_apply hz1, D₂.toChart_apply, D₁.pt_val, permAffineChart_apply_mk]

/-- Existence of a real-analytic `LocalImmersion` at any smooth real point `x`
(`x.1 = embedReal pR`). -/
theorem NodalPlaneCurve.exists_realLocalImmersion_smooth (C : NodalPlaneCurve)
    {x : C.SmoothLocus} {pR : ℙ ℝ (Fin 3 → ℝ)} (hx : x.1 = Projectivization.embedReal pR) :
    ∃ L : C.LocalImmersion (TauCeti.PunctureFilling.incl C.branchMap x),
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, L.γ (conj z) k = conj (L.γ z k) := by
  induction pR using Projectivization.ind with | h vR hvR =>
  have hvC_ne : Complex.ofRealHom ∘ vR ≠ 0 := fun h ↦ hvR (funext fun i ↦ by
    have := congr_fun h i; simpa using this)
  have hx_mk : x.1 = Projectivization.mk ℂ (Complex.ofRealHom ∘ vR) hvC_ne := by
    rw [hx, Projectivization.embedReal_mk]
  have hv0 : eval vR C.F = 0 := by
    have h := (C.mem_complexCurveSet_mk _ hvC_ne).mp (hx_mk ▸ x.2.1)
    rw [NodalPlaneCurve.FC_eq, eval_map_ofReal_comp] at h
    exact Complex.ofReal_eq_zero.mp h
  have hns : ¬ IsSingularPoint C.F vR := fun hs ↦
    x.2.2 (hx ▸ _root_.AlgebraicGeometry.embedReal_mem_projComplexSingularSet_of_isSingularPoint
      C.hF hvR hs)
  have hex_k : ∃ k : Fin 3, vR k ≠ 0 := by
    by_contra h; push Not at h; exact hvR (funext h)
  obtain ⟨k, hk⟩ := hex_k
  have hex_j : ∃ j : Fin 3, j ≠ k ∧ eval vR (pderiv j C.F) ≠ 0 := by
    by_contra hall; push Not at hall
    have hk_der : eval vR (pderiv k C.F) = 0 := by
      have heul := eval_firstPolar_self C.hF vR
      rw [hv0, smul_zero, eval_firstPolar] at heul
      have hsum : ∑ i : Fin 3, vR i * eval vR (pderiv i C.F) = vR k * eval vR (pderiv k C.F) :=
        Finset.sum_eq_single k (fun i _ hik ↦ by rw [hall i hik, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ k) h)
      rw [hsum] at heul
      exact (mul_eq_zero.mp heul).resolve_left hk
    exact hns ⟨hv0, fun i ↦ if hik : i = k then hik ▸ hk_der else hall i hik⟩
  obtain ⟨j, hjk, hj⟩ := hex_j
  have hex_σ : ∃ σ : Equiv.Perm (Fin 3), σ 1 = j ∧ σ 2 = k := by
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by decide, by decide⟩
    · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
    · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
    · exact absurd rfl hjk
    · exact ⟨Equiv.refl _, by decide, by decide⟩
    · exact ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide, by decide⟩
    · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
    · exact absurd rfl hjk
  obtain ⟨σ, hσ1, hσ2⟩ := hex_σ
  have hv2R : vR (σ 2) ≠ 0 := hσ2 ▸ hk
  set z₀R : ℝ := vR (σ 0) / vR (σ 2)
  set w₀R : ℝ := vR (σ 1) / vR (σ 2)
  set z₀ : ℂ := (z₀R : ℂ)
  set w₀ : ℂ := (w₀R : ℂ)
  have hx_perm : x.1 = Projectivization.mk ℂ (permVec σ z₀ w₀) (permVec_ne_zero σ z₀ w₀) := by
    rw [hx_mk]
    have h := permVec_mk_eq (σ := σ) hvC_ne (by simpa using hv2R)
    simpa [z₀, w₀, z₀R, w₀R] using h
  let G : ℂ × ℂ → ℂ := fun p ↦ eval (permVec σ p.1 p.2) C.FC
  have hG_conj : ∀ z w : ℂ, G (conj z, conj w) = conj (G (z, w)) := fun z w ↦ by
    have hconj_v : permVec σ (conj z) (conj w) = fun i ↦ conj (permVec σ z w i) := by
      ext i
      have hi := σ.apply_symm_apply i
      generalize σ.symm i = m at hi
      subst hi
      fin_cases m <;> simp
    simp only [G, NodalPlaneCurve.FC_eq, hconj_v, eval_map_conj]
  have hG0 : G (z₀, w₀) = 0 := (C.mem_complexCurveSet_mk _ _).mp (hx_perm ▸ x.2.1)
  have hd1 : eval (permVec σ z₀ w₀) (pderiv (σ 1) C.FC) ≠ 0 := by
    have hscale : permVec σ z₀ w₀ = ((vR (σ 2))⁻¹ : ℂ) • (Complex.ofRealHom ∘ vR) := by
      ext m
      have hm := σ.apply_symm_apply m
      generalize σ.symm m = r at hm
      subst hm
      fin_cases r <;>
        simp [z₀, w₀, z₀R, w₀R, div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hv2R]
    rw [hscale, isHomogeneous_eval_smul C.hFC.pderiv, NodalPlaneCurve.FC_eq, pderiv_map,
      eval_map_ofReal_comp, hσ1]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hv2R)))
      (Complex.ofReal_ne_zero.mpr hj)
  have hGdiff : Differentiable ℂ G := differentiable_eval_permVec C.FC σ
  have hinv : (fderiv ℂ G (z₀, w₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    refine isInvertible_of_apply_one_ne_zero ?_
    rw [fderiv_comp_inr_apply_one (hGdiff (z₀, w₀)) (hasDerivAt_eval_permVec_snd C.FC σ z₀ w₀)]
    exact hd1
  obtain ⟨ψ, hψ_anal, hψ_val, hψ_eq, hψ_iff⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt
      (Filter.Eventually.of_forall fun p ↦ hGdiff p) hinv
  rw [hG0] at hψ_anal hψ_val hψ_eq hψ_iff
  let h : ℂ → ℂ := fun z ↦ ψ (z, 0)
  have h_ev1 : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ h z ∧ G (z, h z) = 0 ∧
      eval (permVec σ z (h z)) (pderiv (σ 1) C.FC) ≠ 0 := by
    have hcont_in : Continuous (fun z : ℂ ↦ (z, (0 : ℂ))) := continuous_id.prodMk continuous_const
    have hanal_z : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ h z := by
      filter_upwards [hcont_in.continuousAt.eventually hψ_anal] with z hz
      exact AnalyticAt.comp (g := ψ) (f := fun x : ℂ ↦ (x, (0 : ℂ))) hz
        ((analyticAt_id (𝕜 := ℂ) (z := z)).prod (analyticAt_const (v := (0 : ℂ))))
    have hzero_z : ∀ᶠ z in 𝓝 z₀, G (z, h z) = 0 := hcont_in.continuousAt.eventually hψ_eq
    have hcont_h : ContinuousAt h z₀ := (hanal_z.self_of_nhds).continuousAt
    have hder_cont : ContinuousAt (fun z ↦ eval (permVec σ z (h z)) (pderiv (σ 1) C.FC)) z₀ := by
      have h1 : Continuous (fun p : ℂ × ℂ ↦ eval (permVec σ p.1 p.2) (pderiv (σ 1) C.FC)) :=
        (differentiable_eval_permVec (pderiv (σ 1) C.FC) σ).continuous
      exact ContinuousAt.comp
        (g := fun p : ℂ × ℂ ↦ eval (permVec σ p.1 p.2) (pderiv (σ 1) C.FC))
        (f := fun z ↦ (z, h z)) h1.continuousAt (continuousAt_id.prodMk hcont_h)
    filter_upwards [hanal_z, hzero_z, hder_cont.eventually_ne (by simpa [h, hψ_val] using hd1)]
      with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have h_ev2 : ∀ᶠ p in 𝓝 (z₀, w₀), G p = 0 → h p.1 = p.2 := by
    have hcont : Continuous (fun p : ℂ × ℂ ↦ (p, (0 : ℂ))) := continuous_id.prodMk continuous_const
    filter_upwards [hcont.continuousAt.eventually hψ_iff] with p hp hGp
    exact hp.mp hGp
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h_ev2
  obtain ⟨p1, hp1, p2, hp2, hp12⟩ := h_ev2
  obtain ⟨ε, hε, hball_ε⟩ := Metric.eventually_nhds_iff_ball.mp hp2
  have hcont_h : ContinuousAt h z₀ := (h_ev1.self_of_nhds).1.continuousAt
  have hmaps : ∀ᶠ z in 𝓝 z₀, h z ∈ ball w₀ ε := by
    have hmem : ball w₀ ε ∈ 𝓝 (h z₀) := by
      rw [show h z₀ = w₀ from hψ_val]
      exact isOpen_ball.mem_nhds (mem_ball_self hε)
    exact hcont_h.eventually hmem
  obtain ⟨r, hr, hball_r⟩ := Metric.eventually_nhds_iff_ball.mp (h_ev1.and (hp1.and hmaps))
  let D : SmoothLocalChart C x := {
    σ := σ
    z₀ := z₀
    w₀ := w₀
    r := r
    ε := ε
    hr := hr
    hε := hε
    h := h
    hx := hx_perm
    hz₀ := hψ_val
    h_anal := fun z hz ↦ (hball_r z hz).1.1
    h_maps := fun z hz ↦ (hball_r z hz).2.2
    h_zero := fun z hz ↦ (hball_r z hz).1.2.1
    h_smooth := fun z hz ↦ (hball_r z hz).1.2.2
    h_uniq := fun z hz w hw hzw ↦ hp12 (hball_r z hz).2.1 (hball_ε w hw) hzw }
  have hD_max_sm : D.toChart ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞ C.SmoothLocus := by
    rw [IsManifold.mem_maximalAtlas_iff]
    rintro _ ⟨y, rfl⟩
    rw [smoothChart_eq]
    let Dy := mkSmoothLocalChart C y
    have hmem : (Dy.toChart.symm ≫ₕ D.toChart) ∈ contDiffGroupoid ∞ 𝓘(ℂ, ℂ) := by
      simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
        Function.id_comp, range_id, inter_univ, preimage_id_eq, id_eq]
      exact ⟨contDiffOn_smoothChartData_trans Dy D, contDiffOn_smoothChartData_trans D Dy⟩
    exact ⟨by simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using
      (contDiffGroupoid ∞ 𝓘(ℂ, ℂ)).symm hmem, hmem⟩
  have hincl_open : IsOpenEmbedding (TauCeti.PunctureFilling.incl C.branchMap) :=
    TauCeti.PunctureFilling.isOpenEmbedding_incl
      (fun i ↦ (C.isOpenEmbedding_branchMap i).continuous)
  let eLift := D.toChart.lift_openEmbedding hincl_open
  have heLift_max : eLift ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞ C.Normalization := by
    rw [IsManifold.mem_maximalAtlas_iff]
    intro e he
    rw [TauCeti.PunctureFilling.mem_atlas_iff] at he
    have hpair : ∀ (A : OpenPartialHomeomorph C.SmoothLocus ℂ),
        A ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞ C.SmoothLocus →
        (A.symm ≫ₕ D.toChart) ∈ contDiffGroupoid ∞ 𝓘(ℂ, ℂ) := fun A hA ↦
      (contDiffGroupoid ∞ 𝓘(ℂ, ℂ)).compatible_of_mem_maximalAtlas hA hD_max_sm
    rcases he with ⟨y, rfl⟩ | ⟨i, rfl⟩
    · have hcompat := hpair (chartAt ℂ y) (IsManifold.chart_mem_maximalAtlas _)
      have heq : (@chartAt ℂ _ _ _ C.instChartedSpaceNormalization
            (TauCeti.PunctureFilling.incl C.branchMap y)).symm ≫ₕ eLift ≈
          (chartAt ℂ y).symm ≫ₕ D.toChart := by
        refine ⟨?_, fun z hz ↦ ?_⟩
        · ext z
          simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
            TauCeti.PunctureFilling.chartAt_incl_target,
            TauCeti.PunctureFilling.chartAt_incl_symm_apply, eLift,
            OpenPartialHomeomorph.lift_openEmbedding_source, mem_inter_iff, mem_preimage,
            hincl_open.injective.mem_set_image]
        · simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
            TauCeti.PunctureFilling.chartAt_incl_symm_apply, eLift,
            OpenPartialHomeomorph.lift_openEmbedding_apply]
      have h1 := (contDiffGroupoid ∞ 𝓘(ℂ, ℂ)).mem_of_eqOnSource hcompat heq
      exact ⟨by simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using
        (contDiffGroupoid ∞ 𝓘(ℂ, ℂ)).symm h1, h1⟩
    · let A := TauCeti.PunctureFilling.puncturedDiscChart (C.isOpenEmbedding_branchMap i)
      have hcompat := hpair A (puncturedDiscChart_mem_maximalAtlas C i)
      have hsrc_eq : ((@chartAt ℂ _ _ _ C.instChartedSpaceNormalization
            (TauCeti.PunctureFilling.center C.branchMap i)).symm ≫ₕ eLift).source =
          (A.symm ≫ₕ D.toChart).source := by
        ext z
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          TauCeti.PunctureFilling.chartAt_center_target, eLift,
          OpenPartialHomeomorph.lift_openEmbedding_source, mem_inter_iff, mem_preimage,
          A, TauCeti.PunctureFilling.puncturedDiscChart_target]
        constructor
        · rintro ⟨hzb, y, hyD, hy_eq⟩
          have hz0 : z ≠ 0 := by
            rintro rfl
            have hs := TauCeti.PunctureFilling.chartAt_center_symm_apply
              C.isOpenEmbedding_branchMap i 0
            have h0val : ((0 : 𝔻) : ℂ) = 0 := rfl
            rw [TauCeti.PunctureFilling.disc_zero, h0val] at hs
            exact TauCeti.PunctureFilling.incl_ne_center y i (hy_eq.trans hs)
          have hz_mem : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨hzb, hz0⟩
          refine ⟨hz_mem, ?_⟩
          have hs := TauCeti.PunctureFilling.chartAt_center_symm_apply
            C.isOpenEmbedding_branchMap i ⟨z, hzb⟩
          have hinc : TauCeti.PunctureFilling.disc C.branchMap i ⟨z, hzb⟩ =
              TauCeti.PunctureFilling.incl C.branchMap (C.branchMap i ⟨z, hz_mem⟩) :=
            TauCeti.PunctureFilling.disc_inclusion i ⟨z, hz_mem⟩
          have hy_branch : y = C.branchMap i ⟨z, hz_mem⟩ :=
            TauCeti.PunctureFilling.incl_injective (hy_eq.trans (hs.trans hinc))
          rw [TauCeti.PunctureFilling.puncturedDiscChart_symm_apply (C.isOpenEmbedding_branchMap i)
            ⟨z, hz_mem⟩, ← hy_branch]
          exact hyD
        · rintro ⟨hz_mem, hyD⟩
          refine ⟨hz_mem.1, C.branchMap i ⟨z, hz_mem⟩, ?_, ?_⟩
          · simpa [TauCeti.PunctureFilling.puncturedDiscChart_symm_apply
              (C.isOpenEmbedding_branchMap i) ⟨z, hz_mem⟩] using hyD
          · have hs := TauCeti.PunctureFilling.chartAt_center_symm_apply
              C.isOpenEmbedding_branchMap i ⟨z, hz_mem.1⟩
            have hinc : TauCeti.PunctureFilling.disc C.branchMap i ⟨z, hz_mem.1⟩ =
                TauCeti.PunctureFilling.incl C.branchMap (C.branchMap i ⟨z, hz_mem⟩) :=
              TauCeti.PunctureFilling.disc_inclusion i ⟨z, hz_mem⟩
            exact (hs.trans hinc).symm
      have heq : (@chartAt ℂ _ _ _ C.instChartedSpaceNormalization
            (TauCeti.PunctureFilling.center C.branchMap i)).symm ≫ₕ eLift ≈
          A.symm ≫ₕ D.toChart := by
        refine ⟨hsrc_eq, fun z hz ↦ ?_⟩
        have hz_mem : z ∈ ball (0 : ℂ) 1 \ {0} := by
          have hz' : z ∈ (A.symm ≫ₕ D.toChart).source := hsrc_eq ▸ hz
          simpa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, A,
            TauCeti.PunctureFilling.puncturedDiscChart_target] using hz'.1
        have hs := TauCeti.PunctureFilling.chartAt_center_symm_apply
          C.isOpenEmbedding_branchMap i ⟨z, hz_mem.1⟩
        have hinc : TauCeti.PunctureFilling.disc C.branchMap i ⟨z, hz_mem.1⟩ =
            TauCeti.PunctureFilling.incl C.branchMap (C.branchMap i ⟨z, hz_mem⟩) :=
          TauCeti.PunctureFilling.disc_inclusion i ⟨z, hz_mem⟩
        simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
        change eLift ((@chartAt ℂ _ _ _ C.instChartedSpaceNormalization _).symm z) = _
        rw [hs, hinc]
        have hsymmA := TauCeti.PunctureFilling.puncturedDiscChart_symm_apply
          (C.isOpenEmbedding_branchMap i) ⟨z, hz_mem⟩
        dsimp only [eLift]
        rw [OpenPartialHomeomorph.lift_openEmbedding_apply, hsymmA]
      have h1 := (contDiffGroupoid ∞ 𝓘(ℂ, ℂ)).mem_of_eqOnSource hcompat heq
      exact ⟨by simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using
        (contDiffGroupoid ∞ 𝓘(ℂ, ℂ)).symm h1, h1⟩
  let φ := holChartTranslate ⟨eLift, heLift_max⟩ z₀
  let γ : ℂ → Fin 3 → ℂ := fun z ↦ permVec σ (z₀ + z) (h (z₀ + z))
  have hconj_h : ∀ z ∈ ball z₀ r, h (conj z) = conj (h z) := fun z hz ↦ by
    have hcz : conj z ∈ ball z₀ r := by
      rw [mem_ball, dist_eq_norm, show conj z - z₀ = conj (z - z₀) by simp [z₀], Complex.norm_conj]
      simpa [mem_ball, dist_eq_norm] using hz
    have hcw : conj (h z) ∈ ball w₀ ε := by
      rw [mem_ball, dist_eq_norm, show conj (h z) - w₀ = conj (h z - w₀) by simp [w₀],
        Complex.norm_conj]
      simpa [mem_ball, dist_eq_norm] using D.h_maps z hz
    have hGcz : G (conj z, conj (h z)) = 0 := by
      rw [hG_conj, (hball_r z hz).1.2.1, map_zero]
    exact D.h_uniq (conj z) hcz (conj (h z)) hcw hGcz
  have hsrc : TauCeti.PunctureFilling.incl C.branchMap x ∈ φ.1.source := by
    have hxD : x ∈ D.toChart.source := by
      have hz0_t : D.z₀ ∈ D.toChart.target := by rw [D.toChart_target]; exact mem_ball_self hr
      have hpt : D.toChart.symm D.z₀ = x := Subtype.ext (by
        rw [D.toChart_symm_apply (mem_ball_self hr), D.pt_val, D.hz₀, hx_perm])
      have hm : D.toChart.symm D.z₀ ∈ D.toChart.source := D.toChart.map_target hz0_t
      generalize D.toChart.source = S at hm ⊢
      exact hpt ▸ hm
    dsimp only [φ, eLift]
    rw [holChartTranslate_val, OpenPartialHomeomorph.transHomeomorph_source,
      OpenPartialHomeomorph.lift_openEmbedding_source]
    exact mem_image_of_mem _ hxD
  have hφx : φ.1 (TauCeti.PunctureFilling.incl C.branchMap x) = 0 := by
    have hch : D.toChart x = z₀ := by
      rw [D.toChart_apply, hx_perm, permAffineChart_apply_mk, permVec_apply_zero,
        permVec_apply_two, div_one]
    dsimp only [φ, eLift]
    rw [holChartTranslate_val, OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
      Homeomorph.subRight_apply, OpenPartialHomeomorph.lift_openEmbedding_apply, hch, sub_self]
  have hγ_anal : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ γ z k) 0 := fun k ↦ by
    have hlin : AnalyticAt ℂ (fun z : ℂ ↦ z₀ + z) 0 := analyticAt_const.add analyticAt_id
    have hh : AnalyticAt ℂ (fun z ↦ h (z₀ + z)) 0 := by
      have h1 : AnalyticAt ℂ h (z₀ + (0 : ℂ)) := by
        rw [add_zero]; exact D.h_anal z₀ (mem_ball_self hr)
      exact AnalyticAt.comp (g := h) (f := fun z : ℂ ↦ z₀ + z) h1 hlin
    have hk := σ.apply_symm_apply k
    generalize σ.symm k = m at hk
    subst hk
    fin_cases m
    · exact hlin.congr (Filter.Eventually.of_forall fun z ↦ by simp [γ])
    · exact hh.congr (Filter.Eventually.of_forall fun z ↦ by simp [γ])
    · exact (analyticAt_const (v := (1 : ℂ))).congr
        (Filter.Eventually.of_forall fun z ↦ by simp [γ])
  have hγ0_ne : γ 0 ≠ 0 := permVec_ne_zero σ _ _
  have hγ0_eq : Projectivization.mk ℂ (γ 0) hγ0_ne =
      C.resolve (TauCeti.PunctureFilling.incl C.branchMap x) := by
    rw [NodalPlaneCurve.resolve_incl, hx_perm]
    simp [γ, h, hψ_val]
  have hγ_ev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ φ.1.target ∧ ∃ hne : γ z ≠ 0,
      C.resolve (φ.1.symm z) = Projectivization.mk ℂ (γ z) hne := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    have hzd : z + z₀ ∈ ball z₀ r := by simpa [mem_ball, dist_eq_norm] using hz
    refine ⟨?_, permVec_ne_zero σ _ _, ?_⟩
    · simp only [φ, holChartTranslate_val, eLift, OpenPartialHomeomorph.transHomeomorph_target,
        OpenPartialHomeomorph.lift_openEmbedding_target, mem_preimage,
        Homeomorph.subRight_symm_apply, D.toChart_target]
      exact hzd
    · dsimp only [φ, eLift]
      rw [holChartTranslate_val, OpenPartialHomeomorph.transHomeomorph_symm_apply,
        Function.comp_apply, Homeomorph.subRight_symm_apply,
        OpenPartialHomeomorph.lift_openEmbedding_symm, Function.comp_apply,
        NodalPlaneCurve.resolve_incl, D.toChart_symm_apply hzd, D.pt_val]
      simp [D, γ, add_comm]
  have hγ_li : LinearIndependent ℂ ![γ 0, deriv γ 0] := by
    have hdiff : ∀ k : Fin 3, DifferentiableAt ℂ (fun w ↦ γ w k) 0 :=
      fun k ↦ (hγ_anal k).differentiableAt
    have hd0 : deriv γ 0 (σ 0) = 1 := by
      rw [deriv_pi_apply hdiff]
      have : (fun w ↦ γ w (σ 0)) = fun w ↦ z₀ + w := by ext w; simp [γ]
      rw [this]
      exact ((hasDerivAt_id (0 : ℂ)).const_add z₀).deriv
    have hd2 : deriv γ 0 (σ 2) = 0 := by
      rw [deriv_pi_apply hdiff]
      have : (fun w ↦ γ w (σ 2)) = fun _ ↦ (1 : ℂ) := by ext w; simp [γ]
      rw [this, deriv_const]
    refine Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_
    have h2 := congr_fun hc (σ 2)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, γ, permVec_apply_two, hd2, mul_one, mul_zero,
      add_zero] at h2
    have h0 := congr_fun hc (σ 0)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h2, zero_mul, zero_add, hd0, mul_one] at h0
    fin_cases m
    · exact h2
    · exact h0
  refine ⟨⟨φ, hsrc, hφx, γ, hγ_anal, hγ0_ne, hγ0_eq, hγ_ev, hγ_li⟩, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz k
  have hzd : z₀ + z ∈ ball z₀ r := by simpa [mem_ball, dist_eq_norm] using hz
  have hk := σ.apply_symm_apply k
  generalize σ.symm k = m at hk
  subst hk
  match m with
  | 0 => simp [γ, z₀]
  | 1 =>
    simp only [γ, permVec_apply_one]
    have hcz : z₀ + conj z = conj (z₀ + z) := by simp [z₀]
    rw [hcz, hconj_h (z₀ + z) hzd]
  | 2 => simp [γ]

/-- Node-branch local immersion together with its tangent/reality structure. -/
theorem NodalPlaneCurve.exists_nodeBranchImmersion (C : NodalPlaneCurve) (i : C.BranchIdx) :
    ∃ L : C.LocalImmersion (TauCeti.PunctureFilling.center C.branchMap i),
      hessianQuad C.FC (L.γ 0) (deriv L.γ 0) = 0 ∧
      (∀ pR : ℙ ℝ (Fin 3 → ℝ), i.1.1 = Projectivization.embedReal pR →
        (pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F →
          LinearIndependent ℂ ![L.γ 0, deriv L.γ 0,
            Projectivization.complexCoordConj (deriv L.γ 0)]) ∧
        (pR ∉ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F →
          ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, L.γ (conj z) k = conj (L.γ z k))) := by
  let D := nodeData C i.1
  let φ : HolChart C.Normalization :=
    ⟨@chartAt ℂ _ _ _ C.instChartedSpaceNormalization
        (TauCeti.PunctureFilling.center C.branchMap i),
      IsManifold.chart_mem_maximalAtlas _⟩
  let X : ℂ → ℂ := fun z ↦
    D.x₀ + ((D.a : ℂ) * ((D.ρ : ℂ) * z) +
      (D.b : ℂ) * (((D.ρ : ℂ) * z) * D.g i.2 ((D.ρ : ℂ) * z)))
  let Y : ℂ → ℂ := fun z ↦
    D.y₀ + ((D.c : ℂ) * ((D.ρ : ℂ) * z) +
      (D.d' : ℂ) * (((D.ρ : ℂ) * z) * D.g i.2 ((D.ρ : ℂ) * z)))
  let γ : ℂ → Fin 3 → ℂ := fun z ↦ permVec D.σ (X z) (Y z)
  have hsrc : TauCeti.PunctureFilling.center C.branchMap i ∈ φ.1.source := mem_chart_source ℂ _
  have hφ0 : φ.1 (TauCeti.PunctureFilling.center C.branchMap i) = 0 :=
    TauCeti.PunctureFilling.chartAt_center_apply_center C.isOpenEmbedding_branchMap i
  have hg_an : AnalyticAt ℂ (fun z ↦ D.g i.2 ((D.ρ : ℂ) * z)) 0 := by
    have h1 : AnalyticAt ℂ (D.g i.2) ((D.ρ : ℂ) * (0 : ℂ)) := by
      rw [mul_zero]; exact D.hg_anal i.2 0 (mem_ball_self D.hρ)
    exact AnalyticAt.comp (g := D.g i.2) (f := fun z : ℂ ↦ (D.ρ : ℂ) * z) h1
      (analyticAt_const.mul analyticAt_id)
  have hX_an : AnalyticAt ℂ X 0 :=
    analyticAt_const.add ((analyticAt_const.mul (analyticAt_const.mul analyticAt_id)).add
      (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).mul hg_an)))
  have hY_an : AnalyticAt ℂ Y 0 :=
    analyticAt_const.add ((analyticAt_const.mul (analyticAt_const.mul analyticAt_id)).add
      (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).mul hg_an)))
  have hγ_anal : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ γ z k) 0 := fun k ↦ by
    have hk := D.σ.apply_symm_apply k
    generalize D.σ.symm k = m at hk
    subst hk
    fin_cases m
    · simpa [γ] using hX_an
    · simpa [γ] using hY_an
    · simpa [γ] using analyticAt_const
  have hγ0_ne : γ 0 ≠ 0 := permVec_ne_zero D.σ _ _
  have hγ0_eq : Projectivization.mk ℂ (γ 0) hγ0_ne =
      C.resolve (TauCeti.PunctureFilling.center C.branchMap i) := by
    simp [γ, X, Y, D.hq]
  have hγ_ev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ φ.1.target ∧ ∃ hne : γ z ≠ 0,
      C.resolve (φ.1.symm z) = Projectivization.mk ℂ (γ z) hne := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    refine ⟨by simpa [φ, TauCeti.PunctureFilling.chartAt_center_target] using hz,
      permVec_ne_zero D.σ _ _, ?_⟩
    have hsymm := TauCeti.PunctureFilling.chartAt_center_symm_apply
      C.isOpenEmbedding_branchMap i ⟨z, hz⟩
    change C.resolve ((@chartAt ℂ _ _ _ C.instChartedSpaceNormalization _).symm z) = _
    rw [hsymm]
    by_cases hz0 : z = 0
    · subst hz0
      have h0 : (⟨0, hz⟩ : 𝔻) = 0 := Subtype.ext rfl
      rw [h0, TauCeti.PunctureFilling.disc_zero, NodalPlaneCurve.resolve_center]
      exact (C.resolve_center i ▸ hγ0_eq).symm
    · have hmem : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨hz, hz0⟩
      have hinc : TauCeti.PunctureFilling.disc C.branchMap i ⟨z, hz⟩ =
          TauCeti.PunctureFilling.incl C.branchMap (C.branchMap i ⟨z, hmem⟩) :=
        TauCeti.PunctureFilling.disc_inclusion i ⟨z, hmem⟩
      rw [hinc, NodalPlaneCurve.resolve_incl, branchMap_val_eq, NodeBlowupChart.projPt_eq]
  have hdiff : ∀ k : Fin 3, DifferentiableAt ℂ (fun w ↦ γ w k) 0 :=
    fun k ↦ (hγ_anal k).differentiableAt
  have hprod_d : HasDerivAt (fun w : ℂ ↦ ((D.ρ : ℂ) * w) * D.g i.2 ((D.ρ : ℂ) * w))
      ((D.ρ : ℂ) * D.slope i.2) 0 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (D.ρ : ℂ) * w) (D.ρ : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (D.ρ : ℂ)
    have hmul := h1.fun_mul hg_an.differentiableAt.hasDerivAt
    simpa [D.hg0 i.2] using hmul
  have hdX : deriv X 0 = (D.ρ : ℂ) * ((D.a : ℂ) + (D.b : ℂ) * D.slope i.2) := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (D.a : ℂ) * ((D.ρ : ℂ) * w)) ((D.a : ℂ) * (D.ρ : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (D.ρ : ℂ)).const_mul (D.a : ℂ)
    rw [((h1.fun_add (hprod_d.const_mul (D.b : ℂ))).const_add D.x₀).deriv]; ring
  have hdY : deriv Y 0 = (D.ρ : ℂ) * ((D.c : ℂ) + (D.d' : ℂ) * D.slope i.2) := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (D.c : ℂ) * ((D.ρ : ℂ) * w)) ((D.c : ℂ) * (D.ρ : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (D.ρ : ℂ)).const_mul (D.c : ℂ)
    rw [((h1.fun_add (hprod_d.const_mul (D.d' : ℂ))).const_add D.y₀).deriv]; ring
  have hdγ_eq : deriv γ 0 =
      (D.ρ : ℂ) • (![(D.a : ℂ) + (D.b : ℂ) * D.slope i.2,
                    (D.c : ℂ) + (D.d' : ℂ) * D.slope i.2, 0] ∘ D.σ.symm) := by
    ext k
    rw [deriv_pi_apply hdiff]
    have hk := D.σ.apply_symm_apply k
    generalize D.σ.symm k = m at hk
    subst hk
    fin_cases m
    · have : deriv (fun w ↦ γ w (D.σ 0)) 0 = deriv X 0 := by congr 1; ext w; simp [γ]
      simpa [hdX] using this
    · have : deriv (fun w ↦ γ w (D.σ 1)) 0 = deriv Y 0 := by congr 1; ext w; simp [γ]
      simpa [hdY] using this
    · have : deriv (fun w ↦ γ w (D.σ 2)) 0 = 0 := by
        have h1 : (fun w ↦ γ w (D.σ 2)) = fun _ ↦ (1 : ℂ) := by ext w; simp [γ]
        rw [h1, deriv_const]
      simpa using this
  have hγ_li : LinearIndependent ℂ ![γ 0, deriv γ 0] := by
    have hXY_ne : (D.a : ℂ) + (D.b : ℂ) * D.slope i.2 ≠ 0 ∨
        (D.c : ℂ) + (D.d' : ℂ) * D.slope i.2 ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hdet : ((D.a * D.d' - D.b * D.c : ℝ) : ℂ) = 0 := by
        push_cast
        linear_combination (D.d' : ℂ) * hboth.1 - (D.b : ℂ) * hboth.2
      exact D.hdetM (Complex.ofReal_eq_zero.mp hdet)
    have hρ_ne : (D.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.hρ.ne'
    refine Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_
    have h2 := congr_fun hc (D.σ 2)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, γ, permVec_apply_two, hdγ_eq,
      Function.comp_apply, Equiv.symm_apply_apply, mul_one, mul_zero, add_zero] at h2
    have hc1 : c 1 = 0 := by
      rcases hXY_ne with hx | hy
      · have h0 := congr_fun hc (D.σ 0)
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h2, zero_mul, zero_add, hdγ_eq,
          Function.comp_apply, Equiv.symm_apply_apply] at h0
        exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero hρ_ne hx)
      · have h1 := congr_fun hc (D.σ 1)
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h2, zero_mul, zero_add, hdγ_eq,
          Function.comp_apply, Equiv.symm_apply_apply] at h1
        exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hρ_ne hy)
    fin_cases m
    · exact h2
    · exact hc1
  have hhess : hessianQuad C.FC (γ 0) (deriv γ 0) = 0 := by
    have hγ0_val : γ 0 = permVec D.σ D.x₀ D.y₀ := by simp [γ, X, Y]
    rw [hγ0_val, hdγ_eq, hessianQuad_smul_right]
    have hq := D.hquad_eq 1 (D.slope i.2)
    have hdir : (![(D.a : ℂ) + (D.b : ℂ) * D.slope i.2,
                  (D.c : ℂ) + (D.d' : ℂ) * D.slope i.2, 0] ∘ D.σ.symm) =
        (![(D.a : ℂ) * 1 + (D.b : ℂ) * D.slope i.2,
           (D.c : ℂ) * 1 + (D.d' : ℂ) * D.slope i.2, 0] ∘ D.σ.symm) := by ext k; simp
    rw [hdir, hq]
    have hval : D.hA₂ * 1 ^ 2 + 2 * D.hB₂ * 1 * D.slope i.2 + D.hC₂ * D.slope i.2 ^ 2 = 0 := by
      have := D.hquad (D.slope i.2)
      cases hi : i.2 <;> simp [hi] at this ⊢ <;> linear_combination this
    rw [hval, mul_zero]
  refine ⟨⟨φ, hsrc, hφ0, γ, hγ_anal, hγ0_ne, hγ0_eq, hγ_ev, hγ_li⟩, hhess, ?_⟩
  intro pR hpR
  have hreal_mem : i.1.1 ∈ range (Projectivization.embedReal (σ := Fin 3)) := ⟨pR, hpR.symm⟩
  obtain ⟨hx0_im, hy0_im⟩ := D.hreal_coord hreal_mem
  have hv0_real : ∀ k, (permVec D.σ D.x₀ D.y₀ k).im = 0 := fun k ↦ by
    have hk := D.σ.apply_symm_apply k
    generalize D.σ.symm k = m at hk
    subst hk
    fin_cases m <;> simp [hx0_im, hy0_im]
  let vR : Fin 3 → ℝ := fun k ↦ (permVec D.σ D.x₀ D.y₀ k).re
  have hvR_eq : Complex.ofRealHom ∘ vR = permVec D.σ D.x₀ D.y₀ := by
    ext k; exact Complex.ext (by simp [vR]) (by simp [hv0_real k])
  have hvR_ne : vR ≠ 0 := fun h0 ↦ permVec_ne_zero D.σ D.x₀ D.y₀ (by
    rw [← hvR_eq, h0]; ext k; simp)
  have hpR_eq : pR = Projectivization.mk ℝ vR hvR_ne := by
    apply Projectivization.embedReal_injective
    rw [← hpR, Projectivization.embedReal_mk, D.hq]
    exact Projectivization.mk_eq_mk_iff _ _ _ _ _ |>.mpr ⟨1, by simp [hvR_eq]⟩
  have hhessR_eq : ∀ u w : Fin 3 → ℝ,
      hessianQuad C.FC (Complex.ofRealHom ∘ u) (Complex.ofRealHom ∘ w) =
        ((hessianQuad C.F u w : ℝ) : ℂ) := fun u w ↦ by
    have hcoe : (Complex.ofRealHom : ℝ →+* ℂ) = algebraMap ℝ ℂ := rfl
    rw [hessianQuad_def, hessianBilin_def, hessianQuad_def, hessianBilin_def,
      NodalPlaneCurve.FC_eq, hcoe, ← map_firstPolar, ← map_firstPolar]
    exact eval_map_ofReal_comp (firstPolar w (firstPolar w C.F)) u
  have hreal_coeffs : D.hA₂.im = 0 ∧ D.hB₂.im = 0 ∧ D.hC₂.im = 0 := by
    have hreal_quad : ∀ u w : ℝ, (D.hA₂ * (u : ℂ) ^ 2 + 2 * D.hB₂ * (u : ℂ) * (w : ℂ) +
        D.hC₂ * (w : ℂ) ^ 2).im = 0 := fun u w ↦ by
      have hq := D.hquad_eq (u : ℂ) (w : ℂ)
      let dirR : Fin 3 → ℝ := ![D.a * u + D.b * w, D.c * u + D.d' * w, 0] ∘ D.σ.symm
      have hdirC : (![(D.a : ℂ) * (u : ℂ) + (D.b : ℂ) * (w : ℂ),
                      (D.c : ℂ) * (u : ℂ) + (D.d' : ℂ) * (w : ℂ), 0] ∘ D.σ.symm) =
          Complex.ofRealHom ∘ dirR := by
        ext k
        have hk := D.σ.apply_symm_apply k
        generalize D.σ.symm k = m at hk
        subst hk
        fin_cases m <;> simp [dirR]
      rw [← hq, ← hvR_eq, hdirC, hhessR_eq, Complex.ofReal_im]
    have hA : D.hA₂.im = 0 := by simpa using hreal_quad 1 0
    have hC : D.hC₂.im = 0 := by simpa using hreal_quad 0 1
    have h11 : (D.hA₂ + 2 * D.hB₂ + D.hC₂).im = 0 := by simpa using hreal_quad 1 1
    refine ⟨hA, ?_, hC⟩
    simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      add_zero, hA, hC] at h11
    linarith
  have hreal_iso_iff : pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F ↔
      (D.slope i.2).im ≠ 0 := by
    rw [hpR_eq, _root_.AlgebraicGeometry.mem_isolatedRealNodeSet_mk C.hF vR hvR_ne]
    have hsingR : IsSingularPoint C.F vR := by
      have hsC := (_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF _
        (permVec_ne_zero D.σ D.x₀ D.y₀)).mp (D.hq ▸ i.1.2)
      rw [← hvR_eq] at hsC
      refine ⟨?_, fun j ↦ ?_⟩
      · have h0 := hsC.1
        rw [eval_map_ofReal_comp] at h0
        exact Complex.ofReal_eq_zero.mp h0
      · have hj := hsC.2 j
        rw [pderiv_map, eval_map_ofReal_comp] at hj
        exact Complex.ofReal_eq_zero.mp hj
    constructor
    · intro ⟨_, haniso⟩ hslope_im
      let tR : ℝ := (D.slope i.2).re
      have htR_eq : (tR : ℂ) = D.slope i.2 := Complex.ext rfl (by simp [hslope_im])
      let wR : Fin 3 → ℝ := ![D.a + D.b * tR, D.c + D.d' * tR, 0] ∘ D.σ.symm
      have hwR_eq : Complex.ofRealHom ∘ wR =
          ![(D.a : ℂ) + (D.b : ℂ) * D.slope i.2, (D.c : ℂ) + (D.d' : ℂ) * D.slope i.2, 0] ∘
            D.σ.symm := by
        ext k
        have hk := D.σ.apply_symm_apply k
        generalize D.σ.symm k = m at hk
        subst hk
        fin_cases m <;> simp [wR, htR_eq]
      have hq0 : hessianQuad C.F vR wR = 0 := by
        apply Complex.ofReal_eq_zero.mp
        rw [← hhessR_eq, hvR_eq, hwR_eq]
        have hρ_ne : (D.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.hρ.ne'
        have hγ0_val : γ 0 = permVec D.σ D.x₀ D.y₀ := by simp [γ, X, Y]
        rw [hγ0_val, hdγ_eq, hessianQuad_smul_right] at hhess
        exact (mul_eq_zero.mp hhess).resolve_left (pow_ne_zero 2 hρ_ne)
      obtain ⟨c, hc⟩ := haniso wR hq0
      have hc0 : c = 0 := by
        have h2 := congr_fun hc (D.σ 2)
        have hv2 : vR (D.σ 2) = 1 := by simp [vR]
        simpa [wR, hv2] using h2.symm
      rw [hc0, zero_smul] at hc
      have h0 := congr_fun hc (D.σ 0)
      have h1 := congr_fun hc (D.σ 1)
      simp only [wR, Function.comp_apply, Equiv.symm_apply_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply] at h0 h1
      exact D.hdetM (by linear_combination D.d' * h0 - D.b * h1)
    · intro hslope_im
      refine ⟨hsingR, fun wR hwR ↦ ?_⟩
      let w' : Fin 3 → ℝ := wR - (wR (D.σ 2)) • vR
      have hw'2 : w' (D.σ 2) = 0 := by simp [w', vR]
      have hqw' : hessianQuad C.F vR w' = 0 := by
        have hbil : ∀ a b : Fin 3 → ℝ,
            hessianBilin C.F vR (a - b) (a - b) =
              hessianBilin C.F vR a a - 2 * hessianBilin C.F vR a b + hessianBilin C.F vR b b := by
          intro a b
          simp only [hessianBilin_eq_sum, Pi.sub_apply]
          have hsym : ∑ j : Fin 3, ∑ k : Fin 3, b j * a k * eval vR (pderiv j (pderiv k C.F)) =
              ∑ j : Fin 3, ∑ k : Fin 3, a j * b k * eval vR (pderiv j (pderiv k C.F)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [pderiv_comm]; ring
          have h1 : ∑ j : Fin 3, ∑ k : Fin 3,
                (a j - b j) * (a k - b k) * eval vR (pderiv j (pderiv k C.F)) =
              (∑ j : Fin 3, ∑ k : Fin 3, a j * a k * eval vR (pderiv j (pderiv k C.F))) -
              (∑ j : Fin 3, ∑ k : Fin 3, a j * b k * eval vR (pderiv j (pderiv k C.F))) -
              (∑ j : Fin 3, ∑ k : Fin 3, b j * a k * eval vR (pderiv j (pderiv k C.F))) +
              (∑ j : Fin 3, ∑ k : Fin 3, b j * b k * eval vR (pderiv j (pderiv k C.F))) := by
            simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
            ring
          rw [h1, hsym]; ring
        have hvb : ∀ a : Fin 3 → ℝ, hessianBilin C.F vR a (wR (D.σ 2) • vR) = 0 := fun a ↦ by
          rw [hessianBilin_symm]
          have hsm : hessianBilin C.F vR (wR (D.σ 2) • vR) a =
              wR (D.σ 2) * hessianBilin C.F vR vR a := by
            simp only [hessianBilin_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hsm, hessianBilin_self_left C.hF, hsingR.eval_firstPolar_eq_zero, smul_zero, mul_zero]
        rw [hessianQuad_def, hbil, hvb wR, hvb (wR (D.σ 2) • vR)]
        simpa [hessianQuad_def] using hwR
      let dx : ℝ := w' (D.σ 0)
      let dy : ℝ := w' (D.σ 1)
      let u : ℝ := (D.d' * dx - D.b * dy) / (D.a * D.d' - D.b * D.c)
      let w : ℝ := (-D.c * dx + D.a * dy) / (D.a * D.d' - D.b * D.c)
      have hdx : D.a * u + D.b * w = dx := by
        dsimp only [u, w]
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff D.hdetM]; ring
      have hdy : D.c * u + D.d' * w = dy := by
        dsimp only [u, w]
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff D.hdetM]; ring
      have hw'_eq : Complex.ofRealHom ∘ w' =
          ![(D.a : ℂ) * (u : ℂ) + (D.b : ℂ) * (w : ℂ),
            (D.c : ℂ) * (u : ℂ) + (D.d' : ℂ) * (w : ℂ), 0] ∘ D.σ.symm := by
        ext k
        have hk := D.σ.apply_symm_apply k
        generalize D.σ.symm k = m at hk
        subst hk
        fin_cases m
        · simp [← hdx, dx]
        · simp [← hdy, dy]
        · simp [hw'2]
      have hqC : D.hA₂ * (u : ℂ) ^ 2 + 2 * D.hB₂ * (u : ℂ) * (w : ℂ) + D.hC₂ * (w : ℂ) ^ 2 = 0 := by
        rw [← D.hquad_eq (u : ℂ) (w : ℂ), ← hvR_eq, ← hw'_eq, hhessR_eq, hqw', Complex.ofReal_zero]
      have hu0 : u = 0 := by
        by_contra hu_ne
        have hfac := D.hquad ((w / u : ℝ) : ℂ)
        have h0' : D.hA₂ + 2 * D.hB₂ * ((w / u : ℝ) : ℂ) +
            D.hC₂ * ((w / u : ℝ) : ℂ) ^ 2 = 0 := by
          have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_ne
          have : (u : ℂ) ^ 2 * (D.hA₂ + 2 * D.hB₂ * ((w : ℂ) / (u : ℂ)) +
              D.hC₂ * ((w : ℂ) / (u : ℂ)) ^ 2) = 0 := by
            calc (u : ℂ) ^ 2 * (D.hA₂ + 2 * D.hB₂ * ((w : ℂ) / (u : ℂ)) +
                  D.hC₂ * ((w : ℂ) / (u : ℂ)) ^ 2)
                = D.hA₂ * (u : ℂ) ^ 2 + 2 * D.hB₂ * (u : ℂ) * (w : ℂ) + D.hC₂ * (w : ℂ) ^ 2 := by
                  field_simp [huC]
              _ = 0 := hqC
          simpa using (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 huC)
        rw [h0'] at hfac
        have hroot := mul_eq_zero.mp hfac.symm
        have hsum_im : (D.slope false + D.slope true).im = 0 := by
          have h1 := D.hquad 1
          have hm1 := D.hquad (-1)
          have hsub : 4 * D.hB₂ = -2 * D.hC₂ * (D.slope false + D.slope true) := by
            linear_combination h1 - hm1
          have hsum_eq : D.slope false + D.slope true = -2 * D.hB₂ / D.hC₂ := by
            rw [eq_div_iff D.hC₂_ne]
            have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
            apply mul_left_cancel₀ h2
            linear_combination hsub
          rw [hsum_eq, ← Complex.conj_eq_iff_im, map_div₀, map_mul, map_neg, map_ofNat,
            Complex.conj_eq_iff_im.mpr hreal_coeffs.2.1,
            Complex.conj_eq_iff_im.mpr hreal_coeffs.2.2]
        rcases hroot with hf | ht
        · have hf' := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left D.hC₂_ne)
          have hfim : (D.slope false).im = 0 := by rw [← hf']; exact Complex.ofReal_im _
          have htim : (D.slope true).im = 0 := by
            have := hsum_im; rw [Complex.add_im, hfim, zero_add] at this; exact this
          cases hi : i.2 <;> rw [hi] at hslope_im
          · exact hslope_im hfim
          · exact hslope_im htim
        · have ht' := sub_eq_zero.mp ht
          have htim : (D.slope true).im = 0 := by rw [← ht']; exact Complex.ofReal_im _
          have hfim : (D.slope false).im = 0 := by
            have := hsum_im; rw [Complex.add_im, htim, add_zero] at this; exact this
          cases hi : i.2 <;> rw [hi] at hslope_im
          · exact hslope_im hfim
          · exact hslope_im htim
      have hw0 : w = 0 := by
        rw [hu0] at hqC
        simp only [Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero, zero_mul, zero_add] at hqC
        exact Complex.ofReal_eq_zero.mp
          (sq_eq_zero_iff.mp ((mul_eq_zero.mp hqC).resolve_left D.hC₂_ne))
      refine ⟨wR (D.σ 2), funext fun k ↦ ?_⟩
      have hk := D.σ.apply_symm_apply k
      generalize D.σ.symm k = m at hk
      subst hk
      fin_cases m
      · have : w' (D.σ 0) = 0 := by change dx = 0; rw [← hdx, hu0, hw0]; ring
        exact sub_eq_zero.mp this
      · have : w' (D.σ 1) = 0 := by change dy = 0; rw [← hdy, hu0, hw0]; ring
        exact sub_eq_zero.mp this
      · exact sub_eq_zero.mp hw'2
  constructor
  · intro hiso
    have hslope_im : (D.slope i.2).im ≠ 0 := hreal_iso_iff.mp hiso
    have hγ0_val : γ 0 = permVec D.σ D.x₀ D.y₀ := by simp [γ, X, Y]
    refine Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_
    have h2 := congr_fun hc (D.σ 2)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hγ0_val, permVec_apply_two, hdγ_eq,
      Projectivization.complexCoordConj_apply, Function.comp_apply, Equiv.symm_apply_apply,
      mul_one, mul_zero, add_zero, map_zero] at h2
    have h0 := congr_fun hc (D.σ 0)
    have h1 := congr_fun hc (D.σ 1)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h2, zero_mul, zero_add, hdγ_eq,
      Projectivization.complexCoordConj_apply, Function.comp_apply, Equiv.symm_apply_apply,
      map_mul, Complex.conj_ofReal, map_add] at h0 h1
    have hρ_ne : (D.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.hρ.ne'
    have h0' : c 1 * ((D.a : ℂ) + (D.b : ℂ) * D.slope i.2) +
        c 2 * ((D.a : ℂ) + (D.b : ℂ) * conj (D.slope i.2)) = 0 :=
      (mul_eq_zero.mp (by linear_combination h0)).resolve_left hρ_ne
    have h1' : c 1 * ((D.c : ℂ) + (D.d' : ℂ) * D.slope i.2) +
        c 2 * ((D.c : ℂ) + (D.d' : ℂ) * conj (D.slope i.2)) = 0 :=
      (mul_eq_zero.mp (by linear_combination h1)).resolve_left hρ_ne
    have hdetM_C : ((D.a * D.d' - D.b * D.c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.hdetM
    have hs1 : c 1 + c 2 = 0 := by
      have : ((D.a * D.d' - D.b * D.c : ℝ) : ℂ) * (c 1 + c 2) = 0 := by
        push_cast; linear_combination (D.d' : ℂ) * h0' - (D.b : ℂ) * h1'
      exact (mul_eq_zero.mp this).resolve_left hdetM_C
    have hs2 : c 1 * D.slope i.2 + c 2 * conj (D.slope i.2) = 0 := by
      have : ((D.a * D.d' - D.b * D.c : ℝ) : ℂ) * (c 1 * D.slope i.2 + c 2 * conj (D.slope i.2)) =
          0 := by
        push_cast; linear_combination -(D.c : ℂ) * h0' + (D.a : ℂ) * h1'
      exact (mul_eq_zero.mp this).resolve_left hdetM_C
    have hdiff_ne : D.slope i.2 - conj (D.slope i.2) ≠ 0 := fun h ↦
      hslope_im (Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h).symm)
    have hc1 : c 1 = 0 := by
      have : c 1 * (D.slope i.2 - conj (D.slope i.2)) = 0 := by
        linear_combination hs2 - conj (D.slope i.2) * hs1
      exact (mul_eq_zero.mp this).resolve_right hdiff_ne
    have hc2 : c 2 = 0 := by linear_combination hs1 - hc1
    fin_cases m
    · exact h2
    · exact hc1
    · exact hc2
  · intro hniso
    have hslope_im : (D.slope i.2).im = 0 := not_not.mp (mt hreal_iso_iff.mpr hniso)
    have hconj_g : ∀ u ∈ ball (0 : ℂ) D.ρ, D.g i.2 (conj u) = conj (D.g i.2 u) := fun u hu ↦ by
      by_cases hu0 : u = 0
      · subst hu0
        simp only [map_zero, D.hg0 i.2]
        exact (Complex.conj_eq_iff_im.mpr hslope_im).symm
      · have hcu : conj u ∈ ball (0 : ℂ) D.ρ := by
          simpa [mem_ball, dist_zero_right, Complex.norm_conj] using hu
        have hcw : conj (u * D.g i.2 u) ∈ ball (0 : ℂ) D.δ := by
          simpa [mem_ball, dist_zero_right, Complex.norm_conj] using (D.hg_maps i.2 u hu).2
        have hF0 : eval (permVec D.σ
            (D.x₀ + ((D.a : ℂ) * conj u + (D.b : ℂ) * conj (u * D.g i.2 u)))
            (D.y₀ + ((D.c : ℂ) * conj u + (D.d' : ℂ) * conj (u * D.g i.2 u)))) C.FC = 0 := by
          have hv_conj : permVec D.σ
              (D.x₀ + ((D.a : ℂ) * conj u + (D.b : ℂ) * conj (u * D.g i.2 u)))
              (D.y₀ + ((D.c : ℂ) * conj u + (D.d' : ℂ) * conj (u * D.g i.2 u))) =
              fun k ↦ conj (permVec D.σ
                (D.x₀ + ((D.a : ℂ) * u + (D.b : ℂ) * (u * D.g i.2 u)))
                (D.y₀ + ((D.c : ℂ) * u + (D.d' : ℂ) * (u * D.g i.2 u))) k) := by
            ext k
            have hk := D.σ.apply_symm_apply k
            generalize D.σ.symm k = m at hk
            subst hk
            fin_cases m
            · simp [Complex.conj_eq_iff_im.mpr hx0_im]
            · simp [Complex.conj_eq_iff_im.mpr hy0_im]
            · simp
          rw [hv_conj, NodalPlaneCurve.FC_eq, eval_map_conj, ← NodalPlaneCurve.FC_eq,
            D.hg_zero i.2 u hu, map_zero]
        have hcu_ne : conj u ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hu0
        obtain ⟨_, sb, hsb_ball, hcw_eq⟩ :=
          D.hexhaust (conj u) hcu (conj (u * D.g i.2 u)) hcw (Or.inl hcu_ne) hF0
        have hratio_eq : conj (u * D.g i.2 u) / conj u = conj (D.g i.2 u) := by
          rw [map_mul, mul_div_cancel_left₀ _ hcu_ne]
        have hratio_ball : conj (D.g i.2 u) ∈ ball (D.slope i.2) D.ε := by
          rw [mem_ball, dist_eq_norm,
            show conj (D.g i.2 u) - D.slope i.2 = conj (D.g i.2 u - D.slope i.2) by
              simp [Complex.conj_eq_iff_im.mpr hslope_im], Complex.norm_conj]
          simpa [mem_ball, dist_eq_norm] using (D.hg_maps i.2 u hu).1
        have hsb_eq : sb = i.2 := by
          rw [hratio_eq] at hsb_ball
          by_contra hne
          cases hsbi : i.2 <;> cases hsb' : sb
          · exact hne (hsb'.trans hsbi.symm)
          · rw [hsbi] at hratio_ball hsb_ball; rw [hsb'] at hsb_ball
            exact Set.disjoint_left.mp D.hball_disj hratio_ball hsb_ball
          · rw [hsbi] at hratio_ball hsb_ball; rw [hsb'] at hsb_ball
            exact Set.disjoint_left.mp D.hball_disj hsb_ball hratio_ball
          · exact hne (hsb'.trans hsbi.symm)
        subst hsb_eq
        rw [map_mul] at hcw_eq
        exact (mul_left_cancel₀ hcu_ne hcw_eq).symm
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz k
    have hu_ball : (D.ρ : ℂ) * z ∈ ball (0 : ℂ) D.ρ := by
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg D.hρ.le]
      have : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
      nlinarith [D.hρ]
    have hcu : (D.ρ : ℂ) * conj z = conj ((D.ρ : ℂ) * z) := by simp
    have hk := D.σ.apply_symm_apply k
    generalize D.σ.symm k = m at hk
    subst hk
    fin_cases m
    · simp only [γ, X, hcu, hconj_g _ hu_ball]
      simp [Complex.conj_eq_iff_im.mpr hx0_im]
    · simp only [γ, Y, hcu, hconj_g _ hu_ball]
      simp [Complex.conj_eq_iff_im.mpr hy0_im]
    · simp [γ]

end PaperLib.AlgebraicGeometry.Real.KleinSchuh
