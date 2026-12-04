/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.StretchedLiebRobinson
public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.SuperadiabaticRecursion
public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.SwitchingPoly
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction

import PaperLib.Analysis.CStarAlgebra.QuantumSpin.QuasiLocalDecomposition
import PaperLib.Analysis.CStarAlgebra.QuantumSpin.SltAlgebra
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stretched-Exponential SLT Norm Bounds for Superadiabatic Polynomials

Weighted $\ell^1$-type stretched-exponential SLT norm on switching polynomials, volume-independent
bounds under formal differentiation, commutators, and the inverse Liouvillian, degree bounds for
`superadiabaticWAll`, and uniform $(1, p_{\mathrm{out}})$-SLT norm bounds for the superadiabatic
table `S_all`, `W_all`, `superadiabaticPhiGen`, and evaluated switching polynomials under standard
Lean axioms.

## Main definitions

* `PaperLib.QuantumSpin.polySltNorm`: weighted $\ell^1$-type `(b, p)`-SLT norm on switching
  polynomials.

## Main results

* `PaperLib.QuantumSpin.polySltNorm_nonneg`, `PaperLib.QuantumSpin.polySltNorm_nil`,
  `PaperLib.QuantumSpin.polySltNorm_cons`, `PaperLib.QuantumSpin.polySltNorm_append`,
  `PaperLib.QuantumSpin.polySltNorm_filter_le`,
  `PaperLib.QuantumSpin.polySltNorm_cleanZeroCoeff_le`,
  `PaperLib.QuantumSpin.polySltNorm_scalePoly`, `PaperLib.QuantumSpin.polySltNorm_shiftEtaPoly`,
  `PaperLib.QuantumSpin.polySltNorm_mono`, `PaperLib.QuantumSpin.polySltNorm_le_of_lt_rpow`:
  basic algebra, monotonicity, and exponent comparison for `polySltNorm`.
* `PaperLib.QuantumSpin.polySltNorm_derivPoly_le`,
  `PaperLib.QuantumSpin.polySltNorm_iCommPhi0Poly_le`,
  `PaperLib.QuantumSpin.polySltNorm_negICommPoly_le`,
  `PaperLib.QuantumSpin.polySltNorm_iterNegICommPoly_le`,
  `PaperLib.QuantumSpin.polySltNorm_invLiouvillianPoly_le`: volume-independent polynomial SLT
  bounds for formal differentiation, commutators, and the inverse Liouvillian.
* `PaperLib.QuantumSpin.epsDeg_le_of_mem_iterNegICommPoly`,
  `PaperLib.QuantumSpin.epsDeg_le_of_mem_superadiabaticWAll`: degree bounds for iterated
  commutators and `superadiabaticWAll`.
* `PaperLib.QuantumSpin.polySltNorm_superadiabaticWTableStep_le`,
  `PaperLib.QuantumSpin.polySltNorm_superadiabaticSTableRow_le`,
  `PaperLib.QuantumSpin.polySltNorm_superadiabaticSPrefix_le`,
  `PaperLib.QuantumSpin.polySltNorm_superadiabaticSAll_le`,
  `PaperLib.QuantumSpin.sltInteractionNorm_superadiabaticPhiGen_le`,
  `PaperLib.QuantumSpin.polySltNorm_superadiabaticWAll_le`,
  `PaperLib.QuantumSpin.sltInteractionNorm_evalInterPoly_deg_le`,
  `PaperLib.QuantumSpin.sltInteractionNorm_evalInterPoly_superadiabaticSAll_le`: uniform SLT
  bounds for the superadiabatic table, generators, remainder polynomial, and evaluations.

## References

* J. Henheik and T. Wessel, *Response Theory for Locally Gapped Systems*,
  J. Stat. Phys. 193 (2026), no. 10, Article 151.
* S. Teufel, *Non-equilibrium almost-stationary states and linear response for gapped quantum
  systems*, Comm. Math. Phys. 373 (2020), 621–653.
* S. Bachmann, W. De Roeck, and M. Fraas, *The Adiabatic Theorem and Linear Response Theory for
  Extended Quantum Systems*, Comm. Math. Phys. 361 (2018), 997–1027.
-/

public section

noncomputable section

open Complex Finset Matrix MeasureTheory NormedSpace SimpleGraph QuantumSpin TauCeti.QuantumSpin
open scoped Matrix Matrix.Norms.L2Operator

namespace PaperLib.QuantumSpin

/-! ### 1. Weighted Polynomial SLT Norm and Structural Bounds -/

section PolySltNormBasic

/-- Weighted `ℓ¹`-type `(b, p)`-SLT norm of a switching polynomial `P`. -/
@[expose] def polySltNorm {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (G : SimpleGraph L) (b p : ℝ) (P : SwitchingPoly L S K) : ℝ :=
  (P.map fun t => |t.coeff| * sltInteractionNorm G b p t.interaction).sum

theorem polySltNorm_nonneg {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (G : SimpleGraph L) (b p : ℝ) (P : SwitchingPoly L S K) :
    0 ≤ polySltNorm G b p P := by
  induction P with
  | nil => simp [polySltNorm]
  | cons t ts ih =>
      simp only [polySltNorm, List.map_cons, List.sum_cons]
      exact add_nonneg (mul_nonneg (abs_nonneg _) (sltInteractionNorm_nonneg G b p _)) ih

@[simp]
theorem polySltNorm_nil {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (G : SimpleGraph L) (b p : ℝ) :
    polySltNorm G b p ([] : SwitchingPoly L S K) = 0 :=
  rfl

@[simp]
theorem polySltNorm_cons {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (G : SimpleGraph L) (b p : ℝ) (t : SwitchingTerm L S K) (ts : SwitchingPoly L S K) :
    polySltNorm G b p (t :: ts) =
      |t.coeff| * sltInteractionNorm G b p t.interaction + polySltNorm G b p ts :=
  rfl

@[simp]
theorem polySltNorm_append {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (G : SimpleGraph L) (b p : ℝ) (P Q : SwitchingPoly L S K) :
    polySltNorm G b p (P ++ Q) = polySltNorm G b p P + polySltNorm G b p Q := by
  simp [polySltNorm]

private lemma polySltNorm_sublist_le {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L) (b p : ℝ) {P Q : SwitchingPoly L S K}
    (h : P.Sublist Q) : polySltNorm G b p P ≤ polySltNorm G b p Q := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
      rw [polySltNorm_cons]
      exact le_add_of_nonneg_of_le
        (mul_nonneg (abs_nonneg _) (sltInteractionNorm_nonneg G b p _)) ih
  | cons_cons a _ ih =>
      rw [polySltNorm_cons, polySltNorm_cons]
      exact add_le_add_right ih _

theorem polySltNorm_filter_le {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L) (b p : ℝ) (P : SwitchingPoly L S K)
    (q : SwitchingTerm L S K → Bool) :
    polySltNorm G b p (P.filter q) ≤ polySltNorm G b p P :=
  polySltNorm_sublist_le G b p List.filter_sublist

theorem polySltNorm_cleanZeroCoeff_le {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L) (b p : ℝ) (P : SwitchingPoly L S K) :
    polySltNorm G b p (cleanZeroCoeff P) ≤ polySltNorm G b p P :=
  polySltNorm_sublist_le G b p (cleanZeroCoeff_sublist P)

theorem polySltNorm_scalePoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (G : SimpleGraph L) (b p c : ℝ) (P : SwitchingPoly L S K) :
    polySltNorm G b p (scalePoly c P) = |c| * polySltNorm G b p P := by
  induction P with
  | nil => rw [scalePoly_nil, polySltNorm_nil, mul_zero]
  | cons t ts ih =>
      rw [scalePoly_cons, polySltNorm_cons, polySltNorm_cons, ih, mul_add, ← mul_assoc, ← abs_mul]

theorem polySltNorm_shiftEtaPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L) (b p : ℝ) (P : SwitchingPoly L S K) :
    polySltNorm G b p (shiftEtaPoly P) = polySltNorm G b p P := by
  induction P with
  | nil => rw [shiftEtaPoly_nil]
  | cons t ts ih =>
      rw [shiftEtaPoly_cons, polySltNorm_cons, polySltNorm_cons, ih]

theorem polySltNorm_mono {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} {b b' p p' : ℝ} (hb' : 0 ≤ b') (hbb' : b' ≤ b) (hp' : 0 < p') (hpp' : p' ≤ p)
    (G : SimpleGraph L) (P : SwitchingPoly L S K) :
    polySltNorm G b' p' P ≤ polySltNorm G b p P := by
  induction P with
  | nil => simp
  | cons t ts ih =>
      rw [polySltNorm_cons, polySltNorm_cons]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (sltInteractionNorm_mono hb' hbb' hp' hpp' G _) (abs_nonneg _))
        ih

theorem polySltNorm_le_of_lt_rpow.{u, v} {p' p b b' : ℝ} (hp'0 : 0 < p') (hp'p : p' < p)
    (hb : 0 < b) (hb' : 0 ≤ b') :
    ∃ M ≥ 1, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
      {K : ℕ} (G : SimpleGraph L) (P : SwitchingPoly L S K),
      polySltNorm G b' p' P ≤ M * polySltNorm G b p P := by
  obtain ⟨M, hM_ge, hM⟩ := sltInteractionNorm_le_of_lt_rpow.{u, v} hp'0 hp'p hb hb'
  refine ⟨M, hM_ge, fun {L S} _ _ _ _ {K} G P => ?_⟩
  induction P with
  | nil => simp
  | cons t ts ih =>
      rw [polySltNorm_cons, polySltNorm_cons, mul_add]
      refine add_le_add ?_ ih
      calc |t.coeff| * sltInteractionNorm G b' p' t.interaction
          ≤ |t.coeff| * (M * sltInteractionNorm G b p t.interaction) :=
            mul_le_mul_of_nonneg_left (hM G t.interaction) (abs_nonneg _)
        _ = M * (|t.coeff| * sltInteractionNorm G b p t.interaction) := by ring

end PolySltNormBasic

/-! ### 2. Polynomial SLT Norm Bounds under Differentiation, Commutators, and Inverse Liouvillian -/

section PolySltOperators

private lemma list_sum_ofFn {m : ℕ} (f : Fin m → ℝ) :
    (List.ofFn f).sum = ∑ j : Fin m, f j := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.sum_cons, ih, Fin.sum_univ_succ]

theorem polySltNorm_derivPoly_le {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K M : ℕ} (G : SimpleGraph L) (b p : ℝ) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, ∑ j : Fin (K + 1), t.derivDeg j ≤ M) :
    polySltNorm G b p (derivPoly P) ≤ (M : ℝ) * polySltNorm G b p P := by
  induction P with
  | nil => rw [derivPoly_nil, polySltNorm_nil, mul_zero]
  | cons t ts ih =>
      have ht := hP t List.mem_cons_self
      have hts := ih fun s hs => hP s (List.mem_cons_of_mem t hs)
      have hsum_cast : (∑ j : Fin K, (t.derivDeg j.castSucc : ℝ)) ≤ (M : ℝ) := by
        have hle : ∑ j : Fin K, t.derivDeg j.castSucc ≤ ∑ l : Fin (K + 1), t.derivDeg l := by
          rw [Fin.sum_univ_castSucc]
          exact Nat.le_add_right _ _
        exact_mod_cast hle.trans ht
      have hofFn : polySltNorm G b p (List.ofFn t.derivTerm) ≤
          (M : ℝ) * (|t.coeff| * sltInteractionNorm G b p t.interaction) := by
        rw [polySltNorm, List.map_ofFn, list_sum_ofFn]
        simp only [Function.comp_apply]
        have hterm : (∑ j : Fin K,
            |(t.derivTerm j).coeff| * sltInteractionNorm G b p (t.derivTerm j).interaction) =
            (∑ j : Fin K, (t.derivDeg j.castSucc : ℝ)) *
              (|t.coeff| * sltInteractionNorm G b p t.interaction) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [SwitchingTerm.derivTerm_coeff, SwitchingTerm.derivTerm_interaction, abs_mul]
          have hcast : |(t.derivDeg j.castSucc : ℝ)| = (t.derivDeg j.castSucc : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg _)
          rw [hcast]
          ring
        rw [hterm]
        exact mul_le_mul_of_nonneg_right hsum_cast
          (mul_nonneg (abs_nonneg _) (sltInteractionNorm_nonneg G b p _))
      rw [derivPoly_cons, polySltNorm_append, polySltNorm_cons, mul_add]
      exact add_le_add hofFn hts

theorem polySltNorm_iCommPhi0Poly_le.{u, v} {D : ℕ} {Cvol b₁ b₂ b_out p_out p_in : ℝ}
    (hCvol : 0 ≤ Cvol) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hbout : 0 < b_out) (hpout0 : 0 < p_out)
    (hpout_in : p_out < p_in) (hpin1 : p_in ≤ 1) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ₀ : Interaction ℂ L S) (P : SwitchingPoly L S K),
      polySltNorm G b_out p_out (iCommPhi0Poly Φ₀ P) ≤
        C * sltInteractionNorm G b₁ p_in Φ₀ * polySltNorm G b₂ p_in P := by
  obtain ⟨C, hC_pos, hC⟩ := sltInteractionNorm_iCommInteraction_rpow_lt_le.{u, v}
    (D := D) hCvol hb₁ hb₂ hbout hpout0 hpout_in hpin1
  refine ⟨C, hC_pos, fun G hG hvol Φ₀ P => ?_⟩
  induction P with
  | nil => rw [iCommPhi0Poly_nil, polySltNorm_nil, polySltNorm_nil, mul_zero]
  | cons t ts ih =>
      rw [iCommPhi0Poly_cons, polySltNorm_cons, polySltNorm_cons, mul_add]
      refine add_le_add ?_ ih
      have hiC : sltInteractionNorm G b_out p_out (iCommInteraction Φ₀ t.interaction) ≤
          C * sltInteractionNorm G b₁ p_in Φ₀ * sltInteractionNorm G b₂ p_in t.interaction :=
        hC G hG hvol Φ₀ t.interaction
      calc |t.coeff| * sltInteractionNorm G b_out p_out (iCommInteraction Φ₀ t.interaction)
          ≤ |t.coeff| * (C * sltInteractionNorm G b₁ p_in Φ₀ *
              sltInteractionNorm G b₂ p_in t.interaction) :=
            mul_le_mul_of_nonneg_left hiC (abs_nonneg _)
        _ = C * sltInteractionNorm G b₁ p_in Φ₀ *
              (|t.coeff| * sltInteractionNorm G b₂ p_in t.interaction) := by ring

theorem polySltNorm_negICommPoly_le.{u, v} {D : ℕ} {Cvol b_in b_out p : ℝ}
    (hCvol : 0 ≤ Cvol) (hbout : 0 < b_out) (hb_out_in : b_out < b_in) (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (P Q : SwitchingPoly L S K),
      polySltNorm G b_out p (negICommPoly P Q) ≤
        C * polySltNorm G b_in p P * polySltNorm G b_in p Q := by
  obtain ⟨C, hC_pos, hC⟩ := sltInteractionNorm_negICommInteraction_le.{u, v}
    (D := D) hCvol hbout hb_out_in hp0 hp1
  refine ⟨C, hC_pos, fun {L S} _ _ _ _ _ {K} G hG hvol P Q => ?_⟩
  have hmap : ∀ (t : SwitchingTerm L S K) (R : SwitchingPoly L S K),
      polySltNorm G b_out p (R.map fun q => t.negIComm q) ≤
        C * (|t.coeff| * sltInteractionNorm G b_in p t.interaction) * polySltNorm G b_in p R := by
    intro t R
    induction R with
    | nil => simp
    | cons q qs ih =>
        rw [List.map_cons, polySltNorm_cons, polySltNorm_cons, SwitchingTerm.negIComm_coeff,
          SwitchingTerm.negIComm_interaction, abs_mul, mul_add]
        refine add_le_add ?_ ih
        have hq := hC G hG hvol t.interaction q.interaction
        calc |t.coeff| * |q.coeff| *
              sltInteractionNorm G b_out p (negICommInteraction t.interaction q.interaction)
            ≤ |t.coeff| * |q.coeff| *
                (C * sltInteractionNorm G b_in p t.interaction *
                  sltInteractionNorm G b_in p q.interaction) :=
              mul_le_mul_of_nonneg_left hq (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = C * (|t.coeff| * sltInteractionNorm G b_in p t.interaction) *
                (|q.coeff| * sltInteractionNorm G b_in p q.interaction) := by ring
  induction P with
  | nil => simp [negICommPoly_nil_left]
  | cons t ts ih =>
      rw [negICommPoly_cons_left, polySltNorm_append, polySltNorm_cons]
      have hexp : C * (|t.coeff| * sltInteractionNorm G b_in p t.interaction +
            polySltNorm G b_in p ts) * polySltNorm G b_in p Q =
          C * (|t.coeff| * sltInteractionNorm G b_in p t.interaction) * polySltNorm G b_in p Q +
            C * polySltNorm G b_in p ts * polySltNorm G b_in p Q := by ring
      rw [hexp]
      exact add_le_add (hmap t Q) ih

private lemma polySltNorm_iterNegICommPoly_same_rpow.{u, v} {D : ℕ} {Cvol p : ℝ}
    (hCvol : 0 ≤ Cvol) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ (m : ℕ) {b₀ : ℝ}, 0 < b₀ →
      ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
        [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L),
        G.Connected → IsVolumeGrowthGraph G D Cvol →
        ∀ (P : Fin m → SwitchingPoly L S K) (Q : SwitchingPoly L S K),
        polySltNorm G b₀ p (iterNegICommPoly P Q) ≤
          C * (∏ j : Fin m, polySltNorm G ((2 : ℝ) ^ m * b₀) p (P j)) *
            polySltNorm G ((2 : ℝ) ^ m * b₀) p Q
  | 0, b₀, _ => ⟨1, zero_lt_one, fun G _ _ P Q => by simp [iterNegICommPoly_zero]⟩
  | m + 1, b₀, hb₀ => by
      obtain ⟨C₁, hC₁_pos, hC₁⟩ := polySltNorm_negICommPoly_le.{u, v}
        (D := D) hCvol hb₀ (by linarith : b₀ < 2 * b₀) hp0 hp1
      obtain ⟨Cm, hCm_pos, hCm⟩ := polySltNorm_iterNegICommPoly_same_rpow
        (D := D) hCvol hp0 hp1 m (by positivity : 0 < 2 * b₀)
      refine ⟨C₁ * Cm, mul_pos hC₁_pos hCm_pos, fun {L S} _ _ _ _ _ {K} G hG hvol P Q => ?_⟩
      have hpow_le : 2 * b₀ ≤ (2 : ℝ) ^ (m + 1) * b₀ := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
        rw [pow_succ']
        nlinarith
      have hmono : polySltNorm G (2 * b₀) p (P (Fin.last m)) ≤
          polySltNorm G ((2 : ℝ) ^ (m + 1) * b₀) p (P (Fin.last m)) :=
        polySltNorm_mono (by positivity) hpow_le hp0 le_rfl G _
      have hrec := hCm G hG hvol (fun j : Fin m => P j.castSucc) Q
      have h2eq : (2 : ℝ) ^ m * (2 * b₀) = (2 : ℝ) ^ (m + 1) * b₀ := by
        rw [pow_succ']
        ring
      rw [h2eq] at hrec
      have hstep := hC₁ G hG hvol (P (Fin.last m))
        (iterNegICommPoly (fun j => P j.castSucc) Q)
      rw [iterNegICommPoly_succ]
      calc polySltNorm G b₀ p
            (negICommPoly (P (Fin.last m)) (iterNegICommPoly (fun j => P j.castSucc) Q))
          ≤ C₁ * polySltNorm G (2 * b₀) p (P (Fin.last m)) *
              polySltNorm G (2 * b₀) p (iterNegICommPoly (fun j => P j.castSucc) Q) := hstep
        _ ≤ C₁ * polySltNorm G ((2 : ℝ) ^ (m + 1) * b₀) p (P (Fin.last m)) *
              (Cm * (∏ j : Fin m, polySltNorm G ((2 : ℝ) ^ (m + 1) * b₀) p (P j.castSucc)) *
                polySltNorm G ((2 : ℝ) ^ (m + 1) * b₀) p Q) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmono hC₁_pos.le) hrec
              (polySltNorm_nonneg G _ p _)
              (mul_nonneg hC₁_pos.le (polySltNorm_nonneg G _ p _))
        _ = (C₁ * Cm) * (∏ j : Fin (m + 1), polySltNorm G ((2 : ℝ) ^ (m + 1) * b₀) p (P j)) *
              polySltNorm G ((2 : ℝ) ^ (m + 1) * b₀) p Q := by
            rw [Fin.prod_univ_castSucc]
            ring

theorem polySltNorm_iterNegICommPoly_le.{u, v} {D k : ℕ} {Cvol b_in b_out p_out p_in : ℝ}
    (hCvol : 0 ≤ Cvol) (hbin : 0 < b_in) (hbout : 0 < b_out) (hpout0 : 0 < p_out)
    (hpout_in : p_out < p_in) (hpin1 : p_in ≤ 1) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (P : Fin k → SwitchingPoly L S K) (Q : SwitchingPoly L S K),
      polySltNorm G b_out p_out (iterNegICommPoly P Q) ≤
        C * (∏ j : Fin k, polySltNorm G b_in p_in (P j)) * polySltNorm G b_in p_in Q := by
  have hpout1 : p_out ≤ 1 := hpout_in.le.trans hpin1
  obtain ⟨C_iter, hCiter_pos, hCiter⟩ :=
    polySltNorm_iterNegICommPoly_same_rpow.{u, v} (D := D) hCvol hpout0 hpout1 k hbout
  obtain ⟨M, hM_ge, hM⟩ := polySltNorm_le_of_lt_rpow.{u, v}
    hpout0 hpout_in hbin (by positivity : 0 ≤ (2 : ℝ) ^ k * b_out)
  refine ⟨C_iter * M ^ (k + 1), by positivity, fun {L S} _ _ _ _ _ {K} G hG hvol P Q => ?_⟩
  have hbase := hCiter G hG hvol P Q
  have hprod : (∏ j : Fin k, polySltNorm G ((2 : ℝ) ^ k * b_out) p_out (P j)) ≤
      M ^ k * ∏ j : Fin k, polySltNorm G b_in p_in (P j) := by
    calc (∏ j : Fin k, polySltNorm G ((2 : ℝ) ^ k * b_out) p_out (P j))
        ≤ ∏ j : Fin k, (M * polySltNorm G b_in p_in (P j)) :=
          Finset.prod_le_prod₀ (fun _ _ => polySltNorm_nonneg G _ p_out _)
            fun j _ => hM G (P j)
      _ = M ^ k * ∏ j : Fin k, polySltNorm G b_in p_in (P j) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hQ := hM G Q
  have hM_nn : 0 ≤ M := zero_le_one.trans hM_ge
  have hprod_nn : 0 ≤ ∏ j : Fin k, polySltNorm G b_in p_in (P j) :=
    Finset.prod_nonneg fun _ _ => polySltNorm_nonneg G _ p_in _
  calc polySltNorm G b_out p_out (iterNegICommPoly P Q)
      ≤ C_iter * (∏ j : Fin k, polySltNorm G ((2 : ℝ) ^ k * b_out) p_out (P j)) *
          polySltNorm G ((2 : ℝ) ^ k * b_out) p_out Q := hbase
    _ ≤ C_iter * (M ^ k * ∏ j : Fin k, polySltNorm G b_in p_in (P j)) *
          (M * polySltNorm G b_in p_in Q) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod hCiter_pos.le) hQ
          (polySltNorm_nonneg G _ p_out _)
          (mul_nonneg hCiter_pos.le (mul_nonneg (pow_nonneg hM_nn k) hprod_nn))
    _ = (C_iter * M ^ (k + 1)) * (∏ j : Fin k, polySltNorm G b_in p_in (P j)) *
          polySltNorm G b_in p_in Q := by
        rw [pow_succ']
        ring

theorem polySltNorm_invLiouvillianPoly_le.{u, v}
    {D : ℕ} {Cvol b₀ p₀ Cint₀ b_in p_in b_out p_out : ℝ}
    (hCvol : 0 ≤ Cvol) (hb₀ : 0 < b₀) (hp₀0 : 0 < p₀) (hp₀1 : p₀ ≤ 1) (hCint₀ : 0 < Cint₀)
    (hbin : 0 < b_in) (hpin0 : 0 < p_in) (hpin1 : p_in ≤ 1)
    (hbout : 0 < b_out) (hpout0 : 0 < p_out) (hpout_0 : p_out < p₀) (hpout_in : p_out < p_in)
    {w : ℝ → ℝ} (hw_int : MeasureTheory.Integrable w)
    (hw_decay : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∃ Cw > 0, ∀ t : ℝ, |w t| ≤ Cw * Real.exp (-|t| ^ q)) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ {K : ℕ} (Φ₀ : Interaction ℂ L S) (P : SwitchingPoly L S K),
        sltInteractionNorm G b₀ p₀ Φ₀ ≤ Cint₀ →
        polySltNorm G b_out p_out
          (invLiouvillianPoly G (Φ₀.localHamiltonian Finset.univ)
            (Φ₀.isHermitian_localHamiltonian Finset.univ) w P) ≤
          C * polySltNorm G b_in p_in P := by
  obtain ⟨C, hC_pos, hC⟩ := sltInteractionNorm_invLiouvillianInteraction_le.{u, v}
    (D := D) hCvol hb₀ hp₀0 hp₀1 hCint₀ hbin hpin0 hpin1 hbout hpout0 hpout_0 hpout_in
    hw_int hw_decay
  refine ⟨C, hC_pos, fun {L S} _ _ _ _ _ _ G hG hvol {K} Φ₀ P hΦ₀ => ?_⟩
  induction P with
  | nil => rw [invLiouvillianPoly_nil, polySltNorm_nil, polySltNorm_nil, mul_zero]
  | cons t ts ih =>
      rw [invLiouvillianPoly_cons, polySltNorm_cons, polySltNorm_cons, mul_add]
      refine add_le_add ?_ ih
      calc |t.coeff| * sltInteractionNorm G b_out p_out
            (invLiouvillianInteraction G (Φ₀.localHamiltonian Finset.univ)
              (Φ₀.isHermitian_localHamiltonian Finset.univ) w t.interaction)
          ≤ |t.coeff| * (C * sltInteractionNorm G b_in p_in t.interaction) :=
            mul_le_mul_of_nonneg_left (hC G hG hvol Φ₀ t.interaction hΦ₀) (abs_nonneg _)
        _ = C * (|t.coeff| * sltInteractionNorm G b_in p_in t.interaction) := by ring

end PolySltOperators

/-! ### 3. Degree Bounds for Iterated Commutators and `W_all` -/

section DegreeBounds

theorem epsDeg_le_of_mem_iterNegICommPoly {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K N : ℕ} :
    ∀ {k : ℕ} {P : Fin k → SwitchingPoly L S K} {Q : SwitchingPoly L S K},
      (∀ j, ∀ p ∈ P j, p.epsDeg ≤ N) → (∀ q ∈ Q, q.epsDeg ≤ N) →
      ∀ t ∈ iterNegICommPoly P Q, t.epsDeg ≤ (k + 1) * N
  | 0, _, _, _, hQ, t, ht => by
      rw [iterNegICommPoly_zero] at ht
      simpa using hQ t ht
  | k + 1, P, Q, hP, hQ, t, ht => by
      rw [iterNegICommPoly_succ] at ht
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_negICommPoly_iff.mp ht
      have hp_le := hP (Fin.last k) p hp
      have hq_le := epsDeg_le_of_mem_iterNegICommPoly (fun j => hP j.castSucc) hQ q hq
      rw [SwitchingTerm.negIComm_epsDeg]
      calc p.epsDeg + q.epsDeg ≤ N + (k + 1) * N := Nat.add_le_add hp_le hq_le
        _ = (k + 1 + 1) * N := by ring

theorem epsDeg_le_of_mem_superadiabaticWAll {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) :
    ∀ t ∈ superadiabaticWAll G Φ₀ ΦV w N K,
      t.epsDeg ≤ (N + 1) * N ∧ ∑ j : Fin (K + 1), t.derivDeg j ≤ (N + 1) * N := by
  let S_all := superadiabaticSAll G Φ₀ ΦV w N K
  have hS_inv := mem_superadiabaticSAll G Φ₀ ΦV w N K
  have hS_eps : ∀ s ∈ S_all, s.epsDeg ≤ N := fun s hs => (hS_inv s hs).2.1
  have hS_sum : ∀ s ∈ S_all, ∑ j : Fin (K + 1), s.derivDeg j ≤ s.epsDeg :=
    fun s hs => (hS_inv s hs).2.2.2.2.2.2
  have hiC_eps : ∀ s ∈ iCommPhi0Poly Φ₀ S_all, s.epsDeg ≤ N := fun _ hs => by
    obtain ⟨t, ht, rfl⟩ := mem_iCommPhi0Poly_iff.mp hs
    exact hS_eps t ht
  have hiC_sum : ∀ s ∈ iCommPhi0Poly Φ₀ S_all, ∑ j : Fin (K + 1), s.derivDeg j ≤ s.epsDeg :=
    sum_derivDeg_le_epsDeg_iCommPhi0Poly Φ₀ hS_sum
  let D_all := cleanZeroCoeff (shiftEtaPoly (derivPoly S_all))
  have hD_eps : ∀ s ∈ D_all, s.epsDeg ≤ N := fun _ hs => by
    obtain ⟨s', hs', rfl⟩ := mem_shiftEtaPoly_iff.mp (mem_cleanZeroCoeff_iff.mp hs).1
    obtain ⟨t, ht, j, rfl⟩ := mem_derivPoly_iff.mp hs'
    exact hS_eps t ht
  have hD_sum : ∀ s ∈ D_all, ∑ j : Fin (K + 1), s.derivDeg j ≤ s.epsDeg :=
    sum_derivDeg_le_epsDeg_cleanZeroCoeff_shiftEtaPoly_derivPoly hS_sum
  intro t ht
  rw [superadiabaticWAll_eq, List.mem_append, List.mem_append] at ht
  rcases ht with (hH0 | hV) | hI
  · rw [superadiabaticWH0Builder_eq, List.mem_flatten] at hH0
    obtain ⟨l, hl, htl⟩ := hH0
    obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp hl
    obtain ⟨s, hs, rfl⟩ := mem_scalePoly_iff.mp htl
    have h_eps := epsDeg_le_of_mem_iterNegICommPoly (fun _ => hS_eps) hiC_eps s hs
    have h_sum := sum_derivDeg_le_epsDeg_iterNegICommPoly (fun _ => hS_sum) hiC_sum s hs
    have hk2 : k0 + 2 ≤ N + 1 := by rw [List.mem_range] at hk0; omega
    have hle : s.epsDeg ≤ (N + 1) * N := h_eps.trans (Nat.mul_le_mul_right N hk2)
    exact ⟨hle, h_sum.trans hle⟩
  · rw [superadiabaticWVBuilder_eq, List.mem_flatten] at hV
    obtain ⟨l, hl, htl⟩ := hV
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    obtain ⟨s, hs, rfl⟩ := mem_scalePoly_iff.mp htl
    have hN1 : 1 ≤ N := by rw [List.mem_range] at hr; omega
    have hbase_eps : ∀ q ∈ ([baseVTerm (K := K) ΦV] : SwitchingPoly L S K), q.epsDeg ≤ N :=
      fun q hq => by rw [List.mem_singleton.mp hq, baseVTerm_epsDeg]; exact hN1
    have hbase_sum : ∀ q ∈ ([baseVTerm (K := K) ΦV] : SwitchingPoly L S K),
        ∑ j : Fin (K + 1), q.derivDeg j ≤ q.epsDeg :=
      fun q hq => by rw [List.mem_singleton.mp hq]; exact sum_derivDeg_le_epsDeg_baseVTerm ΦV
    have h_eps := epsDeg_le_of_mem_iterNegICommPoly (fun _ => hS_eps) hbase_eps s hs
    have h_sum := sum_derivDeg_le_epsDeg_iterNegICommPoly (fun _ => hS_sum) hbase_sum s hs
    have hr1 : r + 1 ≤ N + 1 := by rw [List.mem_range] at hr; omega
    have hle : s.epsDeg ≤ (N + 1) * N := h_eps.trans (Nat.mul_le_mul_right N hr1)
    exact ⟨hle, h_sum.trans hle⟩
  · rw [superadiabaticWIBuilder_eq, List.mem_flatten] at hI
    obtain ⟨l, hl, htl⟩ := hI
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    obtain ⟨s, hs, rfl⟩ := mem_scalePoly_iff.mp htl
    have h_eps := epsDeg_le_of_mem_iterNegICommPoly (fun _ => hS_eps) hD_eps s hs
    have h_sum := sum_derivDeg_le_epsDeg_iterNegICommPoly (fun _ => hS_sum) hD_sum s hs
    have hr1 : r + 1 ≤ N + 1 := by rw [List.mem_range] at hr; omega
    have hle : s.epsDeg ≤ (N + 1) * N := h_eps.trans (Nat.mul_le_mul_right N hr1)
    exact ⟨hle, h_sum.trans hle⟩

end DegreeBounds

/-! ### 4. Uniform SLT Bounds for the Superadiabatic Table, `S_all`, `W_all`, and Evaluations -/

section SuperadiabaticTableSltBounds

private lemma polySltNorm_flatten_map_le {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L) (b p : ℝ) {α : Type*} (l : List α)
    (g : α → SwitchingPoly L S K) (B : α → ℝ)
    (hg : ∀ a ∈ l, polySltNorm G b p (g a) ≤ B a) :
    polySltNorm G b p ((l.map g).flatten) ≤ (l.map B).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.map_cons, List.flatten_cons, List.map_cons, List.sum_cons, polySltNorm_append]
      exact add_le_add (hg a List.mem_cons_self)
        (ih fun x hx => hg x (List.mem_cons_of_mem a hx))

private lemma polySltNorm_WH0Builder_le.{u, v} {D N : ℕ} {Cvol b p Cint q_out p_in C_Slt : ℝ}
    (hCvol : 0 ≤ Cvol) (hb : 0 < b) (hCint : 0 < Cint) (hqout0 : 0 < q_out)
    (hqout_pin : q_out < p_in) (hpin_p : p_in < p) (hp1 : p ≤ 1) (hCSlt : 0 ≤ C_Slt) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ₀ : Interaction ℂ L S) (S_lt_a : SwitchingPoly L S K),
        sltInteractionNorm G b p Φ₀ ≤ Cint →
        polySltNorm G 1 p_in S_lt_a ≤ C_Slt →
        polySltNorm G 1 q_out (superadiabaticWH0Builder Φ₀ N S_lt_a) ≤ C := by
  let q_1 : ℝ := (q_out + p_in) / 2
  have hq1_pos : 0 < q_1 := by dsimp [q_1]; linarith
  have hqout_q1 : q_out < q_1 := by dsimp [q_1]; linarith
  have hq1_pin : q_1 < p_in := by dsimp [q_1]; linarith
  obtain ⟨C_i, hCi_pos, hCi⟩ := polySltNorm_iCommPhi0Poly_le.{u, v} (D := D) hCvol hb
    zero_lt_one zero_lt_one hq1_pos hq1_pin (hpin_p.le.trans hp1)
  have hC_step : ∀ k0 : ℕ, ∃ Ck > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L]
      [Nonempty L] [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ₀ : Interaction ℂ L S) (S_lt_a : SwitchingPoly L S K),
        sltInteractionNorm G b p Φ₀ ≤ Cint →
        polySltNorm G 1 p_in S_lt_a ≤ C_Slt →
        polySltNorm G 1 q_out (scalePoly (((k0 + 2).factorial : ℝ)⁻¹)
          (iterNegICommPoly (fun _ : Fin (k0 + 1) => S_lt_a)
            (iCommPhi0Poly Φ₀ S_lt_a))) ≤ Ck := fun k0 => by
    obtain ⟨C_it, hCit_pos, hCit⟩ := polySltNorm_iterNegICommPoly_le.{u, v} (D := D)
      (k := k0 + 1) hCvol zero_lt_one zero_lt_one hqout0 hqout_q1
      ((hq1_pin.le.trans hpin_p.le).trans hp1)
    refine ⟨(((k0 + 2).factorial : ℝ)⁻¹) * (C_it * C_Slt ^ (k0 + 1) *
        (C_i * Cint * C_Slt)) + 1, by positivity,
      fun {L S} _ _ _ _ _ {K} G hG hvol Φ₀ S_lt_a hΦ₀ hS => ?_⟩
    rw [polySltNorm_scalePoly, abs_of_nonneg (by positivity)]
    have hΦ₀_in : sltInteractionNorm G b p_in Φ₀ ≤ Cint :=
      (sltInteractionNorm_mono hb.le le_rfl (hq1_pos.trans hq1_pin) hpin_p.le G Φ₀).trans hΦ₀
    have hS_q1 : polySltNorm G 1 q_1 S_lt_a ≤ C_Slt :=
      (polySltNorm_mono zero_le_one le_rfl hq1_pos hq1_pin.le G S_lt_a).trans hS
    have hiC : polySltNorm G 1 q_1 (iCommPhi0Poly Φ₀ S_lt_a) ≤ C_i * Cint * C_Slt := by
      refine (hCi G hG hvol Φ₀ S_lt_a).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left hΦ₀_in hCi_pos.le) hS
        (polySltNorm_nonneg G _ _ _) (mul_nonneg hCi_pos.le hCint.le)
    have hit := hCit G hG hvol (fun _ : Fin (k0 + 1) => S_lt_a) (iCommPhi0Poly Φ₀ S_lt_a)
    have hprod : (∏ _ : Fin (k0 + 1), polySltNorm G 1 q_1 S_lt_a) ≤ C_Slt ^ (k0 + 1) := by
      calc (∏ _ : Fin (k0 + 1), polySltNorm G 1 q_1 S_lt_a)
          ≤ ∏ _ : Fin (k0 + 1), C_Slt :=
            Finset.prod_le_prod₀ (fun _ _ => polySltNorm_nonneg G _ _ _) fun _ _ => hS_q1
        _ = C_Slt ^ (k0 + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hit_bd : polySltNorm G 1 q_out (iterNegICommPoly (fun _ : Fin (k0 + 1) => S_lt_a)
        (iCommPhi0Poly Φ₀ S_lt_a)) ≤ C_it * C_Slt ^ (k0 + 1) * (C_i * Cint * C_Slt) :=
      hit.trans (mul_le_mul (mul_le_mul_of_nonneg_left hprod hCit_pos.le) hiC
        (polySltNorm_nonneg G _ _ _) (mul_nonneg hCit_pos.le (pow_nonneg hCSlt _)))
    have h_nn : 0 ≤ (((k0 + 2).factorial : ℝ)⁻¹) *
        (C_it * C_Slt ^ (k0 + 1) * (C_i * Cint * C_Slt)) := by positivity
    linarith [mul_le_mul_of_nonneg_left hit_bd (by positivity : 0 ≤ ((k0 + 2).factorial : ℝ)⁻¹)]
  choose B hB_pos hB using hC_step
  refine ⟨1 + ((List.range (N - 1)).map B).sum, ?_,
    fun G hG hvol Φ₀ S_lt_a hΦ₀ hS => ?_⟩
  · have hsum_nn : 0 ≤ ((List.range (N - 1)).map B).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨k0, _, rfl⟩ := List.mem_map.mp hx; exact (hB_pos k0).le
    linarith
  · rw [superadiabaticWH0Builder_eq]
    refine (polySltNorm_flatten_map_le G 1 q_out (List.range (N - 1)) _ B fun k0 _ =>
      hB k0 G hG hvol Φ₀ S_lt_a hΦ₀ hS).trans ?_
    linarith

private lemma polySltNorm_WVBuilder_le.{u, v} {D N : ℕ} {Cvol b p Cint q_out p_in C_Slt : ℝ}
    (hCvol : 0 ≤ Cvol) (hb : 0 < b) (hCint : 0 < Cint) (hqout0 : 0 < q_out)
    (hqout_pin : q_out < p_in) (hpin_p : p_in < p) (hp1 : p ≤ 1) (hCSlt : 0 ≤ C_Slt) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (ΦV : Interaction ℂ L S) (S_lt_a : SwitchingPoly L S K),
        sltInteractionNorm G b p ΦV ≤ Cint →
        polySltNorm G 1 p_in S_lt_a ≤ C_Slt →
        polySltNorm G 1 q_out (superadiabaticWVBuilder ΦV N S_lt_a) ≤ C := by
  obtain ⟨M_V, hMV_ge, hMV⟩ := sltInteractionNorm_le_of_lt_rpow.{u, v}
    (hqout0.trans hqout_pin) hpin_p hb zero_le_one
  have hC_step : ∀ r : ℕ, ∃ Cr > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L]
      [Nonempty L] [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (ΦV : Interaction ℂ L S) (S_lt_a : SwitchingPoly L S K),
        sltInteractionNorm G b p ΦV ≤ Cint →
        polySltNorm G 1 p_in S_lt_a ≤ C_Slt →
        polySltNorm G 1 q_out (scalePoly ((r.factorial : ℝ)⁻¹)
          (iterNegICommPoly (fun _ : Fin r => S_lt_a) [baseVTerm (K := K) ΦV])) ≤ Cr := fun r => by
    obtain ⟨C_it, hCit_pos, hCit⟩ := polySltNorm_iterNegICommPoly_le.{u, v} (D := D)
      (k := r) hCvol zero_lt_one zero_lt_one hqout0 hqout_pin (hpin_p.le.trans hp1)
    refine ⟨((r.factorial : ℝ)⁻¹) * (C_it * C_Slt ^ r * (M_V * Cint)) + 1,
      by have : 0 ≤ M_V := zero_le_one.trans hMV_ge; positivity,
      fun {L S} _ _ _ _ _ {K} G hG hvol ΦV S_lt_a hΦV hS => ?_⟩
    rw [polySltNorm_scalePoly, abs_of_nonneg (by positivity)]
    have hV_bd : polySltNorm G 1 p_in [baseVTerm (K := K) ΦV] ≤ M_V * Cint := by
      rw [polySltNorm_cons, polySltNorm_nil, add_zero, baseVTerm_coeff, baseVTerm_interaction,
        abs_one, one_mul]
      exact (hMV G ΦV).trans (mul_le_mul_of_nonneg_left hΦV (zero_le_one.trans hMV_ge))
    have hit := hCit G hG hvol (fun _ : Fin r => S_lt_a) [baseVTerm (K := K) ΦV]
    have hprod : (∏ _ : Fin r, polySltNorm G 1 p_in S_lt_a) ≤ C_Slt ^ r := by
      calc (∏ _ : Fin r, polySltNorm G 1 p_in S_lt_a)
          ≤ ∏ _ : Fin r, C_Slt :=
            Finset.prod_le_prod₀ (fun _ _ => polySltNorm_nonneg G _ _ _) fun _ _ => hS
        _ = C_Slt ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hit_bd : polySltNorm G 1 q_out (iterNegICommPoly (fun _ : Fin r => S_lt_a)
        [baseVTerm (K := K) ΦV]) ≤ C_it * C_Slt ^ r * (M_V * Cint) :=
      hit.trans (mul_le_mul (mul_le_mul_of_nonneg_left hprod hCit_pos.le) hV_bd
        (polySltNorm_nonneg G _ _ _) (mul_nonneg hCit_pos.le (pow_nonneg hCSlt _)))
    have h_mul := mul_le_mul_of_nonneg_left hit_bd (by positivity : 0 ≤ (r.factorial : ℝ)⁻¹)
    linarith
  choose B hB_pos hB using hC_step
  refine ⟨1 + ((List.range N).map B).sum, ?_, fun G hG hvol ΦV S_lt_a hΦV hS => ?_⟩
  · have hsum_nn : 0 ≤ ((List.range N).map B).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx; exact (hB_pos r).le
    linarith
  · rw [superadiabaticWVBuilder_eq]
    refine (polySltNorm_flatten_map_le G 1 q_out (List.range N) _ B fun r _ =>
      hB r G hG hvol ΦV S_lt_a hΦV hS).trans ?_
    linarith

private lemma polySltNorm_WI_ge1_le.{u, v} {D N M : ℕ} {Cvol q_out p_in C_Slt : ℝ}
    (hCvol : 0 ≤ Cvol) (hqout0 : 0 < q_out) (hqout_pin : q_out < p_in) (hpin1 : p_in ≤ 1)
    (hCSlt : 0 ≤ C_Slt) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (S_lt_a : SwitchingPoly L S K),
        polySltNorm G 1 p_in S_lt_a ≤ C_Slt →
        (∀ t ∈ S_lt_a, ∑ j : Fin (K + 1), t.derivDeg j ≤ M) →
        polySltNorm G 1 q_out (((List.range (N - 1)).map fun r0 =>
          scalePoly (((r0 + 2).factorial : ℝ)⁻¹)
            (iterNegICommPoly (fun _ : Fin (r0 + 1) => S_lt_a)
              (cleanZeroCoeff (shiftEtaPoly (derivPoly S_lt_a))))).flatten) ≤ C := by
  have hC_step : ∀ r0 : ℕ, ∃ Cr > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L]
      [Nonempty L] [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (S_lt_a : SwitchingPoly L S K),
        polySltNorm G 1 p_in S_lt_a ≤ C_Slt →
        (∀ t ∈ S_lt_a, ∑ j : Fin (K + 1), t.derivDeg j ≤ M) →
        polySltNorm G 1 q_out (scalePoly (((r0 + 2).factorial : ℝ)⁻¹)
          (iterNegICommPoly (fun _ : Fin (r0 + 1) => S_lt_a)
            (cleanZeroCoeff (shiftEtaPoly (derivPoly S_lt_a))))) ≤ Cr := fun r0 => by
    obtain ⟨C_it, hCit_pos, hCit⟩ := polySltNorm_iterNegICommPoly_le.{u, v} (D := D)
      (k := r0 + 1) hCvol zero_lt_one zero_lt_one hqout0 hqout_pin hpin1
    refine ⟨(((r0 + 2).factorial : ℝ)⁻¹) * (C_it * C_Slt ^ (r0 + 1) * ((M : ℝ) * C_Slt)) + 1,
      by positivity, fun {L S} _ _ _ _ _ {K} G hG hvol S_lt_a hS hdeg => ?_⟩
    rw [polySltNorm_scalePoly, abs_of_nonneg (by positivity)]
    have hD_bd : polySltNorm G 1 p_in (cleanZeroCoeff (shiftEtaPoly (derivPoly S_lt_a))) ≤
        (M : ℝ) * C_Slt := by
      refine (polySltNorm_cleanZeroCoeff_le G 1 p_in _).trans ?_
      rw [polySltNorm_shiftEtaPoly]
      exact (polySltNorm_derivPoly_le G 1 p_in hdeg).trans
        (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))
    have hit := hCit G hG hvol (fun _ : Fin (r0 + 1) => S_lt_a)
      (cleanZeroCoeff (shiftEtaPoly (derivPoly S_lt_a)))
    have hprod : (∏ _ : Fin (r0 + 1), polySltNorm G 1 p_in S_lt_a) ≤ C_Slt ^ (r0 + 1) := by
      calc (∏ _ : Fin (r0 + 1), polySltNorm G 1 p_in S_lt_a)
          ≤ ∏ _ : Fin (r0 + 1), C_Slt :=
            Finset.prod_le_prod₀ (fun _ _ => polySltNorm_nonneg G _ _ _) fun _ _ => hS
        _ = C_Slt ^ (r0 + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hit_bd : polySltNorm G 1 q_out (iterNegICommPoly (fun _ : Fin (r0 + 1) => S_lt_a)
        (cleanZeroCoeff (shiftEtaPoly (derivPoly S_lt_a)))) ≤
        C_it * C_Slt ^ (r0 + 1) * ((M : ℝ) * C_Slt) :=
      hit.trans (mul_le_mul (mul_le_mul_of_nonneg_left hprod hCit_pos.le) hD_bd
        (polySltNorm_nonneg G _ _ _) (mul_nonneg hCit_pos.le (pow_nonneg hCSlt _)))
    have h_mul := mul_le_mul_of_nonneg_left hit_bd
      (by positivity : 0 ≤ ((r0 + 2).factorial : ℝ)⁻¹)
    linarith
  choose B hB_pos hB using hC_step
  refine ⟨1 + ((List.range (N - 1)).map B).sum, ?_, fun G hG hvol S_lt_a hS hdeg => ?_⟩
  · have hsum_nn : 0 ≤ ((List.range (N - 1)).map B).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨r0, _, rfl⟩ := List.mem_map.mp hx; exact (hB_pos r0).le
    linarith
  · refine (polySltNorm_flatten_map_le G 1 q_out (List.range (N - 1)) _ B fun r0 _ =>
      hB r0 G hG hvol S_lt_a hS hdeg).trans ?_
    linarith

theorem polySltNorm_superadiabaticWTableStep_le.{u, v}
    {D N M K : ℕ} {Cvol b p Cint q_out p_in C_Slt C_prev : ℝ}
    (hCvol : 0 ≤ Cvol) (hb : 0 < b) (hCint : 0 < Cint) (hqout0 : 0 < q_out)
    (hqout_pin : q_out < p_in) (hpin_p : p_in < p) (hp1 : p ≤ 1)
    (hCSlt : 0 ≤ C_Slt) (hCprev : 0 ≤ C_prev) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (a b_row : ℕ) (Φ₀ ΦV : Interaction ℂ L S) (S_lt_a S_prev : SwitchingPoly L S K),
        sltInteractionNorm G b p Φ₀ ≤ Cint →
        sltInteractionNorm G b p ΦV ≤ Cint →
        polySltNorm G 1 p_in S_lt_a ≤ C_Slt →
        polySltNorm G 1 p_in S_prev ≤ C_prev →
        (∀ t ∈ S_lt_a, ∑ j : Fin (K + 1), t.derivDeg j ≤ M) →
        (∀ t ∈ S_prev, ∑ j : Fin (K + 1), t.derivDeg j ≤ M) →
        polySltNorm G 1 q_out (superadiabaticWTableStep Φ₀ ΦV N a b_row S_lt_a S_prev) ≤ C := by
  obtain ⟨C_H0, hCH0_pos, hCH0⟩ := polySltNorm_WH0Builder_le.{u, v}
    (D := D) (N := N) hCvol hb hCint hqout0 hqout_pin hpin_p hp1 hCSlt
  obtain ⟨C_V, hCV_pos, hCV⟩ := polySltNorm_WVBuilder_le.{u, v}
    (D := D) (N := N) hCvol hb hCint hqout0 hqout_pin hpin_p hp1 hCSlt
  obtain ⟨C_I, hCI_pos, hCI⟩ := polySltNorm_WI_ge1_le.{u, v}
    (D := D) (N := N) (M := M) hCvol hqout0 hqout_pin (hpin_p.le.trans hp1) hCSlt
  refine ⟨C_H0 + C_V + (M : ℝ) * C_prev + C_I, by positivity,
    fun G hG hvol a b_row Φ₀ ΦV S_lt_a S_prev hΦ₀ hΦV hSlt hSprev hdeg_lt hdeg_prev => ?_⟩
  have hH0 := hCH0 G hG hvol Φ₀ S_lt_a hΦ₀ hSlt
  have hV := hCV G hG hvol ΦV S_lt_a hΦV hSlt
  have hI := hCI G hG hvol S_lt_a hSlt hdeg_lt
  have hMprev_nn : 0 ≤ (M : ℝ) * C_prev := mul_nonneg (Nat.cast_nonneg _) hCprev
  cases b_row with
  | zero =>
      rw [superadiabaticWTableStep_zero]
      refine (polySltNorm_filter_le G 1 q_out _ _).trans ?_
      rw [polySltNorm_append, polySltNorm_append]
      linarith
  | succ b' =>
      rw [superadiabaticWTableStep_succ]
      refine (polySltNorm_filter_le G 1 q_out _ _).trans ?_
      rw [polySltNorm_append, polySltNorm_append, polySltNorm_append]
      have h0 : polySltNorm G 1 q_out
          (scalePoly 1 (cleanZeroCoeff (shiftEtaPoly (derivPoly S_prev)))) ≤
          (M : ℝ) * C_prev := by
        rw [polySltNorm_scalePoly, abs_one, one_mul]
        refine (polySltNorm_cleanZeroCoeff_le G 1 q_out _).trans ?_
        rw [polySltNorm_shiftEtaPoly]
        refine (polySltNorm_derivPoly_le G 1 q_out hdeg_prev).trans ?_
        have hSprev_q := (polySltNorm_mono zero_le_one le_rfl hqout0 hqout_pin.le G S_prev).trans
          hSprev
        exact mul_le_mul_of_nonneg_left hSprev_q (Nat.cast_nonneg _)
      linarith

theorem polySltNorm_superadiabaticSTableRow_le.{u, v}
    {D N M K a b_row : ℕ} {Cvol b p Cint p_out p_in C_Slt : ℝ}
    (hCvol : 0 ≤ Cvol) (hb : 0 < b) (hCint : 0 < Cint) (hpout0 : 0 < p_out)
    (hpout_pin : p_out < p_in) (hpin_p : p_in < p) (hp1 : p ≤ 1) (hCSlt : 0 ≤ C_Slt)
    {w : ℝ → ℝ} (hw_int : MeasureTheory.Integrable w)
    (hw_decay : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∃ Cw > 0, ∀ t : ℝ, |w t| ≤ Cw * Real.exp (-|t| ^ q)) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ₀ ΦV : Interaction ℂ L S) (S_lt_a : SwitchingPoly L S K),
        sltInteractionNorm G b p Φ₀ ≤ Cint →
        sltInteractionNorm G b p ΦV ≤ Cint →
        polySltNorm G 1 p_in S_lt_a ≤ C_Slt →
        (∀ t ∈ S_lt_a,
          t.IsAdmissible ∧ t.HasDerivLeEta ∧ ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg) →
        (∀ t ∈ S_lt_a, ∑ j : Fin (K + 1), t.derivDeg j ≤ M) →
        polySltNorm G 1 p_out
          (superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
            (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N a S_lt_a b_row) ≤ C := by
  have hrec : ∀ (b_row : ℕ) (p_out : ℝ), 0 < p_out → p_out < p_in →
      ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
        [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
        G.Connected → IsVolumeGrowthGraph G D Cvol →
        ∀ (Φ₀ ΦV : Interaction ℂ L S) (S_lt_a : SwitchingPoly L S K),
          sltInteractionNorm G b p Φ₀ ≤ Cint →
          sltInteractionNorm G b p ΦV ≤ Cint →
          polySltNorm G 1 p_in S_lt_a ≤ C_Slt →
          (∀ t ∈ S_lt_a,
            t.IsAdmissible ∧ t.HasDerivLeEta ∧ ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg) →
          (∀ t ∈ S_lt_a, ∑ j : Fin (K + 1), t.derivDeg j ≤ M) →
          polySltNorm G 1 p_out
            (superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
              (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N a S_lt_a b_row) ≤ C := by
    intro b_row
    induction b_row with
    | zero =>
        intro q_out hqout0 hqout_pin
        let q_w : ℝ := (q_out + p_in) / 2
        have hqw0 : 0 < q_w := by dsimp [q_w]; linarith
        have hqout_qw : q_out < q_w := by dsimp [q_w]; linarith
        have hqw_pin : q_w < p_in := by dsimp [q_w]; linarith
        have hqw_p : q_w < p := hqw_pin.trans hpin_p
        obtain ⟨C_W, hCW_pos, hCW⟩ := polySltNorm_superadiabaticWTableStep_le.{u, v}
          (D := D) (N := N) (M := M) (K := K) (C_prev := 0) hCvol hb hCint hqw0 hqw_pin hpin_p
          hp1 hCSlt le_rfl
        obtain ⟨C_inv, hCinv_pos, hCinv⟩ := polySltNorm_invLiouvillianPoly_le.{u, v}
          (D := D) hCvol hb (hqw0.trans hqw_p) hp1 hCint zero_lt_one hqw0 (hqw_p.le.trans hp1)
          zero_lt_one hqout0 (hqout_qw.trans hqw_p) hqout_qw hw_int hw_decay
        refine ⟨C_inv * C_W, mul_pos hCinv_pos hCW_pos,
          fun G hG hvol Φ₀ ΦV S_lt_a hΦ₀ hΦV hSlt _ hdeg => ?_⟩
        rw [superadiabaticSTableRow_zero]
        have hinv := hCinv G hG hvol Φ₀ (superadiabaticWTableStep Φ₀ ΦV N a 0 S_lt_a []) hΦ₀
        have hW := hCW G hG hvol a 0 Φ₀ ΦV S_lt_a [] hΦ₀ hΦV hSlt (by simp) hdeg
          (fun _ h => absurd h List.not_mem_nil)
        exact hinv.trans (mul_le_mul_of_nonneg_left hW hCinv_pos.le)
    | succ b' ih =>
        intro q_out hqout0 hqout_pin
        let q_mid : ℝ := (q_out + p_in) / 2
        let q_w : ℝ := (q_out + q_mid) / 2
        have hqmid0 : 0 < q_mid := by dsimp [q_mid]; linarith
        have hqmid_pin : q_mid < p_in := by dsimp [q_mid]; linarith
        have hqw0 : 0 < q_w := by dsimp [q_w, q_mid]; linarith
        have hqout_qw : q_out < q_w := by dsimp [q_w, q_mid]; linarith
        have hqw_qmid : q_w < q_mid := by dsimp [q_w, q_mid]; linarith
        have hqmid_p : q_mid < p := hqmid_pin.trans hpin_p
        have hqw_p : q_w < p := hqw_qmid.trans hqmid_p
        obtain ⟨C_prev, hCprev_pos, hprev⟩ := ih q_mid hqmid0 hqmid_pin
        obtain ⟨C_W, hCW_pos, hCW⟩ := polySltNorm_superadiabaticWTableStep_le.{u, v}
          (D := D) (N := N) (M := max a M) (K := K) hCvol hb hCint hqw0 hqw_qmid hqmid_p
          hp1 hCSlt hCprev_pos.le
        obtain ⟨C_inv, hCinv_pos, hCinv⟩ := polySltNorm_invLiouvillianPoly_le.{u, v}
          (D := D) hCvol hb (hqw0.trans hqw_p) hp1 hCint zero_lt_one hqw0 (hqw_p.le.trans hp1)
          zero_lt_one hqout0 (hqout_qw.trans hqw_p) hqout_qw hw_int hw_decay
        refine ⟨C_inv * C_W, mul_pos hCinv_pos hCW_pos,
          fun G hG hvol Φ₀ ΦV S_lt_a hΦ₀ hΦV hSlt hinv_lt hdeg_lt => ?_⟩
        rw [superadiabaticSTableRow_succ]
        let S_prev := superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
          (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N a S_lt_a b'
        have hSlt_mid : polySltNorm G 1 q_mid S_lt_a ≤ C_Slt :=
          (polySltNorm_mono zero_le_one le_rfl hqmid0 hqmid_pin.le G S_lt_a).trans hSlt
        have hSprev_mid : polySltNorm G 1 q_mid S_prev ≤ C_prev :=
          hprev G hG hvol Φ₀ ΦV S_lt_a hΦ₀ hΦV hSlt hinv_lt hdeg_lt
        have hdeg_prev : ∀ t ∈ S_prev, ∑ j : Fin (K + 1), t.derivDeg j ≤ max a M := by
          intro t ht
          have ht_inv := mem_superadiabaticSTableRow_invariants G (Φ₀.localHamiltonian Finset.univ)
            (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N a hinv_lt b' t ht
          exact (ht_inv.2.2.2.2.trans_eq ht_inv.1).trans (le_max_left a M)
        have hW := hCW G hG hvol a (b' + 1) Φ₀ ΦV S_lt_a S_prev hΦ₀ hΦV hSlt_mid hSprev_mid
          (fun t ht => (hdeg_lt t ht).trans (le_max_right a M)) hdeg_prev
        have hinv := hCinv G hG hvol Φ₀ (superadiabaticWTableStep Φ₀ ΦV N a (b' + 1) S_lt_a S_prev)
          hΦ₀
        exact hinv.trans (mul_le_mul_of_nonneg_left hW hCinv_pos.le)
  exact hrec b_row p_out hpout0 hpout_pin

private lemma polySltNorm_flatMap_le {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L) (b p : ℝ) {α : Type*} (l : List α)
    (g : α → SwitchingPoly L S K) (B : α → ℝ)
    (hg : ∀ a ∈ l, polySltNorm G b p (g a) ≤ B a) :
    polySltNorm G b p (l.flatMap g) ≤ (l.map B).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.flatMap_cons, List.map_cons, List.sum_cons, polySltNorm_append]
      exact add_le_add (hg a List.mem_cons_self)
        (ih fun x hx => hg x (List.mem_cons_of_mem a hx))

theorem polySltNorm_superadiabaticSPrefix_le.{u, v} {D N K m : ℕ} {Cvol b p Cint p_out : ℝ}
    (hCvol : 0 ≤ Cvol) (hb : 0 < b) (hCint : 0 < Cint) (hpout0 : 0 < p_out)
    (hpout_p : p_out < p) (hp1 : p ≤ 1)
    {w : ℝ → ℝ} (hw_int : MeasureTheory.Integrable w)
    (hw_decay : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∃ Cw > 0, ∀ t : ℝ, |w t| ≤ Cw * Real.exp (-|t| ^ q)) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ₀ ΦV : Interaction ℂ L S),
        sltInteractionNorm G b p Φ₀ ≤ Cint →
        sltInteractionNorm G b p ΦV ≤ Cint →
        polySltNorm G 1 p_out (superadiabaticSPrefix G Φ₀ ΦV w N K m) ≤ C := by
  have hrec : ∀ (m : ℕ) (p_out : ℝ), 0 < p_out → p_out < p →
      ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
        [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
        G.Connected → IsVolumeGrowthGraph G D Cvol →
        ∀ (Φ₀ ΦV : Interaction ℂ L S),
          sltInteractionNorm G b p Φ₀ ≤ Cint →
          sltInteractionNorm G b p ΦV ≤ Cint →
          polySltNorm G 1 p_out (superadiabaticSPrefix G Φ₀ ΦV w N K m) ≤ C := by
    intro m
    induction m with
    | zero =>
        intro q_out _ _
        refine ⟨1, zero_lt_one, fun G _ _ Φ₀ ΦV _ _ => ?_⟩
        rw [superadiabaticSPrefix_zero, polySltNorm_nil]
        exact zero_le_one
    | succ m ih =>
        intro q_out hqout0 hqout_p
        let p_in : ℝ := (q_out + p) / 2
        have hpin0 : 0 < p_in := by dsimp [p_in]; linarith
        have hqout_pin : q_out < p_in := by dsimp [p_in]; linarith
        have hpin_p : p_in < p := by dsimp [p_in]; linarith
        obtain ⟨C_prev, hCprev_pos, hprev⟩ := ih p_in hpin0 hpin_p
        by_cases hm0 : m = 0
        · subst hm0
          refine ⟨C_prev, hCprev_pos, fun G hG hvol Φ₀ ΦV hΦ₀ hΦV => ?_⟩
          rw [superadiabaticSPrefix_succ, ite_eq_left_iff.mpr fun h => absurd rfl h,
            List.append_nil]
          exact (polySltNorm_mono zero_le_one le_rfl hqout0 hqout_pin.le G _).trans
            (hprev G hG hvol Φ₀ ΦV hΦ₀ hΦV)
        · have hrow : ∀ b_row : ℕ, ∃ Cb > 0, ∀ {L : Type u} {S : Type v} [Fintype L]
              [DecidableEq L] [Nonempty L] [Fintype S] [DecidableEq S] [Nonempty S]
              (G : SimpleGraph L),
              G.Connected → IsVolumeGrowthGraph G D Cvol →
              ∀ (Φ₀ ΦV : Interaction ℂ L S),
                sltInteractionNorm G b p Φ₀ ≤ Cint →
                sltInteractionNorm G b p ΦV ≤ Cint →
                polySltNorm G 1 q_out
                  (superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
                    (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N m
                    (superadiabaticSPrefix G Φ₀ ΦV w N K m) b_row) ≤ Cb := fun b_row => by
            obtain ⟨Cb, hCb_pos, hCb⟩ := polySltNorm_superadiabaticSTableRow_le.{u, v}
              (D := D) (N := N) (M := m) (K := K) (a := m) (b_row := b_row)
              hCvol hb hCint hqout0 hqout_pin hpin_p hp1 hCprev_pos.le hw_int hw_decay
            refine ⟨Cb, hCb_pos, fun G hG hvol Φ₀ ΦV hΦ₀ hΦV => ?_⟩
            have hinv := mem_superadiabaticSPrefix G Φ₀ ΦV w N K m
            exact hCb G hG hvol Φ₀ ΦV (superadiabaticSPrefix G Φ₀ ΦV w N K m) hΦ₀ hΦV
              (hprev G hG hvol Φ₀ ΦV hΦ₀ hΦV)
              (fun t ht => ⟨(hinv t ht).2.2.2.1, (hinv t ht).2.2.2.2.1,
                (hinv t ht).2.2.2.2.2.2⟩)
              (fun t ht => (hinv t ht).2.2.2.2.2.2.trans (hinv t ht).2.1.le)
          choose B hB_pos hB using hrow
          refine ⟨C_prev + ((List.range K).map B).sum, ?_, fun G hG hvol Φ₀ ΦV hΦ₀ hΦV => ?_⟩
          · have hsum_nn : 0 ≤ ((List.range K).map B).sum :=
              List.sum_nonneg fun x hx => by
                obtain ⟨b_row, _, rfl⟩ := List.mem_map.mp hx; exact (hB_pos b_row).le
            linarith
          · rw [superadiabaticSPrefix_succ, ite_eq_right_iff.mpr fun h => absurd h hm0,
              polySltNorm_append]
            have h1 : polySltNorm G 1 q_out (superadiabaticSPrefix G Φ₀ ΦV w N K m) ≤ C_prev :=
              (polySltNorm_mono zero_le_one le_rfl hqout0 hqout_pin.le G _).trans
                (hprev G hG hvol Φ₀ ΦV hΦ₀ hΦV)
            have h2 := polySltNorm_flatMap_le G 1 q_out (List.range K)
              (fun b_row => superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
                (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N m
                (superadiabaticSPrefix G Φ₀ ΦV w N K m) b_row)
              B (fun b_row _ => hB b_row G hG hvol Φ₀ ΦV hΦ₀ hΦV)
            exact add_le_add h1 h2
  exact hrec m p_out hpout0 hpout_p

theorem polySltNorm_superadiabaticSAll_le.{u, v} {D N K : ℕ} {Cvol b p Cint p_out : ℝ}
    (hCvol : 0 ≤ Cvol) (hb : 0 < b) (hCint : 0 < Cint) (hpout0 : 0 < p_out)
    (hpout_p : p_out < p) (hp1 : p ≤ 1)
    {w : ℝ → ℝ} (hw_int : MeasureTheory.Integrable w)
    (hw_decay : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∃ Cw > 0, ∀ t : ℝ, |w t| ≤ Cw * Real.exp (-|t| ^ q)) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ₀ ΦV : Interaction ℂ L S),
        sltInteractionNorm G b p Φ₀ ≤ Cint →
        sltInteractionNorm G b p ΦV ≤ Cint →
        polySltNorm G 1 p_out (superadiabaticSAll G Φ₀ ΦV w N K) ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := polySltNorm_superadiabaticSPrefix_le.{u, v}
    (D := D) (N := N) (K := K) (m := N + 1) hCvol hb hCint hpout0 hpout_p hp1 hw_int hw_decay
  refine ⟨C, hC_pos, fun G hG hvol Φ₀ ΦV hΦ₀ hΦV => ?_⟩
  rw [superadiabaticSAll_eq]
  exact hC G hG hvol Φ₀ ΦV hΦ₀ hΦV

theorem sltInteractionNorm_superadiabaticPhiGen_le.{u, v} {D N K : ℕ} (hK : 1 ≤ K)
    {Cvol b p Cint p_out : ℝ} (hCvol : 0 ≤ Cvol) (hb : 0 < b) (hCint : 0 < Cint)
    (hpout0 : 0 < p_out) (hpout_p : p_out < p) (hp1 : p ≤ 1)
    {w : ℝ → ℝ} (hw_int : MeasureTheory.Integrable w)
    (hw_decay : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∃ Cw > 0, ∀ t : ℝ, |w t| ≤ Cw * Real.exp (-|t| ^ q)) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ₀ ΦV : Interaction ℂ L S),
        sltInteractionNorm G b p Φ₀ ≤ Cint →
        sltInteractionNorm G b p ΦV ≤ Cint →
        ∀ μ : Fin N, sltInteractionNorm G 1 p_out (superadiabaticPhiGen G Φ₀ ΦV w N K μ) ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := polySltNorm_superadiabaticSAll_le.{u, v}
    (D := D) (N := N) (K := K) hCvol hb hCint hpout0 hpout_p hp1 hw_int hw_decay
  refine ⟨C, hC_pos, fun G hG hvol Φ₀ ΦV hΦ₀ hΦV μ => ?_⟩
  rw [superadiabaticPhiGen_eq]
  have hconst := sltInteractionNorm_evalConstEtaZero_le G 1 p_out
    (superadiabaticSTable G Φ₀ ΦV w N K ((μ : ℕ) + 1) 0) 1
  have hsum : (superadiabaticSTable G Φ₀ ΦV w N K ((μ : ℕ) + 1) 0).map
      (fun t => |t.coeff| * |(1 : ℝ)| ^ t.epsDeg *
        sltInteractionNorm G 1 p_out t.interaction) =
      (superadiabaticSTable G Φ₀ ΦV w N K ((μ : ℕ) + 1) 0).map
      (fun t => |t.coeff| * sltInteractionNorm G 1 p_out t.interaction) :=
    List.map_congr_left fun t _ => by simp
  rw [hsum] at hconst
  change sltInteractionNorm G 1 p_out
      (evalConstEtaZero (superadiabaticSTable G Φ₀ ΦV w N K ((μ : ℕ) + 1) 0) 1) ≤
      polySltNorm G 1 p_out (superadiabaticSTable G Φ₀ ΦV w N K ((μ : ℕ) + 1) 0) at hconst
  have hfilt : superadiabaticSTable G Φ₀ ΦV w N K ((μ : ℕ) + 1) 0 =
      (superadiabaticSAll G Φ₀ ΦV w N K).filter
        (fun t => decide (t.epsDeg = (μ : ℕ) + 1 ∧ t.etaDeg = 0)) := by
    rw [superadiabaticSAll_eq, superadiabaticSPrefix_filter_eq,
      ite_eq_left_iff.mpr fun h => absurd ⟨Nat.succ_pos _, Nat.succ_lt_succ μ.isLt, hK⟩ h]
  refine hconst.trans ?_
  rw [hfilt]
  exact (polySltNorm_filter_le G 1 p_out _ _).trans (hC G hG hvol Φ₀ ΦV hΦ₀ hΦV)

private lemma polySltNorm_WIBuilder_le.{u, v} {D N M : ℕ} {Cvol q_out p_in C_Slt : ℝ}
    (hCvol : 0 ≤ Cvol) (hqout0 : 0 < q_out) (hqout_pin : q_out < p_in) (hpin1 : p_in ≤ 1)
    (hCSlt : 0 ≤ C_Slt) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (S_all : SwitchingPoly L S K),
        polySltNorm G 1 p_in S_all ≤ C_Slt →
        (∀ t ∈ S_all, ∑ j : Fin (K + 1), t.derivDeg j ≤ M) →
        polySltNorm G 1 q_out (superadiabaticWIBuilder N S_all
          (cleanZeroCoeff (shiftEtaPoly (derivPoly S_all)))) ≤ C := by
  have hC_step : ∀ r : ℕ, ∃ Cr > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L]
      [Nonempty L] [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (S_all : SwitchingPoly L S K),
        polySltNorm G 1 p_in S_all ≤ C_Slt →
        (∀ t ∈ S_all, ∑ j : Fin (K + 1), t.derivDeg j ≤ M) →
        polySltNorm G 1 q_out (scalePoly (((r + 1).factorial : ℝ)⁻¹)
          (iterNegICommPoly (fun _ : Fin r => S_all)
            (cleanZeroCoeff (shiftEtaPoly (derivPoly S_all))))) ≤ Cr := fun r => by
    obtain ⟨C_it, hCit_pos, hCit⟩ := polySltNorm_iterNegICommPoly_le.{u, v} (D := D)
      (k := r) hCvol zero_lt_one zero_lt_one hqout0 hqout_pin hpin1
    refine ⟨(((r + 1).factorial : ℝ)⁻¹) * (C_it * C_Slt ^ r * ((M : ℝ) * C_Slt)) + 1,
      by positivity, fun {L S} _ _ _ _ _ {K} G hG hvol S_all hS hdeg => ?_⟩
    rw [polySltNorm_scalePoly, abs_of_nonneg (by positivity)]
    have hD_bd : polySltNorm G 1 p_in (cleanZeroCoeff (shiftEtaPoly (derivPoly S_all))) ≤
        (M : ℝ) * C_Slt := by
      refine (polySltNorm_cleanZeroCoeff_le G 1 p_in _).trans ?_
      rw [polySltNorm_shiftEtaPoly]
      exact (polySltNorm_derivPoly_le G 1 p_in hdeg).trans
        (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))
    have hit := hCit G hG hvol (fun _ : Fin r => S_all)
      (cleanZeroCoeff (shiftEtaPoly (derivPoly S_all)))
    have hprod : (∏ _ : Fin r, polySltNorm G 1 p_in S_all) ≤ C_Slt ^ r := by
      calc (∏ _ : Fin r, polySltNorm G 1 p_in S_all)
          ≤ ∏ _ : Fin r, C_Slt :=
            Finset.prod_le_prod₀ (fun _ _ => polySltNorm_nonneg G _ _ _) fun _ _ => hS
        _ = C_Slt ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hit_bd : polySltNorm G 1 q_out (iterNegICommPoly (fun _ : Fin r => S_all)
        (cleanZeroCoeff (shiftEtaPoly (derivPoly S_all)))) ≤
        C_it * C_Slt ^ r * ((M : ℝ) * C_Slt) :=
      hit.trans (mul_le_mul (mul_le_mul_of_nonneg_left hprod hCit_pos.le) hD_bd
        (polySltNorm_nonneg G _ _ _) (mul_nonneg hCit_pos.le (pow_nonneg hCSlt _)))
    have h_mul := mul_le_mul_of_nonneg_left hit_bd
      (by positivity : 0 ≤ ((r + 1).factorial : ℝ)⁻¹)
    linarith
  choose B hB_pos hB using hC_step
  refine ⟨1 + ((List.range N).map B).sum, ?_, fun G hG hvol S_all hS hdeg => ?_⟩
  · have hsum_nn : 0 ≤ ((List.range N).map B).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx; exact (hB_pos r).le
    linarith
  · rw [superadiabaticWIBuilder_eq]
    refine (polySltNorm_flatten_map_le G 1 q_out (List.range N) _ B fun r _ =>
      hB r G hG hvol S_all hS hdeg).trans ?_
    linarith

theorem polySltNorm_superadiabaticWAll_le.{u, v} {D N K : ℕ} {Cvol b p Cint p_out : ℝ}
    (hCvol : 0 ≤ Cvol) (hb : 0 < b) (hCint : 0 < Cint) (hpout0 : 0 < p_out)
    (hpout_p : p_out < p) (hp1 : p ≤ 1)
    {w : ℝ → ℝ} (hw_int : MeasureTheory.Integrable w)
    (hw_decay : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∃ Cw > 0, ∀ t : ℝ, |w t| ≤ Cw * Real.exp (-|t| ^ q)) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ₀ ΦV : Interaction ℂ L S),
        sltInteractionNorm G b p Φ₀ ≤ Cint →
        sltInteractionNorm G b p ΦV ≤ Cint →
        polySltNorm G 1 p_out (superadiabaticWAll G Φ₀ ΦV w N K) ≤ C := by
  let p_mid : ℝ := (p_out + p) / 2
  have hpmid0 : 0 < p_mid := by dsimp [p_mid]; linarith
  have hpout_mid : p_out < p_mid := by dsimp [p_mid]; linarith
  have hpmid_p : p_mid < p := by dsimp [p_mid]; linarith
  obtain ⟨C_S, hCS_pos, hCS⟩ := polySltNorm_superadiabaticSAll_le.{u, v}
    (D := D) (N := N) (K := K) hCvol hb hCint hpmid0 hpmid_p hp1 hw_int hw_decay
  obtain ⟨C_H0, hCH0_pos, hCH0⟩ := polySltNorm_WH0Builder_le.{u, v}
    (D := D) (N := N) hCvol hb hCint hpout0 hpout_mid hpmid_p hp1 hCS_pos.le
  obtain ⟨C_V, hCV_pos, hCV⟩ := polySltNorm_WVBuilder_le.{u, v}
    (D := D) (N := N) hCvol hb hCint hpout0 hpout_mid hpmid_p hp1 hCS_pos.le
  obtain ⟨C_I, hCI_pos, hCI⟩ := polySltNorm_WIBuilder_le.{u, v}
    (D := D) (N := N) (M := N) hCvol hpout0 hpout_mid (hpmid_p.le.trans hp1) hCS_pos.le
  refine ⟨C_H0 + C_V + C_I, by positivity, fun G hG hvol Φ₀ ΦV hΦ₀ hΦV => ?_⟩
  rw [superadiabaticWAll_eq, polySltNorm_append, polySltNorm_append]
  have hS := hCS G hG hvol Φ₀ ΦV hΦ₀ hΦV
  have hdeg : ∀ t ∈ superadiabaticSAll G Φ₀ ΦV w N K, ∑ j : Fin (K + 1), t.derivDeg j ≤ N :=
    fun t ht => (mem_superadiabaticSAll G Φ₀ ΦV w N K t ht).2.2.2.2.2.2.trans
      (mem_superadiabaticSAll G Φ₀ ΦV w N K t ht).2.1
  exact add_le_add (add_le_add (hCH0 G hG hvol Φ₀ _ hΦ₀ hS) (hCV G hG hvol ΦV _ hΦV hS))
    (hCI G hG hvol _ hS hdeg)

theorem sltInteractionNorm_evalInterPoly_deg_le {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L) (b p_out : ℝ)
    {P : SwitchingPoly L S K} {f : ℝ → ℝ} {ε η u Mf : ℝ} {d_min e_min D_max : ℕ}
    (hd : ∀ t ∈ P, d_min ≤ t.epsDeg) (he : ∀ t ∈ P, e_min ≤ t.etaDeg)
    (hD : ∀ t ∈ P, ∑ j : Fin (K + 1), t.derivDeg j ≤ D_max)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hMf : 1 ≤ Mf)
    (hf_bd : ∀ t ∈ P, ∀ j : Fin (K + 1), ‖iteratedDeriv (j : ℕ) f u‖ ≤ Mf) :
    sltInteractionNorm G b p_out (evalInterPoly P f ε η u) ≤
      ε ^ d_min * η ^ e_min * Mf ^ D_max * polySltNorm G b p_out P := by
  refine (sltInteractionNorm_evalInterPoly_le G b p_out P f ε η u Mf hf_bd).trans ?_
  have hMf_nn : 0 ≤ Mf := zero_le_one.trans hMf
  induction P with
  | nil => simp
  | cons t ts ih =>
      have ht_d := hd t List.mem_cons_self
      have ht_e := he t List.mem_cons_self
      have ht_D := hD t List.mem_cons_self
      have hts := ih (fun s hs => hd s (List.mem_cons_of_mem t hs))
        (fun s hs => he s (List.mem_cons_of_mem t hs))
        (fun s hs => hD s (List.mem_cons_of_mem t hs))
        (fun s hs => hf_bd s (List.mem_cons_of_mem t hs))
      have hterm : |t.coeff| * |ε| ^ t.epsDeg * |η| ^ t.etaDeg *
            Mf ^ (∑ j : Fin (K + 1), t.derivDeg j) *
            sltInteractionNorm G b p_out t.interaction ≤
          ε ^ d_min * η ^ e_min * Mf ^ D_max *
            (|t.coeff| * sltInteractionNorm G b p_out t.interaction) := by
        rw [abs_of_nonneg hε.1, abs_of_nonneg hη.1]
        have hε_le : ε ^ t.epsDeg ≤ ε ^ d_min := pow_le_pow_of_le_one hε.1 hε.2 ht_d
        have hη_le : η ^ t.etaDeg ≤ η ^ e_min := pow_le_pow_of_le_one hη.1 hη.2 ht_e
        have hM_le : Mf ^ (∑ j : Fin (K + 1), t.derivDeg j) ≤ Mf ^ D_max :=
          pow_le_pow_right₀ hMf ht_D
        have hprod : ε ^ t.epsDeg * η ^ t.etaDeg * Mf ^ (∑ j : Fin (K + 1), t.derivDeg j) ≤
            ε ^ d_min * η ^ e_min * Mf ^ D_max :=
          mul_le_mul (mul_le_mul hε_le hη_le (pow_nonneg hη.1 _) (pow_nonneg hε.1 _)) hM_le
            (pow_nonneg hMf_nn _) (mul_nonneg (pow_nonneg hε.1 _) (pow_nonneg hη.1 _))
        calc |t.coeff| * ε ^ t.epsDeg * η ^ t.etaDeg *
              Mf ^ (∑ j : Fin (K + 1), t.derivDeg j) *
              sltInteractionNorm G b p_out t.interaction
            = (ε ^ t.epsDeg * η ^ t.etaDeg * Mf ^ (∑ j : Fin (K + 1), t.derivDeg j)) *
                (|t.coeff| * sltInteractionNorm G b p_out t.interaction) := by ring
          _ ≤ (ε ^ d_min * η ^ e_min * Mf ^ D_max) *
                (|t.coeff| * sltInteractionNorm G b p_out t.interaction) :=
              mul_le_mul_of_nonneg_right hprod
                (mul_nonneg (abs_nonneg _) (sltInteractionNorm_nonneg G b p_out _))
      rw [List.map_cons, List.sum_cons, polySltNorm_cons, mul_add]
      exact add_le_add hterm hts

theorem sltInteractionNorm_evalInterPoly_superadiabaticSAll_le.{u, v}
    {D N K : ℕ} {Cvol b p Cint p_out Cswitch : ℝ}
    (hCvol : 0 ≤ Cvol) (hb : 0 < b) (hCint : 0 < Cint) (hpout0 : 0 < p_out)
    (hpout_p : p_out < p) (hp1 : p ≤ 1) (hCswitch : 0 ≤ Cswitch)
    {w : ℝ → ℝ} (hw_int : MeasureTheory.Integrable w)
    (hw_decay : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∃ Cw > 0, ∀ t : ℝ, |w t| ≤ Cw * Real.exp (-|t| ^ q)) :
    ∃ C_S > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ₀ ΦV : Interaction ℂ L S) (f : ℝ → ℝ) (ε η u : ℝ),
        sltInteractionNorm G b p Φ₀ ≤ Cint →
        sltInteractionNorm G b p ΦV ≤ Cint →
        (∀ j : ℕ, j ≤ K → ‖iteratedDeriv j f u‖ ≤ Cswitch) →
        ε ∈ Set.Icc (0 : ℝ) 1 →
        η ∈ Set.Icc (0 : ℝ) 1 →
        sltInteractionNorm G 1 p_out
          (evalInterPoly (superadiabaticSAll G Φ₀ ΦV w N K) f ε η u) ≤ C_S := by
  obtain ⟨C_poly, hCpoly_pos, hCpoly⟩ := polySltNorm_superadiabaticSAll_le.{u, v}
    (D := D) (N := N) (K := K) hCvol hb hCint hpout0 hpout_p hp1 hw_int hw_decay
  let Mf : ℝ := 1 + Cswitch
  have hMf_ge : 1 ≤ Mf := le_add_of_nonneg_right hCswitch
  have hCswitch_le : Cswitch ≤ Mf := le_add_of_nonneg_left zero_le_one
  have hMf_pos : 0 < Mf := zero_lt_one.trans_le hMf_ge
  refine ⟨Mf ^ N * C_poly, mul_pos (pow_pos hMf_pos N) hCpoly_pos,
    fun G hG hvol Φ₀ ΦV f ε η u hΦ₀ hΦV hf_bd hε hη => ?_⟩
  have hS_inv := mem_superadiabaticSAll G Φ₀ ΦV w N K
  have hdeg := sltInteractionNorm_evalInterPoly_deg_le G 1 p_out
    (P := superadiabaticSAll G Φ₀ ΦV w N K) (f := f) (ε := ε) (η := η) (u := u) (Mf := Mf)
    (d_min := 0) (e_min := 0) (D_max := N)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    (fun t ht => (hS_inv t ht).2.2.2.2.2.2.trans (hS_inv t ht).2.1)
    hε hη hMf_ge fun _ _ j => (hf_bd j (Nat.le_of_lt_succ j.isLt)).trans hCswitch_le
  simp only [pow_zero, one_mul] at hdeg
  exact hdeg.trans (mul_le_mul_of_nonneg_left (hCpoly G hG hvol Φ₀ ΦV hΦ₀ hΦV)
    (pow_nonneg hMf_pos.le N))

end SuperadiabaticTableSltBounds

end PaperLib.QuantumSpin

end
