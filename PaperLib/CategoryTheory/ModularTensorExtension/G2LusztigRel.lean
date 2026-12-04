module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2LusztigPow

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Lusztig Divided-Power Relations, Tensor Splitting, and Lucas Dominance

This module establishes the Lusztig divided-power commutation formula
`divPowE_comp_divPowF_single`, the tensor-splitting formulas `divPowE_split` and `divPowF_split`
across `g2SplitEquiv`, and the Lucas dominance theorem `isLusSingular_dominant_at_rootOfUnity` for
Lusztig-singular vectors at the level-$k$ root of unity $v_0 = e^{\pi i / (3(k + 4))}$.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section LusztigRel

open scoped LaurentPolynomial

variable {F : Type*} [Field F]

private lemma laurentQuantumInteger_quad (x y z : ℤ) :
    TauCeti.laurentQuantumInteger x * TauCeti.laurentQuantumInteger y +
      TauCeti.laurentQuantumInteger z * TauCeti.laurentQuantumInteger (x + y + z) =
    TauCeti.laurentQuantumInteger (x + z) * TauCeti.laurentQuantumInteger (y + z) := by
  have hne : ((LaurentPolynomial.T (1 : ℤ) - LaurentPolynomial.T (-1) :
      LaurentPolynomial ℤ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (LaurentPolynomial.T_sub_T_ne_zero (by decide))
  refine mul_left_cancel₀ hne ?_
  have h1 := TauCeti.T_sub_T_neg_mul_laurentQuantumInteger x
  have h2 := TauCeti.T_sub_T_neg_mul_laurentQuantumInteger y
  have h3 := TauCeti.T_sub_T_neg_mul_laurentQuantumInteger z
  have h4 := TauCeti.T_sub_T_neg_mul_laurentQuantumInteger (x + y + z)
  have h5 := TauCeti.T_sub_T_neg_mul_laurentQuantumInteger (x + z)
  have h6 := TauCeti.T_sub_T_neg_mul_laurentQuantumInteger (y + z)
  have hL : (LaurentPolynomial.T (1 : ℤ) - LaurentPolynomial.T (-1)) ^ 2 *
      (TauCeti.laurentQuantumInteger x * TauCeti.laurentQuantumInteger y +
        TauCeti.laurentQuantumInteger z * TauCeti.laurentQuantumInteger (x + y + z)) =
      (LaurentPolynomial.T x - LaurentPolynomial.T (-x)) *
        (LaurentPolynomial.T y - LaurentPolynomial.T (-y)) +
      (LaurentPolynomial.T z - LaurentPolynomial.T (-z)) *
        (LaurentPolynomial.T (x + y + z) - LaurentPolynomial.T (-(x + y + z))) := by
    rw [← h1, ← h2, ← h3, ← h4]; ring
  have hR : (LaurentPolynomial.T (1 : ℤ) - LaurentPolynomial.T (-1)) ^ 2 *
      (TauCeti.laurentQuantumInteger (x + z) * TauCeti.laurentQuantumInteger (y + z)) =
      (LaurentPolynomial.T (x + z) - LaurentPolynomial.T (-(x + z))) *
        (LaurentPolynomial.T (y + z) - LaurentPolynomial.T (-(y + z))) := by
    rw [← h5, ← h6]; ring
  rw [hL, hR]
  simp only [sub_mul, mul_sub, ← LaurentPolynomial.T_add]
  ring_nf

private lemma signedBinomial_comm_step (A : ℤ) (k u : ℕ) :
    TauCeti.signedLaurentQuantumBinomial A (u + 1) *
        TauCeti.laurentQuantumInteger ((k : ℤ) - (u + 1 : ℕ)) +
      TauCeti.signedLaurentQuantumBinomial A u *
        TauCeti.laurentQuantumInteger (A + (k : ℤ) - u) =
    TauCeti.laurentQuantumInteger k *
      TauCeti.signedLaurentQuantumBinomial (A + 1) (u + 1) := by
  refine mul_right_cancel₀ (TauCeti.laurentQuantumFactorial_ne_zero (u + 1)) ?_
  have h1 := TauCeti.signedLaurentQuantumBinomial_mul_laurentQuantumFactorial A (u + 1)
  have h2 := TauCeti.signedLaurentQuantumBinomial_mul_laurentQuantumFactorial A u
  have h3 := TauCeti.signedLaurentQuantumBinomial_mul_laurentQuantumFactorial (A + 1) (u + 1)
  rw [Finset.prod_range_succ] at h1
  have h3' : ∏ j ∈ Finset.range (u + 1), TauCeti.laurentQuantumInteger (A + 1 - j) =
      (∏ j ∈ Finset.range u, TauCeti.laurentQuantumInteger (A - j)) *
        TauCeti.laurentQuantumInteger (A + 1) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_add_one, Nat.cast_zero, sub_zero, add_sub_add_right_eq_sub]
  rw [h3'] at h3
  have hquad := laurentQuantumInteger_quad (A - u) ((k : ℤ) - (u + 1 : ℕ)) (u + 1 : ℕ)
  rw [show A - u + ((k : ℤ) - (u + 1 : ℕ)) + (u + 1 : ℕ) = A + (k : ℤ) - u by push_cast; ring,
    show A - u + (u + 1 : ℕ) = A + 1 by push_cast; ring,
    show (k : ℤ) - (u + 1 : ℕ) + (u + 1 : ℕ) = k by push_cast; ring] at hquad
  have hfac : TauCeti.laurentQuantumFactorial (u + 1) =
      TauCeti.laurentQuantumFactorial u * TauCeti.laurentQuantumInteger ((u + 1 : ℕ) : ℤ) := by
    rw [TauCeti.laurentQuantumFactorial_succ, Nat.cast_add_one]
  linear_combination TauCeti.laurentQuantumInteger ((k : ℤ) - (u + 1 : ℕ)) * h1 +
    TauCeti.laurentQuantumInteger (A + (k : ℤ) - u) *
      TauCeti.laurentQuantumInteger ((u + 1 : ℕ) : ℤ) * h2 +
    TauCeti.signedLaurentQuantumBinomial A u *
      TauCeti.laurentQuantumInteger (A + (k : ℤ) - u) * hfac -
    TauCeti.laurentQuantumInteger k * h3 +
    (∏ j ∈ Finset.range u, TauCeti.laurentQuantumInteger (A - j)) * hquad

private lemma divPowE_one_comp_divPowF_hom_rat (n : ℕ) (i : Fin 2) (μ : ℤ × ℤ)
    (x : g2FundPowIdx n → RatFunc ℂ) (hx : ∀ p, x p ≠ 0 → g2PowWt p = μ) :
    ∀ s : ℕ,
      g2PowActE g2RatParam n i (divPowF g2RatParam n i s x) =
        divPowF g2RatParam n i s (g2PowActE g2RatParam n i x) +
          if s = 0 then 0 else
            TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
              (TauCeti.laurentQuantumInteger (g2WtCoord i μ + 1 - s)) •
              divPowF g2RatParam n i (s - 1) x := by
  have hbase : ∀ (ν : ℤ × ℤ) (y : g2FundPowIdx n → RatFunc ℂ),
      (∀ p, y p ≠ 0 → g2PowWt p = ν) →
      g2PowActE g2RatParam n i (g2PowActF g2RatParam n i y) =
        g2PowActF g2RatParam n i (g2PowActE g2RatParam n i y) +
          TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
            (TauCeti.laurentQuantumInteger (g2WtCoord i ν)) • y := by
    intro ν y hy
    have hcomm := (g2Pow_spec g2RatParam_valid g2RatParam_sq_add_one_ne_zero n).2.2.1 i i
    simp only [↓reduceIte] at hcomm
    have happ := congrArg (fun L ↦ L y) hcomm
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at happ
    have hdiag : (((g2Denom g2RatParam i)⁻¹ •
        (diagEnd (fun a ↦ (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 (g2PowWt a) (g2SimpleRoot i)) -
          diagEnd (fun a ↦ (g2RatParam : RatFunc ℂ) ^
            (-g2WeightForm3 (g2PowWt a) (g2SimpleRoot i))))) :
        Module.End (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ)) y =
        TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
          (TauCeti.laurentQuantumInteger (g2WtCoord i ν)) • y := by
      funext a
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, diagEnd_apply]
      by_cases hya : y a = 0
      · simp [hya]
      · rw [hy a hya, ← sub_mul, ← mul_assoc, zpow_g2WeightForm3_simpleRoot,
          g2WeightForm3_simpleRoot_eq, ← mul_neg, zpow_mul, zpow_natCast, ← qUnit_val]
        congr 1
        have hden : g2Denom g2RatParam i =
            (qUnit g2RatParam i : RatFunc ℂ) - (qUnit g2RatParam i : RatFunc ℂ)⁻¹ := by
          change (g2RatParam : RatFunc ℂ) ^ (g2Deg i : ℤ) -
            (g2RatParam : RatFunc ℂ) ^ (-(g2Deg i : ℤ)) = _
          rw [zpow_neg, zpow_natCast, ← qUnit_val]
        have hq : (qUnit g2RatParam i : RatFunc ℂ) - (qUnit g2RatParam i : RatFunc ℂ)⁻¹ ≠ 0 := by
          rw [← hden]; exact g2RatParam_valid.denom_ne_zero i
        have hmul := congrArg (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i))
          (TauCeti.T_sub_T_neg_mul_laurentQuantumInteger (g2WtCoord i ν))
        simp only [map_mul, map_sub, TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val,
          zpow_one, zpow_neg_one, Units.val_inv_eq_inv_val] at hmul
        rw [hden, inv_mul_eq_iff_eq_mul₀ hq]
        exact hmul.symm
    rw [LinearMap.smul_apply, LinearMap.sub_apply] at hdiag
    rw [hdiag] at happ
    exact eq_add_of_sub_eq' happ
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    have hnz := laurentEval_qUnit_quantumInteger_ne_zero i (by positivity : ((s + 1 : ℕ) : ℤ) ≠ 0)
    refine smul_right_injective _ hnz ?_
    dsimp only
    have hstep : ∀ y : g2FundPowIdx n → RatFunc ℂ,
        TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
          (TauCeti.laurentQuantumInteger ((s + 1 : ℕ) : ℤ)) • divPowF g2RatParam n i (s + 1) y =
        g2PowActF g2RatParam n i (divPowF g2RatParam n i s y) := by
      intro y
      have h := congrArg (fun L ↦ L y) (divPowF_comp_divPowF g2RatParam n i 1 s)
      rw [LinearMap.comp_apply, LinearMap.smul_apply, divPowF_one, add_comm 1 s,
        TauCeti.laurentQuantumBinomial_one_right] at h
      exact h.symm
    have hwt : ∀ p, divPowF g2RatParam n i s x p ≠ 0 →
        g2PowWt p = μ - (s : ℤ) • g2SimpleRoot i := by
      intro p hp
      have hexp : x = ∑ b : g2FundPowIdx n, x b • Pi.single b 1 := by
        funext b; simp [Pi.single_apply]
      rw [hexp, map_sum, Finset.sum_apply] at hp
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      rw [map_smul, Pi.smul_apply, smul_eq_mul] at hb
      have hxb : x b ≠ 0 := left_ne_zero_of_mul hb
      have hFb : divPowF g2RatParam n i s (Pi.single b 1) p ≠ 0 := right_ne_zero_of_mul hb
      rw [divPowF_wt g2RatParam i n s p b hFb, hx b hxb]
    rw [← map_smul, hstep, hbase _ _ hwt, ih, map_add, ← hstep]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, smul_add]
    rw [add_assoc]
    congr 1
    by_cases hs : s = 0
    · subst hs
      simp only [↓reduceIte, map_zero, zero_add, Nat.cast_zero, zero_smul, sub_zero,
        Nat.cast_one, add_sub_cancel_right, smul_smul, TauCeti.laurentQuantumInteger_one,
        map_one, one_mul]
    · simp only [hs, ↓reduceIte, map_smul]
      have hs1 : (s - 1) + 1 = s := Nat.sub_add_cancel (Nat.pos_of_ne_zero hs)
      have hFprev : g2PowActF g2RatParam n i (divPowF g2RatParam n i (s - 1) x) =
          TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i) (TauCeti.laurentQuantumInteger s) •
            divPowF g2RatParam n i s x := by
        have h := congrArg (fun L ↦ L x) (divPowF_comp_divPowF g2RatParam n i 1 (s - 1))
        rw [LinearMap.comp_apply, LinearMap.smul_apply, divPowF_one, add_comm 1 (s - 1), hs1,
          TauCeti.laurentQuantumBinomial_one_right] at h
        exact h
      rw [hFprev, smul_smul, ← add_smul, smul_smul, g2WtCoord_sub, g2WtCoord_zsmul,
        g2WtCoord_simpleRoot]
      congr 1
      have hq := congrArg (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i))
        (laurentQuantumInteger_quad (g2WtCoord i μ - 2 * s) 1 s)
      rw [show g2WtCoord i μ - 2 * (s : ℤ) + 1 + (s : ℤ) = g2WtCoord i μ + 1 - s by ring,
        show g2WtCoord i μ - 2 * (s : ℤ) + (s : ℤ) = g2WtCoord i μ - s by ring,
        show (1 : ℤ) + (s : ℤ) = ((s + 1 : ℕ) : ℤ) by push_cast; ring,
        TauCeti.laurentQuantumInteger_one] at hq
      simp only [map_add, map_mul, map_one, mul_comm] at hq ⊢
      rw [show g2WtCoord i μ + 1 - ((s + 1 : ℕ) : ℤ) = g2WtCoord i μ - s by push_cast; ring]
      linear_combination hq

private lemma divPowE_comp_divPowF_hom_rat (n : ℕ) (i : Fin 2) (μ : ℤ × ℤ)
    (x : g2FundPowIdx n → RatFunc ℂ) (hx : ∀ p, x p ≠ 0 → g2PowWt p = μ) (s : ℕ) :
    ∀ r : ℕ,
      divPowE g2RatParam n i r (divPowF g2RatParam n i s x) =
        ∑ t ∈ Finset.range (min r s + 1),
          TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
            (TauCeti.signedLaurentQuantumBinomial (g2WtCoord i μ + r - s) t) •
            divPowF g2RatParam n i (s - t) (divPowE g2RatParam n i (r - t) x) := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have hnz := laurentEval_qUnit_quantumInteger_ne_zero i (by positivity : ((r + 1 : ℕ) : ℤ) ≠ 0)
    refine smul_right_injective _ hnz ?_
    dsimp only
    have hEstep : ∀ (k : ℕ) (y : g2FundPowIdx n → RatFunc ℂ),
        TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
          (TauCeti.laurentQuantumInteger ((k + 1 : ℕ) : ℤ)) • divPowE g2RatParam n i (k + 1) y =
        g2PowActE g2RatParam n i (divPowE g2RatParam n i k y) := by
      intro k y
      have h := congrArg (fun L ↦ L y) (divPowE_comp_divPowE g2RatParam n i 1 k)
      rw [LinearMap.comp_apply, LinearMap.smul_apply, divPowE_one, add_comm 1 k,
        TauCeti.laurentQuantumBinomial_one_right] at h
      exact h.symm
    rw [hEstep r, ih, map_sum, Finset.smul_sum]
    have hterm : ∀ t ∈ Finset.range (min r s + 1),
        g2PowActE g2RatParam n i
          (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
            (TauCeti.signedLaurentQuantumBinomial (g2WtCoord i μ + r - s) t) •
            divPowF g2RatParam n i (s - t) (divPowE g2RatParam n i (r - t) x)) =
        (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
          (TauCeti.signedLaurentQuantumBinomial (g2WtCoord i μ + r - s) t) *
          TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
            (TauCeti.laurentQuantumInteger (r + 1 - t))) •
          divPowF g2RatParam n i (s - t) (divPowE g2RatParam n i (r + 1 - t) x) +
        (if t < s then
          (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
            (TauCeti.signedLaurentQuantumBinomial (g2WtCoord i μ + r - s) t) *
            TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
              (TauCeti.laurentQuantumInteger (g2WtCoord i μ + 2 * r - s - t + 1))) •
            divPowF g2RatParam n i (s - (t + 1)) (divPowE g2RatParam n i (r - t) x)
        else 0) := by
      intro t ht
      have htr : t ≤ r := by have := Finset.mem_range.mp ht; omega
      have hwt : ∀ p, divPowE g2RatParam n i (r - t) x p ≠ 0 →
          g2PowWt p = μ + ((r - t : ℕ) : ℤ) • g2SimpleRoot i := by
        intro p hp
        have hexp : x = ∑ b : g2FundPowIdx n, x b • Pi.single b 1 := by
          funext b; simp [Pi.single_apply]
        rw [hexp, map_sum, Finset.sum_apply] at hp
        obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
        rw [map_smul, Pi.smul_apply, smul_eq_mul] at hb
        rw [divPowE_wt g2RatParam i n (r - t) p b (right_ne_zero_of_mul hb),
          hx b (left_ne_zero_of_mul hb)]
      rw [map_smul, divPowE_one_comp_divPowF_hom_rat n i _ _ hwt (s - t), smul_add,
        ← hEstep (r - t) x, map_smul, smul_smul, show r - t + 1 = r + 1 - t by omega]
      congr 1
      · rw [show ((r + 1 - t : ℕ) : ℤ) = (r : ℤ) + 1 - (t : ℤ) by omega]
      · by_cases hts : t < s
        · have hne : s - t ≠ 0 := by omega
          simp only [hts, hne, ↓reduceIte, smul_smul, g2WtCoord_add, g2WtCoord_zsmul,
            g2WtCoord_simpleRoot]
          rw [show g2WtCoord i μ + ((r - t : ℕ) : ℤ) * 2 + 1 - ((s - t : ℕ) : ℤ) =
              g2WtCoord i μ + 2 * (r : ℤ) - (s : ℤ) - (t : ℤ) + 1 by omega,
            show s - t - 1 = s - (t + 1) by omega]
        · have h0 : s - t = 0 := by omega
          simp [hts, h0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    let f (u : ℕ) : g2FundPowIdx n → RatFunc ℂ :=
      divPowF g2RatParam n i (s - u) (divPowE g2RatParam n i (r + 1 - u) x)
    let cA (u : ℕ) : RatFunc ℂ :=
      TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
        (TauCeti.signedLaurentQuantumBinomial (g2WtCoord i μ + r - s) u *
          TauCeti.laurentQuantumInteger ((r + 1 : ℕ) - (u : ℤ)))
    let cB (u : ℕ) : RatFunc ℂ :=
      TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
        (TauCeti.signedLaurentQuantumBinomial (g2WtCoord i μ + r - s) u *
          TauCeti.laurentQuantumInteger (g2WtCoord i μ + 2 * r - s - u + 1))
    let cR (u : ℕ) : RatFunc ℂ :=
      TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
        (TauCeti.laurentQuantumInteger (r + 1) *
          TauCeti.signedLaurentQuantumBinomial (g2WtCoord i μ + (r + 1 : ℕ) - s) u)
    have hsum1 : ∑ t ∈ Finset.range (min r s + 1),
        (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
          (TauCeti.signedLaurentQuantumBinomial (g2WtCoord i μ + r - s) t) *
          TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
            (TauCeti.laurentQuantumInteger (r + 1 - t))) • f t =
        ∑ u ∈ Finset.range (min (r + 1) s + 1), cA u • f u := by
      rcases le_or_gt (r + 1) s with hle | hgt
      · rw [min_eq_left (by omega : r ≤ s), min_eq_left hle]
        conv_rhs => rw [Finset.sum_range_succ]
        have hlast : cA (r + 1) = 0 := by
          simp [cA, sub_self, TauCeti.laurentQuantumInteger_zero]
        rw [hlast, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [cA, map_mul, Nat.cast_add_one]
      · rw [min_eq_right (by omega : s ≤ r), min_eq_right (by omega : s ≤ r + 1)]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [cA, map_mul, Nat.cast_add_one]
    have hsum2 : ∑ t ∈ Finset.range (min r s + 1),
        (if t < s then
          (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
            (TauCeti.signedLaurentQuantumBinomial (g2WtCoord i μ + r - s) t) *
            TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
              (TauCeti.laurentQuantumInteger (g2WtCoord i μ + 2 * r - s - t + 1))) •
            divPowF g2RatParam n i (s - (t + 1)) (divPowE g2RatParam n i (r - t) x)
        else 0) =
        ∑ u ∈ Finset.range (min (r + 1) s + 1), if u = 0 then 0 else cB (u - 1) • f u := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      rcases eq_or_ne s 0 with rfl | hs0
      · simp
      · rcases le_or_gt (r + 1) s with hle | hgt
        · rw [min_eq_left (by omega : r ≤ s), min_eq_left hle]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hts : t < s := by have := Finset.mem_range.mp ht; omega
          simp only [hts, ↓reduceIte, cB, f, map_mul, Nat.add_sub_add_right]
        · rw [min_eq_right (by omega : s ≤ r), min_eq_right (by omega : s ≤ r + 1),
            Finset.sum_range_succ]
          simp only [lt_self_iff_false, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hts : t < s := Finset.mem_range.mp ht
          simp only [hts, ↓reduceIte, cB, f, map_mul, Nat.add_sub_add_right]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_smul]
    change cA u • f u + (if u = 0 then 0 else cB (u - 1) • f u) = _
    cases u with
    | zero =>
      simp only [↓reduceIte, add_zero, cA, f, Nat.cast_zero, sub_zero,
        TauCeti.signedLaurentQuantumBinomial_zero_right, map_mul, map_one, one_mul, mul_one]
    | succ u =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← add_smul]
      congr 1
      have hstep := congrArg (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i))
        (signedBinomial_comm_step (g2WtCoord i μ + r - s) (r + 1) u)
      simp only [map_add, map_mul] at hstep
      have hA1 : g2WtCoord i μ + (r : ℤ) - (s : ℤ) + 1 =
          g2WtCoord i μ + ((r + 1 : ℕ) : ℤ) - (s : ℤ) := by push_cast; ring
      have hB1 : g2WtCoord i μ + (r : ℤ) - (s : ℤ) + ((r + 1 : ℕ) : ℤ) - (u : ℤ) =
          g2WtCoord i μ + 2 * (r : ℤ) - (s : ℤ) - (u : ℤ) + 1 := by push_cast; ring
      rw [hA1, hB1] at hstep
      simpa only [cA, cB, map_mul] using hstep

/-- **Lusztig divided-power commutation formula** on every basis vector of $P_n$, over an
arbitrary field `F` and unit `v : Fˣ`. -/
theorem divPowE_comp_divPowF_single [Algebra ℤ F] (v : Fˣ) (n : ℕ) (i : Fin 2) (r s : ℕ)
    (p : g2FundPowIdx n) :
    divPowE v n i r (divPowF v n i s (Pi.single p 1)) =
      ∑ t ∈ Finset.range (min r s + 1),
        TauCeti.laurentEval (R := ℤ) (qUnit v i)
          (TauCeti.signedLaurentQuantumBinomial (g2WtCoord i (g2PowWt p) + r - s) t) •
          divPowF v n i (s - t) (divPowE v n i (r - t) (Pi.single p 1)) := by
  have hRat : ∀ q : g2FundPowIdx n,
      (divPowE g2RatParam n i r ∘ₗ divPowF g2RatParam n i s) (Pi.single p 1) q =
        (∑ t ∈ Finset.range (min r s + 1),
          TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
            (TauCeti.signedLaurentQuantumBinomial (g2WtCoord i (g2PowWt p) + r - s) t) •
            (divPowF g2RatParam n i (s - t) ∘ₗ divPowE g2RatParam n i (r - t)))
          (Pi.single p 1) q := by
    intro q
    have hx : ∀ a : g2FundPowIdx n,
        (Pi.single p (1 : RatFunc ℂ) : g2FundPowIdx n → RatFunc ℂ) a ≠ 0 →
          g2PowWt a = g2PowWt p := by
      intro a ha
      have : a = p := by by_contra hne; exact ha (Pi.single_eq_of_ne hne _)
      rw [this]
    have h := congrFun (divPowE_comp_divPowF_hom_rat n i (g2PowWt p) (Pi.single p 1) hx s r) q
    simpa only [LinearMap.comp_apply, LinearMap.sum_apply, Finset.sum_apply,
      LinearMap.smul_apply, Pi.smul_apply] using h
  let L_rat : Module.End (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ) :=
    divPowE g2RatParam n i r ∘ₗ divPowF g2RatParam n i s
  let term_rat (t : ℕ) : Module.End (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ) :=
    TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
      (TauCeti.signedLaurentQuantumBinomial (g2WtCoord i (g2PowWt p) + r - s) t) •
      (divPowF g2RatParam n i (s - t) ∘ₗ divPowE g2RatParam n i (r - t))
  let R_rat : Module.End (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ) :=
    ∑ t ∈ Finset.range (min r s + 1), term_rat t
  have hE_rat := divPowE_laurent g2RatParam i n r
  have hF_rat := divPowF_laurent g2RatParam i n s
  have hL : HasMatEntries (laurentSubring g2RatParam) L_rat := hE_rat.comp hF_rat
  have hterm (t : ℕ) : HasMatEntries (laurentSubring g2RatParam) (term_rat t) :=
    ((divPowF_laurent g2RatParam i n (s - t)).comp (divPowE_laurent g2RatParam i n (r - t))).smul
      (mem_laurentSubring_laurentEval_qUnit g2RatParam i _)
  have hR : HasMatEntries (laurentSubring g2RatParam) R_rat :=
    hasMatEntries_finset_sum _ term_rat fun t _ ↦ hterm t
  funext q
  have hEntry : mapMat (laurentSpec v) L_rat hL (Pi.single p 1) q =
      mapMat (laurentSpec v) R_rat hR (Pi.single p 1) q := by
    rw [mapMat_single, mapMat_single]
    congr 1; exact Subtype.ext (hRat q)
  have hLspec : mapMat (laurentSpec v) L_rat hL = divPowE v n i r ∘ₗ divPowF v n i s := by
    rw [mapMat_comp (laurentSpec v) hE_rat hF_rat,
      mapMat_divPowE (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
        (laurentSpec_v v) i n r hE_rat,
      mapMat_divPowF (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
        (laurentSpec_v v) i n s hF_rat]
  rw [hLspec, LinearMap.comp_apply] at hEntry
  rw [hEntry, mapMat_single]
  have hsum : (⟨R_rat (Pi.single p 1) q, hR p q⟩ : laurentSubring g2RatParam) =
      ∑ t ∈ Finset.range (min r s + 1), ⟨term_rat t (Pi.single p 1) q, hterm t p q⟩ := by
    apply Subtype.ext
    change (∑ t ∈ Finset.range (min r s + 1), term_rat t) (Pi.single p 1) q =
      (laurentSubring g2RatParam).subtype
        (∑ t ∈ Finset.range (min r s + 1), ⟨term_rat t (Pi.single p 1) q, hterm t p q⟩)
    rw [LinearMap.sum_apply, Finset.sum_apply, map_sum]; rfl
  rw [hsum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hc := mem_laurentSubring_laurentEval_qUnit g2RatParam i
    (TauCeti.signedLaurentQuantumBinomial (g2WtCoord i (g2PowWt p) + r - s) t)
  have hFt := divPowF_laurent g2RatParam i n (s - t)
  have hEt := divPowE_laurent g2RatParam i n (r - t)
  have hstep := congrFun (congrArg (fun L ↦ L (Pi.single p 1))
    (mapMat_smul (laurentSpec v) hc (hFt.comp hEt))) q
  rw [mapMat_single] at hstep
  dsimp only [term_rat]
  rw [hstep, mapMat_comp (laurentSpec v) hFt hEt,
    mapMat_divPowF (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i n (s - t) hFt,
    mapMat_divPowE (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i n (r - t) hEt,
    map_laurentEval_qUnit (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i _ hc]
  rfl

/-- Splitting formula for `divPowE` across `g2SplitEquiv m n : P_{m+n} ≃ P_m ⊗ P_n`. -/
theorem divPowE_split (v : Fˣ) (m n : ℕ) (i : Fin 2) (r : ℕ) :
    permLin (g2SplitEquiv m n) ∘ₗ divPowE v (m + n) i r ∘ₗ
        permLin (g2SplitEquiv m n).symm =
      ∑ s ∈ Finset.range (r + 1),
        ((qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
          kronMap (divPowE v m i (r - s) ∘ₗ (powOpK v m i ^ s)) (divPowE v n i s) := by
  have hRat : permLin (g2SplitEquiv m n) ∘ₗ divPowE g2RatParam (m + n) i r ∘ₗ
        permLin (g2SplitEquiv m n).symm =
      ∑ s ∈ Finset.range (r + 1),
        ((qUnit g2RatParam i : RatFunc ℂ) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
          kronMap (divPowE g2RatParam m i (r - s) ∘ₗ (powOpK g2RatParam m i ^ s))
            (divPowE g2RatParam n i s) := by
    have hfr := laurentEval_qUnit_factorial_ne_zero i r
    refine smul_right_injective _ hfr ?_
    dsimp only
    have hL : TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
          (TauCeti.laurentQuantumFactorial r) •
        (permLin (g2SplitEquiv m n) ∘ₗ divPowE g2RatParam (m + n) i r ∘ₗ
          permLin (g2SplitEquiv m n).symm) =
        (permLin (g2SplitEquiv m n) ∘ₗ g2PowActE g2RatParam (m + n) i ∘ₗ
          permLin (g2SplitEquiv m n).symm) ^ r := by
      rw [← LinearMap.comp_smul, ← LinearMap.smul_comp,
        laurentFactorial_smul_divPowE g2RatParam i (m + n) r]
      clear hfr
      induction r with
      | zero => simp [Module.End.one_eq_id, permLin_comp_symm]
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← ih]
        simp only [LinearMap.comp_assoc]
        rw [← LinearMap.comp_assoc (f := (g2PowActE g2RatParam (m + n) i ^ k) ∘ₗ
            permLin (g2SplitEquiv m n).symm)
          (g := permLin (g2SplitEquiv m n)) (h := permLin (g2SplitEquiv m n).symm),
          permLin_symm_comp, LinearMap.id_comp]
    let A : Module.End (RatFunc ℂ) (g2FundPowIdx m × g2FundPowIdx n → RatFunc ℂ) :=
      kronMap (g2PowActE g2RatParam m i) LinearMap.id
    let B : Module.End (RatFunc ℂ) (g2FundPowIdx m × g2FundPowIdx n → RatFunc ℂ) :=
      kronMap (powOpK g2RatParam m i) (g2PowActE g2RatParam n i)
    have hconj : permLin (g2SplitEquiv m n) ∘ₗ g2PowActE g2RatParam (m + n) i ∘ₗ
        permLin (g2SplitEquiv m n).symm = A + B := by
      have hcomm := (g2SplitHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero m n).map_E i
      rw [g2SplitHom_toFun] at hcomm
      have hAB : ((g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero m).tensor
          (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n)).actE i =
          A + B := by
        change tensorActE (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero m)
          (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n) i = A + B
        rw [tensorActE_def]
        dsimp only [A, B]
        congr 2
        rw [G2WeightMod.opK_def, G2WeightMod.opKDeg_def]
        refine LinearMap.ext fun (x : g2FundPowIdx m → RatFunc ℂ) ↦
          funext fun (p : g2FundPowIdx m) ↦ ?_
        have h1 := powOpK_pow_apply g2RatParam m i 1 x p
        rw [pow_one, Nat.cast_one, one_mul] at h1
        change (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 (g2PowWt p) (g2RootVec (g2UnitDeg i)) *
            x p = powOpK g2RatParam m i x p
        rw [h1, g2RootVec_unitDeg, zpow_g2WeightForm3_simpleRoot]
      have hcomm' : permLin (g2SplitEquiv m n) ∘ₗ g2PowActE g2RatParam (m + n) i =
          (A + B) ∘ₗ permLin (g2SplitEquiv m n) :=
        hcomm.trans (congrArg (· ∘ₗ permLin (g2SplitEquiv m n)) hAB)
      rw [← LinearMap.comp_assoc, hcomm', LinearMap.comp_assoc, permLin_comp_symm,
        LinearMap.comp_id]
    have hBA : B * A = ((qUnit g2RatParam i : RatFunc ℂ) ^ (2 : ℤ)) • (A * B) := by
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]
      dsimp only [A, B]
      rw [kronMap_comp, kronMap_comp, LinearMap.comp_id, LinearMap.id_comp]
      refine linMap_ext_single fun ⟨b₁, b₂⟩ ⟨a₁, a₂⟩ ↦ ?_
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, kronMap_single,
        LinearMap.comp_apply]
      have hK (p : g2FundPowIdx m) : powOpK g2RatParam m i (Pi.single p (1 : RatFunc ℂ)) =
          ((qUnit g2RatParam i : RatFunc ℂ) ^ g2WtCoord i (g2PowWt p)) • Pi.single p 1 := by
        funext q
        have h1 := powOpK_pow_apply g2RatParam m i 1 (Pi.single p (1 : RatFunc ℂ)) q
        rw [pow_one, Nat.cast_one, one_mul] at h1
        rw [h1]
        by_cases hq : q = p <;> simp [hq, Pi.single_eq_of_ne]
      rw [hK b₁, map_smul, Pi.smul_apply, smul_eq_mul]
      change (qUnit g2RatParam i : RatFunc ℂ) ^ g2WtCoord i (g2PowWt a₁) *
          g2PowActE g2RatParam m i (Pi.single b₁ 1) a₁ *
          g2PowActE g2RatParam n i (Pi.single b₂ 1) a₂ =
        (qUnit g2RatParam i : RatFunc ℂ) ^ (2 : ℤ) *
          ((qUnit g2RatParam i : RatFunc ℂ) ^ g2WtCoord i (g2PowWt b₁) *
            g2PowActE g2RatParam m i (Pi.single b₁ 1) a₁ *
            g2PowActE g2RatParam n i (Pi.single b₂ 1) a₂)
      by_cases hE : g2PowActE g2RatParam m i (Pi.single b₁ 1) a₁ = 0
      · simp [hE]
      · have hw := divPowE_wt g2RatParam i m 1 a₁ b₁ (by simpa [divPowE_one] using hE)
        have hcoord : g2WtCoord i (g2PowWt a₁) = g2WtCoord i (g2PowWt b₁) + 2 := by
          rw [hw, g2WtCoord_add, Nat.cast_one, one_smul, g2WtCoord_simpleRoot]
        rw [hcoord, zpow_add₀ (qUnit g2RatParam i).ne_zero]
        ring
    have hApow : ∀ k : ℕ, A ^ k = kronMap (g2PowActE g2RatParam m i ^ k) LinearMap.id := by
      intro k; induction k with
      | zero => simp [Module.End.one_eq_id, kronMap_id]
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_eq_comp, ih]
        dsimp only [A]; rw [kronMap_comp, LinearMap.id_comp, ← Module.End.mul_eq_comp]
    have hBpow : ∀ k : ℕ, B ^ k =
        kronMap (powOpK g2RatParam m i ^ k) (g2PowActE g2RatParam n i ^ k) := by
      intro k; induction k with
      | zero => simp [Module.End.one_eq_id, kronMap_id]
      | succ k ih =>
        rw [pow_succ', pow_succ', pow_succ', Module.End.mul_eq_comp, ih]
        dsimp only [B]; rw [kronMap_comp, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
    rw [hL, hconj, qBinomial_add_pow (qUnit g2RatParam i) A B hBA r, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [hApow, hBpow, Module.End.mul_eq_comp, kronMap_comp, LinearMap.id_comp,
      ← laurentFactorial_smul_divPowE g2RatParam i m (r - s),
      ← laurentFactorial_smul_divPowE g2RatParam i n s,
      LinearMap.smul_comp, kronMap_smul_left, kronMap_smul_right, smul_smul, smul_smul, smul_smul]
    congr 1
    have hfac := congrArg (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i))
      (TauCeti.laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial hsr)
    simp only [map_mul] at hfac
    linear_combination (qUnit g2RatParam i : RatFunc ℂ) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) * hfac
  let L_rat := permLin (g2SplitEquiv m n) ∘ₗ divPowE g2RatParam (m + n) i r ∘ₗ
    permLin (g2SplitEquiv m n).symm
  let term_rat (s : ℕ) : Module.End (RatFunc ℂ) (g2FundPowIdx m × g2FundPowIdx n → RatFunc ℂ) :=
    ((qUnit g2RatParam i : RatFunc ℂ) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
      kronMap (divPowE g2RatParam m i (r - s) ∘ₗ (powOpK g2RatParam m i ^ s))
        (divPowE g2RatParam n i s)
  have hp1 := hasMatEntries_permLin (F := RatFunc ℂ) (laurentSubring g2RatParam) (g2SplitEquiv m n)
  have hp2 := hasMatEntries_permLin (F := RatFunc ℂ) (laurentSubring g2RatParam)
    (g2SplitEquiv m n).symm
  have hE_mn := divPowE_laurent g2RatParam i (m + n) r
  have hL : HasMatEntries (laurentSubring g2RatParam) L_rat := hp1.comp (hE_mn.comp hp2)
  have hterm (s : ℕ) : HasMatEntries (laurentSubring g2RatParam) (term_rat s) := by
    have hq : (qUnit g2RatParam i : RatFunc ℂ) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) ∈
        laurentSubring g2RatParam := by
      rw [qUnit_val, ← zpow_natCast, ← zpow_mul]; exact mem_laurentSubring_zpow _ _
    exact (((divPowE_laurent g2RatParam i m (r - s)).comp
      ((powOpK_laurent g2RatParam m i).pow s)).kronMap
      (divPowE_laurent g2RatParam i n s)).smul hq
  have hR : HasMatEntries (laurentSubring g2RatParam) (∑ s ∈ Finset.range (r + 1), term_rat s) :=
    hasMatEntries_finset_sum _ term_rat fun s _ ↦ hterm s
  have hmap := mapMat_congr (laurentSpec v) hL hR hRat
  rw [mapMat_comp (laurentSpec v) hp1 (hE_mn.comp hp2), mapMat_comp (laurentSpec v) hE_mn hp2,
    mapMat_permLin, mapMat_permLin,
    mapMat_divPowE (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i (m + n) r hE_mn] at hmap
  rw [hmap]
  refine linMap_ext_single fun a b ↦ ?_
  rw [mapMat_single]
  have hsum : (⟨(∑ s ∈ Finset.range (r + 1), term_rat s) (Pi.single a 1) b, hR a b⟩ :
      laurentSubring g2RatParam) =
      ∑ s ∈ Finset.range (r + 1), ⟨term_rat s (Pi.single a 1) b, hterm s a b⟩ := by
    apply Subtype.ext
    change (∑ s ∈ Finset.range (r + 1), term_rat s) (Pi.single a 1) b =
      (laurentSubring g2RatParam).subtype
        (∑ s ∈ Finset.range (r + 1), ⟨term_rat s (Pi.single a 1) b, hterm s a b⟩)
    rw [LinearMap.sum_apply, Finset.sum_apply, map_sum]; rfl
  rw [hsum, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hq : (qUnit g2RatParam i : RatFunc ℂ) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) ∈
      laurentSubring g2RatParam := by
    rw [qUnit_val, ← zpow_natCast, ← zpow_mul]; exact mem_laurentSubring_zpow _ _
  have hEm := divPowE_laurent g2RatParam i m (r - s)
  have hKm := powOpK_laurent g2RatParam m i
  have hEn := divPowE_laurent g2RatParam i n s
  have hstep := congrFun (congrArg (fun L ↦ L (Pi.single a 1))
    (mapMat_smul (laurentSpec v) hq ((hEm.comp (hKm.pow s)).kronMap hEn))) b
  rw [mapMat_single] at hstep
  dsimp only [term_rat]
  rw [hstep, mapMat_kronMap (laurentSpec v) (hEm.comp (hKm.pow s)) hEn,
    mapMat_comp (laurentSpec v) hEm (hKm.pow s), mapMat_pow (laurentSpec v) hKm s,
    mapMat_divPowE (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i m (r - s) hEm,
    mapMat_powOpK (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) m i hKm,
    mapMat_divPowE (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i n s hEn]
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  have hqeq : (⟨(qUnit g2RatParam i : RatFunc ℂ) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)), hq⟩ :
      laurentSubring g2RatParam) =
      ⟨(g2RatParam : RatFunc ℂ) ^ ((g2Deg i : ℤ) * ((s : ℤ) * ((r - s : ℕ) : ℤ))),
        mem_laurentSubring_zpow _ _⟩ := by
    apply Subtype.ext; dsimp only; rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
  rw [hqeq, laurentSpec_zpow, qUnit_val, ← zpow_natCast, ← zpow_mul]

/-- Splitting formula for `divPowF` across `g2SplitEquiv m n : P_{m+n} ≃ P_m ⊗ P_n`. -/
theorem divPowF_split (v : Fˣ) (m n : ℕ) (i : Fin 2) (r : ℕ) :
    permLin (g2SplitEquiv m n) ∘ₗ divPowF v (m + n) i r ∘ₗ
        permLin (g2SplitEquiv m n).symm =
      ∑ s ∈ Finset.range (r + 1),
        ((qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
          kronMap (divPowF v m i (r - s)) (divPowF v n i s ∘ₗ (powOpKInv v n i ^ (r - s))) := by
  have hRat : permLin (g2SplitEquiv m n) ∘ₗ divPowF g2RatParam (m + n) i r ∘ₗ
        permLin (g2SplitEquiv m n).symm =
      ∑ s ∈ Finset.range (r + 1),
        ((qUnit g2RatParam i : RatFunc ℂ) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
          kronMap (divPowF g2RatParam m i (r - s))
            (divPowF g2RatParam n i s ∘ₗ (powOpKInv g2RatParam n i ^ (r - s))) := by
    have hfr := laurentEval_qUnit_factorial_ne_zero i r
    refine smul_right_injective _ hfr ?_
    dsimp only
    have hL : TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
          (TauCeti.laurentQuantumFactorial r) •
        (permLin (g2SplitEquiv m n) ∘ₗ divPowF g2RatParam (m + n) i r ∘ₗ
          permLin (g2SplitEquiv m n).symm) =
        (permLin (g2SplitEquiv m n) ∘ₗ g2PowActF g2RatParam (m + n) i ∘ₗ
          permLin (g2SplitEquiv m n).symm) ^ r := by
      rw [← LinearMap.comp_smul, ← LinearMap.smul_comp,
        laurentFactorial_smul_divPowF g2RatParam i (m + n) r]
      clear hfr
      induction r with
      | zero => simp [Module.End.one_eq_id, permLin_comp_symm]
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← ih]
        simp only [LinearMap.comp_assoc]
        rw [← LinearMap.comp_assoc (f := (g2PowActF g2RatParam (m + n) i ^ k) ∘ₗ
            permLin (g2SplitEquiv m n).symm)
          (g := permLin (g2SplitEquiv m n)) (h := permLin (g2SplitEquiv m n).symm),
          permLin_symm_comp, LinearMap.id_comp]
    let C : Module.End (RatFunc ℂ) (g2FundPowIdx m × g2FundPowIdx n → RatFunc ℂ) :=
      kronMap (g2PowActF g2RatParam m i) (powOpKInv g2RatParam n i)
    let D : Module.End (RatFunc ℂ) (g2FundPowIdx m × g2FundPowIdx n → RatFunc ℂ) :=
      kronMap LinearMap.id (g2PowActF g2RatParam n i)
    have hconj : permLin (g2SplitEquiv m n) ∘ₗ g2PowActF g2RatParam (m + n) i ∘ₗ
        permLin (g2SplitEquiv m n).symm = D + C := by
      have hcomm := (g2SplitHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero m n).map_F i
      rw [g2SplitHom_toFun] at hcomm
      have hDC : ((g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero m).tensor
          (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n)).actF i =
          D + C := by
        change tensorActF (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero m)
          (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n) i = D + C
        rw [tensorActF_def, add_comm D C]
        dsimp only [C, D]
        congr 3
        rw [G2WeightMod.opKInv_def, G2WeightMod.opKDegInv_def]
        refine LinearMap.ext fun (x : g2FundPowIdx n → RatFunc ℂ) ↦
          funext fun (p : g2FundPowIdx n) ↦ ?_
        have h1 := powOpKInv_pow_apply g2RatParam n i 1 x p
        rw [pow_one, Nat.cast_one, neg_one_mul] at h1
        change (g2RatParam : RatFunc ℂ) ^
            (-g2WeightForm3 (g2PowWt p) (g2RootVec (g2UnitDeg i))) * x p =
          powOpKInv g2RatParam n i x p
        rw [h1, g2RootVec_unitDeg, g2WeightForm3_simpleRoot_eq, ← mul_neg, zpow_mul,
          zpow_natCast, qUnit_val]
      have hcomm' : permLin (g2SplitEquiv m n) ∘ₗ g2PowActF g2RatParam (m + n) i =
          (D + C) ∘ₗ permLin (g2SplitEquiv m n) :=
        hcomm.trans (congrArg (· ∘ₗ permLin (g2SplitEquiv m n)) hDC)
      rw [← LinearMap.comp_assoc, hcomm', LinearMap.comp_assoc, permLin_comp_symm,
        LinearMap.comp_id]
    have hCD : C * D = ((qUnit g2RatParam i : RatFunc ℂ) ^ (2 : ℤ)) • (D * C) := by
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]
      dsimp only [C, D]
      rw [kronMap_comp, kronMap_comp, LinearMap.comp_id, LinearMap.id_comp]
      refine linMap_ext_single fun ⟨b₁, b₂⟩ ⟨a₁, a₂⟩ ↦ ?_
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, kronMap_single,
        LinearMap.comp_apply]
      have hK (p : g2FundPowIdx n) : powOpKInv g2RatParam n i (Pi.single p (1 : RatFunc ℂ)) =
          ((qUnit g2RatParam i : RatFunc ℂ) ^ (-g2WtCoord i (g2PowWt p))) • Pi.single p 1 := by
        funext q
        have h1 := powOpKInv_pow_apply g2RatParam n i 1 (Pi.single p (1 : RatFunc ℂ)) q
        rw [pow_one, Nat.cast_one, neg_one_mul] at h1
        rw [h1]
        by_cases hq : q = p <;> simp [hq, Pi.single_eq_of_ne]
      rw [hK b₂, map_smul, Pi.smul_apply, smul_eq_mul]
      change g2PowActF g2RatParam m i (Pi.single b₁ 1) a₁ *
          ((qUnit g2RatParam i : RatFunc ℂ) ^ (-g2WtCoord i (g2PowWt a₂)) *
            g2PowActF g2RatParam n i (Pi.single b₂ 1) a₂) =
        (qUnit g2RatParam i : RatFunc ℂ) ^ (2 : ℤ) *
          (g2PowActF g2RatParam m i (Pi.single b₁ 1) a₁ *
            ((qUnit g2RatParam i : RatFunc ℂ) ^ (-g2WtCoord i (g2PowWt b₂)) *
              g2PowActF g2RatParam n i (Pi.single b₂ 1) a₂))
      by_cases hF : g2PowActF g2RatParam n i (Pi.single b₂ 1) a₂ = 0
      · simp [hF]
      · have hw := divPowF_wt g2RatParam i n 1 a₂ b₂ (by simpa [divPowF_one] using hF)
        have hcoord : -g2WtCoord i (g2PowWt a₂) = -g2WtCoord i (g2PowWt b₂) + 2 := by
          rw [hw, g2WtCoord_sub, Nat.cast_one, one_smul, g2WtCoord_simpleRoot]; omega
        rw [hcoord, zpow_add₀ (qUnit g2RatParam i).ne_zero]
        ring
    have hDpow : ∀ k : ℕ, D ^ k = kronMap LinearMap.id (g2PowActF g2RatParam n i ^ k) := by
      intro k; induction k with
      | zero => simp [Module.End.one_eq_id, kronMap_id]
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_eq_comp, ih]
        dsimp only [D]; rw [kronMap_comp, LinearMap.id_comp, ← Module.End.mul_eq_comp]
    have hCpow : ∀ k : ℕ, C ^ k =
        kronMap (g2PowActF g2RatParam m i ^ k) (powOpKInv g2RatParam n i ^ k) := by
      intro k; induction k with
      | zero => simp [Module.End.one_eq_id, kronMap_id]
      | succ k ih =>
        rw [pow_succ', pow_succ', pow_succ', Module.End.mul_eq_comp, ih]
        dsimp only [C]; rw [kronMap_comp, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
    rw [hL, hconj, qBinomial_add_pow (qUnit g2RatParam i) D C hCD r, Finset.smul_sum,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsub : r - (r - s) = s := Nat.sub_sub_self hsr
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [hsub, hDpow, hCpow, Module.End.mul_eq_comp, kronMap_comp, LinearMap.id_comp,
      ← laurentFactorial_smul_divPowF g2RatParam i m (r - s),
      ← laurentFactorial_smul_divPowF g2RatParam i n s,
      LinearMap.smul_comp, kronMap_smul_left, kronMap_smul_right, smul_smul, smul_smul, smul_smul]
    congr 1
    have hsym := TauCeti.laurentQuantumBinomial_symm hsr
    have hfac := congrArg (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i))
      (TauCeti.laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial hsr)
    simp only [map_mul] at hfac
    rw [hsym, mul_comm ((r - s : ℕ) : ℤ) (s : ℤ)]
    linear_combination (qUnit g2RatParam i : RatFunc ℂ) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) * hfac
  let L_rat := permLin (g2SplitEquiv m n) ∘ₗ divPowF g2RatParam (m + n) i r ∘ₗ
    permLin (g2SplitEquiv m n).symm
  let term_rat (s : ℕ) : Module.End (RatFunc ℂ) (g2FundPowIdx m × g2FundPowIdx n → RatFunc ℂ) :=
    ((qUnit g2RatParam i : RatFunc ℂ) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
      kronMap (divPowF g2RatParam m i (r - s))
        (divPowF g2RatParam n i s ∘ₗ (powOpKInv g2RatParam n i ^ (r - s)))
  have hp1 := hasMatEntries_permLin (F := RatFunc ℂ) (laurentSubring g2RatParam) (g2SplitEquiv m n)
  have hp2 := hasMatEntries_permLin (F := RatFunc ℂ) (laurentSubring g2RatParam)
    (g2SplitEquiv m n).symm
  have hF_mn := divPowF_laurent g2RatParam i (m + n) r
  have hL : HasMatEntries (laurentSubring g2RatParam) L_rat := hp1.comp (hF_mn.comp hp2)
  have hterm (s : ℕ) : HasMatEntries (laurentSubring g2RatParam) (term_rat s) := by
    have hq : (qUnit g2RatParam i : RatFunc ℂ) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) ∈
        laurentSubring g2RatParam := by
      rw [qUnit_val, ← zpow_natCast, ← zpow_mul]; exact mem_laurentSubring_zpow _ _
    exact ((divPowF_laurent g2RatParam i m (r - s)).kronMap
      ((divPowF_laurent g2RatParam i n s).comp
        ((powOpKInv_laurent g2RatParam n i).pow (r - s)))).smul hq
  have hR : HasMatEntries (laurentSubring g2RatParam) (∑ s ∈ Finset.range (r + 1), term_rat s) :=
    hasMatEntries_finset_sum _ term_rat fun s _ ↦ hterm s
  have hmap := mapMat_congr (laurentSpec v) hL hR hRat
  rw [mapMat_comp (laurentSpec v) hp1 (hF_mn.comp hp2), mapMat_comp (laurentSpec v) hF_mn hp2,
    mapMat_permLin, mapMat_permLin,
    mapMat_divPowF (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i (m + n) r hF_mn] at hmap
  rw [hmap]
  refine linMap_ext_single fun a b ↦ ?_
  rw [mapMat_single]
  have hsum : (⟨(∑ s ∈ Finset.range (r + 1), term_rat s) (Pi.single a 1) b, hR a b⟩ :
      laurentSubring g2RatParam) =
      ∑ s ∈ Finset.range (r + 1), ⟨term_rat s (Pi.single a 1) b, hterm s a b⟩ := by
    apply Subtype.ext
    change (∑ s ∈ Finset.range (r + 1), term_rat s) (Pi.single a 1) b =
      (laurentSubring g2RatParam).subtype
        (∑ s ∈ Finset.range (r + 1), ⟨term_rat s (Pi.single a 1) b, hterm s a b⟩)
    rw [LinearMap.sum_apply, Finset.sum_apply, map_sum]; rfl
  rw [hsum, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hq : (qUnit g2RatParam i : RatFunc ℂ) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) ∈
      laurentSubring g2RatParam := by
    rw [qUnit_val, ← zpow_natCast, ← zpow_mul]; exact mem_laurentSubring_zpow _ _
  have hFm := divPowF_laurent g2RatParam i m (r - s)
  have hFn := divPowF_laurent g2RatParam i n s
  have hKn := powOpKInv_laurent g2RatParam n i
  have hstep := congrFun (congrArg (fun L ↦ L (Pi.single a 1))
    (mapMat_smul (laurentSpec v) hq (hFm.kronMap (hFn.comp (hKn.pow (r - s)))))) b
  rw [mapMat_single] at hstep
  dsimp only [term_rat]
  rw [hstep, mapMat_kronMap (laurentSpec v) hFm (hFn.comp (hKn.pow (r - s))),
    mapMat_comp (laurentSpec v) hFn (hKn.pow (r - s)), mapMat_pow (laurentSpec v) hKn (r - s),
    mapMat_divPowF (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i m (r - s) hFm,
    mapMat_divPowF (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i n s hFn,
    mapMat_powOpKInv (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) n i hKn]
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  have hqeq : (⟨(qUnit g2RatParam i : RatFunc ℂ) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)), hq⟩ :
      laurentSubring g2RatParam) =
      ⟨(g2RatParam : RatFunc ℂ) ^ ((g2Deg i : ℤ) * ((s : ℤ) * ((r - s : ℕ) : ℤ))),
        mem_laurentSubring_zpow _ _⟩ := by
    apply Subtype.ext; dsimp only; rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
  rw [hqeq, laurentSpec_zpow, qUnit_val, ← zpow_natCast, ← zpow_mul]

/-! ### 4. Lusztig-Singular Vectors and Lucas Dominance at $v_0 = e^{\pi i / (3(k+4))}$ -/

/-- A homogeneous vector of weight `μ` in `P_n` killed by all positive divided powers
$E_i^{(r)}$. -/
def IsLusSingular (v : Fˣ) {n : ℕ} (μ : ℤ × ℤ) (x : g2FundPowIdx n → F) : Prop :=
  x ≠ 0 ∧ (∀ p, x p ≠ 0 → g2PowWt p = μ) ∧
    ∀ (i : Fin 2) (r : ℕ), 0 < r → divPowE v n i r x = 0

@[simp] lemma not_isLusSingular_zero (v : Fˣ) {n : ℕ} (μ : ℤ × ℤ) :
    ¬ IsLusSingular v (n := n) μ 0 := fun h ↦ h.1 rfl

lemma divPowE_comp_divPowF_of_hom [Algebra ℤ F] (v : Fˣ) {n : ℕ} (i : Fin 2) (r s : ℕ)
    (μ : ℤ × ℤ) (x : g2FundPowIdx n → F) (hx : ∀ p, x p ≠ 0 → g2PowWt p = μ) :
    divPowE v n i r (divPowF v n i s x) =
      ∑ t ∈ Finset.range (min r s + 1),
        TauCeti.laurentEval (R := ℤ) (qUnit v i)
          (TauCeti.signedLaurentQuantumBinomial (g2WtCoord i μ + r - s) t) •
          divPowF v n i (s - t) (divPowE v n i (r - t) x) := by
  have hexp : x = ∑ p : g2FundPowIdx n, x p • Pi.single p 1 := by
    funext p; simp [Pi.single_apply]
  conv_lhs => rw [hexp]
  rw [map_sum, map_sum]
  have hterm : ∀ p : g2FundPowIdx n,
      divPowE v n i r (divPowF v n i s (x p • Pi.single p 1)) =
        ∑ t ∈ Finset.range (min r s + 1),
          TauCeti.laurentEval (R := ℤ) (qUnit v i)
            (TauCeti.signedLaurentQuantumBinomial (g2WtCoord i μ + r - s) t) •
            divPowF v n i (s - t) (divPowE v n i (r - t) (x p • Pi.single p 1)) := by
    intro p
    by_cases hxp : x p = 0
    · simp [hxp]
    · rw [map_smul, map_smul, divPowE_comp_divPowF_single v n i r s p, hx p hxp, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_smul, map_smul, smul_comm]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.smul_sum, ← map_sum, ← map_sum, ← hexp]

/-- **Lucas dominance at roots of unity**: every Lusztig-singular vector of weight `μ` in $P_n$ at
$v_0 = e^{\pi i / (3(k + 4))}$ has dominant weight ($0 \le \mu_1$ and $0 \le \mu_2$). -/
theorem isLusSingular_dominant_at_rootOfUnity (k n : ℕ) (μ : ℤ × ℤ)
    (x : g2FundPowIdx n → ℂ) (hx : IsLusSingular (g2RootOfUnityUnit k) μ x) :
    0 ≤ μ.1 ∧ 0 ≤ μ.2 := by
  have hcoord : ∀ i : Fin 2, 0 ≤ g2WtCoord i μ := by
    intro i
    by_contra hlt
    push Not at hlt
    let v₀ := g2RootOfUnityUnit k
    let l : ℕ := if i = 0 then 3 * (k + 4) else k + 4
    have hlpos : 0 < l := by fin_cases i <;> dsimp [l] <;> omega
    have hprim : IsPrimitiveRoot ((qUnit v₀ i : ℂ) ^ 2) l := by
      fin_cases i
      · simpa [l, v₀] using g2RootOfUnityUnit_sq_isPrimitiveRoot k
      · simpa [l, v₀] using g2RootOfUnityUnit_pow6_isPrimitiveRoot k
    let m : ℤ := g2WtCoord i μ
    let m₁ : ℤ := m / (l : ℤ)
    let m₀ : ℕ := (m % (l : ℤ)).toNat
    have hm₀_lt : m₀ < l := by
      have h1 : 0 ≤ m % (l : ℤ) := Int.emod_nonneg m (by positivity)
      have h2 : m % (l : ℤ) < (l : ℤ) := Int.emod_lt_of_pos m (by positivity)
      omega
    have hdecomp : m = m₁ * (l : ℤ) + (m₀ : ℤ) := by
      have h1 : 0 ≤ m % (l : ℤ) := Int.emod_nonneg m (by positivity)
      have h2 := Int.mul_ediv_add_emod m (l : ℤ)
      rw [mul_comm (l : ℤ) (m / (l : ℤ))] at h2
      dsimp only [m₁, m₀]; omega
    have hm₁_neg : m₁ < 0 := by
      by_contra hge
      push Not at hge
      have hmul : 0 ≤ m₁ * (l : ℤ) := mul_nonneg hge (by positivity)
      omega
    let r₁ : ℕ := 2 * n + 1
    let r : ℕ := r₁ * l + 0
    have hr_gt : 2 * n < r := by
      have : r₁ * 1 ≤ r₁ * l := Nat.mul_le_mul_left r₁ hlpos
      dsimp only [r, r₁] at this ⊢; omega
    have hzero : divPowE v₀ n i r (divPowF v₀ n i r x) = 0 := by
      rw [divPowF_eq_zero_of_gt v₀ i n r hr_gt, LinearMap.zero_apply, map_zero]
    rw [divPowE_comp_divPowF_of_hom v₀ i r r μ x hx.2.1, min_self] at hzero
    rw [Finset.sum_eq_single r] at hzero
    · simp only [add_sub_cancel_right, Nat.sub_self, divPowE_zero_nat, divPowF_zero_nat,
        LinearMap.id_apply] at hzero
      have hcoeff_ne : TauCeti.laurentEval (R := ℤ) (qUnit v₀ i)
          (TauCeti.signedLaurentQuantumBinomial m r) ≠ 0 := by
        rw [hdecomp]
        dsimp only [r]
        rw [TauCeti.laurentEval_signedLaurentQuantumBinomial_mul_add_mul_add hprim m₁ r₁ hm₀_lt
          hlpos, TauCeti.quantumBinomial_zero_right, mul_one]
        refine mul_ne_zero (zpow_ne_zero _ (qUnit v₀ i).ne_zero) ?_
        have ha : ∃ a : ℕ, m₁ = -((a : ℤ) + 1) := ⟨(-m₁ - 1).toNat, by omega⟩
        obtain ⟨a, ha⟩ := ha
        rw [ha, Ring.choose_neg, show (a : ℤ) + 1 + (r₁ : ℤ) - 1 = ((a + r₁ : ℕ) : ℤ) by
          push_cast; ring, Ring.choose_natCast]
        simp only [Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul, Int.cast_mul,
          Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
        refine mul_ne_zero (pow_ne_zero r₁ (by norm_num)) ?_
        exact_mod_cast (Nat.choose_pos (Nat.le_add_left r₁ a)).ne'
      exact hx.1 ((smul_eq_zero.mp hzero).resolve_left hcoeff_ne)
    · intro t ht htr
      have hpos : 0 < r - t := by have := Finset.mem_range.mp ht; omega
      rw [hx.2.2 i (r - t) hpos, map_zero, smul_zero]
    · intro hm; exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self r))).elim
  exact ⟨hcoord 0, hcoord 1⟩

end LusztigRel

end G2Quantum

end CategoryTheory


