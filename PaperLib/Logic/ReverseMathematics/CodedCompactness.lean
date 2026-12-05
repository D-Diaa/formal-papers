/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ReverseMathematics.CodedContinuousFunction

import Mathlib.Tactic.Ring

/-!
# Compactness, Bolzano--Weierstrass, and Uniform Continuity Moduli on Coded Metric Spaces

This module formalizes three core compactness results for coded complete separable metric spaces
(`CodedCSMS`) over finite-type structures (`TypeStructure`) under standard Lean axioms:

1. **Closedness of dyadic metric balls** under metric convergence;
2. **Simpson's Bolzano--Weierstrass theorem** over $\mathsf{RCA}_0^\omega + (\exists^2)$, extracting
   a strictly increasing convergent subsequence for any sequence in a compact coded space;
3. **Kohlenbach's implication $(\mathsf{MUC}) \to (\mathsf{M})$** over $\mathsf{RCA}_0^\omega$,
   deriving a uniform continuity modulus operator for continuous maps out of compact coded spaces.

## Main results

- `PaperLib.TypeStructure.CodedCSMS.distLePow2_limit_of_tendstoMetric`: closedness of weak dyadic
  metric balls under metric convergence.
- `PaperLib.TypeStructure.CodedCSMS.exists_convergent_subseq_of_isCompactWitness`,
  `PaperLib.TypeStructure.CodedCSMS.exists_convergent_subseq_of_isCompact`,
  `PaperLib.TypeStructure.CodedCSMS.exists_tendstoMetric_subseq_of_isCompact`: Bolzano--Weierstrass
  theorem for compact coded complete separable metric spaces over $\mathsf{RCA}_0^\omega +
  (\exists^2)$.
- `PaperLib.TypeStructure.IsRCA0Omega.modelsModulusM_of_modelsMUC`: derivation of the uniform
  continuity modulus principle $(\mathsf{M})$ from $(\mathsf{MUC})$ over $\mathsf{RCA}_0^\omega$.

## References

- S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Section III.2 (Theorem III.2.7),
  doi:10.1017/cbo9780511581007, ISBN 978-0-521-88439-6.
- U. Kohlenbach, *Higher order reverse mathematics*, in *Reverse Mathematics 2001*, Lecture Notes
  in Logic, vol. 21, Association for Symbolic Logic, 2005, pp. 281--295, Proposition 3.7,
  doi:10.1017/9781316755846.018.

## Tags

reverse mathematics, coded metric spaces, compactness, Bolzano-Weierstrass, uniform continuity
-/

public section

section
open TypeStructure
open scoped SimpleType

namespace PaperLib.TypeStructure

section ScopedHelpers

open CombTerm (lam compile_lam compile_lam2 compile_lam3 eval_lam eval_app eval_val eval_here
  eval_v1 eval_v2 eval_v3 v1 v2 v3)
open ExpArith (exp2 exp2_pos lt_exp2 exp2_zero exp2_mono exp2_add exp2_succ_eq_two_mul mPair
  mUnpair1 mUnpair2 mUnpair1_mPair mUnpair2_mPair mPair_mUnpair le_mPair_left subM subM_self
  subM_zero add_subM_cancel_left lt_add_one_iff add_one_le_iff)

section
variable {M₀ : Type*} [ExpArith M₀]
private theorem lt_of_mul_lt_pos_right {a b c : M₀} (h : a * c < b * c) : a < b :=
  not_le.mp fun hge ↦ not_le_of_gt h (mul_le_mul_of_nonneg_right hge zero_le)

private theorem le_of_mul_le_pos_right {a b c : M₀} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b :=
  not_lt.mp fun hlt ↦ not_le_of_gt (mul_lt_mul_of_pos_right hlt hc) h

private theorem pos_of_eq_succ {n k : M₀} (h : n = k + 1) : 0 < n :=
  h ▸ lt_of_le_of_lt zero_le (ExpArith.lt_add_one k)

private theorem eq_zero_or_succ (n : M₀) : n = 0 ∨ ∃ k, n = k + 1 :=
  (eq_or_lt_of_le (zero_le : 0 ≤ n)).imp Eq.symm fun h ↦
    let ⟨k, hk⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt h)); ⟨k, by rw [hk, add_comm]⟩

private theorem exp2_add_five (k : M₀) : exp2 (k + 5) = 32 * exp2 k := by
  rw [show (5 : M₀) = 1 + 1 + 1 + 1 + 1 by ring]; simp only [← add_assoc, exp2_succ_eq_two_mul]
  ring

private theorem ite_one_zero_eq_zero_iff (P : Prop) [Decidable P] :
    (if P then (1 : M₀) else 0) = 0 ↔ ¬ P := by by_cases h : P <;> simp [h]
end

section
variable {M : TypeStructure}
private theorem app_base_b (f : M.carrier (.base ⇒ .base)) (x : M.carrier .base) :
    M.app f x = M.ofNat (M.evalNat1 f (M.toNat x)) := by
  rw [M.evalNat1_def, M.ofNat_toNat, M.ofNat_toNat]

private theorem app_nat1 {op : M.carrier (.base ⇒ .base)} {f : M.natCarrier → M.natCarrier}
    (h : ∀ a, M.app op (M.ofNat a) = M.ofNat (f a)) (x : M.carrier .base) :
    M.app op x = M.ofNat (f (M.toNat x)) := by conv_lhs => rw [← M.ofNat_toNat x, h]

private theorem app_nat2 {op : M.carrier (.base ⇒ .base ⇒ .base)}
    {f : M.natCarrier → M.natCarrier → M.natCarrier}
    (h : ∀ a b, M.app (M.app op (M.ofNat a)) (M.ofNat b) = M.ofNat (f a b))
    (x y : M.carrier .base) : M.app (M.app op x) y = M.ofNat (f (M.toNat x) (M.toNat y)) := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.ofNat_toNat y, h]

private theorem bool_app_eq_ite (x : M.carrier .base) (P : Prop) [Decidable P]
    (hle : M.toNat x ≤ 1) (h1 : M.toNat x = 1 ↔ P) : x = M.ofNat (if P then 1 else 0) :=
  ofNat_toNat_eq _ _ <| by
    split_ifs with h <;> [exact h1.mpr h; exact eq_zero_of_le_one_of_ne_one hle (mt h1.mp h)]

private theorem app_opLeInd_b (hA : M.HasArithOps) (x y : M.carrier .base)
    [Decidable (M.toNat x ≤ M.toNat y)] :
    M.app (M.app (opLeInd hA) x) y = M.ofNat (if M.toNat x ≤ M.toNat y then 1 else 0) := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.ofNat_toNat y]
  exact bool_app_eq_ite _ _ (eval_opLeInd_le hA _ _) (eval_opLeInd_eq_one_iff hA _ _)

private theorem app_opNot01_b (hC : M.HasCombinators) (hA : M.HasArithOps) (x : M.carrier .base)
    [Decidable (M.toNat x = 0)] :
    M.app (opNot01 hC hA) x = M.ofNat (if M.toNat x = 0 then 1 else 0) := by
  conv_lhs => rw [← M.ofNat_toNat x]
  exact bool_app_eq_ite _ _ (evalNat1_opNot01_le hC hA _) (evalNat1_opNot01_eq_one_iff hC hA _)

private theorem app_opIte01_b (hC : M.HasCombinators) (hA : M.HasArithOps)
    (c a b : M.carrier .base) [Decidable (M.toNat c = 0)] :
    M.app (M.app (M.app (opIte01 hC hA) c) a) b =
      M.ofNat (if M.toNat c = 0 then M.toNat b else M.toNat a) := by
  conv_lhs => rw [← M.ofNat_toNat c, ← M.ofNat_toNat a, ← M.ofNat_toNat b]
  split_ifs with hc <;> [rw [hc, app_opIte01_zero]; exact app_opIte01_of_ne_zero hC hA hc _ _]

private theorem ind_eq_of_comb (hC : M.HasCombinators) (hA : M.HasArithOps) (hQF : M.ModelsQFIA)
    (f g : M.carrier (.base ⇒ .base)) (hb : M.evalNat1 f 0 = M.evalNat1 g 0)
    (hs : ∀ t, M.evalNat1 f t = M.evalNat1 g t → M.evalNat1 f (t + 1) = M.evalNat1 g (t + 1)) :
    ∀ t, M.evalNat1 f t = M.evalNat1 g t := by
  let p := (lam hC <| .app (.app (.val (opEqInd hA)) (.app (.val f) .here))
    (.app (.val g) .here)).compile
  have hp (t) : M.evalNat1 p t = M.toNat (M.app (M.app (opEqInd hA) (M.ofNat (M.evalNat1 f t)))
      (M.ofNat (M.evalNat1 g t))) := by
    rw [M.evalNat1_def]; simp only [p, compile_lam, eval_app, eval_val, eval_here, app_base_b f,
      app_base_b g, M.toNat_ofNat]
  exact hQF.ind_bool hC hA p (fun t ↦ (hp t).symm ▸ eval_opEqInd_le hA _ _) (fun t ↦
    M.evalNat1 f t = M.evalNat1 g t) (fun t ↦ (hp t).symm ▸ eval_opEqInd_eq_one_iff hA _ _) hb hs

private theorem modelsISigma0_of_isRCA0Omega (hRCA : M.IsRCA0Omega) :
    ModelsISigma 0 M.natCarrier M.omegaModel :=
  (modelsRCA0Star_iff.mp (modelsRCA0_iff.mp hRCA.modelsRCA0).1).1
end

/-! ### 1. Closedness of Metric Balls and Bolzano--Weierstrass -/

namespace CodedCSMS

private theorem dNum_gt_pow2_slack {M : TypeStructure} (X : CodedCSMS M)
    {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y) (hz : X.IsPoint z)
    {k m : M.natCarrier} (hk : exp2 (k + 3) + 8 * exp2 m < X.dNum x y k * exp2 m)
    (hyz : X.DistLtPow2 y z (k + 4 + exp2 m)) : X.DistGtPow2 x z m := by
  obtain ⟨k₂, hk₂⟩ := (X.distLtPow2_iff).mp hyz
  set D := exp2 m; set L := max k k₂ + 18 * D * exp2 (max k k₂ + 3)
  set E₁ := exp2 (k + 3); set E₂ := exp2 (L + 3)
  have hc₁ := (X.dNum_cauchy hx hy (le_trans (le_max_left k k₂) le_self_add : k ≤ L)).1
  have hc₂ := (X.dNum_cauchy hy hz (le_trans (le_max_right k k₂) le_self_add : k₂ ≤ L)).2
  have h18 : 18 * D * E₁ < E₂ := lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left
    (exp2_mono (add_le_add (le_max_left k k₂) le_rfl)) zero_le)
    (le_trans le_add_self le_self_add)) (lt_exp2 _)
  have hm_ge : 2 * D * E₁ ≤ exp2 (k + 4 + D) := by
    rw [show k + 4 + D = (D + 1) + (k + 3) by ring, exp2_add, exp2_succ_eq_two_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (lt_exp2 D).le zero_le) zero_le
  have hyz_bd : 2 * X.dNum y z L * D * E₁ < E₂ := lt_of_mul_lt_pos_right (c := exp2 (k₂ + 3)) <|
    (le_of_eq_of_le (by ring) (mul_le_mul hc₂ hm_ge zero_le zero_le)).trans_lt (lt_of_eq_of_lt
      (by ring) (lt_of_lt_of_eq (mul_lt_mul_of_pos_right hk₂ (exp2_pos _)) (mul_comm _ _)))
  have hsum : (9 * D + X.dNum y z L * D) * E₁ < E₂ := lt_of_mul_lt_pos_right (c := 2) <|
    (show ((9 * D + X.dNum y z L * D) * E₁) * 2 = 18 * D * E₁ + 2 * X.dNum y z L * D * E₁ by
      ring) ▸ (add_lt_add h18 hyz_bd).trans_eq (by ring)
  rw [X.distGtPow2_iff]; refine ⟨L, ?_⟩; by_contra hle; set A := E₁ * E₂ + 8 * D * E₂
  have ht : X.dNum x y L * D ≤ (E₂ + 8 * D) + (X.dNum y z L * D + D) :=
    ((mul_le_mul_of_nonneg_right ((X.dNum_symm hy hz L) ▸ X.dNum_triangle hx hz hy L)
      zero_le).trans_eq (by ring)).trans (add_le_add (not_lt.mp hle) le_rfl)
  exact lt_irrefl (A + E₂) (calc
    A + E₂ = (E₁ + 8 * D + 1) * E₂ := by dsimp [A]; ring
    _ ≤ (X.dNum x y k * E₂) * D := by
        rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (add_one_le_iff.mpr hk) zero_le
    _ ≤ (X.dNum x y L * D) * E₁ + 8 * D * E₂ :=
        le_of_le_of_eq (mul_le_mul_of_nonneg_right hc₁ zero_le) (by ring)
    _ ≤ A + (9 * D + X.dNum y z L * D) * E₁ :=
        (add_le_add (mul_le_mul_of_nonneg_right ht zero_le) le_rfl).trans_eq (by dsimp [A]; ring)
    _ < A + E₂ := add_lt_add_of_le_of_lt le_rfl hsum)

/-- Closedness of weak dyadic metric balls under convergence: if $P(n) \to_X x$ and
$d_X(P(n), z) \le 2^{-r}$ for all $n$, then $d_X(x, z) \le 2^{-r}$. -/
theorem distLePow2_limit_of_tendstoMetric {M : TypeStructure} (X : CodedCSMS M)
    {P : M.carrier (.base ⇒ .base ⇒ .base)} {x z : M.carrier (.base ⇒ .base)}
    (hP : ∀ n : M.natCarrier, X.IsPoint (M.app P (M.ofNat n))) (hx : X.IsPoint x)
    (hT : X.TendstoMetric P x) (hz : X.IsPoint z) {r : M.natCarrier}
    (hle : ∀ n : M.natCarrier, X.DistLePow2 (M.app P (M.ofNat n)) z r) : X.DistLePow2 x z r := by
  rw [X.distLePow2_iff]; intro hgt
  obtain ⟨k, hk⟩ := (X.distGtPow2_iff).mp (X.distGtPow2_symm hx hz hgt)
  obtain ⟨N, hN⟩ := (X.tendstoMetric_iff).mp hT (k + 4 + exp2 r)
  exact (X.distLePow2_iff).mp (hle N) (X.distGtPow2_symm hz (hP N)
    (dNum_gt_pow2_slack X hz hx (hP N) hk (X.distLtPow2_symm (hP N) hx (hN N le_rfl))))

section
variable {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)

private noncomputable def opTailIter : M.carrier (.base ⇒ .base ⇒ .base) :=
  (lam hC <| lam hC <| .app (.app (.app (.val (opNatRec0 hA)) v1)
    (.val (M.app (combK hC (.base ⇒ .base) .base) (opMUnpair2 hC hA)))) .here).compile

private theorem tailIter_zero (s : M.natCarrier) :
    M.evalNat1 (M.app (opTailIter hC hA) (M.ofNat s)) 0 = s := by
  simp only [opTailIter, M.evalNat1_def, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
    eval_opNatRec0_zero, M.toNat_ofNat]

section
variable (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
include hQF hI0

private theorem tailIter_succ (s r : M.natCarrier) :
    M.evalNat1 (M.app (opTailIter hC hA) (M.ofNat s)) (r + 1) =
      mUnpair2 (M.evalNat1 (M.app (opTailIter hC hA) (M.ofNat s)) r) := by
  simp only [opTailIter, M.evalNat1_def, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
    eval_opNatRec0_succ, app_combK, app_nat1 (app_opMUnpair2 hC hA hQF hI0), M.toNat_ofNat]

private theorem tailIter_mPair_succ (a s r : M.natCarrier) :
    M.evalNat1 (M.app (opTailIter hC hA) (M.ofNat (mPair a s))) (r + 1) =
      M.evalNat1 (M.app (opTailIter hC hA) (M.ofNat s)) r := by
  let lhs := (lam hC <| .app (.app (.val (opTailIter hC hA)) (.val (M.ofNat (mPair a s))))
    (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))).compile
  have hl (t) : M.evalNat1 lhs t =
      M.evalNat1 (M.app (opTailIter hC hA) (M.ofNat (mPair a s))) (t + 1) := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [lhs, compile_lam, eval_app, eval_val, eval_here, app_nat2 (app_opAdd hA),
      M.toNat_ofNat, ← M.evalNat1_def]
  exact (hl r).symm.trans (ind_eq_of_comb hC hA hQF lhs _
    (by rw [hl 0, tailIter_succ hC hA hQF hI0, tailIter_zero, tailIter_zero, mUnpair2_mPair hI0])
    (fun t ih ↦ by rw [hl (t + 1), tailIter_succ hC hA hQF hI0, ← hl t, ih,
      tailIter_succ hC hA hQF hI0]) r)

private theorem tailIter_rec_add (S : M.carrier (.base ⇒ .base))
    (hS : ∀ t, ∃ a, M.evalNat1 S (t + 1) = mPair a (M.evalNat1 S t)) (d r : M.natCarrier) :
    M.evalNat1 (M.app (opTailIter hC hA) (M.ofNat (M.evalNat1 S (r + d)))) r =
      M.evalNat1 S d := by
  let lhs := (lam hC <| .app (.app (.val (opTailIter hC hA))
    (.app (.val S) (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat d))))) .here).compile
  have hl (t) : M.evalNat1 lhs t =
      M.evalNat1 (M.app (opTailIter hC hA) (M.ofNat (M.evalNat1 S (t + d)))) t := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [lhs, compile_lam, eval_app, eval_val, eval_here, app_nat2 (app_opAdd hA),
      app_base_b S, M.toNat_ofNat, ← M.evalNat1_def]
  have hr (t) : M.evalNat1 (M.app (combK hC .base .base) (M.ofNat (M.evalNat1 S d))) t =
      M.evalNat1 S d := by simp only [M.evalNat1_def, app_combK, M.toNat_ofNat]
  exact (hl r).symm.trans ((ind_eq_of_comb hC hA hQF lhs _ (by rw [hl 0, hr 0, zero_add,
    tailIter_zero]) (fun t ih ↦ by obtain ⟨a, ha⟩ := hS (t + d); rw [hl (t + 1), hr (t + 1),
      show (t + 1) + d = (t + d) + 1 by ring, ha, tailIter_mPair_succ hC hA hQF hI0,
      ← hl t, ih, hr t]) r).trans (hr r))
end

private noncomputable def opAllBalls (X : CodedCSMS M) (E : M.carrier ((.base ⇒ .base) ⇒ .base))
    (P : M.carrier (.base ⇒ .base ⇒ .base)) (ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base)) :
    M.carrier (.base ⇒ .base ⇒ .base ⇒ .base) :=
  let lvl : CombTerm M [.base, .base, .base, .base] .base :=
    .app (.app (.val (opAdd hA)) (.app (.app (.val (opSub hC hA)) v3) .here)) (.val (M.ofNat 3))
  let body : CombTerm M [.base, .base, .base] (.base ⇒ .base) := lam hC <|
    .app (.val E) (.app (.app (.app (.val (X.opDistLtPow2Wit hC hA)) (.app (.val P) v1))
      (.app (.app (.val ptNet) (.app (.val (opMUnpair1 hC hA))
        (.app (.app (.val (opTailIter hC hA)) v2) .here))) lvl)) lvl)
  (lam hC <| lam hC <| lam hC <| .app (.val (opNot01 hC hA))
    (.app (.app (.val (opBddAll hC hA)) body) v2)).compile

private theorem toNat_app_opAllBalls_eq_zero_iff (X : CodedCSMS M) (hQF : M.ModelsQFIA)
    {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    {E : M.carrier ((.base ⇒ .base) ⇒ .base)}
    (hE_zero : ∀ f, M.evalApp2 E f = 0 ↔ ∃ k, M.evalNat1 f k = 0)
    (P : M.carrier (.base ⇒ .base ⇒ .base)) (ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base))
    (j s n : M.natCarrier) :
    M.toNat (M.app (M.app (M.app (opAllBalls hC hA X E P ptNet) (M.ofNat j)) (M.ofNat s))
      (M.ofNat n)) = 0 ↔ ∀ r ≤ j, X.DistLtPow2 (M.app P (M.ofNat n)) (M.app (M.app ptNet
        (M.ofNat (mUnpair1 (M.evalNat1 (M.app (opTailIter hC hA) (M.ofNat s)) r))))
        (M.ofNat (subM j r + 3))) (subM j r + 3) := by
  have hba (b) : M.toNat (M.app (M.app (opBddAll hC hA) b) (M.ofNat j)) ≠ 0 ↔
      ∀ r ≤ j, M.toNat (M.app b (M.ofNat r)) = 0 :=
    ⟨fun h ↦ (toNat_app_opBddAll_eq_one_iff hC hA hQF _ _).mp (eq_one_of_le_one_of_ne_zero
      (toNat_app_opBddAll_le hC hA b j) h), fun h ↦ ((toNat_app_opBddAll_eq_one_iff hC hA hQF
      _ _).mpr h).symm ▸ one_ne_zero⟩
  dsimp only [opAllBalls]; simp only [compile_lam3, eval_app, eval_val, eval_v2, app_opNot01_b,
    M.toNat_ofNat, ite_one_zero_eq_zero_iff, hba]
  refine forall_congr' fun r ↦ imp_congr_right fun _ ↦ ?_
  simp only [eval_lam, eval_app, eval_val, eval_here, eval_v1, eval_v2, eval_v3,
    app_opSub hC hA hQF, app_nat2 (app_opAdd hA), app_base_b (M.app (opTailIter hC hA)
      (M.ofNat s)), app_nat1 (app_opMUnpair1 hC hA hQF hI0), M.toNat_ofNat, ← M.evalApp2_def E,
    hE_zero]
  exact (exists_congr fun k ↦ X.evalNat1_opDistLtPow2Wit_eq_zero_iff hC hA _ _ _ k).trans
    (X.distLtPow2_iff).symm
end

private theorem exists_max_prefix {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) (Nfun : M.carrier (.base ⇒ .base))
    (L : M.natCarrier) : ∃ B : M.natCarrier, ∀ i ≤ L, M.evalNat1 Nfun i ≤ B := by
  let stepMax := (lam hC <| lam hC <| .app (.app (.val (opMax hC hA)) .here)
    (.app (.val Nfun) (.app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 1))))).compile
  let maxPref := M.app (M.app (opNatRec0 hA) (M.ofNat (M.evalNat1 Nfun 0))) stepMax
  have hmaxS (t) : M.evalNat1 maxPref (t + 1) =
      max (M.evalNat1 maxPref t) (M.evalNat1 Nfun (t + 1)) := by
    conv_lhs => rw [M.evalNat1_def]; dsimp only [maxPref]; rw [eval_opNatRec0_succ]
    change M.toNat (M.app (M.app stepMax (M.ofNat t)) (M.app maxPref (M.ofNat t))) = _
    simp only [stepMax, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
      app_nat2 (app_opAdd hA), app_base_b Nfun, M.toNat_ofNat]
    rw [← M.ofNat_toNat (M.app maxPref (M.ofNat t)), toNat_app_opMax, ← M.evalNat1_def]
  refine ⟨M.evalNat1 maxPref L, fun i hi ↦ ?_⟩; obtain ⟨d, rfl⟩ := exists_add_of_le hi
  let p := (lam hC <| .app (.app (.val (opLeInd hA)) (.val (M.app Nfun (M.ofNat i))))
    (.app (.val maxPref) (.app (.app (.val (opAdd hA)) (.val (M.ofNat i))) .here))).compile
  have hp (t) : M.evalNat1 p t = M.toNat (M.app (M.app (opLeInd hA) (M.ofNat (M.evalNat1 Nfun i)))
      (M.ofNat (M.evalNat1 maxPref (i + t)))) := by
    conv_lhs => rw [M.evalNat1_def]; simp only [p, compile_lam, eval_app, eval_val, eval_here,
      app_nat2 (app_opAdd hA), app_base_b Nfun, app_base_b maxPref, M.toNat_ofNat]
  refine hQF.ind_bool hC hA p (fun t ↦ (hp t).symm ▸ eval_opLeInd_le hA _ _)
    (fun t ↦ M.evalNat1 Nfun i ≤ M.evalNat1 maxPref (i + t))
    (fun t ↦ (hp t).symm ▸ eval_opLeInd_eq_one_iff hA _ _) ?_ (fun t ih ↦ ?_) d
  · rw [add_zero]; rcases eq_zero_or_succ i with rfl | ⟨i', rfl⟩
    · simp only [maxPref, M.evalNat1_def, eval_opNatRec0_zero, M.toNat_ofNat, le_rfl]
    · rw [hmaxS]; exact le_max_right _ _
  · rw [show i + (t + 1) = (i + t) + 1 by ring, hmaxS]; exact le_trans ih (le_max_left _ _)

/-- Bolzano--Weierstrass for compact coded complete separable metric spaces (with explicit
total-boundedness witness `(lenSeq, ptNet)`): over $\mathsf{RCA}_0^\omega + (\exists^2)$, every
sequence of points in `X` admits a strictly increasing convergent subsequence. -/
theorem exists_convergent_subseq_of_isCompactWitness {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hEx : M.ModelsExists2) {X : CodedCSMS M} {lenSeq : M.carrier (.base ⇒ .base)}
    {ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base)}
    (hWit : X.IsCompactWitness lenSeq ptNet) {P : M.carrier (.base ⇒ .base ⇒ .base)}
    (hP : ∀ n : M.natCarrier, X.IsPoint (M.app P (M.ofNat n))) :
    ∃ (π : M.carrier (.base ⇒ .base)) (x : M.carrier (.base ⇒ .base)),
      (∀ k : M.natCarrier, M.evalNat1 π k < M.evalNat1 π (k + 1)) ∧ X.IsPoint x ∧
        ∀ m : M.natCarrier, ∃ N : M.natCarrier, ∀ k : M.natCarrier, N ≤ k →
          X.DistLtPow2 (M.app P (M.ofNat (M.evalNat1 π k))) x m := by
  classical
  rw [X.isCompactWitness_iff] at hWit; obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := modelsISigma0_of_isRCA0Omega hRCA
  obtain ⟨μ, hμ⟩ := hRCA.modelsExists2_iff_modelsMu.mp hEx
  -- Step 1: Build coded predicates for simultaneous ball membership and infinite recurrence.
  obtain ⟨E, _, hE_zero⟩ := hEx; let allBalls := opAllBalls hC hA X E P ptNet
  let allB (j s n : M.natCarrier) : Prop :=
    M.toNat (M.app (M.app (M.app allBalls (M.ofNat j)) (M.ofNat s)) (M.ofNat n)) = 0
  have hAll_iff := toNat_app_opAllBalls_eq_zero_iff hC hA X hQF hI0 hE_zero P ptNet
  let hasAboveOp : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base) := (lam hC <| lam hC <| lam hC <|
    .app (.val E) (lam hC <| .app (.app (.app (.val allBalls) v3) v2)
      (.app (.app (.val (opAdd hA)) v1) .here))).compile
  have hAbove_iff (j s N) : M.toNat (M.app (M.app (M.app hasAboveOp (M.ofNat j)) (M.ofNat s))
      (M.ofNat N)) = 0 ↔ ∃ n ≥ N, allB j s n := by
    simp only [hasAboveOp, compile_lam3, eval_app, eval_val, ← M.evalApp2_def E, hE_zero,
      M.evalNat1_def, eval_lam, eval_here, eval_v1, eval_v2, eval_v3, app_nat2 (app_opAdd hA),
      M.toNat_ofNat]
    exact ⟨fun ⟨d, hd⟩ ↦ ⟨N + d, le_self_add, hd⟩, fun ⟨n, hn, h0⟩ ↦
      let ⟨d, hd⟩ := exists_add_of_le hn; ⟨d, hd ▸ h0⟩⟩
  let infManyTest : M.carrier (.base ⇒ .base ⇒ .base) := (lam hC <| lam hC <| .app (.val E)
    (lam hC <| .app (.val (opNot01 hC hA))
      (.app (.app (.app (.val hasAboveOp) v2) v1) .here))).compile
  let InfMany (j s : M.natCarrier) : Prop := ∀ N, ∃ n ≥ N, allB j s n
  have hInf_zero (j s) : M.toNat (M.app (M.app infManyTest (M.ofNat j)) (M.ofNat s)) = 0 ↔
      ¬ InfMany j s := by
    simp only [infManyTest, compile_lam2, eval_app, eval_val, ← M.evalApp2_def E, hE_zero]
    rw [not_forall]; refine exists_congr fun N ↦ ?_
    simp only [M.evalNat1_def, eval_lam, eval_app, eval_val, eval_here, eval_v1, eval_v2,
      app_opNot01_b, M.toNat_ofNat, ite_one_zero_eq_zero_iff, hAbove_iff j s N]
  -- Step 2: Finite pigeonhole principle over the coded net at each level.
  have hPigeon (j' s L) (hcov : ∀ N, ∃ n ≥ N, ∃ i ≤ L, allB j' (mPair i s) n) :
      ∃ i ≤ L, InfMany j' (mPair i s) := by
    by_contra hnot; push Not at hnot
    let badTest : M.carrier (.base ⇒ .base ⇒ .base) := (lam hC <| lam hC <| .app (.app (.val
      (opMul hA)) (.app (.app (.val (opLeInd hA)) v1) (.val (M.ofNat L)))) (.app (.val
      (opNot01 hC hA)) (.app (.app (.app (.val hasAboveOp) (.val (M.ofNat j')))
        (.app (.app (.val (opMPair hC hA)) v1) (.val (M.ofNat s)))) .here))).compile
    have hbad (i N) : M.toNat (M.app (M.app badTest (M.ofNat i)) (M.ofNat N)) = 0 ↔
        (i ≤ L → ¬ ∃ n ≥ N, allB j' (mPair i s) n) := by
      simp only [badTest, compile_lam2, eval_app, eval_val, eval_here, eval_v1, app_opLeInd_b,
        app_nat2 (app_opMPair hC hA hQF), app_opNot01_b, app_nat2 (app_opMul hA), M.toNat_ofNat,
        mul_eq_zero, ite_one_zero_eq_zero_iff, hAbove_iff, imp_iff_not_or]
    obtain ⟨Nfun, hNfun⟩ := hRCA.modelsQFAC00 badTest fun i ↦ if hi : i ≤ L then
        let ⟨N, hN⟩ := not_forall.mp (hnot i hi); ⟨N, (hbad i N).mpr fun _ ↦ hN⟩
      else ⟨0, (hbad i 0).mpr (absurd · hi)⟩
    obtain ⟨B, hB⟩ := exists_max_prefix hC hA hQF Nfun L; obtain ⟨n, hn, i, hi, hn0⟩ := hcov B
    exact (hbad i (M.evalNat1 Nfun i)).mp (hNfun i) hi ⟨n, le_trans (hB i hi) hn, hn0⟩
  have hInf0 : ∃ i ≤ M.evalNat1 lenSeq 3, InfMany 0 (mPair i 0) :=
    hPigeon 0 0 (M.evalNat1 lenSeq 3) fun N ↦ by
      obtain ⟨i, hi, hid⟩ := hWit.2 (M.app P (M.ofNat N)) (hP N) 3; refine ⟨N, le_rfl, i, hi, ?_⟩
      dsimp only [allB]; rw [hAll_iff]; rintro r hr; obtain rfl := le_antisymm hr zero_le
      simpa only [subM_self, zero_add, tailIter_zero, mUnpair1_mPair hI0] using
        X.distLtPow2_symm (hWit.1 3 i hi) (hP N) hid
  have hInfStep (j s) (hinf : InfMany j s) : ∃ i ≤ M.evalNat1 lenSeq (j + 4),
      InfMany (j + 1) (mPair i s) := hPigeon (j + 1) s (M.evalNat1 lenSeq (j + 4)) fun N ↦ by
    obtain ⟨n, hn, hn0⟩ := hinf N; have hPrev := (hAll_iff j s n).mp hn0
    obtain ⟨i, hi, hid⟩ := hWit.2 (M.app P (M.ofNat n)) (hP n) (j + 4); refine ⟨n, hn, i, hi, ?_⟩
    dsimp only [allB]; rw [hAll_iff]; intro r hr; rcases eq_zero_or_succ r with rfl | ⟨r', rfl⟩
    · simpa only [subM_zero, tailIter_zero, mUnpair1_mPair hI0, show (j + 1) + 3 = j + 4 by ring]
        using X.distLtPow2_symm (hWit.1 (j + 4) i hi) (hP n) hid
    · have hr'le : r' ≤ j := lt_add_one_iff.mp (add_one_le_iff.mp hr)
      obtain ⟨d, rfl⟩ := exists_add_of_le hr'le
      have hPrev' := hPrev r' hr'le; rw [add_subM_cancel_left] at hPrev'
      rw [add_right_comm, add_subM_cancel_left, tailIter_mPair_succ hC hA hQF hI0]; exact hPrev'
  -- Step 3: Construct the nested sequence `S` of infinitely populated net balls.
  let candPred : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base) := (lam hC <| lam hC <| lam hC <|
    .app (.val (opNot01 hC hA)) (.app (.app (.val infManyTest) v2)
      (.app (.app (.val (opMPair hC hA)) .here) v1))).compile
  have hCand_iff (j s i) : M.evalNat1 (M.app (M.app candPred (M.ofNat j)) (M.ofNat s)) i = 0 ↔
      InfMany j (mPair i s) := by
    simp only [candPred, M.evalNat1_def, compile_lam3, eval_app, eval_val, eval_here, eval_v1,
      eval_v2, app_nat2 (app_opMPair hC hA hQF), app_opNot01_b, M.toNat_ofNat,
      ite_one_zero_eq_zero_iff, hInf_zero, not_not]
  let bMin (j s b : M.natCarrier) := M.toNat (M.app (M.app (opBddMin hC hA)
    (M.app (M.app candPred (M.ofNat j)) (M.ofNat s))) (M.ofNat b))
  have hbMin {j s b} (h : ∃ i ≤ b, InfMany j (mPair i s)) :
      bMin j s b ≤ b ∧ InfMany j (mPair (bMin j s b) s) :=
    let sp := opBddMin_spec hC hA hQF (M.app (M.app candPred (M.ofNat j)) (M.ofNat s)) b
    ⟨sp.1, (hCand_iff j s _).mp (sp.2.2.1.mpr
      (let ⟨i, hi, hinf⟩ := h; ⟨i, hi, (hCand_iff j s i).mpr hinf⟩))⟩
  let i₀ := bMin 0 0 (M.evalNat1 lenSeq 3); have hi₀ := hbMin hInf0
  let stepS : M.carrier (.base ⇒ .base ⇒ .base) := (lam hC <| lam hC <| .app (.app (.val
    (opMPair hC hA)) (.app (.app (.val (opBddMin hC hA)) (.app (.app (.val candPred)
      (.app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 1)))) .here)) (.app (.val lenSeq)
      (.app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 4)))))) .here).compile
  let S := M.app (M.app (opNatRec0 hA) (M.ofNat (mPair i₀ 0))) stepS
  have hS0 : M.evalNat1 S 0 = mPair i₀ 0 := by
    simp only [S, M.evalNat1_def, eval_opNatRec0_zero, M.toNat_ofNat]
  have hS_succ (j) : M.evalNat1 S (j + 1) =
      mPair (bMin (j + 1) (M.evalNat1 S j) (M.evalNat1 lenSeq (j + 4))) (M.evalNat1 S j) := by
    conv_lhs => rw [M.evalNat1_def]; dsimp only [S]
    rw [eval_opNatRec0_succ, ← M.ofNat_toNat (M.app S (M.ofNat j)), ← M.evalNat1_def S]
    simp only [stepS, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
      app_nat2 (app_opAdd hA), app_base_b lenSeq, app_nat2 (app_opMPair hC hA hQF),
      M.toNat_ofNat]; rfl
  have hS_inf : ∀ j, InfMany j (M.evalNat1 S j) := by
    let p := (lam hC <| .app (.val (opBool hC hA))
      (.app (.app (.val infManyTest) .here) (.app (.val S) .here))).compile
    have hp (j) : M.evalNat1 p j = M.evalNat1 (opBool hC hA)
        (M.toNat (M.app (M.app infManyTest (M.ofNat j)) (M.ofNat (M.evalNat1 S j)))) := by
      conv_lhs => rw [M.evalNat1_def]
      simp only [p, compile_lam, eval_app, eval_val, eval_here, app_base_b S, M.toNat_ofNat]
      conv_rhs => rw [M.evalNat1_def, M.ofNat_toNat]
    exact hQF.ind_bool hC hA p (fun j ↦ (hp j).symm ▸ evalNat1_opBool_le hC hA _)
      (fun j ↦ InfMany j (M.evalNat1 S j)) (fun j ↦ (hp j).symm ▸
        (evalNat1_opBool_eq_one_iff hC hA _).trans ((hInf_zero _ _).not.trans not_not))
      (hS0 ▸ hi₀.2) fun j hj ↦ hS_succ j ▸ (hbMin (hInfStep j _ hj)).2
  have hS_len (j : M.natCarrier) : mUnpair1 (M.evalNat1 S j) ≤ M.evalNat1 lenSeq (j + 3) := by
    rcases eq_zero_or_succ j with rfl | ⟨j', rfl⟩
    · simpa only [hS0, zero_add, mUnpair1_mPair hI0] using hi₀.1
    · rw [hS_succ, mUnpair1_mPair hI0, show (j' + 1) + 3 = j' + 4 by ring]
      exact (hbMin (hInfStep j' _ (hS_inf j'))).1
  -- Step 4: Extract the strictly increasing subsequence `π` and take its Cauchy limit.
  let nextCand : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base) := (lam hC <| lam hC <| lam hC <|
    .app (.app (.app (.val allBalls) v2) (.app (.val S) v2))
      (.app (.app (.val (opAdd hA)) v1) .here)).compile
  let stepPi : M.carrier (.base ⇒ .base ⇒ .base) := (lam hC <| lam hC <| .app (.app (.val
    (opAdd hA)) (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))) (.app (.val μ)
      (.app (.app (.val nextCand) (.app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 1))))
        (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))))).compile
  let π := M.app (M.app (opNatRec0 hA) (M.ofNat (M.evalApp2 μ (M.app (M.app allBalls (M.ofNat 0))
    (M.ofNat (M.evalNat1 S 0)))))) stepPi
  have hπ_step (k) : M.evalNat1 π (k + 1) = (M.evalNat1 π k + 1) + M.evalApp2 μ
      (M.app (M.app nextCand (M.ofNat (k + 1))) (M.ofNat (M.evalNat1 π k + 1))) := by
    conv_lhs => rw [M.evalNat1_def]; dsimp only [π]
    rw [eval_opNatRec0_succ, ← M.ofNat_toNat (M.app π (M.ofNat k)), ← M.evalNat1_def π]
    simp only [stepPi, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
      app_nat2 (app_opAdd hA), M.toNat_ofNat]; rfl
  have hπ_ball (k : M.natCarrier) : allB k (M.evalNat1 S k) (M.evalNat1 π k) := by
    rcases eq_zero_or_succ k with rfl | ⟨k', rfl⟩
    · simp only [allB, π, M.evalNat1_def, eval_opNatRec0_zero, M.toNat_ofNat]
      obtain ⟨n, _, hn0⟩ := hS_inf 0 0; exact (hμ _ ⟨n, hn0⟩).1
    · let predK := M.app (M.app nextCand (M.ofNat (k' + 1))) (M.ofNat (M.evalNat1 π k' + 1))
      have hpK (d) : M.evalNat1 predK d = M.toNat (M.app (M.app (M.app allBalls
          (M.ofNat (k' + 1))) (M.ofNat (M.evalNat1 S (k' + 1))))
          (M.ofNat ((M.evalNat1 π k' + 1) + d))) := by
        conv_lhs => rw [M.evalNat1_def]
        simp only [predK, nextCand, compile_lam3, eval_app, eval_val, eval_here, eval_v1,
          eval_v2, app_nat2 (app_opAdd hA), app_base_b S, M.toNat_ofNat]
      obtain ⟨n, hn, hn0⟩ := hS_inf (k' + 1) (M.evalNat1 π k' + 1)
      obtain ⟨d₀, rfl⟩ := exists_add_of_le hn
      dsimp only [allB]; rw [hπ_step, ← hpK]; exact (hμ predK ⟨d₀, (hpK d₀).symm ▸ hn0⟩).1
  let P' := M.app (M.app (combB hC .base .base (.base ⇒ .base)) P) π
  have hP'_eq (k) : M.app P' (M.ofNat k) = M.app P (M.ofNat (M.evalNat1 π k)) := by
    simp only [P', app_combB, app_base_b π, M.toNat_ofNat]
  have hcauchy (m n) (hmn : m ≤ n) :
      X.DistLePow2 (M.app P' (M.ofNat m)) (M.app P' (M.ofNat n)) (m + 1) := by
    obtain ⟨r, hr⟩ := exists_add_of_le hmn; obtain rfl : n = r + m := by rw [hr, add_comm]
    rw [hP'_eq, hP'_eq]
    have h1 := (hAll_iff m (M.evalNat1 S m) (M.evalNat1 π m)).mp (hπ_ball m) 0 zero_le
    have h2 := (hAll_iff (r + m) (M.evalNat1 S (r + m)) (M.evalNat1 π (r + m))).mp
      (hπ_ball (r + m)) r le_self_add
    rw [tailIter_rec_add hC hA hQF hI0 S (fun t ↦ ⟨_, hS_succ t⟩) m r, add_subM_cancel_left] at h2
    simp only [subM_zero, tailIter_zero] at h1
    have hm12 : (m + 1) + 1 ≤ m + 3 := (show m + 3 = ((m + 1) + 1) + 1 by ring) ▸ le_self_add
    exact X.distLePow2_of_distLtPow2 (hP _) (hP _) (X.distLtPow2_triangle (hP _)
      (hWit.1 (m + 3) _ (hS_len m)) (hP _) (X.distLtPow2_mono hm12 h1)
      (X.distLtPow2_symm (hP _) (hWit.1 (m + 3) _ (hS_len m)) (X.distLtPow2_mono hm12 h2)))
  obtain ⟨hx, hT⟩ := X.isPoint_and_tendsto_limPointOp hC hA (fun n ↦ hP'_eq n ▸ hP _) hcauchy
  refine ⟨π, M.app (X.limPointOp hC hA) P', fun k ↦ hπ_step k ▸ lt_of_lt_of_le
    (ExpArith.lt_add_one _) le_self_add, hx, fun m ↦
      let ⟨N, hN⟩ := (X.tendstoMetric_iff).mp hT m; ⟨N, fun k hk ↦ hP'_eq k ▸ hN k hk⟩⟩

/-- Bolzano--Weierstrass for compact coded complete separable metric spaces: over
$\mathsf{RCA}_0^\omega + (\exists^2)$, every sequence in a compact `CodedCSMS` admits a strictly
increasing convergent subsequence. -/
theorem exists_convergent_subseq_of_isCompact {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hEx : M.ModelsExists2) {X : CodedCSMS M} (hCmp : X.IsCompact)
    {P : M.carrier (.base ⇒ .base ⇒ .base)}
    (hP : ∀ n : M.natCarrier, X.IsPoint (M.app P (M.ofNat n))) :
    ∃ (π : M.carrier (.base ⇒ .base)) (x : M.carrier (.base ⇒ .base)),
      (∀ k : M.natCarrier, M.evalNat1 π k < M.evalNat1 π (k + 1)) ∧ X.IsPoint x ∧
        ∀ m : M.natCarrier, ∃ N : M.natCarrier, ∀ k : M.natCarrier, N ≤ k →
          X.DistLtPow2 (M.app P (M.ofNat (M.evalNat1 π k))) x m :=
  let ⟨_, _, hWit⟩ := (X.isCompact_iff).mp hCmp
  exists_convergent_subseq_of_isCompactWitness hRCA hEx hWit hP

/-- Metric-convergence form of Bolzano--Weierstrass: packages the extracted subsequence
$P'(k) = P(\pi(k))$ together with `X.TendstoMetric P' x`. -/
theorem exists_tendstoMetric_subseq_of_isCompact {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hEx : M.ModelsExists2) {X : CodedCSMS M} (hCmp : X.IsCompact)
    {P : M.carrier (.base ⇒ .base ⇒ .base)}
    (hP : ∀ n : M.natCarrier, X.IsPoint (M.app P (M.ofNat n))) :
    ∃ (π : M.carrier (.base ⇒ .base)) (P' : M.carrier (.base ⇒ .base ⇒ .base))
      (x : M.carrier (.base ⇒ .base)),
      (∀ k : M.natCarrier, M.evalNat1 π k < M.evalNat1 π (k + 1)) ∧
      (∀ k : M.natCarrier, M.app P' (M.ofNat k) = M.app P (M.ofNat (M.evalNat1 π k))) ∧
      X.IsPoint x ∧ X.TendstoMetric P' x := by
  obtain ⟨hC, _⟩ := M.isRCA0Omega_iff.mp hRCA
  obtain ⟨π, x, hmono, hx, hconv⟩ := exists_convergent_subseq_of_isCompact hRCA hEx hCmp hP
  let P' := M.app (M.app (combB hC .base .base (.base ⇒ .base)) P) π
  have hP' (k) : M.app P' (M.ofNat k) = M.app P (M.ofNat (M.evalNat1 π k)) := by
    simp only [P', app_combB, app_base_b π, M.toNat_ofNat]
  exact ⟨π, P', x, hmono, hP', hx, (X.tendstoMetric_iff).mpr fun m ↦
    let ⟨N, hN⟩ := hconv m; ⟨N, fun k hk ↦ hP' k ▸ hN k hk⟩⟩

end CodedCSMS

/-! ### 2. Kohlenbach's Uniform Continuity Modulus Theorem `(MUC) → (M)` -/

private theorem dNum_add_two_lt_40_of_distLtPow2 {M : TypeStructure} (X : CodedCSMS M)
    {p q : M.carrier (.base ⇒ .base)} (hp : X.IsPoint p) (hq : X.IsPoint q)
    {m : M.natCarrier} (h : X.DistLtPow2 p q m) : X.dNum p q (m + 2) < 40 := by
  obtain ⟨k, hk⟩ := (X.distLtPow2_iff).mp h
  have hm5 : exp2 ((m + 2) + 3) = 32 * exp2 m :=
    (show (m + 2) + 3 = m + 5 by ring) ▸ exp2_add_five m
  have h32 : (0 : M.natCarrier) < 32 := pos_of_eq_succ (show (32 : M.natCarrier) = 31 + 1 by ring)
  refine lt_of_mul_lt_pos_right (c := exp2 (k + 3)) ?_
  rcases le_total k (m + 2) with hkm | hmk
  · exact ((X.dNum_cauchy hp hq hkm).2.trans_eq (by rw [hm5]; ring)).trans_lt
      ((mul_lt_mul_of_pos_left hk h32).trans_le
        (le_of_le_of_eq (le_self_add : _ ≤ _ + 8 * exp2 (k + 3)) (by ring)))
  · refine (hm5 ▸ (X.dNum_cauchy hp hq hmk).1).trans_lt ?_
    rw [mul_left_comm, show 40 * exp2 (k + 3) = 32 * exp2 (k + 3) + 8 * exp2 (k + 3) by ring]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right le_self_add zero_le) hk) h32) le_rfl

section
variable {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)

private noncomputable def opEncode : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
  (lam hC <| lam hC <| .app (.app (.val (opEqInd hA)) (.app (.val (opMUnpair2 hC hA)) .here))
    (.app v1 (.app (.val (opMUnpair1 hC hA)) .here))).compile

private noncomputable def opDecIdx (lenSeq : M.carrier (.base ⇒ .base)) :
    M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
  (lam hC <| lam hC <| .app (.app (.val (opBddMin hC hA)) (lam hC <| .app (.val (opNot01 hC hA))
    (.app v2 (.app (.app (.val (opMPair hC hA)) v1) .here)))) (.app (.val lenSeq)
      (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 8))))).compile

private theorem opDecIdx_le (hQF : M.ModelsQFIA) (lenSeq α : M.carrier (.base ⇒ .base))
    (j : M.natCarrier) :
    M.evalNat1 (M.app (opDecIdx hC hA lenSeq) α) j ≤ M.evalNat1 lenSeq (j + 8) := by
  conv_lhs => rw [M.evalNat1_def]
  simp only [opDecIdx, compile_lam2, eval_app, eval_val, eval_here, app_nat2 (app_opAdd hA),
    app_base_b lenSeq, M.toNat_ofNat]; exact (opBddMin_spec hC hA hQF _ _).1

section
variable (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
include hQF hI0

private theorem opEncode_eval (g : M.carrier (.base ⇒ .base)) (i : M.natCarrier)
    [Decidable (mUnpair2 i = M.evalNat1 g (mUnpair1 i))] : M.evalNat1 (M.app (opEncode hC hA) g)
      i = if mUnpair2 i = M.evalNat1 g (mUnpair1 i) then 1 else 0 := by
  conv_lhs => rw [M.evalNat1_def]
  simp only [opEncode, compile_lam2, eval_app, eval_val, eval_here, eval_v1, app_nat1
    (app_opMUnpair1 hC hA hQF hI0), app_nat1 (app_opMUnpair2 hC hA hQF hI0), app_base_b g,
    M.toNat_ofNat]
  exact (congrArg M.toNat (bool_app_eq_ite _ _ (eval_opEqInd_le hA _ _)
    (eval_opEqInd_eq_one_iff hA _ _))).trans (M.toNat_ofNat _)

private theorem isBinSeq_opEncode (g : M.carrier (.base ⇒ .base)) :
    M.IsBinSeq (M.app (opEncode hC hA) g) := fun i ↦ by
  classical rw [opEncode_eval hC hA hQF hI0]; split_ifs <;> simp [zero_le]

private theorem opDecIdx_opEncode (lenSeq g : M.carrier (.base ⇒ .base)) (j : M.natCarrier)
    (hg : M.evalNat1 g j ≤ M.evalNat1 lenSeq (j + 8)) : M.evalNat1 (M.app (opDecIdx hC hA lenSeq)
      (M.app (opEncode hC hA) g)) j = M.evalNat1 g j := by
  classical
  let P := (lam hC (Γ := [.base, .base ⇒ .base]) <| .app (.val (opNot01 hC hA))
    (.app v2 (.app (.app (.val (opMPair hC hA)) v1) .here))).eval
    (M.ofNat j, M.app (opEncode hC hA) g, PUnit.unit)
  have hP_iff (t) : M.evalNat1 P t = 0 ↔ t = M.evalNat1 g j := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [P, eval_lam, eval_app, eval_val, eval_here, eval_v1, eval_v2,
      app_nat2 (app_opMPair hC hA hQF), app_base_b (M.app (opEncode hC hA) g),
      opEncode_eval hC hA hQF hI0, mUnpair1_mPair hI0, mUnpair2_mPair hI0, app_opNot01_b,
      M.toNat_ofNat, ite_one_zero_eq_zero_iff, not_not]
  conv_lhs => rw [M.evalNat1_def]
  simp only [opDecIdx, compile_lam2, eval_app, eval_val, eval_here, app_nat2 (app_opAdd hA),
    app_base_b lenSeq, M.toNat_ofNat]
  exact (hP_iff _).mp ((opBddMin_spec hC hA hQF P _).2.2.1.mpr ⟨_, hg, (hP_iff _).mpr rfl⟩)
end
end

private noncomputable def statePt {M : TypeStructure}
    (ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base)) (st : M.natCarrier) :
    M.carrier (.base ⇒ .base) :=
  M.app (M.app ptNet (M.ofNat (mUnpair2 st))) (M.ofNat (mUnpair1 st + 8))

section
variable {M : TypeStructure} (X : CodedCSMS M) (hC : M.HasCombinators) (hA : M.HasArithOps)
  (lenSeq : M.carrier (.base ⇒ .base)) (ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base))

private noncomputable def opThetaStateStep :
    M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base ⇒ .base) :=
  let prevPt : CombTerm M [.base, .base, .base ⇒ .base] (.base ⇒ .base) := .app (.app (.val ptNet)
    (.app (.val (opMUnpair2 hC hA)) .here)) (.app (.app (.val (opAdd hA))
      (.app (.val (opMUnpair1 hC hA)) .here)) (.val (M.ofNat 8)))
  let j1 := .app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 1))
  let candIdx := .app (.app (.val (opDecIdx hC hA lenSeq)) v2) j1
  let dVal := .app (.app (.app (.val (X.opDNum hC hA)) prevPt) (.app (.app (.val ptNet) candIdx)
    (.app (.app (.val (opAdd hA)) j1) (.val (M.ofNat 8)))))
    (.app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 8)))
  (lam hC <| lam hC <| lam hC <| .app (.app (.app (.val (opIte01 hC hA)) (.app (.app (.val
    (opLeInd hA)) dVal) (.val (M.ofNat 40)))) (.app (.app (.val (opMPair hC hA)) j1) candIdx))
    .here).compile

private noncomputable def opThetaState : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
  (lam hC <| .app (.app (.val (opNatRec0 hA)) (.app (.app (.val (opMPair hC hA))
    (.val (M.ofNat 0))) (.app (.app (.val (opDecIdx hC hA lenSeq)) .here) (.val (M.ofNat 0)))))
    (.app (.val (opThetaStateStep X hC hA lenSeq ptNet)) .here)).compile

private noncomputable def statePtSeq : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base ⇒ .base) :=
  let st : CombTerm M [.base, .base ⇒ .base] .base :=
    .app (.app (.val (opThetaState X hC hA lenSeq ptNet)) v1) .here
  (lam hC <| lam hC <| .app (.app (.val ptNet) (.app (.val (opMUnpair2 hC hA)) st))
    (.app (.app (.val (opAdd hA)) (.app (.val (opMUnpair1 hC hA)) st))
      (.val (M.ofNat 8)))).compile

private noncomputable def opTheta : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
  M.app (M.app (combB hC (.base ⇒ .base) (.base ⇒ .base ⇒ .base) (.base ⇒ .base))
    (X.limPointOp hC hA)) (statePtSeq X hC hA lenSeq ptNet)

private theorem opThetaState_zero (hQF : M.ModelsQFIA) (α : M.carrier (.base ⇒ .base)) :
    M.evalNat1 (M.app (opThetaState X hC hA lenSeq ptNet) α) 0 =
      mPair 0 (M.evalNat1 (M.app (opDecIdx hC hA lenSeq) α) 0) := by
  conv_lhs => rw [M.evalNat1_def]
  simp only [opThetaState, compile_lam, eval_app, eval_val, eval_here, eval_opNatRec0_zero,
    app_base_b (M.app (opDecIdx hC hA lenSeq) α), app_nat2 (app_opMPair hC hA hQF), M.toNat_ofNat]

section
variable (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
include hQF hI0

private theorem opThetaState_succ (α : M.carrier (.base ⇒ .base)) (j : M.natCarrier) :
    M.evalNat1 (M.app (opThetaState X hC hA lenSeq ptNet) α) (j + 1) =
      if X.dNum (statePt ptNet (M.evalNat1 (M.app (opThetaState X hC hA lenSeq ptNet) α) j))
          (M.app (M.app ptNet (M.ofNat (M.evalNat1 (M.app (opDecIdx hC hA lenSeq) α) (j + 1))))
            (M.ofNat ((j + 1) + 8))) (j + 8) ≤ 40 then
        mPair (j + 1) (M.evalNat1 (M.app (opDecIdx hC hA lenSeq) α) (j + 1))
      else M.evalNat1 (M.app (opThetaState X hC hA lenSeq ptNet) α) j := by
  classical
  have hrec : M.app (M.app (opThetaState X hC hA lenSeq ptNet) α) (M.ofNat (j + 1)) =
      M.app (M.app (M.app (opThetaStateStep X hC hA lenSeq ptNet) α) (M.ofNat j))
        (M.app (M.app (opThetaState X hC hA lenSeq ptNet) α) (M.ofNat j)) := by
    simp only [opThetaState, compile_lam, eval_app, eval_val, eval_here, eval_opNatRec0_succ]
  conv_lhs => rw [M.evalNat1_def]
  simp only [hrec, opThetaStateStep, compile_lam3, eval_app, eval_val, eval_here, eval_v1, eval_v2,
    app_base_b (M.app (opThetaState X hC hA lenSeq ptNet) α), app_nat2 (app_opAdd hA),
    app_nat1 (app_opMUnpair1 hC hA hQF hI0), app_nat1 (app_opMUnpair2 hC hA hQF hI0),
    app_base_b (M.app (opDecIdx hC hA lenSeq) α), app_nat2 (app_opMPair hC hA hQF),
    ofNat_toNat_eq _ _ (X.toNat_app_opDNum hC hA _ _ _), app_opLeInd_b, app_opIte01_b,
    M.toNat_ofNat]
  change (if (if X.dNum (statePt ptNet _) _ (j + 8) ≤ 40 then 1 else 0) = 0 then _ else _) = _
  split_ifs <;> simp_all

private theorem statePtSeq_app (α : M.carrier (.base ⇒ .base)) (m : M.natCarrier) :
    M.app (M.app (statePtSeq X hC hA lenSeq ptNet) α) (M.ofNat m) =
      statePt ptNet (M.evalNat1 (M.app (opThetaState X hC hA lenSeq ptNet) α) m) := by
  simp only [statePtSeq, statePt, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
    app_base_b (M.app (opThetaState X hC hA lenSeq ptNet) α), app_nat2 (app_opAdd hA),
    app_nat1 (app_opMUnpair1 hC hA hQF hI0), app_nat1 (app_opMUnpair2 hC hA hQF hI0),
    M.toNat_ofNat]

private theorem opThetaState_inv (α : M.carrier (.base ⇒ .base)) (j : M.natCarrier) :
    let st := M.evalNat1 (M.app (opThetaState X hC hA lenSeq ptNet) α) j
    mUnpair2 st ≤ M.evalNat1 lenSeq (mUnpair1 st + 8) := by
  let thSt := M.app (opThetaState X hC hA lenSeq ptNet) α
  let p := (lam hC <| .app (.app (.val (opLeInd hA)) (.app (.val (opMUnpair2 hC hA))
    (.app (.val thSt) .here))) (.app (.val lenSeq) (.app (.app (.val (opAdd hA))
      (.app (.val (opMUnpair1 hC hA)) (.app (.val thSt) .here))) (.val (M.ofNat 8))))).compile
  have hp (t) : M.evalNat1 p t = M.toNat (M.app (M.app (opLeInd hA) (M.ofNat (mUnpair2
      (M.evalNat1 thSt t)))) (M.ofNat (M.evalNat1 lenSeq (mUnpair1 (M.evalNat1 thSt t) + 8)))) :=
    by conv_lhs => rw [M.evalNat1_def]; simp only [p, compile_lam, eval_app, eval_val, eval_here,
      app_base_b thSt, app_nat1 (app_opMUnpair1 hC hA hQF hI0), app_nat1 (app_opMUnpair2 hC hA hQF
      hI0), app_nat2 (app_opAdd hA), app_base_b lenSeq, M.toNat_ofNat]
  refine hQF.ind_bool hC hA p (fun t ↦ (hp t).symm ▸ eval_opLeInd_le hA _ _)
    (fun t ↦ mUnpair2 (M.evalNat1 thSt t) ≤ M.evalNat1 lenSeq (mUnpair1 (M.evalNat1 thSt t) + 8))
    (fun t ↦ (hp t).symm ▸ eval_opLeInd_eq_one_iff hA _ _) ?_ (fun t ih ↦ ?_) j
  · rw [opThetaState_zero X hC hA lenSeq ptNet hQF, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    exact opDecIdx_le hC hA hQF lenSeq α 0
  · rw [opThetaState_succ X hC hA lenSeq ptNet hQF hI0]; split_ifs
    · rw [mUnpair1_mPair hI0, mUnpair2_mPair hI0]; exact opDecIdx_le hC hA hQF lenSeq α (t + 1)
    · exact ih
end
end

private theorem dNum_le_telescope {M : TypeStructure} (X : CodedCSMS M) (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {P : M.carrier (.base ⇒ .base ⇒ .base)}
    (hP : ∀ j, X.IsPoint (M.app P (M.ofNat j)))
    (hstep : ∀ j, X.dNum (M.app P (M.ofNat j)) (M.app P (M.ofNat (j + 1))) (j + 8) ≤ 40) :
    ∀ m n : M.natCarrier, m ≤ n →
      X.DistLePow2 (M.app P (M.ofNat m)) (M.app P (M.ofNat n)) (m + 1) := by
  classical
  intro m n hmn; obtain ⟨d, rfl⟩ := exists_add_of_le hmn
  rw [X.distLePow2_iff, X.distGtPow2_iff]; rintro ⟨k, hk⟩
  set L := k + m + d + 8; set EL := exp2 (L + 3); let Q0 := M.app P (M.ofNat m)
  let lhs := (lam hC <| .app (.app (.val (opAdd hA)) (.app (.app (.val (opMul hA))
    (.app (.app (.app (.val (X.opDNum hC hA)) (.val Q0)) (.app (.val P) (.app (.app (.val
    (opAdd hA)) (.val (M.ofNat m))) .here))) (.val (M.ofNat L)))) (.app (.val (opExp2 hA))
    (.app (.app (.val (opAdd hA)) (.val (M.ofNat (m + 3)))) .here)))) (.val (M.ofNat EL))).compile
  have hl (r) : M.evalNat1 lhs r =
      X.dNum Q0 (M.app P (M.ofNat (m + r))) L * exp2 (m + r + 3) + EL := by
    simp only [lhs, M.evalNat1_def, compile_lam, eval_app, eval_val, eval_here, app_nat2
      (app_opAdd hA), app_opExp2, M.toNat_ofNat, ofNat_toNat_eq _ _ (X.toNat_app_opDNum hC hA _ _
      _), app_nat2 (app_opMul hA), show m + 3 + r = m + r + 3 by ring]
  have hbound : X.dNum Q0 (M.app P (M.ofNat (m + d))) L * exp2 (m + d + 3) ≤ EL * exp2 d := by
    refine le_trans (le_self_add : _ ≤ _ + EL) ?_; rw [← hl d]
    let p := (lam hC <| .app (.app (.val (opImp01 hC hA)) (.app (.app (.val (opLeInd hA)) .here)
      (.val (M.ofNat d)))) (.app (.app (.val (opLeInd hA)) (.app (.val lhs) .here)) (.app (.app
      (.val (opMul hA)) (.val (M.ofNat EL))) (.app (.val (opExp2 hA)) .here)))).compile
    have hp (r) : M.evalNat1 p r = M.toNat (M.app (M.app (opImp01 hC hA) (M.ofNat (if r ≤ d
        then 1 else 0))) (M.ofNat (if M.evalNat1 lhs r ≤ EL * exp2 r then 1 else 0))) := by
      conv_lhs => rw [M.evalNat1_def]; simp only [p, compile_lam, eval_app, eval_val, eval_here,
        app_base_b lhs, app_opExp2, app_nat2 (app_opMul hA), app_opLeInd_b, M.toNat_ofNat]
    refine hQF.ind_bool hC hA p (fun r ↦ (hp r).symm ▸ toNat_app_opImp01_le hC hA _ _)
      (fun r ↦ r ≤ d → M.evalNat1 lhs r ≤ EL * exp2 r) (fun r ↦ (hp r).symm ▸
        (toNat_app_opImp01_eq_one_iff hC hA _ _).trans (by simp only [ne_eq,
          ite_one_zero_eq_zero_iff, not_not])) (fun _ ↦ by
        rw [hl, add_zero, X.dNum_self (hP m), zero_mul, zero_add, exp2_zero, mul_one])
      (fun r ih hr1 ↦ ?_) d le_rfl
    rw [hl] at ih ⊢; have ih' := ih (le_trans le_self_add hr1)
    let Q1 := M.app P (M.ofNat (m + r)); let Q2 := M.app P (M.ofNat (m + r + 1))
    have hmL : m + r + 8 ≤ L := le_trans (add_le_add (add_le_add le_rfl (le_trans le_self_add
      hr1)) le_rfl) ((show L = m + d + 8 + k by ring) ▸ le_self_add)
    have hstepL : (X.dNum Q1 Q2 L + 1) * exp2 (m + r + 4) ≤ EL := le_of_mul_le_pos_right
        (pos_of_eq_succ (show (128 : M.natCarrier) = 127 + 1 by ring)) <| by
      have h128 : exp2 ((m + r + 8) + 3) = 128 * exp2 (m + r + 4) := by
        rw [show (m + r + 8) + 3 = ((m + r + 4 + 5) + 1) + 1 by ring, exp2_succ_eq_two_mul,
          exp2_succ_eq_two_mul, exp2_add_five]; ring
      rw [show ((X.dNum Q1 Q2 L + 1) * exp2 (m + r + 4)) * 128 =
        X.dNum Q1 Q2 L * exp2 ((m + r + 8) + 3) + exp2 ((m + r + 8) + 3) by rw [h128]; ring]
      exact (add_le_add ((X.dNum_cauchy (hP _) (hP _) hmL).2.trans (mul_le_mul_of_nonneg_right
        ((add_le_add (hstep _) le_rfl).trans_eq (by ring)) zero_le : _ ≤ 48 * EL))
        (exp2_mono (add_le_add hmL le_rfl))).trans
          ((show EL * (128 : M.natCarrier) = 48 * EL + EL + 79 * EL by ring) ▸ le_self_add)
    rw [show m + (r + 1) + 3 = m + r + 4 by ring, show m + (r + 1) = m + r + 1 by ring]
    calc X.dNum Q0 Q2 L * exp2 (m + r + 4) + EL
        ≤ (X.dNum Q0 Q1 L + X.dNum Q1 Q2 L + 1) * exp2 (m + r + 4) + EL := add_le_add
          (mul_le_mul_of_nonneg_right (X.dNum_triangle (hP m) (hP _) (hP _) L) zero_le) le_rfl
      _ = 2 * (X.dNum Q0 Q1 L * exp2 (m + r + 3)) +
            ((X.dNum Q1 Q2 L + 1) * exp2 (m + r + 4) + EL) := by
          rw [show m + r + 4 = (m + r + 3) + 1 by ring, exp2_succ_eq_two_mul]; ring
      _ ≤ 2 * (X.dNum Q0 Q1 L * exp2 (m + r + 3) + EL) :=
          (add_le_add le_rfl (add_le_add hstepL le_rfl)).trans_eq (by ring)
      _ ≤ EL * exp2 (r + 1) :=
          (mul_le_mul_of_nonneg_left ih' zero_le).trans_eq (by rw [exp2_succ_eq_two_mul]; ring)
  let Qd := M.app P (M.ofNat (m + d))
  have hLm3 : X.dNum Q0 Qd L * exp2 (m + 3) ≤ EL := le_of_mul_le_pos_right (exp2_pos d) <| by
    rw [mul_assoc, ← exp2_add (m + 3) d, show (m + 3) + d = m + d + 3 by ring]; exact hbound
  have hm3 : exp2 (m + 3) = 4 * exp2 (m + 1) := by
    rw [show m + 3 = ((m + 1) + 1) + 1 by ring, exp2_succ_eq_two_mul, exp2_succ_eq_two_mul]; ring
  have h1 := mul_le_mul_of_nonneg_right (X.dNum_cauchy (hP m) (hP (m + d))
    ((show L = k + (m + d + 8) by ring) ▸ le_self_add : k ≤ L)).1
    (zero_le : 0 ≤ 4 * exp2 (m + 1))
  rw [show (X.dNum Q0 Qd k * EL) * (4 * exp2 (m + 1)) = (X.dNum Q0 Qd k * exp2 (m + 1)) * (4 * EL)
    by ring, show (X.dNum Q0 Qd L * exp2 (k + 3) + 8 * EL) * (4 * exp2 (m + 1)) =
      (X.dNum Q0 Qd L * exp2 (m + 3)) * exp2 (k + 3) + 32 * exp2 (m + 1) * EL by
      rw [hm3]; ring] at h1
  exact not_lt_of_ge (le_of_mul_le_pos_right (mul_pos (pos_of_eq_succ
    (show (4 : M.natCarrier) = 3 + 1 by ring)) (exp2_pos (L + 3))) <| h1.trans ((add_le_add
      (mul_le_mul_of_nonneg_right hLm3 zero_le) le_rfl).trans ((show (exp2 (k + 3) + 8 *
        exp2 (m + 1)) * (4 * EL) = (EL * exp2 (k + 3) + 32 * exp2 (m + 1) * EL) +
          3 * EL * exp2 (k + 3) by ring) ▸ le_self_add))) hk

private theorem opTheta_isPoint_and_tendsto {M : TypeStructure} (X : CodedCSMS M)
    (hC : M.HasCombinators) (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) {lenSeq : M.carrier (.base ⇒ .base)}
    {ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base)}
    (hNet : ∀ j i, i ≤ M.evalNat1 lenSeq j →
      X.IsPoint (M.app (M.app ptNet (M.ofNat i)) (M.ofNat j))) (α : M.carrier (.base ⇒ .base)) :
    X.IsPoint (M.app (opTheta X hC hA lenSeq ptNet) α) ∧
      X.TendstoMetric (M.app (statePtSeq X hC hA lenSeq ptNet) α)
        (M.app (opTheta X hC hA lenSeq ptNet) α) := by
  have hP (j) : X.IsPoint (M.app (M.app (statePtSeq X hC hA lenSeq ptNet) α) (M.ofNat j)) := by
    rw [statePtSeq_app X hC hA lenSeq ptNet hQF hI0, statePt]
    exact hNet _ _ (opThetaState_inv X hC hA lenSeq ptNet hQF hI0 α j)
  have hstep (j) : X.dNum (M.app (M.app (statePtSeq X hC hA lenSeq ptNet) α) (M.ofNat j))
      (M.app (M.app (statePtSeq X hC hA lenSeq ptNet) α) (M.ofNat (j + 1))) (j + 8) ≤ 40 := by
    simp only [statePtSeq_app X hC hA lenSeq ptNet hQF hI0,
      opThetaState_succ X hC hA lenSeq ptNet hQF hI0]
    split_ifs with hd
    · simpa only [statePt, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using hd
    · rw [X.dNum_self (statePtSeq_app X hC hA lenSeq ptNet hQF hI0 α j ▸ hP j)]; exact zero_le
  simpa only [opTheta, app_combB] using
    X.isPoint_and_tendsto_limPointOp hC hA hP (dNum_le_telescope X hC hA hQF hP hstep)

private theorem opTheta_pointEq_of_chain {M : TypeStructure} (X : CodedCSMS M)
    (hC : M.HasCombinators) (hA : M.HasArithOps) (hQF : M.ModelsQFIA)
    {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    {lenSeq : M.carrier (.base ⇒ .base)} {ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base)}
    (hNet : ∀ j i, i ≤ M.evalNat1 lenSeq j →
      X.IsPoint (M.app (M.app ptNet (M.ofNat i)) (M.ofNat j)))
    {z g : M.carrier (.base ⇒ .base)} (hz : X.IsPoint z)
    (hg_le : ∀ j, M.evalNat1 g j ≤ M.evalNat1 lenSeq (j + 8))
    (hg_dist : ∀ j, X.DistLtPow2 (M.app (M.app ptNet (M.ofNat (M.evalNat1 g j)))
      (M.ofNat (j + 8))) z (j + 7)) :
    X.PointEq (M.app (opTheta X hC hA lenSeq ptNet) (M.app (opEncode hC hA) g)) z := by
  let α := M.app (opEncode hC hA) g
  obtain ⟨hth, hT⟩ := opTheta_isPoint_and_tendsto X hC hA hQF hI0 hNet α
  let thSt := M.app (opThetaState X hC hA lenSeq ptNet) α
  let rhs := (lam hC <| .app (.app (.val (opMPair hC hA)) .here) (.app (.val g) .here)).compile
  have hr (j) : M.evalNat1 rhs j = mPair j (M.evalNat1 g j) := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [rhs, compile_lam, eval_app, eval_val, eval_here, app_base_b g,
      app_nat2 (app_opMPair hC hA hQF), M.toNat_ofNat]
  have hst_eq : ∀ j, M.evalNat1 thSt j = mPair j (M.evalNat1 g j) := fun j ↦ by
    rw [← hr j]; refine ind_eq_of_comb hC hA hQF thSt rhs ?_ (fun t ih ↦ ?_) j
    · rw [hr 0, opThetaState_zero X hC hA lenSeq ptNet hQF,
        opDecIdx_opEncode hC hA hQF hI0 lenSeq g 0 (hg_le 0)]
    · rw [hr] at ih ⊢; rw [opThetaState_succ X hC hA lenSeq ptNet hQF hI0]
      have hp_eq : statePt ptNet (M.evalNat1 thSt t) =
          M.app (M.app ptNet (M.ofNat (M.evalNat1 g t))) (M.ofNat (t + 8)) := by
        simp only [statePt, ih, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
      have hp := hp_eq ▸ hNet _ _ (hg_le t); have hq := hNet _ _ (hg_le (t + 1))
      have hd40 : X.dNum (statePt ptNet (M.evalNat1 thSt t)) _ (t + 8) ≤ 40 :=
        (show (t + 6) + 2 = t + 8 by ring) ▸ le_of_lt (dNum_add_two_lt_40_of_distLtPow2 X hp hq
          (X.distLtPow2_triangle hp hz hq (hp_eq ▸ (show (t + 6) + 1 = t + 7 by ring) ▸ hg_dist t)
            (X.distLtPow2_symm hq hz (X.distLtPow2_mono ((le_self_add : (t + 6) + 1 ≤
              ((t + 6) + 1) + 1).trans_eq (by ring)) (hg_dist (t + 1))))))
      rw [opDecIdx_opEncode hC hA hQF hI0 lenSeq g (t + 1) (hg_le (t + 1))]
      split_ifs with h40 <;> [rfl; exact absurd hd40 h40]
  refine (X.pointEq_iff).mpr fun m ↦ ?_; obtain ⟨N, hN⟩ := (X.tendstoMetric_iff).mp hT (m + 1)
  have hpt : M.app (M.app (statePtSeq X hC hA lenSeq ptNet) α) (M.ofNat (N + m)) =
      M.app (M.app ptNet (M.ofNat (M.evalNat1 g (N + m)))) (M.ofNat ((N + m) + 8)) := by
    simp only [statePtSeq_app X hC hA lenSeq ptNet hQF hI0, statePt, thSt, hst_eq,
      mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  exact X.distLtPow2_triangle hth (hNet _ _ (hg_le (N + m))) hz
    (X.distLtPow2_symm (hNet _ _ (hg_le (N + m))) hth (hpt ▸ hN (N + m) le_self_add))
    (X.distLtPow2_mono ((le_self_add : m + 1 ≤ (m + 1) + (N + 6)).trans_eq (by ring))
      (hg_dist (N + m)))

private theorem exists_netApproxSeq {M : TypeStructure} (hRCA : M.IsRCA0Omega) {X : CodedCSMS M}
    {lenSeq : M.carrier (.base ⇒ .base)} {ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base)}
    (hWit : X.IsCompactWitness lenSeq ptNet) {x : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) :
    ∃ g : M.carrier (.base ⇒ .base), (∀ j, M.evalNat1 g j ≤ M.evalNat1 lenSeq (j + 8)) ∧
      ∀ j, X.DistLtPow2 (M.app (M.app ptNet (M.ofNat (M.evalNat1 g j))) (M.ofNat (j + 8)))
        x (j + 8) := by
  classical
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := modelsISigma0_of_isRCA0Omega hRCA
  rw [X.isCompactWitness_iff] at hWit
  let j8 : CombTerm M [.base, .base] .base := .app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 8))
  let P : M.carrier (.base ⇒ .base ⇒ .base) := (lam hC <| lam hC <| .app (.app (.val (opAdd hA))
    (.app (.val (opNot01 hC hA)) (.app (.app (.val (opLeInd hA)) (.app (.val (opMUnpair1 hC hA))
      .here)) (.app (.val lenSeq) j8)))) (.app (.app (.app (.app (.val (X.opDistLtPow2Wit hC hA))
    (.app (.app (.val ptNet) (.app (.val (opMUnpair1 hC hA)) .here)) j8)) (.val x)) j8)
      (.app (.val (opMUnpair2 hC hA)) .here))).compile
  have hP_iff (j m) : M.toNat (M.app (M.app P (M.ofNat j)) (M.ofNat m)) = 0 ↔
      mUnpair1 m ≤ M.evalNat1 lenSeq (j + 8) ∧ (X.dNum (M.app (M.app ptNet
        (M.ofNat (mUnpair1 m))) (M.ofNat (j + 8))) x (mUnpair2 m) + 8) * exp2 (j + 8) <
          exp2 (mUnpair2 m + 3) := by
    simp only [P, j8, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
      app_nat2 (app_opAdd hA), app_base_b lenSeq, app_nat1 (app_opMUnpair1 hC hA hQF hI0),
      app_nat1 (app_opMUnpair2 hC hA hQF hI0), app_opLeInd_b, app_opNot01_b, M.toNat_ofNat]
    change (if (if mUnpair1 m ≤ M.evalNat1 lenSeq (j + 8) then 1 else 0) = 0 then 1 else 0) +
      M.evalNat1 (M.app (M.app (M.app (X.opDistLtPow2Wit hC hA) _) x) (M.ofNat (j + 8)))
        (mUnpair2 m) = 0 ↔ _
    rw [add_eq_zero, ite_one_zero_eq_zero_iff, ite_one_zero_eq_zero_iff, not_not,
      X.evalNat1_opDistLtPow2Wit_eq_zero_iff]
  obtain ⟨h, hh⟩ := hRCA.modelsQFAC00 P fun j ↦ by
    obtain ⟨i, hi, hid⟩ := hWit.2 x hx (j + 8); obtain ⟨k, hk⟩ := (X.distLtPow2_iff).mp hid
    exact ⟨mPair i k, (hP_iff j _).mpr <| by
      rw [mUnpair1_mPair hI0, mUnpair2_mPair hI0]; exact ⟨hi, hk⟩⟩
  let g := M.app (M.app (combB hC .base .base .base) (opMUnpair1 hC hA)) h
  have hg (j) : M.evalNat1 g j = mUnpair1 (M.evalNat1 h j) := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [g, app_combB, app_base_b h, app_nat1 (app_opMUnpair1 hC hA hQF hI0), M.toNat_ofNat]
  exact ⟨g, fun j ↦ hg j ▸ ((hP_iff j (M.evalNat1 h j)).mp (hh j)).1,
    fun j ↦ hg j ▸ (X.distLtPow2_iff).mpr ⟨_, ((hP_iff j (M.evalNat1 h j)).mp (hh j)).2⟩⟩

/-- Kohlenbach's principle $(\mathsf{M})$ follows from $(\mathsf{MUC})$ over
$\mathsf{RCA}_0^\omega$: every continuous map $f : X \to Y$ out of a compact coded complete
separable metric space admits a uniform continuity modulus $\Phi(f)$ computed uniformly from $f$. -/
theorem IsRCA0Omega.modelsModulusM_of_modelsMUC {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hMUC : M.ModelsMUC) : M.ModelsModulusM := by
  classical
  rw [modelsModulusM_iff]; intro X Y hCmp
  obtain ⟨lenSeq, ptNet, hWit⟩ := (X.isCompact_iff).mp hCmp
  have hWit' := (X.isCompactWitness_iff).mp hWit
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := modelsISigma0_of_isRCA0Omega hRCA
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA; obtain ⟨Φ_MUC, hΦ_MUC⟩ := hMUC
  -- Step 1: Define the uniform continuity modulus `Φ` from `Φ_MUC` and the decoder `opTheta`.
  let F_term : CombTerm M [.base, (.base ⇒ .base) ⇒ (.base ⇒ .base)] ((.base ⇒ .base) ⇒ .base) :=
    lam hC <| .app (.app v2 (.app (.val (opTheta X hC hA lenSeq ptNet)) .here))
      (.app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 4)))
  let Φ : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <| .app (.app (.val (opAdd hA)) (.app (.val Φ_MUC) F_term))
      (.val (M.ofNat 8))).compile
  refine ⟨Φ, fun f hf ↦ (X.isModulusUniformCont_iff Y).mpr fun k x y hx hy hxy ↦ ?_⟩
  let F_fk := F_term.eval (M.ofNat k, f, PUnit.unit); set N := M.toNat (M.app Φ_MUC F_fk)
  have hF_app (α) : M.app F_fk α =
      M.app (M.app f (M.app (opTheta X hC hA lenSeq ptNet) α)) (M.ofNat (k + 4)) := by
    simp only [F_fk, F_term, eval_lam, eval_app, eval_val, eval_here, eval_v1, eval_v2,
      app_nat2 (app_opAdd hA), M.toNat_ofNat]
  rw [show M.evalNat1 (M.app Φ f) k = N + 8 by
    conv_lhs => rw [M.evalNat1_def]
    simp only [Φ, compile_lam2, eval_app, eval_val, app_nat2 (app_opAdd hA), M.toNat_ofNat]
    rfl] at hxy
  -- Step 2: Approximate `x` and `y` by net sequences `g_x`, `g_y` and splice them at `N`.
  obtain ⟨g_x, hgx_le, hgx_dist⟩ := exists_netApproxSeq hRCA hWit hx
  obtain ⟨g_y, hgy_le, hgy_dist⟩ := exists_netApproxSeq hRCA hWit hy
  let g_s := (lam hC <| .app (.app (.app (.val (opIte01 hC hA)) (.app (.app (.val (opLeInd hA))
    (.val (M.ofNat N))) .here)) (.app (.val g_y) .here)) (.app (.val g_x) .here)).compile
  have hgs_eval (j) :
      M.evalNat1 g_s j = if N ≤ j then M.evalNat1 g_y j else M.evalNat1 g_x j := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [g_s, compile_lam, eval_app, eval_val, eval_here, app_opLeInd_b, app_base_b g_y,
      app_base_b g_x, app_opIte01_b, M.toNat_ofNat]
    split_ifs <;> simp_all
  have hgs_le (j) : M.evalNat1 g_s j ≤ M.evalNat1 lenSeq (j + 8) := by
    rw [hgs_eval]; split_ifs <;> [exact hgy_le j; exact hgx_le j]
  have hgs_dist (j) : X.DistLtPow2 (M.app (M.app ptNet (M.ofNat (M.evalNat1 g_s j)))
      (M.ofNat (j + 8))) y (j + 7) := by
    rw [hgs_eval]; split_ifs with hNj
    · exact X.distLtPow2_mono ((show j + 8 = (j + 7) + 1 by ring) ▸ le_self_add) (hgy_dist j)
    · have hjN : (j + 7) + 1 ≤ N + 8 :=
        (show (j + 7) + 1 = j + 8 by ring) ▸ add_le_add (le_of_lt (not_le.mp hNj)) le_rfl
      exact X.distLtPow2_triangle (hWit'.1 _ _ (hgx_le j)) hx hy ((show (j + 7) + 1 = j + 8 by
        ring) ▸ hgx_dist j) (X.distLtPow2_mono hjN hxy)
  -- Step 3: Apply `(MUC)` on the agreeing Cantor codes and transport via continuity of `f`.
  let α := M.app (opEncode hC hA) g_x; let β := M.app (opEncode hC hA) g_s
  let x' := M.app (opTheta X hC hA lenSeq ptNet) α; let y' := M.app (opTheta X hC hA lenSeq ptNet) β
  have hx'_pt := (opTheta_isPoint_and_tendsto X hC hA hQF hI0 hWit'.1 α).1
  have hy'_pt := (opTheta_isPoint_and_tendsto X hC hA hQF hI0 hWit'.1 β).1
  have hx'_eq : X.PointEq x' x := opTheta_pointEq_of_chain X hC hA hQF hI0 hWit'.1 hx hgx_le
    fun j ↦ X.distLtPow2_mono ((show j + 8 = (j + 7) + 1 by ring) ▸ le_self_add) (hgx_dist j)
  have hy'_eq : X.PointEq y' y :=
    opTheta_pointEq_of_chain X hC hA hQF hI0 hWit'.1 hy hgs_le hgs_dist
  have hFeq : M.evalNat1 (M.app f x') (k + 4) = M.evalNat1 (M.app f y') (k + 4) := by
    have hagree : ∀ i < N, M.evalNat1 α i = M.evalNat1 β i := fun i hi ↦ by
      have hm := lt_of_le_of_lt ((ExpArith.le_mPair_left hI0 (mUnpair1 i) (mUnpair2 i)).trans_eq
        (mPair_mUnpair hI0 i)) hi
      simp only [α, β, opEncode_eval hC hA hQF hI0, hgs_eval,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hm)]
    simpa only [x', y', M.evalNat1_def, ← hF_app] using congrArg M.toNat (hΦ_MUC F_fk α β
      (isBinSeq_opEncode hC hA hQF hI0 g_x) (isBinSeq_opEncode hC hA hQF hI0 g_s) hagree)
  have hmap := (X.mapsPoints_iff Y).mp ((X.isCont_iff Y).mp hf).1
  have hres := (X.respectsPointEq_iff Y).mp hf.respectsPointEq
  have hfx' := hmap x' hx'_pt; have hfy' := hmap y' hy'_pt
  have hk12 : k + 1 ≤ k + 3 := (show k + 3 = (k + 1) + 2 by ring) ▸ le_self_add
  exact Y.distLtPow2_congr_right (hmap x hx) hfy' (hmap y hy) (hres y' y hy'_pt hy hy'_eq)
    (Y.distLtPow2_congr_left hfx' (hmap x hx) hfy' (hres x' x hx'_pt hx hx'_eq)
      (Y.distLtPow2_triangle hfx' (Y.isPoint_ofBase hC hA _) hfy'
        (Y.distLtPow2_mono hk12 ((show (k + 3) + 1 = k + 4 by ring) ▸
          Y.distLtPow2_ofBase_eval_succ hC hA hfx' (k + 3)))
        (Y.distLtPow2_symm hfy' (Y.isPoint_ofBase hC hA _) (Y.distLtPow2_mono hk12
          (hFeq ▸ (show (k + 3) + 1 = k + 4 by ring) ▸
            Y.distLtPow2_ofBase_eval_succ hC hA hfy' (k + 3))))))

end ScopedHelpers

end PaperLib.TypeStructure

end
