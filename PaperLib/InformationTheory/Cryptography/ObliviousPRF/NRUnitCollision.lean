/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ObliviousPRF.PSI

import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Tactic.Negligible
import Mathlib.FieldTheory.Finite.Basic

/-!
# Statistical Collisions of the Unit-Exponent Naor–Reingold PRF and OPRF-PSI Correctness

For a prime `q`, a nonzero `g` in a `ZMod q`-module and two distinct inputs `a ≠ b`, the
unit-exponent Naor–Reingold function `nrUnitEval g k` with a uniform key `k : NRUnitKey q L`
collides on `a` and `b` with probability **exactly** `2 / q`
(`nrUnitEval_collision_prob_eq`): the outer exponent `k.1` vanishes with probability `1 / q`,
and otherwise a coordinate on which `a` and `b` differ fixes one unit out of `q - 1`.

No pseudorandomness is needed, so the correctness error of OPRF-based PSI instantiated with
`NRUnitKey` is bounded statistically (`nrUnitPSI_crossCollision_prob_le`,
`nrUnitPSI_error_prob_le_stat`), and under `F.DDH setup` alone (through
`DDH.negligible_expected_inv_order`) it is negligible for polynomially many items
(`negligible_nrUnitPSI_error_of_DDH`). This strengthens `nrUnitPSI_error_prob_le`, which carries
a PRF-advantage term.

## Main results

* `nrUnitEval_collision_prob_eq`: exact pairwise collision probability `2 / q`.
* `nrUnitPSI_crossCollision_prob_le`: cross-collision probability `≤ 2 * mY * |X| / q`.
* `nrUnitPSI_error_prob_le_stat`: OPRF-PSI receiver error `≤ 2 * mY * |X| / q`.
* `negligible_nrUnitPSI_error_of_DDH`: setup-averaged error is negligible under `F.DDH setup`.

## References

* M. Naor and O. Reingold, *Number-theoretic constructions of efficient pseudo-random functions*,
  Journal of the ACM 51(2), 2004, pp. 231–262.
* M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious Pseudorandom
  Functions*, TCC 2005, LNCS 3378, Springer, 2005, pp. 303–324.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousPRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open scoped ENNReal NNReal

/-! ### Exact pairwise collision probability -/

section Collision

variable {q L : ℕ} [Fact q.Prime]

/-- Unit-valued subset product `∏ i, if a i then u i else 1`. -/
private def unitsSubsetProd (a : BitString L) (u : Fin L → (ZMod q)ˣ) : (ZMod q)ˣ :=
  ∏ i : Fin L, if a i then u i else 1

private theorem coe_unitsSubsetProd (a : BitString L) (u : Fin L → (ZMod q)ˣ) :
    ((unitsSubsetProd a u : (ZMod q)ˣ) : ZMod q) =
      ∏ i : Fin L, if a i then (u i : ZMod q) else 1 := by
  change (Units.coeHom (ZMod q)) (∏ j : Fin L, if a j then u j else 1) = _
  rw [map_prod]; exact Finset.prod_congr rfl fun j _ => by cases a j <;> simp

private theorem unitsSubsetProd_update_true {a : BitString L} {i₀ : Fin L} (ha : a i₀ = true)
    (u : Fin L → (ZMod q)ˣ) (v : (ZMod q)ˣ) :
    unitsSubsetProd a (Function.update u i₀ v) * u i₀ = v * unitsSubsetProd a u := by
  unfold unitsSubsetProd
  rw [Fintype.prod_eq_mul_prod_compl i₀, Fintype.prod_eq_mul_prod_compl i₀]
  have hrest : (∏ i ∈ ({i₀}ᶜ : Finset (Fin L)),
      if a i then Function.update u i₀ v i else 1) =
      ∏ i ∈ ({i₀}ᶜ : Finset (Fin L)), if a i then u i else 1 :=
    Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (by simpa using hi)]
  simp only [ha, ite_true, Function.update_self, hrest]
  ac_rfl

private theorem unitsSubsetProd_update_false {b : BitString L} {i₀ : Fin L} (hb : b i₀ = false)
    (u : Fin L → (ZMod q)ˣ) (v : (ZMod q)ˣ) :
    unitsSubsetProd b (Function.update u i₀ v) = unitsSubsetProd b u := by
  unfold unitsSubsetProd
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i = i₀
  · subst h; simp [hb]
  · rw [Function.update_of_ne h]

/-- Shifting coordinate `i₀` (on which `a` is set and `b` is not) is a bijection between
`{u // P a u = P b u} × (ZMod q)ˣ` and all unit vectors. -/
private def collisionShiftEquiv {a b : BitString L} {i₀ : Fin L} (ha : a i₀ = true)
    (hb : b i₀ = false) :
    {u : Fin L → (ZMod q)ˣ // unitsSubsetProd a u = unitsSubsetProd b u} × (ZMod q)ˣ ≃
      (Fin L → (ZMod q)ˣ) where
  toFun p := Function.update p.1.1 i₀ (p.2 * p.1.1 i₀)
  invFun w :=
    (⟨Function.update w i₀ ((unitsSubsetProd a w * (unitsSubsetProd b w)⁻¹)⁻¹ * w i₀), by
      have h1 := unitsSubsetProd_update_true ha w
        ((unitsSubsetProd a w * (unitsSubsetProd b w)⁻¹)⁻¹ * w i₀)
      rw [unitsSubsetProd_update_false hb]
      have h2 : unitsSubsetProd a (Function.update w i₀
          ((unitsSubsetProd a w * (unitsSubsetProd b w)⁻¹)⁻¹ * w i₀)) =
          (unitsSubsetProd a w * (unitsSubsetProd b w)⁻¹)⁻¹ * w i₀ * unitsSubsetProd a w *
            (w i₀)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, h1]
      rw [h2, mul_right_comm _ (w i₀), mul_inv_cancel_right, mul_inv_rev, inv_inv,
        inv_mul_cancel_right]⟩,
      unitsSubsetProd a w * (unitsSubsetProd b w)⁻¹)
  left_inv p := by
    obtain ⟨⟨u, hu⟩, c⟩ := p
    have hPa : unitsSubsetProd a (Function.update u i₀ (c * u i₀)) = c * unitsSubsetProd a u := by
      have h1 := unitsSubsetProd_update_true ha u (c * u i₀)
      rw [eq_comm, ← mul_inv_eq_iff_eq_mul] at h1
      rw [← h1, mul_right_comm c (u i₀), mul_inv_cancel_right]
    have hPb := unitsSubsetProd_update_false hb u (c * u i₀)
    have hc : unitsSubsetProd a (Function.update u i₀ (c * u i₀)) *
        (unitsSubsetProd b (Function.update u i₀ (c * u i₀)))⁻¹ = c := by
      rw [hPa, hPb, hu]; simp
    simp only [hc, Function.update_idem, Function.update_self]
    refine Prod.ext (Subtype.ext ?_) rfl
    simp only [inv_mul_cancel_left]
    exact Function.update_eq_self i₀ u
  right_inv w := by
    simp only [Function.update_idem, Function.update_self, mul_inv_cancel_left]
    exact Function.update_eq_self i₀ w

private theorem card_collision_mul {a b : BitString L} {i₀ : Fin L} (ha : a i₀ = true)
    (hb : b i₀ = false) :
    Fintype.card {u : Fin L → (ZMod q)ˣ // unitsSubsetProd a u = unitsSubsetProd b u} *
        Fintype.card (ZMod q)ˣ = Fintype.card (Fin L → (ZMod q)ˣ) := by
  rw [← Fintype.card_prod]; exact Fintype.card_congr (collisionShiftEquiv ha hb)

private theorem card_collision_mul' {a b : BitString L} (hab : a ≠ b) :
    Fintype.card {u : Fin L → (ZMod q)ˣ // unitsSubsetProd a u = unitsSubsetProd b u} *
        Fintype.card (ZMod q)ˣ = Fintype.card (Fin L → (ZMod q)ˣ) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hab
  cases ha : a i₀ <;> cases hb : b i₀ <;> simp only [ha, hb, ne_eq, not_true_eq_false] at hi₀
  · rw [← card_collision_mul hb ha]
    exact congrArg (· * _) (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => eq_comm))
  · exact card_collision_mul ha hb

private theorem uniform_bind_decide_apply_true {α : Type} [Fintype α] [Nonempty α]
    (E : α → Prop) [DecidablePred E] :
    ((PMF.uniformOfFintype α).bind fun k => PMF.pure (decide (E k))) true =
      (Fintype.card {k // E k} : ℝ≥0∞) / Fintype.card α := by
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, tsum_fintype]
  rw [← Finset.mul_sum, Fintype.card_subtype, ENNReal.div_eq_inv_mul]
  congr 1
  simp [Finset.sum_boole]

private theorem card_nrUnitCollision {a b : BitString L} (hab : a ≠ b) :
    Fintype.card {k : NRUnitKey q L //
        k.1 * (unitsSubsetProd a k.2 : ZMod q) = k.1 * (unitsSubsetProd b k.2 : ZMod q)} =
      2 * Fintype.card (Fin L → (ZMod q)ˣ) := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (k₁ : ZMod q)
      (u : Fin L → (ZMod q)ˣ) =>
        k₁ * (unitsSubsetProd a u : ZMod q) = k₁ * (unitsSubsetProd b u : ZMod q)),
    Fintype.card_sigma, Fintype.sum_eq_add_sum_compl (0 : ZMod q)]
  have h0 : Fintype.card {u : Fin L → (ZMod q)ˣ //
      (0 : ZMod q) * (unitsSubsetProd a u : ZMod q) = 0 * (unitsSubsetProd b u : ZMod q)} =
      Fintype.card (Fin L → (ZMod q)ˣ) := by
    simp only [zero_mul, Fintype.card_subtype_true]
  have hne (k₁ : ZMod q) (hk : k₁ ∈ ({0}ᶜ : Finset (ZMod q))) :
      Fintype.card {u : Fin L → (ZMod q)ˣ //
        k₁ * (unitsSubsetProd a u : ZMod q) = k₁ * (unitsSubsetProd b u : ZMod q)} =
      Fintype.card {u : Fin L → (ZMod q)ˣ // unitsSubsetProd a u = unitsSubsetProd b u} := by
    have hk0 : k₁ ≠ 0 := by simpa using hk
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun u => by
      rw [mul_right_inj' hk0, Units.val_inj])
  rw [h0, Finset.sum_congr rfl hne, Finset.sum_const, Finset.card_compl, Finset.card_singleton,
    ZMod.card, smul_eq_mul, ← ZMod.card_units q, mul_comm, card_collision_mul' hab, two_mul]

/-- **Exact pairwise collision probability of `nrUnitEval`.** For prime `q`, nonzero `g` and
distinct inputs `a ≠ b`, a uniform key `k : NRUnitKey q L` gives
`nrUnitEval g k a = nrUnitEval g k b` with probability exactly `2 / q`. -/
theorem nrUnitEval_collision_prob_eq {G : Type} [AddCommGroup G] [DecidableEq G]
    [Module (ZMod q) G] {g : G} (hg : g ≠ 0) {a b : BitString L} (hab : a ≠ b) :
    ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
      PMF.pure (decide (nrUnitEval g k a = nrUnitEval g k b))) true = 2 / (q : ℝ≥0∞) := by
  have hiff (k : NRUnitKey q L) : nrUnitEval g k a = nrUnitEval g k b ↔
      k.1 * (unitsSubsetProd a k.2 : ZMod q) = k.1 * (unitsSubsetProd b k.2 : ZMod q) := by
    rw [coe_unitsSubsetProd, coe_unitsSubsetProd]
    exact (smul_injective_of_prime hg).eq_iff
  simp_rw [hiff]
  rw [uniform_bind_decide_apply_true, card_nrUnitCollision hab, Fintype.card_prod, ZMod.card]
  have hN : (Fintype.card (Fin L → (ZMod q)ˣ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  rw [ENNReal.mul_div_mul_right _ _ hN (ENNReal.natCast_ne_top _)]

end Collision

/-! ### OPRF-PSI correctness without pseudorandomness -/

section PSICorrectness

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q L mY : ℕ} [Fact q.Prime]
  [Module (ZMod q) G]

/-- **Statistical cross-collision bound for `NRUnitKey`**: for nonzero `g`, the probability that
some receiver item `y j ∉ Xset` collides under `nrUnitEval g k` with some `x ∈ Xset` is at most
`2 * mY * |Xset| / q`, with no pseudorandomness assumption. -/
theorem nrUnitPSI_crossCollision_prob_le {g : G} (hg : g ≠ 0) (Xset : Finset (BitString L))
    (y : Fin mY → BitString L) :
    Game.succProbability ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
        psiCrossCollisionTest Xset y (nrUnitEval g k)) ≤
      ((2 * (mY * Xset.card) : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hmass : ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
        psiCrossCollisionTest Xset y (nrUnitEval g k)) true ≤
      ((((2 * (mY * Xset.card) : ℕ) : ℝ≥0) / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    simp only [PMF.bind_apply, psiCrossCollisionTest]
    let pairTerm (k : NRUnitKey q L) (p : Fin mY × BitString L) : ℝ≥0∞ :=
      if y p.1 ∉ Xset then
        (PMF.uniformOfFintype (NRUnitKey q L) k) *
          (PMF.pure (decide (nrUnitEval g k (y p.1) = nrUnitEval g k p.2)) true)
      else 0
    have hpt (k : NRUnitKey q L) :
        (PMF.uniformOfFintype (NRUnitKey q L) k) *
            (PMF.pure (decide (HasPSICrossCollision (nrUnitEval g k) Xset y)) true) ≤
          ∑ p ∈ (Finset.univ : Finset (Fin mY)) ×ˢ Xset, pairTerm k p := by
      by_cases hcc : HasPSICrossCollision (nrUnitEval g k) Xset y
      · obtain ⟨j, hjnot, x, hxX, heq⟩ := hcc
        have hcc' : HasPSICrossCollision (nrUnitEval g k) Xset y := ⟨j, hjnot, x, hxX, heq⟩
        have heq1 : (PMF.uniformOfFintype (NRUnitKey q L) k) *
            (PMF.pure (decide (HasPSICrossCollision (nrUnitEval g k) Xset y)) true) =
            pairTerm k (j, x) := by simp [pairTerm, PMF.pure_apply, hjnot, heq, hcc']
        exact heq1.le.trans (Finset.single_le_sum (f := pairTerm k) (fun _ _ => zero_le)
          (Finset.mem_product.mpr ⟨Finset.mem_univ j, hxX⟩))
      · simp [PMF.pure_apply, hcc]
    refine (tsum_le_tsum hpt).trans ?_
    rw [tsum_fintype, Finset.sum_comm]
    have hterm (p : Fin mY × BitString L) (hp : p ∈ (Finset.univ : Finset (Fin mY)) ×ˢ Xset) :
        (∑ k : NRUnitKey q L, pairTerm k p) ≤ 2 / (q : ℝ≥0∞) := by
      dsimp only [pairTerm]
      by_cases hjnot : y p.1 ∉ Xset
      · simp only [hjnot]
        have heq := nrUnitEval_collision_prob_eq (q := q) hg
          (show y p.1 ≠ p.2 from fun h => hjnot (h ▸ (Finset.mem_product.mp hp).2))
        rw [PMF.bind_apply, tsum_fintype] at heq; exact le_of_eq heq
      · simp [hjnot]
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.coe_div hq0, ENNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.div_eq_inv_mul,
      ENNReal.div_eq_inv_mul]
    push_cast; ring
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hmass).trans_eq (ENNReal.toNNReal_coe _)

/-- **Statistical OPRF-PSI correctness under `NRUnitKey`**: the receiver's output differs from
`psiAnswer` with probability at most `2 * mY * |x 0| / q`, with no PRF-advantage term
(strengthening `nrUnitPSI_error_prob_le`). -/
theorem nrUnitPSI_error_prob_le_stat {g : G} (hg : g ≠ 0)
    (x : (i : Fin 2) → PSIIn (BitString L) mY i) :
    Game.succProbability (((oprfPSIProtocol g q L mY).evalWith
          (batchOPRFWorld (nrUnitEval g)) x).map fun r => decide (r.2 1 ≠ psiAnswer x 1)) ≤
      ((2 * (mY * (x 0).card) : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  refine le_trans (Game.succProbability_mono ?_) (nrUnitPSI_crossCollision_prob_le hg (x 0) (x 1))
  unfold oprfPSIProtocol
  rw [evalWith_oprfPSIProtocolOf, ProbComp.eval_uniform, PMF.map_comp, PMF.map]
  simp only [PMF.bind_apply, Function.comp_def, psiCrossCollisionTest, PMF.pure_apply]
  refine tsum_le_tsum fun k => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hne : oprfPSIOutputs (nrUnitEval g k) x 1 ≠ psiAnswer x 1
  · have hcc : HasPSICrossCollision (nrUnitEval g k) (x 0) (x 1) := by
      by_contra hnc
      exact hne (congrFun (oprfPSIOutputs_eq_psiAnswer_of_no_cross_collision _ x hnc) 1)
    simp [hne, hcc]
  · simp [hne]

end PSICorrectness

/-! ### Asymptotic correctness from `F.DDH setup` alone -/

/-- A setup-averaged success probability whose per-description value is at most `c / q` is at
most `c` times the expected inverse group order. -/
theorem succProbability_bind_le_mul_expected_inv_order (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) (c : ℕ) (f : F.Desc → Game)
    (h : ∀ d ∈ setup.support, Game.succProbability (f d) ≤ (c : ℝ≥0) / (F.order d : ℝ≥0)) :
    Game.succProbability (setup.bind f) ≤
      (c : ℝ≥0) * (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  have hfin : ∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((tsum_le_tsum fun d => mul_le_mul_of_nonneg_left
      (ENNReal.inv_le_one.mpr (by exact_mod_cast (F.prime_order d).one_le)) zero_le).trans_eq
      (by simp [PMF.tsum_coe]))
  have hle : (setup.bind f) true ≤ (c : ℝ≥0∞) * ∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun d => ?_
    by_cases hd : setup d = 0
    · simp [hd]
    have hq0 : (F.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    have h' : f d true ≤ (c : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
      have hc := ENNReal.coe_le_coe.mpr (h d ((PMF.mem_support_iff _ _).mpr hd))
      rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_div hq0] at hc
      simpa only [ENNReal.coe_natCast, ENNReal.div_eq_inv_mul, mul_comm] using hc
    calc setup d * f d true ≤ setup d * ((c : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) :=
          mul_le_mul_of_nonneg_left h' zero_le
      _ = (c : ℝ≥0∞) * (setup d * (F.order d : ℝ≥0∞)⁻¹) := by ring
  calc ((setup.bind f) true).toNNReal
      ≤ ((c : ℝ≥0∞) * ∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
        ENNReal.toNNReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) hle
    _ = _ := by rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast]

/-- **OPRF-PSI correctness from `F.DDH setup` alone.** For polynomially bounded receiver and
sender set sizes, the setup-averaged probability that the `NRUnitKey` OPRF-PSI receiver output
differs from `psiAnswer` is negligible, using only `DDH.negligible_expected_inv_order`. -/
theorem negligible_nrUnitPSI_error_of_DDH {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) {L mY maxX : ℕ → ℕ}
    (hmY : PolynomiallyBounded mY) (hmaxX : PolynomiallyBounded maxX)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L n)) (mY n) i)
    (hx : ∀ n d, (x n d 0).card ≤ maxX n) :
    Negligible fun n => Game.succProbability ((setup n).bind fun d =>
      ((oprfPSIProtocol (F.generator d) (F.order d) (L n) (mY n)).evalWith
        (batchOPRFWorld (nrUnitEval (F.generator d))) (x n d)).map fun r =>
          decide (r.2 1 ≠ psiAnswer (x n d) 1)) := by
  have hpoly : PolynomiallyBounded fun n => 2 * (mY n * maxX n) :=
    (PolynomiallyBounded.const 2).mul (hmY.mul hmaxX)
  refine negligible_of_le (hDDH.negligible_expected_inv_order.polynomiallyBounded_mul hpoly)
    fun n => ?_
  refine (succProbability_bind_le_mul_expected_inv_order F (setup n) (2 * (mY n * maxX n)) _
    fun d _ => ?_).trans (by push_cast; rfl)
  refine (nrUnitPSI_error_prob_le_stat (F.generator_ne_zero d) (x n d)).trans ?_
  gcongr
  exact hx n d

end PaperLib.InformationTheory.Cryptography.ObliviousPRF
