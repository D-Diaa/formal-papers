module

public import PaperLib.Computability.CommunicationComplexity.BoxCommunication

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Communication Complexity Collapse Threshold for Noisy Nonlocal Boxes

This module formalizes the communication complexity collapse threshold of Brassard, Buhrman,
Linden, Méthot, Tapp, and Unger (2006): any binary no-signaling box `P` whose CHSH winning
probability satisfies `(3 + √6) / 6 < chshWinProb P` collapses communication complexity
(`CollapsesCC P`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Isotropic CHSH boxes and local depolarization**: `isoBox w` is the uniform-marginal CHSH
   box with winning probability `w`, and every `P ∈ NoSignalingSet Bool Bool Bool Bool` simulates
   `isoBox (chshWinProb P)` via a single-query randomized protocol
   (`simulates_isoBox_chshWinProb`).
2. **Bias amplification and collapse threshold**: distributed majority protocols (`ShareProto`)
   amplify any CHSH bias `ε` with `ε ^ 2 > 2 / 3` via the cubic map
   `u ↦ ε ^ 2 * (3 * u - u ^ 3) / 2`, yielding one-bit protocols of strictly positive bias
   uniformly across all Boolean functions (`collapsesCC_of_chshWinProb_gt`).

## Main declarations

- `CommunicationComplexity.isoBox`, `CommunicationComplexity.isoBox_def`,
  `CommunicationComplexity.isoBox_apply`: isotropic CHSH boxes.
- `CommunicationComplexity.simulates_isoBox_chshWinProb`: local depolarization of any
  no-signaling binary box to its isotropic CHSH box.
- `CommunicationComplexity.collapsesCC_of_chshWinProb_gt`: Brassard--Buhrman--Linden--Méthot--
  Tapp--Unger (2006) communication complexity collapse threshold.
-/

public section

noncomputable section

namespace CommunicationComplexity

section IsotropicDepolarization

/-- The isotropic CHSH binary nonlocal box `isoBox w` with uniform marginals and CHSH winning
probability `w`, assigning `w / 2` to pairs `(a, b)` with `xor a b = (x && y)` and `(1 - w) / 2`
otherwise. -/
def isoBox (w : ℝ) : BinaryBox :=
  fun x y a b ↦ if xor a b = (x && y) then w / 2 else (1 - w) / 2

/-- Definitional unfolding of `isoBox`. -/
theorem isoBox_def (w : ℝ) :
    isoBox w = fun x y a b ↦ if xor a b = (x && y) then w / 2 else (1 - w) / 2 := by
  rfl

/-- Coordinate evaluation of `isoBox`. -/
@[simp, grind =] theorem isoBox_apply (w : ℝ) (x y a b : Bool) :
    isoBox w x y a b = if xor a b = (x && y) then w / 2 else (1 - w) / 2 := by
  rfl

private lemma isoBox_mem_noSignalingSet {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    isoBox w ∈ NoSignalingSet Bool Bool Bool Bool := by
  rw [mem_noSignalingSet_iff, isNoSignaling_iff]
  refine ⟨fun x y a b ↦ ?_, fun x y ↦ ?_, fun x y₁ y₂ a ↦ ?_, fun x₁ x₂ y b ↦ ?_⟩
  · rw [isoBox_apply]; split_ifs <;> linarith
  · simp only [Fintype.sum_bool, isoBox_apply]
    cases x <;> cases y <;> simp <;> ring
  · simp only [Fintype.sum_bool, isoBox_apply]
    cases x <;> cases y₁ <;> cases y₂ <;> cases a <;> simp <;> ring
  · simp only [Fintype.sum_bool, isoBox_apply]
    cases x₁ <;> cases x₂ <;> cases y <;> cases b <;> simp <;> ring

private lemma treeJointProb_unit_query (P : BinaryBox) (inpA inpB : Bool)
    (outA outB : Bool → Bool) (a b : Bool) :
    treeJointProb P (.query () inpA fun a' ↦ .leaf (outA a'))
        (.query () inpB fun b' ↦ .leaf (outB b')) a b =
      ∑ a' : Bool, ∑ b' : Bool, if outA a' = a ∧ outB b' = b then P inpA inpB a' b' else 0 := by
  rw [treeJointProb_def,
    Fintype.sum_equiv (Equiv.funUnique Unit Bool) _
      (fun a' ↦ ∑ b' : Bool, if outA a' = a ∧ outB b' = b then P inpA inpB a' b' else 0)
      fun ansA ↦ Fintype.sum_equiv (Equiv.funUnique Unit Bool) _ _ fun ansB ↦ by
        simp [Equiv.funUnique]]

/-- Any no-signaling binary box `P` simulates its isotropic CHSH box `isoBox (chshWinProb P)` via
a single-query local depolarization protocol over three uniform shared random bits. -/
theorem simulates_isoBox_chshWinProb {P : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) :
    Simulates P (isoBox (chshWinProb P)) := by
  rw [simulates_iff]
  refine ⟨Bool × Bool × Bool, Unit, inferInstance, inferInstance, inferInstance,
    fun _ ↦ (1 / 8 : ℝ),
    fun s x ↦ .query () (xor x s.1) fun a ↦ .leaf (xor (xor a (s.2.1 && x)) s.2.2),
    fun s y ↦ .query () (xor y s.2.1)
      fun b ↦ .leaf (xor (xor (xor b (s.1 && y)) (s.1 && s.2.1)) s.2.2),
    fun _ ↦ by norm_num, by simp,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun x y a b ↦ ?_⟩
  rw [mem_noSignalingSet_iff, isNoSignaling_iff] at hP
  have h00 := hP.2.1 false false
  have h01 := hP.2.1 false true
  have h10 := hP.2.1 true false
  have h11 := hP.2.1 true true
  simp only [Fintype.sum_bool] at h00 h01 h10 h11
  simp_rw [treeJointProb_unit_query]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, isoBox_apply, chshWinProb_def]
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true, Bool.xor_self,
      Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
      and_self, and_true, and_false, ↓reduceIte, zero_add, add_zero] <;>
    linarith

end IsotropicDepolarization

section ThresholdAnalysis

private lemma chshWinProb_le_one {P : BinaryBox} (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) :
    chshWinProb P ≤ 1 := by
  rw [mem_noSignalingSet_iff, isNoSignaling_iff] at hP
  rw [chshWinProb_def]
  have hxy (x y : Bool) :
      (∑ a : Bool, ∑ b : Bool, if xor a b = (x && y) then P x y a b else 0) ≤ 1 := by
    calc (∑ a : Bool, ∑ b : Bool, if xor a b = (x && y) then P x y a b else 0)
        ≤ ∑ a : Bool, ∑ b : Bool, P x y a b :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
            split_ifs; exacts [le_rfl, hP.1 x y a b]
      _ = 1 := hP.2.1 x y
  have hsum : (∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
      if xor a b = (x && y) then P x y a b else 0) ≤ 4 := by
    calc (∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
            if xor a b = (x && y) then P x y a b else 0)
        ≤ ∑ _x : Bool, ∑ _y : Bool, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hxy x y
      _ = 4 := by norm_num
  linarith

private def ampMap (ε u : ℝ) : ℝ :=
  ε ^ 2 * (3 * u - u ^ 3) / 2

private lemma continuous_ampMap (ε : ℝ) : Continuous (ampMap ε) := by
  unfold ampMap
  fun_prop

private lemma ampMap_monoOn {ε u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    ampMap ε u ≤ ampMap ε v := by
  have hsub : ampMap ε v - ampMap ε u =
      ε ^ 2 * (v - u) * (3 - (u ^ 2 + u * v + v ^ 2)) / 2 := by
    simp only [ampMap]; ring
  have h1 : u ^ 2 ≤ 1 := by nlinarith
  have h2 : u * v ≤ 1 := by nlinarith
  have h3 : v ^ 2 ≤ 1 := by nlinarith
  have hpos : 0 ≤ ε ^ 2 * (v - u) * (3 - (u ^ 2 + u * v + v ^ 2)) / 2 := by
    refine div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr huv)) ?_)
      (by norm_num)
    linarith
  linarith

private lemma ampMap_strictMonoOn {ε u v : ℝ} (hε : 0 < ε) (hu0 : 0 ≤ u) (huv : u < v)
    (hv1 : v ≤ 1) : ampMap ε u < ampMap ε v := by
  have hsub : ampMap ε v - ampMap ε u =
      ε ^ 2 * (v - u) * (3 - (u ^ 2 + u * v + v ^ 2)) / 2 := by
    simp only [ampMap]; ring
  have hu1 : u < 1 := lt_of_lt_of_le huv hv1
  have h1 : u ^ 2 < 1 := by nlinarith
  have h2 : u * v < 1 := by nlinarith
  have h3 : v ^ 2 ≤ 1 := by nlinarith
  have hpos : 0 < ε ^ 2 * (v - u) * (3 - (u ^ 2 + u * v + v ^ 2)) / 2 := by
    refine div_pos (mul_pos (mul_pos (sq_pos_of_pos hε) (sub_pos.mpr huv)) ?_) (by norm_num)
    linarith
  linarith

private lemma ampMap_mem_Icc {ε u : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : 0 ≤ ampMap ε u ∧ ampMap ε u ≤ 1 := by
  have hle3 : u ^ 2 ≤ 3 := by nlinarith
  have h3u0 : 0 ≤ 3 * u - u ^ 3 := by
    calc 0 ≤ u * (3 - u ^ 2) := mul_nonneg hu0 (sub_nonneg.mpr hle3)
      _ = 3 * u - u ^ 3 := by ring
  have h3u2 : 3 * u - u ^ 3 ≤ 2 := by
    have hdiff : 2 - (3 * u - u ^ 3) = (u + 2) * (1 - u) ^ 2 := by ring
    have hnn : 0 ≤ (u + 2) * (1 - u) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith
  constructor
  · exact div_nonneg (mul_nonneg (sq_nonneg ε) h3u0) (by norm_num)
  · calc ampMap ε u = ε ^ 2 * (3 * u - u ^ 3) / 2 := rfl
      _ ≤ 1 * 2 / 2 := by
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact mul_le_mul hεsq h3u2 h3u0 zero_le_one
      _ = 1 := by norm_num

private lemma ampMap_iterate_mono {ε u v : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hu0 : 0 ≤ u)
    (huv : u ≤ v) (hv1 : v ≤ 1) (r : ℕ) :
    0 ≤ (ampMap ε)^[r] u ∧ (ampMap ε)^[r] u ≤ (ampMap ε)^[r] v ∧ (ampMap ε)^[r] v ≤ 1 := by
  induction r generalizing u v with
  | zero => exact ⟨hu0, huv, hv1⟩
  | succ r ih =>
      rcases ih hu0 huv hv1 with ⟨h0, hle, h1⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨(ampMap_mem_Icc hε0 hε1 h0 (hle.trans h1)).1,
        ampMap_monoOn h0 hle h1,
        (ampMap_mem_Icc hε0 hε1 (h0.trans hle) h1).2⟩

private lemma exists_iterate_ampMap_ge_half_fixed {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεsq : 2 / 3 < ε ^ 2) :
    ∃ (θ : ℝ) (R : ℕ), 0 < θ ∧ θ ≤ ε ∧ θ ≤ 1 ∧ θ ≤ (ampMap ε)^[R] (θ ^ 2) := by
  let εStar : ℝ := Real.sqrt (3 - 2 / ε ^ 2)
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hdiv_lt : 2 / ε ^ 2 < 3 := (div_lt_iff₀ hε2_pos).mpr (by linarith)
  have hdiv_ge : 2 ≤ 2 / ε ^ 2 := (le_div_iff₀ hε2_pos).mpr (by nlinarith)
  have hrad_pos : 0 < 3 - 2 / ε ^ 2 := sub_pos.mpr hdiv_lt
  have hrad_le : 3 - 2 / ε ^ 2 ≤ 1 := by linarith
  have hStar_pos : 0 < εStar := Real.sqrt_pos.mpr hrad_pos
  have hStar_le : εStar ≤ 1 := Real.sqrt_le_one.mpr hrad_le
  have hStar_sq : εStar ^ 2 = 3 - 2 / ε ^ 2 := Real.sq_sqrt hrad_pos.le
  have hfix : ampMap ε εStar = εStar := by
    simp only [ampMap]
    calc ε ^ 2 * (3 * εStar - εStar ^ 3) / 2
        = ε ^ 2 * εStar * (3 - εStar ^ 2) / 2 := by ring
      _ = ε ^ 2 * εStar * (2 / ε ^ 2) / 2 := by rw [hStar_sq]; ring
      _ = εStar := by field_simp
  let θ : ℝ := εStar / 2
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hθ_lt_Star : θ < εStar := by dsimp [θ]; linarith
  have hθ_le_one : θ ≤ 1 := by dsimp [θ]; linarith
  have hθ_lt_one : θ < 1 := by dsimp [θ]; linarith
  have hθ_sq_lt : θ ^ 2 < θ := by nlinarith
  have hθ_le_ε : θ ≤ ε := by
    have hpoly : 0 < 4 * ε ^ 4 - 3 * ε ^ 2 + 2 := by
      nlinarith [sq_nonneg (2 * ε ^ 2 - 3 / 4)]
    have hsq : εStar ^ 2 < (2 * ε) ^ 2 := by
      rw [hStar_sq]
      have heq : (2 * ε) ^ 2 - (3 - 2 / ε ^ 2) = (4 * ε ^ 4 - 3 * ε ^ 2 + 2) / ε ^ 2 := by
        field_simp; ring
      have hpos : 0 < (2 * ε) ^ 2 - (3 - 2 / ε ^ 2) := by
        rw [heq]; exact div_pos hpoly hε2_pos
      linarith
    have hlt : εStar < 2 * ε := by nlinarith
    dsimp [θ]; linarith
  let s : ℕ → ℝ := fun r ↦ (ampMap ε)^[r] (θ ^ 2)
  have hs_succ (r : ℕ) : s (r + 1) = ampMap ε (s r) :=
    Function.iterate_succ_apply' (ampMap ε) r (θ ^ 2)
  have h_lt_amp {u : ℝ} (hu0 : 0 < u) (huS : u < εStar) : u < ampMap ε u := by
    have hdiff : ampMap ε u - u = u * ε ^ 2 * (εStar ^ 2 - u ^ 2) / 2 := by
      simp only [ampMap, hStar_sq]; field_simp; ring
    have hsq_pos : 0 < εStar ^ 2 - u ^ 2 := by nlinarith
    have hpos : 0 < u * ε ^ 2 * (εStar ^ 2 - u ^ 2) / 2 :=
      div_pos (mul_pos (mul_pos hu0 hε2_pos) hsq_pos) (by norm_num)
    linarith
  have h_amp_lt {u : ℝ} (hu0 : 0 ≤ u) (huS : u < εStar) : ampMap ε u < εStar := by
    rw [← hfix]
    exact ampMap_strictMonoOn hε0 hu0 huS hStar_le
  have hs_bounds (r : ℕ) : 0 < s r ∧ s r < εStar := by
    induction r with
    | zero => exact ⟨sq_pos_of_pos hθ_pos, hθ_sq_lt.trans hθ_lt_Star⟩
    | succ r ih =>
        rw [hs_succ]
        exact ⟨ih.1.trans (h_lt_amp ih.1 ih.2), h_amp_lt ih.1.le ih.2⟩
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun r ↦ by
    rw [hs_succ]
    exact (h_lt_amp (hs_bounds r).1 (hs_bounds r).2).le
  have hs_bdd : BddAbove (Set.range s) := ⟨εStar, by rintro _ ⟨r, rfl⟩; exact (hs_bounds r).2.le⟩
  have htend : Filter.Tendsto s Filter.atTop (nhds (⨆ r, s r)) :=
    tendsto_atTop_ciSup hs_mono hs_bdd
  have htend_succ : Filter.Tendsto (fun r ↦ ampMap ε (s r)) Filter.atTop (nhds (⨆ r, s r)) := by
    have hsucc : (fun r ↦ ampMap ε (s r)) = (fun r ↦ s (r + 1)) := funext fun r ↦ (hs_succ r).symm
    rw [hsucc]
    exact (Filter.tendsto_add_atTop_iff_nat 1).2 htend
  have htend_amp : Filter.Tendsto (fun r ↦ ampMap ε (s r)) Filter.atTop
      (nhds (ampMap ε (⨆ r, s r))) :=
    ((continuous_ampMap ε).tendsto (⨆ r, s r)).comp htend
  have hL_fix : ampMap ε (⨆ r, s r) = ⨆ r, s r :=
    tendsto_nhds_unique htend_amp htend_succ
  have hL_pos : 0 < ⨆ r, s r := lt_of_lt_of_le (hs_bounds 0).1 (le_ciSup hs_bdd 0)
  have hL_le : (⨆ r, s r) ≤ εStar := ciSup_le fun r ↦ (hs_bounds r).2.le
  have hL_eq : (⨆ r, s r) = εStar := by
    by_contra hne
    have hlt := h_lt_amp hL_pos (lt_of_le_of_ne hL_le hne)
    linarith
  rw [hL_eq] at htend
  have hev : ∀ᶠ r in Filter.atTop, θ < s r := htend.eventually (lt_mem_nhds hθ_lt_Star)
  rcases Filter.eventually_atTop.mp hev with ⟨R, hR⟩
  exact ⟨θ, R, hθ_pos, hθ_le_ε, hθ_le_one, (hR R le_rfl).le⟩

end ThresholdAnalysis

section QueryTreeAlgebra

private def AllSlots {ι α : Type*} (P : ι → Prop) : BoxQueryTree ι α → Prop
  | .leaf _ => True
  | .query slot _ next => P slot ∧ ∀ b : Bool, AllSlots P (next b)

private lemma allSlots_mapSlot {ι ι' α : Type*} {P : ι' → Prop} {e : ι → ι'}
    {t : BoxQueryTree ι α} : AllSlots P (t.mapSlot e) ↔ AllSlots (P ∘ e) t := by
  induction t with
  | leaf _ => simp [BoxQueryTree.mapSlot_leaf, AllSlots]
  | query _ _ _ ih =>
      simp only [BoxQueryTree.mapSlot_query, AllSlots]
      exact and_congr_right fun _ ↦ forall_congr' ih

private lemma allSlots_mapOut {ι α β : Type*} {P : ι → Prop} {f : α → β} {t : BoxQueryTree ι α} :
    AllSlots P (t.mapOut f) ↔ AllSlots P t := by
  induction t with
  | leaf _ => simp [BoxQueryTree.mapOut_leaf, AllSlots]
  | query _ _ _ ih =>
      simp only [BoxQueryTree.mapOut_query, AllSlots]
      exact and_congr_right fun _ ↦ forall_congr' ih

private lemma allSlots_bindTree {ι α β : Type*} {P : ι → Prop} {t : BoxQueryTree ι α}
    {f : α → BoxQueryTree ι β} (ht : AllSlots P t) (hf : ∀ a, AllSlots P (f a)) :
    AllSlots P (t.bindTree f) := by
  induction t with
  | leaf a => simpa [BoxQueryTree.bindTree_leaf] using hf a
  | query _ _ _ ih =>
      simp only [BoxQueryTree.bindTree_query, AllSlots] at ht ⊢
      exact ⟨ht.1, fun b ↦ ih b (ht.2 b)⟩

private lemma allSlots_mono {ι α : Type*} {P Q : ι → Prop} {t : BoxQueryTree ι α}
    (hpq : ∀ k, P k → Q k) (ht : AllSlots P t) : AllSlots Q t := by
  induction t with
  | leaf _ => trivial
  | query _ _ _ ih => exact ⟨hpq _ ht.1, fun b ↦ ih b (ht.2 b)⟩

private lemma allSlots_sumInl {ι₁ ι₂ α : Type*} (t : BoxQueryTree ι₁ α) :
    AllSlots (fun s : ι₁ ⊕ ι₂ ↦ s.isLeft = true) (t.mapSlot Sum.inl) := by
  rw [allSlots_mapSlot]; induction t with
  | leaf _ => trivial
  | query _ _ _ ih => exact ⟨rfl, ih⟩

private lemma allSlots_sumInr {ι₁ ι₂ α : Type*} (t : BoxQueryTree ι₂ α) :
    AllSlots (fun s : ι₁ ⊕ ι₂ ↦ s.isRight = true) (t.mapSlot Sum.inr) := by
  rw [allSlots_mapSlot]; induction t with
  | leaf _ => trivial
  | query _ _ _ ih => exact ⟨rfl, ih⟩

private lemma allSlots_prodMk {ι α : Type*} (k₀ : Fin 3) (t : BoxQueryTree ι α) :
    AllSlots (fun p : Fin 3 × ι ↦ p.1 = k₀) (t.mapSlot (Prod.mk k₀)) := by
  rw [allSlots_mapSlot]; induction t with
  | leaf _ => trivial
  | query _ _ _ ih => exact ⟨rfl, ih⟩

private lemma nonRepeating_of_allSlots {ι α : Type*} [DecidableEq ι] {P : ι → Prop}
    {t : BoxQueryTree ι α} (hP : AllSlots P t) {s₁ s₂ : Finset ι}
    (ht : t.NonRepeating s₁) (hs₂ : ∀ k ∈ s₂, ¬ P k) : t.NonRepeating (s₁ ∪ s₂) := by
  induction t generalizing s₁ with
  | leaf _ => simp
  | query slot _ _ ih =>
      rw [BoxQueryTree.nonRepeating_query] at ht ⊢
      exact ⟨fun hm ↦ (Finset.mem_union.mp hm).elim ht.1 fun h2 ↦ hs₂ slot h2 hP.1,
        fun b ↦ by rw [← Finset.insert_union]; exact ih b (hP.2 b) (ht.2 b)⟩

private lemma nonRepeating_bindTree {ι α β : Type*} [DecidableEq ι] {P Q : ι → Prop}
    {t : BoxQueryTree ι α} {f : α → BoxQueryTree ι β} (hP : AllSlots P t)
    (hQ : ∀ a, AllSlots Q (f a)) (hPQ : ∀ k, P k → ¬ Q k) {s : Finset ι} (hs : ∀ k ∈ s, ¬ Q k)
    (ht : t.NonRepeating s) (hf : ∀ a, (f a).NonRepeating ∅) : (t.bindTree f).NonRepeating s := by
  induction t generalizing s with
  | leaf a => simpa using nonRepeating_of_allSlots (hQ a) (hf a) hs
  | query slot _ _ ih =>
      rw [BoxQueryTree.nonRepeating_query] at ht
      rw [BoxQueryTree.bindTree_query, BoxQueryTree.nonRepeating_query]
      exact ⟨ht.1, fun b ↦ ih b (hP.2 b)
        (fun k hk ↦ (Finset.mem_insert.mp hk).elim (· ▸ hPQ slot hP.1) (hs k)) (ht.2 b)⟩

private lemma traceSlotInp_eq_none_of_not_allSlots {ι α : Type*} [DecidableEq ι] {P : ι → Prop}
    {t : BoxQueryTree ι α} (ht : AllSlots P t) (ans : ι → Bool) {k : ι} (hk : ¬ P k) :
    t.traceSlotInp ans k = none := by
  induction t with
  | leaf _ => simp
  | query _ _ _ ih =>
      simp [show k ≠ _ from fun h ↦ hk (h ▸ ht.1), ih (ans _) (ht.2 (ans _))]

private lemma traceSlotInp_bindTree_of_not_allSlots {ι α β : Type*} [DecidableEq ι] {P : ι → Prop}
    {t : BoxQueryTree ι α} (ht : AllSlots P t) (f : α → BoxQueryTree ι β) (ans : ι → Bool)
    {k : ι} (hk : ¬ P k) :
    (t.bindTree f).traceSlotInp ans k = (f (t.evalTree ans)).traceSlotInp ans k := by
  induction t with
  | leaf _ => simp
  | query _ _ _ ih =>
      simp [show k ≠ _ from fun h ↦ hk (h ▸ ht.1), ih (ans _) (ht.2 (ans _))]

private lemma traceSlotInp_bindTree_of_cont_not_allSlots {ι α β : Type*} [DecidableEq ι]
    {Q : ι → Prop} (t : BoxQueryTree ι α) {f : α → BoxQueryTree ι β} (hf : ∀ a, AllSlots Q (f a))
    (ans : ι → Bool) {k : ι} (hk : ¬ Q k) :
    (t.bindTree f).traceSlotInp ans k = t.traceSlotInp ans k := by
  induction t with
  | leaf a => simp [traceSlotInp_eq_none_of_not_allSlots (hf a) ans hk]
  | query slot _ _ ih =>
      simp only [BoxQueryTree.bindTree_query, BoxQueryTree.traceSlotInp_query]
      split_ifs <;> [rfl; exact ih (ans slot)]

private def bindSum {ι₁ ι₂ α β : Type*} (t : BoxQueryTree ι₁ α)
    (k : α → BoxQueryTree ι₂ β) : BoxQueryTree (ι₁ ⊕ ι₂) β :=
  (t.mapSlot Sum.inl).bindTree fun a ↦ (k a).mapSlot Sum.inr

private lemma bindSum_nonRepeating {ι₁ ι₂ α β : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {t : BoxQueryTree ι₁ α} {k : α → BoxQueryTree ι₂ β} (ht : t.NonRepeating ∅)
    (hk : ∀ a, (k a).NonRepeating ∅) : (bindSum t k).NonRepeating ∅ :=
  nonRepeating_bindTree (allSlots_sumInl t) (fun a ↦ allSlots_sumInr (k a))
    (fun s hs ↦ by cases s <;> simp_all) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    (by simpa using ht.mapSlot Sum.inl_injective)
    (fun a ↦ by simpa using (hk a).mapSlot Sum.inr_injective)

private lemma evalTree_bindSum {ι₁ ι₂ α β : Type*} (t : BoxQueryTree ι₁ α)
    (k : α → BoxQueryTree ι₂ β) (ans : ι₁ ⊕ ι₂ → Bool) :
    (bindSum t k).evalTree ans = (k (t.evalTree (ans ∘ Sum.inl))).evalTree (ans ∘ Sum.inr) := by
  simp [bindSum]

private lemma traceSlotInp_bindSum_inl {ι₁ ι₂ α β : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (t : BoxQueryTree ι₁ α) (k : α → BoxQueryTree ι₂ β) (ans : ι₁ ⊕ ι₂ → Bool) (i₁ : ι₁) :
    (bindSum t k).traceSlotInp ans (Sum.inl i₁) = t.traceSlotInp (ans ∘ Sum.inl) i₁ := by
  rw [bindSum, traceSlotInp_bindTree_of_cont_not_allSlots _ (fun a ↦ allSlots_sumInr (k a))
      ans (by simp),
    BoxQueryTree.traceSlotInp_mapSlot Sum.inl_injective]

private lemma traceSlotInp_bindSum_inr {ι₁ ι₂ α β : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (t : BoxQueryTree ι₁ α) (k : α → BoxQueryTree ι₂ β) (ans : ι₁ ⊕ ι₂ → Bool) (i₂ : ι₂) :
    (bindSum t k).traceSlotInp ans (Sum.inr i₂) =
      (k (t.evalTree (ans ∘ Sum.inl))).traceSlotInp (ans ∘ Sum.inr) i₂ := by
  rw [bindSum, traceSlotInp_bindTree_of_not_allSlots (allSlots_sumInl t) _ ans (by simp),
    BoxQueryTree.evalTree_mapSlot, BoxQueryTree.traceSlotInp_mapSlot Sum.inr_injective]

private lemma treeJointProb_bindSum {ι₁ ι₂ α₁ β₁ α₂ β₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype α₁] [DecidableEq α₁] [Fintype β₁] [DecidableEq β₁]
    [DecidableEq α₂] [DecidableEq β₂]
    (P : BinaryBox) (tA₁ : BoxQueryTree ι₁ α₁) (tB₁ : BoxQueryTree ι₁ β₁)
    (kA : α₁ → BoxQueryTree ι₂ α₂) (kB : β₁ → BoxQueryTree ι₂ β₂) (a₂ : α₂) (b₂ : β₂) :
    treeJointProb P (bindSum tA₁ kA) (bindSum tB₁ kB) a₂ b₂ =
      ∑ a₁ : α₁, ∑ b₁ : β₁,
        treeJointProb P tA₁ tB₁ a₁ b₁ * treeJointProb P (kA a₁) (kB b₁) a₂ b₂ := by
  let piSum := Equiv.sumArrowEquivProdArrow ι₁ ι₂ Bool
  let F (q : α₁ × β₁) (p : ((ι₁ → Bool) × (ι₂ → Bool)) × ((ι₁ → Bool) × (ι₂ → Bool))) : ℝ :=
    if (tA₁.evalTree p.1.1 = q.1 ∧ tB₁.evalTree p.2.1 = q.2) ∧
        ((kA q.1).evalTree p.1.2 = a₂ ∧ (kB q.2).evalTree p.2.2 = b₂) then
      (∏ i₁ : ι₁, P ((tA₁.traceSlotInp p.1.1 i₁).getD false)
        ((tB₁.traceSlotInp p.2.1 i₁).getD false) (p.1.1 i₁) (p.2.1 i₁)) *
      (∏ i₂ : ι₂, P (((kA q.1).traceSlotInp p.1.2 i₂).getD false)
        (((kB q.2).traceSlotInp p.2.2 i₂).getD false) (p.1.2 i₂) (p.2.2 i₂)) else 0
  rw [treeJointProb_def]
  trans ∑ p : ((ι₁ → Bool) × (ι₂ → Bool)) × ((ι₁ → Bool) × (ι₂ → Bool)), ∑ q : α₁ × β₁, F q p
  · rw [Fintype.sum_prod_type]
    refine Fintype.sum_equiv piSum _ _ fun ansA ↦ Fintype.sum_equiv piSum _ _ fun ansB ↦ ?_
    let a1s := tA₁.evalTree (piSum ansA).1
    let b1s := tB₁.evalTree (piSum ansB).1
    symm
    rw [Finset.sum_eq_single (a1s, b1s)
      (fun q _ hq ↦ ite_eq_right_iff.mpr fun ⟨⟨ha, hb⟩, _⟩ ↦
        (hq (Prod.ext ha.symm hb.symm)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    dsimp only [F]
    have hA_eq : (bindSum tA₁ kA).evalTree ansA = (kA a1s).evalTree (piSum ansA).2 :=
      evalTree_bindSum tA₁ kA ansA
    have hB_eq : (bindSum tB₁ kB).evalTree ansB = (kB b1s).evalTree (piSum ansB).2 :=
      evalTree_bindSum tB₁ kB ansB
    by_cases hev : (kA a1s).evalTree (piSum ansA).2 = a₂ ∧
        (kB b1s).evalTree (piSum ansB).2 = b₂
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨⟨rfl, rfl⟩, hev⟩).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨hA_eq.trans hev.1, hB_eq.trans hev.2⟩).elim),
        Fintype.prod_sum_type]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i₁ _ ↦ ?_)
        (Finset.prod_congr rfl fun i₂ _ ↦ ?_)
      · rw [traceSlotInp_bindSum_inl, traceSlotInp_bindSum_inl]; rfl
      · rw [traceSlotInp_bindSum_inr, traceSlotInp_bindSum_inr]; rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hev h.2).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hev ⟨hA_eq.symm.trans h.1, hB_eq.symm.trans h.2⟩).elim)]
  · rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
    simp only [F, treeJointProb_def]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ansA₁ _ ↦ Finset.sum_congr rfl fun ansA₂ _ ↦ ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ansB₁ _ ↦ Finset.sum_congr rfl fun ansB₂ _ ↦ ?_
    by_cases h1a : tA₁.evalTree ansA₁ = a₁ <;> by_cases h1b : tB₁.evalTree ansB₁ = b₁ <;>
      by_cases h2a : (kA a₁).evalTree ansA₂ = a₂ <;>
      by_cases h2b : (kB b₁).evalTree ansB₂ = b₂ <;>
      simp [h1a, h1b, h2a, h2b]

private lemma sum_bool_mul_treeJointProb {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : BinaryBox) (tA : BoxQueryTree ι α) (tB : BoxQueryTree ι β) (F : α → β → ℝ) :
    ∑ a : α, ∑ b : β, F a b * treeJointProb P tA tB a b =
      ∑ ansA : ι → Bool, ∑ ansB : ι → Bool,
        F (tA.evalTree ansA) (tB.evalTree ansB) *
          ∏ k : ι, P ((tA.traceSlotInp ansA k).getD false)
            ((tB.traceSlotInp ansB k).getD false) (ansA k) (ansB k) := by
  simp only [treeJointProb_def, Finset.mul_sum, mul_ite, mul_zero]
  trans ∑ p : α × β, ∑ q : (ι → Bool) × (ι → Bool),
      if tA.evalTree q.1 = p.1 ∧ tB.evalTree q.2 = p.2 then
        F p.1 p.2 * ∏ k : ι, P ((tA.traceSlotInp q.1 k).getD false)
          ((tB.traceSlotInp q.2 k).getD false) (q.1 k) (q.2 k) else 0
  · simp only [Fintype.sum_prod_type]
  · rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ansA _ ↦ Finset.sum_congr rfl fun ansB _ ↦ ?_
    rw [Finset.sum_eq_single (tA.evalTree ansA)
      (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single (tB.evalTree ansB)
      (fun b _ hb ↦ by simp [Ne.symm hb])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp

private lemma sum_treeJointProb_mapOut_left {ι α α' β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α'] [Fintype β] [DecidableEq β]
    (P : BinaryBox) (tA : BoxQueryTree ι α) (tB : BoxQueryTree ι β) (f : α → α')
    (H : α' → β → ℝ) :
    ∑ a' : α', ∑ b : β, H a' b * treeJointProb P (tA.mapOut f) tB a' b =
      ∑ a : α, ∑ b : β, H (f a) b * treeJointProb P tA tB a b := by
  rw [sum_bool_mul_treeJointProb P (tA.mapOut f) tB H,
    sum_bool_mul_treeJointProb P tA tB fun a b ↦ H (f a) b]
  simp only [BoxQueryTree.evalTree_mapOut, BoxQueryTree.traceSlotInp_mapOut]

private lemma sum_treeJointProb_mapOut {ι α α' β β' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
    (P : BinaryBox) (tA : BoxQueryTree ι α) (tB : BoxQueryTree ι β)
    (f : α → α') (g : β → β') (H : α' → β' → ℝ) :
    ∑ a' : α', ∑ b' : β', H a' b' * treeJointProb P (tA.mapOut f) (tB.mapOut g) a' b' =
      ∑ a : α, ∑ b : β, H (f a) (g b) * treeJointProb P tA tB a b := by
  rw [sum_bool_mul_treeJointProb P (tA.mapOut f) (tB.mapOut g) H,
    sum_bool_mul_treeJointProb P tA tB fun a b ↦ H (f a) (g b)]
  simp only [BoxQueryTree.evalTree_mapOut, BoxQueryTree.traceSlotInp_mapOut]

private def seq3Tree {ι : Type*} (t₀ t₁ t₂ : BoxQueryTree ι Bool) :
    BoxQueryTree (Fin 3 × ι) (Bool × Bool × Bool) :=
  (t₀.mapSlot (Prod.mk (0 : Fin 3))).bindTree fun a₀ ↦
    (t₁.mapSlot (Prod.mk (1 : Fin 3))).bindTree fun a₁ ↦
      (t₂.mapSlot (Prod.mk (2 : Fin 3))).mapOut fun a₂ ↦ (a₀, a₁, a₂)

private lemma seq3Tree_nonRepeating {ι : Type*} [DecidableEq ι] {t₀ t₁ t₂ : BoxQueryTree ι Bool}
    (h₀ : t₀.NonRepeating ∅) (h₁ : t₁.NonRepeating ∅) (h₂ : t₂.NonRepeating ∅) :
    (seq3Tree t₀ t₁ t₂).NonRepeating ∅ := by
  have h12' (a₀ : Bool) : ((t₁.mapSlot (Prod.mk (1 : Fin 3))).bindTree fun a₁ ↦
      (t₂.mapSlot (Prod.mk (2 : Fin 3))).mapOut fun a₂ ↦ (a₀, a₁, a₂)).NonRepeating ∅ :=
    nonRepeating_bindTree (allSlots_prodMk 1 t₁)
      (fun _ ↦ by rw [allSlots_mapOut]; exact allSlots_prodMk 2 t₂)
      (fun p hp h2 ↦ by simp_all) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
      (by simpa using h₁.mapSlot (Prod.mk_right_injective (1 : Fin 3)))
      (fun _ ↦ by rw [BoxQueryTree.nonRepeating_mapOut]; simpa using
        h₂.mapSlot (Prod.mk_right_injective (2 : Fin 3)))
  have hall12 (a₀ : Bool) : AllSlots (fun p : Fin 3 × ι ↦ p.1 = 1 ∨ p.1 = 2)
      ((t₁.mapSlot (Prod.mk (1 : Fin 3))).bindTree fun a₁ ↦
        (t₂.mapSlot (Prod.mk (2 : Fin 3))).mapOut fun a₂ ↦ (a₀, a₁, a₂)) :=
    allSlots_bindTree (allSlots_mono (fun _ h ↦ Or.inl h) (allSlots_prodMk 1 t₁))
      fun _ ↦ by
        rw [allSlots_mapOut]; exact allSlots_mono (fun _ h ↦ Or.inr h) (allSlots_prodMk 2 t₂)
  exact nonRepeating_bindTree (allSlots_prodMk 0 t₀) hall12
    (fun p hp h12p ↦ by rcases h12p with h | h <;> simp_all)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    (by simpa using h₀.mapSlot (Prod.mk_right_injective (0 : Fin 3))) h12'

private lemma evalTree_seq3Tree {ι : Type*} (t₀ t₁ t₂ : BoxQueryTree ι Bool)
    (ans : Fin 3 × ι → Bool) :
    (seq3Tree t₀ t₁ t₂).evalTree ans =
      (t₀.evalTree (ans ∘ Prod.mk 0), t₁.evalTree (ans ∘ Prod.mk 1),
        t₂.evalTree (ans ∘ Prod.mk 2)) := by
  simp [seq3Tree]

private lemma traceSlotInp_seq3Tree_zero {ι : Type*} [DecidableEq ι]
    (t₀ t₁ t₂ : BoxQueryTree ι Bool) (ans : Fin 3 × ι → Bool) (i : ι) :
    (seq3Tree t₀ t₁ t₂).traceSlotInp ans (0, i) = t₀.traceSlotInp (ans ∘ Prod.mk 0) i := by
  have hall12 (a₀ : Bool) : AllSlots (fun p : Fin 3 × ι ↦ p.1 = 1 ∨ p.1 = 2)
      ((t₁.mapSlot (Prod.mk (1 : Fin 3))).bindTree fun a₁ ↦
        (t₂.mapSlot (Prod.mk (2 : Fin 3))).mapOut fun a₂ ↦ (a₀, a₁, a₂)) :=
    allSlots_bindTree (allSlots_mono (fun _ h ↦ Or.inl h) (allSlots_prodMk 1 t₁))
      fun _ ↦ by
        rw [allSlots_mapOut]; exact allSlots_mono (fun _ h ↦ Or.inr h) (allSlots_prodMk 2 t₂)
  rw [seq3Tree, traceSlotInp_bindTree_of_cont_not_allSlots _ hall12 ans (by simp),
    BoxQueryTree.traceSlotInp_mapSlot (Prod.mk_right_injective (0 : Fin 3))]

private lemma traceSlotInp_seq3Tree_one {ι : Type*} [DecidableEq ι]
    (t₀ t₁ t₂ : BoxQueryTree ι Bool) (ans : Fin 3 × ι → Bool) (i : ι) :
    (seq3Tree t₀ t₁ t₂).traceSlotInp ans (1, i) = t₁.traceSlotInp (ans ∘ Prod.mk 1) i := by
  rw [seq3Tree, traceSlotInp_bindTree_of_not_allSlots (allSlots_prodMk 0 t₀) _ ans (by simp),
    traceSlotInp_bindTree_of_cont_not_allSlots _
      (fun _ ↦ by rw [allSlots_mapOut]; exact allSlots_prodMk 2 t₂) ans (by simp),
    BoxQueryTree.traceSlotInp_mapSlot (Prod.mk_right_injective (1 : Fin 3))]

private lemma traceSlotInp_seq3Tree_two {ι : Type*} [DecidableEq ι]
    (t₀ t₁ t₂ : BoxQueryTree ι Bool) (ans : Fin 3 × ι → Bool) (i : ι) :
    (seq3Tree t₀ t₁ t₂).traceSlotInp ans (2, i) = t₂.traceSlotInp (ans ∘ Prod.mk 2) i := by
  rw [seq3Tree, traceSlotInp_bindTree_of_not_allSlots (allSlots_prodMk 0 t₀) _ ans (by simp),
    traceSlotInp_bindTree_of_not_allSlots (allSlots_prodMk 1 t₁) _ ans (by simp),
    BoxQueryTree.traceSlotInp_mapOut,
    BoxQueryTree.traceSlotInp_mapSlot (Prod.mk_right_injective (2 : Fin 3))]

private lemma sum_six_factor {α : Type*} [Fintype α] (F₀ F₁ F₂ : α → α → ℝ) :
    (∑ a₀ : α, ∑ a₁ : α, ∑ a₂ : α, ∑ b₀ : α, ∑ b₁ : α, ∑ b₂ : α,
        F₀ a₀ b₀ * F₁ a₁ b₁ * F₂ a₂ b₂) =
      (∑ a₀ : α, ∑ b₀ : α, F₀ a₀ b₀) * (∑ a₁ : α, ∑ b₁ : α, F₁ a₁ b₁) *
        (∑ a₂ : α, ∑ b₂ : α, F₂ a₂ b₂) := by
  let e6 : (α × α × α) × (α × α × α) ≃ (α × α) × (α × α) × (α × α) :=
    { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2))
      invFun := fun q ↦ ((q.1.1, q.2.1.1, q.2.2.1), (q.1.2, q.2.1.2, q.2.2.2))
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  trans ∑ p : (α × α × α) × (α × α × α),
      F₀ p.1.1 p.2.1 * F₁ p.1.2.1 p.2.2.1 * F₂ p.1.2.2 p.2.2.2
  · simp only [Fintype.sum_prod_type]
  · rw [Fintype.sum_equiv e6
      (fun p ↦ F₀ p.1.1 p.2.1 * F₁ p.1.2.1 p.2.2.1 * F₂ p.1.2.2 p.2.2.2)
      (fun q ↦ F₀ q.1.1 q.1.2 * F₁ q.2.1.1 q.2.1.2 * F₂ q.2.2.1 q.2.2.2) fun _ ↦ rfl]
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma treeJointProb_seq3 {ι : Type*} [Fintype ι] [DecidableEq ι] (P : BinaryBox)
    (tA₀ tA₁ tA₂ tB₀ tB₁ tB₂ : BoxQueryTree ι Bool) (a₀ a₁ a₂ b₀ b₁ b₂ : Bool) :
    treeJointProb P (seq3Tree tA₀ tA₁ tA₂) (seq3Tree tB₀ tB₁ tB₂) (a₀, a₁, a₂) (b₀, b₁, b₂) =
      treeJointProb P tA₀ tB₀ a₀ b₀ * treeJointProb P tA₁ tB₁ a₁ b₁ *
        treeJointProb P tA₂ tB₂ a₂ b₂ := by
  let e3 : (Fin 3 × ι → Bool) ≃ (ι → Bool) × (ι → Bool) × (ι → Bool) :=
    { toFun := fun ans ↦ (fun i ↦ ans (0, i), fun i ↦ ans (1, i), fun i ↦ ans (2, i))
      invFun := fun p k ↦ if k.1 = 0 then p.1 k.2 else if k.1 = 1 then p.2.1 k.2 else p.2.2 k.2
      left_inv := fun ans ↦ by ext ⟨k, i⟩; fin_cases k <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hc0 (p : (ι → Bool) × (ι → Bool) × (ι → Bool)) : e3.symm p ∘ Prod.mk 0 = p.1 := rfl
  have hc1 (p : (ι → Bool) × (ι → Bool) × (ι → Bool)) : e3.symm p ∘ Prod.mk 1 = p.2.1 := rfl
  have hc2 (p : (ι → Bool) × (ι → Bool) × (ι → Bool)) : e3.symm p ∘ Prod.mk 2 = p.2.2 := rfl
  rw [treeJointProb_def]
  trans ∑ pA : (ι → Bool) × (ι → Bool) × (ι → Bool),
      ∑ pB : (ι → Bool) × (ι → Bool) × (ι → Bool),
        (if tA₀.evalTree pA.1 = a₀ ∧ tB₀.evalTree pB.1 = b₀ then
          ∏ i : ι, P ((tA₀.traceSlotInp pA.1 i).getD false)
            ((tB₀.traceSlotInp pB.1 i).getD false) (pA.1 i) (pB.1 i) else 0) *
        (if tA₁.evalTree pA.2.1 = a₁ ∧ tB₁.evalTree pB.2.1 = b₁ then
          ∏ i : ι, P ((tA₁.traceSlotInp pA.2.1 i).getD false)
            ((tB₁.traceSlotInp pB.2.1 i).getD false) (pA.2.1 i) (pB.2.1 i) else 0) *
        (if tA₂.evalTree pA.2.2 = a₂ ∧ tB₂.evalTree pB.2.2 = b₂ then
          ∏ i : ι, P ((tA₂.traceSlotInp pA.2.2 i).getD false)
            ((tB₂.traceSlotInp pB.2.2 i).getD false) (pA.2.2 i) (pB.2.2 i) else 0)
  · refine (Fintype.sum_equiv e3.symm _ _ fun pA ↦
      Fintype.sum_equiv e3.symm _ _ fun pB ↦ ?_).symm
    have htr0 (i : ι) : (seq3Tree tA₀ tA₁ tA₂).traceSlotInp (e3.symm pA) (0, i) =
        tA₀.traceSlotInp pA.1 i := by rw [traceSlotInp_seq3Tree_zero, hc0]
    have htr1 (i : ι) : (seq3Tree tA₀ tA₁ tA₂).traceSlotInp (e3.symm pA) (1, i) =
        tA₁.traceSlotInp pA.2.1 i := by rw [traceSlotInp_seq3Tree_one, hc1]
    have htr2 (i : ι) : (seq3Tree tA₀ tA₁ tA₂).traceSlotInp (e3.symm pA) (2, i) =
        tA₂.traceSlotInp pA.2.2 i := by rw [traceSlotInp_seq3Tree_two, hc2]
    have htrB0 (i : ι) : (seq3Tree tB₀ tB₁ tB₂).traceSlotInp (e3.symm pB) (0, i) =
        tB₀.traceSlotInp pB.1 i := by rw [traceSlotInp_seq3Tree_zero, hc0]
    have htrB1 (i : ι) : (seq3Tree tB₀ tB₁ tB₂).traceSlotInp (e3.symm pB) (1, i) =
        tB₁.traceSlotInp pB.2.1 i := by rw [traceSlotInp_seq3Tree_one, hc1]
    have htrB2 (i : ι) : (seq3Tree tB₀ tB₁ tB₂).traceSlotInp (e3.symm pB) (2, i) =
        tB₂.traceSlotInp pB.2.2 i := by rw [traceSlotInp_seq3Tree_two, hc2]
    have hprod :
        (∏ k : Fin 3 × ι,
            P (((seq3Tree tA₀ tA₁ tA₂).traceSlotInp (e3.symm pA) k).getD false)
              (((seq3Tree tB₀ tB₁ tB₂).traceSlotInp (e3.symm pB) k).getD false)
              (e3.symm pA k) (e3.symm pB k)) =
          (∏ i : ι, P ((tA₀.traceSlotInp pA.1 i).getD false)
            ((tB₀.traceSlotInp pB.1 i).getD false) (pA.1 i) (pB.1 i)) *
          (∏ i : ι, P ((tA₁.traceSlotInp pA.2.1 i).getD false)
            ((tB₁.traceSlotInp pB.2.1 i).getD false) (pA.2.1 i) (pB.2.1 i)) *
          (∏ i : ι, P ((tA₂.traceSlotInp pA.2.2 i).getD false)
            ((tB₂.traceSlotInp pB.2.2 i).getD false) (pA.2.2 i) (pB.2.2 i)) := by
      rw [Fintype.prod_prod_type, Fin.prod_univ_three]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
      · exact Finset.prod_congr rfl fun i _ ↦ by rw [htr0, htrB0]; rfl
      · exact Finset.prod_congr rfl fun i _ ↦ by rw [htr1, htrB1]; rfl
      · exact Finset.prod_congr rfl fun i _ ↦ by rw [htr2, htrB2]; rfl
    rw [evalTree_seq3Tree, evalTree_seq3Tree, hc0, hc1, hc2, hc0, hc1, hc2, hprod]
    simp only [Prod.mk.injEq]
    split_ifs <;> first | (exfalso; tauto) | ring
  · simp only [Fintype.sum_prod_type, treeJointProb_def]
    exact sum_six_factor
      (fun ansA₀ ansB₀ ↦ if tA₀.evalTree ansA₀ = a₀ ∧ tB₀.evalTree ansB₀ = b₀ then
        ∏ k : ι, P ((tA₀.traceSlotInp ansA₀ k).getD false)
          ((tB₀.traceSlotInp ansB₀ k).getD false) (ansA₀ k) (ansB₀ k) else 0)
      (fun ansA₁ ansB₁ ↦ if tA₁.evalTree ansA₁ = a₁ ∧ tB₁.evalTree ansB₁ = b₁ then
        ∏ k : ι, P ((tA₁.traceSlotInp ansA₁ k).getD false)
          ((tB₁.traceSlotInp ansB₁ k).getD false) (ansA₁ k) (ansB₁ k) else 0)
      (fun ansA₂ ansB₂ ↦ if tA₂.evalTree ansA₂ = a₂ ∧ tB₂.evalTree ansB₂ = b₂ then
        ∏ k : ι, P ((tA₂.traceSlotInp ansA₂ k).getD false)
          ((tB₂.traceSlotInp ansB₂ k).getD false) (ansA₂ k) (ansB₂ k) else 0)

end QueryTreeAlgebra

section BiasProtocols

private structure ShareProto (X Y : Type*) : Type _ where
  σ : Type
  ι : Type
  [finσ : Fintype σ]
  [finι : Fintype ι]
  [decι : DecidableEq ι]
  w : σ → ℝ
  hw0 : ∀ s, 0 ≤ w s
  hw1 : ∑ s : σ, w s = 1
  tA : σ → X → BoxQueryTree ι Bool
  tB : σ → Y → BoxQueryTree ι Bool
  nonrepA : ∀ s x, (tA s x).NonRepeating ∅
  nonrepB : ∀ s y, (tB s y).NonRepeating ∅

attribute [local instance] ShareProto.finσ ShareProto.finι ShareProto.decι

private def ShareProto.xorProb {X Y : Type*} (prot : ShareProto X Y) (Q : BinaryBox)
    (x : X) (y : Y) (z : Bool) : ℝ :=
  ∑ s : prot.σ, prot.w s * ∑ a : Bool, ∑ b : Bool,
    if xor a b = z then treeJointProb Q (prot.tA s x) (prot.tB s y) a b else 0

private def ShareProto.bias {X Y : Type*} (prot : ShareProto X Y) (Q : BinaryBox)
    (g : X × Y → Bool) (x : X) (y : Y) : ℝ :=
  prot.xorProb Q x y (g (x, y)) - prot.xorProb Q x y (!(g (x, y)))

private lemma boolSign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> simp

private lemma ShareProto.xorProb_add_not_eq_one {X Y : Type*} (prot : ShareProto X Y)
    {Q : BinaryBox} (hQ : Q ∈ NoSignalingSet Bool Bool Bool Bool) (x : X) (y : Y) (z : Bool) :
    prot.xorProb Q x y z + prot.xorProb Q x y (!z) = 1 := by
  simp only [ShareProto.xorProb]
  rw [← Finset.sum_add_distrib]
  have hs (s : prot.σ) :
      (∑ a : Bool, ∑ b : Bool, if xor a b = z then treeJointProb Q (prot.tA s x) (prot.tB s y) a b
        else 0) +
      (∑ a : Bool, ∑ b : Bool, if xor a b = !z then treeJointProb Q (prot.tA s x) (prot.tB s y) a b
        else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    trans ∑ a : Bool, ∑ b : Bool, treeJointProb Q (prot.tA s x) (prot.tB s y) a b
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by cases xor a b <;> cases z <;> simp
    · exact sum_treeJointProb_eq_one hQ (prot.nonrepA s x) (prot.nonrepB s y)
  rw [Finset.sum_congr rfl fun s _ ↦ by rw [← mul_add, hs s, mul_one], prot.hw1]

private lemma ShareProto.xorProb_eq_of_bias {X Y : Type*} (prot : ShareProto X Y)
    {Q : BinaryBox} (hQ : Q ∈ NoSignalingSet Bool Bool Bool Bool) (g : X × Y → Bool)
    (x : X) (y : Y) :
    prot.xorProb Q x y (g (x, y)) = (1 + prot.bias Q g x y) / 2 := by
  have h1 := prot.xorProb_add_not_eq_one hQ x y (g (x, y))
  simp only [ShareProto.bias]
  linarith

private lemma ShareProto.bias_eq_sum_boolSign {X Y : Type*} (prot : ShareProto X Y)
    (Q : BinaryBox) (g : X × Y → Bool) (x : X) (y : Y) :
    prot.bias Q g x y = ∑ s : prot.σ, prot.w s * ∑ a : Bool, ∑ b : Bool,
      boolSign (xor (xor a b) (g (x, y))) * treeJointProb Q (prot.tA s x) (prot.tB s y) a b := by
  simp only [ShareProto.bias, ShareProto.xorProb, ← Finset.sum_sub_distrib, ← mul_sub]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (prot.w s * ·) ?_
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  cases xor a b <;> cases g (x, y) <;> simp

private def andProto {X Y : Type*} (u : X → Bool) (v : Y → Bool) : ShareProto X Y where
  σ := Unit
  ι := Unit
  w _ := 1
  hw0 _ := zero_le_one
  hw1 := by simp
  tA _ x := .query () (u x) .leaf
  tB _ y := .query () (v y) .leaf
  nonrepA _ _ := by simp
  nonrepB _ _ := by simp

private lemma bias_andProto_isoBox {X Y : Type*} (u : X → Bool) (v : Y → Bool) (w : ℝ)
    (x : X) (y : Y) :
    (andProto u v).bias (isoBox w) (fun p ↦ u p.1 && v p.2) x y = 2 * w - 1 := by
  rw [ShareProto.bias_eq_sum_boolSign]
  change (∑ _ : Unit, (1 : ℝ) * ∑ a : Bool, ∑ b : Bool,
      boolSign (xor (xor a b) (u x && v y)) *
        treeJointProb (isoBox w) (.query () (u x) .leaf) (.query () (v y) .leaf) a b) = _
  rw [Fintype.sum_unique, one_mul]
  simp only [Fintype.sum_bool]
  have hev (a b : Bool) :
      treeJointProb (isoBox w) (.query () (u x) .leaf) (.query () (v y) .leaf) a b =
        isoBox w (u x) (v y) a b := by
    rw [treeJointProb_unit_query]
    simp only [Fintype.sum_bool, isoBox_apply]
    cases a <;> cases b <;> cases u x <;> cases v y <;> simp
  rw [hev false false, hev false true, hev true false, hev true true]
  simp only [isoBox_apply]
  cases u x <;> cases v y <;> simp <;> ring

private def xorProto {X Y : Type*} (prot₁ prot₂ : ShareProto X Y) : ShareProto X Y where
  σ := prot₁.σ × prot₂.σ
  ι := prot₁.ι ⊕ prot₂.ι
  w s := prot₁.w s.1 * prot₂.w s.2
  hw0 s := mul_nonneg (prot₁.hw0 s.1) (prot₂.hw0 s.2)
  hw1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, prot₂.hw1, mul_one, prot₁.hw1]
  tA s x := bindSum (prot₁.tA s.1 x) fun a₁ ↦ (prot₂.tA s.2 x).mapOut fun a₂ ↦ xor a₁ a₂
  tB s y := bindSum (prot₁.tB s.1 y) fun b₁ ↦ (prot₂.tB s.2 y).mapOut fun b₂ ↦ xor b₁ b₂
  nonrepA s x := bindSum_nonRepeating (prot₁.nonrepA s.1 x) fun _ ↦ by
    rw [BoxQueryTree.nonRepeating_mapOut]; exact prot₂.nonrepA s.2 x
  nonrepB s y := bindSum_nonRepeating (prot₁.nonrepB s.1 y) fun _ ↦ by
    rw [BoxQueryTree.nonRepeating_mapOut]; exact prot₂.nonrepB s.2 y

private lemma bias_xorProto {X Y : Type*} (prot₁ prot₂ : ShareProto X Y) (Q : BinaryBox)
    (g₁ g₂ : X × Y → Bool) (x : X) (y : Y) :
    (xorProto prot₁ prot₂).bias Q (fun p ↦ xor (g₁ p) (g₂ p)) x y =
      prot₁.bias Q g₁ x y * prot₂.bias Q g₂ x y := by
  rw [ShareProto.bias_eq_sum_boolSign, ShareProto.bias_eq_sum_boolSign,
    ShareProto.bias_eq_sum_boolSign]
  change (∑ s : prot₁.σ × prot₂.σ, (prot₁.w s.1 * prot₂.w s.2) *
      ∑ a : Bool, ∑ b : Bool,
        boolSign (xor (xor a b) (xor (g₁ (x, y)) (g₂ (x, y)))) *
          treeJointProb Q
            (bindSum (prot₁.tA s.1 x) fun a₁ ↦ (prot₂.tA s.2 x).mapOut fun a₂ ↦ xor a₁ a₂)
            (bindSum (prot₁.tB s.1 y) fun b₁ ↦ (prot₂.tB s.2 y).mapOut fun b₂ ↦ xor b₁ b₂) a b) =
    _
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
  have hinner :
      (∑ a : Bool, ∑ b : Bool,
          boolSign (xor (xor a b) (xor (g₁ (x, y)) (g₂ (x, y)))) *
            treeJointProb Q
              (bindSum (prot₁.tA s₁ x) fun a₁ ↦ (prot₂.tA s₂ x).mapOut fun a₂ ↦ xor a₁ a₂)
              (bindSum (prot₁.tB s₁ y) fun b₁ ↦ (prot₂.tB s₂ y).mapOut fun b₂ ↦ xor b₁ b₂) a b) =
        (∑ a₁ : Bool, ∑ b₁ : Bool,
            boolSign (xor (xor a₁ b₁) (g₁ (x, y))) *
              treeJointProb Q (prot₁.tA s₁ x) (prot₁.tB s₁ y) a₁ b₁) *
          (∑ a₂ : Bool, ∑ b₂ : Bool,
            boolSign (xor (xor a₂ b₂) (g₂ (x, y))) *
              treeJointProb Q (prot₂.tA s₂ x) (prot₂.tB s₂ y) a₂ b₂) := by
    have hlhs :
        (∑ a : Bool, ∑ b : Bool,
            boolSign (xor (xor a b) (xor (g₁ (x, y)) (g₂ (x, y)))) *
              treeJointProb Q
                (bindSum (prot₁.tA s₁ x) fun a₁ ↦ (prot₂.tA s₂ x).mapOut fun a₂ ↦ xor a₁ a₂)
                (bindSum (prot₁.tB s₁ y) fun b₁ ↦ (prot₂.tB s₂ y).mapOut fun b₂ ↦ xor b₁ b₂)
                a b) =
          ∑ a₁ : Bool, ∑ b₁ : Bool, treeJointProb Q (prot₁.tA s₁ x) (prot₁.tB s₁ y) a₁ b₁ *
            ∑ a : Bool, ∑ b : Bool,
              boolSign (xor (xor a b) (xor (g₁ (x, y)) (g₂ (x, y)))) *
                treeJointProb Q ((prot₂.tA s₂ x).mapOut fun a₂ ↦ xor a₁ a₂)
                  ((prot₂.tB s₂ y).mapOut fun b₂ ↦ xor b₁ b₂) a b := by
      simp_rw [treeJointProb_bindSum, Finset.mul_sum]
      simp only [Fintype.sum_bool]; ring
    rw [hlhs]
    have h2 (a₁ b₁ : Bool) :
        (∑ a : Bool, ∑ b : Bool,
            boolSign (xor (xor a b) (xor (g₁ (x, y)) (g₂ (x, y)))) *
              treeJointProb Q ((prot₂.tA s₂ x).mapOut fun a₂ ↦ xor a₁ a₂)
                ((prot₂.tB s₂ y).mapOut fun b₂ ↦ xor b₁ b₂) a b) =
          boolSign (xor (xor a₁ b₁) (g₁ (x, y))) *
            ∑ a₂ : Bool, ∑ b₂ : Bool,
              boolSign (xor (xor a₂ b₂) (g₂ (x, y))) *
                treeJointProb Q (prot₂.tA s₂ x) (prot₂.tB s₂ y) a₂ b₂ := by
      rw [sum_treeJointProb_mapOut Q (prot₂.tA s₂ x) (prot₂.tB s₂ y)
        (fun a₂ ↦ xor a₁ a₂) (fun b₂ ↦ xor b₁ b₂)
        (fun a b ↦ boolSign (xor (xor a b) (xor (g₁ (x, y)) (g₂ (x, y)))))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
        have hsign : boolSign (xor (xor (xor a₁ a₂) (xor b₁ b₂)) (xor (g₁ (x, y)) (g₂ (x, y)))) =
            boolSign (xor (xor a₁ b₁) (g₁ (x, y))) *
              boolSign (xor (xor a₂ b₂) (g₂ (x, y))) := by
          cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
            cases g₁ (x, y) <;> cases g₂ (x, y) <;> simp
        rw [hsign]; ring
    simp_rw [h2]
    have hmul (a₁ b₁ : Bool) :
        treeJointProb Q (prot₁.tA s₁ x) (prot₁.tB s₁ y) a₁ b₁ *
          (boolSign (xor (xor a₁ b₁) (g₁ (x, y))) *
            ∑ a₂ : Bool, ∑ b₂ : Bool, boolSign (xor (xor a₂ b₂) (g₂ (x, y))) *
              treeJointProb Q (prot₂.tA s₂ x) (prot₂.tB s₂ y) a₂ b₂) =
        (boolSign (xor (xor a₁ b₁) (g₁ (x, y))) *
          treeJointProb Q (prot₁.tA s₁ x) (prot₁.tB s₁ y) a₁ b₁) *
        (∑ a₂ : Bool, ∑ b₂ : Bool, boolSign (xor (xor a₂ b₂) (g₂ (x, y))) *
          treeJointProb Q (prot₂.tA s₂ x) (prot₂.tB s₂ y) a₂ b₂) := by ring
    simp_rw [hmul, ← Finset.sum_mul]
  dsimp only; rw [hinner]; ring

private def maj3 (u v w : Bool) : Bool :=
  (u && v) || (v && w) || (w && u)

private lemma xor_maj3_eq (a₀ a₁ a₂ b₀ b₁ b₂ : Bool) :
    xor (maj3 a₀ a₁ a₂) (maj3 b₀ b₁ b₂) =
      xor (maj3 (xor a₀ b₀) (xor a₁ b₁) (xor a₂ b₂))
        (xor ((xor a₀ a₂) && (xor b₁ b₂)) ((xor a₁ a₂) && (xor b₀ b₂))) := by
  cases a₀ <;> cases a₁ <;> cases a₂ <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> rfl

private lemma boolSign_xor_maj3 (z₀ z₁ z₂ g : Bool) :
    boolSign (xor (maj3 z₀ z₁ z₂) g) =
      (boolSign (xor z₀ g) + boolSign (xor z₁ g) + boolSign (xor z₂ g) -
        boolSign (xor z₀ g) * boolSign (xor z₁ g) * boolSign (xor z₂ g)) / 2 := by
  cases z₀ <;> cases z₁ <;> cases z₂ <;> cases g <;> norm_num [maj3]

private def aliceTail (a₀ a₁ a₂ : Bool) : BoxQueryTree Bool Bool :=
  .query false (xor a₀ a₂) fun c₁ ↦
    .query true (xor a₁ a₂) fun c₂ ↦
      .leaf (xor (xor (maj3 a₀ a₁ a₂) c₁) c₂)

private def bobTail (b₀ b₁ b₂ : Bool) : BoxQueryTree Bool Bool :=
  .query false (xor b₁ b₂) fun d₁ ↦
    .query true (xor b₀ b₂) fun d₂ ↦
      .leaf (xor (xor (maj3 b₀ b₁ b₂) d₁) d₂)

private lemma aliceTail_nonRepeating (a₀ a₁ a₂ : Bool) : (aliceTail a₀ a₁ a₂).NonRepeating ∅ := by
  simp [aliceTail]

private lemma bobTail_nonRepeating (b₀ b₁ b₂ : Bool) : (bobTail b₀ b₁ b₂).NonRepeating ∅ := by
  simp [bobTail]

private lemma sum_bool_fn (G : (Bool → Bool) → ℝ) :
    (∑ f : Bool → Bool, G f) = ∑ c₁ : Bool, ∑ c₂ : Bool, G fun b ↦ if b then c₂ else c₁ := by
  let e2 : (Bool → Bool) ≃ Bool × Bool :=
    { toFun := fun f ↦ (f false, f true)
      invFun := fun p k ↦ if k then p.2 else p.1
      left_inv := fun f ↦ by ext k; cases k <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e2 _ (fun p ↦ G fun b ↦ if b then p.2 else p.1)
    fun f ↦ congrArg G (e2.left_inv f).symm, Fintype.sum_prod_type]

private lemma sum_bool_tail_isoBox (w : ℝ) (a₀ a₁ a₂ b₀ b₁ b₂ g : Bool) :
    ∑ a : Bool, ∑ b : Bool,
        boolSign (xor (xor a b) g) *
          treeJointProb (isoBox w) (aliceTail a₀ a₁ a₂) (bobTail b₀ b₁ b₂) a b =
      (2 * w - 1) ^ 2 * boolSign (xor (maj3 (xor a₀ b₀) (xor a₁ b₁) (xor a₂ b₂)) g) := by
  rw [sum_bool_mul_treeJointProb, sum_bool_fn]
  simp_rw [sum_bool_fn]
  have hevA (c₁ c₂ : Bool) :
      (aliceTail a₀ a₁ a₂).evalTree (fun k ↦ if k then c₂ else c₁) =
        xor (xor (maj3 a₀ a₁ a₂) c₁) c₂ := by simp [aliceTail]
  have hevB (d₁ d₂ : Bool) :
      (bobTail b₀ b₁ b₂).evalTree (fun k ↦ if k then d₂ else d₁) =
        xor (xor (maj3 b₀ b₁ b₂) d₁) d₂ := by simp [bobTail]
  have htrA0 (c₁ c₂ : Bool) :
      ((aliceTail a₀ a₁ a₂).traceSlotInp (fun k ↦ if k then c₂ else c₁) false).getD false =
        xor a₀ a₂ := by simp [aliceTail]
  have htrA1 (c₁ c₂ : Bool) :
      ((aliceTail a₀ a₁ a₂).traceSlotInp (fun k ↦ if k then c₂ else c₁) true).getD false =
        xor a₁ a₂ := by simp [aliceTail]
  have htrB0 (d₁ d₂ : Bool) :
      ((bobTail b₀ b₁ b₂).traceSlotInp (fun k ↦ if k then d₂ else d₁) false).getD false =
        xor b₁ b₂ := by simp [bobTail]
  have htrB1 (d₁ d₂ : Bool) :
      ((bobTail b₀ b₁ b₂).traceSlotInp (fun k ↦ if k then d₂ else d₁) true).getD false =
        xor b₀ b₂ := by simp [bobTail]
  have hsign (c₁ c₂ d₁ d₂ : Bool) :
      boolSign (xor (xor (xor (xor (maj3 a₀ a₁ a₂) c₁) c₂)
          (xor (xor (maj3 b₀ b₁ b₂) d₁) d₂)) g) =
        boolSign (xor (maj3 (xor a₀ b₀) (xor a₁ b₁) (xor a₂ b₂)) g) *
          boolSign (xor (xor c₁ d₁) ((xor a₀ a₂) && (xor b₁ b₂))) *
          boolSign (xor (xor c₂ d₂) ((xor a₁ a₂) && (xor b₀ b₂))) := by
    have hA (m₀ m₁ : Bool) :
        xor (xor (xor m₀ c₁) c₂) (xor (xor m₁ d₁) d₂) =
          xor (xor m₀ m₁) (xor (xor c₁ d₁) (xor c₂ d₂)) := by
      cases m₀ <;> cases m₁ <;> cases c₁ <;> cases c₂ <;> cases d₁ <;> cases d₂ <;> rfl
    have hB (m₂ u v x₁ x₂ : Bool) :
        xor (xor (xor m₂ (xor u v)) (xor x₁ x₂)) g =
          xor (xor m₂ g) (xor (xor x₁ u) (xor x₂ v)) := by
      cases m₂ <;> cases u <;> cases v <;> cases x₁ <;> cases x₂ <;> cases g <;> rfl
    have hsplit :
        xor (xor (xor (xor (maj3 a₀ a₁ a₂) c₁) c₂)
            (xor (xor (maj3 b₀ b₁ b₂) d₁) d₂)) g =
          xor (xor (maj3 (xor a₀ b₀) (xor a₁ b₁) (xor a₂ b₂)) g)
            (xor (xor (xor c₁ d₁) ((xor a₀ a₂) && (xor b₁ b₂)))
              (xor (xor c₂ d₂) ((xor a₁ a₂) && (xor b₀ b₂)))) := by
      rw [hA, xor_maj3_eq a₀ a₁ a₂ b₀ b₁ b₂, hB]
    rw [hsplit, boolSign_xor, boolSign_xor, boolSign_xor]; ring
  have hterm (c₁ c₂ d₁ d₂ : Bool) :
      boolSign (xor (xor ((aliceTail a₀ a₁ a₂).evalTree fun k ↦ if k then c₂ else c₁)
          ((bobTail b₀ b₁ b₂).evalTree fun k ↦ if k then d₂ else d₁)) g) *
        ∏ k : Bool,
          isoBox w (((aliceTail a₀ a₁ a₂).traceSlotInp (fun k ↦ if k then c₂ else c₁) k).getD
              false)
            (((bobTail b₀ b₁ b₂).traceSlotInp (fun k ↦ if k then d₂ else d₁) k).getD false)
            (if k then c₂ else c₁) (if k then d₂ else d₁) =
      boolSign (xor (maj3 (xor a₀ b₀) (xor a₁ b₁) (xor a₂ b₂)) g) *
        (boolSign (xor (xor c₁ d₁) ((xor a₀ a₂) && (xor b₁ b₂))) *
          isoBox w (xor a₀ a₂) (xor b₁ b₂) c₁ d₁) *
        (boolSign (xor (xor c₂ d₂) ((xor a₁ a₂) && (xor b₀ b₂))) *
          isoBox w (xor a₁ a₂) (xor b₀ b₂) c₂ d₂) := by
    rw [hevA, hevB, hsign, Fintype.prod_bool, htrA0, htrA1, htrB0, htrB1]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  simp_rw [hterm]
  have hbox (u v : Bool) :
      (∑ c : Bool, ∑ d : Bool, boolSign (xor (xor c d) (u && v)) * isoBox w u v c d) =
        2 * w - 1 := by
    simp only [Fintype.sum_bool, isoBox_apply]
    cases u <;> cases v <;> simp <;> ring
  have hswap :
      (∑ c₁ : Bool, ∑ c₂ : Bool, ∑ d₁ : Bool, ∑ d₂ : Bool,
          boolSign (xor (maj3 (xor a₀ b₀) (xor a₁ b₁) (xor a₂ b₂)) g) *
            (boolSign (xor (xor c₁ d₁) ((xor a₀ a₂) && (xor b₁ b₂))) *
              isoBox w (xor a₀ a₂) (xor b₁ b₂) c₁ d₁) *
            (boolSign (xor (xor c₂ d₂) ((xor a₁ a₂) && (xor b₀ b₂))) *
              isoBox w (xor a₁ a₂) (xor b₀ b₂) c₂ d₂)) =
        boolSign (xor (maj3 (xor a₀ b₀) (xor a₁ b₁) (xor a₂ b₂)) g) *
          (∑ c₁ : Bool, ∑ d₁ : Bool,
            boolSign (xor (xor c₁ d₁) ((xor a₀ a₂) && (xor b₁ b₂))) *
              isoBox w (xor a₀ a₂) (xor b₁ b₂) c₁ d₁) *
          (∑ c₂ : Bool, ∑ d₂ : Bool,
            boolSign (xor (xor c₂ d₂) ((xor a₁ a₂) && (xor b₀ b₂))) *
              isoBox w (xor a₁ a₂) (xor b₀ b₂) c₂ d₂) := by
    simp only [Fintype.sum_bool]; ring
  rw [hswap, hbox, hbox]
  ring

private def majStepProto {X Y : Type*} (prot : ShareProto X Y) : ShareProto X Y where
  σ := Fin 3 → prot.σ
  ι := (Fin 3 × prot.ι) ⊕ Bool
  w s := ∏ k : Fin 3, prot.w (s k)
  hw0 s := Finset.prod_nonneg fun k _ ↦ prot.hw0 (s k)
  hw1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin 3) s₀ ↦ prot.w s₀)]
    exact Finset.prod_eq_one fun _ _ ↦ prot.hw1
  tA s x :=
    bindSum (seq3Tree (prot.tA (s 0) x) (prot.tA (s 1) x) (prot.tA (s 2) x))
      fun t ↦ aliceTail t.1 t.2.1 t.2.2
  tB s y :=
    bindSum (seq3Tree (prot.tB (s 0) y) (prot.tB (s 1) y) (prot.tB (s 2) y))
      fun t ↦ bobTail t.1 t.2.1 t.2.2
  nonrepA s x := bindSum_nonRepeating
    (seq3Tree_nonRepeating (prot.nonrepA (s 0) x) (prot.nonrepA (s 1) x) (prot.nonrepA (s 2) x))
    fun t ↦ aliceTail_nonRepeating t.1 t.2.1 t.2.2
  nonrepB s y := bindSum_nonRepeating
    (seq3Tree_nonRepeating (prot.nonrepB (s 0) y) (prot.nonrepB (s 1) y) (prot.nonrepB (s 2) y))
    fun t ↦ bobTail_nonRepeating t.1 t.2.1 t.2.2

private lemma bias_majStepProto_isoBox {X Y : Type*} (prot : ShareProto X Y)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (g : X × Y → Bool) (x : X) (y : Y) :
    (majStepProto prot).bias (isoBox w) g x y =
      ampMap (2 * w - 1) (prot.bias (isoBox w) g x y) := by
  have hQ : isoBox w ∈ NoSignalingSet Bool Bool Bool Bool := isoBox_mem_noSignalingSet hw0 hw1
  rw [ShareProto.bias_eq_sum_boolSign]
  change (∑ s : Fin 3 → prot.σ, (∏ k : Fin 3, prot.w (s k)) *
      ∑ a : Bool, ∑ b : Bool, boolSign (xor (xor a b) (g (x, y))) *
        treeJointProb (isoBox w)
          (bindSum (seq3Tree (prot.tA (s 0) x) (prot.tA (s 1) x) (prot.tA (s 2) x))
            fun t ↦ aliceTail t.1 t.2.1 t.2.2)
          (bindSum (seq3Tree (prot.tB (s 0) y) (prot.tB (s 1) y) (prot.tB (s 2) y))
            fun t ↦ bobTail t.1 t.2.1 t.2.2) a b) = _
  let e3 : (Fin 3 → prot.σ) ≃ prot.σ × prot.σ × prot.σ :=
    { toFun := fun s ↦ (s 0, s 1, s 2)
      invFun := fun p k ↦ if k.1 = 0 then p.1 else if k.1 = 1 then p.2.1 else p.2.2
      left_inv := fun s ↦ by ext k; fin_cases k <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hs_step (s : Fin 3 → prot.σ) :
      (∑ a : Bool, ∑ b : Bool,
          boolSign (xor (xor a b) (g (x, y))) *
            treeJointProb (isoBox w)
              (bindSum (seq3Tree (prot.tA (s 0) x) (prot.tA (s 1) x) (prot.tA (s 2) x))
                fun t ↦ aliceTail t.1 t.2.1 t.2.2)
              (bindSum (seq3Tree (prot.tB (s 0) y) (prot.tB (s 1) y) (prot.tB (s 2) y))
                fun t ↦ bobTail t.1 t.2.1 t.2.2) a b) =
        (2 * w - 1) ^ 2 *
          ∑ tA : Bool × Bool × Bool, ∑ tB : Bool × Bool × Bool,
            treeJointProb (isoBox w) (prot.tA (s 0) x) (prot.tB (s 0) y) tA.1 tB.1 *
              treeJointProb (isoBox w) (prot.tA (s 1) x) (prot.tB (s 1) y) tA.2.1 tB.2.1 *
              treeJointProb (isoBox w) (prot.tA (s 2) x) (prot.tB (s 2) y) tA.2.2 tB.2.2 *
              boolSign (xor (maj3 (xor tA.1 tB.1) (xor tA.2.1 tB.2.1) (xor tA.2.2 tB.2.2))
                (g (x, y))) := by
    simp_rw [treeJointProb_bindSum, Finset.mul_sum]
    have hswap :
        (∑ a : Bool, ∑ b : Bool, ∑ tA : Bool × Bool × Bool, ∑ tB : Bool × Bool × Bool,
            boolSign (xor (xor a b) (g (x, y))) *
              (treeJointProb (isoBox w)
                  (seq3Tree (prot.tA (s 0) x) (prot.tA (s 1) x) (prot.tA (s 2) x))
                  (seq3Tree (prot.tB (s 0) y) (prot.tB (s 1) y) (prot.tB (s 2) y)) tA tB *
                treeJointProb (isoBox w) (aliceTail tA.1 tA.2.1 tA.2.2)
                  (bobTail tB.1 tB.2.1 tB.2.2) a b)) =
          ∑ tA : Bool × Bool × Bool, ∑ tB : Bool × Bool × Bool,
            treeJointProb (isoBox w)
                (seq3Tree (prot.tA (s 0) x) (prot.tA (s 1) x) (prot.tA (s 2) x))
                (seq3Tree (prot.tB (s 0) y) (prot.tB (s 1) y) (prot.tB (s 2) y)) tA tB *
              ∑ a : Bool, ∑ b : Bool,
                boolSign (xor (xor a b) (g (x, y))) *
                  treeJointProb (isoBox w) (aliceTail tA.1 tA.2.1 tA.2.2)
                    (bobTail tB.1 tB.2.1 tB.2.2) a b := by
      trans ∑ tA : Bool × Bool × Bool, ∑ tB : Bool × Bool × Bool, ∑ a : Bool, ∑ b : Bool,
          boolSign (xor (xor a b) (g (x, y))) *
            (treeJointProb (isoBox w)
                (seq3Tree (prot.tA (s 0) x) (prot.tA (s 1) x) (prot.tA (s 2) x))
                (seq3Tree (prot.tB (s 0) y) (prot.tB (s 1) y) (prot.tB (s 2) y)) tA tB *
              treeJointProb (isoBox w) (aliceTail tA.1 tA.2.1 tA.2.2)
                (bobTail tB.1 tB.2.1 tB.2.2) a b)
      · trans ∑ ab : Bool × Bool, ∑ tt : (Bool × Bool × Bool) × (Bool × Bool × Bool),
            boolSign (xor (xor ab.1 ab.2) (g (x, y))) *
              (treeJointProb (isoBox w)
                  (seq3Tree (prot.tA (s 0) x) (prot.tA (s 1) x) (prot.tA (s 2) x))
                  (seq3Tree (prot.tB (s 0) y) (prot.tB (s 1) y) (prot.tB (s 2) y)) tt.1 tt.2 *
                treeJointProb (isoBox w) (aliceTail tt.1.1 tt.1.2.1 tt.1.2.2)
                  (bobTail tt.2.1 tt.2.2.1 tt.2.2.2) ab.1 ab.2)
        · simp only [Fintype.sum_prod_type]
        · rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
      · refine Finset.sum_congr rfl fun tA _ ↦ Finset.sum_congr rfl fun tB _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hswap]
    simp only [Fintype.sum_prod_type]
    simp_rw [sum_bool_tail_isoBox, treeJointProb_seq3]
    refine Finset.sum_congr rfl fun a₀ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦
      Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun b₀ _ ↦
      Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ by ring
  simp_rw [hs_step]
  let P (s₀ : prot.σ) (a b : Bool) : ℝ := treeJointProb (isoBox w) (prot.tA s₀ x) (prot.tB s₀ y) a b
  let S (a b : Bool) : ℝ := boolSign (xor (xor a b) (g (x, y)))
  have h1sum (s₀ : prot.σ) : ∑ a : Bool, ∑ b : Bool, P s₀ a b = 1 :=
    sum_treeJointProb_eq_one hQ (prot.nonrepA s₀ x) (prot.nonrepB s₀ y)
  have hB_def :
      (∑ s₀ : prot.σ, prot.w s₀ * ∑ a : Bool, ∑ b : Bool, P s₀ a b * S a b) =
        prot.bias (isoBox w) g x y := by
    rw [ShareProto.bias_eq_sum_boolSign]
    refine Finset.sum_congr rfl fun s₀ _ ↦ congrArg (prot.w s₀ * ·) ?_
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  have hW_sum : ∑ s₀ : prot.σ, prot.w s₀ * ∑ a : Bool, ∑ b : Bool, P s₀ a b = 1 := by
    simp_rw [h1sum, mul_one, prot.hw1]
  have hinner_id (s₀ s₁ s₂ : prot.σ) :
      (∑ tA : Bool × Bool × Bool, ∑ tB : Bool × Bool × Bool,
          P s₀ tA.1 tB.1 * P s₁ tA.2.1 tB.2.1 * P s₂ tA.2.2 tB.2.2 *
            boolSign (xor (maj3 (xor tA.1 tB.1) (xor tA.2.1 tB.2.1) (xor tA.2.2 tB.2.2))
              (g (x, y)))) =
        ((∑ a₀ : Bool, ∑ b₀ : Bool, P s₀ a₀ b₀ * S a₀ b₀) *
            (∑ a₁ : Bool, ∑ b₁ : Bool, P s₁ a₁ b₁) *
            (∑ a₂ : Bool, ∑ b₂ : Bool, P s₂ a₂ b₂) +
          (∑ a₀ : Bool, ∑ b₀ : Bool, P s₀ a₀ b₀) *
            (∑ a₁ : Bool, ∑ b₁ : Bool, P s₁ a₁ b₁ * S a₁ b₁) *
            (∑ a₂ : Bool, ∑ b₂ : Bool, P s₂ a₂ b₂) +
          (∑ a₀ : Bool, ∑ b₀ : Bool, P s₀ a₀ b₀) *
            (∑ a₁ : Bool, ∑ b₁ : Bool, P s₁ a₁ b₁) *
            (∑ a₂ : Bool, ∑ b₂ : Bool, P s₂ a₂ b₂ * S a₂ b₂) -
          (∑ a₀ : Bool, ∑ b₀ : Bool, P s₀ a₀ b₀ * S a₀ b₀) *
            (∑ a₁ : Bool, ∑ b₁ : Bool, P s₁ a₁ b₁ * S a₁ b₁) *
            (∑ a₂ : Bool, ∑ b₂ : Bool, P s₂ a₂ b₂ * S a₂ b₂)) / 2 := by
    simp only [boolSign_xor_maj3, Fintype.sum_prod_type, S, Fintype.sum_bool]
    ring
  rw [Fintype.sum_equiv e3 _
    (fun p : prot.σ × prot.σ × prot.σ ↦
      prot.w p.1 * prot.w p.2.1 * prot.w p.2.2 *
        ((2 * w - 1) ^ 2 *
          ∑ tA : Bool × Bool × Bool, ∑ tB : Bool × Bool × Bool,
            P p.1 tA.1 tB.1 * P p.2.1 tA.2.1 tB.2.1 * P p.2.2 tA.2.2 tB.2.2 *
              boolSign (xor (maj3 (xor tA.1 tB.1) (xor tA.2.1 tB.2.1) (xor tA.2.2 tB.2.2))
                (g (x, y)))))
    fun s ↦ by dsimp only [e3]; rw [Fin.prod_univ_three]; rfl]
  simp only [Fintype.sum_prod_type]
  have hprod_factor (A B C : prot.σ → ℝ) :
      (∑ s₀ : prot.σ, ∑ s₁ : prot.σ, ∑ s₂ : prot.σ,
          prot.w s₀ * prot.w s₁ * prot.w s₂ * (A s₀ * B s₁ * C s₂)) =
        (∑ s₀ : prot.σ, prot.w s₀ * A s₀) * (∑ s₁ : prot.σ, prot.w s₁ * B s₁) *
          (∑ s₂ : prot.σ, prot.w s₂ * C s₂) := by
    have hterm (s₀ s₁ s₂ : prot.σ) :
        prot.w s₀ * prot.w s₁ * prot.w s₂ * (A s₀ * B s₁ * C s₂) =
          (prot.w s₀ * A s₀) * (prot.w s₁ * B s₁) * (prot.w s₂ * C s₂) := by ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.sum_mul_sum]
  have houter :
      (∑ s₀ : prot.σ, ∑ s₁ : prot.σ, ∑ s₂ : prot.σ,
          prot.w s₀ * prot.w s₁ * prot.w s₂ *
            ((2 * w - 1) ^ 2 *
              ∑ tA : Bool × Bool × Bool, ∑ tB : Bool × Bool × Bool,
                P s₀ tA.1 tB.1 * P s₁ tA.2.1 tB.2.1 * P s₂ tA.2.2 tB.2.2 *
                  boolSign (xor (maj3 (xor tA.1 tB.1) (xor tA.2.1 tB.2.1) (xor tA.2.2 tB.2.2))
                    (g (x, y))))) =
        (2 * w - 1) ^ 2 *
          (3 * prot.bias (isoBox w) g x y - (prot.bias (isoBox w) g x y) ^ 3) / 2 := by
    simp_rw [hinner_id]
    have hpull (s₀ s₁ s₂ : prot.σ) :
        prot.w s₀ * prot.w s₁ * prot.w s₂ *
            ((2 * w - 1) ^ 2 *
              (((∑ a₀ : Bool, ∑ b₀ : Bool, P s₀ a₀ b₀ * S a₀ b₀) *
                    (∑ a₁ : Bool, ∑ b₁ : Bool, P s₁ a₁ b₁) *
                    (∑ a₂ : Bool, ∑ b₂ : Bool, P s₂ a₂ b₂) +
                  (∑ a₀ : Bool, ∑ b₀ : Bool, P s₀ a₀ b₀) *
                    (∑ a₁ : Bool, ∑ b₁ : Bool, P s₁ a₁ b₁ * S a₁ b₁) *
                    (∑ a₂ : Bool, ∑ b₂ : Bool, P s₂ a₂ b₂) +
                  (∑ a₀ : Bool, ∑ b₀ : Bool, P s₀ a₀ b₀) *
                    (∑ a₁ : Bool, ∑ b₁ : Bool, P s₁ a₁ b₁) *
                    (∑ a₂ : Bool, ∑ b₂ : Bool, P s₂ a₂ b₂ * S a₂ b₂) -
                  (∑ a₀ : Bool, ∑ b₀ : Bool, P s₀ a₀ b₀ * S a₀ b₀) *
                    (∑ a₁ : Bool, ∑ b₁ : Bool, P s₁ a₁ b₁ * S a₁ b₁) *
                    (∑ a₂ : Bool, ∑ b₂ : Bool, P s₂ a₂ b₂ * S a₂ b₂)) / 2)) =
          ((2 * w - 1) ^ 2 / 2) *
            ((prot.w s₀ * prot.w s₁ * prot.w s₂ *
                ((∑ a₀ : Bool, ∑ b₀ : Bool, P s₀ a₀ b₀ * S a₀ b₀) *
                  (∑ a₁ : Bool, ∑ b₁ : Bool, P s₁ a₁ b₁) *
                  (∑ a₂ : Bool, ∑ b₂ : Bool, P s₂ a₂ b₂))) +
              (prot.w s₀ * prot.w s₁ * prot.w s₂ *
                ((∑ a₀ : Bool, ∑ b₀ : Bool, P s₀ a₀ b₀) *
                  (∑ a₁ : Bool, ∑ b₁ : Bool, P s₁ a₁ b₁ * S a₁ b₁) *
                  (∑ a₂ : Bool, ∑ b₂ : Bool, P s₂ a₂ b₂))) +
              (prot.w s₀ * prot.w s₁ * prot.w s₂ *
                ((∑ a₀ : Bool, ∑ b₀ : Bool, P s₀ a₀ b₀) *
                  (∑ a₁ : Bool, ∑ b₁ : Bool, P s₁ a₁ b₁) *
                  (∑ a₂ : Bool, ∑ b₂ : Bool, P s₂ a₂ b₂ * S a₂ b₂))) -
              (prot.w s₀ * prot.w s₁ * prot.w s₂ *
                ((∑ a₀ : Bool, ∑ b₀ : Bool, P s₀ a₀ b₀ * S a₀ b₀) *
                  (∑ a₁ : Bool, ∑ b₁ : Bool, P s₁ a₁ b₁ * S a₁ b₁) *
                  (∑ a₂ : Bool, ∑ b₂ : Bool, P s₂ a₂ b₂ * S a₂ b₂)))) := by ring
    simp_rw [hpull, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hprod_factor, hprod_factor, hprod_factor, hprod_factor, hB_def, hW_sum]
    ring
  simp only [Fintype.sum_prod_type] at houter
  simpa only [ampMap] using houter

private def iterMaj {X Y : Type*} : ℕ → ShareProto X Y → ShareProto X Y
  | 0, prot => prot
  | r + 1, prot => majStepProto (iterMaj r prot)

private lemma bias_iterMaj_isoBox {X Y : Type*} (prot : ShareProto X Y)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (g : X × Y → Bool) (x : X) (y : Y) (r : ℕ) :
    (iterMaj r prot).bias (isoBox w) g x y =
      (ampMap (2 * w - 1))^[r] (prot.bias (isoBox w) g x y) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [iterMaj, Function.iterate_succ_apply']
      rw [bias_majStepProto_isoBox (iterMaj r prot) hw0 hw1 g x y, ih]

private def xorPairs {X Y : Type*} : List ((X → Bool) × (Y → Bool)) → X × Y → Bool
  | [], _ => false
  | p :: ps, (x, y) => xor (p.1 x && p.2 y) (xorPairs ps (x, y))

private def treeProto {X Y : Type*} (R : ℕ) :
    List ((X → Bool) × (Y → Bool)) → ShareProto X Y
  | [] => andProto (fun _ ↦ false) (fun _ ↦ false)
  | [p] => andProto p.1 p.2
  | p :: q :: ps => iterMaj R (xorProto (andProto p.1 p.2) (treeProto R (q :: ps)))

private lemma bias_treeProto_isoBox {X Y : Type*} (R : ℕ)
    {w θ : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hθ0 : 0 ≤ θ) (hθ_le : θ ≤ 2 * w - 1)
    (hε1 : 2 * w - 1 ≤ 1) (hR : θ ≤ (ampMap (2 * w - 1))^[R] (θ ^ 2))
    (L : List ((X → Bool) × (Y → Bool))) (hL : L ≠ []) (x : X) (y : Y) :
    θ ≤ (treeProto R L).bias (isoBox w) (xorPairs L) x y ∧
      (treeProto R L).bias (isoBox w) (xorPairs L) x y ≤ 1 := by
  have hε0 : 0 ≤ 2 * w - 1 := hθ0.trans hθ_le
  induction L with
  | nil => exact (hL rfl).elim
  | cons p ps ih =>
      cases ps with
      | nil =>
          have hxor : xorPairs [p] = fun xy ↦ p.1 xy.1 && p.2 xy.2 := by
            ext ⟨a, b⟩; simp [xorPairs]
          rw [treeProto.eq_2, hxor, bias_andProto_isoBox]
          exact ⟨hθ_le, hε1⟩
      | cons q qs =>
          rcases ih (List.cons_ne_nil q qs) with ⟨hb_lo, hb_hi⟩
          rw [treeProto.eq_3]
          have hsplit : xorPairs (p :: q :: qs) =
              fun xy ↦ xor (p.1 xy.1 && p.2 xy.2) (xorPairs (q :: qs) xy) := by
            ext ⟨a, b⟩; rfl
          rw [hsplit, bias_iterMaj_isoBox _ hw0 hw1 _ x y R,
            bias_xorProto (andProto p.1 p.2) (treeProto R (q :: qs)) (isoBox w)
              (fun xy ↦ p.1 xy.1 && p.2 xy.2) (xorPairs (q :: qs)) x y,
            bias_andProto_isoBox]
          have hprod_lo : θ ^ 2 ≤ (2 * w - 1) *
              (treeProto R (q :: qs)).bias (isoBox w) (xorPairs (q :: qs)) x y := by
            rw [sq]
            exact mul_le_mul hθ_le hb_lo hθ0 hε0
          have hprod_hi : (2 * w - 1) *
              (treeProto R (q :: qs)).bias (isoBox w) (xorPairs (q :: qs)) x y ≤ 1 := by
            nlinarith [hε0, hθ0.trans hb_lo]
          rcases ampMap_iterate_mono hε0 hε1 (sq_nonneg θ) hprod_lo hprod_hi R with
            ⟨_, hmono, htop⟩
          exact ⟨hR.trans hmono, htop⟩

private def ShareProto.toBoxOneBitProtocol {X Y : Type*} (prot : ShareProto X Y) :
    BoxOneBitProtocol X Y where
  σ := prot.σ
  ι := prot.ι
  w := prot.w
  hw0 := prot.hw0
  hw1 := prot.hw1
  tA s x := (prot.tA s x).mapOut fun a m ↦ xor a m
  tB := prot.tB
  nonrepA s x := by rw [BoxQueryTree.nonRepeating_mapOut]; exact prot.nonrepA s x
  nonrepB := prot.nonrepB

private lemma ShareProto.toBoxOneBitProtocol_prob {X Y : Type*} (prot : ShareProto X Y)
    (Q : BinaryBox) (x : X) (y : Y) (z : Bool) :
    prot.toBoxOneBitProtocol.prob Q x y z = prot.xorProb Q x y z := by
  rw [BoxOneBitProtocol.prob_def, ShareProto.xorProb]
  change (∑ s : prot.σ, prot.w s * ∑ dec : Bool → Bool, ∑ m : Bool,
      if dec m = z then
        treeJointProb Q ((prot.tA s x).mapOut fun a m ↦ xor a m) (prot.tB s y) dec m
      else 0) = _
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (prot.w s * ·) ?_
  have h1 :
      (∑ dec : Bool → Bool, ∑ m : Bool,
          if dec m = z then
            treeJointProb Q ((prot.tA s x).mapOut fun a m ↦ xor a m) (prot.tB s y) dec m
          else 0) =
        ∑ dec : Bool → Bool, ∑ m : Bool,
          (if dec m = z then (1 : ℝ) else 0) *
            treeJointProb Q ((prot.tA s x).mapOut fun a m ↦ xor a m) (prot.tB s y) dec m := by
    refine Finset.sum_congr rfl fun dec _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp
  have h2 :
      (∑ a : Bool, ∑ b : Bool,
          if xor a b = z then treeJointProb Q (prot.tA s x) (prot.tB s y) a b else 0) =
        ∑ a : Bool, ∑ b : Bool,
          (if xor a b = z then (1 : ℝ) else 0) *
            treeJointProb Q (prot.tA s x) (prot.tB s y) a b := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  rw [h1, h2, sum_treeJointProb_mapOut_left Q (prot.tA s x) (prot.tB s y)
    (fun a m ↦ xor a m) (fun dec m ↦ if dec m = z then (1 : ℝ) else 0)]

private lemma xorPairs_eq_false_of_notMem {n m : ℕ} (f : Hypercube n × Hypercube m → Bool)
    (L : List (Hypercube m)) (x : Hypercube n) {y : Hypercube m} (hnot : y ∉ L) :
    xorPairs (L.map fun y₀ ↦ (fun x' ↦ f (x', y₀), fun y' ↦ decide (y' = y₀))) (x, y) = false := by
  induction L with
  | nil => rfl
  | cons y₀ ys ih =>
      have hne : y ≠ y₀ := fun heq ↦ hnot (heq ▸ List.mem_cons_self)
      have hsub : y ∉ ys := fun hm ↦ hnot (List.mem_cons_of_mem _ hm)
      simp only [List.map_cons, xorPairs]
      simp [hne, ih hsub]

private lemma xorPairs_mem_eq {n m : ℕ} (f : Hypercube n × Hypercube m → Bool)
    (L : List (Hypercube m)) (hnd : L.Nodup) (x : Hypercube n) (y : Hypercube m)
    (hmem : y ∈ L) :
    xorPairs (L.map fun y₀ ↦ (fun x' ↦ f (x', y₀), fun y' ↦ decide (y' = y₀))) (x, y) =
      f (x, y) := by
  induction L with
  | nil => simp at hmem
  | cons y₀ ys ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, xorPairs]
      rcases List.mem_cons.mp hmem with rfl | hys
      · simp [xorPairs_eq_false_of_notMem f ys x hnd.1]
      · have hne : y ≠ y₀ := fun heq ↦ hnd.1 (heq ▸ hys)
        simp [hne, ih hnd.2 hys]

end BiasProtocols

section MainTheorem

/-- **Brassard--Buhrman--Linden--Méthot--Tapp--Unger (2006) collapse threshold**: any binary
no-signaling nonlocal box `P` whose CHSH winning probability satisfies
`(3 + Real.sqrt 6) / 6 < chshWinProb P` collapses communication complexity (`CollapsesCC P`). -/
theorem collapsesCC_of_chshWinProb_gt {P : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool)
    (hgt : (3 + Real.sqrt 6) / 6 < chshWinProb P) :
    CollapsesCC P := by
  refine collapsesCC_of_simulates (simulates_isoBox_chshWinProb hP) ?_
  set w : ℝ := chshWinProb P
  have hw1 : w ≤ 1 := chshWinProb_le_one hP
  have hsqrt6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hw0 : 0 ≤ w := by linarith
  have hns : isoBox w ∈ NoSignalingSet Bool Bool Bool Bool := isoBox_mem_noSignalingSet hw0 hw1
  let ε : ℝ := 2 * w - 1
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hε1 : ε ≤ 1 := by dsimp [ε]; linarith
  have hε_gt : Real.sqrt 6 / 3 < ε := by dsimp [ε]; linarith
  have hεsq : 2 / 3 < ε ^ 2 := by
    have hsq : (Real.sqrt 6 / 3) ^ 2 = (2 / 3 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [sq_nonneg (ε - Real.sqrt 6 / 3)]
  rcases exists_iterate_ampMap_ge_half_fixed hε0 hε1 hεsq with
    ⟨θ, R, hθ0, hθ_le_ε, _, hR⟩
  rw [collapsesCC_iff]
  refine ⟨(1 + θ) / 2, by linarith, fun n m f ↦ ?_⟩
  let L : List (Hypercube m) := (Finset.univ : Finset (Hypercube m)).toList
  have hL_nd : L.Nodup := Finset.nodup_toList _
  have hL_mem (y : Hypercube m) : y ∈ L := Finset.mem_toList.mpr (Finset.mem_univ y)
  let pairs : List ((Hypercube n → Bool) × (Hypercube m → Bool)) :=
    L.map fun y₀ ↦ (fun x ↦ f (x, y₀), fun y ↦ decide (y = y₀))
  have hL_ne : L ≠ [] := List.ne_nil_of_mem (hL_mem (fun _ ↦ false))
  have hpairs_ne : pairs ≠ [] := by simp [pairs, hL_ne]
  let prot := treeProto R pairs
  refine ⟨prot.toBoxOneBitProtocol, fun x y ↦ ?_⟩
  have hf_eq : xorPairs pairs = f := by
    ext ⟨x', y'⟩
    exact xorPairs_mem_eq f L hL_nd x' y' (hL_mem y')
  have hbias := (bias_treeProto_isoBox R hw0 hw1 hθ0.le hθ_le_ε hε1 hR pairs hpairs_ne x y).1
  rw [hf_eq] at hbias
  rw [prot.toBoxOneBitProtocol_prob (isoBox w) x y (f (x, y)), prot.xorProb_eq_of_bias hns f x y]
  linarith

end MainTheorem

end CommunicationComplexity

end
