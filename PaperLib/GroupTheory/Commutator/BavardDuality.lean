module

public import PaperLib.GroupTheory.BoundedCohomology.Quasimorphism
public import PaperLib.GroupTheory.Commutator.CommutatorLength
public import Mathlib.GroupTheory.FreeGroup.Basic

import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.Quasimorphism
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Group
import Mathlib.Tactic.Module

/-!
# Bavard's Duality Theorem and Free-Group Commutator Positivity

Bavard's Hahn-Banach duality theorem for arbitrary groups `G` and `g ∈ _root_.commutator G`:
extremal attainment when `0 < Group.stableCommutatorLength g`, variational supremum formula, and
vanishing criterion, together with exact formulas `scl([a, b]) = 1 / 2`,
`cl([a, b] ^ n) = n / 2 + 1`, `cl([a, b] ^ 2) = 2`, and `cw(FreeGroup (Fin 2)) = ⊤`. All results
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.Group.exists_homogeneousQuasimorphism_eq_stableCommutatorLength`,
  `PaperLib.Group.stableCommutatorLength_eq_sSup`,
  `PaperLib.Group.stableCommutatorLength_eq_zero_iff`: Bavard's duality theorem, extremal
  attainment, and vanishing criterion.
- `PaperLib.FreeGroup.stableCommutatorLength_commutator_gen`,
  `PaperLib.FreeGroup.commutatorLength_commutator_gen_pow`,
  `PaperLib.FreeGroup.commutatorLength_commutator_gen_sq`,
  `PaperLib.FreeGroup.commutatorWidth_fin_two`,
  `PaperLib.Group.exists_not_isCommutatorProduct_one`: exact free-group commutator length,
  stable commutator length, infinite commutator width, and nontrivial non-commutator witness.

## References

- C. Bavard, *Longueur stable des commutateurs*, Enseign. Math. (2) **37** (1991), 109–150.
- M. Culler, *Using surfaces to solve equations in free groups*, Topology **20** (1981), no. 2,
  133–145, `doi:10.1016/0040-9383(81)90033-1`.
- D. Calegari, *Stable commutator length is rational in free groups*, J. Amer. Math. Soc. **22**
  (2009), 941–961, `doi:10.1090/s0894-0347-09-00634-1`.
- D. Calegari and K. Fujiwara, *Stable commutator length in word-hyperbolic groups*,
  Groups Geom. Dyn. **4** (2010), 59–90, `doi:10.4171/ggd/75`.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer (1999),
  `doi:10.1007/978-3-662-12494-9`.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Springer (1996),
  `doi:10.1007/978-1-4419-8594-1`.
-/

public section

open scoped commutatorElement

namespace PaperLib.Group

/-! ### Bar-filling sublinearity, rational density, and Bavard's Hahn-Banach duality -/

section BavardDuality

open _root_.Group
open Set

private lemma rational_affine_approx
    {K M : ℕ} (A : Fin M → Fin K → ℚ) (b : Fin M → ℚ) (α : Fin K → ℝ)
    (hα : ∀ j : Fin M, ∑ i : Fin K, α i * (A j i : ℝ) = (b j : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Fin K → ℚ,
      (∀ j : Fin M, ∑ i : Fin K, q i * A j i = b j) ∧
      ∀ i : Fin K, |(q i : ℝ) - α i| < ε := by
  classical
  let T : (Fin K → ℚ) →ₗ[ℚ] (Fin M → ℚ) :=
    { toFun := fun x j ↦ ∑ i : Fin K, x i * A j i
      map_add' := fun x y ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hTi : ∀ i, T (Pi.single i 1) = ∑ j, A j i • Pi.single j (1 : ℚ) := fun i ↦ by
    ext j'; simp [T, Pi.single_apply]
  have hb : b ∈ LinearMap.range T := by
    by_contra hb_not
    obtain ⟨ℓ, hℓb, hℓker⟩ := Submodule.exists_le_ker_of_notMem hb_not
    have h0 : ∑ j : Fin M, (ℓ (Pi.single j 1) : ℝ) * (b j : ℝ) = 0 := by
      simp_rw [← hα, Finset.mul_sum, mul_left_comm _ (α _)]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hs : ∑ j, (ℓ (Pi.single j 1) : ℝ) * (A j i : ℝ) = ((ℓ (T (Pi.single i 1)) : ℚ) : ℝ) := by
        rw [hTi i, map_sum]; push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]; push_cast; ring
      rw [← Finset.mul_sum, hs,
        show ℓ (T (Pi.single i 1)) = 0 from hℓker ⟨Pi.single i 1, rfl⟩, Rat.cast_zero, mul_zero]
    have hb_sum : b = ∑ j, b j • Pi.single j (1 : ℚ) := by ext j'; simp [Pi.single_apply]
    have hℓb_eq : (ℓ b : ℝ) = ∑ j, (ℓ (Pi.single j 1) : ℝ) * (b j : ℝ) := by
      rw [show ℓ b = ∑ j, ℓ (b j • Pi.single j 1) by conv_lhs => rw [hb_sum, map_sum]]
      push_cast; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]; push_cast; ring
    exact hℓb (by exact_mod_cast hℓb_eq.trans h0)
  obtain ⟨q₀, hq₀⟩ := hb
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.ker T)
  let T_Q : ↥Q →ₗ[ℚ] (Fin M → ℚ) := T.comp Q.subtype
  have hT_Q_ker : LinearMap.ker T_Q = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, hxQ⟩ hxker
    have hx0 : x ∈ LinearMap.ker T ⊓ Q := ⟨hxker, hxQ⟩
    rw [hQ.inf_eq_bot, Submodule.mem_bot] at hx0
    exact Subtype.ext hx0
  obtain ⟨L_inv, hL_inv⟩ := T_Q.exists_leftInverse_of_injective hT_Q_ker
  let R : (Fin M → ℚ) →ₗ[ℚ] (Fin K → ℚ) := Q.subtype.comp L_inv
  have h_id_sub_RT : ∀ x : Fin K → ℚ, x - R (T x) ∈ LinearMap.ker T := fun x ↦ by
    have hx_top : x ∈ LinearMap.ker T ⊔ Q := by rw [hQ.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx_top with ⟨xK, hxK, xQ, hxQ, rfl⟩
    have hTx : T (xK + xQ) = T_Q ⟨xQ, hxQ⟩ := by
      rw [map_add, LinearMap.mem_ker.mp hxK, zero_add]; rfl
    have hRTx : R (T (xK + xQ)) = xQ := by
      rw [hTx]; exact congrArg Subtype.val (LinearMap.congr_fun hL_inv ⟨xQ, hxQ⟩)
    rw [hRTx, add_sub_cancel_right]; exact hxK
  let w : Fin K → (Fin K → ℚ) := fun k ↦ Pi.single k 1 - R (T (Pi.single k 1))
  have hw_ker : ∀ k : Fin K, w k ∈ LinearMap.ker T := fun k ↦ h_id_sub_RT (Pi.single k 1)
  let δ : Fin K → ℝ := fun k ↦ α k - (q₀ k : ℝ)
  have hδ_T : ∀ j : Fin M, ∑ k : Fin K, δ k * (A j k : ℝ) = 0 := fun j ↦ by
    have hq₀_j : ∑ k : Fin K, (q₀ k : ℝ) * (A j k : ℝ) = (b j : ℝ) := by
      exact_mod_cast congr_fun hq₀ j
    simp only [δ, sub_mul, Finset.sum_sub_distrib, hα j, hq₀_j, sub_self]
  have hδ_eq : ∀ i : Fin K, δ i = ∑ k : Fin K, δ k * ((w k i : ℚ) : ℝ) := fun i ↦ by
    have hRT0 : ∑ k, δ k * ((R (T (Pi.single k 1)) i : ℚ) : ℝ) = 0 := by
      have ht : ∀ k, ((R (T (Pi.single k 1)) i : ℚ) : ℝ) =
          ∑ j, (A j k : ℝ) * ((R (Pi.single j 1) i : ℚ) : ℝ) := fun k ↦ by
        have hRTk : R (T (Pi.single k 1)) i = ∑ j, A j k * R (Pi.single j 1) i := by
          rw [hTi k, map_sum, Finset.sum_apply]; simp [Pi.smul_apply, smul_eq_mul]
        rw [hRTk]; push_cast; rfl
      simp_rw [ht, Finset.mul_sum, show ∀ (k : Fin K) (j : Fin M),
        δ k * ((A j k : ℝ) * (R (Pi.single j 1) i : ℝ)) =
          (R (Pi.single j 1) i : ℝ) * (δ k * (A j k : ℝ)) from fun _ _ ↦ by ring]
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hδ_T, mul_zero, Finset.sum_const_zero]
    have hid : ∑ k, δ k * (((Pi.single k (1 : ℚ) : Fin K → ℚ) i : ℚ) : ℝ) = δ i := by
      have : ∀ k, δ k * (((Pi.single k (1 : ℚ) : Fin K → ℚ) i : ℚ) : ℝ) =
          if i = k then δ k else 0 := fun k ↦ by by_cases hik : i = k <;> simp [hik]
      simp [this]
    simp only [w, Pi.sub_apply, Rat.cast_sub, mul_sub, Finset.sum_sub_distrib, hid, hRT0, sub_zero]
  let B : ℝ := 1 + ∑ k : Fin K, ∑ i : Fin K, |(w k i : ℝ)|
  have hB_pos : 0 < B := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  choose r hr using fun k : Fin K ↦
    let ⟨r, hr₁, hr₂⟩ := exists_rat_btwn
      (show δ k - ε / B < δ k + ε / B by linarith [div_pos hε hB_pos])
    (⟨r, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩ : ∃ r : ℚ, |(r : ℝ) - δ k| < ε / B)
  let q : Fin K → ℚ := q₀ + ∑ k : Fin K, r k • w k
  refine ⟨q, fun j ↦ congr_fun (by
      simp only [q, map_add, hq₀, map_sum, LinearMap.map_smul]
      rw [Finset.sum_eq_zero fun k _ ↦ by rw [LinearMap.mem_ker.mp (hw_ker k), smul_zero],
        add_zero] : T q = b) j, fun i ↦ ?_⟩
  rw [show (q i : ℝ) - α i = ∑ k, ((r k : ℝ) - δ k) * (w k i : ℝ) by
    rw [show q i = q₀ i + ∑ k, r k * w k i by
      simp [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
    push_cast; rw [show α i = (q₀ i : ℝ) + δ i by simp [δ], add_sub_add_left_eq_sub, hδ_eq i,
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_; simp_rw [abs_mul]
  refine (Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (hr k).le (abs_nonneg _)).trans_lt ?_
  rw [← Finset.mul_sum]
  have hle : ∑ k, |(w k i : ℝ)| ≤ ∑ k, ∑ i', |(w k i' : ℝ)| := Finset.sum_le_sum fun k _ ↦
    Finset.single_le_sum (fun i' _ ↦ abs_nonneg (w k i' : ℝ)) (Finset.mem_univ i)
  exact (mul_lt_mul_of_pos_left (by dsimp only [B]; linarith) (div_pos hε hB_pos)).trans_eq
    (div_mul_cancel₀ ε hB_pos.ne')

private lemma exists_common_denom {K : ℕ} (q : Fin K → ℚ) :
    ∃ (N : ℕ) (num : Fin K → ℤ), 1 ≤ N ∧ ∀ i : Fin K, q i = (num i : ℚ) / (N : ℚ) := by
  let N : ℕ := ∏ i : Fin K, (q i).den
  refine ⟨N, fun i ↦ (q i).num * ((∏ j ∈ Finset.univ.erase i, (q j).den : ℕ) : ℤ),
    Finset.prod_pos fun i _ ↦ (q i).pos, fun i ↦ ?_⟩
  have hprod : N = (q i).den * ∏ j ∈ Finset.univ.erase i, (q j).den :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ (q j).den) (Finset.mem_univ i)).symm
  have hrest0 : ((∏ j ∈ Finset.univ.erase i, (q j).den : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (q j).pos).ne'
  rw [hprod, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
    mul_div_mul_right _ _ hrest0, Rat.num_div_den]

private noncomputable def wordWeight {α : Type*} : List (α × Bool) → (α →₀ ℤ)
  | [] => 0
  | (x, true) :: tl => Finsupp.single x 1 + wordWeight tl
  | (x, false) :: tl => -Finsupp.single x 1 + wordWeight tl

private lemma wordWeight_append {α : Type*} (L₁ L₂ : List (α × Bool)) :
    wordWeight (L₁ ++ L₂) = wordWeight L₁ + wordWeight L₂ := by
  induction L₁ with
  | nil => simp [wordWeight]
  | cons p tl ih => rcases p with ⟨x, b⟩; cases b <;> simp [wordWeight, ih, add_assoc]

private lemma wordWeight_replicate {α : Type*} (r : ℕ) (x : α) (b : Bool) :
    wordWeight (List.replicate r (x, b)) =
      (r : ℤ) • (cond b (Finsupp.single x (1 : ℤ)) (-Finsupp.single x 1)) := by
  induction r with
  | zero => simp [wordWeight]
  | succ r ih =>
    rw [List.replicate_succ]
    cases b <;> simp only [wordWeight, Bool.cond_true, Bool.cond_false, ih] <;> (push_cast; module)

private lemma wordWeight_apply {α : Type*} [DecidableEq α] (L : List (α × Bool)) (y : α) :
    wordWeight L y = (L.count (y, true) : ℤ) - (L.count (y, false) : ℤ) := by
  induction L with
  | nil => simp [wordWeight]
  | cons p tl ih =>
    rcases p with ⟨x, b⟩; cases b <;> by_cases hxy : x = y
    · subst hxy; simp [wordWeight, ih]; ring
    · simp [wordWeight, ih, Finsupp.single_eq_of_ne (Ne.symm hxy), hxy]
    · subst hxy; simp [wordWeight, ih]; ring
    · simp [wordWeight, ih, Finsupp.single_eq_of_ne (Ne.symm hxy), hxy]

private def signedCopies {α : Type*} (c : ℤ) (a : α) : List (α × Bool) :=
  List.replicate c.natAbs (a, decide (0 ≤ c))

private lemma sum_signedCopies {α M : Type*} [AddCommGroup M] (c : ℤ) (a : α) (f : α → M) :
    ((signedCopies c a).map fun p ↦ cond p.2 (f p.1) (-f p.1)).sum = c • f a := by
  cases c with
  | ofNat r => simp [signedCopies]
  | negSucc r =>
    have hneg : ¬(0 ≤ Int.negSucc r) := by omega
    simp only [signedCopies, Int.natAbs_negSucc, hneg, decide_false, List.map_replicate,
      Bool.cond_false, List.sum_replicate]
    rw [show Int.negSucc r = -((r + 1 : ℕ) : ℤ) from rfl, neg_zsmul, natCast_zsmul, smul_neg]

private lemma list_sum_eq_fin_sum {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Fin.sum_univ_succ]; rfl

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (α →₀ M)) (y : α) :
    (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma cast_single_QR {α : Type*} (x y : α) :
    ((Finsupp.single x (1 : ℚ) y : ℚ) : ℝ) = Finsupp.single x (1 : ℝ) y := by
  classical by_cases h : x = y; · subst h; simp
  simp [Finsupp.single_eq_of_ne (Ne.symm h)]

private lemma cast_single_ZQ {α : Type*} (x y : α) :
    ((Finsupp.single x (1 : ℤ) y : ℤ) : ℚ) = Finsupp.single x (1 : ℚ) y := by
  classical by_cases h : x = y; · subst h; simp
  simp [Finsupp.single_eq_of_ne (Ne.symm h)]

private lemma expand_signed_finsupp_sum {α β : Type*} {n : ℕ}
    (c_fn : Fin n → ℤ) (a_fn : Fin n → β) (gen_fn : β → (α →₀ ℤ)) :
    ((((List.finRange n).map fun i ↦ signedCopies (c_fn i) (a_fn i)).flatten).map
      fun p ↦ cond p.2 (gen_fn p.1) (-gen_fn p.1)).sum =
    ∑ i : Fin n, c_fn i • gen_fn (a_fn i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
      sum_signedCopies, List.map_map, Fin.sum_univ_succ]
    exact congrArg _ (ih (fun i ↦ c_fn i.succ) (fun i ↦ a_fn i.succ))

private lemma expand_signed_length {β : Type*} {n : ℕ}
    (c_fn : Fin n → ℤ) (a_fn : Fin n → β) :
    (((List.finRange n).map fun i ↦ signedCopies (c_fn i) (a_fn i)).flatten).length =
    ∑ i : Fin n, (c_fn i).natAbs := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.flatten_cons, List.length_append, signedCopies,
      List.length_replicate, List.map_map, Fin.sum_univ_succ]
    exact congrArg _ (ih (fun i ↦ c_fn i.succ) (fun i ↦ a_fn i.succ))

private lemma scale_gen_sum {α β : Type*} (gen : α → (β →₀ ℝ)) (c : ℝ) (L : List (ℝ × α)) :
    ((L.map fun t ↦ (c * t.1, t.2)).map fun t ↦ t.1 • gen t.2).sum =
      c • (L.map fun t ↦ t.1 • gen t.2).sum := by
  induction L with
  | nil => simp
  | cons t tl ih => simp only [List.map_cons, List.sum_cons, mul_smul, smul_add, ih]

private lemma scale_abs_sum {α : Type*} {c : ℝ} (hc : 0 < c) (L : List (ℝ × α)) :
    ((L.map fun t : ℝ × α ↦ (c * t.1, t.2)).map fun t ↦ |t.1|).sum =
      c * (L.map fun t ↦ |t.1|).sum := by
  induction L with
  | nil => simp
  | cons t tl ih => simp only [List.map_cons, List.sum_cons, abs_mul, abs_of_pos hc, mul_add, ih]

variable {G : Type*} [Group G]

private def evalLetter (p : G × Bool) : G := cond p.2 p.1 p.1⁻¹

private def wordProd (L : List (G × Bool)) : G := (L.map evalLetter).prod

private lemma wordProd_append (L₁ L₂ : List (G × Bool)) :
    wordProd (L₁ ++ L₂) = wordProd L₁ * wordProd L₂ := by simp [wordProd]

private lemma isCommutatorProduct_of_wordWeight_eq_zero (L : List (G × Bool))
    (hw : wordWeight L = 0) : IsCommutatorProduct (L.length / 2) (wordProd L) := by
  classical
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    rcases L with _ | ⟨p, tl⟩
    · subst hn
      simpa using isCommutatorProduct_zero_iff.mpr (rfl : wordProd ([] : List (G × Bool)) = 1)
    · have hmem : (p.1, !p.2) ∈ tl := by
        have happ := DFunLike.congr_fun hw p.1
        simp only [Finsupp.coe_zero, Pi.zero_apply, wordWeight_apply] at happ
        rcases p with ⟨x, b⟩; cases b <;>
          (simp only [List.count_cons_self, Bool.not_false, Bool.not_true] at happ ⊢
           exact List.count_pos_iff.mp (by simp at happ; omega))
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hmem
      have hwAB : wordWeight (A ++ B) = 0 := by
        rw [wordWeight_append]; ext y
        have hy := DFunLike.congr_fun hw y
        rcases p with ⟨x, b⟩
        cases b <;>
        · simp only [Bool.not_false, Bool.not_true, wordWeight, wordWeight_append,
            Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_zero, Pi.add_apply,
            Pi.neg_apply, Pi.zero_apply] at hy ⊢
          linarith
      have hk := ih (A ++ B).length (by rw [← hn]; simp) (A ++ B) hwAB rfl
      have hprod : wordProd (p :: (A ++ (p.1, !p.2) :: B)) =
          ⁅evalLetter p, wordProd A⁆ * wordProd (A ++ B) := by
        have hinv : evalLetter (p.1, !p.2) = (evalLetter p)⁻¹ := by
          rcases p with ⟨x, b⟩; cases b <;> simp [evalLetter]
        simp only [wordProd, List.map_cons, List.prod_cons, List.map_append, List.prod_append, hinv]
        rw [commutatorElement_def]; group
      rw [hprod, show n / 2 = 1 + (A ++ B).length / 2 by rw [← hn]; simp; omega]
      exact (isCommutatorProduct_one_iff_mem_commutatorSet.mpr ⟨_, _, rfl⟩).mul hk

private noncomputable def barGenZ (pq : G × G) : G →₀ ℤ :=
  Finsupp.single pq.1 1 + Finsupp.single pq.2 1 - Finsupp.single (pq.1 * pq.2) 1

private noncomputable def homRelZ : (G × G) ⊕ (G × ℤ) → (G →₀ ℤ)
  | Sum.inl yx => Finsupp.single (yx.1 * yx.2 * yx.1⁻¹) 1 - Finsupp.single yx.2 1
  | Sum.inr xk => Finsupp.single (xk.1 ^ xk.2) 1 - xk.2 • Finsupp.single xk.1 1

private def barWordM (m : ℕ) (pq : G × G) (pos : Bool) : List (G × Bool) :=
  if pos then [(pq.1 ^ m, true), (pq.2 ^ m, true), ((pq.1 * pq.2) ^ m, false)]
  else [((pq.1 * pq.2) ^ m, true), (pq.2 ^ m, false), (pq.1 ^ m, false)]

private def homRelWordM (m : ℕ) (r : (G × G) ⊕ (G × ℤ)) (pos : Bool) : List (G × Bool) :=
  match r with
  | Sum.inl yx =>
    if pos then [((yx.1 * yx.2 * yx.1⁻¹) ^ m, true), (yx.2 ^ m, false)]
    else [(yx.2 ^ m, true), ((yx.1 * yx.2 * yx.1⁻¹) ^ m, false)]
  | Sum.inr (x, k) =>
    let w := x ^ m
    if pos then
      (w ^ k, true) :: match k with
        | Int.ofNat r => List.replicate r (w, false)
        | Int.negSucc r => List.replicate (r + 1) (w, true)
    else
      (w ^ k, false) :: match k with
        | Int.ofNat r => List.replicate r (w, true)
        | Int.negSucc r => List.replicate (r + 1) (w, false)

private def homRelBaseLen : (G × G) ⊕ (G × ℤ) → ℕ
  | Sum.inl _ => 2
  | Sum.inr xk => 1 + xk.2.natAbs

private lemma barWordM_list_props (m : ℕ) (bars : List ((G × G) × Bool)) :
    (bars.map fun p ↦ barWordM m p.1 p.2).flatten.length = 3 * bars.length ∧
    wordWeight (bars.map fun p ↦ barWordM m p.1 p.2).flatten =
      ((bars.map fun p ↦ (Finsupp.mapDomain.addMonoidHom (fun w : G ↦ w ^ m))
        (cond p.2 (barGenZ p.1) (-barGenZ p.1)))).sum ∧
    IsCommutatorProduct (bars.length * (m / 2))
      (wordProd (bars.map fun p ↦ barWordM m p.1 p.2).flatten)⁻¹ := by
  induction bars with
  | nil => simp [wordWeight, wordProd]
  | cons p tl ih =>
    rcases p with ⟨⟨x, y⟩, pos⟩; rcases ih with ⟨hlen, hw, hp⟩
    have hb : (barWordM m (x, y) pos).length = 3 := by cases pos <;> rfl
    refine ⟨by simp only [List.map_cons, List.flatten_cons, List.length_append, hb, hlen,
        List.length_cons]; omega, ?_, ?_⟩
    · simp only [List.map_cons, List.flatten_cons, wordWeight_append, hw, List.sum_cons]
      congr 1; cases pos <;> simp only [barWordM, barGenZ, ↓reduceIte, Bool.false_eq_true,
        wordWeight, Bool.cond_true, Bool.cond_false, map_sub, map_add, map_neg,
        Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single] <;> module
    · rw [List.map_cons, List.flatten_cons, wordProd_append, mul_inv_rev, List.length_cons,
        Nat.succ_mul]
      refine hp.mul ?_; cases pos <;>
        simp only [barWordM, Bool.false_eq_true, ↓reduceIte, wordProd, List.map, evalLetter,
          Bool.cond_true, Bool.cond_false, List.prod_cons, List.prod_nil, mul_one]
      · exact (show (((x * y) ^ m * (x ^ m * y ^ m)⁻¹)⁻¹ : G) =
          ((x * y) ^ m * ((y ^ m)⁻¹ * (x ^ m)⁻¹))⁻¹ by group) ▸
            (isCommutatorProduct_mul_pow_mul_inv x y m).inv
      · exact (show (x * y) ^ m * (x ^ m * y ^ m)⁻¹ =
          (x ^ m * (y ^ m * ((x * y) ^ m)⁻¹))⁻¹ by group) ▸
            isCommutatorProduct_mul_pow_mul_inv x y m

private lemma homRelWordM_list_props (m : ℕ) (rels : List (((G × G) ⊕ (G × ℤ)) × Bool)) :
    (rels.map fun p ↦ homRelWordM m p.1 p.2).flatten.length =
      (rels.map fun p ↦ homRelBaseLen p.1).sum ∧
    wordWeight (rels.map fun p ↦ homRelWordM m p.1 p.2).flatten =
      ((rels.map fun p ↦ (Finsupp.mapDomain.addMonoidHom (fun w : G ↦ w ^ m))
        (cond p.2 (homRelZ p.1) (-homRelZ p.1)))).sum ∧
    IsCommutatorProduct rels.length
      (wordProd (rels.map fun p ↦ homRelWordM m p.1 p.2).flatten)⁻¹ := by
  induction rels with
  | nil => simp [wordWeight, wordProd]
  | cons p tl ih =>
    rcases p with ⟨r, pos⟩; rcases ih with ⟨hlen, hw, hp⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, List.flatten_cons, List.length_append, hlen, List.sum_cons]
      congr 1; rcases r with ⟨y, x⟩ | ⟨x, k⟩
      · cases pos <;> rfl
      · cases pos <;> cases k <;> simp [homRelWordM, homRelBaseLen] <;> omega
    · simp only [List.map_cons, List.flatten_cons, wordWeight_append, hw, List.sum_cons]
      congr 1; rcases r with ⟨y, x⟩ | ⟨x, k⟩
      · cases pos <;>
          simp only [homRelWordM, homRelZ, ↓reduceIte, Bool.false_eq_true, wordWeight,
            Bool.cond_true, Bool.cond_false, map_sub, map_neg,
            Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single] <;> module
      · have hcomm : (x ^ m) ^ k = (x ^ k) ^ m := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        cases pos <;> cases k with
        | ofNat r =>
          have hcomm' : (x ^ m) ^ (r : ℤ) = (x ^ (r : ℤ)) ^ m := hcomm
          simp only [homRelWordM, homRelZ, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast]
          rw [hcomm']
          simp only [wordWeight, wordWeight_replicate, Bool.cond_true, Bool.cond_false, map_sub,
            map_neg, map_zsmul, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
          module
        | negSucc r =>
          simp only [homRelWordM, homRelZ, ↓reduceIte, Bool.false_eq_true]
          rw [hcomm]
          simp only [wordWeight, wordWeight_replicate, Bool.cond_true, Bool.cond_false, map_sub,
            map_neg, map_zsmul, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
          rw [show Int.negSucc r = -((r + 1 : ℕ) : ℤ) from rfl]; push_cast; module
    · rw [List.map_cons, List.flatten_cons, wordProd_append, mul_inv_rev, List.length_cons]
      refine hp.mul ?_
      rcases r with ⟨y, x⟩ | ⟨x, k⟩
      · have hpow : (y * x * y⁻¹) ^ m = y * x ^ m * y⁻¹ := (map_pow (MulAut.conj y) x m).symm
        cases pos
        · refine isCommutatorProduct_one_iff_mem_commutatorSet.mpr ⟨y, x ^ m, ?_⟩
          simp only [homRelWordM, Bool.false_eq_true, ↓reduceIte, wordProd, List.map, evalLetter,
            Bool.cond_true, Bool.cond_false, List.prod_cons, List.prod_nil, mul_one, hpow,
            commutatorElement_def]
          group
        · refine isCommutatorProduct_one_iff_mem_commutatorSet.mpr ⟨x ^ m, y, ?_⟩
          simp only [homRelWordM, ↓reduceIte, wordProd, List.map, evalLetter, Bool.cond_true,
            Bool.cond_false, List.prod_cons, List.prod_nil, mul_one, hpow, commutatorElement_def]
          group
      · have hw1 : wordProd (homRelWordM m (Sum.inr (x, k)) pos) = 1 := by
          cases pos <;> cases k <;>
            simp only [homRelWordM, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast,
              zpow_natCast, zpow_negSucc, wordProd, List.map_cons, List.map_replicate, evalLetter,
              Bool.cond_true, Bool.cond_false, List.prod_cons, List.prod_replicate] <;> group
        rw [hw1, inv_one]
        exact isCommutatorProduct_one_iff_mem_commutatorSet.mpr ⟨1, 1, commutatorElement_one_left 1⟩

private lemma isCommutatorProduct_of_int_chain {g : G} {N : ℕ}
    (bars : List ((G × G) × Bool)) (rels : List (((G × G) ⊕ (G × ℤ)) × Bool))
    (hchain : (N : ℤ) • Finsupp.single g (1 : ℤ) =
      (bars.map fun p ↦ cond p.2 (barGenZ p.1) (-barGenZ p.1)).sum +
      (rels.map fun p ↦ cond p.2 (homRelZ p.1) (-homRelZ p.1)).sum) :
    ∃ C₀ : ℕ, ∀ m : ℕ, IsCommutatorProduct (bars.length * (m / 2) + C₀) (g ^ (m * N)) := by
  let rlen := (rels.map fun p ↦ homRelBaseLen p.1).sum
  let C₀ := rels.length + (N + 3 * bars.length + rlen) / 2
  refine ⟨C₀, fun m ↦ ?_⟩
  obtain ⟨hLb_len, hw_Lb, hp_Lb_inv⟩ := barWordM_list_props m bars
  obtain ⟨hLr_len, hw_Lr, hp_Lr_inv⟩ := homRelWordM_list_props m rels
  let Lb := (bars.map fun p ↦ barWordM m p.1 p.2).flatten
  let Lr := (rels.map fun p ↦ homRelWordM m p.1 p.2).flatten
  let Lg := List.replicate N (g ^ m, false)
  let Ltot := Lg ++ Lb ++ Lr
  have hψ := congrArg (Finsupp.mapDomain.addMonoidHom (fun w : G ↦ w ^ m)) hchain
  simp only [map_zsmul, map_add, map_list_sum, List.map_map,
    Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single] at hψ
  have hw_tot : wordWeight Ltot = 0 := by
    simp only [Ltot, Lg, Lb, Lr, wordWeight_append, wordWeight_replicate, Bool.cond_false,
      smul_neg, hw_Lb, hw_Lr]
    simp only [Function.comp_def, Finsupp.mapDomain.addMonoidHom_apply] at hψ ⊢
    rw [hψ]; abel
  have hcomm_tot := isCommutatorProduct_of_wordWeight_eq_zero Ltot hw_tot
  have hLtot_len : Ltot.length / 2 = (N + 3 * bars.length + rlen) / 2 := by
    simp [Ltot, Lg, Lb, Lr, rlen, hLb_len, hLr_len, Nat.add_assoc]
  rw [hLtot_len] at hcomm_tot
  have hp_Lg : wordProd Lg = (g ^ (m * N))⁻¹ := by
    simp [Lg, wordProd, evalLetter, ← inv_pow, ← pow_mul]
  have hg_eq : g ^ (m * N) = wordProd Lb * wordProd Lr * (wordProd Ltot)⁻¹ := by
    simp only [Ltot, wordProd_append, hp_Lg]; group
  have h1 := (hp_Lb_inv.inv.mul hp_Lr_inv.inv).mul hcomm_tot.inv
  simp only [inv_inv] at h1
  change IsCommutatorProduct _ (wordProd Lb * wordProd Lr * (wordProd Ltot)⁻¹) at h1
  rwa [← hg_eq, show bars.length * (m / 2) + rels.length + (N + 3 * bars.length + rlen) / 2 =
    bars.length * (m / 2) + C₀ by dsimp only [C₀]; omega] at h1

private noncomputable def barGen (x y : G) : G →₀ ℝ :=
  Finsupp.single x 1 + Finsupp.single y 1 - Finsupp.single (x * y) 1

private noncomputable def homRelR : (G × G) ⊕ (G × ℤ) → (G →₀ ℝ)
  | Sum.inl yx => Finsupp.single (yx.1 * yx.2 * yx.1⁻¹) 1 - Finsupp.single yx.2 1
  | Sum.inr xk => Finsupp.single (xk.1 ^ xk.2) 1 - (xk.2 : ℝ) • Finsupp.single xk.1 1

variable (G) in
private noncomputable def barSubmodule : Submodule ℝ (G →₀ ℝ) :=
  Submodule.span ℝ {v | ∃ x y : G, barGen x y = v}

variable (G) in
private noncomputable def homRelSpan : Submodule ℝ (G →₀ ℝ) :=
  Submodule.span ℝ (range (homRelR (G := G)))

private lemma barGen_mem_barSubmodule (x y : G) : barGen x y ∈ barSubmodule G :=
  Submodule.subset_span ⟨x, y, rfl⟩

private lemma single_one_mem_barSubmodule : Finsupp.single (1 : G) (1 : ℝ) ∈ barSubmodule G := by
  have heq : barGen (1 : G) 1 = Finsupp.single (1 : G) (1 : ℝ) := by
    simp only [barGen, mul_one]; module
  exact heq ▸ barGen_mem_barSubmodule (1 : G) 1

private lemma single_add_inv_mem_barSubmodule (x : G) :
    Finsupp.single x (1 : ℝ) + Finsupp.single x⁻¹ 1 ∈ barSubmodule G := by
  rw [show Finsupp.single x (1 : ℝ) + Finsupp.single x⁻¹ 1 = barGen x x⁻¹ + Finsupp.single 1 1 by
    simp only [barGen, mul_inv_cancel]; module]
  exact (barSubmodule G).add_mem (barGen_mem_barSubmodule x x⁻¹) single_one_mem_barSubmodule

private lemma single_mem_barSubmodule_of_mem_commutator {g : G} (hg : g ∈ _root_.commutator G) :
    Finsupp.single g (1 : ℝ) ∈ barSubmodule G := by
  rw [commutator_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem _ hx =>
    rcases hx with ⟨u, v, rfl⟩
    have hc : Finsupp.single (u * v * u⁻¹) (1 : ℝ) - Finsupp.single v 1 ∈ barSubmodule G := by
      rw [show Finsupp.single (u * v * u⁻¹) (1 : ℝ) - Finsupp.single v 1 =
        (Finsupp.single u 1 + Finsupp.single u⁻¹ 1) - (barGen (u * v) u⁻¹ + barGen u v) by
          simp only [barGen, mul_assoc]; module]
      exact (barSubmodule G).sub_mem (single_add_inv_mem_barSubmodule u)
        ((barSubmodule G).add_mem (barGen_mem_barSubmodule _ _) (barGen_mem_barSubmodule _ _))
    rw [show Finsupp.single ⁅u, v⁆ (1 : ℝ) =
      (Finsupp.single (u * v * u⁻¹) 1 - Finsupp.single v 1) +
        (Finsupp.single v 1 + Finsupp.single v⁻¹ 1) - barGen (u * v * u⁻¹) v⁻¹ by
        simp only [barGen, commutatorElement_def, mul_assoc]; module]
    exact (barSubmodule G).sub_mem
      ((barSubmodule G).add_mem hc (single_add_inv_mem_barSubmodule v))
      (barGen_mem_barSubmodule _ _)
  | one => exact single_one_mem_barSubmodule
  | mul x y _ _ ihx ihy =>
    rw [show Finsupp.single (x * y) (1 : ℝ) = Finsupp.single x 1 + Finsupp.single y 1 - barGen x y
      by simp only [barGen]; module]
    exact (barSubmodule G).sub_mem ((barSubmodule G).add_mem ihx ihy) (barGen_mem_barSubmodule x y)
  | inv x _ ihx =>
    rw [show Finsupp.single x⁻¹ (1 : ℝ) =
      (Finsupp.single x 1 + Finsupp.single x⁻¹ 1) - Finsupp.single x 1 by module]
    exact (barSubmodule G).sub_mem (single_add_inv_mem_barSubmodule x) ihx

private lemma exists_list_of_mem_homRelSpan {v : G →₀ ℝ} (hv : v ∈ homRelSpan G) :
    ∃ lr : List (ℝ × ((G × G) ⊕ (G × ℤ))), (lr.map fun t ↦ t.1 • homRelR t.2).sum = v := by
  refine Submodule.span_induction (p := fun u _ ↦
    ∃ lr : List (ℝ × ((G × G) ⊕ (G × ℤ))), (lr.map fun t ↦ t.1 • homRelR t.2).sum = u)
    ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨r, rfl⟩; exact ⟨[(1, r)], by simp⟩
  · exact ⟨[], by simp⟩
  · rintro _ _ _ _ ⟨l₁, h₁⟩ ⟨l₂, h₂⟩; exact ⟨l₁ ++ l₂, by simp [h₁, h₂]⟩
  · rintro c _ _ ⟨l, hl⟩; exact ⟨l.map fun t ↦ (c * t.1, t.2), by rw [scale_gen_sum, hl]⟩

private noncomputable def barFillSetOn (v : G →₀ ℝ) : Set ℝ :=
  (fun l : List (ℝ × G × G) ↦ (1 / 2 : ℝ) * (l.map fun t ↦ |t.1|).sum) ''
    {l : List (ℝ × G × G) | v - (l.map fun t ↦ t.1 • barGen t.2.1 t.2.2).sum ∈ homRelSpan G}

private lemma barFillSetOn_bddBelow (v : G →₀ ℝ) : BddBelow (barFillSetOn v) := ⟨0, by
  rintro _ ⟨l, _, rfl⟩
  have hsum : 0 ≤ (l.map fun t ↦ |t.1|).sum :=
    List.sum_nonneg fun _ hx ↦ by rcases List.mem_map.mp hx with ⟨t, _, rfl⟩; exact abs_nonneg t.1
  linarith⟩

private lemma barFillSetOn_nonempty {v : G →₀ ℝ} (hv : v ∈ barSubmodule G) :
    (barFillSetOn v).Nonempty := by
  obtain ⟨l, hl⟩ : ∃ l : List (ℝ × G × G), (l.map fun t ↦ t.1 • barGen t.2.1 t.2.2).sum = v := by
    refine Submodule.span_induction (p := fun u _ ↦
      ∃ l : List (ℝ × G × G), (l.map fun t ↦ t.1 • barGen t.2.1 t.2.2).sum = u) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, y, rfl⟩; exact ⟨[(1, x, y)], by simp⟩
    · exact ⟨[], by simp⟩
    · rintro _ _ _ _ ⟨l₁, h₁⟩ ⟨l₂, h₂⟩; exact ⟨l₁ ++ l₂, by simp [h₁, h₂]⟩
    · rintro c _ _ ⟨l, hl⟩
      exact ⟨l.map fun t ↦ (c * t.1, t.2),
        by rw [scale_gen_sum (fun p : G × G ↦ barGen p.1 p.2), hl]⟩
  exact ⟨_, l, by simp [hl], rfl⟩

private noncomputable def barFillNorm (v : ↥(barSubmodule G)) : ℝ := sInf (barFillSetOn v.1)

private lemma barFillNorm_nonneg (v : ↥(barSubmodule G)) : 0 ≤ barFillNorm v := by
  refine le_csInf (barFillSetOn_nonempty v.2) ?_
  rintro _ ⟨l, _, rfl⟩
  have hsum : 0 ≤ (l.map fun t ↦ |t.1|).sum :=
    List.sum_nonneg fun _ hx ↦ by rcases List.mem_map.mp hx with ⟨t, _, rfl⟩; exact abs_nonneg _
  linarith

private lemma barFillNorm_add (v₁ v₂ : ↥(barSubmodule G)) :
    barFillNorm (v₁ + v₂) ≤ barFillNorm v₁ + barFillNorm v₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨l₁, hl₁, rfl⟩, hlt₁⟩ := exists_lt_of_csInf_lt (barFillSetOn_nonempty v₁.2)
    (lt_add_of_pos_right (barFillNorm v₁) (half_pos hε))
  obtain ⟨_, ⟨l₂, hl₂, rfl⟩, hlt₂⟩ := exists_lt_of_csInf_lt (barFillSetOn_nonempty v₂.2)
    (lt_add_of_pos_right (barFillNorm v₂) (half_pos hε))
  have hle : barFillNorm (v₁ + v₂) ≤ (1 / 2 : ℝ) * ((l₁ ++ l₂).map fun t ↦ |t.1|).sum := by
    refine csInf_le (barFillSetOn_bddBelow _) ⟨l₁ ++ l₂, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq, List.map_append, List.sum_append, Submodule.coe_add] at hl₁ hl₂ ⊢
    rw [show v₁.1 + v₂.1 - ((l₁.map fun t ↦ t.1 • barGen t.2.1 t.2.2).sum +
        (l₂.map fun t ↦ t.1 • barGen t.2.1 t.2.2).sum) =
      (v₁.1 - (l₁.map fun t ↦ t.1 • barGen t.2.1 t.2.2).sum) +
      (v₂.1 - (l₂.map fun t ↦ t.1 • barGen t.2.1 t.2.2).sum) by abel]
    exact (homRelSpan G).add_mem hl₁ hl₂
  simp only [List.map_append, List.sum_append] at hle hlt₁ hlt₂; linarith

private lemma barFillNorm_smul_pos {c : ℝ} (hc : 0 < c) (v : ↥(barSubmodule G)) :
    barFillNorm (c • v) = c * barFillNorm v := by
  have hle_scale : ∀ {r : ℝ}, 0 < r → ∀ u : ↥(barSubmodule G),
      barFillNorm (r • u) ≤ r * barFillNorm u := fun {r} hr u ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨l, hl, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (barFillSetOn_nonempty u.2)
      (lt_add_of_pos_right (barFillNorm u) (div_pos hε hr))
    have hcs : barFillNorm (r • u) ≤
        (1 / 2 : ℝ) * ((l.map fun t ↦ (r * t.1, t.2)).map fun t ↦ |t.1|).sum := by
      refine csInf_le (barFillSetOn_bddBelow _) ⟨l.map fun t ↦ (r * t.1, t.2), ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, SetLike.val_smul] at hl ⊢
      rw [scale_gen_sum (fun p : G × G ↦ barGen p.1 p.2), ← smul_sub]
      exact (homRelSpan G).smul_mem r hl
    rw [scale_abs_sum hr] at hcs
    have hmul := mul_lt_mul_of_pos_left hlt hr
    rw [mul_add, mul_div_cancel₀ _ hr.ne'] at hmul; dsimp only at hmul; linarith
  refine le_antisymm (hle_scale hc v) ?_
  have hmul := mul_le_mul_of_nonneg_left (hle_scale (inv_pos.mpr hc) (c • v)) hc.le
  rwa [inv_smul_smul₀ hc.ne', ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul

private lemma barFillNorm_eq_zero_of_mem_homRelSpan {v : ↥(barSubmodule G)}
    (hv : v.1 ∈ homRelSpan G) : barFillNorm v = 0 :=
  le_antisymm (csInf_le (barFillSetOn_bddBelow v.1) ⟨[], by simpa using hv, by simp⟩)
    (barFillNorm_nonneg v)

private noncomputable def barGenQ (pq : G × G) : G →₀ ℚ :=
  Finsupp.single pq.1 1 + Finsupp.single pq.2 1 - Finsupp.single (pq.1 * pq.2) 1

private noncomputable def homRelQ : (G × G) ⊕ (G × ℤ) → (G →₀ ℚ)
  | Sum.inl yx => Finsupp.single (yx.1 * yx.2 * yx.1⁻¹) 1 - Finsupp.single yx.2 1
  | Sum.inr xk => Finsupp.single (xk.1 ^ xk.2) 1 - xk.2 • Finsupp.single xk.1 1

private lemma cast_barGenQ (pq : G × G) (y : G) :
    ((barGenQ pq y : ℚ) : ℝ) = barGen pq.1 pq.2 y := by
  classical simp only [barGenQ, barGen, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply,
    Pi.add_apply]; push_cast; simp only [cast_single_QR]

private lemma cast_homRelQ (r : (G × G) ⊕ (G × ℤ)) (y : G) :
    ((homRelQ r y : ℚ) : ℝ) = homRelR r y := by
  classical cases r <;> simp only [homRelQ, homRelR, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.smul_apply, zsmul_eq_mul, smul_eq_mul] <;> (push_cast; simp only [cast_single_QR])

private lemma cast_barGenZ (pq : G × G) (y : G) :
    ((barGenZ pq y : ℤ) : ℚ) = barGenQ pq y := by
  classical simp only [barGenZ, barGenQ, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply,
    Pi.add_apply]; push_cast; simp only [cast_single_ZQ]

private lemma cast_homRelZ (r : (G × G) ⊕ (G × ℤ)) (y : G) :
    ((homRelZ r y : ℤ) : ℚ) = homRelQ r y := by
  classical cases r <;> simp only [homRelZ, homRelQ, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.smul_apply, zsmul_eq_mul] <;> (push_cast; simp only [cast_single_ZQ])

private lemma stableCommutatorLength_le_barFillNorm (g : ↥(_root_.commutator G)) :
    stableCommutatorLength g ≤
      barFillNorm ⟨Finsupp.single (g : G) 1, single_mem_barSubmodule_of_mem_commutator g.2⟩ := by
  classical
  let vg : ↥(barSubmodule G) :=
    ⟨Finsupp.single (g : G) 1, single_mem_barSubmodule_of_mem_commutator g.2⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨lb, hlb_mem, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (barFillSetOn_nonempty vg.2)
    (lt_add_of_pos_right (barFillNorm vg) (half_pos hε))
  obtain ⟨lr, hlr⟩ := exists_list_of_mem_homRelSpan hlb_mem
  let r := lb.length; let s := lr.length; let K := r + s
  let vQ : Fin K → (G →₀ ℚ) :=
    Fin.append (fun i : Fin r ↦ barGenQ (lb.get i).2) (fun j : Fin s ↦ homRelQ (lr.get j).2)
  let α : Fin K → ℝ := Fin.append (fun i : Fin r ↦ (lb.get i).1) (fun j : Fin s ↦ (lr.get j).1)
  let bQ : G →₀ ℚ := Finsupp.single (g : G) 1
  let S : Finset G := bQ.support ∪ Finset.biUnion Finset.univ (fun i : Fin K ↦ (vQ i).support)
  let eS : Fin S.card ≃ ↥S := S.equivFin.symm
  have h_real_eq : ∀ y : G, ∑ i : Fin K, α i * ((vQ i y : ℚ) : ℝ) = ((bQ y : ℚ) : ℝ) := fun y ↦ by
    dsimp only [K, α, vQ]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, cast_barGenQ, cast_homRelQ]
    have hv_eq : Finsupp.single (g : G) (1 : ℝ) =
        (lb.map fun p ↦ p.1 • barGen p.2.1 p.2.2).sum +
          (lr.map fun p ↦ p.1 • homRelR p.2).sum := by
      rw [hlr]; dsimp only [vg]; abel
    have hy := DFunLike.congr_fun hv_eq y
    rw [list_sum_eq_fin_sum, list_sum_eq_fin_sum] at hy
    simp only [Finsupp.coe_add, Pi.add_apply, finsupp_sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hy
    rw [show ((bQ y : ℚ) : ℝ) = Finsupp.single (g : G) (1 : ℝ) y from cast_single_QR _ _, hy]
  let δ_tol : ℝ := ε / (2 * ((r : ℝ) + 1))
  obtain ⟨q, hq_eq, hq_approx⟩ := rational_affine_approx (fun j i ↦ vQ i (eS j).1)
    (fun j ↦ bQ (eS j).1) α (fun j ↦ h_real_eq (eS j).1)
    (show 0 < δ_tol from div_pos hε (by positivity))
  have hq_finsupp : ∑ i : Fin K, q i • vQ i = bQ := by
    ext y
    by_cases hyS : y ∈ S
    · simpa [finsupp_sum_apply, smul_eq_mul] using hq_eq (eS.symm ⟨y, hyS⟩)
    · simp [Finsupp.notMem_support_iff.mp fun h ↦ hyS (Finset.mem_union_left _ h),
        fun i : Fin K ↦ Finsupp.notMem_support_iff.mp fun h ↦
          hyS (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩))]
  obtain ⟨N, num, hN1, hq_num⟩ := exists_common_denom q
  have hN_pos_Q : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hZ_eq : (N : ℤ) • Finsupp.single (g : G) (1 : ℤ) =
      (∑ i : Fin r, num (Fin.castAdd s i) • barGenZ (lb.get i).2) +
      (∑ j : Fin s, num (Fin.natAdd r j) • homRelZ (lr.get j).2) := by
    ext y
    have hyN := congrArg ((N : ℚ) * ·) (DFunLike.congr_fun hq_finsupp y)
    rw [finsupp_sum_apply, Finset.mul_sum] at hyN
    simp_rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hq_num, ← mul_assoc,
      mul_div_cancel₀ _ hN_pos_Q] at hyN
    dsimp only [K, vQ] at hyN
    rw [Fin.sum_univ_add] at hyN
    simp only [Fin.append_left, Fin.append_right, ← cast_barGenZ, ← cast_homRelZ] at hyN
    have hb_cast : (N : ℚ) * bQ y = ((((N : ℤ) • Finsupp.single (g : G) (1 : ℤ)) y : ℤ) : ℚ) := by
      rw [Finsupp.smul_apply, zsmul_eq_mul]; push_cast; simp only [bQ, cast_single_ZQ]
    rw [hb_cast] at hyN
    refine Int.cast_injective (α := ℚ) ?_
    simp only [Finsupp.coe_add, Pi.add_apply, finsupp_sum_apply, Finsupp.smul_apply,
      zsmul_eq_mul] at hyN ⊢
    push_cast at hyN ⊢
    exact hyN.symm
  let bars :=
    ((List.finRange r).map fun i ↦ signedCopies (num (Fin.castAdd s i)) (lb.get i).2).flatten
  let rels :=
    ((List.finRange s).map fun j ↦ signedCopies (num (Fin.natAdd r j)) (lr.get j).2).flatten
  have hchain : (N : ℤ) • Finsupp.single (g : G) (1 : ℤ) =
      (bars.map fun p ↦ cond p.2 (barGenZ p.1) (-barGenZ p.1)).sum +
      (rels.map fun p ↦ cond p.2 (homRelZ p.1) (-homRelZ p.1)).sum := by
    dsimp only [bars, rels]
    rw [expand_signed_finsupp_sum, expand_signed_finsupp_sum, ← hZ_eq]
  obtain ⟨C₀, hC₀⟩ := isCommutatorProduct_of_int_chain bars rels hchain
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hsum_q : (bars.length : ℝ) / (N : ℝ) = ∑ i : Fin r, |(q (Fin.castAdd s i) : ℝ)| := by
    rw [show bars.length = ∑ i : Fin r, (num (Fin.castAdd s i)).natAbs from
        expand_signed_length _ _,
      Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hqi := congrArg (fun x : ℚ ↦ (x : ℝ)) (hq_num (Fin.castAdd s i))
    push_cast at hqi
    rw [← div_eq_mul_inv, hqi, abs_div, abs_of_pos hNR, ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast]
  have hq_le : ∑ i : Fin r, |(q (Fin.castAdd s i) : ℝ)| ≤
      (lb.map fun p ↦ |p.1|).sum + (r : ℝ) * δ_tol := by
    have hlb_sum : (lb.map fun p ↦ |p.1|).sum = ∑ i : Fin r, |(lb.get i).1| :=
      list_sum_eq_fin_sum lb (fun p ↦ |p.1|)
    rw [hlb_sum]
    calc ∑ i : Fin r, |(q (Fin.castAdd s i) : ℝ)|
        ≤ ∑ i : Fin r, (|(lb.get i).1| + δ_tol) := Finset.sum_le_sum fun i _ ↦ by
          have hi := hq_approx (Fin.castAdd s i)
          simp only [α, Fin.append_left] at hi
          have htri := abs_add_le ((q (Fin.castAdd s i) : ℝ) - (lb.get i).1) (lb.get i).1
          rw [sub_add_cancel] at htri; linarith
      _ = (∑ i : Fin r, |(lb.get i).1|) + (r : ℝ) * δ_tol := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hr_tol : (1 / 2 : ℝ) * ((r : ℝ) * δ_tol) < ε / 2 := by
    dsimp only [δ_tol]
    have hmul : (r : ℝ) * (ε / (2 * ((r : ℝ) + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith
  have htarget_gt : (bars.length : ℝ) / (2 * (N : ℝ)) < barFillNorm vg + ε := by
    rw [show (bars.length : ℝ) / (2 * (N : ℝ)) =
        (1 / 2 : ℝ) * ((bars.length : ℝ) / (N : ℝ)) by ring, hsum_q]
    dsimp only at hlt; linarith
  let gap := barFillNorm vg + ε - (bars.length : ℝ) / (2 * (N : ℝ))
  have hgap : 0 < gap := sub_pos.mpr htarget_gt
  obtain ⟨m, hm⟩ := exists_nat_gt ((C₀ : ℝ) / ((N : ℝ) * gap))
  have hm_pos : 0 < m := by
    by_contra hm0; obtain rfl : m = 0 := by omega
    simp at hm; linarith [div_nonneg (Nat.cast_nonneg C₀) (mul_pos hNR hgap).le]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hmN1 : 1 ≤ m * N := Nat.mul_pos hm_pos hN1
  have hcl_le : (commutatorLength (g ^ (m * N)) : ℝ) ≤
      (bars.length : ℝ) * ((m : ℝ) / 2) + (C₀ : ℝ) := by
    have h1 : (commutatorLength (g ^ (m * N)) : ℝ) ≤
        ((bars.length * (m / 2) + C₀ : ℕ) : ℝ) := by
      exact_mod_cast commutatorLength_le_of_isCommutatorProduct (hC₀ m)
    have h2 : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 2
    push_cast at h1; nlinarith [Nat.cast_nonneg (α := ℝ) bars.length]
  have hC_div : (C₀ : ℝ) / ((m : ℝ) * (N : ℝ)) < gap := by
    rw [div_lt_iff₀ (mul_pos hmR hNR)]; linarith [(div_lt_iff₀ (mul_pos hNR hgap)).mp hm]
  calc stableCommutatorLength g
      ≤ (commutatorLength (g ^ (m * N)) : ℝ) / ((m * N : ℕ) : ℝ) :=
          stableCommutatorLength_le_div g hmN1
    _ ≤ ((bars.length : ℝ) * ((m : ℝ) / 2) + (C₀ : ℝ)) / ((m : ℝ) * (N : ℝ)) := by
          rw [Nat.cast_mul]; exact div_le_div_of_nonneg_right hcl_le (mul_pos hmR hNR).le
    _ = (bars.length : ℝ) / (2 * (N : ℝ)) + (C₀ : ℝ) / ((m : ℝ) * (N : ℝ)) := by field_simp
    _ ≤ barFillNorm vg + ε := by dsimp only [gap] at hC_div; linarith

/-- **Bavard's Duality Theorem (extremal attainment)**: if `g ∈ _root_.commutator G` has
`0 < stableCommutatorLength g`, then there exists a homogeneous quasimorphism `φ` on `G` with
`0 < quasimorphismDefect φ` attaining `stableCommutatorLength g = |φ g| / (2 * D(φ))`. -/
theorem exists_homogeneousQuasimorphism_eq_stableCommutatorLength
    {g : ↥(_root_.commutator G)} (hpos : 0 < stableCommutatorLength g) :
    ∃ φ : homogeneousQuasimorphismSubmodule G,
      0 < quasimorphismDefect φ.1 ∧
        stableCommutatorLength g = |φ.1 g| / (2 * quasimorphismDefect φ.1) := by
  let vg : ↥(barSubmodule G) :=
    ⟨Finsupp.single (g : G) 1, single_mem_barSubmodule_of_mem_commutator g.2⟩
  have hvg_pos : 0 < barFillNorm vg := hpos.trans_le (stableCommutatorLength_le_barFillNorm g)
  have hvg_ne : vg ≠ 0 := by
    intro h0
    have hnorm0 : barFillNorm vg = 0 :=
      barFillNorm_eq_zero_of_mem_homRelSpan (by rw [h0]; exact (homRelSpan G).zero_mem)
    linarith
  let pmap : ↥(barSubmodule G) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton vg (barFillNorm vg) hvg_ne
  have hdom_le : ∀ x : pmap.domain, pmap x ≤ barFillNorm (x : ↥(barSubmodule G)) := by
    rintro ⟨_, hx⟩; rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    rw [show pmap ⟨c • vg, hx⟩ = c * barFillNorm vg by
      simpa [pmap] using LinearPMap.mkSpanSingleton'_apply vg (barFillNorm vg) _ c hx]
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · linarith [mul_neg_of_neg_of_pos hc hvg_pos, barFillNorm_nonneg (c • vg)]
    · simp [barFillNorm_nonneg]
    · rw [barFillNorm_smul_pos hc]
  obtain ⟨Λ, hΛ_ext, hΛ_le⟩ := exists_extension_of_le_sublinear pmap barFillNorm
    (fun c hc x ↦ barFillNorm_smul_pos hc x) barFillNorm_add hdom_le
  obtain ⟨Λ_full, hΛ_full⟩ := LinearMap.exists_extend Λ
  have hΛ_apply : ∀ u : ↥(barSubmodule G), Λ_full u.1 = Λ u :=
    fun u ↦ LinearMap.congr_fun hΛ_full u
  have hΛ_zero : ∀ u : ↥(barSubmodule G), u.1 ∈ homRelSpan G → Λ u = 0 := fun u hu ↦ by
    have h1 : Λ u ≤ 0 := (hΛ_le u).trans_eq (barFillNorm_eq_zero_of_mem_homRelSpan hu)
    have h2 : -Λ u ≤ 0 := (map_neg Λ u).symm.trans_le <|
      (hΛ_le (-u)).trans_eq (barFillNorm_eq_zero_of_mem_homRelSpan ((homRelSpan G).neg_mem hu))
    linarith
  let φ_fun : G → ℝ := fun x ↦ -Λ_full (Finsupp.single x 1)
  have hφ_cob_le : ∀ x y : G, |φ_fun (x * y) - φ_fun x - φ_fun y| ≤ 1 / 2 := fun x y ↦ by
    let bxy : ↥(barSubmodule G) := ⟨barGen x y, barGen_mem_barSubmodule x y⟩
    have hcob : φ_fun (x * y) - φ_fun x - φ_fun y = Λ bxy := by
      rw [← hΛ_apply bxy]; simp only [φ_fun, bxy, barGen, map_sub, map_add]; ring
    rw [hcob, abs_le]
    have hpos_le : barFillNorm bxy ≤ 1 / 2 := by
      have hmem : (1 / 2 : ℝ) * ([((1 : ℝ), x, y)].map fun t ↦ |t.1|).sum ∈
          barFillSetOn (barGen x y) := ⟨[(1, x, y)], by simp, rfl⟩
      simpa [barFillNorm, bxy] using csInf_le (barFillSetOn_bddBelow (barGen x y)) hmem
    have hneg_le : barFillNorm (-bxy) ≤ 1 / 2 := by
      have hmem : (1 / 2 : ℝ) * ([((-1 : ℝ), x, y)].map fun t ↦ |t.1|).sum ∈
          barFillSetOn (-barGen x y) := ⟨[(-1, x, y)], by simp, rfl⟩
      simpa [barFillNorm, bxy] using csInf_le (barFillSetOn_bddBelow (-barGen x y)) hmem
    exact ⟨by linarith [(map_neg Λ bxy).symm.trans_le ((hΛ_le (-bxy)).trans hneg_le)],
      (hΛ_le bxy).trans hpos_le⟩
  have hzpow_mem : ∀ (x : G) (k : ℤ), homRelR (Sum.inr (x, k)) ∈ barSubmodule G := by
    have hpow : ∀ (x : G) (n : ℕ),
        Finsupp.single (x ^ n) (1 : ℝ) - (n : ℝ) • Finsupp.single x 1 ∈ barSubmodule G := by
      intro x n; induction n with
      | zero => simpa using single_one_mem_barSubmodule
      | succ n ih =>
        rw [show Finsupp.single (x ^ (n + 1)) (1 : ℝ) - ((n + 1 : ℕ) : ℝ) • Finsupp.single x 1 =
          (Finsupp.single (x ^ n) 1 - (n : ℝ) • Finsupp.single x 1) - barGen (x ^ n) x by
            simp only [barGen, pow_succ]; push_cast; module]
        exact (barSubmodule G).sub_mem ih (barGen_mem_barSubmodule _ _)
    intro x k; cases k with
    | ofNat n => simpa [homRelR] using hpow x n
    | negSucc n =>
      rw [show homRelR (Sum.inr (x, Int.negSucc n)) =
        (Finsupp.single ((x⁻¹) ^ (n + 1)) (1 : ℝ) - ((n + 1 : ℕ) : ℝ) • Finsupp.single x⁻¹ 1) +
        ((n + 1 : ℕ) : ℝ) • (Finsupp.single x 1 + Finsupp.single x⁻¹ 1) by
          simp only [homRelR, zpow_negSucc, inv_pow]; push_cast; module]
      exact (barSubmodule G).add_mem (hpow x⁻¹ (n + 1))
        ((barSubmodule G).smul_mem _ (single_add_inv_mem_barSubmodule x))
  let φ : homogeneousQuasimorphismSubmodule G :=
    ⟨φ_fun,
      isQuasimorphism_iff.mpr ⟨1 / 2, by norm_num, hφ_cob_le⟩,
      fun x k ↦ by
        have hfull : Λ_full (homRelR (Sum.inr (x, k))) = 0 :=
          (hΛ_apply ⟨_, hzpow_mem x k⟩).trans
            (hΛ_zero _ (Submodule.subset_span ⟨Sum.inr (x, k), rfl⟩))
        simp only [homRelR, map_sub, map_smul, smul_eq_mul] at hfull
        dsimp only [φ_fun]; linarith⟩
  have hΛ_vg : Λ vg = barFillNorm vg :=
    (hΛ_ext ⟨vg, Submodule.mem_span_singleton_self vg⟩).trans
      (LinearPMap.mkSpanSingleton_apply ℝ ℝ hvg_ne (barFillNorm vg))
  have hφ_g : |φ.1 g| = barFillNorm vg := by
    change |-Λ_full vg.1| = barFillNorm vg
    rw [abs_neg, hΛ_apply vg, hΛ_vg, abs_of_pos hvg_pos]
  have hD_le : quasimorphismDefect φ.1 ≤ 1 / 2 :=
    (quasimorphismDefect_le_iff φ.2.1).mpr hφ_cob_le
  have hbav_up := PaperLib.Group.abs_apply_le_two_mul_defect_mul_scl φ.2 g
  change |φ.1 g| ≤ 2 * quasimorphismDefect φ.1 * stableCommutatorLength g at hbav_up
  have hscl_le := stableCommutatorLength_le_barFillNorm g
  have hD_eq : quasimorphismDefect φ.1 = 1 / 2 := by
    by_contra hne
    have : 2 * quasimorphismDefect φ.1 * stableCommutatorLength g <
        stableCommutatorLength g := by
      nlinarith [lt_of_le_of_ne hD_le hne]
    linarith [hφ_g]
  refine ⟨φ, by linarith, ?_⟩
  rw [hD_eq] at hbav_up ⊢
  have hscl_eq : stableCommutatorLength g = |φ.1 g| := by linarith [hφ_g]
  rw [hscl_eq]; ring

/-- **Bavard's Duality Theorem (variational supremum formula)**: for every group `G` and every
`g : ↥(_root_.commutator G)`, `stableCommutatorLength g` equals the supremum of
`|φ g| / (2 * quasimorphismDefect φ)` over all homogeneous quasimorphisms `φ` of positive defect
(with `sSup ∅ = 0` in `ℝ`). -/
theorem stableCommutatorLength_eq_sSup (g : ↥(_root_.commutator G)) :
    stableCommutatorLength g =
      sSup ((fun φ : homogeneousQuasimorphismSubmodule G ↦
          |φ.1 g| / (2 * quasimorphismDefect φ.1)) ''
        {φ : homogeneousQuasimorphismSubmodule G | 0 < quasimorphismDefect φ.1}) := by
  let S := (fun φ : homogeneousQuasimorphismSubmodule G ↦
      |φ.1 g| / (2 * quasimorphismDefect φ.1)) ''
    {φ : homogeneousQuasimorphismSubmodule G | 0 < quasimorphismDefect φ.1}
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · rw [show (fun φ : homogeneousQuasimorphismSubmodule G ↦
          |φ.1 g| / (2 * quasimorphismDefect φ.1)) ''
        {φ | 0 < quasimorphismDefect φ.1} = ∅ from hS_empty, Real.sSup_empty]
    by_contra hne0
    obtain ⟨φ, hD, _⟩ := exists_homogeneousQuasimorphism_eq_stableCommutatorLength
      (lt_of_le_of_ne (stableCommutatorLength_nonneg g) (Ne.symm hne0))
    have hmem : |φ.1 g| / (2 * quasimorphismDefect φ.1) ∈ S := ⟨φ, hD, rfl⟩
    rw [hS_empty] at hmem
    exact hmem
  · have h_up : ∀ y ∈ S, y ≤ stableCommutatorLength g := by
      rintro _ ⟨φ, hD : 0 < quasimorphismDefect φ.1, rfl⟩
      rw [div_le_iff₀ (by linarith)]
      have hbav := PaperLib.Group.abs_apply_le_two_mul_defect_mul_scl φ.2 g
      change |φ.1 g| ≤ 2 * quasimorphismDefect φ.1 * stableCommutatorLength g at hbav
      linarith
    refine le_antisymm ?_ (csSup_le hS_ne h_up)
    rcases eq_or_lt_of_le (stableCommutatorLength_nonneg g) with hscl0 | hpos
    · rw [← hscl0]; rcases hS_ne with ⟨_, φ, hD : 0 < quasimorphismDefect φ.1, rfl⟩
      exact (div_nonneg (abs_nonneg _) (by linarith)).trans
        (le_csSup ⟨stableCommutatorLength g, h_up⟩ ⟨φ, hD, rfl⟩)
    · obtain ⟨φ, hD, heq⟩ := exists_homogeneousQuasimorphism_eq_stableCommutatorLength hpos
      exact heq.trans_le (le_csSup ⟨stableCommutatorLength g, h_up⟩ ⟨φ, hD, rfl⟩)

/-- **Bavard's vanishing criterion**: `scl(g) = 0` iff every homogeneous quasimorphism vanishes
at `g`. -/
theorem stableCommutatorLength_eq_zero_iff (g : ↥(_root_.commutator G)) :
    stableCommutatorLength g = 0 ↔ ∀ φ : homogeneousQuasimorphismSubmodule G, φ.1 g = 0 :=
  ⟨fun h0 φ ↦ abs_nonpos_iff.mp (by
    have hbav := PaperLib.Group.abs_apply_le_two_mul_defect_mul_scl φ.2 g
    change |φ.1 g| ≤ 2 * quasimorphismDefect φ.1 * stableCommutatorLength g at hbav
    simpa [h0] using hbav),
   fun hall ↦ by
    by_contra hne
    obtain ⟨φ, _, heq⟩ := exists_homogeneousQuasimorphism_eq_stableCommutatorLength
      (lt_of_le_of_ne (stableCommutatorLength_nonneg g) (Ne.symm hne))
    rw [hall φ, abs_zero, zero_div] at heq; exact hne heq⟩

end BavardDuality

end PaperLib.Group

/-! ### Exact `cl`, `scl`, and infinite commutator width on `FreeGroup (Fin 2)` -/

namespace PaperLib.FreeGroup

section

open _root_.FreeGroup
open _root_.Group (commutatorLength commutatorLength_commutatorElement_pow_le
  commutatorLength_eq_zero_iff commutatorWidth isCommutatorProduct_commutatorLength
  le_commutatorWidth quasimorphismDefect stableCommutatorLength
  stableCommutatorLength_commutatorElement_le_half)
open _root_.PaperLib.FreeGroup (isHomogeneousQuasimorphism_windingQuasimorphism
  quasimorphismDefect_windingQuasimorphism windingQuasimorphism
  windingQuasimorphism_commutator_gen)

/-- The stable commutator length of the generator commutator `⁅of 0, of 1⁆` in `FreeGroup (Fin 2)`
is `1 / 2`. -/
theorem stableCommutatorLength_commutator_gen :
    stableCommutatorLength
      ⟨⁅of (0 : Fin 2), of (1 : Fin 2)⁆,
        Subgroup.commutator_mem_commutator trivial trivial⟩ = 1 / 2 := by
  let g : ↥(_root_.commutator (_root_.FreeGroup (Fin 2))) :=
    ⟨⁅of (0 : Fin 2), of (1 : Fin 2)⁆, Subgroup.commutator_mem_commutator trivial trivial⟩
  refine le_antisymm (stableCommutatorLength_commutatorElement_le_half _ _) ?_
  have hbav := PaperLib.Group.abs_apply_le_two_mul_defect_mul_scl
    isHomogeneousQuasimorphism_windingQuasimorphism g
  change |windingQuasimorphism ⁅of (0 : Fin 2), of (1 : Fin 2)⁆| ≤
    2 * quasimorphismDefect windingQuasimorphism * stableCommutatorLength g at hbav
  rw [windingQuasimorphism_commutator_gen, quasimorphismDefect_windingQuasimorphism] at hbav
  norm_num at hbav; linarith

/-- For every `n ≥ 1`, the commutator length of `⁅of 0, of 1⁆ ^ n` in `FreeGroup (Fin 2)` equals
`n / 2 + 1`. -/
theorem commutatorLength_commutator_gen_pow {n : ℕ} (hn : 1 ≤ n) :
    commutatorLength
      ⟨⁅of (0 : Fin 2), of (1 : Fin 2)⁆ ^ n,
        (_root_.commutator (_root_.FreeGroup (Fin 2))).pow_mem
          (Subgroup.commutator_mem_commutator trivial trivial) n⟩ = n / 2 + 1 := by
  let g : ↥(_root_.commutator (_root_.FreeGroup (Fin 2))) :=
    ⟨⁅of (0 : Fin 2), of (1 : Fin 2)⁆ ^ n,
      (_root_.commutator (_root_.FreeGroup (Fin 2))).pow_mem
        (Subgroup.commutator_mem_commutator trivial trivial) n⟩
  refine le_antisymm (commutatorLength_commutatorElement_pow_le _ _ n) ?_
  have hcl_pos : 1 ≤ commutatorLength g := by
    by_contra h0
    have hg1 := commutatorLength_eq_zero_iff.mp (show commutatorLength g = 0 by omega)
    have hφ := congrArg (fun x : ↥(_root_.commutator (_root_.FreeGroup (Fin 2))) ↦
      windingQuasimorphism (x : _root_.FreeGroup (Fin 2))) hg1
    simp only [Subgroup.coe_one, isHomogeneousQuasimorphism_windingQuasimorphism.2.map_one] at hφ
    change windingQuasimorphism (⁅of (0 : Fin 2), of (1 : Fin 2)⁆ ^ n) = 0 at hφ
    rw [isHomogeneousQuasimorphism_windingQuasimorphism.2.map_pow,
      windingQuasimorphism_commutator_gen] at hφ
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hiter := PaperLib.Group.IsHomogeneousQuasimorphism.abs_apply_le_of_isCommutatorProduct
    isHomogeneousQuasimorphism_windingQuasimorphism (isCommutatorProduct_commutatorLength g)
    hcl_pos
  change |windingQuasimorphism (⁅of (0 : Fin 2), of (1 : Fin 2)⁆ ^ n)| ≤
    (2 * (commutatorLength g : ℝ) - 1) *
      quasimorphismDefect windingQuasimorphism at hiter
  rw [isHomogeneousQuasimorphism_windingQuasimorphism.2.map_pow,
    windingQuasimorphism_commutator_gen, quasimorphismDefect_windingQuasimorphism,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hiter
  norm_num at hiter
  have hZ : n + 1 ≤ 2 * commutatorLength g := by
    exact_mod_cast (by linarith : (n : ℝ) + 1 ≤ 2 * (commutatorLength g : ℝ))
  change n / 2 + 1 ≤ commutatorLength g; omega

/-- The square `⁅of 0, of 1⁆ ^ 2` in `FreeGroup (Fin 2)` has commutator length `2`. -/
theorem commutatorLength_commutator_gen_sq :
    commutatorLength ⟨⁅of (0 : Fin 2), of (1 : Fin 2)⁆ ^ 2,
      (_root_.commutator _).pow_mem (Subgroup.commutator_mem_commutator trivial trivial) 2⟩ = 2 :=
  by simpa using commutatorLength_commutator_gen_pow (n := 2) (by decide)

/-- The commutator width of `FreeGroup (Fin 2)` is infinite (`⊤`). -/
theorem commutatorWidth_fin_two : commutatorWidth (_root_.FreeGroup (Fin 2)) = ⊤ :=
  ENat.eq_top_iff_forall_ge.mpr fun m ↦ by
    have hcl := commutatorLength_commutator_gen_pow (n := 2 * m + 1) (by omega)
    have hle := le_commutatorWidth ⟨⁅of (0 : Fin 2), of (1 : Fin 2)⁆ ^ (2 * m + 1),
      (_root_.commutator _).pow_mem (Subgroup.commutator_mem_commutator trivial trivial) _⟩
    rw [hcl, show (2 * m + 1) / 2 + 1 = m + 1 by omega] at hle
    exact le_trans (by exact_mod_cast Nat.le_succ m) hle

end

end PaperLib.FreeGroup

namespace PaperLib.Group

open _root_.Group

/-- Negative witness on a nontrivial group: `⁅of 0, of 1⁆ ^ 2` is not a single commutator. -/
theorem exists_not_isCommutatorProduct_one :
    ∃ g : ↥(_root_.commutator (_root_.FreeGroup (Fin 2))),
      ¬ IsCommutatorProduct 1 (g : _root_.FreeGroup (Fin 2)) :=
  ⟨⟨⁅_root_.FreeGroup.of 0, _root_.FreeGroup.of 1⁆ ^ 2, (_root_.commutator _).pow_mem
      (Subgroup.commutator_mem_commutator trivial trivial) 2⟩, fun h1 ↦ by
    have hle := commutatorLength_le_of_isCommutatorProduct h1
    rw [PaperLib.FreeGroup.commutatorLength_commutator_gen_sq] at hle; omega⟩

end PaperLib.Group
