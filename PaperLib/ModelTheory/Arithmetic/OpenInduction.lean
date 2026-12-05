/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Arithmetic.LinearArithmetic

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.RingTheory.GrothendieckRing

/-!
# Shoenfield's Theorems on Open Induction and Linear Arithmetic

Formalizes Shoenfield's (1958) structural theorems for `FirstOrder.Language.linearArithmetic`,
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
elimination of open induction (`models_shoenfieldAlgTheory_iff_openInduction`,
`provable_shoenfieldAlgTheory_iff_openInduction`, `provable_literalInduction_iff_openInduction`),
independence of torsion-freeness and residue indivisibility over open induction, and universal /
$\Pi_1$-completeness plus $\Sigma_1$/$\Pi_1$ decidability of `shoenfieldCompleteTheory`.

## Main results

- `FirstOrder.LinearArithmetic.models_openInductionTheory_of_shoenfieldAlgTheory`,
  `FirstOrder.LinearArithmetic.models_shoenfieldAlgTheory_iff_openInduction`,
  `FirstOrder.LinearArithmetic.models_literalInduction_iff_openInduction`,
  `FirstOrder.LinearArithmetic.provable_shoenfieldAlgTheory_iff_openInduction`,
  `FirstOrder.LinearArithmetic.provable_literalInduction_iff_openInduction`,
  `FirstOrder.LinearArithmetic.provable_openInduction_of_isQF`: semantic and syntactic
  equivalence of `shoenfieldAlgTheory`, `shoenfieldBaseTheory ∪ literalInductionTheory`, and
  `shoenfieldBaseTheory ∪ openInductionTheory`.
- `FirstOrder.LinearArithmetic.not_provable_torsionFreeSentence_of_shoenfieldAlgTheory`,
  `FirstOrder.LinearArithmetic.not_provable_torsionFreeSentence_of_openInduction`,
  `FirstOrder.LinearArithmetic.not_provable_nonDivisibleSentence_of_shoenfieldAlgTheory`,
  `FirstOrder.LinearArithmetic.not_provable_nonDivisibleSentence_of_openInduction`: unprovability
  of torsion-freeness and residue indivisibility sentences over open induction.
- `FirstOrder.LinearArithmetic.models_shoenfieldCompleteTheory_alls_of_isQF`,
  `FirstOrder.LinearArithmetic.provable_shoenfieldCompleteTheory_alls_of_isQF`,
  `FirstOrder.LinearArithmetic.provable_shoenfieldCompleteTheory_alls_iff_models_nat`,
  `FirstOrder.LinearArithmetic.provable_shoenfieldCompleteTheory_of_isPi_one`,
  `FirstOrder.LinearArithmetic.provable_shoenfieldCompleteTheory_iff_models_nat_of_isPi_one`,
  `FirstOrder.LinearArithmetic.provable_shoenfieldCompleteTheory_iff_models_nat_of_isSigma_one`,
  `FirstOrder.LinearArithmetic.provable_or_provable_not_shoenfieldCompleteTheory_of_isPi_one`,
  `FirstOrder.LinearArithmetic.provable_or_provable_not_shoenfieldCompleteTheory_of_isSigma_one`:
  universal and $\Pi_1$-completeness of `shoenfieldCompleteTheory` and syntactic decidability of
  $\Sigma_1$ and $\Pi_1$ sentences.

## References

- J. R. Shoenfield, *Open sentences and the induction axiom*, J. Symbolic Logic **23** (1958),
  no. 1, 7–12, `doi:10.2307/2964452`, `Zbl 0085.24505`.
- A. Berarducci and M. Otero, *A recursive nonstandard model of normal open induction*, J. Symbolic
  Logic **61** (1996), `doi:10.2307/2275813`.
- A. J. Macintyre and D. E. Marker, *Primes and their residue rings in models of open induction*,
  Ann. Pure Appl. Logic **43** (1989), `doi:10.1016/0168-0072(89)90025-0`.

## Tags

model theory, linear arithmetic, open induction, Shoenfield theorem
-/

public section

namespace FirstOrder
namespace LinearArithmetic
open Language Structure BoundedFormula
open scoped FirstOrder

/-! ### 1. Grothendieck Group Embedding and Elimination of Open Induction -/

@[instance_reducible]
private def addCommMonoidOfAlg {M : Type*} [Zero M] [Add M] [LinearArithOps M]
    [CompatibleLinearArithmetic M] (halg : M ⊨ shoenfieldAlgTheory) : AddCommMonoid M :=
  let ⟨hbase, _, hcomm, hassoc, _⟩ := models_shoenfieldAlgTheory_iff.mp halg
  let ⟨_, _, _, ha0, _⟩ := models_shoenfieldBaseTheory_iff.mp hbase
  { add_assoc := hassoc, zero_add := fun x ↦ (hcomm 0 x).trans (ha0 x),
    add_zero := ha0, nsmul := nsmulRec, add_comm := hcomm }

private lemma isCancelAddOfAlg {M : Type*} [Zero M] [Add M] [LinearArithOps M]
    [CompatibleLinearArithmetic M] (halg : M ⊨ shoenfieldAlgTheory) : IsCancelAdd M :=
  let ⟨_, _, hcomm, _, hcancel⟩ := models_shoenfieldAlgTheory_iff.mp halg
  { add_left_cancel := fun a b c h ↦ hcancel a b c h
    add_right_cancel := fun a b c h ↦
      hcancel a b c (by dsimp only at h; rw [hcomm a b, h, hcomm c a]) }

private lemma succ_eq_add_succ_zero {M : Type*} [Zero M] [Add M] [LinearArithOps M]
    [CompatibleLinearArithmetic M] (hbase : M ⊨ shoenfieldBaseTheory) (x : M) :
    LinearArithOps.succ x = x + LinearArithOps.succ 0 := by
  obtain ⟨_, _, _, ha0, has⟩ := models_shoenfieldBaseTheory_iff.mp hbase; rw [has, ha0]

private lemma add_eq_zero_iff_of_alg {M : Type*} [Zero M] [Add M] [LinearArithOps M]
    [CompatibleLinearArithmetic M] (halg : M ⊨ shoenfieldAlgTheory) {a b : M} :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  obtain ⟨hbase, hsp, _, hassoc, _⟩ := models_shoenfieldAlgTheory_iff.mp halg
  obtain ⟨h0s, _, _, ha0, _⟩ := models_shoenfieldBaseTheory_iff.mp hbase
  refine ⟨fun hab ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, ha0]⟩
  have hb0 : b = 0 := by
    by_contra hb
    have h1 : LinearArithOps.succ (a + LinearArithOps.pred b) = a + b := by
      rw [succ_eq_add_succ_zero hbase, hassoc, ← succ_eq_add_succ_zero hbase, ← hsp b hb]
    exact h0s _ (hab.symm.trans h1.symm)
  exact ⟨by rwa [hb0, ha0] at hab, hb0⟩

private lemma natAbs_zsmul_eq_zero {A : Type*} [AddCommGroup A] {z : ℤ} {a : A}
    (hz : z • a = 0) : (z.natAbs : ℤ) • a = 0 := by
  rcases Int.natAbs_eq z with h | h
  · rwa [← h]
  · have : (z.natAbs : ℤ) = -z := by omega
    rw [this, neg_zsmul, hz, neg_zero]

section AlgGroupHelpers
variable {M : Type*} [AddCommMonoid M] [LinearArithOps M] [CompatibleLinearArithmetic M]

private lemma succ_iterate_eq_add_nsmul (halg : M ⊨ shoenfieldAlgTheory) (n : ℕ) (x : M) :
    (LinearArithOps.succ)^[n] x = x + n • LinearArithOps.succ (0 : M) := by
  have hbase := (models_shoenfieldAlgTheory_iff.mp halg).1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, succ_eq_add_succ_zero hbase, add_assoc, ← succ_nsmul]

private lemma nsmul_succ_zero_ne_zero (halg : M ⊨ shoenfieldAlgTheory) {m : ℕ} (hm : 0 < m) :
    m • LinearArithOps.succ (0 : M) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨hbase, _⟩ := models_shoenfieldAlgTheory_iff.mp halg
  rw [succ_nsmul, ← succ_eq_add_succ_zero hbase]
  exact ((models_shoenfieldBaseTheory_iff.mp hbase).1 _).symm

private lemma pred_iterate_add_nsmul (halg : M ⊨ shoenfieldAlgTheory) {x₀ : M}
    (hx₀ : ∀ n : ℕ, x₀ ≠ n • LinearArithOps.succ (0 : M)) (a : ℕ) :
    (LinearArithOps.pred)^[a] x₀ + a • LinearArithOps.succ (0 : M) = x₀ := by
  obtain ⟨hbase, hsp, _, _, _⟩ := models_shoenfieldAlgTheory_iff.mp halg
  induction a with
  | zero => simp
  | succ a ih =>
    have hne : (LinearArithOps.pred)^[a] x₀ ≠ 0 := fun h0 ↦ hx₀ a (by rw [← ih, h0, zero_add])
    have hstep : (LinearArithOps.pred)^[a] x₀ =
        (LinearArithOps.pred)^[a + 1] x₀ + LinearArithOps.succ 0 := by
      rw [Function.iterate_succ_apply', ← succ_eq_add_succ_zero hbase, ← hsp _ hne]
    rw [succ_nsmul', ← add_assoc, ← hstep, ih]

variable [IsCancelAdd M]

private lemma zsmul_oneG_eq_zero_iff (halg : M ⊨ shoenfieldAlgTheory) (z : ℤ) :
    z • Algebra.GrothendieckAddGroup.of (LinearArithOps.succ (0 : M)) = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by simp [hz]⟩
  by_contra hne
  have h1 := natAbs_zsmul_eq_zero hz
  rw [natCast_zsmul, ← map_nsmul, ← map_zero Algebra.GrothendieckAddGroup.of] at h1
  exact nsmul_succ_zero_ne_zero halg (Int.natAbs_pos.mpr hne)
    (Algebra.GrothendieckAddGroup.of_injective h1)

private lemma eventually_ne_of_zsmul_step {G : Type*} [AddCommGroup G] {oneG : G}
    (honeG : ∀ z : ℤ, z • oneG = 0 ↔ z = 0) {B : ℕ} {P : ℕ → Prop} {s : ℤ} (hs : s ≠ 0)
    (hstep : ∀ ⦃n₁ n₂ : ℕ⦄, B ≤ n₁ → B ≤ n₂ → P n₁ → P n₂ → (s * ((n₁ : ℤ) - n₂)) • oneG = 0) :
    ∃ B' ≥ B, ∀ n ≥ B', ¬ P n := by
  by_cases h : ∃ n₀ ≥ B, P n₀
  · obtain ⟨n₀, hn₀B, hn₀⟩ := h; refine ⟨n₀ + 1, by omega, fun n hn hPn ↦ ?_⟩
    have := mul_eq_zero.mp ((honeG _).mp (hstep (by omega) hn₀B hPn hn₀)); omega
  · exact ⟨B, le_rfl, fun n hn hPn ↦ h ⟨n, hn, hPn⟩⟩

private lemma term_affine_along_orbit (halg : M ⊨ shoenfieldAlgTheory) {r : ℕ} (xs : Fin r → M)
    {x₀ : M} {orbit : ℤ → M}
    (horbG : ∀ z : ℤ, Algebra.GrothendieckAddGroup.of (orbit z) =
      Algebra.GrothendieckAddGroup.of x₀ +
        z • Algebra.GrothendieckAddGroup.of (LinearArithOps.succ (0 : M)))
    (t : linearArithmetic.Term (Empty ⊕ Fin (r + 1))) :
    ∃ (m B : ℕ) (c : Algebra.GrothendieckAddGroup M),
      let oneM := LinearArithOps.succ (0 : M)
      let oneG := Algebra.GrothendieckAddGroup.of oneM
      (∀ n ≥ B, Algebra.GrothendieckAddGroup.of
        (t.realize (Sum.elim Empty.elim (Fin.snoc xs (n • oneM)))) =
          c + ((m * n : ℕ) : ℤ) • oneG) ∧
      (∀ n ≥ B, Algebra.GrothendieckAddGroup.of
        (t.realize (Sum.elim Empty.elim (Fin.snoc xs (orbit (-(n : ℤ)))))) =
          c + m • Algebra.GrothendieckAddGroup.of x₀ - ((m * n : ℕ) : ℤ) • oneG) ∧
      (m = 0 → ∀ n ≥ B,
        t.realize (Sum.elim Empty.elim (Fin.snoc xs (n • oneM))) =
          t.realize (Sum.elim Empty.elim (Fin.snoc xs (orbit (-(n : ℤ)))))) := by
  obtain ⟨hbase, hsp, _, _, _⟩ := models_shoenfieldAlgTheory_iff.mp halg
  let ι : M →+ Algebra.GrothendieckAddGroup M := Algebra.GrothendieckAddGroup.of
  have hι : Function.Injective ι := Algebra.GrothendieckAddGroup.of_injective
  let oneM : M := LinearArithOps.succ 0; let oneG := ι oneM
  have honeG := zsmul_oneG_eq_zero_iff halg
  induction t with
  | var a =>
    rcases a with e | i
    · exact e.elim
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · refine ⟨1, 0, 0, fun n _ ↦ ?_, fun n _ ↦ ?_, fun h _ _ ↦ absurd h one_ne_zero⟩
        · simp [map_nsmul]
        · simpa [neg_zsmul, sub_eq_add_neg] using horbG (-(n : ℤ))
      · refine ⟨0, 0, ι (xs j), fun n _ ↦ ?_, fun n _ ↦ ?_, fun _ _ _ ↦ by simp⟩
        · simp [ι]
        · simp [ι]
  | func sym ts ih =>
    cases sym with
    | zero =>
      refine ⟨0, 0, 0, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ _ ↦ by simp [Term.realize]⟩
      · simp [Term.realize]
      · simp [Term.realize]
    | succ =>
      obtain ⟨m, B, c, hst, horb, heq⟩ := ih 0
      refine ⟨m, B, c + oneG, fun n hn ↦ ?_, fun n hn ↦ ?_, fun hm n hn ↦ ?_⟩
      · simp only [Term.realize, CompatibleLinearArithmetic.funMap_succ]
        rw [succ_eq_add_succ_zero hbase, map_add, hst n hn]
        change c + ((m * n : ℕ) : ℤ) • oneG + oneG = c + oneG + ((m * n : ℕ) : ℤ) • oneG
        abel
      · simp only [Term.realize, CompatibleLinearArithmetic.funMap_succ]
        rw [succ_eq_add_succ_zero hbase, map_add, horb n hn]
        change c + m • ι x₀ - ((m * n : ℕ) : ℤ) • oneG + oneG =
          c + oneG + m • ι x₀ - ((m * n : ℕ) : ℤ) • oneG
        abel
      · simp only [Term.realize, CompatibleLinearArithmetic.funMap_succ]
        exact congrArg LinearArithOps.succ (heq hm n hn)
    | add =>
      obtain ⟨m₁, B₁, c₁, hst₁, horb₁, heq₁⟩ := ih 0
      obtain ⟨m₂, B₂, c₂, hst₂, horb₂, heq₂⟩ := ih 1
      refine ⟨m₁ + m₂, max B₁ B₂, c₁ + c₂, fun n hn ↦ ?_, fun n hn ↦ ?_, fun hm n hn ↦ ?_⟩
      · have hn₁ : B₁ ≤ n := le_trans (le_max_left _ _) hn
        have hn₂ : B₂ ≤ n := le_trans (le_max_right _ _) hn
        simp only [Term.realize, CompatibleLinearArithmetic.funMap_add]
        rw [map_add, hst₁ n hn₁, hst₂ n hn₂, add_mul, Nat.cast_add, add_zsmul]
        abel
      · have hn₁ : B₁ ≤ n := le_trans (le_max_left _ _) hn
        have hn₂ : B₂ ≤ n := le_trans (le_max_right _ _) hn
        simp only [Term.realize, CompatibleLinearArithmetic.funMap_add]
        rw [map_add, horb₁ n hn₁, horb₂ n hn₂, add_nsmul, add_mul, Nat.cast_add, add_zsmul]
        abel
      · have hn₁ : B₁ ≤ n := le_trans (le_max_left _ _) hn
        have hn₂ : B₂ ≤ n := le_trans (le_max_right _ _) hn
        obtain ⟨hm₁, hm₂⟩ := Nat.add_eq_zero_iff.mp hm
        simp only [Term.realize, CompatibleLinearArithmetic.funMap_add]
        rw [heq₁ hm₁ n hn₁, heq₂ hm₂ n hn₂]
    | pred =>
      obtain ⟨m, B, c, hst, horb, heq⟩ := ih 0
      let u_st (n : ℕ) : M := (ts 0).realize (Sum.elim Empty.elim (Fin.snoc xs (n • oneM)))
      let u_orb (n : ℕ) : M :=
        (ts 0).realize (Sum.elim Empty.elim (Fin.snoc xs (orbit (-(n : ℤ)))))
      by_cases hm : m = 0
      · have hconst (n : ℕ) (hn : B ≤ n) : u_st n = u_st B := hι (by
          have h1 := hst n hn; have h2 := hst B le_rfl
          simp only [hm, zero_mul, Nat.cast_zero, zero_zsmul, add_zero] at h1 h2
          exact h1.trans h2.symm)
        refine ⟨0, B, ι (LinearArithOps.pred (u_st B)), fun n hn ↦ ?_, fun n hn ↦ ?_,
          fun _ n hn ↦ ?_⟩
        · simp only [Term.realize, CompatibleLinearArithmetic.funMap_pred]
          change ι (LinearArithOps.pred (u_st n)) = _
          rw [hconst n hn]; simp
        · simp only [Term.realize, CompatibleLinearArithmetic.funMap_pred]
          change ι (LinearArithOps.pred (u_orb n)) = _
          have h_eq : u_st n = u_orb n := heq hm n hn
          rw [← h_eq, hconst n hn]; simp
        · simp only [Term.realize, CompatibleLinearArithmetic.funMap_pred]
          exact congrArg LinearArithOps.pred (heq hm n hn)
      · have hpred_G (x : M) (hx : x ≠ 0) : ι (LinearArithOps.pred x) = ι x - oneG := by
          have hxp : x = LinearArithOps.pred x + oneM := by
            rw [← succ_eq_add_succ_zero hbase, ← hsp x hx]
          exact eq_sub_of_add_eq (by rw [← map_add, ← hxp])
        have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
        obtain ⟨B₁, hB₁, hu_st⟩ := eventually_ne_of_zsmul_step honeG hmZ (B := B)
          (P := fun n ↦ u_st n = 0) fun n₁ n₂ hn₁ hn₂ h₁ h₂ ↦ by
            have e₁ := hst n₁ hn₁; have e₂ := hst n₂ hn₂
            have h₁' : (ts 0).realize (Sum.elim Empty.elim (Fin.snoc xs (n₁ • oneM))) = 0 := h₁
            have h₂' : (ts 0).realize (Sum.elim Empty.elim (Fin.snoc xs (n₂ • oneM))) = 0 := h₂
            rw [h₁', map_zero] at e₁; rw [h₂', map_zero] at e₂
            have hlin : (m : ℤ) * ((n₁ : ℤ) - n₂) =
                ((m * n₁ : ℕ) : ℤ) - ((m * n₂ : ℕ) : ℤ) := by push_cast; ring
            rw [hlin, sub_zsmul]
            have hd : (c + ((m * n₁ : ℕ) : ℤ) • oneG) - (c + ((m * n₂ : ℕ) : ℤ) • oneG) =
                0 := by
              rw [← e₁, ← e₂, sub_self]
            convert hd using 1; abel
        obtain ⟨B₂, hB₂, hu_orb⟩ := eventually_ne_of_zsmul_step honeG hmZ (B := B)
          (P := fun n ↦ u_orb n = 0) fun n₁ n₂ hn₁ hn₂ h₁ h₂ ↦ by
            have e₁ := horb n₁ hn₁; have e₂ := horb n₂ hn₂
            have h₁' : (ts 0).realize
                (Sum.elim Empty.elim (Fin.snoc xs (orbit (-(n₁ : ℤ))))) = 0 := h₁
            have h₂' : (ts 0).realize
                (Sum.elim Empty.elim (Fin.snoc xs (orbit (-(n₂ : ℤ))))) = 0 := h₂
            rw [h₁', map_zero] at e₁; rw [h₂', map_zero] at e₂
            have hlin : (m : ℤ) * ((n₁ : ℤ) - n₂) =
                ((m * n₁ : ℕ) : ℤ) - ((m * n₂ : ℕ) : ℤ) := by push_cast; ring
            rw [hlin, sub_zsmul]
            have hd : (c + m • ι x₀ - ((m * n₂ : ℕ) : ℤ) • oneG) -
                (c + m • ι x₀ - ((m * n₁ : ℕ) : ℤ) • oneG) = 0 := by
              rw [← e₂, ← e₁, sub_self]
            convert hd using 1; abel
        refine ⟨m, max B₁ B₂, c - oneG, fun n hn ↦ ?_, fun n hn ↦ ?_, fun h0 ↦ absurd h0 hm⟩
        · have hnB : B ≤ n := le_trans hB₁ (le_trans (le_max_left _ _) hn)
          have hnz : u_st n ≠ 0 := hu_st n (le_trans (le_max_left _ _) hn)
          simp only [Term.realize, CompatibleLinearArithmetic.funMap_pred]
          change ι (LinearArithOps.pred (u_st n)) = _
          rw [hpred_G _ hnz, hst n hnB]; abel
        · have hnB : B ≤ n := le_trans hB₂ (le_trans (le_max_right _ _) hn)
          have hnz : u_orb n ≠ 0 := hu_orb n (le_trans (le_max_right _ _) hn)
          simp only [Term.realize, CompatibleLinearArithmetic.funMap_pred]
          change ι (LinearArithOps.pred (u_orb n)) = _
          rw [hpred_G _ hnz, horb n hnB]; abel

private theorem models_openInduction_aux (halg : M ⊨ shoenfieldAlgTheory) :
    M ⊨ openInductionTheory := by
  simp only [Theory.model_iff, mem_openInductionTheory_iff]
  rintro _ ⟨r, φ, hφ, rfl⟩
  rw [realize_inductionSentence]
  intro xs ⟨h0, hstep⟩ x₀
  by_contra hnot
  obtain ⟨hbase, _, _, _, _⟩ := models_shoenfieldAlgTheory_iff.mp halg
  let ι : M →+ Algebra.GrothendieckAddGroup M := Algebra.GrothendieckAddGroup.of
  have hι : Function.Injective ι := Algebra.GrothendieckAddGroup.of_injective
  let oneM : M := LinearArithOps.succ 0
  let oneG : Algebra.GrothendieckAddGroup M := ι oneM
  have hnat (n : ℕ) : φ.Realize Empty.elim (Fin.snoc xs (n • oneM)) := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [succ_nsmul, ← succ_eq_add_succ_zero hbase]
      exact hstep _ ih
  have hx₀_ne (n : ℕ) : x₀ ≠ n • oneM := fun h ↦ hnot (h ▸ hnat n)
  let orbit : ℤ → M
    | (n : ℕ) => x₀ + n • oneM
    | -(n + 1 : ℕ) => (LinearArithOps.pred)^[n + 1] x₀
  have horb0 : orbit 0 = x₀ := by change x₀ + 0 • oneM = x₀; simp
  have horbG (z : ℤ) : ι (orbit z) = ι x₀ + z • oneG := by
    cases z with
    | ofNat n =>
      change ι (x₀ + n • oneM) = ι x₀ + (n : ℤ) • ι oneM
      rw [map_add, map_nsmul, natCast_zsmul]
    | negSucc a =>
      have hpred := congrArg ι (pred_iterate_add_nsmul halg hx₀_ne (a + 1))
      rw [map_add, map_nsmul, ← natCast_zsmul] at hpred
      change ι ((LinearArithOps.pred)^[a + 1] x₀) = ι x₀ + Int.negSucc a • oneG
      rw [Int.negSucc_eq, neg_zsmul, ← sub_eq_add_neg]
      exact eq_sub_of_add_eq (by push_cast at hpred; exact hpred)
  have horb_step (z : ℤ) : orbit (z + 1) = LinearArithOps.succ (orbit z) := hι (by
    rw [succ_eq_add_succ_zero hbase, map_add, horbG, horbG, add_zsmul, one_zsmul, add_assoc])
  have honeG := zsmul_oneG_eq_zero_iff halg
  have hqf_stab : ∀ {ψ : linearArithmetic.BoundedFormula Empty (r + 1)}, ψ.IsQF →
      ∃ N : ℕ, ∀ n ≥ N,
        (ψ.Realize Empty.elim (Fin.snoc xs (n • oneM)) ↔
          ψ.Realize Empty.elim (Fin.snoc xs (orbit (-(n : ℤ))))) := by
    intro ψ hψ
    induction hψ with
    | falsum => exact ⟨0, fun _ _ ↦ Iff.rfl⟩
    | imp _ _ ih₁ ih₂ =>
      obtain ⟨N₁, hN₁⟩ := ih₁
      obtain ⟨N₂, hN₂⟩ := ih₂
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      exact imp_congr (hN₁ n (le_trans (le_max_left _ _) hn))
        (hN₂ n (le_trans (le_max_right _ _) hn))
    | of_isAtomic ha =>
      cases ha with
      | rel R _ => exact R.elim
      | equal t₁ t₂ =>
        obtain ⟨m₁, B₁, c₁, hst₁, horb₁, _⟩ := term_affine_along_orbit halg xs horbG t₁
        obtain ⟨m₂, B₂, c₂, hst₂, horb₂, _⟩ := term_affine_along_orbit halg xs horbG t₂
        let B := max B₁ B₂
        by_cases hm : m₁ = m₂
        · refine ⟨B, fun n hn ↦ ?_⟩
          have hn₁ : B₁ ≤ n := le_trans (le_max_left _ _) hn
          have hn₂ : B₂ ≤ n := le_trans (le_max_right _ _) hn
          simp only [BoundedFormula.realize_bdEqual]
          have h1 : t₁.realize (Sum.elim Empty.elim (Fin.snoc xs (n • oneM))) =
              t₂.realize (Sum.elim Empty.elim (Fin.snoc xs (n • oneM))) ↔ c₁ = c₂ := by
            rw [← hι.eq_iff, hst₁ n hn₁, hst₂ n hn₂, hm, add_right_cancel_iff]
          have h2 : t₁.realize (Sum.elim Empty.elim (Fin.snoc xs (orbit (-(n : ℤ))))) =
              t₂.realize (Sum.elim Empty.elim (Fin.snoc xs (orbit (-(n : ℤ))))) ↔
                c₁ = c₂ := by
            rw [← hι.eq_iff, horb₁ n hn₁, horb₂ n hn₂, hm, sub_left_inj, add_right_cancel_iff]
          exact h1.trans h2.symm
        · have hmZ : (m₁ : ℤ) - m₂ ≠ 0 := by omega
          let u₁ (n : ℕ) := t₁.realize (Sum.elim Empty.elim (Fin.snoc xs (n • oneM)))
          let u₂ (n : ℕ) := t₂.realize (Sum.elim Empty.elim (Fin.snoc xs (n • oneM)))
          let v₁ (n : ℕ) := t₁.realize (Sum.elim Empty.elim (Fin.snoc xs (orbit (-(n : ℤ)))))
          let v₂ (n : ℕ) := t₂.realize (Sum.elim Empty.elim (Fin.snoc xs (orbit (-(n : ℤ)))))
          obtain ⟨N₁, _, hN₁⟩ := eventually_ne_of_zsmul_step honeG hmZ (B := B)
            (P := fun n ↦ u₁ n = u₂ n) fun n₁ n₂ hn₁ hn₂ e₁ e₂ ↦ by
              have hn₁a := le_trans (le_max_left _ _) hn₁
              have hn₁b := le_trans (le_max_right _ _) hn₁
              have hn₂a := le_trans (le_max_left _ _) hn₂
              have hn₂b := le_trans (le_max_right _ _) hn₂
              have g₁ := (congrArg ι e₁).symm.trans (hst₁ n₁ hn₁a)
              have g₁' := g₁.symm.trans (hst₂ n₁ hn₁b)
              have g₂ := (congrArg ι e₂).symm.trans (hst₁ n₂ hn₂a)
              have g₂' := g₂.symm.trans (hst₂ n₂ hn₂b)
              have hlin : ((m₁ : ℤ) - m₂) * ((n₁ : ℤ) - n₂) =
                  ((m₁ * n₁ : ℕ) : ℤ) - ((m₂ * n₁ : ℕ) : ℤ) -
                    (((m₁ * n₂ : ℕ) : ℤ) - ((m₂ * n₂ : ℕ) : ℤ)) := by push_cast; ring
              rw [hlin, sub_zsmul, sub_zsmul, sub_zsmul]
              have hd : (c₁ + ((m₁ * n₁ : ℕ) : ℤ) • oneG) -
                    (c₂ + ((m₂ * n₁ : ℕ) : ℤ) • oneG) -
                    ((c₁ + ((m₁ * n₂ : ℕ) : ℤ) • oneG) -
                      (c₂ + ((m₂ * n₂ : ℕ) : ℤ) • oneG)) = 0 := by
                rw [g₁', g₂', sub_self, sub_self, sub_self]
              convert hd using 1; abel
          obtain ⟨N₂, _, hN₂⟩ := eventually_ne_of_zsmul_step honeG hmZ (B := B)
            (P := fun n ↦ v₁ n = v₂ n) fun n₁ n₂ hn₁ hn₂ e₁ e₂ ↦ by
              have hn₁a := le_trans (le_max_left _ _) hn₁
              have hn₁b := le_trans (le_max_right _ _) hn₁
              have hn₂a := le_trans (le_max_left _ _) hn₂
              have hn₂b := le_trans (le_max_right _ _) hn₂
              have g₁ := (congrArg ι e₁).symm.trans (horb₁ n₁ hn₁a)
              have g₁' := g₁.symm.trans (horb₂ n₁ hn₁b)
              have g₂ := (congrArg ι e₂).symm.trans (horb₁ n₂ hn₂a)
              have g₂' := g₂.symm.trans (horb₂ n₂ hn₂b)
              have hlin : ((m₁ : ℤ) - m₂) * ((n₁ : ℤ) - n₂) =
                  ((m₁ * n₁ : ℕ) : ℤ) - ((m₂ * n₁ : ℕ) : ℤ) -
                    (((m₁ * n₂ : ℕ) : ℤ) - ((m₂ * n₂ : ℕ) : ℤ)) := by push_cast; ring
              rw [hlin, sub_zsmul, sub_zsmul, sub_zsmul]
              have hd : (c₁ + m₁ • ι x₀ - ((m₁ * n₂ : ℕ) : ℤ) • oneG) -
                    (c₂ + m₂ • ι x₀ - ((m₂ * n₂ : ℕ) : ℤ) • oneG) -
                    ((c₁ + m₁ • ι x₀ - ((m₁ * n₁ : ℕ) : ℤ) • oneG) -
                      (c₂ + m₂ • ι x₀ - ((m₂ * n₁ : ℕ) : ℤ) • oneG)) = 0 := by
                rw [g₂', g₁', sub_self, sub_self, sub_self]
              convert hd using 1; abel
          refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
          simp only [BoundedFormula.realize_bdEqual]
          exact iff_of_false (hN₁ n (le_trans (le_max_left _ _) hn))
            (hN₂ n (le_trans (le_max_right _ _) hn))
  obtain ⟨N, hN⟩ := hqf_stab hφ
  have h_negN : φ.Realize Empty.elim (Fin.snoc xs (orbit (-(N : ℤ)))) :=
    (hN N le_rfl).mp (hnat N)
  have hwalk : ∀ k ≤ N, φ.Realize Empty.elim (Fin.snoc xs (orbit (-(N : ℤ) + (k : ℤ)))) := by
    intro k hk
    induction k with
    | zero => simpa using h_negN
    | succ k ih =>
      have hk' : k ≤ N := Nat.le_of_succ_le hk
      rw [Nat.cast_succ, ← add_assoc, horb_step]
      exact hstep _ (ih hk')
  have h_zero : φ.Realize Empty.elim (Fin.snoc xs (orbit 0)) := by
    simpa using hwalk N le_rfl
  rw [horb0] at h_zero
  exact hnot h_zero

end AlgGroupHelpers

/-- Every compatible model of `shoenfieldAlgTheory` satisfies `openInductionTheory`. -/
theorem models_openInductionTheory_of_shoenfieldAlgTheory {M : Type*} [Zero M] [Add M]
    [LinearArithOps M] [CompatibleLinearArithmetic M] (halg : M ⊨ shoenfieldAlgTheory) :
    M ⊨ openInductionTheory :=
  @models_openInduction_aux M (addCommMonoidOfAlg halg) _ _ (isCancelAddOfAlg halg) halg

private lemma literal_subset_open : literalInductionTheory ⊆ openInductionTheory := fun _ h ↦ by
  obtain ⟨k, φ, hφ, rfl⟩ := mem_literalInductionTheory_iff.mp h
  exact mem_openInductionTheory_iff.mpr ⟨k, φ, hφ.isQF, rfl⟩

/-- Semantic equivalence of `shoenfieldAlgTheory` and
`shoenfieldBaseTheory ∪ openInductionTheory`. -/
theorem models_shoenfieldAlgTheory_iff_openInduction {M : Type*} [Zero M] [Add M]
    [LinearArithOps M] [CompatibleLinearArithmetic M] :
    M ⊨ shoenfieldAlgTheory ↔ M ⊨ (shoenfieldBaseTheory ∪ openInductionTheory) := by
  rw [Theory.model_union_iff]
  exact ⟨fun h ↦ ⟨Theory.Model.mono h shoenfieldBaseTheory_subset_alg,
    models_openInductionTheory_of_shoenfieldAlgTheory h⟩, fun ⟨hb, ho⟩ ↦
      models_shoenfieldAlgTheory_of_literalInduction hb (Theory.Model.mono ho literal_subset_open)⟩

/-- Semantic equivalence of literal induction and open induction over `shoenfieldBaseTheory`. -/
theorem models_literalInduction_iff_openInduction {M : Type*} [Zero M] [Add M]
    [LinearArithOps M] [CompatibleLinearArithmetic M] :
    M ⊨ (shoenfieldBaseTheory ∪ literalInductionTheory) ↔
      M ⊨ (shoenfieldBaseTheory ∪ openInductionTheory) := by
  rw [← models_shoenfieldAlgTheory_iff_openInduction, Theory.model_union_iff]
  exact ⟨fun ⟨hb, hl⟩ ↦ models_shoenfieldAlgTheory_of_literalInduction hb hl, fun halg ↦
    ⟨Theory.Model.mono halg shoenfieldBaseTheory_subset_alg,
      Theory.Model.mono (models_openInductionTheory_of_shoenfieldAlgTheory halg)
        literal_subset_open⟩⟩

private lemma provable_of_models_imp {T₁ T₂ : linearArithmetic.Theory}
    (himp : ∀ (M : Type) [Zero M] [Add M] [LinearArithOps M] [CompatibleLinearArithmetic M],
      M ⊨ T₂ → M ⊨ T₁)
    {σ : linearArithmetic.Sentence} (h : Theory.Provable T₁ σ) : Theory.Provable T₂ σ :=
  provable_of_forall_compatible fun M _ _ _ _ _ hM ↦ by
    have hT₁ : M ⊨ T₁ := himp M hM
    exact Theory.models_sentence_iff.mp ((Theory.provable_iff_models T₁ σ).mp h)
      (Theory.ModelType.of T₁ M)

/-- Shoenfield's elimination of open induction: `shoenfieldAlgTheory` and
`shoenfieldBaseTheory ∪ openInductionTheory` prove the exact same sentences. -/
theorem provable_shoenfieldAlgTheory_iff_openInduction (σ : linearArithmetic.Sentence) :
    Theory.Provable shoenfieldAlgTheory σ ↔
      Theory.Provable (shoenfieldBaseTheory ∪ openInductionTheory) σ :=
  ⟨provable_of_models_imp fun _ _ _ _ _ ↦ models_shoenfieldAlgTheory_iff_openInduction.mpr,
   provable_of_models_imp fun _ _ _ _ _ ↦ models_shoenfieldAlgTheory_iff_openInduction.mp⟩

/-- Over `shoenfieldBaseTheory`, literal induction and open induction prove the same sentences. -/
theorem provable_literalInduction_iff_openInduction (σ : linearArithmetic.Sentence) :
    Theory.Provable (shoenfieldBaseTheory ∪ literalInductionTheory) σ ↔
      Theory.Provable (shoenfieldBaseTheory ∪ openInductionTheory) σ :=
  ⟨provable_of_models_imp fun _ _ _ _ _ ↦ models_literalInduction_iff_openInduction.mpr,
   provable_of_models_imp fun _ _ _ _ _ ↦ models_literalInduction_iff_openInduction.mp⟩

/-- Every quantifier-free parametric induction instance is provable in `shoenfieldAlgTheory`. -/
theorem provable_openInduction_of_isQF {k : ℕ} {φ : linearArithmetic.BoundedFormula Empty (k + 1)}
    (hφ : φ.IsQF) : Theory.Provable shoenfieldAlgTheory (inductionSentence φ) :=
  provable_of_forall_compatible fun _ _ _ _ _ _ hM ↦
    (models_openInductionTheory_of_shoenfieldAlgTheory hM).realize_of_mem _
      (mem_openInductionTheory_iff.mpr ⟨k, φ, hφ, rfl⟩)

/-- Unprovability of `torsionFreeSentence m` (`2 ≤ m`) in `shoenfieldAlgTheory`. -/
theorem not_provable_torsionFreeSentence_of_shoenfieldAlgTheory {m : ℕ} (hm : 2 ≤ m) :
    ¬ Theory.Provable shoenfieldAlgTheory (torsionFreeSentence m) := fun h ↦ by
  have hne : Nonempty (TorsionCountermodel m) := ⟨0⟩
  have hmod : TorsionCountermodel m ⊨ shoenfieldAlgTheory :=
    models_shoenfieldAlgTheory_torsionCountermodel m
  exact not_models_torsionFreeSentence_torsionCountermodel hm
    (Theory.models_sentence_iff.mp ((Theory.provable_iff_models _ _).mp h)
      (Theory.ModelType.of shoenfieldAlgTheory (TorsionCountermodel m)))

/-- Unprovability of `torsionFreeSentence m` (`2 ≤ m`) from `shoenfieldBaseTheory` and open
induction. -/
theorem not_provable_torsionFreeSentence_of_openInduction {m : ℕ} (hm : 2 ≤ m) :
    ¬ Theory.Provable (shoenfieldBaseTheory ∪ openInductionTheory) (torsionFreeSentence m) := by
  rw [← provable_shoenfieldAlgTheory_iff_openInduction]
  exact not_provable_torsionFreeSentence_of_shoenfieldAlgTheory hm

/-- Unprovability of `nonDivisibleSentence m n` (`0 < n < m`) in `shoenfieldAlgTheory`. -/
theorem not_provable_nonDivisibleSentence_of_shoenfieldAlgTheory {m n : ℕ}
    (hn : 0 < n) (hnm : n < m) :
    ¬ Theory.Provable shoenfieldAlgTheory (nonDivisibleSentence m n) := fun h ↦ by
  have hne : Nonempty DivisibleCountermodel := ⟨0⟩
  have hmod : DivisibleCountermodel ⊨ shoenfieldAlgTheory :=
    models_shoenfieldAlgTheory_divisibleCountermodel
  exact not_models_nonDivisibleSentence_divisibleCountermodel hn hnm
    (Theory.models_sentence_iff.mp ((Theory.provable_iff_models _ _).mp h)
      (Theory.ModelType.of shoenfieldAlgTheory DivisibleCountermodel))

/-- Unprovability of `nonDivisibleSentence m n` (`0 < n < m`) from `shoenfieldBaseTheory` and open
induction. -/
theorem not_provable_nonDivisibleSentence_of_openInduction {m n : ℕ}
    (hn : 0 < n) (hnm : n < m) :
    ¬ Theory.Provable (shoenfieldBaseTheory ∪ openInductionTheory)
      (nonDivisibleSentence m n) := by
  rw [← provable_shoenfieldAlgTheory_iff_openInduction]
  exact not_provable_nonDivisibleSentence_of_shoenfieldAlgTheory hn hnm

/-! ### 2. Universal Completeness and Decidability of `shoenfieldCompleteTheory` -/

private lemma stepBound_spec {s : ℕ} (u : Fin s → ℚ) (i₀ : Fin s) :
    ∀ (M : List (Fin s → ℚ)), (∀ α ∈ M, α ⬝ᵥ u ≠ 0) →
      ∃ t : ℚ, 0 < t ∧ ∀ α ∈ M, |α i₀| * t < |α ⬝ᵥ u|
  | [], _ => ⟨1, zero_lt_one, by simp⟩
  | α :: rest, hne => by
    obtain ⟨t₁, ht₁, hrest⟩ := stepBound_spec u i₀ rest fun β hβ ↦ hne β (.tail _ hβ)
    have hα : 0 < |α ⬝ᵥ u| := abs_pos.mpr (hne α (.head _))
    have hden : (0 : ℚ) < 2 * (|α i₀| + 1) := by positivity
    let t₂ : ℚ := |α ⬝ᵥ u| / (2 * (|α i₀| + 1))
    have ht : 0 < min t₁ t₂ := lt_min ht₁ (div_pos hα hden)
    refine ⟨min t₁ t₂, ht, fun β hβ ↦ ?_⟩
    rcases List.mem_cons.mp hβ with rfl | hβ'
    · have hmul := (mul_le_mul_of_nonneg_left (min_le_right t₁ t₂) hden.le).trans_eq
        (mul_div_cancel₀ _ hden.ne')
      nlinarith [abs_nonneg (β i₀)]
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)).trans_lt (hrest β hβ')

private lemma avoid_hyperplanes {s : ℕ} (P : List (Fin s → ℚ)) (u₀ : Fin s → ℚ)
    (hP : ∀ α ∈ P, 0 < α ⬝ᵥ u₀) : ∀ (L : List (Fin s → ℚ)), (∀ δ ∈ L, δ ≠ 0) →
      ∃ u : Fin s → ℚ, (∀ α ∈ P, 0 < α ⬝ᵥ u) ∧ (∀ δ ∈ L, δ ⬝ᵥ u ≠ 0)
  | [], _ => ⟨u₀, hP, by simp⟩
  | δ :: L, hL => by
    obtain ⟨u, huP, huL⟩ := avoid_hyperplanes P u₀ hP L fun γ hγ ↦ hL γ (.tail _ hγ)
    by_cases hδu : δ ⬝ᵥ u ≠ 0
    · exact ⟨u, huP, List.forall_mem_cons.mpr ⟨hδu, huL⟩⟩
    · push Not at hδu; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (hL δ (.head _))
      obtain ⟨t, ht, hbound⟩ := stepBound_spec u i₀ (P ++ L) fun α hα ↦
        (List.mem_append.mp hα).elim (fun h ↦ (huP α h).ne') (huL α)
      refine ⟨u + Pi.single i₀ t, fun α hα ↦ ?_, List.forall_mem_cons.mpr ⟨?_, fun γ hγ ↦ ?_⟩⟩
      · have hb := hbound α (List.mem_append_left _ hα); rw [abs_of_pos (huP α hα)] at hb
        have habs : |α i₀ * t| = |α i₀| * t := by rw [abs_mul, abs_of_pos ht]
        rw [dotProduct_add, dotProduct_single]; linarith [neg_abs_le (α i₀ * t)]
      · rw [dotProduct_add, dotProduct_single, hδu, zero_add]; exact mul_ne_zero hi₀ ht.ne'
      · have hb := hbound γ (List.mem_append_right _ hγ)
        rw [dotProduct_add, dotProduct_single]; intro h0
        have heq : |γ ⬝ᵥ u| = |γ i₀| * t := by
          rw [congrArg abs (eq_neg_of_add_eq_zero_left h0), abs_neg, abs_mul, abs_of_pos ht]
        linarith

private lemma rat_clear_den (q : ℚ) {D : ℕ} (hdvd : q.den ∣ D) :
    ((q.num * (D / q.den : ℕ) : ℤ) : ℚ) = (D : ℚ) * q := by
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num q, mul_assoc, ← Nat.cast_mul,
    Nat.mul_div_cancel' hdvd, mul_comm]

private lemma exists_int_sep_vec {PosIdx : Type*} [Fintype PosIdx] {s : ℕ}
    (vp : PosIdx → Fin s → ℤ) (diffs : List (Fin s → ℤ)) (hdiffs : ∀ δ ∈ diffs, δ ≠ 0)
    (hno_cone : ∀ c : PosIdx → ℕ, (∑ p, c p • vp p) = 0 → ∀ p, c p = 0) :
    ∃ w₁ : Fin s → ℤ, (∀ p : PosIdx, 1 ≤ vp p ⬝ᵥ w₁) ∧ (∀ δ ∈ diffs, δ ⬝ᵥ w₁ ≠ 0) := by
  classical
  let castZ (v : Fin s → ℤ) : Fin s → ℚ := fun i ↦ (v i : ℚ)
  let D : Matrix PosIdx (Fin s) ℚ := Matrix.of fun p i ↦ -(vp p i : ℚ)
  let d : PosIdx → ℚ := fun _ ↦ -1
  have hu₀ : ∃ u₀ : Fin s → ℚ, D.mulVec u₀ ≤ d := by
    rw [Matrix.exists_mulVec_le_iff_not_exists_dual]; rintro ⟨y, hy0, hDT, hyd⟩
    let Dy : ℕ := ∏ p : PosIdx, (y p).den
    have hDy : (0 : ℚ) < Dy := Nat.cast_pos.mpr (Finset.prod_pos fun p _ ↦ (y p).den_pos)
    let c (p : PosIdx) : ℕ := ((y p).num * (Dy / (y p).den : ℕ)).toNat
    have hcQ (p : PosIdx) : (c p : ℚ) = (Dy : ℚ) * y p := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg
        (mul_nonneg (Rat.num_nonneg.mpr (hy0 p)) (Nat.cast_nonneg _))]
      exact rat_clear_den (y p) (Finset.dvd_prod_of_mem (fun q ↦ (y q).den) (Finset.mem_univ p))
    have hsumZ : (∑ p : PosIdx, c p • vp p) = 0 := by
      ext i; simp only [Finset.sum_apply, Pi.zero_apply, nsmul_eq_mul]; have hi := congrFun hDT i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, D, Matrix.of_apply,
        Pi.zero_apply, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at hi
      have hQ : (∑ p : PosIdx, (c p : ℚ) * (vp p i : ℚ)) = 0 := by
        calc (∑ p, (c p : ℚ) * (vp p i : ℚ)) = (Dy : ℚ) * ∑ p, (vp p i : ℚ) * y p := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by rw [hcQ p]; ring
          _ = 0 := by rw [hi, mul_zero]
      exact_mod_cast hQ
    have hc0 := hno_cone c hsumZ
    have hy_eq : y = 0 := funext fun p ↦
      (mul_eq_zero.mp (by simpa [hc0 p] using (hcQ p).symm)).resolve_left hDy.ne'
    simp [hy_eq] at hyd
  obtain ⟨u₀, hu₀⟩ := hu₀
  have hP₀ : ∀ α ∈ Finset.univ.toList.map (fun p ↦ castZ (vp p)), 0 < α ⬝ᵥ u₀ := by
    intro α hα; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hα; have hp := hu₀ p
    simp only [Matrix.mulVec, dotProduct, D, d, Matrix.of_apply, neg_mul,
      Finset.sum_neg_distrib] at hp; simp only [dotProduct, castZ]; linarith
  have hL₀ : ∀ δ ∈ diffs.map castZ, δ ≠ 0 := fun δ hδ h0 ↦ by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hδ
    exact hdiffs v hv (funext fun i ↦
      Int.cast_injective (α := ℚ) (by simpa [castZ] using congrFun h0 i))
  obtain ⟨u, huP, huL⟩ := avoid_hyperplanes _ u₀ hP₀ (diffs.map castZ) hL₀
  let Du : ℕ := ∏ i : Fin s, (u i).den
  have hDu : (0 : ℚ) < Du := Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ (u i).den_pos)
  let w₁ (i : Fin s) : ℤ := (u i).num * (Du / (u i).den : ℕ)
  have hwQ (v : Fin s → ℤ) : ((v ⬝ᵥ w₁ : ℤ) : ℚ) = (Du : ℚ) * (castZ v ⬝ᵥ u) := by
    simp only [dotProduct, castZ, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rat_clear_den (u i) (Finset.dvd_prod_of_mem (fun j ↦ (u j).den) (Finset.mem_univ i))]; ring
  refine ⟨w₁, fun p ↦ ?_, fun δ hδ h0 ↦ ?_⟩
  · have hp := huP _ (List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), rfl⟩)
    have hposZ : 0 < vp p ⬝ᵥ w₁ := Int.cast_pos (R := ℚ).mp (by rw [hwQ]; positivity)
    omega
  · exact mul_ne_zero hDu.ne' (huL _ (List.mem_map.mpr ⟨δ, hδ, rfl⟩))
      (by simpa [h0] using (hwQ δ).symm)

private lemma exists_fin_basis {P : Type*} [AddCommGroup P]
    (htf : ∀ (z : ℤ) (x : P), z • x = 0 → z = 0 ∨ x = 0)
    (Q : Submodule ℤ P) [Module.Finite ℤ Q] : ∃ s : ℕ, Nonempty (Module.Basis (Fin s) ℤ Q) := by
  have htfQ : Module.IsTorsionFree ℤ Q := Module.isTorsionFree_iff_smul_eq_zero.mpr fun r x hrx ↦
    (htf r x.1 (congrArg Subtype.val hrx)).imp_right Subtype.ext
  have hfree : Module.Free ℤ Q := @Module.free_of_finite_type_torsion_free' ℤ _ Q _ _ _ _ _ htfQ
  let B := @Module.Free.chooseBasis ℤ Q _ _ _ hfree
  let ft := @Module.Free.ChooseBasisIndex.fintype ℤ Q _ _ _ hfree _
  exact ⟨@Fintype.card _ ft, ⟨B.reindex (@Fintype.equivFin _ ft)⟩⟩

private def termVals {M : Type*} [Zero M] [Add M] [LinearArithOps M]
    [CompatibleLinearArithmetic M] {r : ℕ} (xs : Fin r → M) :
    linearArithmetic.Term (Empty ⊕ Fin r) → List M
  | .var a => [Sum.elim Empty.elim xs a, LinearArithOps.pred (Sum.elim Empty.elim xs a)]
  | .func f ts =>
    let v := Term.realize (Sum.elim Empty.elim xs) (.func f ts)
    v :: LinearArithOps.pred v :: (List.finRange _).flatMap fun i ↦ termVals xs (ts i)

private lemma realize_mem_termVals {M : Type*} [Zero M] [Add M] [LinearArithOps M]
    [CompatibleLinearArithmetic M] {r : ℕ} (xs : Fin r → M) :
    ∀ t : linearArithmetic.Term (Empty ⊕ Fin r),
      t.realize (Sum.elim Empty.elim xs) ∈ termVals xs t
  | .var _ => .head _ | .func _ _ => .head _

private def qfVals {M : Type*} [Zero M] [Add M] [LinearArithOps M]
    [CompatibleLinearArithmetic M] {r : ℕ} (xs : Fin r → M) :
    linearArithmetic.BoundedFormula Empty r → List M
  | .falsum => [] | .equal t₁ t₂ => termVals xs t₁ ++ termVals xs t₂
  | .rel R _ => R.elim | .imp ψ₁ ψ₂ => qfVals xs ψ₁ ++ qfVals xs ψ₂ | .all _ => []

section CompleteGroupHelpers
variable {M : Type*} [AddCommMonoid M] [LinearArithOps M] [CompatibleLinearArithmetic M]
  [IsCancelAdd M]

private lemma grothendieck_torsionFree (hcomp : M ⊨ shoenfieldCompleteTheory)
    (z : ℤ) (g : Algebra.GrothendieckAddGroup M) (hzg : z • g = 0) : z = 0 ∨ g = 0 := by
  by_cases hz : z = 0; · exact .inl hz
  right; obtain ⟨_, htor, _⟩ := models_shoenfieldCompleteTheory_iff.mp hcomp
  have hm : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hmg : z.natAbs • g = 0 := by rw [← natCast_zsmul]; exact natAbs_zsmul_eq_zero hzg
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of g
  have hab : Algebra.GrothendieckAddGroup.of (z.natAbs • a) =
      Algebra.GrothendieckAddGroup.of (z.natAbs • b) := by
    rw [map_nsmul, map_nsmul]; exact sub_eq_zero.mp (by rwa [smul_sub] at hmg)
  simp [htor z.natAbs hm a b (by
    rw [nsmulVal_eq_nsmul, nsmulVal_eq_nsmul]
    exact Algebra.GrothendieckAddGroup.of_injective hab)]

private lemma quotient_oneG_torsionFree (hcomp : M ⊨ shoenfieldCompleteTheory)
    (z : ℤ) (q : Algebra.GrothendieckAddGroup M ⧸
      AddSubgroup.zmultiples (Algebra.GrothendieckAddGroup.of (LinearArithOps.succ (0 : M))))
    (hzq : z • q = 0) : z = 0 ∨ q = 0 := by
  by_cases hz : z = 0; · exact .inl hz
  right; obtain ⟨halg, _, hdiv⟩ := models_shoenfieldCompleteTheory_iff.mp hcomp
  let oneG := Algebra.GrothendieckAddGroup.of (LinearArithOps.succ (0 : M))
  let N := AddSubgroup.zmultiples oneG
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective N q
  let m : ℕ := z.natAbs; have hmZ : (0 : ℤ) < m := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hz)
  have hmq : (m : ℤ) • QuotientAddGroup.mk' N g = 0 := natAbs_zsmul_eq_zero hzq
  rw [← map_zsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at hmq
  obtain ⟨k, hk⟩ := hmq; let u : ℤ := k / m; let r : ℕ := (k % m).toNat
  have hr_cast : (r : ℤ) = k % m := Int.toNat_of_nonneg (Int.emod_nonneg k hmZ.ne')
  have hrm : r < m := by have := Int.emod_lt_of_pos k hmZ; omega
  have hku : k - (m : ℤ) * u = (r : ℤ) := by
    have := Int.mul_ediv_add_emod k m; change k - (m : ℤ) * (k / m) = (r : ℤ); omega
  have hrem : (m : ℤ) • (g - u • oneG) = (r : ℤ) • oneG := by
    rw [smul_sub, ← hk, ← mul_smul, ← sub_smul, hku]
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · rw [hr0, Nat.cast_zero, zero_zsmul] at hrem
    have hg0 := (grothendieck_torsionFree hcomp m (g - u • oneG) hrem).resolve_left hmZ.ne'
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    exact ⟨u, (sub_eq_zero.mp hg0).symm⟩
  · obtain ⟨y, x, hyx⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of (g - u • oneG)
    rw [hyx, natCast_zsmul, natCast_zsmul, smul_sub, sub_eq_iff_eq_add', ← map_nsmul, ← map_nsmul,
      ← map_nsmul, ← map_add] at hrem
    have hxy := Algebra.GrothendieckAddGroup.of_injective hrem
    refine (hdiv m r hr hrm x y ?_).elim
    rw [nsmulVal_eq_nsmul, nsmulVal_eq_nsmul, succ_iterate_eq_add_nsmul halg]; exact hxy.symm

private lemma exists_coord_splitting (hcomp : M ⊨ shoenfieldCompleteTheory) (S : Finset M) :
    let G := Algebra.GrothendieckAddGroup M
    let ι : M →+ G := Algebra.GrothendieckAddGroup.of
    let oneG := ι (LinearArithOps.succ 0)
    ∃ (s : ℕ) (H : Submodule ℤ G) (oneH : H) (zCoord : H →+ ℤ) (vCoord : H →+ (Fin s → ℤ)),
      oneH.1 = oneG ∧ (∀ {x : M}, x ∈ S → ι x ∈ H) ∧ vCoord oneH = 0 ∧ zCoord oneH = 1 ∧
      (∀ {h₁ h₂ : H}, zCoord h₁ = zCoord h₂ → vCoord h₁ = vCoord h₂ → h₁ = h₂) ∧
      (∀ (m : M) (hm : ι m ∈ H), vCoord ⟨ι m, hm⟩ = 0 → 0 ≤ zCoord ⟨ι m, hm⟩) := by
  obtain ⟨halg, _, _⟩ := models_shoenfieldCompleteTheory_iff.mp hcomp
  let G := Algebra.GrothendieckAddGroup M
  let ι : M →+ G := Algebra.GrothendieckAddGroup.of
  have hι : Function.Injective ι := Algebra.GrothendieckAddGroup.of_injective
  let oneM : M := LinearArithOps.succ 0
  let oneG : G := ι oneM
  have honeG := zsmul_oneG_eq_zero_iff halg
  let N := AddSubgroup.zmultiples oneG
  let π : G →ₗ[ℤ] G ⧸ N := (QuotientAddGroup.mk' N).toIntLinearMap
  have hπ_one : π oneG = 0 :=
    (QuotientAddGroup.eq_zero_iff oneG).mpr (AddSubgroup.mem_zmultiples oneG)
  -- Step 1: Extract a finite `ℤ`-basis for the finitely generated torsion-free quotient `Q`.
  let Q : Submodule ℤ (G ⧸ N) := Submodule.span ℤ ((fun x ↦ π (ι x)) '' (S : Set M))
  have hfinQ : Module.Finite ℤ Q := Module.Finite.span_of_finite ℤ (S.finite_toSet.image _)
  obtain ⟨s, ⟨b⟩⟩ := @exists_fin_basis (G ⧸ N) _ (quotient_oneG_torsionFree hcomp) Q hfinQ
  let e (j : Fin s) : G := (QuotientAddGroup.mk'_surjective N (b j).1).choose
  have he (j : Fin s) : π (e j) = (b j).1 := (QuotientAddGroup.mk'_surjective N (b j).1).choose_spec
  -- Step 2: Lift the basis to `H = π⁻¹(Q)` and build additive coordinates `(zCoord, vCoord)`.
  let H : Submodule ℤ G := Q.comap π
  let oneH : H := ⟨oneG, by simp [H, hπ_one]⟩
  let πH : H →+ Q :=
    { toFun := fun h ↦ ⟨π h.1, h.2⟩
      map_zero' := Subtype.ext (map_zero π)
      map_add' := fun h₁ h₂ ↦ Subtype.ext (map_add π h₁.1 h₂.1) }
  let vCoord : H →+ (Fin s → ℤ) := b.equivFun.toAddMonoidHom.comp πH
  have hrem_mem (h : H) : h.1 - ∑ j : Fin s, vCoord h j • e j ∈ N := by
    rw [← QuotientAddGroup.eq_zero_iff]; change π (h.1 - ∑ j : Fin s, vCoord h j • e j) = 0
    rw [map_sub, map_sum]; simp only [LinearMap.map_smul_of_tower, he]
    have hsum := congrArg (Q.subtype : Q →+ G ⧸ N) (b.sum_equivFun (πH h))
    rw [map_sum] at hsum; exact sub_eq_zero.mpr hsum.symm
  let zFun (h : H) : ℤ := (AddSubgroup.mem_zmultiples_iff.mp (hrem_mem h)).choose
  have hz_eq (h : H) : h.1 = zFun h • oneG + ∑ j : Fin s, vCoord h j • e j :=
    eq_add_of_sub_eq (AddSubgroup.mem_zmultiples_iff.mp (hrem_mem h)).choose_spec.symm
  let zCoord : H →+ ℤ :=
    { toFun := zFun
      map_zero' := (honeG _).mp (by
        have h0 := hz_eq 0; simp only [Submodule.coe_zero, map_zero, Pi.zero_apply, zero_smul,
          Finset.sum_const_zero, add_zero] at h0; exact h0.symm)
      map_add' := fun h₁ h₂ ↦ eq_of_sub_eq_zero ((honeG _).mp (by
        have ha := hz_eq (h₁ + h₂); have h₁e := hz_eq h₁; have h₂e := hz_eq h₂
        have hsub : (h₁ + h₂ : H).1 - h₁.1 - h₂.1 = 0 := by simp [sub_self]
        rw [ha, h₁e, h₂e] at hsub
        simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib] at hsub
        rw [sub_zsmul, add_zsmul]; abel_nf at hsub ⊢; exact hsub)) }
  have hv_one : vCoord oneH = 0 := by simp [vCoord, show πH oneH = 0 from Subtype.ext hπ_one]
  have hz_one : zCoord oneH = 1 := eq_of_sub_eq_zero ((honeG _).mp (by
    have h1 := hz_eq oneH; change oneG = zCoord oneH • oneG + _ at h1; rw [hv_one] at h1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h1
    rw [sub_zsmul, one_zsmul, ← h1]; abel))
  -- Step 3: Conicality forces `zCoord ≥ 0` on `M ∩ ker vCoord`.
  refine ⟨s, H, oneH, zCoord, vCoord, rfl, fun {x} hx ↦ Submodule.subset_span ⟨x, hx, rfl⟩,
    hv_one, hz_one, fun {h₁ h₂} hz hv ↦ Subtype.ext ?_, fun m hm hv0 ↦ ?_⟩
  · change zFun h₁ = zFun h₂ at hz; rw [hz_eq h₁, hz_eq h₂, hz, hv]
  · by_contra hlt; push Not at hlt; let zval : ℤ := zCoord ⟨ι m, hm⟩
    have hzval_neg : zval < 0 := hlt
    let R : ℕ := (-zval).toNat
    have hR : 0 < R := by omega
    have hZR : zFun ⟨ι m, hm⟩ = -(R : ℤ) := show zval = -(R : ℤ) by omega
    have hmG := hz_eq ⟨ι m, hm⟩
    rw [hv0, hZR] at hmG
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, neg_zsmul,
      natCast_zsmul] at hmG
    have h0m : m + R • oneM = 0 := hι (by rw [map_add, map_nsmul, hmG, neg_add_cancel, map_zero])
    exact nsmul_succ_zero_ne_zero halg hR ((add_eq_zero_iff_of_alg halg).mp h0m).2

private lemma exists_hom_on_finset (hcomp : M ⊨ shoenfieldCompleteTheory) (S : Finset M) :
    ∃ f : M → ℕ, f 0 = 0 ∧ f (LinearArithOps.succ 0) = 1 ∧
      (∀ {a b : M}, a ∈ S → b ∈ S → a + b ∈ S → f (a + b) = f a + f b) ∧
      (∀ {a b : M}, a ∈ S → b ∈ S → f a = f b → a = b) := by
  classical
  obtain ⟨halg, _, _⟩ := models_shoenfieldCompleteTheory_iff.mp hcomp
  let G := Algebra.GrothendieckAddGroup M
  let ι : M →+ G := Algebra.GrothendieckAddGroup.of
  have hι : Function.Injective ι := Algebra.GrothendieckAddGroup.of_injective
  let oneM : M := LinearArithOps.succ 0
  let oneG : G := ι oneM
  obtain ⟨s, H, oneH, zCoord, vCoord, honeH_val, hS_mem, hv_one, hz_one, hcoord_inj, hv0_nonneg⟩ :=
    exists_coord_splitting hcomp S
  let ιS (a : S) : H := ⟨ι a.1, hS_mem a.2⟩
  let PosIdx := {a : S // vCoord (ιS a) ≠ 0}
  let diffs : List (Fin s → ℤ) :=
    ((S.attach ×ˢ S.attach).toList.map fun ab ↦ vCoord (ιS ab.1) - vCoord (ιS ab.2)).filter (· ≠ 0)
  -- Step 1: Rule out nonnegative nontrivial relations among `{vCoord (ιS a) : a ∈ S₊}`.
  have hno_cone : ∀ c : PosIdx → ℕ, (∑ p, c p • vCoord (ιS p.1)) = 0 → ∀ p, c p = 0 := by
    intro c hsum p₀; by_contra hc0; have hp₀ : 0 < c p₀ := Nat.pos_of_ne_zero hc0
    have hne_nat : ∀ n : ℕ, p₀.1.1 ≠ n • oneM := fun n hn ↦ p₀.2 (by
      have : ιS p₀.1 = n • oneH := Subtype.ext (by simp [ιS, honeH_val, hn, ι, oneM])
      rw [this, map_nsmul, hv_one, smul_zero])
    let h_sum : H := ∑ p : PosIdx, c p • ιS p.1
    let K : ℕ := (zCoord h_sum).toNat + 1
    let m_bad : M := (LinearArithOps.pred)^[K] p₀.1.1 + (c p₀ - 1) • p₀.1.1 +
      ∑ p ∈ Finset.univ.erase p₀, c p • p.1.1
    have hpred_eq : ι ((LinearArithOps.pred)^[K] p₀.1.1) = ι p₀.1.1 - (K : ℤ) • oneG :=
      eq_sub_of_add_eq (by
        rw [natCast_zsmul, ← map_nsmul, ← map_add]
        exact congrArg ι (pred_iterate_add_nsmul halg hne_nat K))
    have hm_badG : ι m_bad = (h_sum - (K : ℤ) • oneH).1 := by
      have herase := Finset.add_sum_erase Finset.univ (fun p : PosIdx ↦ c p • ι p.1.1)
        (Finset.mem_univ p₀)
      have hcp₀ : (c p₀ - 1) • ι p₀.1.1 + ι p₀.1.1 = c p₀ • ι p₀.1.1 := by
        rw [← succ_nsmul, Nat.sub_add_cancel hp₀]
      have hhsum : h_sum.1 = ∑ p : PosIdx, c p • ι p.1.1 :=
        map_sum (H.subtype : H →+ G) (fun p : PosIdx ↦ c p • ιS p.1) Finset.univ
      simp only [m_bad, map_add, map_nsmul, map_sum, hpred_eq, Submodule.coe_sub, SetLike.val_smul,
        hhsum, honeH_val]; rw [← herase, ← hcp₀]; abel
    have hm_mem : ι m_bad ∈ H := hm_badG ▸ (h_sum - (K : ℤ) • oneH).2
    have h_eq : (⟨ι m_bad, hm_mem⟩ : H) = h_sum - (K : ℤ) • oneH := Subtype.ext hm_badG
    have hv_bad : vCoord ⟨ι m_bad, hm_mem⟩ = 0 := by
      rw [h_eq, map_sub, map_zsmul, hv_one, smul_zero, sub_zero, map_sum]; simpa using hsum
    have hz_bad := hv0_nonneg m_bad hm_mem hv_bad
    rw [h_eq, map_sub, map_zsmul, hz_one, smul_eq_mul, mul_one] at hz_bad; omega
  -- Step 2: Build a separating functional `Φ : H →+ ℤ` that is nonnegative and injective on `S`.
  obtain ⟨w₁, hw₁_pos, hw₁_diff⟩ := exists_int_sep_vec (fun p : PosIdx ↦ vCoord (ιS p.1)) diffs
    (fun _ h ↦ by simpa using (List.mem_filter.mp h).2) hno_cone
  let Mz : ℕ := S.attach.sup fun a ↦ (zCoord (ιS a)).natAbs
  let K : ℤ := 2 * (Mz : ℤ) + 1
  let Φ : H →+ ℤ :=
    { toFun := fun h ↦ zCoord h + K * (vCoord h ⬝ᵥ w₁)
      map_zero' := by simp
      map_add' := fun h₁ h₂ ↦ by simp only [map_add, add_dotProduct]; ring }
  have hΦ_one : Φ oneH = 1 := by simp [Φ, hz_one, hv_one]
  have hΦ_nonneg (a : S) : 0 ≤ Φ (ιS a) := by
    have habs := Finset.le_sup (f := fun x ↦ (zCoord (ιS x)).natAbs) (Finset.mem_attach S a)
    by_cases hv : vCoord (ιS a) = 0
    · have h0 := hv0_nonneg a.1 (hS_mem a.2) hv
      change 0 ≤ zCoord (ιS a) at h0
      simpa [Φ, hv] using h0
    · have hmul : K ≤ K * (vCoord (ιS a) ⬝ᵥ w₁) := le_mul_of_one_le_right (by positivity)
        (hw₁_pos ⟨a, hv⟩)
      simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; omega
  have hΦ_inj (a b : S) (hEq : Φ (ιS a) = Φ (ιS b)) : a.1 = b.1 := by
    have ha_le := Finset.le_sup (f := fun x ↦ (zCoord (ιS x)).natAbs) (Finset.mem_attach S a)
    have hb_le := Finset.le_sup (f := fun x ↦ (zCoord (ιS x)).natAbs) (Finset.mem_attach S b)
    have hv_eq : vCoord (ιS a) = vCoord (ιS b) := by
      by_contra hne
      have hd_ne : (vCoord (ιS a) - vCoord (ιS b)) ⬝ᵥ w₁ ≠ 0 := hw₁_diff _ (List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨(a, b), Finset.mem_toList.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩), rfl⟩, by simp [sub_ne_zero.mpr hne]⟩)
      have hd_eq : zCoord (ιS b) - zCoord (ιS a) = K * ((vCoord (ιS a) - vCoord (ιS b)) ⬝ᵥ w₁) := by
        simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hEq; rw [sub_dotProduct]; linarith
      have hd_abs : (2 * Mz + 1 : ℕ) ≤ (K * ((vCoord (ιS a) - vCoord (ιS b)) ⬝ᵥ w₁)).natAbs := by
        rw [Int.natAbs_mul, show K.natAbs = 2 * Mz + 1 by omega]
        exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hd_ne)
      rw [← hd_eq] at hd_abs; omega
    have hz_eq_ab : zCoord (ιS a) = zCoord (ιS b) := by
      simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hv_eq] at hEq; linarith
    exact hι (congrArg Subtype.val (hcoord_inj hz_eq_ab hv_eq))
  -- Step 3: Project `Φ` to `ℕ` and verify partial homomorphism and injectivity on `S`.
  let f (x : M) : ℕ := if hx : ι x ∈ H then (Φ ⟨ι x, hx⟩).toNat else 0
  have hf_mem {x : M} (hx : ι x ∈ H) : f x = (Φ ⟨ι x, hx⟩).toNat := by simp [f, hx]
  have hf_cast {x : M} (hx : x ∈ S) : (f x : ℤ) = Φ (ιS ⟨x, hx⟩) := by
    rw [hf_mem (hS_mem hx)]; exact Int.toNat_of_nonneg (hΦ_nonneg ⟨x, hx⟩)
  refine ⟨f, ?_, ?_, fun {a b} ha hb hab ↦ ?_, fun {a b} ha hb hfab ↦ ?_⟩
  · have h0H : ι 0 ∈ H := by rw [map_zero]; exact H.zero_mem
    rw [hf_mem h0H, show (⟨ι 0, h0H⟩ : H) = 0 from Subtype.ext (map_zero ι), map_zero]; rfl
  · have hone_mem : ι oneM ∈ H := honeH_val ▸ oneH.2
    rw [hf_mem hone_mem, show (⟨ι oneM, hone_mem⟩ : H) = oneH from Subtype.ext honeH_val.symm,
      hΦ_one]; rfl
  · apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_add, hf_cast hab, hf_cast ha, hf_cast hb, ← map_add]
    exact congrArg Φ (Subtype.ext (map_add ι a b))
  · exact hΦ_inj ⟨a, ha⟩ ⟨b, hb⟩ (by rw [← hf_cast ha, ← hf_cast hb, hfab])

private theorem models_shoenfieldCompleteTheory_alls_aux (hcomp : M ⊨ shoenfieldCompleteTheory)
    {r : ℕ} {φ : linearArithmetic.BoundedFormula Empty r} (hφ : φ.IsQF) (hnat : ℕ ⊨ φ.alls) :
    M ⊨ φ.alls := by
  classical
  obtain ⟨halg, _, _⟩ := models_shoenfieldCompleteTheory_iff.mp hcomp
  obtain ⟨hbase, hsp, _, _, _⟩ := models_shoenfieldAlgTheory_iff.mp halg
  obtain ⟨_, hp0, _, _, _⟩ := models_shoenfieldBaseTheory_iff.mp hbase
  rw [Sentence.Realize, BoundedFormula.realize_alls] at hnat ⊢
  have hnat' (ns : Fin r → ℕ) : φ.Realize Empty.elim ns := by convert hnat ns
  intro xs; convert (?_ : φ.Realize Empty.elim xs); by_contra hnot
  -- Step 1: Collect all subterm and predecessor values in `S` and build `f : M → ℕ`.
  let oneM : M := LinearArithOps.succ 0
  let S : Finset M := (0 :: oneM :: List.ofFn xs ++ qfVals xs φ).toFinset
  have honeS : oneM ∈ S := List.mem_toFinset.mpr (List.mem_append_left _ (.tail _ (.head _)))
  obtain ⟨f, hf0, hf1, hf_add, hf_inj⟩ := exists_hom_on_finset hcomp S
  let ns (i : Fin r) : ℕ := f (xs i)
  -- Step 2: Show `f` commutes with term realization for subterms of `φ`.
  have hterm : ∀ (t : linearArithmetic.Term (Empty ⊕ Fin r)), (∀ y ∈ termVals xs t, y ∈ S) →
      t.realize (Sum.elim Empty.elim ns) = f (t.realize (Sum.elim Empty.elim xs)) := by
    intro t ht; induction t with
    | var a => cases a with | inl e => exact e.elim | inr i => rfl
    | func sym ts ih =>
      have hfN : Term.realize (Sum.elim Empty.elim ns) (.func sym ts) =
        funMap sym (fun i ↦ Term.realize (Sum.elim Empty.elim ns) (ts i)) := rfl
      have hfM : Term.realize (Sum.elim Empty.elim xs) (.func sym ts) =
        funMap sym (fun i ↦ Term.realize (Sum.elim Empty.elim xs) (ts i)) := rfl
      have hvS : Term.realize (Sum.elim Empty.elim xs) (.func sym ts) ∈ S := ht _ (.head _)
      have hchild (i : Fin _) : ∀ y ∈ termVals xs (ts i), y ∈ S := fun y hy ↦
        ht y (.tail _ (.tail _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hy⟩)))
      have hchild_val (i : Fin _) := hchild i _ (realize_mem_termVals xs (ts i))
      cases sym with
      | zero => simp [hfN, hfM, hf0]
      | succ =>
        rw [hfM, CompatibleLinearArithmetic.funMap_succ, succ_eq_add_succ_zero hbase] at hvS
        simp only [hfN, hfM, CompatibleLinearArithmetic.funMap_succ]
        rw [ih 0 (hchild 0), succ_eq_add_succ_zero hbase, hf_add (hchild_val 0) honeS hvS, hf1]; rfl
      | add =>
        rw [hfM, CompatibleLinearArithmetic.funMap_add] at hvS
        simp only [hfN, hfM, CompatibleLinearArithmetic.funMap_add]
        rw [ih 0 (hchild 0), ih 1 (hchild 1), hf_add (hchild_val 0) (hchild_val 1) hvS]
      | pred =>
        rw [hfM, CompatibleLinearArithmetic.funMap_pred] at hvS
        simp only [hfN, hfM, CompatibleLinearArithmetic.funMap_pred]; rw [ih 0 (hchild 0)]
        let u := Term.realize (Sum.elim Empty.elim xs) (ts 0)
        change LinearArithOps.pred (f u) = f (LinearArithOps.pred u)
        by_cases hu0 : u = 0
        · rw [hu0, hp0, hf0]; rfl
        · have hstep : u = LinearArithOps.pred u + oneM := by
            rw [← succ_eq_add_succ_zero hbase, ← hsp u hu0]
          have hfu : f u = f (LinearArithOps.pred u) + 1 := by
            rw [← hf1, ← hf_add hvS honeS (hstep ▸ hchild_val 0), ← hstep]
          rw [hfu]; exact Nat.add_sub_cancel _ 1
  -- Step 3: Transport truth of `φ` from `ℕ` at `ns` back to `M` at `xs`.
  have hqf : ∀ {ψ : linearArithmetic.BoundedFormula Empty r}, ψ.IsQF →
      (∀ y ∈ qfVals xs ψ, y ∈ S) → (ψ.Realize Empty.elim ns ↔ ψ.Realize Empty.elim xs) := by
    intro ψ hψ hψS; induction hψ with
    | falsum => exact Iff.rfl
    | of_isAtomic ha =>
      cases ha with
      | rel R _ => exact R.elim
      | equal t₁ t₂ =>
        have ht₁ : ∀ y ∈ termVals xs t₁, y ∈ S := fun y hy ↦ hψS y (List.mem_append_left _ hy)
        have ht₂ : ∀ y ∈ termVals xs t₂, y ∈ S := fun y hy ↦ hψS y (List.mem_append_right _ hy)
        simp only [BoundedFormula.realize_bdEqual, hterm t₁ ht₁, hterm t₂ ht₂]
        exact ⟨hf_inj (ht₁ _ (realize_mem_termVals xs t₁)) (ht₂ _ (realize_mem_termVals xs t₂)),
          congrArg f⟩
    | imp _ _ ih₁ ih₂ =>
      exact imp_congr (ih₁ fun y hy ↦ hψS y (List.mem_append_left _ hy))
        (ih₂ fun y hy ↦ hψS y (List.mem_append_right _ hy))
  exact hnot ((hqf hφ fun y hy ↦ List.mem_toFinset.mpr (List.mem_append_right _ hy)).mp (hnat' ns))

end CompleteGroupHelpers

/-- Every compatible model of `shoenfieldCompleteTheory` satisfies the universal closure `φ.alls`
of every quantifier-free formula `φ` whose universal closure holds in `ℕ`. -/
theorem models_shoenfieldCompleteTheory_alls_of_isQF {M : Type*} [Zero M] [Add M]
    [LinearArithOps M] [CompatibleLinearArithmetic M] (hcomp : M ⊨ shoenfieldCompleteTheory)
    {r : ℕ} {φ : linearArithmetic.BoundedFormula Empty r} (hφ : φ.IsQF) (hnat : ℕ ⊨ φ.alls) :
    M ⊨ φ.alls :=
  have halg := (models_shoenfieldCompleteTheory_iff.mp hcomp).1
  @models_shoenfieldCompleteTheory_alls_aux M (addCommMonoidOfAlg halg) _ _
    (isCancelAddOfAlg halg) hcomp r φ hφ hnat

private lemma models_nat_of_provable_complete {σ : linearArithmetic.Sentence}
    (h : Theory.Provable shoenfieldCompleteTheory σ) : ℕ ⊨ σ := by
  have hne : Nonempty ℕ := ⟨0⟩
  have hmod : ℕ ⊨ shoenfieldCompleteTheory := models_shoenfieldCompleteTheory_nat
  exact Theory.models_sentence_iff.mp ((Theory.provable_iff_models _ _).mp h)
    (Theory.ModelType.of shoenfieldCompleteTheory ℕ)

/-- Shoenfield's universal completeness theorem: `shoenfieldCompleteTheory` proves `φ.alls` for
every quantifier-free formula `φ` whose universal closure holds in `ℕ`. -/
theorem provable_shoenfieldCompleteTheory_alls_of_isQF {r : ℕ}
    {φ : linearArithmetic.BoundedFormula Empty r} (hφ : φ.IsQF) (hnat : ℕ ⊨ φ.alls) :
    Theory.Provable shoenfieldCompleteTheory φ.alls :=
  provable_of_forall_compatible fun _ _ _ _ _ _ hM ↦
    models_shoenfieldCompleteTheory_alls_of_isQF hM hφ hnat

/-- For any quantifier-free formula `φ`, `shoenfieldCompleteTheory` proves `φ.alls` if and only if
`ℕ ⊨ φ.alls`. -/
theorem provable_shoenfieldCompleteTheory_alls_iff_models_nat {r : ℕ}
    {φ : linearArithmetic.BoundedFormula Empty r} (hφ : φ.IsQF) :
    Theory.Provable shoenfieldCompleteTheory φ.alls ↔ ℕ ⊨ φ.alls :=
  ⟨models_nat_of_provable_complete, provable_shoenfieldCompleteTheory_alls_of_isQF hφ⟩

private lemma exists_alls_isQF_of_isPi_one :
    ∀ {k : ℕ} {ψ : linearArithmetic.BoundedFormula Empty k}, BoundedFormula.IsPi 1 ψ →
      ∃ (r : ℕ) (φ : linearArithmetic.BoundedFormula Empty r), φ.IsQF ∧ ψ.alls = φ.alls := by
  intro k ψ hψ; rw [BoundedFormula.isPi_succ_def] at hψ
  induction hψ with
  | base h0 => exact ⟨_, _, (BoundedFormula.isSigma_zero_iff _).mp h0, rfl⟩
  | all _ ih => exact ih

/-- $\Pi_1$-completeness of `shoenfieldCompleteTheory`: every syntactic `IsPi 1` sentence true in
`ℕ` is provable in `shoenfieldCompleteTheory`. -/
theorem provable_shoenfieldCompleteTheory_of_isPi_one {σ : linearArithmetic.Sentence}
    (hσ : BoundedFormula.IsPi 1 σ) (hnat : ℕ ⊨ σ) : Theory.Provable shoenfieldCompleteTheory σ := by
  obtain ⟨r, φ, hφ, heq⟩ := exists_alls_isQF_of_isPi_one hσ
  have hσ_eq : σ = φ.alls := heq; rw [hσ_eq] at hnat ⊢
  exact provable_shoenfieldCompleteTheory_alls_of_isQF hφ hnat

/-- A syntactic `IsPi 1` sentence is provable in `shoenfieldCompleteTheory` if and only if it holds
in `ℕ`. -/
theorem provable_shoenfieldCompleteTheory_iff_models_nat_of_isPi_one
    {σ : linearArithmetic.Sentence} (hσ : BoundedFormula.IsPi 1 σ) :
    Theory.Provable shoenfieldCompleteTheory σ ↔ ℕ ⊨ σ :=
  ⟨models_nat_of_provable_complete, provable_shoenfieldCompleteTheory_of_isPi_one hσ⟩

private lemma provable_complete_of_isSigma_one {σ : linearArithmetic.Sentence}
    (hσ : BoundedFormula.IsSigma 1 σ) (hnat : ℕ ⊨ σ) :
    Theory.Provable shoenfieldCompleteTheory σ :=
  (provable_of_isSigma_one_of_models_nat hσ hnat).mono
    (shoenfieldBaseTheory_subset_alg.trans shoenfieldAlgTheory_subset_complete)

/-- A syntactic `IsSigma 1` sentence is provable in `shoenfieldCompleteTheory` if and only if it
holds in `ℕ`. -/
theorem provable_shoenfieldCompleteTheory_iff_models_nat_of_isSigma_one
    {σ : linearArithmetic.Sentence} (hσ : BoundedFormula.IsSigma 1 σ) :
    Theory.Provable shoenfieldCompleteTheory σ ↔ ℕ ⊨ σ :=
  ⟨models_nat_of_provable_complete, provable_complete_of_isSigma_one hσ⟩

private lemma provable_not_of_equiv {σ ψ : linearArithmetic.Sentence} (hnot_nat : ¬ ℕ ⊨ σ)
    (heq : ∀ {M : Type} [linearArithmetic.Structure M] (v : Empty → M) (xs : Fin 0 → M),
      BoundedFormula.Realize (∼σ) v xs ↔ BoundedFormula.Realize ψ v xs)
    (hprov : ℕ ⊨ ψ → Theory.Provable shoenfieldCompleteTheory ψ) :
    Theory.Provable shoenfieldCompleteTheory (∼σ) := by
  have hnatψ : ℕ ⊨ ψ := by
    have hnot : ℕ ⊨ ∼σ := by simpa [Sentence.Realize, Formula.Realize] using hnot_nat
    simp only [Sentence.Realize, Formula.Realize] at hnot ⊢; exact (heq _ _).mp hnot
  have hψ := hprov hnatψ
  rw [Theory.provable_iff_models, Theory.models_sentence_iff] at hψ ⊢
  intro M; have hM := hψ M; simp only [Sentence.Realize, Formula.Realize] at hM ⊢
  exact (heq _ _).mpr hM

/-- `shoenfieldCompleteTheory` syntactically decides every `IsPi 1` sentence. -/
theorem provable_or_provable_not_shoenfieldCompleteTheory_of_isPi_one
    {σ : linearArithmetic.Sentence} (hσ : BoundedFormula.IsPi 1 σ) :
    Theory.Provable shoenfieldCompleteTheory σ ∨
      Theory.Provable shoenfieldCompleteTheory (∼σ) := by
  by_cases hnat : ℕ ⊨ σ
  · exact .inl (provable_shoenfieldCompleteTheory_of_isPi_one hσ hnat)
  · obtain ⟨ψ, hψ, heq⟩ := hσ.exists_isSigma_not
    exact .inr (provable_not_of_equiv hnat heq (provable_complete_of_isSigma_one hψ))

/-- `shoenfieldCompleteTheory` syntactically decides every `IsSigma 1` sentence. -/
theorem provable_or_provable_not_shoenfieldCompleteTheory_of_isSigma_one
    {σ : linearArithmetic.Sentence} (hσ : BoundedFormula.IsSigma 1 σ) :
    Theory.Provable shoenfieldCompleteTheory σ ∨
      Theory.Provable shoenfieldCompleteTheory (∼σ) := by
  by_cases hnat : ℕ ⊨ σ
  · exact .inl (provable_complete_of_isSigma_one hσ hnat)
  · obtain ⟨ψ, hψ, heq⟩ := hσ.exists_isPi_not
    exact .inr (provable_not_of_equiv hnat heq (provable_shoenfieldCompleteTheory_of_isPi_one hψ))

end LinearArithmetic
end FirstOrder
