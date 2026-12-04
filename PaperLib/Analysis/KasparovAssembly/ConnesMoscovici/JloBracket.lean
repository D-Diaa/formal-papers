/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.DiracSlot

/-!
# Multilinearity, Cyclicity, FTC Slot-Splitting, and Fusing for `jloBracket`

Establishes multilinearity (`jloBracket_update_{zero,add,smul}`), cyclic invariance
(`jloBracket_comp_finRotate_pow`), the 1D FTC slot-splitting identities
(`jloBracket_mul_last_sub_mul_first`, `jloBracket_split_slot`), grading anticommutation across
odd chains (`cyclicChainTrace_move_grading_left`), and commuting-head fusion
(`jloBracket_fuse_head_comm`).
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace PaperLib
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder lp BigOperators

namespace TauCeti
namespace ConnesMoscovici

section JloBracketIdentities

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Coordinate formula for powers of `finRotate n`. -/
theorem val_finRotate_pow {n : ℕ} (hn : 0 < n) (k : ℕ) (i : Fin n) :
    ((finRotate n ^ k : Equiv.Perm (Fin n)) i : ℕ) = (i.1 + k) % n := by
  cases n with
  | zero => omega
  | succ m =>
      induction k with
      | zero => simp [Nat.mod_eq_of_lt i.isLt]
      | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate]
          have hdiv := Nat.div_add_mod (i.1 + k) (m + 1)
          have hlt : (i.1 + k) % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
          split_ifs with h
          · have h1 : (i.1 + k) % (m + 1) = m := by rw [← ih, h, Fin.val_last]
            have h2 : i.1 + (k + 1) = (m + 1) * ((i.1 + k) / (m + 1) + 1) := by
              rw [mul_add_one]; omega
            rw [h2, Nat.mul_mod_right]
          · have hne : (i.1 + k) % (m + 1) ≠ m := fun heq ↦
              h (Fin.ext (by rw [ih, heq, Fin.val_last]))
            have hlt1 : (i.1 + k) % (m + 1) + 1 < m + 1 := by omega
            have h2 : i.1 + (k + 1) =
                (i.1 + k) % (m + 1) + 1 + (m + 1) * ((i.1 + k) / (m + 1)) := by omega
            rw [ih, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]

theorem jloBracket_update_zero {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {X : Fin (m + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (j : Fin (m + 1)) {t : ℝ} (ht : 0 < t) :
    jloBracket S b lam (Function.update X j 0) t = 0 := by
  rw [jloBracket_def]
  have hcongr : ∀ σ ∈ simplexSet m 1,
      cyclicChainTrace S b lam (Function.update X j 0) 0 (fun i ↦ t * σ i) = 0 := by
    intro σ hσ
    have hσ' := mem_simplexSet.mp hσ
    exact cyclicChainTrace_update_zero S b lam heig hfin hs hsumm hX 0
      (fun i ↦ mul_nonneg ht.le (hσ'.1 i))
      (by rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht) j
  rw [simplexIntegral_congr zero_le_one hcongr, simplexIntegral_zero]

theorem jloBracket_update_add {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {X : Fin (m + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (j : Fin (m + 1)) {A₁ A₂ : H →L[ℂ] H}
    (hA₁ : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) A₁)
    (hA₂ : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) A₂)
    {t : ℝ} (ht : 0 < t) :
    jloBracket S b lam (Function.update X j (A₁ + A₂)) t =
      jloBracket S b lam (Function.update X j A₁) t +
        jloBracket S b lam (Function.update X j A₂) t := by
  have hXu : ∀ {B : H →L[ℂ] H}, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B →
      ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        (Function.update X j B i) := fun hB i ↦ by
    by_cases hi : i = j
    · rw [hi, Function.update_self]; exact hB
    · rw [Function.update_of_ne hi]; exact hX i
  have hcont : ∀ {B : H →L[ℂ] H}, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B →
      ContinuousOn (fun σ : Fin (m + 1) → ℝ ↦
        cyclicChainTrace S b lam (Function.update X j B) 0 (fun i ↦ t * σ i))
        (simplexSet m 1) := fun hB ↦ by
    refine (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm (hXu hB) 0).comp
      (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).continuousOn ?_
    intro σ hσ
    have hσ' := mem_simplexSet.mp hσ
    refine ⟨fun i ↦ mul_nonneg ht.le (hσ'.1 i), ?_⟩
    rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  rw [jloBracket_def, jloBracket_def, jloBracket_def,
    ← simplexIntegral_add zero_le_one (hcont hA₁) (hcont hA₂)]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  have hσ' := mem_simplexSet.mp hσ
  exact cyclicChainTrace_update_add S b lam heig hfin hs hsumm hX 0
    (fun i ↦ mul_nonneg ht.le (hσ'.1 i))
    (by rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht) j hA₁ hA₂

theorem jloBracket_update_smul {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {X : Fin (m + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (j : Fin (m + 1)) (c : ℂ)
    {B : H →L[ℂ] H} (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B)
    {t : ℝ} (ht : 0 < t) :
    jloBracket S b lam (Function.update X j (c • B)) t =
      c * jloBracket S b lam (Function.update X j B) t := by
  rw [jloBracket_def, jloBracket_def, ← simplexIntegral_const_mul]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  have hσ' := mem_simplexSet.mp hσ
  exact cyclicChainTrace_update_smul S b lam heig hfin hs hsumm hX 0
    (fun i ↦ mul_nonneg ht.le (hσ'.1 i))
    (by rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht) j c hB

theorem jloBracket_comp_finRotate_pow {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {X : Fin (m + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    jloBracket S b lam
        (fun i ↦ X ((finRotate (m + 1) ^ k : Equiv.Perm (Fin (m + 1))) i)) t =
      jloBracket S b lam X t := by
  let rot : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ k
  have hcont : ContinuousOn (fun σ : Fin (m + 1) → ℝ ↦
      cyclicChainTrace S b lam (fun i ↦ X (rot i)) 0 (fun i ↦ t * σ i)) (simplexSet m 1) := by
    refine (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm
      (fun i ↦ hX (rot i)) 0).comp
      (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).continuousOn ?_
    intro σ hσ
    have hσ' := mem_simplexSet.mp hσ
    refine ⟨fun i ↦ mul_nonneg ht.le (hσ'.1 i), ?_⟩
    rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  rw [jloBracket_def, jloBracket_def, ← simplexIntegral_comp_finRotate_pow zero_le_one k hcont]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  have hσ' := mem_simplexSet.mp hσ
  have hsum : 0 < ∑ i : Fin (m + 1), t * σ i := by
    rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  have h := cyclicChainTrace_comp_finRotate_pow S b lam heig hfin hs hsumm hX 0
    (fun i ↦ mul_nonneg ht.le (hσ'.1 i)) hsum k
  exact h

private lemma powHeatChain_eq_prefix_last_two {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {m : ℕ} (X : Fin (m + 2) → (H →L[ℂ] H)) (r : Fin (m + 2) → ℕ)
    (τ : Fin (m + 2) → ℝ) :
    powHeatChain b lam X r τ =
      powHeatChain b lam (fun i : Fin m ↦ X i.castSucc.castSucc)
        (fun i ↦ r i.castSucc.castSucc) (fun i ↦ τ i.castSucc.castSucc) *
        (X (Fin.last m).castSucc * powHeatFactor b lam (r (Fin.last m).castSucc)
          (τ (Fin.last m).castSucc)) *
        (X (Fin.last (m + 1)) * powHeatFactor b lam (r (Fin.last (m + 1)))
          (τ (Fin.last (m + 1)))) := by
  have hstep : ∀ (n : ℕ) (Y : Fin (n + 1) → (H →L[ℂ] H)) (s : Fin (n + 1) → ℕ)
      (u : Fin (n + 1) → ℝ),
      powHeatChain b lam Y s u =
        powHeatChain b lam (fun i : Fin n ↦ Y i.castSucc)
          (fun i ↦ s i.castSucc) (fun i ↦ u i.castSucc) *
          (Y (Fin.last n) * powHeatFactor b lam (s (Fin.last n)) (u (Fin.last n))) := by
    intro n
    induction n with
    | zero =>
        intro Y s u
        rw [powHeatChain_succ, powHeatChain_zero, powHeatChain_zero, mul_one, one_mul]
        rfl
    | succ n ih =>
        intro Y s u
        conv_lhs => rw [powHeatChain_succ]
        conv_rhs => rw [powHeatChain_succ, mul_assoc]
        congr 1
        simpa only [Fin.castSucc_succ, Fin.succ_last] using
          ih (fun i ↦ Y i.succ) (fun i ↦ s i.succ) (fun i ↦ u i.succ)
  rw [hstep (m + 1) X r τ,
    hstep m (fun i ↦ X i.castSucc) (fun i ↦ r i.castSucc) (fun i ↦ τ i.castSucc)]

private lemma cyclicChainTrace_eq_powHeatChain_of_last_pos {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} {X : Fin (k + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    {r : Fin (k + 1) → ℕ} {τ : Fin (k + 1) → ℝ}
    (hτ : ∀ i, 0 ≤ τ i ∧ (r i = 0 ∨ 0 < τ i)) (hlast : 0 < τ (Fin.last k)) :
    cyclicChainTrace S b lam X r τ = hilbertTrace (powHeatChain b lam X r τ) := by
  rw [cyclicChainTrace_eq_cyclicPushOp S b lam heig hfin hs hsumm hX r
    (fun i ↦ (hτ i).1) hlast, cyclicPushOp_def]
  have hcond : ∀ i : Fin (k + 1),
      0 ≤ Function.update τ (Fin.last k) 0 i ∧
        (Function.update r (Fin.last k) 0 i = 0 ∨
          0 < Function.update τ (Fin.last k) 0 i) := by
    intro i
    by_cases hi : i = Fin.last k
    · rw [hi, Function.update_self, Function.update_self]; exact ⟨le_rfl, Or.inl rfl⟩
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact hτ i
  rw [← powHeatChain_mul_absDiracPowHeat_eq_pushAll S b lam heig hX hcond (r (Fin.last k)) hlast,
    ← powHeatFactor_eq_absDiracPowHeat b lam (r (Fin.last k)) hlast]
  congr 1
  have hupd : ∀ (n : ℕ) (Y : Fin (n + 1) → (H →L[ℂ] H)) (rn : Fin (n + 1) → ℕ)
      (tn : Fin (n + 1) → ℝ),
      powHeatChain b lam Y (Function.update rn (Fin.last n) 0)
          (Function.update tn (Fin.last n) 0) *
          powHeatFactor b lam (rn (Fin.last n)) (tn (Fin.last n)) =
        powHeatChain b lam Y rn tn := by
    intro n
    induction n with
    | zero =>
        intro Y rn tn
        rw [powHeatChain_succ, powHeatChain_zero, mul_one, powHeatChain_succ, powHeatChain_zero,
          mul_one]
        have h0 : (0 : Fin 1) = Fin.last 0 := rfl
        rw [h0, Function.update_self, Function.update_self, powHeatFactor_zero_zero, mul_one]
    | succ n ih =>
        intro Y rn tn
        conv_lhs => rw [powHeatChain_succ]
        conv_rhs => rw [powHeatChain_succ]
        have hne0 : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
        rw [mul_assoc, Function.update_of_ne hne0, Function.update_of_ne hne0]
        congr 1
        have hr' : (fun i : Fin (n + 1) ↦ Function.update rn (Fin.last (n + 1)) 0 i.succ) =
            Function.update (fun i ↦ rn i.succ) (Fin.last n) 0 := by
          ext i
          by_cases hi : i = Fin.last n
          · rw [hi, Fin.succ_last, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hi, Function.update_of_ne (by
              rw [← Fin.succ_last]; exact (Fin.succ_injective _).ne hi)]
        have ht' : (fun i : Fin (n + 1) ↦ Function.update tn (Fin.last (n + 1)) 0 i.succ) =
            Function.update (fun i ↦ tn i.succ) (Fin.last n) 0 := by
          ext i
          by_cases hi : i = Fin.last n
          · rw [hi, Fin.succ_last, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hi, Function.update_of_ne (by
              rw [← Fin.succ_last]; exact (Fin.succ_injective _).ne hi)]
        rw [hr', ht']
        simpa only [Fin.succ_last] using
          ih (fun i ↦ Y i.succ) (fun i ↦ rn i.succ) (fun i ↦ tn i.succ)
  exact hupd k X r τ

/-- **FTC slot-splitting identity at the last slot**:
`⟨X₀, …, Xₘ A⟩_t - ⟨A X₀, …, Xₘ⟩_t =
  t * (diracSlotBracket (snoc X [D, A]) m.castSucc t + diracSlotBracket (snoc X [D, A]) (last) t)`.
-/
theorem jloBracket_mul_last_sub_mul_first {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {X : Fin (m + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    {A_op : H →L[ℂ] H} (hA_lip : S.dirac.IsOperatorLipschitz A_op)
    (hA_sm : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) A_op)
    (hdA_sm : IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
      (S.dirac.commutatorCLM S.dense_domain hA_lip))
    {t : ℝ} (ht : 0 < t) :
    jloBracket S b lam (Function.update X (Fin.last m) (X (Fin.last m) * A_op)) t -
        jloBracket S b lam (Function.update X 0 (A_op * X 0)) t =
      (t : ℂ) *
        (diracSlotBracket S b lam (Fin.snoc X (S.dirac.commutatorCLM S.dense_domain hA_lip))
          (Fin.last m).castSucc t +
        diracSlotBracket S b lam (Fin.snoc X (S.dirac.commutatorCLM S.dense_domain hA_lip))
          (Fin.last (m + 1)) t) := by
  let dA : H →L[ℂ] H := S.dirac.commutatorCLM S.dense_domain hA_lip
  let XA : Fin (m + 2) → (H →L[ℂ] H) := Fin.snoc X A_op
  let XdA : Fin (m + 2) → (H →L[ℂ] H) := Fin.snoc X dA
  have hXA : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (XA i) := fun i ↦ by
    cases i using Fin.lastCases with
    | last => simpa [XA] using hA_sm
    | cast j => simpa [XA] using hX j
  have hXdA : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (XdA i) := fun i ↦ by
    cases i using Fin.lastCases with
    | last => simpa [XdA] using hdA_sm
    | cast j => simpa [XdA] using hX j
  have hXdA_l1 : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
      (Function.update XdA (Fin.last m).castSucc
        (XdA (Fin.last m).castSucc * diracSign b lam) i) := fun i ↦ by
    by_cases hi : i = (Fin.last m).castSucc
    · rw [hi, Function.update_self]
      exact isSmoothFor_mul (hXdA _) (isSmoothFor_diracSign S b lam heig)
    · rw [Function.update_of_ne hi]; exact hXdA i
  have hXdA_l2 : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
      (Function.update XdA (Fin.last (m + 1))
        (XdA (Fin.last (m + 1)) * diracSign b lam) i) := fun i ↦ by
    by_cases hi : i = Fin.last (m + 1)
    · rw [hi, Function.update_self]
      exact isSmoothFor_mul (hXdA _) (isSmoothFor_diracSign S b lam heig)
    · rw [Function.update_of_ne hi]; exact hXdA i
  let F : (Fin (m + 2) → ℝ) → ℂ := fun σ ↦
    -((t : ℂ) * (diracSlotTrace S b lam XdA (Fin.last m).castSucc (fun i ↦ t * σ i) +
      diracSlotTrace S b lam XdA (Fin.last (m + 1)) (fun i ↦ t * σ i)))
  let G : (Fin (m + 1) → ℝ) → ℝ → ℂ := fun σ w ↦
    cyclicChainTrace S b lam XA 0 (fun i ↦ t * simplexSplitLast σ w i)
  have hcont_l1 : ContinuousOn (fun σ : Fin (m + 2) → ℝ ↦
      diracSlotTrace S b lam XdA (Fin.last m).castSucc (fun i ↦ t * σ i))
      (simplexSet (m + 1) 1) := by
    simp_rw [diracSlotTrace_def]
    refine (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hXdA_l1
      (Pi.single (Fin.last m).castSucc 1)).comp
      (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).continuousOn ?_
    intro σ hσ
    have hσ' := mem_simplexSet.mp hσ
    refine ⟨fun i ↦ mul_nonneg ht.le (hσ'.1 i), ?_⟩
    rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  have hcont_l2 : ContinuousOn (fun σ : Fin (m + 2) → ℝ ↦
      diracSlotTrace S b lam XdA (Fin.last (m + 1)) (fun i ↦ t * σ i))
      (simplexSet (m + 1) 1) := by
    simp_rw [diracSlotTrace_def]
    refine (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hXdA_l2
      (Pi.single (Fin.last (m + 1)) 1)).comp
      (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).continuousOn ?_
    intro σ hσ
    have hσ' := mem_simplexSet.mp hσ
    refine ⟨fun i ↦ mul_nonneg ht.le (hσ'.1 i), ?_⟩
    rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  have hF_cont : ContinuousOn F (simplexSet (m + 1) 1) :=
    (continuousOn_const.mul (hcont_l1.add hcont_l2)).neg
  have hG_cont : ∀ σ ∈ simplexSet m 1, ContinuousOn (G σ) (Set.Icc 0 (σ (Fin.last m))) := by
    intro σ hσ
    have hmap : Continuous (fun w : ℝ ↦ fun i : Fin (m + 2) ↦ t * simplexSplitLast σ w i) :=
      continuous_pi fun i ↦ continuous_const.mul
        ((continuous_apply i).comp (continuous_simplexSplitLast σ))
    refine (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hXA 0).comp
      hmap.continuousOn fun w hw ↦ ?_
    have hmem := mem_simplexSet.mp (simplexSplitLast_mem hσ hw.1 hw.2)
    refine ⟨fun i ↦ mul_nonneg ht.le (hmem.1 i), ?_⟩
    rw [← Finset.mul_sum, hmem.2, mul_one]; exact ht
  have hG_deriv : ∀ σ ∈ simplexSet m 1, ∀ w ∈ Set.Ioo (0 : ℝ) (σ (Fin.last m)),
      HasDerivAt (G σ) (F (simplexSplitLast σ w)) w := by
    intro σ hσ w hw
    have hw0 : 0 < w := hw.1
    have hwm : 0 < σ (Fin.last m) - w := sub_pos.mpr hw.2
    have htw : 0 < t * w := mul_pos ht hw0
    have htwm : 0 < t * (σ (Fin.last m) - w) := mul_pos ht hwm
    set δ : ℝ := t * (σ (Fin.last m) - w) / 2
    have hδ : 0 < δ := half_pos htwm
    let P : H →L[ℂ] H :=
      powHeatChain b lam (fun i : Fin m ↦ X i.castSucc) 0 (fun i ↦ t * σ i.castSucc) *
        X (Fin.last m)
    let Ltr := traceAbsDiracPowHeatCLM b lam hfin hs hsumm 0 hδ
    let U : Set ℝ := Set.Ioo (0 : ℝ) (σ (Fin.last m) - δ / t)
    have hU_open : IsOpen U := isOpen_Ioo
    have hw_U : w ∈ U := ⟨hw0, by
      dsimp only [δ]
      have : t * (σ (Fin.last m) - w) / 2 / t = (σ (Fin.last m) - w) / 2 := by
        field_simp [ht.ne']
      rw [this]; linarith⟩
    have hG_ev : G σ =ᶠ[𝓝 w] fun u ↦
        Ltr (P * heatOp b lam (t * u) * A_op * heatOp b lam (t * (σ (Fin.last m) - u) - δ)) := by
      filter_upwards [hU_open.mem_nhds hw_U] with u hu
      have hu0 : 0 < u := hu.1
      have hum_δ : δ < t * (σ (Fin.last m) - u) := by
        have h1 : u < σ (Fin.last m) - δ / t := hu.2
        have h2 : δ / t < σ (Fin.last m) - u := by linarith
        have h3 := (div_lt_iff₀ ht).mp h2
        linarith
      have hum : 0 < σ (Fin.last m) - u := by
        have : 0 < t * (σ (Fin.last m) - u) := by linarith
        exact (mul_pos_iff_of_pos_left ht).mp this
      have hmem := mem_simplexSet.mp (simplexSplitLast_mem hσ hu0.le (by linarith))
      have hτ_nn : ∀ i, 0 ≤ t * simplexSplitLast σ u i ∧
          ((0 : Fin (m + 2) → ℕ) i = 0 ∨ 0 < t * simplexSplitLast σ u i) := fun i ↦
        ⟨mul_nonneg ht.le (hmem.1 i), Or.inl rfl⟩
      have hlast_pos : 0 < t * simplexSplitLast σ u (Fin.last (m + 1)) := by
        rw [simplexSplitLast_last]; exact mul_pos ht hum
      dsimp only [G]
      rw [cyclicChainTrace_eq_powHeatChain_of_last_pos S b lam heig hfin hs hsumm hXA
        hτ_nn hlast_pos, powHeatChain_eq_prefix_last_two]
      have h0f : (fun i : Fin m ↦ (0 : Fin (m + 2) → ℕ) i.castSucc.castSucc) = 0 := rfl
      rw [h0f]
      simp only [XA, Pi.zero_apply, Fin.snoc_castSucc, Fin.snoc_last,
        simplexSplitLast_castSucc_castSucc, simplexSplitLast_castSucc_last, simplexSplitLast_last,
        powHeatFactor_zero]
      rw [traceAbsDiracPowHeatCLM_apply, absDiracPowHeat_zero_pow b lam hδ]
      congr 1
      have hsplit_h : heatOp b lam (t * (σ (Fin.last m) - u)) =
          heatOp b lam (t * (σ (Fin.last m) - u) - δ) * heatOp b lam δ := by
        rw [heatOp_mul_heatOp b lam (by linarith) hδ.le, sub_add_cancel]
      rw [hsplit_h]
      simp only [P, mul_assoc]
    have hd1 : HasDerivAt (fun u : ℝ ↦ heatOp b lam (t * u))
        ((t : ℝ) • (-absDiracPowHeat b lam 2 (t * w))) w := by
      have hin : HasDerivAt (fun u : ℝ ↦ t * u) t w := by
        simpa using (hasDerivAt_id w).const_mul t
      exact (hasDerivAt_heatOp b lam htw).scomp w hin
    have hd2 : HasDerivAt (fun u : ℝ ↦ heatOp b lam (t * (σ (Fin.last m) - u) - δ))
        ((-t : ℝ) • (-absDiracPowHeat b lam 2 (t * (σ (Fin.last m) - w) - δ))) w := by
      have hpos2 : 0 < t * (σ (Fin.last m) - w) - δ := by dsimp [δ]; linarith
      have hin : HasDerivAt (fun u : ℝ ↦ t * (σ (Fin.last m) - u) - δ) (-t) w := by
        have h := (((hasDerivAt_const w (σ (Fin.last m))).sub (hasDerivAt_id w)).const_mul
          t).sub_const δ
        simpa using h
      exact (hasDerivAt_heatOp b lam hpos2).scomp w hin
    have hprod_deriv : HasDerivAt
        (fun u : ℝ ↦ P * heatOp b lam (t * u) * A_op *
          heatOp b lam (t * (σ (Fin.last m) - u) - δ))
        ((P * ((t : ℝ) • (-absDiracPowHeat b lam 2 (t * w))) * A_op) *
            heatOp b lam (t * (σ (Fin.last m) - w) - δ) +
          (P * heatOp b lam (t * w) * A_op) *
            ((-t : ℝ) • (-absDiracPowHeat b lam 2 (t * (σ (Fin.last m) - w) - δ)))) w := by
      have hleft : HasDerivAt (fun u : ℝ ↦ P * heatOp b lam (t * u) * A_op)
          (P * ((t : ℝ) • (-absDiracPowHeat b lam 2 (t * w))) * A_op) w :=
        (hd1.const_mul P).mul_const A_op
      exact hleft.mul hd2
    have hLtr_deriv :=
      ((Ltr.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt w hprod_deriv).congr_of_eventuallyEq
        hG_ev
    refine hLtr_deriv.congr_deriv ?_
    change Ltr _ = F (simplexSplitLast σ w)
    rw [traceAbsDiracPowHeatCLM_apply, absDiracPowHeat_zero_pow b lam hδ]
    have hpos2 : 0 < t * (σ (Fin.last m) - w) - δ := by dsimp [δ]; linarith
    have harg_eq : ((P * ((t : ℝ) • (-absDiracPowHeat b lam 2 (t * w))) * A_op) *
          heatOp b lam (t * (σ (Fin.last m) - w) - δ) +
        (P * heatOp b lam (t * w) * A_op) *
          ((-t : ℝ) • (-absDiracPowHeat b lam 2 (t * (σ (Fin.last m) - w) - δ)))) *
        heatOp b lam δ =
        (-((t : ℂ))) •
          (P * diracHeat b lam (t * w) * dA * heatOp b lam (t * (σ (Fin.last m) - w)) +
           P * heatOp b lam (t * w) * dA * diracHeat b lam (t * (σ (Fin.last m) - w))) := by
      rw [add_mul, mul_assoc (P * _ * A_op), heatOp_mul_heatOp b lam hpos2.le hδ.le,
        sub_add_cancel, mul_assoc (P * heatOp b lam (t * w) * A_op), smul_mul_assoc,
        neg_mul, absDiracPowHeat_mul_heatOp b lam 2 hpos2 hδ.le, sub_add_cancel]
      simp only [neg_smul, smul_neg, neg_neg, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul,
        ← Complex.coe_smul]
      rw [neg_add_eq_sub, ← smul_sub, ← neg_sub, smul_neg]
      congr 1; congr 1
      have hcomm :=
        absDiracPowHeat_two_mul_sub_mul_absDiracPowHeat_two S b lam heig hA_lip htw htwm
      calc P * absDiracPowHeat b lam 2 (t * w) * A_op * heatOp b lam (t * (σ (Fin.last m) - w)) -
            P * heatOp b lam (t * w) * A_op *
              absDiracPowHeat b lam 2 (t * (σ (Fin.last m) - w))
          = P * (absDiracPowHeat b lam 2 (t * w) * A_op *
                heatOp b lam (t * (σ (Fin.last m) - w)) -
              heatOp b lam (t * w) * A_op *
                absDiracPowHeat b lam 2 (t * (σ (Fin.last m) - w))) := by
            simp only [mul_sub, mul_assoc]
        _ = P * (diracHeat b lam (t * w) * dA * heatOp b lam (t * (σ (Fin.last m) - w)) +
              heatOp b lam (t * w) * dA * diracHeat b lam (t * (σ (Fin.last m) - w))) := by
            rw [hcomm]
        _ = P * diracHeat b lam (t * w) * dA * heatOp b lam (t * (σ (Fin.last m) - w)) +
              P * heatOp b lam (t * w) * dA * diracHeat b lam (t * (σ (Fin.last m) - w)) := by
            simp only [mul_add, mul_assoc]
    rw [harg_eq, hilbertTrace_smul]
    have htc1 : IsTraceClass (P * diracHeat b lam (t * w) * dA *
        heatOp b lam (t * (σ (Fin.last m) - w))) :=
      isTraceClass_mul_left _ (isTraceClass_heatOp b lam hfin hs hsumm htwm)
    have htc2 : IsTraceClass (P * heatOp b lam (t * w) * dA *
        diracHeat b lam (t * (σ (Fin.last m) - w))) :=
      isTraceClass_mul_left _ (isTraceClass_diracHeat b lam hfin hs hsumm htwm)
    rw [hilbertTrace_add htc1 htc2]
    dsimp only [F]
    rw [neg_mul]
    refine congrArg (fun z : ℂ ↦ -((t : ℂ) * z)) (congrArg₂ (· + ·) ?_ ?_)
    · have hmem := mem_simplexSet.mp (simplexSplitLast_mem hσ hw0.le hw.2.le)
      have hcond1 : ∀ i, 0 ≤ t * simplexSplitLast σ w i ∧
          ((Pi.single (Fin.last m).castSucc 1 : Fin (m + 2) → ℕ) i = 0 ∨
            0 < t * simplexSplitLast σ w i) := fun i ↦ by
        refine ⟨mul_nonneg ht.le (hmem.1 i), ?_⟩
        by_cases hi : i = (Fin.last m).castSucc
        · rw [hi, simplexSplitLast_castSucc_last]; exact Or.inr htw
        · exact Or.inl (Pi.single_eq_of_ne hi _)
      have hlast_pos : 0 < t * simplexSplitLast σ w (Fin.last (m + 1)) := by
        rw [simplexSplitLast_last]; exact htwm
      rw [diracSlotTrace_def,
        cyclicChainTrace_eq_powHeatChain_of_last_pos S b lam heig hfin hs hsumm hXdA_l1
          hcond1 hlast_pos,
        powHeatChain_eq_prefix_last_two]
      congr 1
      have hpref : powHeatChain b lam
          (fun i : Fin m ↦ Function.update XdA (Fin.last m).castSucc
            (XdA (Fin.last m).castSucc * diracSign b lam) i.castSucc.castSucc)
          (fun i : Fin m ↦ (Pi.single (Fin.last m).castSucc 1 : Fin (m + 2) → ℕ)
            i.castSucc.castSucc)
          (fun i : Fin m ↦ t * simplexSplitLast σ w i.castSucc.castSucc) =
          powHeatChain b lam (fun i : Fin m ↦ X i.castSucc) 0 (fun i ↦ t * σ i.castSucc) := by
        have h1 : (fun i : Fin m ↦ Function.update XdA (Fin.last m).castSucc
            (XdA (Fin.last m).castSucc * diracSign b lam) i.castSucc.castSucc) =
            fun i ↦ X i.castSucc := funext fun i ↦ by
          have hne : i.castSucc.castSucc ≠ (Fin.last m).castSucc :=
            (Fin.castSucc_injective _).ne (Fin.castSucc_ne_last i)
          rw [Function.update_of_ne hne]; simp [XdA]
        have h2 : (fun i : Fin m ↦ (Pi.single (Fin.last m).castSucc 1 : Fin (m + 2) → ℕ)
            i.castSucc.castSucc) = 0 := funext fun i ↦
          Pi.single_eq_of_ne ((Fin.castSucc_injective _).ne (Fin.castSucc_ne_last i)) _
        have h3 : (fun i : Fin m ↦ t * simplexSplitLast σ w i.castSucc.castSucc) =
            fun i ↦ t * σ i.castSucc := funext fun i ↦ by rw [simplexSplitLast_castSucc_castSucc]
        rw [h1, h2, h3]
      have hne_l : Fin.last (m + 1) ≠ (Fin.last m).castSucc := (Fin.castSucc_ne_last _).symm
      rw [hpref, Function.update_self, Function.update_of_ne hne_l,
        Pi.single_eq_same, Pi.single_eq_of_ne hne_l]
      simp only [XdA, Fin.snoc_castSucc, Fin.snoc_last, simplexSplitLast_castSucc_last,
        simplexSplitLast_last, powHeatFactor_eq_absDiracPowHeat b lam 1 htw, powHeatFactor_zero]
      simp only [P, mul_assoc]
      rw [← mul_assoc (diracSign b lam), diracSign_mul_absDiracPowHeat_one b lam htw]
    · have hmem := mem_simplexSet.mp (simplexSplitLast_mem hσ hw0.le hw.2.le)
      have hcond2 : ∀ i, 0 ≤ t * simplexSplitLast σ w i ∧
          ((Pi.single (Fin.last (m + 1)) 1 : Fin (m + 2) → ℕ) i = 0 ∨
            0 < t * simplexSplitLast σ w i) := fun i ↦ by
        refine ⟨mul_nonneg ht.le (hmem.1 i), ?_⟩
        by_cases hi : i = Fin.last (m + 1)
        · rw [hi, simplexSplitLast_last]; exact Or.inr htwm
        · exact Or.inl (Pi.single_eq_of_ne hi _)
      have hlast_pos : 0 < t * simplexSplitLast σ w (Fin.last (m + 1)) := by
        rw [simplexSplitLast_last]; exact htwm
      rw [diracSlotTrace_def,
        cyclicChainTrace_eq_powHeatChain_of_last_pos S b lam heig hfin hs hsumm hXdA_l2
          hcond2 hlast_pos,
        powHeatChain_eq_prefix_last_two]
      congr 1
      have hpref : powHeatChain b lam
          (fun i : Fin m ↦ Function.update XdA (Fin.last (m + 1))
            (XdA (Fin.last (m + 1)) * diracSign b lam) i.castSucc.castSucc)
          (fun i : Fin m ↦ (Pi.single (Fin.last (m + 1)) 1 : Fin (m + 2) → ℕ)
            i.castSucc.castSucc)
          (fun i : Fin m ↦ t * simplexSplitLast σ w i.castSucc.castSucc) =
          powHeatChain b lam (fun i : Fin m ↦ X i.castSucc) 0 (fun i ↦ t * σ i.castSucc) := by
        have h1 : (fun i : Fin m ↦ Function.update XdA (Fin.last (m + 1))
            (XdA (Fin.last (m + 1)) * diracSign b lam) i.castSucc.castSucc) =
            fun i ↦ X i.castSucc := funext fun i ↦ by
          rw [Function.update_of_ne (Fin.castSucc_ne_last _)]; simp [XdA]
        have h2 : (fun i : Fin m ↦ (Pi.single (Fin.last (m + 1)) 1 : Fin (m + 2) → ℕ)
            i.castSucc.castSucc) = 0 := funext fun i ↦
          Pi.single_eq_of_ne (Fin.castSucc_ne_last _) _
        have h3 : (fun i : Fin m ↦ t * simplexSplitLast σ w i.castSucc.castSucc) =
            fun i ↦ t * σ i.castSucc := funext fun i ↦ by rw [simplexSplitLast_castSucc_castSucc]
        rw [h1, h2, h3]
      have hne_l : (Fin.last m).castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last _
      rw [hpref, Function.update_of_ne hne_l, Function.update_self,
        Pi.single_eq_of_ne hne_l, Pi.single_eq_same]
      simp only [XdA, Fin.snoc_castSucc, Fin.snoc_last, simplexSplitLast_castSucc_last,
        simplexSplitLast_last, powHeatFactor_eq_absDiracPowHeat b lam 1 htwm, powHeatFactor_zero]
      simp only [P, mul_assoc]
      rw [diracSign_mul_absDiracPowHeat_one b lam htwm]
  have hftc := simplexIntegral_ftc_last zero_le_one hF_cont hG_cont hG_deriv
  have hlhs_ftc : simplexIntegral (m + 1) F 1 =
      -((t : ℂ) * (diracSlotBracket S b lam XdA (Fin.last m).castSucc t +
        diracSlotBracket S b lam XdA (Fin.last (m + 1)) t)) := by
    simp only [F]
    rw [simplexIntegral_neg, simplexIntegral_const_mul,
      simplexIntegral_add zero_le_one hcont_l1 hcont_l2, diracSlotBracket_def, diracSlotBracket_def]
  have hG_end : ∀ σ ∈ simplexSet m 1,
      G σ (σ (Fin.last m)) =
        cyclicChainTrace S b lam (Function.update X 0 (A_op * X 0)) 0 (fun i ↦ t * σ i) := by
    intro σ hσ
    have hσ' := mem_simplexSet.mp hσ
    have hmem := mem_simplexSet.mp (simplexSplitLast_mem hσ (hσ'.1 (Fin.last m)) le_rfl)
    have hsum : 0 < ∑ i : Fin (m + 2), t * simplexSplitLast σ (σ (Fin.last m)) i := by
      rw [← Finset.mul_sum, hmem.2, mul_one]; exact ht
    dsimp only [G]
    rw [← cyclicChainTrace_comp_finRotate_pow S b lam heig hfin hs hsumm hXA 0
      (fun i ↦ mul_nonneg ht.le (hmem.1 i)) hsum (m + 1)]
    let rot : Equiv.Perm (Fin (m + 2)) := finRotate (m + 2) ^ (m + 1)
    have hrot0 : rot 0 = Fin.last (m + 1) := Fin.ext (by
      rw [val_finRotate_pow (Nat.succ_pos _) (m + 1) 0]; simp [Nat.mod_eq_of_lt])
    have hrots : ∀ i : Fin (m + 1), rot i.succ = i.castSucc := fun i ↦ Fin.ext (by
      rw [val_finRotate_pow (Nat.succ_pos _) (m + 1) i.succ]
      have h1 : i.1 + 1 + (m + 1) = (m + 2) + i.1 := by omega
      simp only [Fin.val_succ, Fin.val_castSucc, h1, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (lt_trans i.isLt (Nat.lt_succ_self _)))
    have hτ0 : t * simplexSplitLast σ (σ (Fin.last m)) (rot 0) = 0 := by
      rw [hrot0, simplexSplitLast_last, sub_self, mul_zero]
    have hsum_rot : 0 < ∑ i : Fin (m + 2), t * simplexSplitLast σ (σ (Fin.last m)) (rot i) := by
      rw [Equiv.sum_comp rot (fun i ↦ t * simplexSplitLast σ (σ (Fin.last m)) i)]; exact hsum
    rw [cyclicChainTrace_fuse_zero_head S b lam heig hfin hs hsumm (fun i ↦ hXA (rot i))
      rfl (fun i ↦ mul_nonneg ht.le (hmem.1 (rot i))) hτ0 hsum_rot]
    have hX_eq : Function.update (fun i : Fin (m + 1) ↦ XA (rot i.succ)) 0
        (XA (rot 0) * XA (rot 1)) = Function.update X 0 (A_op * X 0) := by
      ext i
      by_cases hi : i = 0
      · rw [hi]
        have h1 : (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ := rfl
        rw [Function.update_self, Function.update_self, hrot0, h1, hrots 0]
        simp [XA]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, hrots i]
        simp [XA]
    have hτ_eq : (fun i : Fin (m + 1) ↦ t * simplexSplitLast σ (σ (Fin.last m)) (rot i.succ)) =
        fun i ↦ t * σ i := funext fun i ↦ by
      rw [hrots i]
      cases i using Fin.lastCases with
      | last => rw [simplexSplitLast_castSucc_last]
      | cast j => rw [simplexSplitLast_castSucc_castSucc]
    rw [hX_eq, hτ_eq]; rfl
  have hG_zero : ∀ σ ∈ simplexSet m 1,
      G σ 0 = cyclicChainTrace S b lam
        (Function.update X (Fin.last m) (X (Fin.last m) * A_op)) 0 (fun i ↦ t * σ i) := by
    intro σ hσ
    have hσ' := mem_simplexSet.mp hσ
    have hmem := mem_simplexSet.mp (simplexSplitLast_mem hσ le_rfl (hσ'.1 (Fin.last m)))
    have hsum : 0 < ∑ i : Fin (m + 2), t * simplexSplitLast σ 0 i := by
      rw [← Finset.mul_sum, hmem.2, mul_one]; exact ht
    dsimp only [G]
    rw [← cyclicChainTrace_comp_finRotate_pow S b lam heig hfin hs hsumm hXA 0
      (fun i ↦ mul_nonneg ht.le (hmem.1 i)) hsum m]
    let rot : Equiv.Perm (Fin (m + 2)) := finRotate (m + 2) ^ m
    have hrot0 : rot 0 = (Fin.last m).castSucc := Fin.ext (by
      rw [val_finRotate_pow (Nat.succ_pos _) m 0]; simp [Nat.mod_eq_of_lt])
    have hrot1 : rot (0 : Fin (m + 1)).succ = Fin.last (m + 1) := Fin.ext (by
      rw [val_finRotate_pow (Nat.succ_pos _) m (0 : Fin (m + 1)).succ]
      simp [Nat.mod_eq_of_lt, add_comm])
    have hrot_succ : ∀ j : Fin m, rot j.succ.succ = j.castSucc.castSucc := fun j ↦ Fin.ext (by
      rw [val_finRotate_pow (Nat.succ_pos _) m j.succ.succ]
      have hj := j.isLt
      have h1 : j.1 + 1 + 1 + m = (m + 2) + j.1 := by omega
      simp only [Fin.val_succ, Fin.val_castSucc, h1, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (lt_trans hj (by omega : m < m + 2)))
    have hτ0 : t * simplexSplitLast σ 0 (rot 0) = 0 := by
      rw [hrot0, simplexSplitLast_castSucc_last, mul_zero]
    have hsum_rot : 0 < ∑ i : Fin (m + 2), t * simplexSplitLast σ 0 (rot i) := by
      rw [Equiv.sum_comp rot (fun i ↦ t * simplexSplitLast σ 0 i)]; exact hsum
    rw [cyclicChainTrace_fuse_zero_head S b lam heig hfin hs hsumm (fun i ↦ hXA (rot i))
      rfl (fun i ↦ mul_nonneg ht.le (hmem.1 (rot i))) hτ0 hsum_rot]
    have hXl_sm : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        (Function.update X (Fin.last m) (X (Fin.last m) * A_op) i) := fun i ↦ by
      by_cases hi : i = Fin.last m
      · rw [hi, Function.update_self]; exact isSmoothFor_mul (hX _) hA_sm
      · rw [Function.update_of_ne hi]; exact hX i
    have hsum_t : 0 < ∑ i : Fin (m + 1), t * σ i := by
      rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
    rw [← cyclicChainTrace_comp_finRotate_pow S b lam heig hfin hs hsumm hXl_sm 0
      (fun i ↦ mul_nonneg ht.le (hσ'.1 i)) hsum_t m]
    let rot2 : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ m
    have hrot2_0 : rot2 0 = Fin.last m := Fin.ext (by
      rw [val_finRotate_pow (Nat.succ_pos _) m 0]; simp [Nat.mod_eq_of_lt])
    have hrot2_s : ∀ j : Fin m, rot2 j.succ = j.castSucc := fun j ↦ Fin.ext (by
      rw [val_finRotate_pow (Nat.succ_pos _) m j.succ]
      have h1 : j.1 + 1 + m = (m + 1) + j.1 := by omega
      simp only [Fin.val_succ, Fin.val_castSucc, h1, Nat.add_mod_left,
        Nat.mod_eq_of_lt (lt_trans j.isLt (Nat.lt_succ_self m))])
    have hX_eq : Function.update (fun i : Fin (m + 1) ↦ XA (rot i.succ)) 0
        (XA (rot 0) * XA (rot 1)) =
        fun i ↦ Function.update X (Fin.last m) (X (Fin.last m) * A_op) (rot2 i) := by
      ext i
      cases i using Fin.cases with
      | zero =>
          have h1 : (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ := rfl
          rw [Function.update_self, hrot2_0, Function.update_self, hrot0, h1, hrot1]
          simp [XA]
      | succ j =>
          rw [Function.update_of_ne (Fin.succ_ne_zero j), hrot2_s j,
            Function.update_of_ne (Fin.castSucc_ne_last j), hrot_succ j]
          simp [XA]
    have hτ_eq : (fun i : Fin (m + 1) ↦ t * simplexSplitLast σ 0 (rot i.succ)) =
        fun i ↦ t * σ (rot2 i) := funext fun i ↦ by
      cases i using Fin.cases with
      | zero => rw [hrot1, hrot2_0, simplexSplitLast_last, sub_zero]
      | succ j => rw [hrot_succ j, hrot2_s j, simplexSplitLast_castSucc_castSucc]
    rw [hX_eq, hτ_eq]; rfl
  have hcont_first : ContinuousOn (fun σ : Fin (m + 1) → ℝ ↦
      cyclicChainTrace S b lam (Function.update X 0 (A_op * X 0)) 0 (fun i ↦ t * σ i))
      (simplexSet m 1) := by
    have hsm : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        (Function.update X 0 (A_op * X 0) i) := fun i ↦ by
      by_cases hi : i = 0
      · rw [hi, Function.update_self]; exact isSmoothFor_mul hA_sm (hX 0)
      · rw [Function.update_of_ne hi]; exact hX i
    refine (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hsm 0).comp
      (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).continuousOn ?_
    intro σ hσ
    have hσ' := mem_simplexSet.mp hσ
    refine ⟨fun i ↦ mul_nonneg ht.le (hσ'.1 i), ?_⟩
    rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  have hcont_last : ContinuousOn (fun σ : Fin (m + 1) → ℝ ↦
      cyclicChainTrace S b lam (Function.update X (Fin.last m) (X (Fin.last m) * A_op)) 0
        (fun i ↦ t * σ i)) (simplexSet m 1) := by
    have hsm : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        (Function.update X (Fin.last m) (X (Fin.last m) * A_op) i) := fun i ↦ by
      by_cases hi : i = Fin.last m
      · rw [hi, Function.update_self]; exact isSmoothFor_mul (hX _) hA_sm
      · rw [Function.update_of_ne hi]; exact hX i
    refine (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hsm 0).comp
      (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).continuousOn ?_
    intro σ hσ
    have hσ' := mem_simplexSet.mp hσ
    refine ⟨fun i ↦ mul_nonneg ht.le (hσ'.1 i), ?_⟩
    rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  have hrhs_ftc : simplexIntegral m (fun σ ↦ G σ (σ (Fin.last m)) - G σ 0) 1 =
      jloBracket S b lam (Function.update X 0 (A_op * X 0)) t -
        jloBracket S b lam (Function.update X (Fin.last m) (X (Fin.last m) * A_op)) t := by
    rw [simplexIntegral_congr zero_le_one (fun σ hσ ↦ by rw [hG_end σ hσ, hG_zero σ hσ]),
      simplexIntegral_sub zero_le_one hcont_first hcont_last, jloBracket_def, jloBracket_def]
  rw [hlhs_ftc, hrhs_ftc] at hftc
  linear_combination hftc

/-- **Slot-splitting identity at any slot `j : Fin (m + 1)`** for an `(m + 2)`-tuple `U` whose
entry `U j.succ` equals `[D, A]`. -/
theorem jloBracket_split_slot {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {U : Fin (m + 2) → (H →L[ℂ] H)}
    (hU : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (U i))
    (j : Fin (m + 1)) {A_op : H →L[ℂ] H} (hA_lip : S.dirac.IsOperatorLipschitz A_op)
    (hA_sm : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) A_op)
    (hUj : U j.succ = S.dirac.commutatorCLM S.dense_domain hA_lip)
    {t : ℝ} (ht : 0 < t) :
    let X := Fin.removeNth j.succ U
    jloBracket S b lam (Function.update X j (X j * A_op)) t -
        jloBracket S b lam
          (Function.update X (finRotate (m + 1) j) (A_op * X (finRotate (m + 1) j))) t =
      (t : ℂ) * (diracSlotBracket S b lam U j.castSucc t +
        diracSlotBracket S b lam U j.succ t) := by
  intro X
  have hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i) := fun i ↦ by
    dsimp only [X, Fin.removeNth]; exact hU _
  have hdA_sm : IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
      (S.dirac.commutatorCLM S.dense_domain hA_lip) := by
    rw [← hUj]; exact hU j.succ
  let rot1 : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ (j.1 + 1)
  let Xrot : Fin (m + 1) → (H →L[ℂ] H) := fun i ↦ X (rot1 i)
  have hrot1_last : rot1 (Fin.last m) = j := Fin.ext (by
    rw [val_finRotate_pow (Nat.succ_pos m) (j.1 + 1) (Fin.last m), Fin.val_last]
    have h1 : m + (j.1 + 1) = (m + 1) + j.1 := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt])
  have hrot1_zero : rot1 0 = finRotate (m + 1) j := Fin.ext (by
    rw [val_finRotate_pow (Nat.succ_pos m) (j.1 + 1) 0, Fin.val_zero, zero_add]
    have h1 : ((finRotate (m + 1) j : Fin (m + 1)) : ℕ) = (j.1 + 1) % (m + 1) := by
      simpa using val_finRotate_pow (Nat.succ_pos m) 1 j
    exact h1.symm)
  have hXr_sm : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
      (Function.update X j (X j * A_op) i) := fun i ↦ by
    by_cases hi : i = j
    · rw [hi, Function.update_self]; exact isSmoothFor_mul (hX j) hA_sm
    · rw [Function.update_of_ne hi]; exact hX i
  have hXl_sm : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
      (Function.update X (finRotate (m + 1) j)
        (A_op * X (finRotate (m + 1) j)) i) := fun i ↦ by
    by_cases hi : i = finRotate (m + 1) j
    · rw [hi, Function.update_self]; exact isSmoothFor_mul hA_sm (hX _)
    · rw [Function.update_of_ne hi]; exact hX i
  have hl1 : jloBracket S b lam (Function.update X j (X j * A_op)) t =
      jloBracket S b lam (Function.update Xrot (Fin.last m) (Xrot (Fin.last m) * A_op)) t := by
    rw [← jloBracket_comp_finRotate_pow S b lam heig hfin hs hsumm hXr_sm (j.1 + 1) ht]
    congr 1; ext i
    by_cases hi : i = Fin.last m
    · rw [hi, hrot1_last, Function.update_self, Function.update_self]
      dsimp only [Xrot]; rw [hrot1_last]
    · have hne : rot1 i ≠ j := fun h ↦ hi (rot1.injective (h.trans hrot1_last.symm))
      rw [Function.update_of_ne hne, Function.update_of_ne hi]
  have hl2 : jloBracket S b lam
        (Function.update X (finRotate (m + 1) j) (A_op * X (finRotate (m + 1) j))) t =
      jloBracket S b lam (Function.update Xrot 0 (A_op * Xrot 0)) t := by
    rw [← jloBracket_comp_finRotate_pow S b lam heig hfin hs hsumm hXl_sm (j.1 + 1) ht]
    congr 1; ext i
    by_cases hi : i = 0
    · rw [hi, hrot1_zero, Function.update_self, Function.update_self]
      dsimp only [Xrot]; rw [hrot1_zero]
    · have hne : rot1 i ≠ finRotate (m + 1) j :=
        fun h ↦ hi (rot1.injective (h.trans hrot1_zero.symm))
      rw [Function.update_of_ne hne, Function.update_of_ne hi]
  rw [hl1, hl2, jloBracket_mul_last_sub_mul_first S b lam heig hfin hs hsumm
    (fun i ↦ hX (rot1 i)) hA_lip hA_sm hdA_sm ht]
  let rot2 : Equiv.Perm (Fin (m + 2)) := finRotate (m + 2) ^ (j.1 + 2)
  have hsnoc_eq : Fin.snoc Xrot (S.dirac.commutatorCLM S.dense_domain hA_lip) =
      fun i ↦ U (rot2 i) := by
    ext i
    cases i using Fin.lastCases with
    | last =>
        rw [Fin.snoc_last, ← hUj]
        have hidx : rot2 (Fin.last (m + 1)) = j.succ := Fin.ext (by
          rw [val_finRotate_pow (Nat.succ_pos _) (j.1 + 2) (Fin.last (m + 1)), Fin.val_last,
            Fin.val_succ]
          have hj := j.isLt
          have h1 : m + 1 + (j.1 + 2) = (m + 2) + (j.1 + 1) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])
        rw [hidx]
    | cast r =>
        rw [Fin.snoc_castSucc]
        dsimp only [Xrot, X, Fin.removeNth]
        have hidx : j.succ.succAbove (rot1 r) = rot2 r.castSucc := Fin.ext (by
          rw [val_finRotate_pow (Nat.succ_pos _) (j.1 + 2) r.castSucc, Fin.val_castSucc]
          have hr1 : (rot1 r : ℕ) = (r.1 + (j.1 + 1)) % (m + 1) :=
            val_finRotate_pow (Nat.succ_pos m) (j.1 + 1) r
          have hj := j.isLt
          have hr := r.isLt
          by_cases hlt : r.1 + (j.1 + 1) < m + 1
          · have hrot1_val : (rot1 r : ℕ) = r.1 + (j.1 + 1) := by rw [hr1, Nat.mod_eq_of_lt hlt]
            have hsucc_eq : j.succ.succAbove (rot1 r) = (rot1 r).succ :=
              Fin.succAbove_of_le_castSucc j.succ (rot1 r) (by
                rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc, hrot1_val]; omega)
            rw [hsucc_eq, Fin.val_succ, hrot1_val, Nat.mod_eq_of_lt (by omega)]
            omega
          · have hrot1_val : (rot1 r : ℕ) = r.1 + (j.1 + 1) - (m + 1) := by
              have h1 : r.1 + (j.1 + 1) = (m + 1) + (r.1 + (j.1 + 1) - (m + 1)) := by omega
              have h2 : r.1 + (j.1 + 1) - (m + 1) < m + 1 := by omega
              calc (rot1 r : ℕ) = ((m + 1) + (r.1 + (j.1 + 1) - (m + 1))) % (m + 1) := by
                    rw [hr1, ← h1]
                _ = r.1 + (j.1 + 1) - (m + 1) := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt h2]
            have hcast_eq : j.succ.succAbove (rot1 r) = (rot1 r).castSucc :=
              Fin.succAbove_of_castSucc_lt j.succ (rot1 r) (by
                rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hrot1_val]; omega)
            rw [hcast_eq, Fin.val_castSucc, hrot1_val]
            have h1 : r.1 + (j.1 + 2) = (m + 2) + (r.1 + (j.1 + 1) - (m + 1)) := by omega
            have h2 : r.1 + (j.1 + 1) - (m + 1) < m + 2 := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2])
        rw [hidx]
  have hsym1 : rot2.symm j.castSucc = (Fin.last m).castSucc := by
    apply rot2.injective; rw [rot2.apply_symm_apply]
    refine Fin.ext ?_
    rw [val_finRotate_pow (Nat.succ_pos _) (j.1 + 2) (Fin.last m).castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hj := j.isLt
    have h1 : m + (j.1 + 2) = (m + 2) + j.1 := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hsym2 : rot2.symm j.succ = Fin.last (m + 1) := by
    apply rot2.injective; rw [rot2.apply_symm_apply]
    refine Fin.ext ?_
    rw [val_finRotate_pow (Nat.succ_pos _) (j.1 + 2) (Fin.last (m + 1)),
      Fin.val_last, Fin.val_succ]
    have hj := j.isLt
    have h1 : m + 1 + (j.1 + 2) = (m + 2) + (j.1 + 1) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsnoc_eq, ← hsym1, ← hsym2,
    diracSlotBracket_comp_finRotate_pow S b lam heig hfin hs hsumm hU j.castSucc (j.1 + 2) ht,
    diracSlotBracket_comp_finRotate_pow S b lam heig hfin hs hsumm hU j.succ (j.1 + 2) ht]

/-- Moving `E.grading` from slot `j` to slot `0` in a chain of odd operators multiplies the
`cyclicChainTrace` by `(-1) ^ j.1`. -/
theorem cyclicChainTrace_move_grading_left {κ : Type*} (E : EvenSpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {Y : Fin (m + 1) → (H →L[ℂ] H)}
    (hY : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac E.toSpectralTriple) (Y i))
    (hodd : ∀ i, E.grading * Y i = -(Y i * E.grading))
    (j : Fin (m + 1)) {τ : Fin (m + 1) → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (hsum : 0 < ∑ i : Fin (m + 1), τ i) :
    cyclicChainTrace E.toSpectralTriple b lam
        (Function.update Y j (E.grading * Y j)) 0 τ =
      (-1 : ℂ) ^ j.1 *
        cyclicChainTrace E.toSpectralTriple b lam
          (Function.update Y 0 (E.grading * Y 0)) 0 τ := by
  let S := E.toSpectralTriple
  have hγ_sm : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) E.grading :=
    isSmoothFor_grading E b lam heig
  have hYu : ∀ (k : Fin (m + 1)) (i : Fin (m + 1)),
      IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        (Function.update Y k (E.grading * Y k) i) := fun k i ↦ by
    by_cases hi : i = k
    · rw [hi, Function.update_self]; exact isSmoothFor_mul hγ_sm (hY k)
    · rw [Function.update_of_ne hi]; exact hY i
  have ht1 := tendsto_powHeatChain_cyclicChainTrace S b lam heig hfin hs hsumm (hYu j) 0 hτ hsum
  have ht2 := tendsto_powHeatChain_cyclicChainTrace S b lam heig hfin hs hsumm (hYu 0) 0 hτ hsum
  have hpow_move : ∀ {n : ℕ} (Z : Fin (n + 1) → (H →L[ℂ] H))
      (hZodd : ∀ i, E.grading * Z i = -(Z i * E.grading))
      (u : Fin (n + 1) → ℝ) (hu : ∀ i, 0 ≤ u i) (k : Fin (n + 1)),
      powHeatChain b lam (Function.update Z k (E.grading * Z k)) 0 u =
        (-1 : ℂ) ^ k.1 • powHeatChain b lam (Function.update Z 0 (E.grading * Z 0)) 0 u := by
    intro n
    induction n with
    | zero =>
        intro Z _ u _ k
        have hk : k = 0 := Fin.eq_zero k
        subst hk; simp
    | succ n ih =>
        intro Z hZodd u hu k
        cases k using Fin.cases with
        | zero => simp
        | succ k' =>
            rw [powHeatChain_succ, Function.update_of_ne (Fin.succ_ne_zero k').symm]
            have h0f : (fun i : Fin (n + 1) ↦ (0 : Fin (n + 2) → ℕ) i.succ) = 0 := rfl
            have h00 : (0 : Fin (n + 2) → ℕ) 0 = 0 := rfl
            have hupd : (fun i : Fin (n + 1) ↦
                Function.update Z k'.succ (E.grading * Z k'.succ) i.succ) =
                Function.update (fun i : Fin (n + 1) ↦ Z i.succ) k'
                  (E.grading * Z k'.succ) := by
              ext i
              by_cases hi : i = k'
              · rw [hi, Function.update_self, Function.update_self]
              · rw [Function.update_of_ne hi,
                  Function.update_of_ne ((Fin.succ_injective _).ne hi)]
            rw [hupd, h0f, h00, ih (fun i ↦ Z i.succ) (fun i ↦ hZodd i.succ) (fun i ↦ u i.succ)
              (fun i ↦ hu i.succ) k']
            have hleft : powHeatChain b lam
                (Function.update (fun i : Fin (n + 1) ↦ Z i.succ) 0
                  (E.grading * Z (0 : Fin (n + 1)).succ))
                0 (fun i ↦ u i.succ) =
                E.grading * powHeatChain b lam (fun i : Fin (n + 1) ↦ Z i.succ) 0
                  (fun i ↦ u i.succ) := by
              rw [powHeatChain_succ, powHeatChain_succ, Function.update_self]
              have hr : (fun i : Fin n ↦ Function.update (fun l : Fin (n + 1) ↦ Z l.succ) 0
                  (E.grading * Z (0 : Fin (n + 1)).succ) i.succ) = fun i ↦ Z i.succ.succ :=
                funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
              rw [hr]; simp only [mul_assoc]
            rw [hleft, mul_smul_comm]
            have hcomm_u0 : powHeatFactor b lam 0 (u 0) * E.grading =
                E.grading * powHeatFactor b lam 0 (u 0) := by
              rw [powHeatFactor_zero, (heatOp_commute_grading E b lam heig (hu 0)).symm]
            have hanti0 : Z 0 * E.grading = -(E.grading * Z 0) := by
              rw [hZodd 0, neg_neg]
            calc (-1 : ℂ) ^ k'.1 • (Z 0 * powHeatFactor b lam 0 (u 0) *
                    (E.grading * powHeatChain b lam (fun i ↦ Z i.succ) 0 (fun i ↦ u i.succ)))
                = (-1 : ℂ) ^ k'.1 • (Z 0 * (powHeatFactor b lam 0 (u 0) * E.grading) *
                    powHeatChain b lam (fun i ↦ Z i.succ) 0 (fun i ↦ u i.succ)) := by
                  simp only [mul_assoc]
              _ = (-1 : ℂ) ^ k'.1 • ((Z 0 * E.grading) * powHeatFactor b lam 0 (u 0) *
                    powHeatChain b lam (fun i ↦ Z i.succ) 0 (fun i ↦ u i.succ)) := by
                  rw [hcomm_u0]; simp only [mul_assoc]
              _ = (-1 : ℂ) ^ k'.1 • (-(E.grading * Z 0) * powHeatFactor b lam 0 (u 0) *
                    powHeatChain b lam (fun i ↦ Z i.succ) 0 (fun i ↦ u i.succ)) := by
                  rw [hanti0]
              _ = (-1 : ℂ) ^ k'.succ.1 •
                    powHeatChain b lam (Function.update Z 0 (E.grading * Z 0)) 0 u := by
                  have hr : (fun i : Fin (n + 1) ↦
                      Function.update Z 0 (E.grading * Z 0) i.succ) = fun i ↦ Z i.succ :=
                    funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
                  rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
                  conv_rhs =>
                    rw [powHeatChain_succ, Function.update_self, h0f, h00, hr]
                  simp only [neg_mul, smul_neg, mul_assoc]
  have hev : (fun ε : ℝ ↦ hilbertTrace (powHeatChain b lam
      (Function.update Y j (E.grading * Y j)) 0 (fun i ↦ τ i + ε))) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      fun ε : ℝ ↦ (-1 : ℂ) ^ j.1 * hilbertTrace (powHeatChain b lam
        (Function.update Y 0 (E.grading * Y 0)) 0 (fun i ↦ τ i + ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hu : ∀ i, 0 ≤ τ i + ε := fun i ↦ by linarith [hτ i, Set.mem_Ioi.mp hε]
    rw [hpow_move Y hodd (fun i ↦ τ i + ε) hu j, hilbertTrace_smul]
  exact tendsto_nhds_unique (ht1.congr' hev) (tendsto_const_nhds.mul ht2)

/-- Fusing a commuting head slot `X 0` into `X 0 * X 1` produces a weighted `simplexIntegral` with
weight `σ (Fin.last m)`. -/
theorem jloBracket_fuse_head_comm {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {X : Fin (m + 2) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (hcomm : ∀ {u : ℝ}, 0 < u → X 0 * heatOp b lam u = heatOp b lam u * X 0)
    {t : ℝ} (ht : 0 < t) :
    jloBracket S b lam X t =
      simplexIntegral m (fun σ ↦ (σ (Fin.last m) : ℂ) *
        cyclicChainTrace S b lam
          (Function.update (fun i : Fin (m + 1) ↦ X i.succ) 0 (X 0 * X 1)) 0
          (fun i ↦ t * σ i)) 1 := by
  let X' : Fin (m + 1) → (H →L[ℂ] H) :=
    Function.update (fun i : Fin (m + 1) ↦ X i.succ) 0 (X 0 * X 1)
  have hX' : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X' i) := fun i ↦ by
    dsimp only [X']
    by_cases hi : i = 0
    · rw [hi, Function.update_self]; exact isSmoothFor_mul (hX 0) (hX 1)
    · rw [Function.update_of_ne hi]; exact hX i.succ
  let g : (Fin (m + 1) → ℝ) → ℂ := fun σ ↦ cyclicChainTrace S b lam X' 0 (fun i ↦ t * σ i)
  have hg_cont : ContinuousOn g (simplexSet m 1) := by
    refine (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hX' 0).comp
      (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).continuousOn ?_
    intro σ hσ
    have hσ' := mem_simplexSet.mp hσ
    refine ⟨fun i ↦ mul_nonneg ht.le (hσ'.1 i), ?_⟩
    rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  have hfuse_cont : ContinuousOn (fun σ : Fin (m + 2) → ℝ ↦ g (simplexFuseLast σ))
      (simplexSet (m + 1) 1) :=
    hg_cont.comp continuous_simplexFuseLast.continuousOn fun σ hσ ↦ simplexFuseLast_mem hσ
  rw [jloBracket_def]
  have hcongr : ∀ σ ∈ simplexSet (m + 1) 1,
      cyclicChainTrace S b lam X 0 (fun i ↦ t * σ i) =
        g (simplexFuseLast (σ ∘ finRotate (m + 2))) := by
    intro σ hσ
    have hσ' := mem_simplexSet.mp hσ
    have hsum : 0 < ∑ i : Fin (m + 2), t * σ i := by
      rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
    rw [cyclicChainTrace_fuse_head_comm S b lam heig hfin hs hsumm hX hcomm rfl
      (fun i ↦ mul_nonneg ht.le (hσ'.1 i)) hsum]
    dsimp only [g, X']
    congr 1; ext i
    cases i using Fin.lastCases with
    | last =>
        rw [Function.update_self, simplexFuseLast_last, Function.comp_apply, Function.comp_apply,
          finRotate_last]
        have hr : finRotate (m + 2) (Fin.last m).castSucc = Fin.last (m + 1) :=
          Fin.ext (by rw [coe_finRotate, ite_eq_right (Fin.castSucc_ne_last _)]; rfl)
        rw [hr, mul_add]
    | cast j =>
        rw [Function.update_of_ne (Fin.castSucc_ne_last j), simplexFuseLast_castSucc,
          Function.comp_apply]
        have hr : finRotate (m + 2) j.castSucc.castSucc = j.castSucc.succ :=
          Fin.ext (by rw [coe_finRotate, ite_eq_right (Fin.castSucc_ne_last _)]; rfl)
        rw [hr]
  rw [simplexIntegral_congr zero_le_one hcongr,
    simplexIntegral_comp_finRotate zero_le_one hfuse_cont,
    simplexIntegral_fuse_last zero_le_one hg_cont]

end JloBracketIdentities

end ConnesMoscovici
end TauCeti
end
