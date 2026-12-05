module

public import PaperLib.LinearAlgebra.RootSystem.QuantumBruhat

import Mathlib.Tactic.Group
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced

/-!
# Rank-Two ($A_2$) Paths in the Quantum Bruhat Graph

Rank-2 ($A_2$) path combinatorics of the quantum Bruhat graph $\mathrm{QBG}(W)$ for a finite
reduced crystallographic root pairing `P : RootPairing ι R M N` with base `b : P.Base` and
symmetric integer Cartan pairing `hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i`
(including all simply-laced types via `TauCeti.pairingIn_comm_of_isSimplyLaced`).

## Main declarations

* Local rank-2 root, coroot, and braid identities (`namespace PaperLib`):
  `PaperLib.ofIdx_reflectionPerm_eq_mul_mul`, `PaperLib.ofIdx_mul_ofIdx_eq_left`,
  `PaperLib.root_reflectionPerm_of_pairingIn_neg_one`,
  `PaperLib.coroot_reflectionPerm_of_pairingIn_neg_one`,
  `PaperLib.coroot'_reflectionPerm_of_pairingIn_neg_one`,
  `PaperLib.reflectionPerm_comm_of_pairingIn_neg_one`,
  `PaperLib.ofIdx_braid_of_pairingIn_neg_one`, `PaperLib.ofIdx_mul_ofIdx_eq_right`.
* Rank-2 root, height, and Weyl-group identities: `TauCeti.ofIdx_reflectionPerm_eq_mul_mul`,
  `TauCeti.ofIdx_mul_ofIdx_eq_left`, `TauCeti.root_reflectionPerm_of_pairingIn_neg_one`,
  `TauCeti.reflectionPerm_comm_of_pairingIn_neg_one`, `TauCeti.ofIdx_braid_of_pairingIn_neg_one`,
  `TauCeti.ofIdx_mul_ofIdx_eq_right`, `TauCeti.height_reflectionPerm_of_pairingIn_neg_one`.
* Three-step $A_2$ QBG path characterizations and sign profiles: `TauCeti.qbg_qqq_iff`,
  `TauCeti.qbg_qqq_signs`, `TauCeti.qbg_bqbq_iff`, `TauCeti.qbg_bqbq_signs`,
  `TauCeti.qbg_bqbb_iff`, `TauCeti.qbg_bqbb_signs`, `TauCeti.qbg_qbbq_iff`,
  `TauCeti.qbg_qbbq_signs`, `TauCeti.qbg_bbqq_iff`, `TauCeti.qbg_bbqq_signs`,
  `TauCeti.qbg_bbqb_iff`, `TauCeti.qbg_bbqb_signs`, `TauCeti.qbg_qbbb_iff`,
  `TauCeti.qbg_qbbb_signs`, `TauCeti.not_qbg_qbq`, `TauCeti.qbg_bqq_iff`, `TauCeti.qbg_bqq_signs`,
  `TauCeti.qbg_bbb_iff`, `TauCeti.qbg_bbb_signs`.
* Two-step $A_2$ QBG path equivalences and mutual exclusion: `TauCeti.not_qbg_twoStep_qq_mid`,
  `TauCeti.not_qbg_twoStep_qq_sum`, `TauCeti.qbg_twoStep_bb_mid_iff`,
  `TauCeti.qbg_twoStep_bb_sum_iff`, `TauCeti.qbg_twoStep_bb_iff`, `TauCeti.qbg_twoStep_bq_iff`,
  `TauCeti.qbg_twoStep_qb_iff`, `TauCeti.qbg_twoStep_qq_mid_iff`, `TauCeti.qbg_twoStep_qq_sum_iff`,
  `TauCeti.qbg_twoStep_qq_iff`, `TauCeti.qbg_twoStep_mid_cases`, `TauCeti.qbg_twoStep_sum_cases`,
  `TauCeti.qbg_twoStep_iff`, `TauCeti.not_qbg_twoStep_mid_and_sum`.
* Type-$A_2$ counterexample to un-repaired `lem:bbqq`:
  `TauCeti.exists_counterexample_bbqq_unrepaired_typeA_two`.
-/

public section

namespace TauCeti

open RootPairing.weylGroup (ofIdx)

universe u v w x

private lemma not_iff_not_not (p q : Prop) : (¬ p ↔ ¬ ¬ q) ↔ (p ↔ ¬ q) := by tauto

/-! ### Rank-2 root and Weyl group identities -/

section RootPairingBasic

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- The reflection in `s_α(β)` equals `s_α s_β s_α`. -/
theorem ofIdx_reflectionPerm_eq_mul_mul (α β : ι) :
    ofIdx P (P.reflectionPerm α β) = ofIdx P α * ofIdx P β * ofIdx P α := by
  have h := RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj P (ofIdx P α) β
  rwa [RootPairing.weylGroupToPerm_ofIdx_apply, RootPairing.weylGroup.ofIdx_inv_eq] at h

/-- Second 2-step $A_2$ factorization: `s_α s_β = s_{α+β} s_α`. -/
theorem ofIdx_mul_ofIdx_eq_left (α β : ι) :
    ofIdx P α * ofIdx P β = ofIdx P (P.reflectionPerm α β) * ofIdx P α := by
  rw [ofIdx_reflectionPerm_eq_mul_mul, mul_assoc, mul_assoc,
    RootPairing.weylGroup.ofIdx_mul_self, mul_one]

private lemma ofIdx_neg (i : ι) : ofIdx P (P.reflectionPerm i i) = ofIdx P i := by
  have h := RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj P (ofIdx P i) i
  rwa [RootPairing.weylGroupToPerm_ofIdx_apply, RootPairing.weylGroup.ofIdx_inv_eq,
    mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, mul_one] at h

private lemma mul_braid_left (w : P.weylGroup) (α β : ι) :
    w * ofIdx P α * ofIdx P β * ofIdx P α = w * ofIdx P (P.reflectionPerm α β) := by
  rw [ofIdx_reflectionPerm_eq_mul_mul]; group

private lemma mul_twoStep_left (x : P.weylGroup) (α β : ι) :
    x * ofIdx P (P.reflectionPerm α β) * ofIdx P α = x * ofIdx P α * ofIdx P β := by
  rw [mul_assoc, ← ofIdx_mul_ofIdx_eq_left, mul_assoc]

private lemma perm_mul (w : P.weylGroup) (α β : ι) :
    P.weylGroupToPerm (w * ofIdx P α) β = P.weylGroupToPerm w (P.reflectionPerm α β) := by
  rw [map_mul, Equiv.Perm.mul_apply, RootPairing.weylGroupToPerm_ofIdx_apply]

end RootPairingBasic

section Crystallographic

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [P.IsCrystallographic]

/-- When `P.pairingIn ℤ` is symmetric and `⟨α, β^∨⟩ = -1`, `s_α(β)` has vector `α + β`. -/
theorem root_reflectionPerm_of_pairingIn_neg_one
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) :
    P.root (P.reflectionPerm α β) = P.root α + P.root β := by
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root' ℤ, hcomm β α, hαβ]
  module

/-- When `P.pairingIn ℤ` is symmetric and `⟨α, β^∨⟩ = -1`, `s_α(β) = s_β(α)`. -/
theorem reflectionPerm_comm_of_pairingIn_neg_one
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) :
    P.reflectionPerm α β = P.reflectionPerm β α := by
  apply P.root.injective
  rw [root_reflectionPerm_of_pairingIn_neg_one P hcomm hαβ,
    root_reflectionPerm_of_pairingIn_neg_one P hcomm (hcomm α β ▸ hαβ), add_comm]

/-- **Braid relation for `⟨α, β^∨⟩ = -1`:** `s_α s_β s_α = s_β s_α s_β`. -/
theorem ofIdx_braid_of_pairingIn_neg_one
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) :
    ofIdx P α * ofIdx P β * ofIdx P α = ofIdx P β * ofIdx P α * ofIdx P β := by
  rw [← ofIdx_reflectionPerm_eq_mul_mul, ← ofIdx_reflectionPerm_eq_mul_mul,
    reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ]

/-- First 2-step $A_2$ factorization: `s_α s_β = s_β s_{α+β}`. -/
theorem ofIdx_mul_ofIdx_eq_right
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) :
    ofIdx P α * ofIdx P β = ofIdx P β * ofIdx P (P.reflectionPerm α β) := by
  rw [ofIdx_reflectionPerm_eq_mul_mul, ofIdx_braid_of_pairingIn_neg_one P hcomm hαβ]
  simp only [← mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, one_mul]

private lemma mul_braid_right (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup) :
    w * ofIdx P β * ofIdx P α * ofIdx P β = w * ofIdx P (P.reflectionPerm α β) := by
  rw [ofIdx_reflectionPerm_eq_mul_mul, ofIdx_braid_of_pairingIn_neg_one P hcomm hαβ]; group

private lemma mul_twoStep_right (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (x : P.weylGroup) :
    x * ofIdx P β * ofIdx P (P.reflectionPerm α β) = x * ofIdx P α * ofIdx P β := by
  rw [mul_assoc, ← ofIdx_mul_ofIdx_eq_right P hcomm hαβ, mul_assoc]

private lemma perm_mul2 (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup) :
    P.weylGroupToPerm (w * ofIdx P α * ofIdx P β) α = P.weylGroupToPerm w β := by
  rw [perm_mul, perm_mul, ← reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ,
    RootPairing.reflectionPerm_self]

private lemma perm_right_sum (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (x : P.weylGroup) :
    P.weylGroupToPerm (x * ofIdx P β) (P.reflectionPerm α β) = P.weylGroupToPerm x α := by
  rw [perm_mul, reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ,
    RootPairing.reflectionPerm_self]

private lemma perm_sum_apply (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup) :
    P.weylGroupToPerm (w * ofIdx P (P.reflectionPerm α β)) α =
      P.reflectionPerm (P.weylGroupToPerm w β) (P.weylGroupToPerm w β) := by
  rw [ofIdx_reflectionPerm_eq_mul_mul, ← mul_assoc, ← mul_assoc, perm_mul, perm_mul, perm_mul,
    ← weylGroupToPerm_reflectionPerm_self P w β]
  congr 1; apply P.root.injective
  simp only [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, map_neg]
  rw [RootPairing.reflection_apply_root' ℤ, hαβ, map_sub, map_zsmul,
    RootPairing.reflection_apply_self, RootPairing.reflection_apply_root' ℤ, hcomm β α, hαβ]
  module

private lemma root_perm_sum (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup) :
    P.root (P.weylGroupToPerm w (P.reflectionPerm α β)) =
      P.root (P.weylGroupToPerm w α) + P.root (P.weylGroupToPerm w β) :=
  P.root_weylGroupToPerm_eq_add w (root_reflectionPerm_of_pairingIn_neg_one P hcomm hαβ)

end Crystallographic

section CharZeroBase

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [CharZero R] (b : P.Base)

private lemma ht_neg {i : ι} (hi : ¬ b.IsPos i) : b.height i ≤ -1 := by
  have := height_neg_of_mem_negRoots P b ((mem_negRoots P b i).mpr hi); omega

private lemma ht_abs_pos {i : ι} (hi : b.IsPos i) : b.height (posRootAbs P b i) = b.height i := by
  rw [posRootAbs_of_isPos P b hi]

private lemma ht_abs_neg {i : ι} (hi : ¬ b.IsPos i) :
    b.height (posRootAbs P b i) = -b.height i := by
  have := ht_neg P b hi; rw [height_posRootAbs, abs_of_neg (by omega)]

private lemma neg_isPos {α : ι} (hα : ¬ b.IsPos α) : b.IsPos (P.reflectionPerm α α) :=
  (isPos_reflectionPerm_self_iff P b α).mpr hα

private lemma isPos_neg_iff_not_neg (α β : ι) :
    (b.IsPos (P.reflectionPerm α α) ↔ ¬ b.IsPos (P.reflectionPerm β β)) ↔
      (b.IsPos α ↔ ¬ b.IsPos β) := by
  simp only [isPos_reflectionPerm_self_iff, not_iff_not_not]

private lemma isPos_perm_neg_iff_neg (w : P.weylGroup) (γ α : ι) :
    (b.IsPos (P.weylGroupToPerm w (P.reflectionPerm γ γ)) ↔ b.IsPos (P.reflectionPerm α α)) ↔
      (b.IsPos (P.weylGroupToPerm w γ) ↔ b.IsPos α) := by
  simp only [weylGroupToPerm_reflectionPerm_self, isPos_reflectionPerm_self_iff, not_iff_not]

private lemma isPos_perm_neg_iff_not_neg (w : P.weylGroup) (γ α : ι) :
    (b.IsPos (P.weylGroupToPerm w (P.reflectionPerm γ γ)) ↔ ¬ b.IsPos (P.reflectionPerm α α)) ↔
      (b.IsPos (P.weylGroupToPerm w γ) ↔ ¬ b.IsPos α) := by
  simp only [weylGroupToPerm_reflectionPerm_self, isPos_reflectionPerm_self_iff, not_iff_not_not]

end CharZeroBase

section CharZeroCrystallographic

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [CharZero R] [P.IsCrystallographic]

/-- When `P.pairingIn ℤ` is symmetric and `⟨α, β^∨⟩ = -1`, `ht(α + β) = ht(α) + ht(β)`. -/
theorem height_reflectionPerm_of_pairingIn_neg_one (b : P.Base)
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) :
    b.height (P.reflectionPerm α β) = b.height α + b.height β := by
  rw [b.height_reflectionPerm α β, hcomm β α, hαβ]; ring

private lemma pair_neg {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) :
    P.pairingIn ℤ (P.reflectionPerm α α) (P.reflectionPerm β β) = -1 := by
  rw [P.pairingIn_reflectionPerm_self_left, P.pairingIn_reflectionPerm_self_right, neg_neg, hαβ]

private lemma refl_neg (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) :
    P.reflectionPerm (P.reflectionPerm α α) (P.reflectionPerm β β) =
      P.reflectionPerm (P.reflectionPerm α β) (P.reflectionPerm α β) := by
  apply P.root.injective
  rw [root_reflectionPerm_of_pairingIn_neg_one P hcomm (pair_neg P hαβ),
    RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
    RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
    RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
    root_reflectionPerm_of_pairingIn_neg_one P hcomm hαβ]; abel

private lemma not_isPos_perm_sum (b : P.Base)
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (h1 : ¬ b.IsPos (P.weylGroupToPerm w α)) (h2 : ¬ b.IsPos (P.weylGroupToPerm w β)) :
    ¬ b.IsPos (P.weylGroupToPerm w (P.reflectionPerm α β)) := by
  have := ht_neg P b h1; have := ht_neg P b h2
  have := b.height_add (root_perm_sum P hcomm hαβ w); rw [RootPairing.Base.isPos_iff]; omega

private lemma isPos_sum_iff (b : P.Base)
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hsgn : b.IsPos α ↔ b.IsPos β) :
    b.IsPos (P.reflectionPerm α β) ↔ b.IsPos α := by
  have := height_reflectionPerm_of_pairingIn_neg_one P b hcomm hαβ
  by_cases hα : b.IsPos α
  · have := one_le_height_of_isPos P b hα; have := one_le_height_of_isPos P b (hsgn.mp hα)
    exact iff_of_true (b.isPos_iff.mpr (by omega)) hα
  · have := ht_neg P b hα; have := ht_neg P b (mt hsgn.mpr hα)
    exact iff_of_false (by rw [RootPairing.Base.isPos_iff]; omega) hα

private lemma neg_of_neg_sum (b : P.Base)
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hα : b.IsPos α) (hγ : ¬ b.IsPos (P.reflectionPerm α β)) :
    ¬ b.IsPos β ∧ b.height (posRootAbs P b β) = b.height (posRootAbs P b (P.reflectionPerm α β)) +
      b.height α := by
  have := one_le_height_of_isPos P b hα; have := ht_neg P b hγ
  have := height_reflectionPerm_of_pairingIn_neg_one P b hcomm hαβ
  have hβ : ¬ b.IsPos β := by rw [RootPairing.Base.isPos_iff]; omega
  have := ht_abs_neg P b hβ; have := ht_abs_neg P b hγ; exact ⟨hβ, by omega⟩

private lemma neg_of_supp (b : P.Base)
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hα : b.IsPos α)
    (hsupp : posRootAbs P b α ∈ b.support) (hβ : ¬ b.IsPos β) :
    b.height α = 1 ∧ ¬ b.IsPos (P.reflectionPerm α β) ∧
      b.height (posRootAbs P b β) = b.height (posRootAbs P b (P.reflectionPerm α β)) + 1 := by
  have hα1 : b.height α = 1 := by
    rw [posRootAbs_of_isPos P b hα] at hsupp; exact b.height_one_of_mem_support hsupp
  have := ht_neg P b hβ; have := height_reflectionPerm_of_pairingIn_neg_one P b hcomm hαβ
  have hγ : ¬ b.IsPos (P.reflectionPerm α β) := by
    by_contra hp; have := one_le_height_of_isPos P b hp; omega
  have := ht_abs_neg P b hβ; have := ht_abs_neg P b hγ; exact ⟨hα1, hγ, by omega⟩

private lemma isPos_of_ht_ineq (b : P.Base)
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hα : b.IsPos α)
    (hineq : 2 * b.height (posRootAbs P b α) + 2 * b.height (posRootAbs P b β) ≤
      2 * b.height (posRootAbs P b (P.reflectionPerm α β)) + 2) : b.IsPos β := by
  by_contra hβ
  have := one_le_height_of_isPos P b hα; have := ht_neg P b hβ
  have := ht_abs_pos P b hα; have := ht_abs_neg P b hβ
  have := height_reflectionPerm_of_pairingIn_neg_one P b hcomm hαβ
  by_cases hγ : b.IsPos (P.reflectionPerm α β)
  · have := ht_abs_pos P b hγ; omega
  · have := ht_abs_neg P b hγ; omega

end CharZeroCrystallographic

section RankTwo

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

private lemma isBruhatEdge_abs_iff (x : P.weylGroup) (α : ι) :
    IsBruhatEdge P b x (posRootAbs P b α) ↔
      (weylCoxeterSystem P b).length (x * ofIdx P α) = (weylCoxeterSystem P b).length x + 1 := by
  rw [isBruhatEdge_iff, ofIdx_posRootAbs]; simp [isPos_posRootAbs]

private lemma len_add1_le (x : P.weylGroup) (α : ι)
    (h : b.IsPos (P.weylGroupToPerm x α) ↔ b.IsPos α) :
    ((weylCoxeterSystem P b).length x : ℤ) + 1 ≤
      ((weylCoxeterSystem P b).length (x * ofIdx P α) : ℤ) := by
  have := (length_lt_length_mul_ofIdx_iff P b x α).mpr h; omega

private lemma isBruhat_abs_supp {x : P.weylGroup} {α : ι}
    (hα : posRootAbs P b α ∈ b.support) (h : b.IsPos (P.weylGroupToPerm x α) ↔ b.IsPos α) :
    IsBruhatEdge P b x (posRootAbs P b α) := by
  rw [isBruhatEdge_of_mem_support_iff P b x hα]
  by_cases hp : b.IsPos α
  · rw [posRootAbs_of_isPos P b hp]; exact h.mpr hp
  · rw [posRootAbs_of_isNeg P b hp, weylGroupToPerm_reflectionPerm_self,
      isPos_reflectionPerm_self_iff]; exact mt h.mp hp

private lemma isQuantum_abs_supp {x : P.weylGroup} {α : ι}
    (hα : posRootAbs P b α ∈ b.support) (h : b.IsPos (P.weylGroupToPerm x α) ↔ ¬ b.IsPos α) :
    IsQuantumEdge P b x (posRootAbs P b α) := by
  rw [isQuantumEdge_of_mem_support_iff P b x hα]
  by_cases hp : b.IsPos α
  · rw [posRootAbs_of_isPos P b hp]; exact fun h1 ↦ (h.mp h1) hp
  · rw [posRootAbs_of_isNeg P b hp, weylGroupToPerm_reflectionPerm_self,
      isPos_reflectionPerm_self_iff, not_not]; exact h.mpr hp

private lemma mk_b {x : P.weylGroup} {γ : ι} (hγ : b.IsPos γ)
    (heq : (weylCoxeterSystem P b).length (x * ofIdx P γ) = (weylCoxeterSystem P b).length x + 1) :
    IsBruhatEdge P b x γ :=
  (isBruhatEdge_iff P b x γ).mpr ⟨hγ, heq⟩

variable (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
include hcomm

private lemma isQuantumEdge_abs_iff (x : P.weylGroup) (α : ι) :
    IsQuantumEdge P b x (posRootAbs P b α) ↔
      ((weylCoxeterSystem P b).length (x * ofIdx P α) : ℤ) =
        ((weylCoxeterSystem P b).length x : ℤ) - 2 * b.height (posRootAbs P b α) + 1 := by
  rw [isQuantumEdge_iff, ofIdx_posRootAbs, height_flip_eq_height_of_comm P b hcomm]
  simp [isPos_posRootAbs]

private lemma not_both_isPos_of_bruhat_sum {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    {w : P.weylGroup} (hα : b.IsPos α) (hsupp : posRootAbs P b α ∈ b.support)
    (hbγ : IsBruhatEdge P b w (posRootAbs P b (P.reflectionPerm α β)))
    (hwa : b.IsPos (P.weylGroupToPerm w α)) (hwb : b.IsPos (P.weylGroupToPerm w β)) : False := by
  have hwg := hwa.add hwb (root_perm_sum P hcomm hαβ w)
  have hγpos := (hbγ.isPos_weylGroupToPerm_iff P b).mp hwg
  have hb1 := (isBruhatEdge_abs_iff P b w α).mp (isBruhat_abs_supp P b hsupp (iff_of_true hwa hα))
  have hb3 := (isBruhatEdge_abs_iff P b (w * ofIdx P α * ofIdx P β) α).mp
    (isBruhat_abs_supp P b hsupp (by rw [perm_mul2 P hcomm hαβ]; exact iff_of_true hwb hα))
  have hbγ' := (isBruhatEdge_abs_iff P b w (P.reflectionPerm α β)).mp hbγ
  rw [← mul_braid_left] at hbγ'
  have hdec : (weylCoxeterSystem P b).length (w * ofIdx P α * ofIdx P β) <
      (weylCoxeterSystem P b).length (w * ofIdx P α) := by omega
  have hβneg : ¬ b.IsPos β := by
    have h := (length_mul_ofIdx_lt_length_iff P b (w * ofIdx P α) β).mp hdec
    rw [perm_mul] at h; exact h.mp hwg
  have hα1 : b.height α = 1 := by
    rw [posRootAbs_of_isPos P b hα] at hsupp; exact b.height_one_of_mem_support hsupp
  have := ht_neg P b hβneg; have := one_le_height_of_isPos P b hγpos
  have := height_reflectionPerm_of_pairingIn_neg_one P b hcomm hαβ; omega

/-! ### Three-step $A_2$ QBG path lemmas (Appendix A) -/

/-- **Three-quantum $A_2$ path characterization (`lem:qqq`).** -/
theorem qbg_qqq_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup) :
    (IsQuantumEdge P b w (posRootAbs P b α) ∧
      IsQuantumEdge P b (w * ofIdx P α) (posRootAbs P b β) ∧
      IsQuantumEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α)) ↔
    (posRootAbs P b α ∈ b.support ∧ (b.IsPos α ↔ b.IsPos β) ∧
      IsQuantumEdge P b w (posRootAbs P b (P.reflectionPerm α β))) := by
  wlog hα : b.IsPos α generalizing α β
  · simpa only [refl_neg P hcomm hαβ, posRootAbs_reflectionPerm_self, ofIdx_neg P,
      isPos_reflectionPerm_self_iff, not_iff_not] using
      this (pair_neg P hαβ) ((isPos_reflectionPerm_self_iff P b α).mpr hα)
  have := height_reflectionPerm_of_pairingIn_neg_one P b hcomm hαβ
  have := one_le_height_of_isPos P b hα; have := ht_abs_pos P b hα
  constructor
  · rintro ⟨hq1, hq2, hq3⟩
    rw [isQuantumEdge_abs_iff P b hcomm] at hq1 hq2 hq3
    have hge := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm w
      (P.reflectionPerm α β)
    rw [← mul_braid_left] at hge
    have hβ := isPos_of_ht_ineq P b hcomm hαβ hα (by omega)
    have := ht_abs_pos P b hβ
    have := ht_abs_pos P b ((isPos_sum_iff P b hcomm hαβ (iff_of_true hα hβ)).mpr hα)
    refine ⟨by rw [posRootAbs_of_isPos P b hα]; exact b.height_eq_one_iff.mp (by omega),
      iff_of_true hα hβ, ?_⟩
    rw [isQuantumEdge_abs_iff P b hcomm, ← mul_braid_left]; omega
  · rintro ⟨hsupp, hsgn, hqγ⟩
    have hα1 : b.height α = 1 := by
      rw [posRootAbs_of_isPos P b hα] at hsupp; exact b.height_one_of_mem_support hsupp
    have := ht_abs_pos P b (hsgn.mp hα)
    have := ht_abs_pos P b ((isPos_sum_iff P b hcomm hαβ hsgn).mpr hα)
    rw [isQuantumEdge_abs_iff P b hcomm, ← mul_braid_left] at hqγ
    have := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm w α
    have := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm (w * ofIdx P α) β
    have := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm
      (w * ofIdx P α * ofIdx P β) α
    rw [isQuantumEdge_abs_iff P b hcomm, isQuantumEdge_abs_iff P b hcomm,
      isQuantumEdge_abs_iff P b hcomm]; omega

/-- Sign profile for `TauCeti.qbg_qqq_iff`. -/
theorem qbg_qqq_signs {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) {w : P.weylGroup}
    (h : IsQuantumEdge P b w (posRootAbs P b α) ∧
      IsQuantumEdge P b (w * ofIdx P α) (posRootAbs P b β) ∧
      IsQuantumEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α)) :
    (b.IsPos (P.weylGroupToPerm w α) ↔ ¬ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w β) ↔ ¬ b.IsPos β) ∧
    (b.IsPos (P.weylGroupToPerm w (P.reflectionPerm α β)) ↔ ¬ b.IsPos (P.reflectionPerm α β)) ∧
    (b.IsPos α ↔ b.IsPos β) ∧ (b.IsPos α ↔ b.IsPos (P.reflectionPerm α β)) := by
  obtain ⟨-, hsgn, hqγ⟩ := (qbg_qqq_iff P b hcomm hαβ w).mp h
  have hwb := h.2.2.isPos_weylGroupToPerm_iff_not P b; rw [perm_mul2 P hcomm hαβ] at hwb
  exact ⟨h.1.isPos_weylGroupToPerm_iff_not P b, hwb.trans (not_congr hsgn),
    hqγ.isPos_weylGroupToPerm_iff_not P b, hsgn, (isPos_sum_iff P b hcomm hαβ hsgn).symm⟩

/-- **B–Q–B–Q $A_2$ path characterization (`lem:bqbq`).** -/
theorem qbg_bqbq_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup) :
    (IsBruhatEdge P b w (posRootAbs P b α) ∧
      IsQuantumEdge P b (w * ofIdx P α) (posRootAbs P b β) ∧
      IsBruhatEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α) ∧
      (weylCoxeterSystem P b).length (w * ofIdx P (P.reflectionPerm α β)) <
        (weylCoxeterSystem P b).length w) ↔
    (posRootAbs P b α ∈ b.support ∧ (b.IsPos (P.weylGroupToPerm w α) ↔ b.IsPos α) ∧
      (b.IsPos β ↔ ¬ b.IsPos α) ∧ (b.IsPos (P.weylGroupToPerm w β) ↔ b.IsPos α) ∧
      IsQuantumEdge P b w (posRootAbs P b (P.reflectionPerm α β))) := by
  wlog hα : b.IsPos α generalizing α β
  · simpa only [refl_neg P hcomm hαβ, posRootAbs_reflectionPerm_self, ofIdx_neg P,
      isPos_neg_iff_not_neg, isPos_perm_neg_iff_neg] using this (pair_neg P hαβ) (neg_isPos P b hα)
  have := one_le_height_of_isPos P b hα
  constructor
  · rintro ⟨hb1, hq2, hb3, hlt⟩
    have hwa := (hb1.isPos_weylGroupToPerm_iff P b).mpr hα
    have hwb : b.IsPos (P.weylGroupToPerm w β) := by
      have h := (hb3.isPos_weylGroupToPerm_iff P b).mpr hα; rwa [perm_mul2 P hcomm hαβ] at h
    obtain ⟨hβneg, _⟩ := neg_of_neg_sum P b hcomm hαβ hα
      (((length_mul_ofIdx_lt_length_iff P b w _).mp hlt).mp
        (hwa.add hwb (root_perm_sum P hcomm hαβ w)))
    rw [isBruhatEdge_abs_iff] at hb1 hb3; rw [isQuantumEdge_abs_iff P b hcomm] at hq2
    have hge := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm w
      (P.reflectionPerm α β)
    rw [← mul_braid_left] at hge
    refine ⟨by rw [posRootAbs_of_isPos P b hα]; exact b.height_eq_one_iff.mp (by omega),
      iff_of_true hwa hα, iff_of_false hβneg (not_not.mpr hα), iff_of_true hwb hα, ?_⟩
    rw [isQuantumEdge_abs_iff P b hcomm, ← mul_braid_left]; omega
  · rintro ⟨hsupp, hwa, hβs, hwb, hqγ⟩
    obtain ⟨_, _, _⟩ := neg_of_supp P b hcomm hαβ hα hsupp (fun hp ↦ (hβs.mp hp) hα)
    have hb1 := isBruhat_abs_supp P b hsupp hwa
    have hb3 : IsBruhatEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α) :=
      isBruhat_abs_supp P b hsupp (by rwa [perm_mul2 P hcomm hαβ])
    refine ⟨hb1, ?_, hb3, by simpa only [ofIdx_posRootAbs] using hqγ.length_lt⟩
    rw [isBruhatEdge_abs_iff] at hb1 hb3
    rw [isQuantumEdge_abs_iff P b hcomm] at hqγ ⊢; rw [← mul_braid_left] at hqγ; omega

/-- Sign profile for `TauCeti.qbg_bqbq_iff`. -/
theorem qbg_bqbq_signs {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) {w : P.weylGroup}
    (h : IsBruhatEdge P b w (posRootAbs P b α) ∧
      IsQuantumEdge P b (w * ofIdx P α) (posRootAbs P b β) ∧
      IsBruhatEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α) ∧
      (weylCoxeterSystem P b).length (w * ofIdx P (P.reflectionPerm α β)) <
        (weylCoxeterSystem P b).length w) :
    (b.IsPos β ↔ ¬ b.IsPos α) ∧ (b.IsPos (P.reflectionPerm α β) ↔ ¬ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w α) ↔ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w β) ↔ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w (P.reflectionPerm α β)) ↔ b.IsPos α) := by
  obtain ⟨-, hwa, hβs, hwb, hqγ⟩ := (qbg_bqbq_iff P b hcomm hαβ w).mp h
  have := hqγ.isPos_weylGroupToPerm_iff_not P b
  have hwgα : b.IsPos (P.weylGroupToPerm w (P.reflectionPerm α β)) ↔ b.IsPos α := by
    by_cases hα : b.IsPos α
    · exact iff_of_true ((hwa.mpr hα).add (hwb.mpr hα) (root_perm_sum P hcomm hαβ w)) hα
    · exact iff_of_false (not_isPos_perm_sum P b hcomm hαβ w (mt hwa.mp hα) (mt hwb.mp hα)) hα
  exact ⟨hβs, by tauto, hwa, hwb, hwgα⟩

/-- **B–Q–B–B $A_2$ path characterization (`lem:bqbb`).** -/
theorem qbg_bqbb_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup) :
    (IsBruhatEdge P b w (posRootAbs P b β) ∧
      IsQuantumEdge P b (w * ofIdx P β) (posRootAbs P b α) ∧
      IsBruhatEdge P b (w * ofIdx P β * ofIdx P α) (posRootAbs P b β) ∧
      (weylCoxeterSystem P b).length w <
        (weylCoxeterSystem P b).length (w * ofIdx P (P.reflectionPerm α β))) ↔
    (posRootAbs P b α ∈ b.support ∧ (b.IsPos (P.weylGroupToPerm w α) ↔ ¬ b.IsPos α) ∧
      (b.IsPos (P.weylGroupToPerm w β) ↔ ¬ b.IsPos α) ∧
      IsBruhatEdge P b w (posRootAbs P b (P.reflectionPerm α β))) := by
  wlog hα : b.IsPos α generalizing α β
  · simpa only [refl_neg P hcomm hαβ, posRootAbs_reflectionPerm_self, ofIdx_neg P,
      isPos_perm_neg_iff_not_neg] using this (pair_neg P hαβ) (neg_isPos P b hα)
  have := one_le_height_of_isPos P b hα; have := ht_abs_pos P b hα
  constructor
  · rintro ⟨hb1, hq2, hb3, hlt⟩
    have hwg_neg : ¬ b.IsPos (P.weylGroupToPerm w (P.reflectionPerm α β)) := by
      have h := hq2.isPos_weylGroupToPerm_iff_not P b
      rw [perm_mul, ← reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ] at h
      exact fun hp ↦ (h.mp hp) hα
    have := (isBruhatEdge_abs_iff P b w β).mp hb1
    have := (isQuantumEdge_abs_iff P b hcomm (w * ofIdx P β) α).mp hq2
    have := (isBruhatEdge_abs_iff P b (w * ofIdx P β * ofIdx P α) β).mp hb3
    have hα1 : b.height α = 1 := by rw [← mul_braid_right P hcomm hαβ] at hlt; omega
    have hbγ : IsBruhatEdge P b w (posRootAbs P b (P.reflectionPerm α β)) := by
      rw [isBruhatEdge_abs_iff, ← mul_braid_right P hcomm hαβ]; omega
    obtain ⟨hβneg, _⟩ := neg_of_neg_sum P b hcomm hαβ hα
      (mt (hbγ.isPos_weylGroupToPerm_iff P b).mpr hwg_neg)
    have hwb_neg := mt (hb1.isPos_weylGroupToPerm_iff P b).mp hβneg
    have hwa_neg : ¬ b.IsPos (P.weylGroupToPerm w α) := by
      have h := hb3.isPos_weylGroupToPerm_iff P b
      rw [perm_mul2 P hcomm (hcomm α β ▸ hαβ)] at h; exact mt h.mp hβneg
    exact ⟨by rw [posRootAbs_of_isPos P b hα]; exact b.height_eq_one_iff.mp hα1,
      iff_of_false hwa_neg (not_not.mpr hα), iff_of_false hwb_neg (not_not.mpr hα), hbγ⟩
  · rintro ⟨hsupp, hwa, hwb, hbγ⟩
    have hwa_neg : ¬ b.IsPos (P.weylGroupToPerm w α) := fun hp ↦ (hwa.mp hp) hα
    have hwb_neg : ¬ b.IsPos (P.weylGroupToPerm w β) := fun hp ↦ (hwb.mp hp) hα
    have hwg_neg := not_isPos_perm_sum P b hcomm hαβ w hwa_neg hwb_neg
    obtain ⟨hβneg, _⟩ := neg_of_neg_sum P b hcomm hαβ hα
      (mt (hbγ.isPos_weylGroupToPerm_iff P b).mpr hwg_neg)
    have hα1 : b.height α = 1 := by
      rw [posRootAbs_of_isPos P b hα] at hsupp; exact b.height_one_of_mem_support hsupp
    have := len_add1_le P b w β (iff_of_false hwb_neg hβneg)
    have hq2 : IsQuantumEdge P b (w * ofIdx P β) (posRootAbs P b α) :=
      isQuantum_abs_supp P b hsupp <| by
        rw [perm_mul, ← reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ]
        exact iff_of_false hwg_neg (not_not.mpr hα)
    have := len_add1_le P b (w * ofIdx P β * ofIdx P α) β
      (by rw [perm_mul2 P hcomm (hcomm α β ▸ hαβ)]; exact iff_of_false hwa_neg hβneg)
    have := (isQuantumEdge_abs_iff P b hcomm (w * ofIdx P β) α).mp hq2
    have hbγ_l := (isBruhatEdge_abs_iff P b w (P.reflectionPerm α β)).mp hbγ
    rw [← mul_braid_right P hcomm hαβ] at hbγ_l
    exact ⟨(isBruhatEdge_abs_iff P b w β).mpr (by omega), hq2,
      (isBruhatEdge_abs_iff P b (w * ofIdx P β * ofIdx P α) β).mpr (by omega),
      by rw [← mul_braid_right P hcomm hαβ]; omega⟩

/-- Sign profile for `TauCeti.qbg_bqbb_iff`. -/
theorem qbg_bqbb_signs {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) {w : P.weylGroup}
    (h : IsBruhatEdge P b w (posRootAbs P b β) ∧
      IsQuantumEdge P b (w * ofIdx P β) (posRootAbs P b α) ∧
      IsBruhatEdge P b (w * ofIdx P β * ofIdx P α) (posRootAbs P b β) ∧
      (weylCoxeterSystem P b).length w <
        (weylCoxeterSystem P b).length (w * ofIdx P (P.reflectionPerm α β))) :
    (b.IsPos β ↔ ¬ b.IsPos α) ∧ (b.IsPos (P.reflectionPerm α β) ↔ ¬ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w α) ↔ ¬ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w β) ↔ ¬ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w (P.reflectionPerm α β)) ↔ ¬ b.IsPos α) := by
  obtain ⟨-, hwa, hwb, hbγ⟩ := (qbg_bqbb_iff P b hcomm hαβ w).mp h
  have hwg := h.2.1.isPos_weylGroupToPerm_iff_not P b
  rw [perm_mul, ← reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ] at hwg
  exact ⟨(h.1.isPos_weylGroupToPerm_iff P b).symm.trans hwb,
    (hbγ.isPos_weylGroupToPerm_iff P b).symm.trans hwg, hwa, hwb, hwg⟩

/-- **Q–B–B–Q $A_2$ path characterization (`lem:qbbq`).** -/
theorem qbg_qbbq_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup) :
    (IsQuantumEdge P b w (posRootAbs P b β) ∧
      IsBruhatEdge P b (w * ofIdx P β) (posRootAbs P b α) ∧
      IsBruhatEdge P b (w * ofIdx P β * ofIdx P α) (posRootAbs P b β) ∧
      (weylCoxeterSystem P b).length (w * ofIdx P (P.reflectionPerm α β)) <
        (weylCoxeterSystem P b).length w) ↔
    (posRootAbs P b α ∈ b.support ∧ (b.IsPos β ↔ ¬ b.IsPos α) ∧
      (b.IsPos (P.weylGroupToPerm w α) ↔ ¬ b.IsPos α) ∧
      IsQuantumEdge P b w (posRootAbs P b (P.reflectionPerm α β))) := by
  wlog hα : b.IsPos α generalizing α β
  · simpa only [refl_neg P hcomm hαβ, posRootAbs_reflectionPerm_self, ofIdx_neg P,
      isPos_neg_iff_not_neg, isPos_perm_neg_iff_not_neg] using
      this (pair_neg P hαβ) (neg_isPos P b hα)
  have := one_le_height_of_isPos P b hα
  constructor
  · rintro ⟨hq1, hb2, hb3, hlt⟩
    have hwg : b.IsPos (P.weylGroupToPerm w (P.reflectionPerm α β)) := by
      have h := (hb2.isPos_weylGroupToPerm_iff P b).mpr hα
      rwa [perm_mul, ← reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ] at h
    obtain ⟨hβneg, _⟩ := neg_of_neg_sum P b hcomm hαβ hα
      (((length_mul_ofIdx_lt_length_iff P b w _).mp hlt).mp hwg)
    have hwa_neg : ¬ b.IsPos (P.weylGroupToPerm w α) := by
      have h := hb3.isPos_weylGroupToPerm_iff P b
      rw [perm_mul2 P hcomm (hcomm α β ▸ hαβ)] at h; exact mt h.mp hβneg
    rw [isQuantumEdge_abs_iff P b hcomm] at hq1; rw [isBruhatEdge_abs_iff] at hb2 hb3
    have hge := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm w
      (P.reflectionPerm α β)
    rw [← mul_braid_right P hcomm hαβ] at hge
    refine ⟨by rw [posRootAbs_of_isPos P b hα]; exact b.height_eq_one_iff.mp (by omega),
      iff_of_false hβneg (not_not.mpr hα), iff_of_false hwa_neg (not_not.mpr hα), ?_⟩
    rw [isQuantumEdge_abs_iff P b hcomm, ← mul_braid_right P hcomm hαβ]; omega
  · rintro ⟨hsupp, hβs, hwa, hqγ⟩
    have hβneg : ¬ b.IsPos β := fun hp ↦ (hβs.mp hp) hα
    obtain ⟨_, hγneg, _⟩ := neg_of_supp P b hcomm hαβ hα hsupp hβneg
    have hwg := (hqγ.isPos_weylGroupToPerm_iff_not P b).mpr hγneg
    have hwa_neg : ¬ b.IsPos (P.weylGroupToPerm w α) := fun hp ↦ (hwa.mp hp) hα
    have := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm w β
    have hb2 : IsBruhatEdge P b (w * ofIdx P β) (posRootAbs P b α) :=
      isBruhat_abs_supp P b hsupp (by rw [perm_mul,
        ← reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ]; exact iff_of_true hwg hα)
    have := len_add1_le P b (w * ofIdx P β * ofIdx P α) β
      (by rw [perm_mul2 P hcomm (hcomm α β ▸ hαβ)]; exact iff_of_false hwa_neg hβneg)
    have := (isBruhatEdge_abs_iff P b (w * ofIdx P β) α).mp hb2
    have hqγ_l := (isQuantumEdge_abs_iff P b hcomm w (P.reflectionPerm α β)).mp hqγ
    rw [← mul_braid_right P hcomm hαβ] at hqγ_l
    exact ⟨(isQuantumEdge_abs_iff P b hcomm w β).mpr (by omega), hb2,
      (isBruhatEdge_abs_iff P b (w * ofIdx P β * ofIdx P α) β).mpr (by omega),
      by simpa only [ofIdx_posRootAbs] using hqγ.length_lt⟩

/-- Sign profile for `TauCeti.qbg_qbbq_iff`. -/
theorem qbg_qbbq_signs {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) {w : P.weylGroup}
    (h : IsQuantumEdge P b w (posRootAbs P b β) ∧
      IsBruhatEdge P b (w * ofIdx P β) (posRootAbs P b α) ∧
      IsBruhatEdge P b (w * ofIdx P β * ofIdx P α) (posRootAbs P b β) ∧
      (weylCoxeterSystem P b).length (w * ofIdx P (P.reflectionPerm α β)) <
        (weylCoxeterSystem P b).length w) :
    (b.IsPos β ↔ ¬ b.IsPos α) ∧ (b.IsPos (P.reflectionPerm α β) ↔ ¬ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w α) ↔ ¬ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w β) ↔ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w (P.reflectionPerm α β)) ↔ b.IsPos α) := by
  obtain ⟨-, hβs, hwa, hqγ⟩ := (qbg_qbbq_iff P b hcomm hαβ w).mp h
  have hwg := h.2.1.isPos_weylGroupToPerm_iff P b
  rw [perm_mul, ← reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ] at hwg
  have := hqγ.isPos_weylGroupToPerm_iff_not P b; have := h.1.isPos_weylGroupToPerm_iff_not P b
  exact ⟨hβs, by tauto, hwa, by tauto, hwg⟩

/-- **B–B–Q–Q $A_2$ path characterization (repaired `lem:bbqq`).** -/
theorem qbg_bbqq_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup) :
    (IsBruhatEdge P b w (posRootAbs P b β) ∧
      IsBruhatEdge P b (w * ofIdx P β) (posRootAbs P b α) ∧
      IsQuantumEdge P b (w * ofIdx P β * ofIdx P α) (posRootAbs P b β) ∧
      (weylCoxeterSystem P b).length (w * ofIdx P (P.reflectionPerm α β)) <
        (weylCoxeterSystem P b).length w) ↔
    (posRootAbs P b α ∈ b.support ∧ (b.IsPos β ↔ ¬ b.IsPos α) ∧
      (b.IsPos (P.weylGroupToPerm w β) ↔ ¬ b.IsPos α) ∧
      IsQuantumEdge P b w (posRootAbs P b (P.reflectionPerm α β))) := by
  wlog hα : b.IsPos α generalizing α β
  · simpa only [refl_neg P hcomm hαβ, posRootAbs_reflectionPerm_self, ofIdx_neg P,
      isPos_neg_iff_not_neg, isPos_perm_neg_iff_not_neg] using
      this (pair_neg P hαβ) (neg_isPos P b hα)
  have := one_le_height_of_isPos P b hα
  constructor
  · rintro ⟨hb1, hb2, hq3, hlt⟩
    have hwg : b.IsPos (P.weylGroupToPerm w (P.reflectionPerm α β)) := by
      have h := (hb2.isPos_weylGroupToPerm_iff P b).mpr hα
      rwa [perm_mul, ← reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ] at h
    obtain ⟨hβneg, _⟩ := neg_of_neg_sum P b hcomm hαβ hα
      (((length_mul_ofIdx_lt_length_iff P b w _).mp hlt).mp hwg)
    have hwb_neg := mt (hb1.isPos_weylGroupToPerm_iff P b).mp hβneg
    rw [isBruhatEdge_abs_iff] at hb1 hb2; rw [isQuantumEdge_abs_iff P b hcomm] at hq3
    have hge := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm w
      (P.reflectionPerm α β)
    rw [← mul_braid_right P hcomm hαβ] at hge
    refine ⟨by rw [posRootAbs_of_isPos P b hα]; exact b.height_eq_one_iff.mp (by omega),
      iff_of_false hβneg (not_not.mpr hα), iff_of_false hwb_neg (not_not.mpr hα), ?_⟩
    rw [isQuantumEdge_abs_iff P b hcomm, ← mul_braid_right P hcomm hαβ]; omega
  · rintro ⟨hsupp, hβs, hwb, hqγ⟩
    have hβneg : ¬ b.IsPos β := fun hp ↦ (hβs.mp hp) hα
    obtain ⟨_, hγneg, _⟩ := neg_of_supp P b hcomm hαβ hα hsupp hβneg
    have hwg := (hqγ.isPos_weylGroupToPerm_iff_not P b).mpr hγneg
    have hwb_neg : ¬ b.IsPos (P.weylGroupToPerm w β) := fun hp ↦ (hwb.mp hp) hα
    have := len_add1_le P b w β (iff_of_false hwb_neg hβneg)
    have hb2 : IsBruhatEdge P b (w * ofIdx P β) (posRootAbs P b α) :=
      isBruhat_abs_supp P b hsupp (by rw [perm_mul,
        ← reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ]; exact iff_of_true hwg hα)
    have := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm
      (w * ofIdx P β * ofIdx P α) β
    have := (isBruhatEdge_abs_iff P b (w * ofIdx P β) α).mp hb2
    have hqγ_l := (isQuantumEdge_abs_iff P b hcomm w (P.reflectionPerm α β)).mp hqγ
    rw [← mul_braid_right P hcomm hαβ] at hqγ_l
    exact ⟨(isBruhatEdge_abs_iff P b w β).mpr (by omega), hb2,
      (isQuantumEdge_abs_iff P b hcomm (w * ofIdx P β * ofIdx P α) β).mpr (by omega),
      by simpa only [ofIdx_posRootAbs] using hqγ.length_lt⟩

/-- Sign profile for `TauCeti.qbg_bbqq_iff` (including `sgn(w α) = sgn(α)`). -/
theorem qbg_bbqq_signs {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) {w : P.weylGroup}
    (h : IsBruhatEdge P b w (posRootAbs P b β) ∧
      IsBruhatEdge P b (w * ofIdx P β) (posRootAbs P b α) ∧
      IsQuantumEdge P b (w * ofIdx P β * ofIdx P α) (posRootAbs P b β) ∧
      (weylCoxeterSystem P b).length (w * ofIdx P (P.reflectionPerm α β)) <
        (weylCoxeterSystem P b).length w) :
    (b.IsPos β ↔ ¬ b.IsPos α) ∧ (b.IsPos (P.reflectionPerm α β) ↔ ¬ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w α) ↔ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w β) ↔ ¬ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w (P.reflectionPerm α β)) ↔ b.IsPos α) := by
  obtain ⟨-, hβs, hwb, hqγ⟩ := (qbg_bbqq_iff P b hcomm hαβ w).mp h
  have hwg := h.2.1.isPos_weylGroupToPerm_iff P b
  rw [perm_mul, ← reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ] at hwg
  have := hqγ.isPos_weylGroupToPerm_iff_not P b
  have hq3 := h.2.2.1.isPos_weylGroupToPerm_iff_not P b
  rw [perm_mul2 P hcomm (hcomm α β ▸ hαβ)] at hq3
  exact ⟨hβs, by tauto, by tauto, hwb, hwg⟩

/-- **B–B–Q–B $A_2$ path characterization (`lem:bbqb`).** -/
theorem qbg_bbqb_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup) :
    (IsBruhatEdge P b w (posRootAbs P b α) ∧
      IsBruhatEdge P b (w * ofIdx P α) (posRootAbs P b β) ∧
      IsQuantumEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α) ∧
      (weylCoxeterSystem P b).length w <
        (weylCoxeterSystem P b).length (w * ofIdx P (P.reflectionPerm α β))) ↔
    (posRootAbs P b α ∈ b.support ∧ (b.IsPos (P.weylGroupToPerm w α) ↔ b.IsPos α) ∧
      IsBruhatEdge P b w (posRootAbs P b (P.reflectionPerm α β))) := by
  wlog hα : b.IsPos α generalizing α β
  · simpa only [refl_neg P hcomm hαβ, posRootAbs_reflectionPerm_self, ofIdx_neg P,
      weylGroupToPerm_reflectionPerm_self, isPos_reflectionPerm_self_iff, not_iff_not] using
      this (pair_neg P hαβ) ((isPos_reflectionPerm_self_iff P b α).mpr hα)
  have := one_le_height_of_isPos P b hα; have := ht_abs_pos P b hα
  constructor
  · rintro ⟨hb1, hb2, hq3, hlt⟩
    have hwa := hb1.isPos_weylGroupToPerm_iff P b
    rw [isBruhatEdge_abs_iff] at hb1 hb2; rw [isQuantumEdge_abs_iff P b hcomm] at hq3
    rw [← mul_braid_left] at hlt
    refine ⟨by rw [posRootAbs_of_isPos P b hα]; exact b.height_eq_one_iff.mp (by omega), hwa, ?_⟩
    rw [isBruhatEdge_abs_iff, ← mul_braid_left]; omega
  · rintro ⟨hsupp, hwa, hbγ⟩
    have hα1 : b.height α = 1 := by
      rw [posRootAbs_of_isPos P b hα] at hsupp; exact b.height_one_of_mem_support hsupp
    have hb1 := isBruhat_abs_supp P b hsupp hwa
    have hwb_neg : ¬ b.IsPos (P.weylGroupToPerm w β) :=
      fun hwb ↦ not_both_isPos_of_bruhat_sum P b hcomm hαβ hα hsupp hbγ (hwa.mpr hα) hwb
    have hq3 : IsQuantumEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α) :=
      isQuantum_abs_supp P b hsupp
        (by rw [perm_mul2 P hcomm hαβ]; exact iff_of_false hwb_neg (not_not.mpr hα))
    have := (isBruhatEdge_abs_iff P b w α).mp hb1
    have := (isQuantumEdge_abs_iff P b hcomm (w * ofIdx P α * ofIdx P β) α).mp hq3
    have hbγ_l := (isBruhatEdge_abs_iff P b w (P.reflectionPerm α β)).mp hbγ
    rw [← mul_braid_left] at hbγ_l
    exact ⟨hb1, (isBruhatEdge_abs_iff P b (w * ofIdx P α) β).mpr (by omega), hq3,
      by rw [← mul_braid_left]; omega⟩

/-- Sign profile for `TauCeti.qbg_bbqb_iff`. -/
theorem qbg_bbqb_signs {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) {w : P.weylGroup}
    (h : IsBruhatEdge P b w (posRootAbs P b α) ∧
      IsBruhatEdge P b (w * ofIdx P α) (posRootAbs P b β) ∧
      IsQuantumEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α) ∧
      (weylCoxeterSystem P b).length w <
        (weylCoxeterSystem P b).length (w * ofIdx P (P.reflectionPerm α β))) :
    (b.IsPos (P.weylGroupToPerm w α) ↔ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w β) ↔ ¬ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w (P.reflectionPerm α β)) ↔ b.IsPos (P.reflectionPerm α β)) ∧
    (b.IsPos (P.reflectionPerm α β) ↔ b.IsPos β) := by
  obtain ⟨-, hwa, hbγ⟩ := (qbg_bbqb_iff P b hcomm hαβ w).mp h
  have hwb := h.2.2.1.isPos_weylGroupToPerm_iff_not P b; rw [perm_mul2 P hcomm hαβ] at hwb
  have hwg := hbγ.isPos_weylGroupToPerm_iff P b
  have hwgβ := h.2.1.isPos_weylGroupToPerm_iff P b; rw [perm_mul] at hwgβ
  exact ⟨hwa, hwb, hwg, hwg.symm.trans hwgβ⟩

/-- **Q–B–B–B $A_2$ path characterization (`lem:qbbb`).** -/
theorem qbg_qbbb_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup) :
    (IsQuantumEdge P b w (posRootAbs P b α) ∧
      IsBruhatEdge P b (w * ofIdx P α) (posRootAbs P b β) ∧
      IsBruhatEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α) ∧
      (weylCoxeterSystem P b).length w <
        (weylCoxeterSystem P b).length (w * ofIdx P (P.reflectionPerm α β))) ↔
    (posRootAbs P b α ∈ b.support ∧ (b.IsPos (P.weylGroupToPerm w β) ↔ b.IsPos α) ∧
      IsBruhatEdge P b w (posRootAbs P b (P.reflectionPerm α β))) := by
  wlog hα : b.IsPos α generalizing α β
  · simpa only [refl_neg P hcomm hαβ, posRootAbs_reflectionPerm_self, ofIdx_neg P,
      weylGroupToPerm_reflectionPerm_self, isPos_reflectionPerm_self_iff, not_iff_not] using
      this (pair_neg P hαβ) ((isPos_reflectionPerm_self_iff P b α).mpr hα)
  have := one_le_height_of_isPos P b hα; have := ht_abs_pos P b hα
  constructor
  · rintro ⟨hq1, hb2, hb3, hlt⟩
    have hwb := hb3.isPos_weylGroupToPerm_iff P b; rw [perm_mul2 P hcomm hαβ] at hwb
    rw [isQuantumEdge_abs_iff P b hcomm] at hq1; rw [isBruhatEdge_abs_iff] at hb2 hb3
    rw [← mul_braid_left] at hlt
    refine ⟨by rw [posRootAbs_of_isPos P b hα]; exact b.height_eq_one_iff.mp (by omega), hwb, ?_⟩
    rw [isBruhatEdge_abs_iff, ← mul_braid_left]; omega
  · rintro ⟨hsupp, hwb, hbγ⟩
    have hα1 : b.height α = 1 := by
      rw [posRootAbs_of_isPos P b hα] at hsupp; exact b.height_one_of_mem_support hsupp
    have hb3 : IsBruhatEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α) :=
      isBruhat_abs_supp P b hsupp (by rwa [perm_mul2 P hcomm hαβ])
    have hwa_neg : ¬ b.IsPos (P.weylGroupToPerm w α) :=
      fun hwa ↦ not_both_isPos_of_bruhat_sum P b hcomm hαβ hα hsupp hbγ hwa (hwb.mpr hα)
    have hq1 := isQuantum_abs_supp P b hsupp (iff_of_false hwa_neg (not_not.mpr hα))
    have := (isQuantumEdge_abs_iff P b hcomm w α).mp hq1
    have := (isBruhatEdge_abs_iff P b (w * ofIdx P α * ofIdx P β) α).mp hb3
    have hbγ_l := (isBruhatEdge_abs_iff P b w (P.reflectionPerm α β)).mp hbγ
    rw [← mul_braid_left] at hbγ_l
    exact ⟨hq1, (isBruhatEdge_abs_iff P b (w * ofIdx P α) β).mpr (by omega), hb3,
      by rw [← mul_braid_left]; omega⟩

/-- Sign profile for `TauCeti.qbg_qbbb_iff`. -/
theorem qbg_qbbb_signs {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) {w : P.weylGroup}
    (h : IsQuantumEdge P b w (posRootAbs P b α) ∧
      IsBruhatEdge P b (w * ofIdx P α) (posRootAbs P b β) ∧
      IsBruhatEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α) ∧
      (weylCoxeterSystem P b).length w <
        (weylCoxeterSystem P b).length (w * ofIdx P (P.reflectionPerm α β))) :
    (b.IsPos (P.weylGroupToPerm w α) ↔ ¬ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w β) ↔ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w (P.reflectionPerm α β)) ↔ b.IsPos (P.reflectionPerm α β)) ∧
    (b.IsPos (P.reflectionPerm α β) ↔ b.IsPos β) := by
  obtain ⟨-, hwb, hbγ⟩ := (qbg_qbbb_iff P b hcomm hαβ w).mp h
  have hwg := hbγ.isPos_weylGroupToPerm_iff P b
  have hwgβ := h.2.1.isPos_weylGroupToPerm_iff P b; rw [perm_mul] at hwgβ
  exact ⟨h.1.isPos_weylGroupToPerm_iff_not P b, hwb, hwg, hwg.symm.trans hwgβ⟩

/-- **Impossibility of Q–B–Q $A_2$ paths (`lem:qbq`).** -/
theorem not_qbg_qbq {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup) :
    ¬ (IsQuantumEdge P b w (posRootAbs P b α) ∧
      IsBruhatEdge P b (w * ofIdx P α) (posRootAbs P b β) ∧
      IsQuantumEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α)) := by
  wlog hα : b.IsPos α generalizing α β
  · simpa only [posRootAbs_reflectionPerm_self, ofIdx_neg P] using
      this (pair_neg P hαβ) ((isPos_reflectionPerm_self_iff P b α).mpr hα)
  rintro ⟨hq1, hb2, hq3⟩
  have hwa_neg : ¬ b.IsPos (P.weylGroupToPerm w α) :=
    fun hp ↦ ((hq1.isPos_weylGroupToPerm_iff_not P b).mp hp) hα
  have hwb_neg : ¬ b.IsPos (P.weylGroupToPerm w β) := by
    have h := hq3.isPos_weylGroupToPerm_iff_not P b
    rw [perm_mul2 P hcomm hαβ] at h; exact fun hp ↦ (h.mp hp) hα
  have hwg_neg := not_isPos_perm_sum P b hcomm hαβ w hwa_neg hwb_neg
  have hβneg : ¬ b.IsPos β := by
    have h := hb2.isPos_weylGroupToPerm_iff P b; rw [perm_mul] at h; exact mt h.mpr hwg_neg
  have := one_le_height_of_isPos P b hα; have := ht_abs_pos P b hα
  have := ht_neg P b hβneg; have := height_reflectionPerm_of_pairingIn_neg_one P b hcomm hαβ
  rw [isQuantumEdge_abs_iff P b hcomm] at hq1 hq3; rw [isBruhatEdge_abs_iff] at hb2
  have hlt : (weylCoxeterSystem P b).length (w * ofIdx P (P.reflectionPerm α β)) <
      (weylCoxeterSystem P b).length w := by rw [← mul_braid_left]; omega
  have hγpos : b.IsPos (P.reflectionPerm α β) := by
    by_contra hγneg; exact hwg_neg (((length_mul_ofIdx_lt_length_iff P b w _).mp hlt).mpr hγneg)
  have := ht_abs_pos P b hγpos
  have hge := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm w
    (P.reflectionPerm α β)
  rw [← mul_braid_left] at hge; omega

private lemma qbg_bqq_imp {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (hα : b.IsPos α)
    (w : P.weylGroup)
    (h : IsBruhatEdge P b w (posRootAbs P b α) ∧
      IsQuantumEdge P b (w * ofIdx P α) (posRootAbs P b β) ∧
      IsQuantumEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α)) :
    (IsQuantumEdge P b w (posRootAbs P b β) ∧
      IsQuantumEdge P b (w * ofIdx P β) (posRootAbs P b α) ∧
      IsBruhatEdge P b (w * ofIdx P β * ofIdx P α) (posRootAbs P b β)) ∧ b.IsPos β := by
  have hwa := (h.1.isPos_weylGroupToPerm_iff P b).mpr hα
  have := (isBruhatEdge_abs_iff P b w α).mp h.1
  have := (isQuantumEdge_abs_iff P b hcomm (w * ofIdx P α) β).mp h.2.1
  have := (isQuantumEdge_abs_iff P b hcomm (w * ofIdx P α * ofIdx P β) α).mp h.2.2
  have hge := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm w
    (P.reflectionPerm α β)
  rw [← mul_braid_left] at hge
  have hβ := isPos_of_ht_ineq P b hcomm hαβ hα (by omega)
  have := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm w β
  have := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm (w * ofIdx P β) α
  have h3 := len_add1_le P b (w * ofIdx P β * ofIdx P α) β
    (by rw [perm_mul2 P hcomm (hcomm α β ▸ hαβ)]; exact iff_of_true hwa hβ)
  rw [mul_braid_right P hcomm hαβ, ← mul_braid_left] at h3
  refine ⟨⟨(isQuantumEdge_abs_iff P b hcomm w β).mpr (by omega),
    (isQuantumEdge_abs_iff P b hcomm (w * ofIdx P β) α).mpr (by omega),
    (isBruhatEdge_abs_iff P b (w * ofIdx P β * ofIdx P α) β).mpr
      (by rw [mul_braid_right P hcomm hαβ, ← mul_braid_left]; omega)⟩, hβ⟩

/-- **B–Q–Q ↔ Q–Q–B $A_2$ braid equivalence (`lem:bqq`).** -/
theorem qbg_bqq_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup) :
    (IsBruhatEdge P b w (posRootAbs P b α) ∧
      IsQuantumEdge P b (w * ofIdx P α) (posRootAbs P b β) ∧
      IsQuantumEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α)) ↔
    (IsQuantumEdge P b w (posRootAbs P b β) ∧
      IsQuantumEdge P b (w * ofIdx P β) (posRootAbs P b α) ∧
      IsBruhatEdge P b (w * ofIdx P β * ofIdx P α) (posRootAbs P b β)) := by
  wlog hα : b.IsPos α generalizing α β
  · simpa only [posRootAbs_reflectionPerm_self, ofIdx_neg P] using
      this (pair_neg P hαβ) ((isPos_reflectionPerm_self_iff P b α).mpr hα)
  refine ⟨fun h ↦ (qbg_bqq_imp P b hcomm hαβ hα w h).1, fun h ↦ ?_⟩
  have := (isQuantumEdge_abs_iff P b hcomm w β).mp h.1
  have := (isQuantumEdge_abs_iff P b hcomm (w * ofIdx P β) α).mp h.2.1
  have := (isBruhatEdge_abs_iff P b (w * ofIdx P β * ofIdx P α) β).mp h.2.2
  have hge := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm w
    (P.reflectionPerm α β)
  rw [← mul_braid_right P hcomm hαβ] at hge
  have hβ := isPos_of_ht_ineq P b hcomm hαβ hα (by omega)
  have hwa : b.IsPos (P.weylGroupToPerm w α) := by
    have h3 := (h.2.2.isPos_weylGroupToPerm_iff P b).mpr hβ
    rwa [perm_mul2 P hcomm (hcomm α β ▸ hαβ)] at h3
  have := len_add1_le P b w α (iff_of_true hwa hα)
  have := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm (w * ofIdx P α) β
  have h3 := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm
    (w * ofIdx P α * ofIdx P β) α
  rw [mul_braid_left, ← mul_braid_right P hcomm hαβ] at h3
  exact ⟨(isBruhatEdge_abs_iff P b w α).mpr (by omega),
    (isQuantumEdge_abs_iff P b hcomm (w * ofIdx P α) β).mpr (by omega),
    (isQuantumEdge_abs_iff P b hcomm (w * ofIdx P α * ofIdx P β) α).mpr
      (by rw [mul_braid_left, ← mul_braid_right P hcomm hαβ]; omega)⟩

/-- Sign profile for `TauCeti.qbg_bqq_iff`. -/
theorem qbg_bqq_signs {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) {w : P.weylGroup}
    (h : IsBruhatEdge P b w (posRootAbs P b α) ∧
      IsQuantumEdge P b (w * ofIdx P α) (posRootAbs P b β) ∧
      IsQuantumEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α)) :
    (b.IsPos β ↔ b.IsPos α) ∧ (b.IsPos (P.reflectionPerm α β) ↔ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w α) ↔ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w β) ↔ ¬ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w (P.reflectionPerm α β)) ↔ ¬ b.IsPos α) := by
  have hβs : b.IsPos β ↔ b.IsPos α := by
    by_cases hα : b.IsPos α
    · exact iff_of_true (qbg_bqq_imp P b hcomm hαβ hα w h).2 hα
    · have h' : IsBruhatEdge P b w (posRootAbs P b (P.reflectionPerm α α)) ∧
          IsQuantumEdge P b (w * ofIdx P (P.reflectionPerm α α))
            (posRootAbs P b (P.reflectionPerm β β)) ∧
          IsQuantumEdge P b (w * ofIdx P (P.reflectionPerm α α) * ofIdx P (P.reflectionPerm β β))
            (posRootAbs P b (P.reflectionPerm α α)) := by
        simpa only [posRootAbs_reflectionPerm_self, ofIdx_neg P] using h
      exact iff_of_false ((isPos_reflectionPerm_self_iff P b β).mp
        (qbg_bqq_imp P b hcomm (pair_neg P hαβ) ((isPos_reflectionPerm_self_iff P b α).mpr hα)
          w h').2) hα
  have hwb := h.2.2.isPos_weylGroupToPerm_iff_not P b; rw [perm_mul2 P hcomm hαβ] at hwb
  have hwg := h.2.1.isPos_weylGroupToPerm_iff_not P b; rw [perm_mul] at hwg
  exact ⟨hβs, isPos_sum_iff P b hcomm hαβ hβs.symm, h.1.isPos_weylGroupToPerm_iff P b, hwb,
    by tauto⟩

private lemma qbg_bbb_imp {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (h : IsBruhatEdge P b w (posRootAbs P b α) ∧
      IsBruhatEdge P b (w * ofIdx P α) (posRootAbs P b β) ∧
      IsBruhatEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α)) :
    (IsBruhatEdge P b w (posRootAbs P b β) ∧
      IsBruhatEdge P b (w * ofIdx P β) (posRootAbs P b α) ∧
      IsBruhatEdge P b (w * ofIdx P β * ofIdx P α) (posRootAbs P b β)) ∧
      (b.IsPos β ↔ b.IsPos α) := by
  have hwa := h.1.isPos_weylGroupToPerm_iff P b
  have hwb := h.2.2.isPos_weylGroupToPerm_iff P b; rw [perm_mul2 P hcomm hαβ] at hwb
  have hwg_α : b.IsPos (P.weylGroupToPerm w (P.reflectionPerm α β)) ↔ b.IsPos α := by
    by_cases hα : b.IsPos α
    · exact iff_of_true ((hwa.mpr hα).add (hwb.mpr hα) (root_perm_sum P hcomm hαβ w)) hα
    · exact iff_of_false (not_isPos_perm_sum P b hcomm hαβ w (mt hwa.mp hα) (mt hwb.mp hα)) hα
  have hwg_β := h.2.1.isPos_weylGroupToPerm_iff P b; rw [perm_mul] at hwg_β
  have hβs : b.IsPos β ↔ b.IsPos α := hwg_β.symm.trans hwg_α
  have := (isBruhatEdge_abs_iff P b w α).mp h.1
  have := (isBruhatEdge_abs_iff P b (w * ofIdx P α) β).mp h.2.1
  have := (isBruhatEdge_abs_iff P b (w * ofIdx P α * ofIdx P β) α).mp h.2.2
  have := len_add1_le P b w β (hwb.trans hβs.symm)
  have := len_add1_le P b (w * ofIdx P β) α
    (by rwa [perm_mul, ← reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ])
  have h3 := len_add1_le P b (w * ofIdx P β * ofIdx P α) β
    (by rw [perm_mul2 P hcomm (hcomm α β ▸ hαβ)]; exact hwa.trans hβs.symm)
  rw [mul_braid_right P hcomm hαβ, ← mul_braid_left] at h3
  exact ⟨⟨(isBruhatEdge_abs_iff P b w β).mpr (by omega),
    (isBruhatEdge_abs_iff P b (w * ofIdx P β) α).mpr (by omega),
    (isBruhatEdge_abs_iff P b (w * ofIdx P β * ofIdx P α) β).mpr
      (by rw [mul_braid_right P hcomm hαβ, ← mul_braid_left]; omega)⟩, hβs⟩

/-- **B–B–B $A_2$ braid equivalence (`lem:bbb`).** -/
theorem qbg_bbb_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup) :
    (IsBruhatEdge P b w (posRootAbs P b α) ∧
      IsBruhatEdge P b (w * ofIdx P α) (posRootAbs P b β) ∧
      IsBruhatEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α)) ↔
    (IsBruhatEdge P b w (posRootAbs P b β) ∧
      IsBruhatEdge P b (w * ofIdx P β) (posRootAbs P b α) ∧
      IsBruhatEdge P b (w * ofIdx P β * ofIdx P α) (posRootAbs P b β)) :=
  ⟨fun h ↦ (qbg_bbb_imp P b hcomm hαβ w h).1,
    fun h ↦ (qbg_bbb_imp P b hcomm (hcomm α β ▸ hαβ) w h).1⟩

/-- Sign profile for `TauCeti.qbg_bbb_iff`. -/
theorem qbg_bbb_signs {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) {w : P.weylGroup}
    (h : IsBruhatEdge P b w (posRootAbs P b α) ∧
      IsBruhatEdge P b (w * ofIdx P α) (posRootAbs P b β) ∧
      IsBruhatEdge P b (w * ofIdx P α * ofIdx P β) (posRootAbs P b α)) :
    (b.IsPos β ↔ b.IsPos α) ∧ (b.IsPos (P.reflectionPerm α β) ↔ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w α) ↔ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w β) ↔ b.IsPos α) ∧
    (b.IsPos (P.weylGroupToPerm w (P.reflectionPerm α β)) ↔ b.IsPos α) := by
  have hβs := (qbg_bbb_imp P b hcomm hαβ w h).2
  have hwb := h.2.2.isPos_weylGroupToPerm_iff P b; rw [perm_mul2 P hcomm hαβ] at hwb
  have hwg := h.2.1.isPos_weylGroupToPerm_iff P b; rw [perm_mul] at hwg
  exact ⟨hβs, isPos_sum_iff P b hcomm hαβ hβs.symm, h.1.isPos_weylGroupToPerm_iff P b, hwb,
    hwg.trans hβs⟩

/-! ### Two-step $A_2$ QBG path lemmas -/

private lemma len_ge_q (x : P.weylGroup) {γ : ι} (hγ : b.IsPos γ) :
    ((weylCoxeterSystem P b).length x : ℤ) - 2 * b.height γ + 1 ≤
      ((weylCoxeterSystem P b).length (x * ofIdx P γ) : ℤ) := by
  have h := intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx P b hcomm x γ
  rwa [posRootAbs_of_isPos P b hγ] at h

private lemma q_len_eq {x : P.weylGroup} {γ : ι} (hq : IsQuantumEdge P b x γ) :
    ((weylCoxeterSystem P b).length (x * ofIdx P γ) : ℤ) =
      ((weylCoxeterSystem P b).length x : ℤ) - 2 * b.height γ + 1 := by
  have h := hq.length_eq; rwa [height_flip_eq_height_of_comm P b hcomm] at h

private lemma mk_q {x : P.weylGroup} {γ : ι} (hγ : b.IsPos γ)
    (heq : ((weylCoxeterSystem P b).length (x * ofIdx P γ) : ℤ) =
      ((weylCoxeterSystem P b).length x : ℤ) - 2 * b.height γ + 1) :
    IsQuantumEdge P b x γ :=
  (isQuantumEdge_iff P b x γ).mpr ⟨hγ, by rw [height_flip_eq_height_of_comm P b hcomm]; exact heq⟩

/-- **Impossibility of a 2-step `Q–Q` path along `(β, α+β)`.** -/
theorem not_qbg_twoStep_qq_mid {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hα : b.IsPos α) (hβ : b.IsPos β) (x : P.weylGroup) :
    ¬ (IsQuantumEdge P b x β ∧ IsQuantumEdge P b (x * ofIdx P β) (P.reflectionPerm α β)) := by
  rintro ⟨hq1, hq2⟩
  have := len_ge_q P b hcomm x hα; have := len_ge_q P b hcomm (x * ofIdx P α) hβ
  have := q_len_eq P b hcomm hq1; have e2 := q_len_eq P b hcomm hq2
  rw [mul_twoStep_right P hcomm hαβ] at e2
  have := height_reflectionPerm_of_pairingIn_neg_one P b hcomm hαβ
  have := one_le_height_of_isPos P b hβ; omega

/-- **Impossibility of a 2-step `Q–Q` path along `(α+β, α)`.** -/
theorem not_qbg_twoStep_qq_sum {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hα : b.IsPos α) (hβ : b.IsPos β) (x : P.weylGroup) :
    ¬ (IsQuantumEdge P b x (P.reflectionPerm α β) ∧
      IsQuantumEdge P b (x * ofIdx P (P.reflectionPerm α β)) α) := by
  rintro ⟨hq1, hq2⟩
  have := len_ge_q P b hcomm x hα; have := len_ge_q P b hcomm (x * ofIdx P α) hβ
  have := q_len_eq P b hcomm hq1; have e2 := q_len_eq P b hcomm hq2
  rw [mul_twoStep_left] at e2
  have := height_reflectionPerm_of_pairingIn_neg_one P b hcomm hαβ
  have := one_le_height_of_isPos P b hα; omega

/-- **2-step `B–B` equivalence (middle path).** -/
theorem qbg_twoStep_bb_mid_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hα : b.IsPos α) (hβ : b.IsPos β) (x : P.weylGroup) :
    (IsBruhatEdge P b x β ∧ IsBruhatEdge P b (x * ofIdx P β) (P.reflectionPerm α β)) ↔
    (IsBruhatEdge P b x α ∧ IsBruhatEdge P b (x * ofIdx P α) β) ∧
      b.IsPos (P.weylGroupToPerm x β) := by
  have hγ := hα.add hβ (root_reflectionPerm_of_pairingIn_neg_one P hcomm hαβ)
  constructor
  · rintro ⟨hb1, hb2⟩
    have hxb := hb1.isPos_weylGroupToPerm P b
    have hxa : b.IsPos (P.weylGroupToPerm x α) := by
      have h := hb2.isPos_weylGroupToPerm P b; rwa [perm_right_sum P hcomm hαβ] at h
    have := len_add1_le P b x α (iff_of_true hxa hα)
    have := len_add1_le P b (x * ofIdx P α) β
      (by rw [perm_mul]; exact iff_of_true (hxa.add hxb (root_perm_sum P hcomm hαβ x)) hβ)
    have := hb1.length_eq; have e2 := hb2.length_eq; rw [mul_twoStep_right P hcomm hαβ] at e2
    exact ⟨⟨mk_b P b hα (by omega), mk_b P b hβ (by omega)⟩, hxb⟩
  · rintro ⟨⟨hb1, hb2⟩, hxb⟩
    have := len_add1_le P b x β (iff_of_true hxb hβ)
    have h2 := len_add1_le P b (x * ofIdx P β) (P.reflectionPerm α β)
      (by rw [perm_right_sum P hcomm hαβ]; exact iff_of_true (hb1.isPos_weylGroupToPerm P b) hγ)
    rw [mul_twoStep_right P hcomm hαβ] at h2; have := hb1.length_eq; have := hb2.length_eq
    exact ⟨mk_b P b hβ (by omega), mk_b P b hγ (by rw [mul_twoStep_right P hcomm hαβ]; omega)⟩

/-- **2-step `B–B` equivalence (sum path).** -/
theorem qbg_twoStep_bb_sum_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hα : b.IsPos α) (hβ : b.IsPos β) (x : P.weylGroup) :
    (IsBruhatEdge P b x (P.reflectionPerm α β) ∧
      IsBruhatEdge P b (x * ofIdx P (P.reflectionPerm α β)) α) ↔
    (IsBruhatEdge P b x α ∧ IsBruhatEdge P b (x * ofIdx P α) β) ∧
      ¬ b.IsPos (P.weylGroupToPerm x β) := by
  have hγ := hα.add hβ (root_reflectionPerm_of_pairingIn_neg_one P hcomm hαβ)
  constructor
  · rintro ⟨hb1, hb2⟩
    have hxc := hb1.isPos_weylGroupToPerm P b
    have hxb_neg : ¬ b.IsPos (P.weylGroupToPerm x β) := by
      have h := hb2.isPos_weylGroupToPerm P b
      rwa [perm_sum_apply P hcomm hαβ, isPos_reflectionPerm_self_iff] at h
    have hxa : b.IsPos (P.weylGroupToPerm x α) := by
      have := b.height_add (root_perm_sum P hcomm hαβ x)
      have := one_le_height_of_isPos P b hxc; have := ht_neg P b hxb_neg
      exact b.isPos_iff.mpr (by omega)
    have := len_add1_le P b x α (iff_of_true hxa hα)
    have := len_add1_le P b (x * ofIdx P α) β (by rw [perm_mul]; exact iff_of_true hxc hβ)
    have := hb1.length_eq; have e2 := hb2.length_eq; rw [mul_twoStep_left] at e2
    exact ⟨⟨mk_b P b hα (by omega), mk_b P b hβ (by omega)⟩, hxb_neg⟩
  · rintro ⟨⟨hb1, hb2⟩, hxb_neg⟩
    have hxc : b.IsPos (P.weylGroupToPerm x (P.reflectionPerm α β)) := by
      have h := hb2.isPos_weylGroupToPerm P b; rwa [perm_mul] at h
    have := len_add1_le P b x (P.reflectionPerm α β) (iff_of_true hxc hγ)
    have h2 := len_add1_le P b (x * ofIdx P (P.reflectionPerm α β)) α
      (by rw [perm_sum_apply P hcomm hαβ, isPos_reflectionPerm_self_iff]
          exact iff_of_true hxb_neg hα)
    rw [mul_twoStep_left] at h2; have := hb1.length_eq; have := hb2.length_eq
    exact ⟨mk_b P b hγ (by omega), mk_b P b hα (by rw [mul_twoStep_left]; omega)⟩

/-- **2-step `B–B` dichotomy.** -/
theorem qbg_twoStep_bb_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hα : b.IsPos α) (hβ : b.IsPos β) (x : P.weylGroup) :
    (IsBruhatEdge P b x α ∧ IsBruhatEdge P b (x * ofIdx P α) β) ↔
    (IsBruhatEdge P b x β ∧ IsBruhatEdge P b (x * ofIdx P β) (P.reflectionPerm α β)) ∨
    (IsBruhatEdge P b x (P.reflectionPerm α β) ∧
      IsBruhatEdge P b (x * ofIdx P (P.reflectionPerm α β)) α) := by
  rw [qbg_twoStep_bb_mid_iff P b hcomm hαβ hα hβ, qbg_twoStep_bb_sum_iff P b hcomm hαβ hα hβ]
  by_cases h : b.IsPos (P.weylGroupToPerm x β) <;>
    simp only [h, and_true, and_false, or_false, false_or, not_true_eq_false, not_false_eq_true]

/-- **2-step `B–Q` ↔ `Q–B` equivalence.** -/
theorem qbg_twoStep_bq_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hα : b.IsPos α) (hβ : b.IsPos β) (x : P.weylGroup) :
    (IsBruhatEdge P b x α ∧ IsQuantumEdge P b (x * ofIdx P α) β) ↔
    (IsQuantumEdge P b x β ∧ IsBruhatEdge P b (x * ofIdx P β) (P.reflectionPerm α β)) := by
  have hγ := hα.add hβ (root_reflectionPerm_of_pairingIn_neg_one P hcomm hαβ)
  constructor
  · rintro ⟨hb1, hq2⟩
    have := len_ge_q P b hcomm x hβ
    have h2 := len_add1_le P b (x * ofIdx P β) (P.reflectionPerm α β)
      (by rw [perm_right_sum P hcomm hαβ]; exact iff_of_true (hb1.isPos_weylGroupToPerm P b) hγ)
    rw [mul_twoStep_right P hcomm hαβ] at h2; have := hb1.length_eq; have := q_len_eq P b hcomm hq2
    exact ⟨mk_q P b hcomm hβ (by omega),
      mk_b P b hγ (by rw [mul_twoStep_right P hcomm hαβ]; omega)⟩
  · rintro ⟨hq1, hb2⟩
    have hxa : b.IsPos (P.weylGroupToPerm x α) := by
      have h := hb2.isPos_weylGroupToPerm P b; rwa [perm_right_sum P hcomm hαβ] at h
    have := len_add1_le P b x α (iff_of_true hxa hα); have := len_ge_q P b hcomm (x * ofIdx P α) hβ
    have := q_len_eq P b hcomm hq1; have e2 := hb2.length_eq
    rw [mul_twoStep_right P hcomm hαβ] at e2
    exact ⟨mk_b P b hα (by omega), mk_q P b hcomm hβ (by omega)⟩

/-- **2-step `Q–B` ↔ `B–Q` equivalence.** -/
theorem qbg_twoStep_qb_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hα : b.IsPos α) (hβ : b.IsPos β) (x : P.weylGroup) :
    (IsQuantumEdge P b x α ∧ IsBruhatEdge P b (x * ofIdx P α) β) ↔
    (IsBruhatEdge P b x (P.reflectionPerm α β) ∧
      IsQuantumEdge P b (x * ofIdx P (P.reflectionPerm α β)) α) := by
  have hγ := hα.add hβ (root_reflectionPerm_of_pairingIn_neg_one P hcomm hαβ)
  constructor
  · rintro ⟨hq1, hb2⟩
    have hxc : b.IsPos (P.weylGroupToPerm x (P.reflectionPerm α β)) := by
      have h := hb2.isPos_weylGroupToPerm P b; rwa [perm_mul] at h
    have := len_add1_le P b x (P.reflectionPerm α β) (iff_of_true hxc hγ)
    have h2 := len_ge_q P b hcomm (x * ofIdx P (P.reflectionPerm α β)) hα
    rw [mul_twoStep_left] at h2; have := q_len_eq P b hcomm hq1; have := hb2.length_eq
    exact ⟨mk_b P b hγ (by omega), mk_q P b hcomm hα (by rw [mul_twoStep_left]; omega)⟩
  · rintro ⟨hb1, hq2⟩
    have := len_ge_q P b hcomm x hα
    have := len_add1_le P b (x * ofIdx P α) β
      (by rw [perm_mul]; exact iff_of_true (hb1.isPos_weylGroupToPerm P b) hβ)
    have := hb1.length_eq; have e2 := q_len_eq P b hcomm hq2; rw [mul_twoStep_left] at e2
    exact ⟨mk_q P b hcomm hα (by omega), mk_b P b hβ (by omega)⟩

/-- **2-step `Q–Q` equivalence (middle path `B–Q`).** -/
theorem qbg_twoStep_qq_mid_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hα : b.IsPos α) (hβ : b.IsPos β) (x : P.weylGroup) :
    (IsBruhatEdge P b x β ∧ IsQuantumEdge P b (x * ofIdx P β) (P.reflectionPerm α β)) ↔
    (IsQuantumEdge P b x α ∧ IsQuantumEdge P b (x * ofIdx P α) β) ∧
      b.IsPos (P.weylGroupToPerm x β) := by
  have hγ := hα.add hβ (root_reflectionPerm_of_pairingIn_neg_one P hcomm hαβ)
  have := height_reflectionPerm_of_pairingIn_neg_one P b hcomm hαβ
  constructor
  · rintro ⟨hb1, hq2⟩
    have := len_ge_q P b hcomm x hα; have := len_ge_q P b hcomm (x * ofIdx P α) hβ
    have := hb1.length_eq; have e2 := q_len_eq P b hcomm hq2
    rw [mul_twoStep_right P hcomm hαβ] at e2
    exact ⟨⟨mk_q P b hcomm hα (by omega), mk_q P b hcomm hβ (by omega)⟩,
      hb1.isPos_weylGroupToPerm P b⟩
  · rintro ⟨⟨hq1, hq2⟩, hxb⟩
    have := len_add1_le P b x β (iff_of_true hxb hβ)
    have h2 := len_ge_q P b hcomm (x * ofIdx P β) hγ; rw [mul_twoStep_right P hcomm hαβ] at h2
    have := q_len_eq P b hcomm hq1; have := q_len_eq P b hcomm hq2
    exact ⟨mk_b P b hβ (by omega),
      mk_q P b hcomm hγ (by rw [mul_twoStep_right P hcomm hαβ]; omega)⟩

/-- **2-step `Q–Q` equivalence (sum path `Q–B`).** -/
theorem qbg_twoStep_qq_sum_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hα : b.IsPos α) (hβ : b.IsPos β) (x : P.weylGroup) :
    (IsQuantumEdge P b x (P.reflectionPerm α β) ∧
      IsBruhatEdge P b (x * ofIdx P (P.reflectionPerm α β)) α) ↔
    (IsQuantumEdge P b x α ∧ IsQuantumEdge P b (x * ofIdx P α) β) ∧
      ¬ b.IsPos (P.weylGroupToPerm x β) := by
  have hγ := hα.add hβ (root_reflectionPerm_of_pairingIn_neg_one P hcomm hαβ)
  have := height_reflectionPerm_of_pairingIn_neg_one P b hcomm hαβ
  constructor
  · rintro ⟨hq1, hb2⟩
    have hxb_neg : ¬ b.IsPos (P.weylGroupToPerm x β) := by
      have h := hb2.isPos_weylGroupToPerm P b
      rwa [perm_sum_apply P hcomm hαβ, isPos_reflectionPerm_self_iff] at h
    have := len_ge_q P b hcomm x hα; have := len_ge_q P b hcomm (x * ofIdx P α) hβ
    have := q_len_eq P b hcomm hq1; have e2 := hb2.length_eq; rw [mul_twoStep_left] at e2
    exact ⟨⟨mk_q P b hcomm hα (by omega), mk_q P b hcomm hβ (by omega)⟩, hxb_neg⟩
  · rintro ⟨⟨hq1, hq2⟩, hxb_neg⟩
    have := len_ge_q P b hcomm x hγ
    have h2 := len_add1_le P b (x * ofIdx P (P.reflectionPerm α β)) α
      (by rw [perm_sum_apply P hcomm hαβ, isPos_reflectionPerm_self_iff]
          exact iff_of_true hxb_neg hα)
    rw [mul_twoStep_left] at h2; have := q_len_eq P b hcomm hq1; have := q_len_eq P b hcomm hq2
    exact ⟨mk_q P b hcomm hγ (by omega), mk_b P b hα (by rw [mul_twoStep_left]; omega)⟩

/-- **2-step `Q–Q` dichotomy.** -/
theorem qbg_twoStep_qq_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hα : b.IsPos α) (hβ : b.IsPos β) (x : P.weylGroup) :
    (IsQuantumEdge P b x α ∧ IsQuantumEdge P b (x * ofIdx P α) β) ↔
    (IsBruhatEdge P b x β ∧ IsQuantumEdge P b (x * ofIdx P β) (P.reflectionPerm α β)) ∨
    (IsQuantumEdge P b x (P.reflectionPerm α β) ∧
      IsBruhatEdge P b (x * ofIdx P (P.reflectionPerm α β)) α) := by
  rw [qbg_twoStep_qq_mid_iff P b hcomm hαβ hα hβ, qbg_twoStep_qq_sum_iff P b hcomm hαβ hα hβ]
  by_cases h : b.IsPos (P.weylGroupToPerm x β) <;>
    simp only [h, and_true, and_false, or_false, false_or, not_true_eq_false, not_false_eq_true]

/-- **Edge-type matching between `(α, β)` and `(β, α+β)`.** -/
theorem qbg_twoStep_mid_cases {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hα : b.IsPos α) (hβ : b.IsPos β) {x : P.weylGroup}
    (h : QBGEdge P b x β ∧ QBGEdge P b (x * ofIdx P β) (P.reflectionPerm α β)) :
    ((IsBruhatEdge P b x α ∧ IsBruhatEdge P b (x * ofIdx P α) β) ∧
      (IsBruhatEdge P b x β ∧ IsBruhatEdge P b (x * ofIdx P β) (P.reflectionPerm α β))) ∨
    ((IsBruhatEdge P b x α ∧ IsQuantumEdge P b (x * ofIdx P α) β) ∧
      (IsQuantumEdge P b x β ∧ IsBruhatEdge P b (x * ofIdx P β) (P.reflectionPerm α β))) ∨
    ((IsQuantumEdge P b x α ∧ IsQuantumEdge P b (x * ofIdx P α) β) ∧
      (IsBruhatEdge P b x β ∧ IsQuantumEdge P b (x * ofIdx P β) (P.reflectionPerm α β))) := by
  rw [qbgEdge_iff, qbgEdge_iff] at h
  rcases h with ⟨h1 | h1, h2 | h2⟩
  · exact Or.inl ⟨((qbg_twoStep_bb_mid_iff P b hcomm hαβ hα hβ x).mp ⟨h1, h2⟩).1, ⟨h1, h2⟩⟩
  · exact Or.inr (Or.inr
      ⟨((qbg_twoStep_qq_mid_iff P b hcomm hαβ hα hβ x).mp ⟨h1, h2⟩).1, ⟨h1, h2⟩⟩)
  · exact Or.inr (Or.inl ⟨(qbg_twoStep_bq_iff P b hcomm hαβ hα hβ x).mpr ⟨h1, h2⟩, ⟨h1, h2⟩⟩)
  · exact absurd ⟨h1, h2⟩ (not_qbg_twoStep_qq_mid P b hcomm hαβ hα hβ x)

/-- **Edge-type matching between `(α, β)` and `(α+β, α)`.** -/
theorem qbg_twoStep_sum_cases {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hα : b.IsPos α) (hβ : b.IsPos β) {x : P.weylGroup}
    (h : QBGEdge P b x (P.reflectionPerm α β) ∧
      QBGEdge P b (x * ofIdx P (P.reflectionPerm α β)) α) :
    ((IsBruhatEdge P b x α ∧ IsBruhatEdge P b (x * ofIdx P α) β) ∧
      (IsBruhatEdge P b x (P.reflectionPerm α β) ∧
        IsBruhatEdge P b (x * ofIdx P (P.reflectionPerm α β)) α)) ∨
    ((IsQuantumEdge P b x α ∧ IsBruhatEdge P b (x * ofIdx P α) β) ∧
      (IsBruhatEdge P b x (P.reflectionPerm α β) ∧
        IsQuantumEdge P b (x * ofIdx P (P.reflectionPerm α β)) α)) ∨
    ((IsQuantumEdge P b x α ∧ IsQuantumEdge P b (x * ofIdx P α) β) ∧
      (IsQuantumEdge P b x (P.reflectionPerm α β) ∧
        IsBruhatEdge P b (x * ofIdx P (P.reflectionPerm α β)) α)) := by
  rw [qbgEdge_iff, qbgEdge_iff] at h
  rcases h with ⟨h1 | h1, h2 | h2⟩
  · exact Or.inl ⟨((qbg_twoStep_bb_sum_iff P b hcomm hαβ hα hβ x).mp ⟨h1, h2⟩).1, ⟨h1, h2⟩⟩
  · exact Or.inr (Or.inl ⟨(qbg_twoStep_qb_iff P b hcomm hαβ hα hβ x).mpr ⟨h1, h2⟩, ⟨h1, h2⟩⟩)
  · exact Or.inr (Or.inr
      ⟨((qbg_twoStep_qq_sum_iff P b hcomm hαβ hα hβ x).mp ⟨h1, h2⟩).1, ⟨h1, h2⟩⟩)
  · exact absurd ⟨h1, h2⟩ (not_qbg_twoStep_qq_sum P b hcomm hαβ hα hβ x)

/-- **Complete 2-step $A_2$ QBG dichotomy.** -/
theorem qbg_twoStep_iff {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hα : b.IsPos α) (hβ : b.IsPos β) (x : P.weylGroup) :
    (QBGEdge P b x α ∧ QBGEdge P b (x * ofIdx P α) β) ↔
    (QBGEdge P b x β ∧ QBGEdge P b (x * ofIdx P β) (P.reflectionPerm α β)) ∨
    (QBGEdge P b x (P.reflectionPerm α β) ∧
      QBGEdge P b (x * ofIdx P (P.reflectionPerm α β)) α) := by
  constructor
  · intro h; rw [qbgEdge_iff, qbgEdge_iff] at h
    rcases h with ⟨h1 | h1, h2 | h2⟩
    · rcases (qbg_twoStep_bb_iff P b hcomm hαβ hα hβ x).mp ⟨h1, h2⟩ with ⟨a, c⟩ | ⟨a, c⟩
      · exact Or.inl ⟨(qbgEdge_iff ..).mpr (Or.inl a), (qbgEdge_iff ..).mpr (Or.inl c)⟩
      · exact Or.inr ⟨(qbgEdge_iff ..).mpr (Or.inl a), (qbgEdge_iff ..).mpr (Or.inl c)⟩
    · obtain ⟨a, c⟩ := (qbg_twoStep_bq_iff P b hcomm hαβ hα hβ x).mp ⟨h1, h2⟩
      exact Or.inl ⟨(qbgEdge_iff ..).mpr (Or.inr a), (qbgEdge_iff ..).mpr (Or.inl c)⟩
    · obtain ⟨a, c⟩ := (qbg_twoStep_qb_iff P b hcomm hαβ hα hβ x).mp ⟨h1, h2⟩
      exact Or.inr ⟨(qbgEdge_iff ..).mpr (Or.inl a), (qbgEdge_iff ..).mpr (Or.inr c)⟩
    · rcases (qbg_twoStep_qq_iff P b hcomm hαβ hα hβ x).mp ⟨h1, h2⟩ with ⟨a, c⟩ | ⟨a, c⟩
      · exact Or.inl ⟨(qbgEdge_iff ..).mpr (Or.inl a), (qbgEdge_iff ..).mpr (Or.inr c)⟩
      · exact Or.inr ⟨(qbgEdge_iff ..).mpr (Or.inr a), (qbgEdge_iff ..).mpr (Or.inl c)⟩
  · rintro (h | h)
    · rcases qbg_twoStep_mid_cases P b hcomm hαβ hα hβ h with
        ⟨⟨a, c⟩, -⟩ | ⟨⟨a, c⟩, -⟩ | ⟨⟨a, c⟩, -⟩
      · exact ⟨(qbgEdge_iff ..).mpr (Or.inl a), (qbgEdge_iff ..).mpr (Or.inl c)⟩
      · exact ⟨(qbgEdge_iff ..).mpr (Or.inl a), (qbgEdge_iff ..).mpr (Or.inr c)⟩
      · exact ⟨(qbgEdge_iff ..).mpr (Or.inr a), (qbgEdge_iff ..).mpr (Or.inr c)⟩
    · rcases qbg_twoStep_sum_cases P b hcomm hαβ hα hβ h with
        ⟨⟨a, c⟩, -⟩ | ⟨⟨a, c⟩, -⟩ | ⟨⟨a, c⟩, -⟩
      · exact ⟨(qbgEdge_iff ..).mpr (Or.inl a), (qbgEdge_iff ..).mpr (Or.inl c)⟩
      · exact ⟨(qbgEdge_iff ..).mpr (Or.inr a), (qbgEdge_iff ..).mpr (Or.inl c)⟩
      · exact ⟨(qbgEdge_iff ..).mpr (Or.inr a), (qbgEdge_iff ..).mpr (Or.inr c)⟩

/-- **Mutual exclusion of the two alternative 2-step $A_2$ paths.** -/
theorem not_qbg_twoStep_mid_and_sum {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hα : b.IsPos α) (hβ : b.IsPos β) (x : P.weylGroup) :
    ¬ ((QBGEdge P b x β ∧ QBGEdge P b (x * ofIdx P β) (P.reflectionPerm α β)) ∧
      (QBGEdge P b x (P.reflectionPerm α β) ∧
        QBGEdge P b (x * ofIdx P (P.reflectionPerm α β)) α)) := by
  rintro ⟨hm, hs⟩
  rcases qbg_twoStep_mid_cases P b hcomm hαβ hα hβ hm with
    ⟨⟨a1, b1⟩, m⟩ | ⟨⟨a1, b1⟩, -⟩ | ⟨⟨a1, b1⟩, m⟩ <;>
  rcases qbg_twoStep_sum_cases P b hcomm hαβ hα hβ hs with
    ⟨⟨a2, b2⟩, s⟩ | ⟨⟨a2, b2⟩, -⟩ | ⟨⟨a2, b2⟩, s⟩
  · exact ((qbg_twoStep_bb_sum_iff P b hcomm hαβ hα hβ x).mp s).2
      ((qbg_twoStep_bb_mid_iff P b hcomm hαβ hα hβ x).mp m).2
  · exact not_isQuantumEdge_of_isBruhatEdge P b a1 a2
  · exact not_isQuantumEdge_of_isBruhatEdge P b a1 a2
  · exact not_isQuantumEdge_of_isBruhatEdge P b b2 b1
  · exact not_isQuantumEdge_of_isBruhatEdge P b a1 a2
  · exact not_isQuantumEdge_of_isBruhatEdge P b a1 a2
  · exact not_isQuantumEdge_of_isBruhatEdge P b a2 a1
  · exact not_isQuantumEdge_of_isBruhatEdge P b b2 b1
  · exact ((qbg_twoStep_qq_sum_iff P b hcomm hαβ hα hβ x).mp s).2
      ((qbg_twoStep_qq_mid_iff P b hcomm hαβ hα hβ x).mp m).2

end RankTwo

/-! ### Counterexample to un-repaired `lem:bbqq` in type `A₂` -/

/-- **Counterexample to the un-repaired reverse implication of `lem:bbqq` in type `A₂`:**
taking `α = α₀`, `β = -(α₀ + α₁)`, and `w = s₀ s₁` satisfies `⟨α, β^∨⟩ = -1`, `|α| ∈ b.support`,
`sgn(α) = -sgn(β) = sgn(w α)`, and `w -Q(|α+β|)-> w s_{α+β}`, yet `w -B(|β|)-> w s_β` fails. -/
theorem exists_counterexample_bbqq_unrepaired_typeA_two :
    let ht := DynkinType.valid_A.mpr (by decide : 1 ≤ 2)
    let P := (DynkinType.A 2).simplyConnectedRootDatum ht
    let b := (DynkinType.A 2).simplyConnectedBase ht
    have := (DynkinType.A 2).isReduced_simplyConnectedRootDatum ht
    ∃ (α β : Fin (DynkinType.A 2).numRoots) (w : P.weylGroup),
      P.pairingIn ℤ α β = -1 ∧ posRootAbs P b α ∈ b.support ∧
      (b.IsPos β ↔ ¬ b.IsPos α) ∧ (b.IsPos (P.weylGroupToPerm w α) ↔ b.IsPos α) ∧
      IsQuantumEdge P b w (posRootAbs P b (P.reflectionPerm α β)) ∧
      ¬ IsBruhatEdge P b w (posRootAbs P b β) := by
  dsimp only
  have ht := DynkinType.valid_A.mpr (by decide : 1 ≤ 2)
  set P := (DynkinType.A 2).simplyConnectedRootDatum ht
  set b := (DynkinType.A 2).simplyConnectedBase ht
  have := (DynkinType.A 2).isReduced_simplyConnectedRootDatum ht
  let α₀ := (DynkinType.A 2).simpleIndex ht ⟨0, by decide⟩
  let α₁ := (DynkinType.A 2).simpleIndex ht ⟨1, by decide⟩
  have hα₀ : α₀ ∈ b.support := (DynkinType.mem_support_simplyConnectedBase _ ht).mpr
    (by dsimp only [α₀]; rw [DynkinType.simpleIndex_val]; decide)
  have hα₁ : α₁ ∈ b.support := (DynkinType.mem_support_simplyConnectedBase _ ht).mpr
    (by dsimp only [α₁]; rw [DynkinType.simpleIndex_val]; decide)
  have hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i := fun i j ↦ by
    have h1 : P.pairingIn ℤ i j = P.pairing i j := by simpa using P.algebraMap_pairingIn ℤ i j
    have h2 : P.pairingIn ℤ j i = P.pairing j i := by simpa using P.algebraMap_pairingIn ℤ j i
    rw [h1, h2]
    exact (DynkinType.A 2).pairing_simplyConnectedRootDatum_comm ht
      (DynkinType.isSimplyLaced_A 2) i j
  have hpair01 : P.pairingIn ℤ α₀ α₁ = -1 := by
    have h1 : P.pairingIn ℤ α₀ α₁ = P.pairing α₀ α₁ := by simpa using P.algebraMap_pairingIn ℤ α₀ α₁
    rw [h1, (DynkinType.A 2).pairing_simpleIndex ht ⟨0, by decide⟩ ⟨1, by decide⟩,
      DynkinType.cartanMatrix_A]
    simp [CartanMatrix.A]
  let δ := P.reflectionPerm α₀ α₁; let β := P.reflectionPerm δ δ
  have hα₀_pos := b.isPos_of_mem_support hα₀; have hα₁_pos := b.isPos_of_mem_support hα₁
  have hβ_neg : ¬ b.IsPos β := (isPos_reflectionPerm_self_iff P b δ).not.mpr
    (not_not.mpr (hα₀_pos.add hα₁_pos (root_reflectionPerm_of_pairingIn_neg_one P hcomm hpair01)))
  have hpair_αβ : P.pairingIn ℤ α₀ β = -1 := by
    have h1 : P.pairingIn ℤ α₀ δ = 1 := by
      dsimp only [δ]
      rw [P.pairingIn_reflectionPerm ℤ α₀ α₀ α₁, P.pairingIn_reflectionPerm_self_left, hpair01]
      norm_num
    dsimp only [β]; rw [P.pairingIn_reflectionPerm_self_right, h1]
  have hβr : P.root β = -(P.root α₀ + P.root α₁) := by
    dsimp only [β, δ]
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
      root_reflectionPerm_of_pairingIn_neg_one P hcomm hpair01]
  have hsum : P.reflectionPerm α₀ β = P.reflectionPerm α₁ α₁ := by
    apply P.root.injective
    rw [root_reflectionPerm_of_pairingIn_neg_one P hcomm hpair_αβ, hβr,
      RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]; abel
  let w := ofIdx P α₀ * ofIdx P α₁
  have hwα₀ : P.weylGroupToPerm w α₀ = α₁ := by
    dsimp only [w]
    rw [perm_mul, RootPairing.weylGroupToPerm_ofIdx_apply,
      ← reflectionPerm_comm_of_pairingIn_neg_one P hcomm hpair01, RootPairing.reflectionPerm_self]
  have hwα₁ : P.weylGroupToPerm w α₁ = β := by
    dsimp only [w, β, δ]
    rw [perm_mul, weylGroupToPerm_reflectionPerm_self, RootPairing.weylGroupToPerm_ofIdx_apply]
  have hwβ : P.weylGroupToPerm w β = α₀ := by
    apply P.root.injective
    have hadd := root_perm_sum P hcomm hpair_αβ w
    rw [hsum, weylGroupToPerm_reflectionPerm_self, hwα₀, hwα₁,
      RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hβr] at hadd
    rw [eq_sub_of_add_eq' hadd.symm]; abel
  refine ⟨α₀, β, w, hpair_αβ, by rw [posRootAbs_of_isPos P b hα₀_pos]; exact hα₀,
    iff_of_false hβ_neg (not_not.mpr hα₀_pos), by rw [hwα₀]; exact iff_of_true hα₁_pos hα₀_pos,
    ?_, fun hb ↦ hβ_neg ((hb.isPos_weylGroupToPerm_iff P b).mp (hwβ ▸ hα₀_pos))⟩
  rw [hsum, posRootAbs_reflectionPerm_self, posRootAbs_of_isPos P b hα₁_pos,
    isQuantumEdge_of_mem_support_iff P b w hα₁, hwα₁]
  exact hβ_neg

end TauCeti

/-! ### Local rank-2 root, coroot, and braid identities in `namespace PaperLib` -/

namespace PaperLib

open RootPairing.weylGroup (ofIdx)

section RankTwoPairing

variable {ι R M N : Type*}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- The reflection in `s_α(β)` equals `s_α s_β s_α`. -/
theorem ofIdx_reflectionPerm_eq_mul_mul (α β : ι) :
    ofIdx P (P.reflectionPerm α β) = ofIdx P α * ofIdx P β * ofIdx P α := by
  have h := RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj P (ofIdx P α) β
  rwa [RootPairing.weylGroupToPerm_ofIdx_apply, RootPairing.weylGroup.ofIdx_inv_eq] at h

/-- Second 2-step $A_2$ factorization: `s_α s_β = s_{s_α(β)} s_α`. -/
theorem ofIdx_mul_ofIdx_eq_left (α β : ι) :
    ofIdx P α * ofIdx P β = ofIdx P (P.reflectionPerm α β) * ofIdx P α := by
  rw [ofIdx_reflectionPerm_eq_mul_mul, mul_assoc, mul_assoc,
    RootPairing.weylGroup.ofIdx_mul_self, mul_one]

variable [P.IsCrystallographic]

/-- When `⟨β, α^∨⟩ = -1`, `s_α(β)` has root vector `α + β`. -/
theorem root_reflectionPerm_of_pairingIn_neg_one {α β : ι}
    (hβα : P.pairingIn ℤ β α = -1) :
    P.root (P.reflectionPerm α β) = P.root α + P.root β := by
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root' ℤ, hβα]
  module

/-- When `⟨α, β^∨⟩ = -1`, `s_α(β)` has coroot vector `α^∨ + β^∨`. -/
theorem coroot_reflectionPerm_of_pairingIn_neg_one {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) :
    P.coroot (P.reflectionPerm α β) = P.coroot α + P.coroot β := by
  have hαβ' : P.pairing α β = (-1 : R) := by
    simpa [hαβ] using (P.algebraMap_pairingIn ℤ α β).symm
  rw [P.coroot_reflectionPerm, P.coreflection_apply, P.root'_coroot_eq_pairing, hαβ']
  module

/-- Functional form of `coroot_reflectionPerm_of_pairingIn_neg_one`:
`⟨x, s_α(β)^∨⟩ = ⟨x, α^∨⟩ + ⟨x, β^∨⟩` when `⟨α, β^∨⟩ = -1`. -/
theorem coroot'_reflectionPerm_of_pairingIn_neg_one {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (x : M) :
    P.coroot' (P.reflectionPerm α β) x = P.coroot' α x + P.coroot' β x := by
  simpa using congrArg (fun v : N ↦ P.flip.toPerfPair v x)
    (coroot_reflectionPerm_of_pairingIn_neg_one P hαβ)

/-- When `⟨α, β^∨⟩ = ⟨β, α^∨⟩ = -1`, `s_α(β) = s_β(α)`. -/
theorem reflectionPerm_comm_of_pairingIn_neg_one {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1) :
    P.reflectionPerm α β = P.reflectionPerm β α := by
  apply P.root.injective
  rw [root_reflectionPerm_of_pairingIn_neg_one P hβα,
    root_reflectionPerm_of_pairingIn_neg_one P hαβ, add_comm]

/-- **Braid relation for `⟨α, β^∨⟩ = ⟨β, α^∨⟩ = -1`:** `s_α s_β s_α = s_β s_α s_β`. -/
theorem ofIdx_braid_of_pairingIn_neg_one {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1) :
    ofIdx P α * ofIdx P β * ofIdx P α = ofIdx P β * ofIdx P α * ofIdx P β := by
  rw [← ofIdx_reflectionPerm_eq_mul_mul, ← ofIdx_reflectionPerm_eq_mul_mul,
    reflectionPerm_comm_of_pairingIn_neg_one P hαβ hβα]

/-- First 2-step $A_2$ factorization: `s_α s_β = s_β s_{s_α(β)}`. -/
theorem ofIdx_mul_ofIdx_eq_right {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hβα : P.pairingIn ℤ β α = -1) :
    ofIdx P α * ofIdx P β = ofIdx P β * ofIdx P (P.reflectionPerm α β) := by
  rw [ofIdx_reflectionPerm_eq_mul_mul, ofIdx_braid_of_pairingIn_neg_one P hαβ hβα]
  simp only [← mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, one_mul]

end RankTwoPairing

end PaperLib

