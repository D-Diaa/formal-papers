module

public import PaperLib.Combinatorics.Young.Abacus
public import PaperLib.RepresentationTheory.Symmetric.Branching
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.Combinatorics.Young.StandardTableau.Corner

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.Combinatorics.Young.StandardTableau.Reading

/-!
# Rim-Hook Tableaux and the Abacus Compression Sign

Enumerative and sign theory of rim-$j$ hook tableaux on Young diagrams, following James–Kerber
(*The Representation Theory of the Symmetric Group*, Ch. 2.7) and Stanley (*Enumerative
Combinatorics* Vol. 2, Ex. 7.59).
-/

public section

open Finset

namespace YoungDiagram

/-! ### 1. Rim-$j$ Hook Chains and Basic Properties -/

/-- A chain `c : Fin (t + 1) → YoungDiagram` is a **rim-$j$ hook chain** for `μ` if `c 0 = ⊥`,
`c (Fin.last t) = μ`, and each step `c k.succ / c k.castSucc` is a rim-$j$ hook. -/
@[expose]
def IsRimHookChain (j t : ℕ) (μ : YoungDiagram) (c : Fin (t + 1) → YoungDiagram) : Prop :=
  c 0 = ⊥ ∧ c (Fin.last t) = μ ∧
    ∀ k : Fin t, (c k.succ).IsRimHook (c k.castSucc) ∧ (c k.succ).card = (c k.castSucc).card + j

/-- Defining characterization of `YoungDiagram.IsRimHookChain`. -/
theorem isRimHookChain_def (j t : ℕ) (μ : YoungDiagram) (c : Fin (t + 1) → YoungDiagram) :
    IsRimHookChain j t μ c ↔ c 0 = ⊥ ∧ c (Fin.last t) = μ ∧
      ∀ k : Fin t, (c k.succ).IsRimHook (c k.castSucc) ∧
        (c k.succ).card = (c k.castSucc).card + j := Iff.rfl

namespace IsRimHookChain
variable {j t : ℕ} {μ : YoungDiagram} {c : Fin (t + 1) → YoungDiagram}
/-- Initial diagram of a rim-$j$ hook chain is `⊥`. -/
theorem zero (hc : IsRimHookChain j t μ c) : c 0 = ⊥ := hc.1

/-- Final diagram of a rim-$j$ hook chain is `μ`. -/
theorem last (hc : IsRimHookChain j t μ c) : c (Fin.last t) = μ := hc.2.1

/-- Each step in a rim-$j$ hook chain is a rim hook. -/
theorem step_isRimHook (hc : IsRimHookChain j t μ c) (k : Fin t) :
    (c k.succ).IsRimHook (c k.castSucc) := (hc.2.2 k).1

/-- Each step in a rim-$j$ hook chain adds `j` cells. -/
theorem step_card (hc : IsRimHookChain j t μ c) (k : Fin t) :
    (c k.succ).card = (c k.castSucc).card + j := (hc.2.2 k).2

/-- Every rim-$j$ hook chain is monotone. -/
theorem monotone (hc : IsRimHookChain j t μ c) : Monotone c :=
  Fin.monotone_iff_le_succ.mpr fun k ↦ (hc.step_isRimHook k).le

/-- Every diagram in a rim-$j$ hook chain ending at `μ` lies below `μ`. -/
theorem le_last (hc : IsRimHookChain j t μ c) (k : Fin (t + 1)) : c k ≤ μ :=
  (hc.monotone (Fin.le_last k)).trans_eq hc.last

/-- The `k`-th diagram in a rim-$j$ hook chain has cardinality `k.val * j`. -/
theorem card_apply (hc : IsRimHookChain j t μ c) (k : Fin (t + 1)) : (c k).card = k.val * j := by
  induction k using Fin.induction with
  | zero => simp [hc.zero, YoungDiagram.card]
  | succ i ih => rw [hc.step_card i, ih, Fin.val_castSucc, Fin.val_succ, Nat.succ_mul]

/-- The endpoint `μ` of a rim-$j$ hook chain of length `t` has cardinality `t * j`. -/
theorem card_eq (hc : IsRimHookChain j t μ c) : μ.card = t * j := by
  simpa [hc.last, Fin.val_last] using hc.card_apply (Fin.last t)
end IsRimHookChain

/-- The subtype of rim-$j$ hook chains of length `t` from `⊥` to `μ`. -/
@[expose]
def rimHookChains (j t : ℕ) (μ : YoungDiagram) : Type :=
  {c : Fin (t + 1) → YoungDiagram // IsRimHookChain j t μ c}

/-- Definitional formula for `YoungDiagram.rimHookChains`. -/
theorem rimHookChains_def (j t : ℕ) (μ : YoungDiagram) :
    rimHookChains j t μ = {c : Fin (t + 1) → YoungDiagram // IsRimHookChain j t μ c} := rfl

/-- Rim-$j$ hook chains ending at `μ` form a finite type. -/
noncomputable instance instFintypeRimHookChains (j t : ℕ) (μ : YoungDiagram) :
    Fintype (rimHookChains j t μ) := by
  classical
  have : Finite {ν : YoungDiagram // ν ≤ μ} := Set.finite_coe_iff.mpr (finite_Iic μ)
  exact @Fintype.ofFinite _ (Finite.of_injective
    (fun c : rimHookChains j t μ ↦ fun k ↦ (⟨c.1 k, c.2.le_last k⟩ : {ν // ν ≤ μ}))
    fun _ _ h ↦ Subtype.ext (funext fun k ↦ congrArg Subtype.val (congrFun h k)))

/-- The **rim-$j$ hook tableau count** $f^{\mu, j}_t$. -/
@[expose]
noncomputable def rimHookTableauCount (j t : ℕ) (μ : YoungDiagram) : ℕ :=
  Fintype.card (rimHookChains j t μ)

/-- Definitional formula for `YoungDiagram.rimHookTableauCount`. -/
theorem rimHookTableauCount_def (j t : ℕ) (μ : YoungDiagram) :
    rimHookTableauCount j t μ = Fintype.card (rimHookChains j t μ) := rfl

/-- At length `t = 0`, `rimHookTableauCount j 0 μ` is `1` when `μ = ⊥` and `0` otherwise. -/
@[simp]
theorem rimHookTableauCount_zero_left (j : ℕ) (μ : YoungDiagram) [Decidable (μ = ⊥)] :
    rimHookTableauCount j 0 μ = if μ = ⊥ then 1 else 0 := by
  rw [rimHookTableauCount_def]; split_ifs with hμ
  · subst hμ; exact Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ ⊥, rfl, rfl, fun k ↦ k.elim0⟩,
      fun c ↦ Subtype.ext (funext fun k ↦ by rw [Fin.eq_zero k, c.2.zero])⟩
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun c ↦ hμ (c.2.last.symm.trans c.2.zero)⟩

/-- No positive-length chain can consist of rim-$0$ hooks. -/
@[simp]
theorem rimHookTableauCount_zero_step {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    rimHookTableauCount 0 t μ = 0 := by
  rw [rimHookTableauCount_def, Fintype.card_eq_zero_iff]; refine ⟨fun c ↦ ?_⟩
  have := (c.2.step_isRimHook ⟨0, ht⟩).card_lt; have := c.2.step_card ⟨0, ht⟩; omega

/-! ### 2. One-Step $j$-Quotient Corner Bijection -/

private lemma mul_add_fin_eq_iff {j : ℕ} (hj : 1 ≤ j) {r₁ r₂ : Fin j} {q₁ q₂ : ℤ} :
    (j : ℤ) * q₁ + (r₁.1 : ℤ) = (j : ℤ) * q₂ + (r₂.1 : ℤ) ↔ r₁ = r₂ ∧ q₁ = q₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hr, hq⟩ ↦ hr ▸ hq ▸ rfl⟩
  have hm := congrArg (· % (j : ℤ)) h
  rw [Int.mul_add_emod_self_left, Int.mul_add_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hm
  obtain rfl : r₁ = r₂ := Fin.ext (by omega)
  exact ⟨rfl, mul_left_cancel₀ (by omega : (j : ℤ) ≠ 0) (by linarith)⟩

/-- Removing a rim-$j$ hook (`μ.IsRimHook ν`, `μ.card = ν.card + j`) occupying rows `[a, b]`
replaces `μ.intBetaNumber a` by `μ.intBetaNumber a - j` (`= ν.intBetaNumber b`). -/
theorem IsRimHook.range_intBetaNumber_eq {j a b : ℕ} {μ ν : YoungDiagram}
    (hrim : μ.IsRimHook ν) (hcard : μ.card = ν.card + j)
    (hab : μ.rimHookRows ν = Finset.Icc a b) :
    ν.intBetaNumber b = μ.intBetaNumber a - (j : ℤ) ∧
      μ.intBetaNumber a ∉ Set.range ν.intBetaNumber ∧
      ν.intBetaNumber b ∉ Set.range μ.intBetaNumber ∧
      Set.range ν.intBetaNumber = insert (μ.intBetaNumber a - (j : ℤ))
        (Set.range μ.intBetaNumber \ {μ.intBetaNumber a}) := by
  have hj : 1 ≤ j := by
    have hlt : ν.cells ⊂ μ.cells :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hrim.le, fun h ↦ hrim.ne (YoungDiagram.ext h)⟩
    have := Finset.card_lt_card hlt
    change ν.card < μ.card at this; omega
  have hle := hrim.le_of_rimHookRows_eq_Icc hab
  have hb := hrim.lt_colLen_of_rimHookRows_eq_Icc hab
  have hνR : ν.colLen 0 ≤ μ.colLen 0 := colLen_le_of_le hrim.le 0
  set R := μ.colLen 0; have haR : a < R := hle.trans_lt hb; have : NeZero R := ⟨by omega⟩
  have hdiff : ν.intBetaNumber b = μ.intBetaNumber a - (j : ℤ) := by
    have := hrim.card_add_betaNumber hab hb
    have := μ.betaNumber_eq_intBetaNumber_add haR; have := ν.betaNumber_eq_intBetaNumber_add hb
    omega
  let σ := Fin.cycleIcc (⟨a, haR⟩ : Fin R) ⟨b, hb⟩
  let τ (i : ℕ) : ℕ := if hi : i < R then (σ ⟨i, hi⟩).1 else i
  let τ' (i : ℕ) : ℕ := if hi : i < R then (σ.symm ⟨i, hi⟩).1 else i
  have hτb : τ b = a := by simp [τ, hb, Fin.cycleIcc_of_last (Fin.mk_le_mk.mpr hle), σ]
  have hτ_inv (i : ℕ) : τ' (τ i) = i := by by_cases hi : i < R <;> simp [τ, τ', hi]
  have hτ'_inv (i : ℕ) : τ (τ' i) = i := by by_cases hi : i < R <;> simp [τ, τ', hi]
  have hτa : τ' a = b := by rw [← hτb, hτ_inv]
  have hνμ : ∀ {i}, i ≠ b → ν.intBetaNumber i = μ.intBetaNumber (τ i) := fun {i} hib ↦ by
    by_cases hi : i < R
    · have h0 := congrFun (hrim.update_betaNumber_eq_comp_cycleIcc hab hb) ⟨i, hi⟩
      rw [Function.update_of_ne (fun h ↦ hib (congrArg Fin.val h)), Function.comp_apply] at h0
      change ν.betaNumber R i = μ.betaNumber R (σ ⟨i, hi⟩).1 at h0
      have := ν.betaNumber_eq_intBetaNumber_add hi
      have := μ.betaNumber_eq_intBetaNumber_add (σ ⟨i, hi⟩).2
      simp only [τ, hi, ↓reduceDIte]; omega
    · simp only [τ, hi, ↓reduceDIte]
      exact (ν.intBetaNumber_eq_neg_of_colLen_le (hνR.trans (Nat.not_lt.mp hi))).trans
        (μ.intBetaNumber_eq_neg_of_colLen_le (Nat.not_lt.mp hi)).symm
  have ha_not : μ.intBetaNumber a ∉ Set.range ν.intBetaNumber := fun ⟨i, hi⟩ ↦ by
    by_cases hib : i = b
    · subst hib; omega
    · exact hib (by rw [← hτ_inv i, μ.strictAnti_intBetaNumber.injective
        ((hνμ hib).symm.trans hi), hτa])
  have hb_not : ν.intBetaNumber b ∉ Set.range μ.intBetaNumber := fun ⟨i, hi⟩ ↦ by
    have hne : τ' i ≠ b := fun h ↦ by
      have hia : i = a := by rw [← hτ'_inv i, h, hτb]
      subst hia; omega
    exact hne (ν.strictAnti_intBetaNumber.injective
      (by rw [hνμ hne, hτ'_inv]; exact hi.symm)).symm
  refine ⟨hdiff, ha_not, hb_not, Set.ext fun z ↦ ?_⟩
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · subst hi; by_cases hib : i = b
    · exact Or.inl (hib ▸ hdiff)
    · exact Or.inr ⟨⟨τ i, (hνμ hib).symm⟩, fun heq ↦ ha_not ⟨i, heq⟩⟩
  · rintro (rfl | ⟨⟨i, rfl⟩, hne⟩)
    · exact ⟨b, hdiff⟩
    · have hτ' : τ' i ≠ b := fun h ↦ hne (congrArg μ.intBetaNumber (by rw [← hτ'_inv i, h, hτb]))
      exact ⟨τ' i, by rw [hνμ hτ', hτ'_inv]⟩

private lemma shiftedBetaSet_erase_eq {D : YoungDiagram} {cell : ℕ × ℕ} (hc : D.IsCorner cell)
    (ch : ℤ) :
    D.intBetaNumber cell.1 + ch ∈ D.shiftedBetaSet ch ∧
      D.intBetaNumber cell.1 + ch - 1 ∉ D.shiftedBetaSet ch ∧
      (D.erase cell).shiftedBetaSet ch = insert (D.intBetaNumber cell.1 + ch - 1)
        (D.shiftedBetaSet ch \ {D.intBetaNumber cell.1 + ch}) := by
  have hrow := hc.rowLen_eq_snd_add_one
  have hbelow := Nat.not_lt.mp (mt mem_iff_lt_rowLen.mpr hc.below_notMem)
  have hnot : D.intBetaNumber cell.1 + ch - 1 ∉ D.shiftedBetaSet ch := by
    rw [mem_shiftedBetaSet_iff]; rintro ⟨k, hk⟩
    rcases le_or_gt k cell.1 with hle | hlt
    · have := D.strictAnti_intBetaNumber.antitone hle; omega
    · have := D.rowLen_anti (cell.1 + 1) k hlt; simp only [intBetaNumber_apply] at hk; omega
  have hlen : ∀ {k}, k ≠ cell.1 → (D.erase cell).rowLen k = D.rowLen k := fun hk ↦
    hc.rowLen_erase.trans (ite_eq_right_iff.mpr fun h ↦ (hk h.symm).elim)
  refine ⟨mem_shiftedBetaSet_iff.mpr ⟨cell.1, rfl⟩, hnot, Set.ext fun z ↦ ?_⟩
  simp only [mem_shiftedBetaSet_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hk; rcases eq_or_ne k cell.1 with rfl | hk
    · left; simp [intBetaNumber_apply, hc.rowLen_erase]; omega
    · refine Or.inr ⟨⟨k, by simp [intBetaNumber_apply, hlen hk]⟩, fun heq ↦ hk ?_⟩
      simp only [intBetaNumber_apply, hlen hk] at heq
      exact (D.strictAnti_intBetaNumber.injective (by simp [intBetaNumber_apply]; omega)).symm
  · rcases h with rfl | ⟨⟨k, rfl⟩, hne⟩
    · exact ⟨cell.1, by simp [intBetaNumber_apply, hc.rowLen_erase]; omega⟩
    · exact ⟨k, by simp [intBetaNumber_apply, hlen (fun h ↦ hne (h ▸ rfl))]⟩

private lemma exists_corner_erase_shiftedBetaSet {D : YoungDiagram} {ch q : ℤ}
    (hq : q ∈ D.shiftedBetaSet ch) (hq1 : q - 1 ∉ D.shiftedBetaSet ch) :
    ∃ cell ∈ D.corners,
      (D.erase cell).shiftedBetaSet ch = insert (q - 1) (D.shiftedBetaSet ch \ {q}) := by
  obtain ⟨i, rfl⟩ := mem_shiftedBetaSet_iff.mp hq
  have hne : D.intBetaNumber i + ch - 1 ≠ D.intBetaNumber (i + 1) + ch := fun h ↦
    hq1 (mem_shiftedBetaSet_iff.mpr ⟨i + 1, h.symm⟩)
  have := D.rowLen_anti i (i + 1) (Nat.le_succ i); simp only [intBetaNumber_apply] at hne
  have hc : D.IsCorner (i, D.rowLen i - 1) := (isCorner_def D _).mpr (by
    simp only [mem_iff_lt_rowLen, not_lt]; exact ⟨by omega, by omega, by omega⟩)
  exact ⟨(i, D.rowLen i - 1), mem_corners.mpr hc, (shiftedBetaSet_erase_eq hc ch).2.2⟩

/-- Removing a rim-$j$ hook (`1 ≤ j`) preserves the $j$-core and runner charges, and erases one
corner from a unique runner's $j$-quotient diagram. -/
theorem IsRimHook.pCoreQuotientEquiv_eq {j : ℕ} (hj : 1 ≤ j) {μ ν : YoungDiagram}
    (hrim : μ.IsRimHook ν) (hcard : μ.card = ν.card + j) :
    (pCoreQuotientEquiv j hj ν).1 = (pCoreQuotientEquiv j hj μ).1 ∧
      ν.pAbacusCharge j hj = μ.pAbacusCharge j hj ∧
      ∃ (r₀ : Fin j) (cell : ((pCoreQuotientEquiv j hj μ).2 r₀).corners),
        (pCoreQuotientEquiv j hj ν).2 = Function.update (pCoreQuotientEquiv j hj μ).2 r₀
          (((pCoreQuotientEquiv j hj μ).2 r₀).erase cell.1) := by
  obtain ⟨a, b, -, hab⟩ := hrim.exists_rimHookRows_eq_Icc
  obtain ⟨_, _, hb_notMem, hrange⟩ := hrim.range_intBetaNumber_eq hcard hab
  set x₀ := μ.intBetaNumber a
  let r₀ : Fin j := ⟨(x₀ % (j : ℤ)).toNat, by
    have := Int.emod_nonneg x₀ (by omega : (j : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x₀ (by omega : (0 : ℤ) < j); omega⟩
  let q₀ : ℤ := x₀ / (j : ℤ)
  have hx₀ : x₀ = (j : ℤ) * q₀ + (r₀.1 : ℤ) := by
    have := Int.emod_nonneg x₀ (by omega : (j : ℤ) ≠ 0)
    dsimp only [r₀, q₀]; rw [Int.toNat_of_nonneg this, Int.mul_ediv_add_emod]
  have hx₀' : x₀ - (j : ℤ) = (j : ℤ) * (q₀ - 1) + (r₀.1 : ℤ) := by linarith
  have hrun_ne (r : Fin j) (hne : r ≠ r₀) : ν.abacusRunner j r.1 = μ.abacusRunner j r.1 := by
    ext q; simp only [mem_abacusRunner_iff, ← Set.mem_range, hrange, Set.mem_insert_iff,
      Set.mem_sdiff, Set.mem_singleton_iff]; rw [hx₀', hx₀]; simp only [mul_add_fin_eq_iff hj]
    exact ⟨fun h ↦ h.elim (fun ⟨e, _⟩ ↦ (hne e).elim) And.left,
      fun hm ↦ Or.inr ⟨hm, fun ⟨e, _⟩ ↦ hne e⟩⟩
  have hrun_r₀ : ν.abacusRunner j r₀.1 = insert (q₀ - 1) (μ.abacusRunner j r₀.1 \ {q₀}) := by
    ext q; simp only [mem_abacusRunner_iff, ← Set.mem_range, hrange, Set.mem_insert_iff,
      Set.mem_sdiff, Set.mem_singleton_iff]; rw [hx₀', hx₀]; simp [mul_add_fin_eq_iff hj]
  have hq₀_mem : q₀ ∈ ((pCoreQuotientEquiv j hj μ).2 r₀).shiftedBetaSet
      (μ.pAbacusCharge j hj r₀) := by
    rw [← abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv j hj μ r₀,
      mem_abacusRunner_iff, ← hx₀]; exact ⟨a, rfl⟩
  have hq₀_not : q₀ - 1 ∉ ((pCoreQuotientEquiv j hj μ).2 r₀).shiftedBetaSet
      (μ.pAbacusCharge j hj r₀) := by
    rw [← abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv j hj μ r₀,
      mem_abacusRunner_iff, ← hx₀']; rintro ⟨i, hi⟩; exact hb_notMem ⟨i, by linarith⟩
  obtain ⟨cell, hcell, herase⟩ := exists_corner_erase_shiftedBetaSet hq₀_mem hq₀_not
  have hcore_eq : pCoreQuotientEquiv j hj ν = ((pCoreQuotientEquiv j hj μ).1,
      Function.update (pCoreQuotientEquiv j hj μ).2 r₀
        (((pCoreQuotientEquiv j hj μ).2 r₀).erase cell)) := by
    rw [pCoreQuotientEquiv_eq_iff]; refine ⟨μ.pAbacusCharge j hj, fun r ↦ ?_,
      fun r ↦ abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot j hj μ r⟩
    by_cases hr : r = r₀
    · subst hr; simp only [Function.update_self, herase, hrun_r₀]
      rw [abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv]
    · simp only [Function.update_of_ne hr, hrun_ne r hr]
      rw [abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv]
  have hcharge_eq : ν.pAbacusCharge j hj = μ.pAbacusCharge j hj := funext fun r ↦ by
    have h1 := abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot j hj ν r
    have h2 := abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot j hj μ r
    rw [congrArg (fun x ↦ x.1.1) hcore_eq] at h1
    exact (shiftedBetaSet_inj.mp (h1.symm.trans h2)).1
  exact ⟨by rw [hcore_eq], hcharge_eq, r₀, ⟨cell, hcell⟩, congrArg Prod.snd hcore_eq⟩

private lemma insert_sdiff_eq_imp_eq {α : Type*} {x y : α} {A B : Set α}
    (hxA : x ∈ A) (hxB : x ∈ B) (hyA : y ∉ A) (hyB : y ∉ B)
    (h : insert y (A \ {x}) = insert y (B \ {x})) : A = B := by
  ext z; by_cases hzx : z = x; · subst hzx; exact ⟨fun _ ↦ hxB, fun _ ↦ hxA⟩
  by_cases hzy : z = y; · subst hzy; exact ⟨fun h' ↦ (hyA h').elim, fun h' ↦ (hyB h').elim⟩
  have hz := congrArg (z ∈ ·) h
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, hzy, hzx,
    false_or, not_false_eq_true, and_true] at hz; exact eq_iff_iff.mp hz

private lemma interleaveRunners_update_erase {j : ℕ} (hj : 1 ≤ j) (S : Fin j → Set ℤ)
    (r₀ : Fin j) {q₀ : ℤ} :
    Abacus.interleaveRunners j (Function.update S r₀ (insert (q₀ - 1) (S r₀ \ {q₀}))) =
      insert ((j : ℤ) * q₀ + (r₀.1 : ℤ) - j)
        (Abacus.interleaveRunners j S \ {(j : ℤ) * q₀ + (r₀.1 : ℤ)}) := by
  ext z; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    Abacus.mem_interleaveRunners_iff]
  refine ⟨fun ⟨r, q', hq', h⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst h; by_cases hr : r = r₀
    · subst hr; rw [Function.update_self] at hq'
      exact hq'.elim (fun h ↦ Or.inl (by rw [h]; ring))
        fun ⟨hm, hn⟩ ↦ Or.inr ⟨⟨r, q', hm, rfl⟩, fun h ↦ hn ((mul_add_fin_eq_iff hj).mp h).2⟩
    · rw [Function.update_of_ne hr] at hq'
      exact Or.inr ⟨⟨r, q', hq', rfl⟩, fun h ↦ hr ((mul_add_fin_eq_iff hj).mp h).1⟩
  · rcases h with rfl | ⟨⟨r, q', hq', rfl⟩, hne⟩
    · exact ⟨r₀, q₀ - 1, by rw [Function.update_self]; exact Set.mem_insert _ _, by ring⟩
    · refine ⟨r, q', ?_, rfl⟩; by_cases hr : r = r₀
      · subst hr; rw [Function.update_self]
        exact Set.mem_insert_of_mem _ ⟨hq', fun h ↦ hne (h ▸ rfl)⟩
      · rwa [Function.update_of_ne hr]

private lemma quotCornerToRimHook_spec (j : ℕ) (hj : 1 ≤ j) (μ : YoungDiagram)
    (rc : Σ r : Fin j, ((pCoreQuotientEquiv j hj μ).2 r).corners) :
    let ν := (pCoreQuotientEquiv j hj).symm ((pCoreQuotientEquiv j hj μ).1,
      Function.update (pCoreQuotientEquiv j hj μ).2 rc.1
        (((pCoreQuotientEquiv j hj μ).2 rc.1).erase rc.2.1))
    μ.IsRimHook ν ∧ μ.card = ν.card + j := by
  let q := (pCoreQuotientEquiv j hj μ).2; let D := q rc.1
  let hc : D.IsCorner rc.2.1 := mem_corners.mp rc.2.2
  let ch := μ.pAbacusCharge j hj rc.1; let q₀ := D.intBetaNumber rc.2.1.1 + ch
  let x₀ := (j : ℤ) * q₀ + (rc.1.1 : ℤ)
  let ν := (pCoreQuotientEquiv j hj).symm
    ((pCoreQuotientEquiv j hj μ).1, Function.update q rc.1 (D.erase rc.2.1))
  have hcore_ch : (pCoreQuotientEquiv j hj μ).1.1.pAbacusCharge j hj = μ.pAbacusCharge j hj := by
    simpa using (pAbacusCharge_pCoreQuotientEquiv_symm j hj (pCoreQuotientEquiv j hj μ)).symm
  have hμ_inter : Set.range μ.intBetaNumber = Abacus.interleaveRunners j
      (fun r ↦ (q r).shiftedBetaSet (μ.pAbacusCharge j hj r)) := by
    rw [← shiftedBetaSet_zero, ← Abacus.interleaveRunners_abacusRunner hj μ]
    exact congrArg (Abacus.interleaveRunners j)
      (funext fun r ↦ abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv j hj μ r)
  have hx₀_mem : x₀ ∈ Set.range μ.intBetaNumber := hμ_inter ▸
    Abacus.mem_interleaveRunners_iff.mpr ⟨rc.1, q₀, (shiftedBetaSet_erase_eq hc ch).1, rfl⟩
  have hx₀_not : x₀ - (j : ℤ) ∉ Set.range μ.intBetaNumber := by
    rw [hμ_inter, Abacus.mem_interleaveRunners_iff]; rintro ⟨r, q', hq', heq⟩
    have hq_eq : (j : ℤ) * (q₀ - 1) + (rc.1.1 : ℤ) = (j : ℤ) * q' + (r.1 : ℤ) := by
      dsimp only [x₀] at heq; linarith
    obtain ⟨hr, hqq⟩ := (mul_add_fin_eq_iff hj).mp hq_eq
    rw [← hr] at hq'; exact (shiftedBetaSet_erase_eq hc ch).2.1 (hqq ▸ hq')
  have hrange_ν : Set.range ν.intBetaNumber =
      insert (x₀ - (j : ℤ)) (Set.range μ.intBetaNumber \ {x₀}) := by
    have h1 := range_intBetaNumber_pCoreQuotientEquiv_symm j hj
      ((pCoreQuotientEquiv j hj μ).1, Function.update q rc.1 (D.erase rc.2.1))
    have hupd : (fun r ↦ (Function.update q rc.1 (D.erase rc.2.1) r).shiftedBetaSet
        (μ.pAbacusCharge j hj r)) = Function.update (fun r ↦ (q r).shiftedBetaSet
        (μ.pAbacusCharge j hj r)) rc.1 (insert (q₀ - 1) ((q rc.1).shiftedBetaSet ch \ {q₀})) := by
      funext r; by_cases hr : r = rc.1
      · subst hr; simp only [Function.update_self]; exact (shiftedBetaSet_erase_eq hc ch).2.2
      · simp [hr]
    rw [h1, hcore_ch, hupd, interleaveRunners_update_erase hj, hμ_inter]
  obtain ⟨b₀, hb₀⟩ : x₀ - (j : ℤ) ∈ Set.range ν.intBetaNumber := hrange_ν ▸ Set.mem_insert _ _
  let R := max (max (μ.colLen 0) (ν.colLen 0)) (b₀ + 1); have : NeZero R := ⟨by omega⟩
  have hb₀_lt : b₀ < R := (Nat.lt_succ_self b₀).trans_le (le_max_right _ _)
  have hfree : ∀ i < R, ν.betaNumber R i ≠ ν.betaNumber R b₀ + j := fun i hi h ↦ by
    have := ν.betaNumber_eq_intBetaNumber_add hi; have := ν.betaNumber_eq_intBetaNumber_add hb₀_lt
    have hmem : x₀ ∈ Set.range ν.intBetaNumber := ⟨i, by omega⟩
    rw [hrange_ν, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hmem
    rcases hmem with hmem | ⟨_, hne⟩ <;> [omega; exact hne rfl]
  obtain ⟨μ', hrim', -, hcard', a', hab'⟩ :=
    exists_isRimHook_rimHookRows_eq_Icc ((le_max_right _ _).trans (le_max_left _ _)) hb₀_lt hfree
  obtain ⟨hdiff', _, hb₀_not, hrange'⟩ := hrim'.range_intBetaNumber_eq hcard' hab'
  have hdiff_eq : μ'.intBetaNumber a' = x₀ := by omega
  have hμ'_eq : μ' = μ := (shiftedBetaSet_inj (c₁ := 0) (c₂ := 0)).mp (by
    rw [shiftedBetaSet_zero, shiftedBetaSet_zero]
    exact insert_sdiff_eq_imp_eq ⟨a', hdiff_eq⟩ hx₀_mem (hb₀ ▸ hb₀_not) hx₀_not
      (by rw [show insert (x₀ - (j : ℤ)) (Set.range μ'.intBetaNumber \ {x₀}) =
          insert (μ'.intBetaNumber a' - (j : ℤ))
            (Set.range μ'.intBetaNumber \ {μ'.intBetaNumber a'}) from by rw [hdiff_eq],
        ← hrange', hrange_ν])) |>.2
  exact Eq.subst (motive := fun X ↦ X.IsRimHook ν ∧ X.card = ν.card + j) hμ'_eq ⟨hrim', hcard'⟩

private noncomputable def quotCornerToRimHook (j : ℕ) (hj : 1 ≤ j) (μ : YoungDiagram)
    (rc : Σ r : Fin j, ((pCoreQuotientEquiv j hj μ).2 r).corners) :
    {ν : YoungDiagram // μ.IsRimHook ν ∧ μ.card = ν.card + j} :=
  ⟨(pCoreQuotientEquiv j hj).symm ((pCoreQuotientEquiv j hj μ).1,
      Function.update (pCoreQuotientEquiv j hj μ).2 rc.1
        (((pCoreQuotientEquiv j hj μ).2 rc.1).erase rc.2.1)),
    quotCornerToRimHook_spec j hj μ rc⟩

private lemma quotCornerToRimHook_bijective (j : ℕ) (hj : 1 ≤ j) (μ : YoungDiagram) :
    Function.Bijective (quotCornerToRimHook j hj μ) := by
  let q := (pCoreQuotientEquiv j hj μ).2
  refine ⟨fun ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h ↦ ?_, fun ⟨ν, hrim, hcard⟩ ↦ ?_⟩
  · have hν := congrArg (fun x : {ν // μ.IsRimHook ν ∧ μ.card = ν.card + j} ↦
      (pCoreQuotientEquiv j hj x.1).2) h
    dsimp only [quotCornerToRimHook] at hν
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hν
    have hr_eq : r₁ = r₂ := by
      by_contra hne; have hc := congrArg (fun f : Fin j → YoungDiagram ↦ (f r₁).card) hν
      simp only [Function.update_self, Function.update_of_ne hne] at hc
      have := (mem_corners.mp c₁.2).card_erase; omega
    subst hr_eq; have herase := congrArg (fun f : Fin j → YoungDiagram ↦ (f r₁).cells) hν
    simp only [Function.update_self, (mem_corners.mp c₁.2).cells_erase,
      (mem_corners.mp c₂.2).cells_erase] at herase
    have hc_eq : c₁.1 = c₂.1 := by
      by_contra hne
      have hm : c₁.1 ∈ (q r₁).cells.erase c₂.1 :=
        Finset.mem_erase.mpr ⟨hne, (mem_corners.mp c₁.2).mem⟩
      rw [← herase] at hm; exact (Finset.mem_erase.mp hm).1 rfl
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hc_eq))
  · obtain ⟨hcore, _, r₀, cell, hq⟩ := hrim.pCoreQuotientEquiv_eq hj hcard
    refine ⟨⟨r₀, cell⟩, Subtype.ext ((pCoreQuotientEquiv j hj).injective ?_)⟩
    dsimp only [quotCornerToRimHook]; rw [Equiv.apply_symm_apply]
    exact Prod.ext hcore.symm hq.symm

/-- **One-step $j$-quotient corner bijection**: for $1 \le j$, rim-$j$ hook removals from `μ`
biject onto `(r, c)` with `r : Fin j` and `c` a corner of `(pCoreQuotientEquiv j hj μ).2 r`. -/
noncomputable def rimHookStepEquivQuotientCorner (j : ℕ) (hj : 1 ≤ j) (μ : YoungDiagram) :
    {ν : YoungDiagram // μ.IsRimHook ν ∧ μ.card = ν.card + j} ≃
      Σ r : Fin j, ((pCoreQuotientEquiv j hj μ).2 r).corners :=
  (Equiv.ofBijective (quotCornerToRimHook j hj μ) (quotCornerToRimHook_bijective j hj μ)).symm

/-- Applying `pCoreQuotientEquiv` to `(rimHookStepEquivQuotientCorner j hj μ).symm rc` updates
only runner `rc.1` by erasing corner `rc.2`. -/
@[simp]
theorem rimHookStepEquivQuotientCorner_symm_pCoreQuotientEquiv {j : ℕ} (hj : 1 ≤ j)
    (μ : YoungDiagram) (rc : Σ r : Fin j, ((pCoreQuotientEquiv j hj μ).2 r).corners) :
    pCoreQuotientEquiv j hj ((rimHookStepEquivQuotientCorner j hj μ).symm rc).1 =
      ((pCoreQuotientEquiv j hj μ).1, Function.update (pCoreQuotientEquiv j hj μ).2 rc.1
        (((pCoreQuotientEquiv j hj μ).2 rc.1).erase rc.2.1)) :=
  Equiv.apply_symm_apply (pCoreQuotientEquiv j hj) _

/-- Removing a rim-$j$ hook via `rimHookStepEquivQuotientCorner` preserves the $j$-core. -/
theorem rimHookStepEquivQuotientCorner_pCore {j : ℕ} (hj : 1 ≤ j) (μ : YoungDiagram)
    (ν : {ν : YoungDiagram // μ.IsRimHook ν ∧ μ.card = ν.card + j}) :
    (pCoreQuotientEquiv j hj ν.1).1 = (pCoreQuotientEquiv j hj μ).1 := by
  have h := rimHookStepEquivQuotientCorner_symm_pCoreQuotientEquiv hj μ
    (rimHookStepEquivQuotientCorner j hj μ ν)
  rw [Equiv.symm_apply_apply] at h; rw [h]

/-! ### 3. James–Kerber Counting Formula for Rim-$j$ Hook Tableaux -/

/-- The $j$-core of the empty Young diagram `⊥` is `⊥`. -/
@[simp]
theorem pCore_bot {j : ℕ} (hj : 1 ≤ j) : (pCoreQuotientEquiv j hj ⊥).1.1 = ⊥ := by
  have hp : pCoreQuotientEquiv j hj ⊥ = (⟨⊥, isCore_bot j⟩, fun _ ↦ ⊥) :=
    (pCoreQuotientEquiv_eq_iff j hj ⊥ _).mpr ⟨(⊥ : YoungDiagram).pAbacusCharge j hj,
      fun r ↦ abacusRunner_eq_shiftedBetaSet_bot_of_isCore j hj (isCore_bot j) r,
      fun r ↦ abacusRunner_eq_shiftedBetaSet_bot_of_isCore j hj (isCore_bot j) r⟩
  rw [hp]

/-- Any diagram `μ` admitting a rim-$j$ hook chain ($1 \le j$) has trivial $j$-core `⊥`. -/
theorem IsRimHookChain.pCore_eq_bot {j t : ℕ} (hj : 1 ≤ j) {μ : YoungDiagram}
    {c : Fin (t + 1) → YoungDiagram} (hc : IsRimHookChain j t μ c) :
    (pCoreQuotientEquiv j hj μ).1.1 = ⊥ := by
  have hall : ∀ k : Fin (t + 1), (pCoreQuotientEquiv j hj (c k)).1.1 = ⊥ := fun k ↦ by
    induction k using Fin.induction with
    | zero => rw [hc.zero]; exact pCore_bot hj
    | succ i ih => exact (congrArg Subtype.val
        ((hc.step_isRimHook i).pCoreQuotientEquiv_eq hj (hc.step_card i)).1).symm.trans ih
  simpa [hc.last] using hall (Fin.last t)

/-- If the $j$-core of `μ` is nontrivial ($1 \le j$), `rimHookTableauCount j t μ = 0`. -/
theorem rimHookTableauCount_eq_zero_of_pCore_ne_bot {j t : ℕ} (hj : 1 ≤ j) {μ : YoungDiagram}
    (hcore : (pCoreQuotientEquiv j hj μ).1.1 ≠ ⊥) : rimHookTableauCount j t μ = 0 :=
  (rimHookTableauCount_def j t μ).symm ▸
    Fintype.card_eq_zero_iff.mpr ⟨fun c ↦ hcore (c.2.pCore_eq_bot hj)⟩

/-- If `μ.card ≠ t * j`, there are no rim-$j$ hook chains of length `t` ending at `μ`. -/
theorem rimHookTableauCount_eq_zero_of_card_ne {j t : ℕ} {μ : YoungDiagram}
    (hcard : μ.card ≠ t * j) : rimHookTableauCount j t μ = 0 :=
  (rimHookTableauCount_def j t μ).symm ▸ Fintype.card_eq_zero_iff.mpr ⟨fun c ↦ hcard c.2.card_eq⟩

/-- When the $j$-core of `μ` is `⊥` and `μ.card = t * j` ($1 \le j$), the sizes of the
$j$-quotient diagrams of `μ` sum to `t`. -/
theorem sum_card_pQuotient_eq_of_pCore_eq_bot {j t : ℕ} (hj : 1 ≤ j) {μ : YoungDiagram}
    (hcore : (pCoreQuotientEquiv j hj μ).1.1 = ⊥) (hcard : μ.card = t * j) :
    ∑ r : Fin j, ((pCoreQuotientEquiv j hj μ).2 r).card = t := by
  have h := card_eq_card_pCore_add_mul_sum_pQuotient j hj μ
  rw [hcore, show (⊥ : YoungDiagram).card = 0 by simp [YoungDiagram.card], zero_add, hcard] at h
  exact Nat.eq_of_mul_eq_mul_left hj (by linarith)

private noncomputable def rimHookChainsSuccEquiv (j t : ℕ) (μ : YoungDiagram) :
    rimHookChains j (t + 1) μ ≃
      Σ ν : {ν : YoungDiagram // μ.IsRimHook ν ∧ μ.card = ν.card + j}, rimHookChains j t ν.1 where
  toFun c := ⟨⟨c.1 (Fin.last t).castSucc,
        by simpa [Fin.succ_last, c.2.last] using c.2.step_isRimHook (Fin.last t),
        by simpa [Fin.succ_last, c.2.last] using c.2.step_card (Fin.last t)⟩,
      ⟨Fin.init c.1, c.2.zero, rfl, fun k ↦ c.2.2.2 k.castSucc⟩⟩
  invFun p := ⟨Fin.snoc p.2.1 μ, by simp [p.2.2.zero], Fin.snoc_last _ _, fun k ↦ by
      induction k using Fin.lastCases with
      | last =>
        simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, p.2.2.last] using p.1.2
      | cast i =>
        rw [show i.castSucc.succ = i.succ.castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact p.2.2.2.2 i⟩
  left_inv c := Subtype.ext (by simpa [c.2.last] using Fin.snoc_init_self c.1)
  right_inv := fun ⟨⟨ν, h1, h2⟩, ⟨f, hf0, hfl, hfs⟩⟩ ↦ by
    have h1' : Fin.snoc (α := fun _ ↦ YoungDiagram) f μ (Fin.last t).castSucc = ν := by
      rw [Fin.snoc_castSucc, hfl]
    refine Sigma.ext (Subtype.ext h1') ?_
    have hheq : ∀ {ν' : YoungDiagram} (_ : ν' = ν) (g : rimHookChains j t ν'),
        g.1 = f → HEq g (⟨f, hf0, hfl, hfs⟩ : rimHookChains j t ν) := by
      rintro _ rfl ⟨g, _⟩ hgf; cases hgf; rfl
    exact hheq h1' _ (by ext i; simp [Fin.init])

private noncomputable def sytCornerSigmaEquiv (μ : YoungDiagram) (hμ : 0 < μ.card) :
    TauCeti.StandardYoungTableau μ ≃
      Σ c : μ.corners, TauCeti.StandardYoungTableau (μ.erase c.1) :=
  (Equiv.sigmaFiberEquiv (fun T : TauCeti.StandardYoungTableau μ ↦
      (⟨TauCeti.StandardYoungTableau.maxCell hμ T,
        mem_corners.mpr (TauCeti.StandardYoungTableau.isCorner_maxCell hμ T)⟩ :
        μ.corners))).symm.trans
    (Equiv.sigmaCongrRight fun c ↦ (Equiv.subtypeEquivRight fun T ↦ by
      rw [Subtype.ext_iff]
      exact TauCeti.StandardYoungTableau.maxCell_eq_iff hμ T (mem_corners.mp c.2).mem).trans
      (TauCeti.StandardYoungTableau.cornerFiberEquiv (mem_corners.mp c.2)))

private abbrev WordCount (α β : Type*) [Fintype α] [DecidableEq β] (m : β → ℕ) :=
  {f : α → β // ∀ r : β, (Finset.univ.filter fun k ↦ f k = r).card = m r}

private def wordCountSubtypeEquiv (j t : ℕ) (m : Fin j → ℕ) :
    WordCount (Fin (t + 1)) (Fin j) m ≃
      Σ r : {r : Fin j // 0 < m r},
        WordCount (Fin t) (Fin j) (fun s ↦ if s = r.1 then m r.1 - 1 else m s) where
  toFun f := ⟨⟨f.1 (Fin.last t), by
        rw [← f.2 (f.1 (Fin.last t))]
        exact Finset.card_pos.mpr ⟨Fin.last t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩,
      ⟨Fin.init f.1, fun s ↦ by
        have h := f.2 s; rw [Finset.card_filter, Fin.sum_univ_castSucc] at h
        rw [Finset.card_filter]; change (∑ x : Fin t, if f.1 x.castSucc = s then 1 else 0) = _
        by_cases hs : s = f.1 (Fin.last t) <;> simp [hs, Ne.symm] at h ⊢ <;> omega⟩⟩
  invFun p := ⟨Fin.snoc p.2.1 p.1.1, fun s ↦ by
      have h := p.2.2 s; have hr := p.1.2; rw [Finset.card_filter, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]; rw [Finset.card_filter] at h
      by_cases hs : s = p.1.1 <;> simp [hs, Ne.symm] at h ⊢ <;> omega⟩
  left_inv f := Subtype.ext (Fin.snoc_init_self f.1)
  right_inv := fun ⟨⟨r, hr⟩, ⟨f, hf⟩⟩ ↦ by
    have hheq : ∀ {r' : Fin j} (_ : r' = r)
        (g : WordCount (Fin t) (Fin j) fun s ↦ if s = r' then m r' - 1 else m s),
        g.1 = f → HEq g (⟨f, hf⟩ : WordCount (Fin t) (Fin j)
          fun s ↦ if s = r then m r - 1 else m s) := by
      rintro _ rfl ⟨g, _⟩ hgf; cases hgf; rfl
    exact Sigma.ext (Subtype.ext (Fin.snoc_last (α := fun _ ↦ Fin j) r f))
      (hheq (Fin.snoc_last (α := fun _ ↦ Fin j) r f) _ (Fin.init_snoc (α := fun _ ↦ Fin j) r f))

private def piUpdateWithoutEquiv {j : ℕ} (r : Fin j) (q : Fin j → YoungDiagram)
    (D' : YoungDiagram) :
    (∀ s : Fin j, TauCeti.StandardYoungTableau (Function.update q r D' s)) ≃
      TauCeti.StandardYoungTableau D' ×
        (∀ s : {s : Fin j // s ≠ r}, TauCeti.StandardYoungTableau (q s.1)) where
  toFun T := ⟨by simpa using T r, fun s ↦ by simpa [s.2] using T s.1⟩
  invFun p s := if hs : s = r then hs ▸ (by simpa only [Function.update_self] using p.1)
    else by simpa only [Function.update_of_ne hs] using p.2 ⟨s, hs⟩
  left_inv T := funext fun s ↦ by
    by_cases hs : s = r
    · subst hs; simp
    · simp [hs]
  right_inv p := Prod.ext (by ext c; simp) (funext fun s ↦ by ext c; simp [s.2])

private noncomputable def sytCornerProdEquiv {D : YoungDiagram} (hD : 0 < D.card) (W R : Type) :
    (Σ c : D.corners, W × (TauCeti.StandardYoungTableau (D.erase c.1) × R)) ≃
      W × (TauCeti.StandardYoungTableau D × R) where
  toFun p := (p.2.1, ((sytCornerSigmaEquiv D hD).symm ⟨p.1, p.2.2.1⟩, p.2.2.2))
  invFun p :=
    ⟨(sytCornerSigmaEquiv D hD p.2.1).1, (p.1, ((sytCornerSigmaEquiv D hD p.2.1).2, p.2.2))⟩
  left_inv := fun ⟨c, w, T, r⟩ ↦ by
    dsimp only
    have hp : sytCornerSigmaEquiv D hD ((sytCornerSigmaEquiv D hD).symm ⟨c, T⟩) = ⟨c, T⟩ :=
      Equiv.apply_symm_apply _ _
    generalize sytCornerSigmaEquiv D hD ((sytCornerSigmaEquiv D hD).symm ⟨c, T⟩) = q at hp ⊢
    subst hp; rfl
  right_inv := fun ⟨w, T, r⟩ ↦ by simp [Equiv.symm_apply_apply]

/-- **James–Kerber quotient bijection for rim-$j$ hook chains**: when $1 \le j$, the $j$-core of
`μ` is `⊥`, and `μ.card = t * j`, rim-$j$ hook chains of length `t` ending at `μ` biject onto
pairs `(f, T)` of a runner-choice sequence `f : Fin t → Fin j` visiting each runner `r` exactly
`((pCoreQuotientEquiv j hj μ).2 r).card` times and standard Young tableaux on the $j$-quotient
diagrams of `μ`. -/
noncomputable def rimHookChainsEquiv (j t : ℕ) (hj : 1 ≤ j) (μ : YoungDiagram)
    (hcore : (pCoreQuotientEquiv j hj μ).1.1 = ⊥) (hcard : μ.card = t * j) :
    rimHookChains j t μ ≃
      {f : Fin t → Fin j // ∀ r : Fin j, (Finset.univ.filter fun k ↦ f k = r).card =
        ((pCoreQuotientEquiv j hj μ).2 r).card} ×
      (∀ r : Fin j, TauCeti.StandardYoungTableau ((pCoreQuotientEquiv j hj μ).2 r)) := by
  induction t generalizing μ with
  | zero =>
    have hbot : ∀ {D : YoungDiagram}, D.card = 0 → D = ⊥ := fun {D} hD ↦
      colLen_zero_eq_zero_iff.mp (by
        by_contra hne
        have : 0 < D.card := Finset.card_pos.mpr ⟨(0, 0), mem_iff_lt_colLen.mpr (by omega)⟩
        omega)
    have hμ : μ = ⊥ := hbot (by simpa using hcard)
    have hq_bot (r : Fin j) : (pCoreQuotientEquiv j hj μ).2 r = ⊥ := hbot (by
      have hsum := sum_card_pQuotient_eq_of_pCore_eq_bot hj hcore hcard
      rw [Finset.sum_eq_zero_iff] at hsum; exact hsum r (Finset.mem_univ r))
    have hnot (r : Fin j) {x : ℕ × ℕ} (hx : x ∈ ((pCoreQuotientEquiv j hj μ).2 r).cells) :
        False := notMem_bot _ (hq_bot r ▸ hx)
    have (r : Fin j) : IsEmpty ((pCoreQuotientEquiv j hj μ).2 r).cells := ⟨fun c ↦ hnot r c.2⟩
    have (r : Fin j) : IsEmpty (Fin ((pCoreQuotientEquiv j hj μ).2 r).card) := by
      have : ((pCoreQuotientEquiv j hj μ).2 r).card = 0 := by simp [hq_bot r, YoungDiagram.card]
      exact this ▸ Fin.isEmpty
    exact
      { toFun := fun _ ↦ (⟨Fin.elim0, fun r ↦ by simp [hq_bot r, YoungDiagram.card]⟩,
          fun r ↦ ⟨Equiv.equivOfIsEmpty _ _, fun c hc ↦ (hnot r hc).elim,
            fun c hc ↦ (hnot r hc).elim⟩)
        invFun := fun _ ↦ ⟨fun _ ↦ ⊥, rfl, hμ.symm, fun k ↦ k.elim0⟩
        left_inv := fun c ↦ Subtype.ext (funext fun k ↦ by rw [Fin.eq_zero k, c.2.zero])
        right_inv := fun _ ↦ Prod.ext (Subtype.ext (funext fun k ↦ Fin.elim0 k))
          (funext fun r ↦ TauCeti.StandardYoungTableau.ext fun c ↦ (hnot r c.2).elim) }
  | succ t' ih =>
    let q := (pCoreQuotientEquiv j hj μ).2
    let W (r : Fin j) :=
      WordCount (Fin t') (Fin j) (fun s ↦ if s = r then (q r).card - 1 else (q s).card)
    have e3 : (Σ rc : (Σ r : Fin j, (q r).corners),
          rimHookChains j t' ((rimHookStepEquivQuotientCorner j hj μ).symm rc).1) ≃
        Σ rc : (Σ r : Fin j, (q r).corners), W rc.1 × (∀ s,
          TauCeti.StandardYoungTableau (Function.update q rc.1 ((q rc.1).erase rc.2.1) s)) :=
      Equiv.sigmaCongrRight fun rc ↦ by
        let ν := ((rimHookStepEquivQuotientCorner j hj μ).symm rc).1
        have hν_core : (pCoreQuotientEquiv j hj ν).1.1 = ⊥ :=
          (congrArg Subtype.val (rimHookStepEquivQuotientCorner_pCore hj μ
            ((rimHookStepEquivQuotientCorner j hj μ).symm rc))).trans hcore
        have hν_card : ν.card = t' * j := by
          have := ((rimHookStepEquivQuotientCorner j hj μ).symm rc).2.2
          dsimp only [ν]; rw [Nat.succ_mul] at hcard; omega
        have hν_q : (pCoreQuotientEquiv j hj ν).2 =
            Function.update q rc.1 ((q rc.1).erase rc.2.1) :=
          congrArg Prod.snd (rimHookStepEquivQuotientCorner_symm_pCoreQuotientEquiv hj μ rc)
        refine (ih ν hν_core hν_card).trans (Equiv.prodCongr
          (Equiv.subtypeEquivRight fun f ↦ forall_congr' fun s ↦ by
            rw [hν_q]; dsimp only [W]; by_cases hs : s = rc.1
            · subst hs; have := (mem_corners.mp rc.2.2).card_erase
              rw [Function.update_self, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; omega
            · rw [Function.update_of_ne hs, ite_eq_right_iff.mpr fun h ↦ (hs h).elim])
          (Equiv.piCongrRight fun s ↦ Equiv.cast (by rw [hν_q])))
    let e4a := Equiv.sigmaCongrRight (α := Σ r : Fin j, (q r).corners) fun rc ↦
      Equiv.prodCongr (Equiv.refl (W rc.1)) (piUpdateWithoutEquiv rc.1 q ((q rc.1).erase rc.2.1))
    let e4d := Equiv.sigmaCongrRight fun r : {r : Fin j // 0 < (q r).card} ↦
      (sytCornerProdEquiv r.2 (W r.1) _).trans
        (Equiv.prodCongr (Equiv.refl (W r.1)) ((piUpdateWithoutEquiv r.1 q (q r.1)).symm.trans
          (Equiv.piCongrRight fun s ↦ Equiv.cast
            (congrArg TauCeti.StandardYoungTableau (by rw [Function.update_eq_self])))))
    let e4c := (Equiv.sigmaSubtypeEquivOfSubset
      (fun r : Fin j ↦ Σ c : (q r).corners, W r ×
        (TauCeti.StandardYoungTableau ((q r).erase c.1) ×
          ∀ s : {s : Fin j // s ≠ r}, TauCeti.StandardYoungTableau (q s.1)))
      (fun r ↦ 0 < (q r).card) fun _ ⟨c, _⟩ ↦ (mem_corners.mp c.2).card_pos).symm
    exact (rimHookChainsSuccEquiv j t' μ).trans
      ((Equiv.sigmaCongrLeft' (β := fun ν ↦ rimHookChains j t' ν.1)
        (rimHookStepEquivQuotientCorner j hj μ)).trans (e3.trans (e4a.trans
      ((Equiv.sigmaAssoc (α := Fin j) (β := fun r ↦ (q r).corners) _).trans (e4c.trans (e4d.trans
      ((Equiv.sigmaProdDistrib (fun r : {r : Fin j // 0 < (q r).card} ↦ W r.1)
        (∀ s : Fin j, TauCeti.StandardYoungTableau (q s))).symm.trans
      (Equiv.prodCongr (wordCountSubtypeEquiv j t' (fun s ↦ (q s).card)).symm
        (Equiv.refl _)))))))))

private lemma card_wordCountSubtype {j t : ℕ} (m : Fin j → ℕ) (hm : ∑ r : Fin j, m r = t) :
    Fintype.card (WordCount (Fin t) (Fin j) m) = Nat.multinomial Finset.univ m := by
  induction t generalizing m with
  | zero =>
    have hm0 (r : Fin j) : m r = 0 := Finset.sum_eq_zero_iff.mp hm r (Finset.mem_univ r)
    have hspec := Nat.multinomial_spec Finset.univ m
    rw [hm, Finset.prod_eq_one (fun r _ ↦ by simp [hm0 r]), one_mul, Nat.factorial_zero] at hspec
    exact (Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, fun r ↦ by simp [hm0 r]⟩,
      fun f ↦ Subtype.ext (funext fun k ↦ Fin.elim0 k)⟩).trans hspec.symm
  | succ t' ih =>
    let m' (r s : Fin j) : ℕ := if s = r then m r - 1 else m s
    have hsum' (r : {r : Fin j // 0 < m r}) : ∑ s : Fin j, m' r.1 s = t' := by
      have h1 : ∑ s : Fin j, m' r.1 s + 1 = ∑ s : Fin j, m s := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r.1),
          ← Finset.add_sum_erase _ m (Finset.mem_univ r.1)]
        have hc : ∑ s ∈ Finset.univ.erase r.1, m' r.1 s = ∑ s ∈ Finset.univ.erase r.1, m s :=
          Finset.sum_congr rfl fun s hs ↦ by simp [m', (Finset.mem_erase.mp hs).1]
        have := r.2; simp [m', hc]; omega
      omega
    have hprod_eq (r : {r : Fin j // 0 < m r}) :
        ∏ s : Fin j, Nat.factorial (m s) = m r.1 * ∏ s : Fin j, Nat.factorial (m' r.1 s) := by
      rw [← Finset.mul_prod_erase _ (fun s ↦ Nat.factorial (m s)) (Finset.mem_univ r.1),
        ← Finset.mul_prod_erase _ (fun s ↦ Nat.factorial (m' r.1 s)) (Finset.mem_univ r.1)]
      have hc : ∏ s ∈ Finset.univ.erase r.1, Nat.factorial (m s) =
          ∏ s ∈ Finset.univ.erase r.1, Nat.factorial (m' r.1 s) :=
        Finset.prod_congr rfl fun s hs ↦ by simp [m', (Finset.mem_erase.mp hs).1]
      rw [hc, ← mul_assoc]; congr 1; simp only [m', ite_true, ← Nat.mul_factorial_pred r.2.ne']
    have h_ih (r : {r : Fin j // 0 < m r}) :
        Fintype.card (WordCount (Fin t') (Fin j) (fun s ↦ if s = r.1 then m r.1 - 1 else m s)) =
          Nat.multinomial Finset.univ (m' r.1) := ih (m' r.1) (hsum' r)
    have hsum_pos : ∑ r : {r : Fin j // 0 < m r}, m r.1 = ∑ r : Fin j, m r := by
      have h0 : ∑ r : {r : Fin j // ¬ 0 < m r}, m r.1 = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by have := r.2; omega
      have := Fintype.sum_subtype_add_sum_subtype (fun r : Fin j ↦ 0 < m r) m; omega
    have hmul : (∏ s : Fin j, Nat.factorial (m s)) *
          Fintype.card (WordCount (Fin (t' + 1)) (Fin j) m) =
        (∏ s : Fin j, Nat.factorial (m s)) * Nat.multinomial Finset.univ m := by
      rw [Fintype.card_congr (wordCountSubtypeEquiv j t' m), Fintype.card_sigma]
      simp_rw [h_ih, Finset.mul_sum]
      have hterm (r : {r : Fin j // 0 < m r}) :
          (∏ s : Fin j, Nat.factorial (m s)) * Nat.multinomial Finset.univ (m' r.1) =
            m r.1 * Nat.factorial t' := by
        have hs := Nat.multinomial_spec Finset.univ (m' r.1); rw [hsum' r] at hs
        rw [hprod_eq r, mul_assoc, hs]
      simp_rw [hterm]; rw [← Finset.sum_mul, hsum_pos, hm, ← Nat.factorial_succ, ← hm,
        ← Nat.multinomial_spec Finset.univ m]
    exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _) hmul

/-- **James–Kerber rim-$j$ hook tableau counting formula**: for $1 \le j$, if `μ` has trivial
$j$-core `⊥` and `μ.card = t * j`, then
`rimHookTableauCount j t μ = Nat.multinomial Finset.univ m * ∏ r, TauCeti.standardCount (q r)`
where `q := (pCoreQuotientEquiv j hj μ).2` and `m r := (q r).card`. -/
theorem card_rimHookChains {j t : ℕ} (hj : 1 ≤ j) {μ : YoungDiagram}
    (hcore : (pCoreQuotientEquiv j hj μ).1.1 = ⊥) (hcard : μ.card = t * j) :
    rimHookTableauCount j t μ =
      Nat.multinomial Finset.univ (fun r : Fin j ↦ ((pCoreQuotientEquiv j hj μ).2 r).card) *
        ∏ r : Fin j, TauCeti.standardCount ((pCoreQuotientEquiv j hj μ).2 r) := by
  have hW := card_wordCountSubtype (fun r : Fin j ↦ ((pCoreQuotientEquiv j hj μ).2 r).card)
    (sum_card_pQuotient_eq_of_pCore_eq_bot hj hcore hcard)
  rw [rimHookTableauCount_def, Fintype.card_congr (rimHookChainsEquiv j t hj μ hcore hcard),
    Fintype.card_prod, Fintype.card_pi, hW]
  simp_rw [TauCeti.standardCount_def]

/-- Complete conditional formula for `rimHookTableauCount` when $1 \le j$. -/
theorem rimHookTableauCount_eq_ite {j t : ℕ} (hj : 1 ≤ j) (μ : YoungDiagram)
    [Decidable ((pCoreQuotientEquiv j hj μ).1.1 = ⊥)] :
    rimHookTableauCount j t μ = if (pCoreQuotientEquiv j hj μ).1.1 = ⊥ ∧ μ.card = t * j then
        Nat.multinomial Finset.univ (fun r : Fin j ↦ ((pCoreQuotientEquiv j hj μ).2 r).card) *
          ∏ r : Fin j, TauCeti.standardCount ((pCoreQuotientEquiv j hj μ).2 r)
      else 0 := by
  split_ifs with h
  · exact card_rimHookChains hj h.1 h.2
  · rcases not_and_or.mp h with h1 | h2
    · exact rimHookTableauCount_eq_zero_of_pCore_ne_bot hj h1
    · exact rimHookTableauCount_eq_zero_of_card_ne h2

/-- At step size `j = 1`, `rimHookTableauCount 1 μ.card μ = TauCeti.standardCount μ`. -/
theorem rimHookTableauCount_one (μ : YoungDiagram) :
    rimHookTableauCount 1 μ.card μ = TauCeti.standardCount μ := by
  have hp : pCoreQuotientEquiv 1 le_rfl μ = (⟨⊥, isCore_bot 1⟩, fun _ ↦ μ) := by
    rw [pCoreQuotientEquiv_eq_iff]
    exact ⟨fun _ ↦ 0, fun r ↦ by ext q; simp [mem_abacusRunner_iff, Fin.eq_zero r],
      fun r ↦ by ext q; simp [mem_abacusRunner_iff, Fin.eq_zero r]⟩
  rw [card_rimHookChains le_rfl (by rw [hp]) (mul_one _).symm, hp, Finset.univ_unique,
    Nat.multinomial_singleton, one_mul, Finset.prod_singleton]

/-! ### 4. Abacus Compression Permutation and Rim-Hook Sign Invariance -/

/-- Increasing sequence of $N$-padded $\beta$-numbers `β_inc(k) = μ.betaNumber N (Fin.rev k)`. -/
@[expose]
def abacusIncBeta (μ : YoungDiagram) (N : ℕ) (k : Fin N) : ℕ := μ.betaNumber N (Fin.rev k)

/-- Definitional evaluation formula for `YoungDiagram.abacusIncBeta`. -/
@[simp, grind =]
theorem abacusIncBeta_apply (μ : YoungDiagram) (N : ℕ) (k : Fin N) :
    μ.abacusIncBeta N k = μ.betaNumber N (Fin.rev k) := rfl

/-- `YoungDiagram.abacusIncBeta` is strictly increasing on `Fin N`. -/
theorem strictMono_abacusIncBeta (μ : YoungDiagram) (N : ℕ) : StrictMono (μ.abacusIncBeta N) :=
  fun _ _ h ↦ μ.betaNumber_lt_betaNumber (Fin.rev_lt_rev.mpr h) (Fin.is_lt _)

/-- The **abacus compressed position** of bead `k : Fin N` in the $j$-abacus of `μ`. -/
@[expose]
def abacusCompressedPos (μ : YoungDiagram) (j N : ℕ) (k : Fin N) : ℕ :=
  j * (Finset.univ.filter fun m : Fin N ↦
      m < k ∧ μ.abacusIncBeta N m % j = μ.abacusIncBeta N k % j).card +
    μ.abacusIncBeta N k % j

/-- Definitional formula for `YoungDiagram.abacusCompressedPos`. -/
theorem abacusCompressedPos_def (μ : YoungDiagram) (j N : ℕ) (k : Fin N) :
    μ.abacusCompressedPos j N k = j * (Finset.univ.filter fun m : Fin N ↦
          m < k ∧ μ.abacusIncBeta N m % j = μ.abacusIncBeta N k % j).card +
        μ.abacusIncBeta N k % j := rfl

private lemma abacusCompressedPos_lt_of_mod_eq {μ : YoungDiagram} {j N : ℕ} (hj : 1 ≤ j)
    {k₁ k₂ : Fin N} (hlt : k₁ < k₂) (hmod : μ.abacusIncBeta N k₁ % j = μ.abacusIncBeta N k₂ % j) :
    μ.abacusCompressedPos j N k₁ < μ.abacusCompressedPos j N k₂ := by
  let f (k : Fin N) := Finset.univ.filter fun m : Fin N ↦
    m < k ∧ μ.abacusIncBeta N m % j = μ.abacusIncBeta N k % j
  have hsub : f k₁ ⊆ f k₂ := fun m hm ↦ by
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact ⟨hm.1.trans hlt, hm.2.trans hmod⟩
  have hlt_card : (f k₁).card < (f k₂).card := Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset hsub).mpr ⟨k₁, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hlt, hmod⟩, fun h ↦ lt_irrefl k₁ (Finset.mem_filter.mp h).2.1⟩)
  change j * (f k₁).card + μ.abacusIncBeta N k₁ % j < j * (f k₂).card + μ.abacusIncBeta N k₂ % j
  rw [hmod]; nlinarith

/-- For $1 \le j$, `YoungDiagram.abacusCompressedPos` is injective on `Fin N`. -/
theorem injective_abacusCompressedPos (μ : YoungDiagram) {j : ℕ} (hj : 1 ≤ j) (N : ℕ) :
    Function.Injective (μ.abacusCompressedPos j N) := fun k₁ k₂ h ↦ by
  have hmod : μ.abacusIncBeta N k₁ % j = μ.abacusIncBeta N k₂ % j := by
    have h1 := congrArg (· % j) h; simp only [abacusCompressedPos_def] at h1
    rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hj),
      Nat.mod_eq_of_lt (Nat.mod_lt _ hj)] at h1
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd h (abacusCompressedPos_lt_of_mod_eq hj hlt hmod).ne
  · rfl
  · exact absurd h.symm (abacusCompressedPos_lt_of_mod_eq hj hgt hmod.symm).ne

/-- The **abacus compression permutation** `σ ∈ Equiv.Perm (Fin N)` sorting
`μ.abacusCompressedPos j N` into strictly increasing order (`1` when `j = 0`). -/
@[expose]
noncomputable def abacusCompressionPerm (μ : YoungDiagram) (j N : ℕ) : Equiv.Perm (Fin N) :=
  if hj : 1 ≤ j then
    let S := Finset.univ.image (μ.abacusCompressedPos j N)
    let hS : S.card = N := by
      rw [Finset.card_image_of_injective _ (μ.injective_abacusCompressedPos hj N),
        Finset.card_fin]
    let f : Fin N ≃ S := Equiv.ofBijective
      (fun k ↦ ⟨μ.abacusCompressedPos j N k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
      ⟨fun _ _ h ↦ μ.injective_abacusCompressedPos hj N (congrArg Subtype.val h),
        fun ⟨_, hy⟩ ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨k, rfl⟩⟩
    (S.orderIsoOfFin hS).toEquiv.trans f.symm
  else 1

/-- For $1 \le j$, `abacusCompressedPos μ j N ∘ abacusCompressionPerm μ j N` is strictly
increasing. -/
theorem strictMono_abacusCompressedPos_comp_abacusCompressionPerm (μ : YoungDiagram) {j : ℕ}
    (hj : 1 ≤ j) (N : ℕ) :
    StrictMono (μ.abacusCompressedPos j N ∘ μ.abacusCompressionPerm j N) := by
  intro p q hpq; simp only [Function.comp_apply]; rw [abacusCompressionPerm]; split_ifs
  set S := Finset.univ.image (μ.abacusCompressedPos j N)
  have hS : S.card = N := by
    rw [Finset.card_image_of_injective _ (μ.injective_abacusCompressedPos hj N), Finset.card_fin]
  let f : Fin N ≃ S := Equiv.ofBijective
    (fun k ↦ ⟨μ.abacusCompressedPos j N k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
    ⟨fun _ _ h ↦ μ.injective_abacusCompressedPos hj N (congrArg Subtype.val h),
      fun ⟨_, hy⟩ ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨k, rfl⟩⟩
  have hf (s : S) : μ.abacusCompressedPos j N (f.symm s) = s.1 :=
    congrArg Subtype.val (f.apply_symm_apply s)
  change μ.abacusCompressedPos j N (f.symm ((S.orderIsoOfFin hS) p)) <
      μ.abacusCompressedPos j N (f.symm ((S.orderIsoOfFin hS) q))
  rw [hf, hf]; exact (S.orderIsoOfFin hS).strictMono hpq

/-- Uniqueness characterization of `YoungDiagram.abacusCompressionPerm`. -/
theorem abacusCompressionPerm_eq_iff {μ : YoungDiagram} {j N : ℕ} (hj : 1 ≤ j)
    (σ : Equiv.Perm (Fin N)) :
    μ.abacusCompressionPerm j N = σ ↔ StrictMono (μ.abacusCompressedPos j N ∘ σ) := by
  refine ⟨fun h ↦ h ▸ μ.strictMono_abacusCompressedPos_comp_abacusCompressionPerm hj N,
    fun hmono ↦ ?_⟩
  have hS : (Finset.univ.image (μ.abacusCompressedPos j N)).card = N := by
    rw [Finset.card_image_of_injective _ (μ.injective_abacusCompressedPos hj N), Finset.card_fin]
  have h1 := Finset.orderEmbOfFin_unique hS
    (fun p ↦ Finset.mem_image_of_mem _ (Finset.mem_univ (μ.abacusCompressionPerm j N p)))
    (μ.strictMono_abacusCompressedPos_comp_abacusCompressionPerm hj N)
  have h2 := Finset.orderEmbOfFin_unique hS
    (fun p ↦ Finset.mem_image_of_mem _ (Finset.mem_univ (σ p))) hmono
  exact Equiv.ext fun p ↦ μ.injective_abacusCompressedPos hj N (congrFun (h1.trans h2.symm) p)

/-- On the empty diagram `⊥`, the abacus compression permutation is the identity. -/
@[simp]
theorem abacusCompressionPerm_bot (j N : ℕ) :
    (⊥ : YoungDiagram).abacusCompressionPerm j N = 1 := by
  by_cases hj : 1 ≤ j
  · rw [abacusCompressionPerm_eq_iff hj]
    have hinc (m : Fin N) : (⊥ : YoungDiagram).abacusIncBeta N m = m.1 := by
      simp [abacusIncBeta_apply, betaNumber_def]; omega
    have hpos (k : Fin N) : (⊥ : YoungDiagram).abacusCompressedPos j N k = k.1 := by
      have hcard : (Finset.univ.filter fun m : Fin N ↦ m < k ∧
            (⊥ : YoungDiagram).abacusIncBeta N m % j =
              (⊥ : YoungDiagram).abacusIncBeta N k % j).card = k.1 / j := by
        rw [← Finset.card_range (k.1 / j)]
        refine Finset.card_bij (fun (m : Fin N) _ ↦ m.1 / j) (fun m hm ↦ ?_)
          (fun m₁ hm₁ m₂ hm₂ h ↦ ?_) (fun q hq ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinc, Finset.mem_range] at hm ⊢
          have := Nat.div_add_mod m.1 j; have := Nat.div_add_mod k.1 j; have : m.1 < k.1 := hm.1
          nlinarith
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinc] at hm₁ hm₂
          exact Fin.ext
            (by rw [← Nat.div_add_mod m₁.1 j, ← Nat.div_add_mod m₂.1 j, h, hm₁.2, hm₂.2])
        · simp only [Finset.mem_range] at hq; have := Nat.div_add_mod k.1 j
          refine ⟨⟨j * q + k.1 % j, by nlinarith [k.isLt]⟩, ?_, by
            rw [Nat.mul_add_div hj, Nat.div_eq_of_lt (Nat.mod_lt _ hj), add_zero]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinc]
          exact ⟨Fin.lt_def.mpr (by nlinarith), by rw [Nat.mul_add_mod, Nat.mod_mod]⟩
      rw [abacusCompressedPos_def, hcard, hinc, Nat.div_add_mod]
    intro p q hpq; simpa [hpos] using Fin.lt_def.mp hpq
  · simp [abacusCompressionPerm, hj]

/-- The **abacus compression sign** $\epsilon(\mu, j) \in \{\pm 1\}$. -/
@[expose]
noncomputable def abacusCompressionSign (μ : YoungDiagram) (j : ℕ) : ℤˣ :=
  Equiv.Perm.sign (μ.abacusCompressionPerm j (μ.colLen 0))

/-- Definitional formula for `YoungDiagram.abacusCompressionSign`. -/
theorem abacusCompressionSign_def (μ : YoungDiagram) (j : ℕ) :
    μ.abacusCompressionSign j = Equiv.Perm.sign (μ.abacusCompressionPerm j (μ.colLen 0)) := rfl

/-- The abacus compression sign of the empty diagram `⊥` is `1`. -/
@[simp]
theorem abacusCompressionSign_bot (j : ℕ) : (⊥ : YoungDiagram).abacusCompressionSign j = 1 := by
  simp [abacusCompressionSign_def]

private lemma abacusCompressedPos_succ_succ {μ : YoungDiagram} {j N : ℕ} (hj : 1 ≤ j)
    (hN : μ.colLen 0 ≤ N) (u : Fin N) :
    μ.abacusCompressedPos j (N + 1) u.succ = μ.abacusCompressedPos j N u + 1 := by
  have hinc0 : μ.abacusIncBeta (N + 1) 0 = 0 := by
    simp [abacusIncBeta_apply, betaNumber_def, rowLen_eq_zero_of_colLen_le hN]
  have hinc_succ (v : Fin N) : μ.abacusIncBeta (N + 1) v.succ = μ.abacusIncBeta N v + 1 := by
    simp only [abacusIncBeta_apply, betaNumber_def, Fin.rev_succ, Fin.val_castSucc]; omega
  have hmod_succ (a b : ℕ) : (a + 1) % j = (b + 1) % j ↔ a % j = b % j := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [Nat.add_mod, h, ← Nat.add_mod]⟩
    have hstep (x : ℕ) : (x + 1 + (j - 1)) % j = x % j := by
      rw [Nat.add_assoc, show 1 + (j - 1) = j by omega, Nat.add_mod_right]
    rw [← hstep a, ← hstep b, Nat.add_mod (a + 1), Nat.add_mod (b + 1), h]
  let S_N := Finset.univ.filter fun v : Fin N ↦
    v < u ∧ μ.abacusIncBeta N v % j = μ.abacusIncBeta N u % j
  let S_succ := Finset.univ.filter fun m : Fin (N + 1) ↦
    m < u.succ ∧ μ.abacusIncBeta (N + 1) m % j = μ.abacusIncBeta (N + 1) u.succ % j
  have himg : S_N.image Fin.succ = S_succ.erase 0 := by
    ext m; refine Fin.cases (by simp [S_N, S_succ]) (fun v ↦ ?_) m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Fin.succ_ne_zero, ne_eq, not_false_eq_true, S_N, S_succ]
    exact ⟨fun ⟨w, ⟨hwu, hm⟩, hw⟩ ↦ Fin.succ_injective _ hw ▸
      ⟨Fin.succ_lt_succ_iff.mpr hwu, by rw [hinc_succ, hinc_succ]; exact (hmod_succ _ _).mpr hm⟩,
      fun ⟨hvu, hm⟩ ↦ ⟨v, ⟨Fin.succ_lt_succ_iff.mp hvu,
        by rwa [hinc_succ, hinc_succ, hmod_succ] at hm⟩, rfl⟩⟩
  have hcard_img : S_N.card = (S_succ.erase 0).card := by
    rw [← himg, Finset.card_image_of_injective _ fun _ _ h ↦ Fin.succ_injective _ h]
  have h0iff : (0 : Fin (N + 1)) ∈ S_succ ↔ (μ.abacusIncBeta N u + 1) % j = 0 := by
    simp only [S_succ, Finset.mem_filter, Finset.mem_univ, true_and, hinc0, hinc_succ,
      Fin.succ_pos, Nat.zero_mod, eq_comm]
  have hcard_eq :
      S_succ.card = S_N.card + if (μ.abacusIncBeta N u + 1) % j = 0 then 1 else 0 := by
    split_ifs with hw
    · rw [hcard_img, Finset.card_erase_add_one (h0iff.mpr hw)]
    · rw [hcard_img, Finset.erase_eq_of_notMem (mt h0iff.mp hw), add_zero]
  have hlt_mod := Nat.mod_lt (μ.abacusIncBeta N u) hj
  have hstep_arith : (if (μ.abacusIncBeta N u + 1) % j = 0 then 1 else 0) * j +
      (μ.abacusIncBeta N u + 1) % j = μ.abacusIncBeta N u % j + 1 := by
    split_ifs with hw
    · have : (μ.abacusIncBeta N u % j + 1) % j = 0 := by
        rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      by_contra! hne; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    · have : μ.abacusIncBeta N u % j + 1 ≠ j := fun h ↦
        hw (by rw [← Nat.mod_add_mod, h, Nat.mod_self])
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]; ring
  change j * S_succ.card + μ.abacusIncBeta (N + 1) u.succ % j =
    j * S_N.card + μ.abacusIncBeta N u % j + 1
  rw [hinc_succ, hcard_eq, Nat.mul_add]; linarith

/-- **Padding stabilization of the abacus compression sign**: increasing `N` to `N + 1` (for
`μ.colLen 0 ≤ N`) preserves `Equiv.Perm.sign`. -/
theorem abacusCompressionSign_add_one {μ : YoungDiagram} {j N : ℕ} (hj : 1 ≤ j)
    (hN : μ.colLen 0 ≤ N) :
    Equiv.Perm.sign (μ.abacusCompressionPerm j (N + 1)) =
      Equiv.Perm.sign (μ.abacusCompressionPerm j N) := by
  let τ : Equiv.Perm (Fin (N + 1)) :=
    (μ.abacusCompressionPerm j N).viaFintypeEmbedding (Fin.succEmb N)
  have hτ0 : τ 0 = 0 :=
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (fun ⟨u, hu⟩ ↦ Fin.succ_ne_zero u hu)
  have hτ_succ (u : Fin N) : τ u.succ = (μ.abacusCompressionPerm j N u).succ :=
    Equiv.Perm.viaFintypeEmbedding_apply_image _ _ u
  have hpos0 : μ.abacusCompressedPos j (N + 1) 0 = 0 := by
    simp [abacusCompressedPos_def, abacusIncBeta_apply, betaNumber_def,
      rowLen_eq_zero_of_colLen_le hN]
  have hcomp (k : Fin (N + 1)) : (μ.abacusCompressedPos j (N + 1) ∘ τ) k =
      Fin.cases 0 (fun u ↦ (μ.abacusCompressedPos j N ∘ μ.abacusCompressionPerm j N) u + 1) k :=
    Fin.cases (by simp [hτ0, hpos0])
      (fun u ↦ by simp [hτ_succ, abacusCompressedPos_succ_succ hj hN]) k
  have hmono : StrictMono (μ.abacusCompressedPos j (N + 1) ∘ τ) := fun p q hpq ↦ by
    rw [hcomp p, hcomp q]
    refine Fin.cases (Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun _ _ ↦ by simp) q)
      (fun u ↦ Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _)) (fun v h ↦ by
        simp only [Fin.cases_succ]
        exact Nat.succ_lt_succ (μ.strictMono_abacusCompressedPos_comp_abacusCompressionPerm hj N
          (Fin.succ_lt_succ_iff.mp h))) q) p hpq
  rw [(μ.abacusCompressionPerm_eq_iff hj τ).mpr hmono]
  exact Equiv.Perm.viaFintypeEmbedding_sign _ _

/-- For every `N ≥ μ.colLen 0` ($1 \le j$), the sign of `μ.abacusCompressionPerm j N` equals
`μ.abacusCompressionSign j`. -/
theorem sign_abacusCompressionPerm_eq_abacusCompressionSign {μ : YoungDiagram} {j N : ℕ}
    (hj : 1 ≤ j) (hN : μ.colLen 0 ≤ N) :
    Equiv.Perm.sign (μ.abacusCompressionPerm j N) = μ.abacusCompressionSign j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN; clear hN
  induction d with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, abacusCompressionSign_add_one hj (Nat.le_add_right _ _), ih]

private def revPerm (N : ℕ) : Equiv.Perm (Fin N) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

private lemma lt_iff_add_lt_of_mod_eq {j y₀ z : ℕ} (hmod : y₀ % j = z % j)
    (hne0 : z ≠ y₀) (hnej : z ≠ y₀ + j) : y₀ < z ↔ y₀ + j < z := by
  refine ⟨fun hlt ↦ ?_, fun h ↦ by omega⟩
  have := Nat.div_add_mod y₀ j; have := Nat.div_add_mod z j
  have hdiv : y₀ / j < z / j := by
    by_contra! hle; exact hne0 (le_antisymm (by nlinarith) hlt.le)
  have : y₀ + j ≤ z := by nlinarith
  omega

/-- **Single-hook abacus sign law**: removing a rim-$j$ hook (`μ.IsRimHook ν` with
`μ.card = ν.card + j`) multiplies the sign of the abacus compression permutation by
`(-1) ^ (μ.rimHookHeight ν)`. -/
theorem sign_abacusCompressionPerm_eq_neg_one_pow_rimHookHeight {j N : ℕ} (hj : 1 ≤ j)
    {μ ν : YoungDiagram} (hrim : μ.IsRimHook ν) (hcard : μ.card = ν.card + j)
    (hN : μ.colLen 0 ≤ N) :
    (Equiv.Perm.sign (μ.abacusCompressionPerm j N) : ℤ) = (-1 : ℤ) ^ (μ.rimHookHeight ν) *
        (Equiv.Perm.sign (ν.abacusCompressionPerm j N) : ℤ) := by
  obtain ⟨a, b, hle, hab⟩ := hrim.exists_rimHookRows_eq_Icc
  have hbN : b < N := (hrim.lt_colLen_of_rimHookRows_eq_Icc hab).trans_le hN
  have haN : a < N := hle.trans_lt hbN
  let π : Equiv.Perm (Fin N) := revPerm N * Fin.cycleIcc (⟨a, haN⟩ : Fin N) ⟨b, hbN⟩ * revPerm N
  have hπ_sign : Equiv.Perm.sign π = (-1 : ℤˣ) ^ (μ.rimHookHeight ν) := by
    have hrev : revPerm N * revPerm N = 1 := by ext x; simp [revPerm]
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, mul_right_comm, ← Equiv.Perm.sign_mul, hrev,
      Equiv.Perm.sign_one, one_mul, Fin.sign_cycleIcc_of_le (Fin.mk_le_mk.mpr hle),
      rimHookHeight_eq_sub hab]
  let b' : Fin N := Fin.rev ⟨b, hbN⟩
  have hinc_π (k : Fin N) : μ.abacusIncBeta N (π k) =
      if k = b' then ν.abacusIncBeta N b' + j else ν.abacusIncBeta N k := by
    have hrev_π : Fin.rev (π k) = Fin.cycleIcc (⟨a, haN⟩ : Fin N) ⟨b, hbN⟩ (Fin.rev k) := by
      simp [π, revPerm]
    have hu := congrFun (hrim.update_betaNumber_eq_comp_cycleIcc hab hbN) (Fin.rev k)
    rw [hcard, Nat.add_sub_cancel_left, Function.comp_apply] at hu
    change μ.betaNumber N (Fin.rev (π k)) = _ at *; rw [abacusIncBeta_apply, hrev_π, ← hu]
    by_cases hk : k = b'
    · subst hk; simp [b']
    · have hne : Fin.rev k ≠ ⟨b, hbN⟩ := fun h ↦ hk (by rw [← Fin.rev_rev k, h])
      simp [hk, Function.update_of_ne hne, abacusIncBeta_apply]
  have hπ_mod (k : Fin N) : μ.abacusIncBeta N (π k) % j = ν.abacusIncBeta N k % j := by
    rw [hinc_π k]; split_ifs with hk <;> [simp [hk]; rfl]
  have hfree (m : Fin N) : ν.abacusIncBeta N m ≠ ν.abacusIncBeta N b' + j :=
    fun h ↦ hrim.betaNumber_ne_betaNumber_add hab (Fin.rev m).isLt hbN
      (by simpa [abacusIncBeta_apply, b', hcard] using h)
  have hπ_lt (m k : Fin N) (hmod : ν.abacusIncBeta N m % j = ν.abacusIncBeta N k % j) :
      π m < π k ↔ m < k := by
    rw [← (μ.strictMono_abacusIncBeta N).lt_iff_lt, ← (ν.strictMono_abacusIncBeta N).lt_iff_lt,
      hinc_π m, hinc_π k]
    by_cases hmb : m = b' <;> by_cases hkb : k = b'
    · subst hmb hkb; simp
    · simp only [ite_eq_left_iff.mpr fun h ↦ (h hmb).elim,
        ite_eq_right_iff.mpr fun h ↦ (hkb h).elim]; rw [hmb] at hmod ⊢
      exact (lt_iff_add_lt_of_mod_eq hmod ((ν.strictMono_abacusIncBeta N).injective.ne hkb)
        (hfree k)).symm
    · simp only [ite_eq_right_iff.mpr fun h ↦ (hmb h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hkb).elim]; rw [hkb] at hmod ⊢
      have hne := (ν.strictMono_abacusIncBeta N).injective.ne hmb
      have hiff := lt_iff_add_lt_of_mod_eq hmod.symm hne (hfree m)
      exact ⟨fun h ↦ by
        by_contra! hle; exact absurd (hiff.mp (lt_of_le_of_ne hle hne.symm)) (by omega),
        fun h ↦ by omega⟩
    · simp [hmb, hkb]
  have hpos_eq (k : Fin N) : μ.abacusCompressedPos j N (π k) = ν.abacusCompressedPos j N k := by
    have hcard_eq : (Finset.univ.filter fun m' : Fin N ↦
          m' < π k ∧ μ.abacusIncBeta N m' % j = μ.abacusIncBeta N (π k) % j).card =
        (Finset.univ.filter fun m : Fin N ↦
          m < k ∧ ν.abacusIncBeta N m % j = ν.abacusIncBeta N k % j).card := by
      refine (Finset.card_bij (fun m _ ↦ π m) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ π.injective h)
          (fun m' hm' ↦ ?_)).symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact ⟨(hπ_lt m k hm.2).mpr hm.1, by rw [hπ_mod m, hπ_mod k, hm.2]⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm'
        have hmod : ν.abacusIncBeta N (π.symm m') % j = ν.abacusIncBeta N k % j := by
          rw [← hπ_mod (π.symm m'), π.apply_symm_apply, hm'.2, hπ_mod k]
        exact ⟨π.symm m', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hπ_lt (π.symm m') k hmod).mp (by simpa [π.apply_symm_apply] using hm'.1), hmod⟩,
          π.apply_symm_apply m'⟩
    rw [abacusCompressedPos_def, abacusCompressedPos_def, hcard_eq, hπ_mod k]
  have hperm_eq : μ.abacusCompressionPerm j N = π * ν.abacusCompressionPerm j N := by
    rw [abacusCompressionPerm_eq_iff hj]
    have hcomp : μ.abacusCompressedPos j N ∘ (π * ν.abacusCompressionPerm j N) =
        ν.abacusCompressedPos j N ∘ ν.abacusCompressionPerm j N := funext fun p ↦
      hpos_eq (ν.abacusCompressionPerm j N p)
    rw [hcomp]; exact ν.strictMono_abacusCompressedPos_comp_abacusCompressionPerm hj N
  rw [hperm_eq, Equiv.Perm.sign_mul, hπ_sign]; simp

/-- Single-hook abacus sign law in terms of `abacusCompressionSign`. -/
theorem abacusCompressionSign_eq_neg_one_pow_mul {j : ℕ} (hj : 1 ≤ j) {μ ν : YoungDiagram}
    (hrim : μ.IsRimHook ν) (hcard : μ.card = ν.card + j) :
    (μ.abacusCompressionSign j : ℤ) =
      (-1 : ℤ) ^ (μ.rimHookHeight ν) * (ν.abacusCompressionSign j : ℤ) := by
  rw [← sign_abacusCompressionPerm_eq_abacusCompressionSign hj le_rfl,
    ← sign_abacusCompressionPerm_eq_abacusCompressionSign hj (colLen_le_of_le hrim.le 0)]
  exact sign_abacusCompressionPerm_eq_neg_one_pow_rimHookHeight hj hrim hcard le_rfl

/-- **Global rim-hook tableau sign invariance**: for every rim-$j$ hook chain `c` from `⊥` to
`μ` ($1 \le j$), the product of $(-1)^{\mathrm{ht}}$ over all steps equals
`(μ.abacusCompressionSign j : ℤ)`. -/
theorem rimHookTableau_sign_invariant {j t : ℕ} (hj : 1 ≤ j) {μ : YoungDiagram}
    {c : Fin (t + 1) → YoungDiagram} (hc : IsRimHookChain j t μ c) :
    ∏ k : Fin t, (-1 : ℤ) ^ ((c k.succ).rimHookHeight (c k.castSucc)) =
      (μ.abacusCompressionSign j : ℤ) := by
  induction t generalizing μ with
  | zero => have hμ : μ = ⊥ := hc.last.symm.trans hc.zero; simp [hμ]
  | succ t' ih =>
    let ν := c (Fin.last t').castSucc
    have hc' : IsRimHookChain j t' ν (Fin.init c) := ⟨hc.zero, rfl, fun k ↦ hc.2.2 k.castSucc⟩
    rw [Fin.prod_univ_castSucc, show (∏ i : Fin t',
        (-1 : ℤ) ^ ((c i.castSucc.succ).rimHookHeight (c i.castSucc.castSucc))) =
      ∏ i : Fin t', (-1 : ℤ) ^ ((Fin.init c i.succ).rimHookHeight (Fin.init c i.castSucc))
      from Finset.prod_congr rfl fun _ _ ↦ rfl, ih hc', mul_comm]
    simpa [ν, hc.last, Fin.succ_last] using (abacusCompressionSign_eq_neg_one_pow_mul hj
      (hc.step_isRimHook (Fin.last t')) (hc.step_card (Fin.last t'))).symm

/-! ### 5. Concrete Verified Witnesses -/

private abbrev witnessPart27 : Nat.Partition 27 := ⟨↑[8, 6, 5, 4, 2, 2], by decide, by decide⟩

private abbrev witnessPart6 : Nat.Partition 6 := ⟨↑[4, 2], by decide, by decide⟩

private lemma witness_rowLens_eq (i : ℕ) :
    (ofPartition witnessPart27).rowLen i = ([8, 6, 5, 4, 2, 2] : List ℕ).getD i 0 := by
  rw [rowLen_ofPartition, Multiset.coe_sort, List.mergeSort_eq_self _ (by decide)]

private lemma witness_compressedPos_eq (k : Fin 9) :
    (ofPartition witnessPart27).abacusCompressedPos 3 9 k = ![0, 1, 2, 5, 3, 6, 8, 4, 7] k := by
  have hinc (m : Fin 9) : (ofPartition witnessPart27).abacusIncBeta 9 m =
      ![0, 1, 2, 5, 6, 9, 11, 13, 16] m := by
    rw [abacusIncBeta_apply, betaNumber_def, witness_rowLens_eq]; fin_cases m <;> decide
  rw [abacusCompressedPos_def]; simp_rw [hinc]; fin_cases k <;> decide

/-- Explicit $3$-abacus compression permutation on `(8, 6, 5, 4, 2, 2)` at `N = 9`. -/
theorem abacusCompressionPerm_witness :
    (ofPartition (⟨↑[8, 6, 5, 4, 2, 2], by decide, by decide⟩ :
      Nat.Partition 27)).abacusCompressionPerm 3 9 =
      ⟨fun i ↦ ![0, 1, 2, 4, 7, 3, 5, 8, 6] i, fun i ↦ ![0, 1, 2, 5, 3, 6, 8, 4, 7] i,
        by decide, by decide⟩ := by
  rw [abacusCompressionPerm_eq_iff (by decide)]
  intro p q hpq; simp only [Function.comp_apply, Equiv.coe_fn_mk, witness_compressedPos_eq]
  fin_cases p <;> fin_cases q <;> simp_all

/-- Negative sign witness: the $3$-abacus compression sign of `(8, 6, 5, 4, 2, 2)` equals `-1`. -/
theorem abacusCompressionSign_witness :
    (ofPartition (⟨↑[8, 6, 5, 4, 2, 2], by decide, by decide⟩ :
      Nat.Partition 27)).abacusCompressionSign 3 = -1 := by
  have hcol : (ofPartition witnessPart27).colLen 0 ≤ 9 := by
    rw [colLen_zero_ofPartition]; decide
  rw [← sign_abacusCompressionPerm_eq_abacusCompressionSign (by decide) hcol,
    abacusCompressionPerm_witness]
  have hcyc : (⟨fun i ↦ ![0, 1, 2, 4, 7, 3, 5, 8, 6] i, fun i ↦ ![0, 1, 2, 5, 3, 6, 8, 4, 7] i,
      by decide, by decide⟩ : Equiv.Perm (Fin 9)) =
      Equiv.swap 3 5 * Equiv.swap 3 6 * Equiv.swap 3 8 * Equiv.swap 3 7 * Equiv.swap 3 4 := by
    ext i; fin_cases i <;> decide
  rw [hcyc]; simp [Equiv.Perm.sign_swap (by decide : (3 : Fin 9) ≠ 5),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 9) ≠ 6),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 9) ≠ 8),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 9) ≠ 7),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 9) ≠ 4)]

private lemma abacusRunner_eq_shiftedBetaSet_of_bounds {μ D : YoungDiagram} {j N M : ℕ}
    (hj : 1 ≤ j) (hN : μ.colLen 0 ≤ N) (hM : D.colLen 0 ≤ M) (r : Fin j) (ch : ℤ)
    (rowμ : Fin N → ℕ) (hrowμ : ∀ i : Fin N, μ.rowLen i.1 = rowμ i)
    (rowD : Fin M → ℕ) (hrowD : ∀ i : Fin M, D.rowLen i.1 = rowD i)
    (A B : ℤ) (hA : A ≤ -(N : ℤ)) (hAc : A ≤ ch - (M : ℤ))
    (hB : (μ.rowLen 0 : ℤ) < B) (hBc : (D.rowLen 0 : ℤ) + ch < B)
    (hfin : ∀ n : Fin (B - A).toNat,
      ((∃ i : Fin N, (rowμ i : ℤ) - (i.1 : ℤ) = (j : ℤ) * (A + (n.1 : ℤ)) + (r.1 : ℤ)) ∨
        (j : ℤ) * (A + (n.1 : ℤ)) + (r.1 : ℤ) ≤ -(N : ℤ)) ↔
      ((∃ i : Fin M, (rowD i : ℤ) - (i.1 : ℤ) + ch = A + (n.1 : ℤ)) ∨
        A + (n.1 : ℤ) ≤ ch - (M : ℤ))) :
    μ.abacusRunner j r.1 = D.shiftedBetaSet ch := by
  have hiff : ∀ {E : YoungDiagram} {K : ℕ}, E.colLen 0 ≤ K → ∀ (rowE : Fin K → ℕ),
      (∀ i : Fin K, E.rowLen i.1 = rowE i) → ∀ z : ℤ, (∃ i : ℕ, E.intBetaNumber i = z) ↔
        (∃ i : Fin K, (rowE i : ℤ) - (i.1 : ℤ) = z) ∨ z ≤ -(K : ℤ) :=
    fun {E} {K} hK rowE hrowE z ↦ ⟨fun ⟨i, hi⟩ ↦ by
      by_cases hiK : i < K
      · exact Or.inl ⟨⟨i, hiK⟩, by rw [← hrowE ⟨i, hiK⟩]; simpa [intBetaNumber_apply] using hi⟩
      · have := E.intBetaNumber_eq_neg_of_colLen_le (hK.trans (Nat.not_lt.mp hiK))
        exact Or.inr (by omega),
      by rintro (⟨i, hi⟩ | hle)
         · exact ⟨i.1, by rw [intBetaNumber_apply, hrowE i]; exact hi⟩
         · exact ⟨(-z).toNat, by rw [E.intBetaNumber_eq_neg_of_colLen_le (by omega)]; omega⟩⟩
  ext x; rw [mem_abacusRunner_iff, hiff hN rowμ hrowμ, mem_shiftedBetaSet_iff]
  have hxD : (∃ i : ℕ, D.intBetaNumber i + ch = x) ↔
      (∃ i : Fin M, (rowD i : ℤ) - (i.1 : ℤ) + ch = x) ∨ x ≤ ch - (M : ℤ) := by
    simp_rw [show ∀ i : ℕ, D.intBetaNumber i + ch = x ↔ D.intBetaNumber i = x - ch from
      fun _ ↦ eq_sub_iff_add_eq.symm]
    rw [hiff hM rowD hrowD]
    exact or_congr (exists_congr fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩)
      ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [hxD]; by_cases hxA : x < A
  · have : (r.1 : ℤ) < (j : ℤ) := Int.ofNat_lt.mpr r.2
    exact ⟨fun _ ↦ Or.inr (by omega), fun _ ↦ Or.inr (by nlinarith)⟩
  · by_cases hxB : B ≤ x
    · have : (1 : ℤ) ≤ j := by omega
      have : (0 : ℤ) ≤ r.1 := Int.natCast_nonneg _
      have hjx : (μ.rowLen 0 : ℤ) < (j : ℤ) * x + (r.1 : ℤ) := by nlinarith
      refine ⟨?_, ?_⟩ <;> rintro (⟨i, hi⟩ | hle)
      · have := μ.rowLen_anti 0 i.1 (Nat.zero_le _); rw [hrowμ i] at this; omega
      · omega
      · have := D.rowLen_anti 0 i.1 (Nat.zero_le _); rw [hrowD i] at this; omega
      · omega
    · let n : Fin (B - A).toNat := ⟨(x - A).toNat, by omega⟩
      simpa only [show A + (n.1 : ℤ) = x by dsimp [n]; omega] using hfin n

/-- Positive counting witness: the number of rim-$3$ hook tableaux of `(8, 6, 5, 4, 2, 2)` equals
`1260`. -/
theorem rimHookTableauCount_witness :
    rimHookTableauCount 3 9
      (ofPartition (⟨↑[8, 6, 5, 4, 2, 2], by decide, by decide⟩ : Nat.Partition 27)) = 1260 := by
  let μ := ofPartition witnessPart27
  let rect33 := ofRowLensFin ![3, 3] (by decide)
  let q₀ : Fin 3 → YoungDiagram := ![vertical 1, vertical 2, rect33]
  have hμ_col : μ.colLen 0 ≤ 6 := by rw [colLen_zero_ofPartition]; decide
  have hrect_col : rect33.colLen 0 ≤ 2 := colLen_zero_ofRowLensFin_le _ _
  have hrect_row (i : ℕ) : rect33.rowLen i = ([3, 3] : List ℕ).getD i 0 := by
    rcases i with _ | _ | i <;> [exact rowLen_ofRowLensFin _ _ 0; exact rowLen_ofRowLensFin _ _ 1;
      exact rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]
  have hw (i : Fin 6) : μ.rowLen i.1 = ![8, 6, 5, 4, 2, 2] i := by
    rw [witness_rowLens_eq]; fin_cases i <;> rfl
  have hcore_eq : pCoreQuotientEquiv 3 (by decide) μ = (⟨⊥, isCore_bot 3⟩, q₀) := by
    rw [pCoreQuotientEquiv_eq_iff]; refine ⟨![0, -1, -1], fun r ↦ ?_, fun r ↦ ?_⟩
    · fin_cases r <;> dsimp only [q₀]
      · exact abacusRunner_eq_shiftedBetaSet_of_bounds (by decide) hμ_col
          (by simp [colLen_vertical_zero]) 0 0 _ hw ![1] (fun i ↦ by fin_cases i; simp) (-6) 10
          (by decide) (by decide) (by rw [witness_rowLens_eq]; decide) (by simp) (by decide)
      · exact abacusRunner_eq_shiftedBetaSet_of_bounds (by decide) hμ_col
          (by simp [colLen_vertical_zero]) 1 (-1) _ hw ![1, 1]
          (fun i ↦ by fin_cases i <;> simp) (-6) 10 (by decide) (by decide)
          (by rw [witness_rowLens_eq]; decide) (by simp) (by decide)
      · exact abacusRunner_eq_shiftedBetaSet_of_bounds (by decide) hμ_col hrect_col 2 (-1) _ hw
          ![3, 3] (fun i ↦ by rw [hrect_row]; fin_cases i <;> rfl) (-6) 10 (by decide) (by decide)
          (by rw [witness_rowLens_eq]; decide) (by rw [hrect_row]; decide) (by decide)
    · rw [shiftedBetaSet_bot]; ext x; rw [mem_abacusRunner_iff]
      simp only [intBetaNumber_apply, rowLen_bot, Nat.cast_zero, zero_sub]
      refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases r <;> dsimp at * <;> omega,
        fun hx ↦ ⟨(-((3 : ℤ) * x + (r.1 : ℤ))).toNat, by fin_cases r <;> dsimp at * <;> omega⟩⟩
  rw [card_rimHookChains (by decide) (by rw [hcore_eq]) (by rw [card_ofPartition]), hcore_eq]
  have hrect_card : rect33.card = 6 := by
    rw [card_eq_sum_range_rowLen _ hrect_col, Finset.sum_range_succ, Finset.sum_range_one,
      hrect_row 0, hrect_row 1]; rfl
  have hm_eq : (fun r : Fin 3 ↦ (q₀ r).card) = ![1, 2, 6] := by
    ext r; fin_cases r <;> simp [q₀, hrect_card]
  have hsc1 : TauCeti.standardCount (vertical 1) = 1 :=
    TauCeti.standardCount_eq_one_iff.mpr (Or.inl (by simp [rowLen_vertical]))
  have hsc2 : TauCeti.standardCount (vertical 2) = 1 :=
    TauCeti.standardCount_eq_one_iff.mpr (Or.inl (by simp [rowLen_vertical]))
  have hsc3 : TauCeti.standardCount rect33 = 5 := by
    have hmul := TauCeti.standardCount_mul_prod_hookLength rect33
    have hcol_len (j : ℕ) (hj : j < 3) : rect33.colLen j = 2 := le_antisymm
      (not_lt.mp (mt mem_iff_lt_colLen.mpr (by rw [mem_iff_lt_rowLen, hrect_row]; simp)))
      (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by rw [hrect_row 1]; exact hj)))
    have hhl (i : ℕ) (hi : i < 2) (j : ℕ) (hj : j < 3) :
        rect33.hookLength (i, j) = (3 - j) + (2 - i) - 1 := by
      have hij : (i, j) ∈ rect33 :=
        mem_iff_lt_rowLen.mpr (by rw [hrect_row]; interval_cases i <;> exact hj)
      have := mem_iff_lt_colLen.mp hij
      simp only [hookLength_def, armLength_def, legLength_def, hrect_row, hcol_len j hj]
      interval_cases i <;> interval_cases j <;> decide
    have hprod : ∏ c ∈ rect33.cells, rect33.hookLength c = 144 := by
      rw [prod_cells_eq_prod_range rect33 hrect_col, Finset.prod_range_succ,
        Finset.prod_range_one, hrect_row 0, hrect_row 1]; simp [Finset.prod_range_succ, hhl]
    rw [hprod, hrect_card] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by decide) (hmul.trans (by decide))
  rw [hm_eq, Fin.prod_univ_three]; dsimp [q₀]; rw [hsc1, hsc2, hsc3]; decide

/-- The partition `(4, 2)` is a $3$-core of cardinality $6 = 2 \cdot 3$. -/
theorem isCore_three_four_two :
    (ofPartition (⟨↑[4, 2], by decide, by decide⟩ : Nat.Partition 6)).IsCore 3 := by
  let μ := ofPartition witnessPart6
  have hrow (i : ℕ) : μ.rowLen i = ([4, 2] : List ℕ).getD i 0 := by
    rw [rowLen_ofPartition, Multiset.coe_sort, List.mergeSort_eq_self _ (by decide)]
  have hcol0 : μ.colLen 0 = 2 := by rw [colLen_zero_ofPartition]; decide
  have hbeta : μ.betaSet = {5, 2} := by
    rw [betaSet_eq_image_betaNumber, hcol0]; ext h
    simp only [Finset.mem_image, Finset.mem_range, betaNumber_def, hrow, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ by interval_cases i <;> simp at heq ⊢ <;> omega, fun h ↦ by
        rcases h with rfl | rfl <;> [exact ⟨0, by decide, rfl⟩; exact ⟨1, by decide, rfl⟩]⟩
  exact (isCore_iff_betaSet (by decide)).mpr (by rw [hbeta]; decide)

/-- Negative vanishing witness: `(4, 2)` has cardinality $6 = 2 \cdot 3$, yet its $3$-core is
nonempty, so `rimHookTableauCount 3 2 (4, 2) = 0`. -/
theorem rimHookTableauCount_four_two_eq_zero :
    rimHookTableauCount 3 2
      (ofPartition (⟨↑[4, 2], by decide, by decide⟩ : Nat.Partition 6)) = 0 := by
  let μ := ofPartition witnessPart6
  have hcore_ne : (pCoreQuotientEquiv 3 (by decide) μ).1.1 ≠ ⊥ := by
    have hp : pCoreQuotientEquiv 3 (by decide) μ = (⟨μ, isCore_three_four_two⟩, fun _ ↦ ⊥) := by
      rw [pCoreQuotientEquiv_eq_iff]
      exact ⟨μ.pAbacusCharge 3 (by decide),
        fun r ↦ abacusRunner_eq_shiftedBetaSet_bot_of_isCore 3 (by decide)
          isCore_three_four_two r,
        fun r ↦ abacusRunner_eq_shiftedBetaSet_bot_of_isCore 3 (by decide)
          isCore_three_four_two r⟩
    rw [hp]; intro hbot; have hcard := congrArg YoungDiagram.card hbot
    rw [card_ofPartition, YoungDiagram.card, cells_bot, Finset.card_empty] at hcard; omega
  exact rimHookTableauCount_eq_zero_of_pCore_ne_bot (by decide) hcore_ne

/-- Negative vanishing witness on `(2, 1)`: `rimHookTableauCount 2 1 (2, 1) = 0`. -/
theorem rimHookTableauCount_two_one_eq_zero :
    rimHookTableauCount 2 1
      (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) = 0 :=
  rimHookTableauCount_eq_zero_of_card_ne (by rw [card_ofPartition]; decide)

end YoungDiagram

end
