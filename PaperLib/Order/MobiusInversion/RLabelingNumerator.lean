module

public import PaperLib.Order.MobiusInversion.RLabeling
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Signed R-Labeling Expansion of the Coarse Flag Poincaré Numerator

This module defines the interval rank Poincaré polynomial, chain-interval Poincaré products, the
coarse flag Poincaré numerator polynomial on a ranked poset interval `[bot, top]`, signed
edge-label ascent counts along maximal chains, and proves the signed $R$-labeling expansion under
standard Lean axioms.

## Main declarations

- Coarse flag Poincaré definitions: `PosetChain.intervalRankPoincare`,
  `PosetChain.strictChainsIoc`, `PosetChain.chainIntervalPoincare`,
  `PosetChain.posetCoarseFlagNumerator`, `PosetChain.signedEdgeVal`,
  `PosetChain.signedAscentCount`.
- Main theorem: `PosetChain.posetCoarseFlagNumerator_eq_sum_maximalChains`.
- Non-vacuity witnesses: `PosetChain.fin3_rLabeling_witness`,
  `PosetChain.finset_fin2_rLabeling_witness`.
-/

public section

open Finset

namespace PosetChain

section CoarseFlag

variable {α : Type*} [PartialOrder α]

/-- The signed rank Poincaré polynomial of `[a, b]`. -/
noncomputable def intervalRankPoincare [LocallyFiniteOrder α] [DecidableEq α]
    (rk : α → ℕ) (a b : α) : Polynomial ℤ :=
  ∑ z ∈ Icc a b,
    Polynomial.C ((-1 : ℤ) ^ (rk z - rk a) * IncidenceAlgebra.mu ℤ a z) *
      Polynomial.X ^ (rk z - rk a)

/-- Definitional expansion of `PosetChain.intervalRankPoincare`. -/
theorem intervalRankPoincare_def [LocallyFiniteOrder α] [DecidableEq α] (rk : α → ℕ) (a b : α) :
    intervalRankPoincare rk a b = ∑ z ∈ Icc a b,
      Polynomial.C ((-1 : ℤ) ^ (rk z - rk a) * IncidenceAlgebra.mu ℤ a z) *
        Polynomial.X ^ (rk z - rk a) := by rfl

/-- On a singleton interval `[a, a]`, `PosetChain.intervalRankPoincare` equals `1`. -/
@[simp]
theorem intervalRankPoincare_self [LocallyFiniteOrder α] [DecidableEq α] (rk : α → ℕ) (a : α) :
    intervalRankPoincare rk a a = 1 := by simp [intervalRankPoincare_def]

/-- Finite strict chains contained in `(bot, top]`. -/
def strictChainsIoc [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] (bot top : α) :
    Finset (Finset α) :=
  (Ioc bot top).powerset.filter fun C : Finset α ↦ IsChain (· < ·) (C : Set α)

/-- Definitional expansion of `PosetChain.strictChainsIoc`. -/
theorem strictChainsIoc_def [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] (bot top : α) :
    strictChainsIoc bot top =
      (Ioc bot top).powerset.filter fun C : Finset α ↦ IsChain (· < ·) (C : Set α) := by rfl

/-- Membership characterization for `PosetChain.strictChainsIoc`. -/
@[simp, grind =]
theorem mem_strictChainsIoc [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    {bot top : α} {C : Finset α} :
    C ∈ strictChainsIoc bot top ↔ C ⊆ Ioc bot top ∧ IsChain (· < ·) (C : Set α) := by
  rw [strictChainsIoc_def, mem_filter, mem_powerset]

/-- On `(a, a]`, the unique strict chain is `∅`. -/
@[simp]
theorem strictChainsIoc_self [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] (a : α) :
    strictChainsIoc a a = {∅} := by
  ext C; simp only [mem_strictChainsIoc, Ioc_self, subset_empty, mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ by simp⟩⟩

/-- Product of `intervalRankPoincare` over consecutive elements of `insert bot (insert top C)`. -/
noncomputable def chainIntervalPoincare [LocallyFiniteOrder α] [DecidableEq α]
    (rk : α → ℕ) (bot top : α) (C : Finset α) : Polynomial ℤ :=
  let E := insert bot (insert top C)
  ∏ i : Fin (E.card - 1),
    intervalRankPoincare rk (chainSeq E ⟨i.1, by omega⟩) (chainSeq E ⟨i.1 + 1, by omega⟩)

/-- Definitional expansion of `PosetChain.chainIntervalPoincare`. -/
theorem chainIntervalPoincare_def [LocallyFiniteOrder α] [DecidableEq α]
    (rk : α → ℕ) (bot top : α) (C : Finset α) :
    chainIntervalPoincare rk bot top C = let E := insert bot (insert top C)
      ∏ i : Fin (E.card - 1), intervalRankPoincare rk
        (chainSeq E ⟨i.1, by omega⟩) (chainSeq E ⟨i.1 + 1, by omega⟩) := by rfl

/-- On `[a, a]` with `C = ∅`, `PosetChain.chainIntervalPoincare` equals `1`. -/
@[simp]
theorem chainIntervalPoincare_self [LocallyFiniteOrder α] [DecidableEq α] (rk : α → ℕ) (a : α) :
    chainIntervalPoincare rk a a ∅ = 1 := by
  rw [chainIntervalPoincare_def]; dsimp only
  have hc : (insert a (insert a (∅ : Finset α))).card = 1 := by simp
  exact prod_eq_one fun i _ ↦ absurd i.2 (by omega)

/-- Coarse flag Poincaré numerator polynomial on `[bot, top]`. -/
noncomputable def posetCoarseFlagNumerator [LocallyFiniteOrder α] [DecidableEq α]
    [DecidableLT α] (rk : α → ℕ) (bot top : α) : Polynomial (Polynomial ℤ) :=
  ∑ C ∈ strictChainsIoc bot top,
    Polynomial.C (chainIntervalPoincare rk bot top C) * Polynomial.X ^ C.card *
      (1 - Polynomial.X) ^ (rk top - rk bot - C.card)

/-- Definitional expansion of `PosetChain.posetCoarseFlagNumerator`. -/
theorem posetCoarseFlagNumerator_def [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    (rk : α → ℕ) (bot top : α) : posetCoarseFlagNumerator rk bot top =
      ∑ C ∈ strictChainsIoc bot top, Polynomial.C (chainIntervalPoincare rk bot top C) *
        Polynomial.X ^ C.card * (1 - Polynomial.X) ^ (rk top - rk bot - C.card) := by rfl

/-- Signed edge-label vector along a maximal chain `M`, negating indices outside `Y`. -/
noncomputable def signedEdgeVal (rk : α → ℕ) (lam : α → α → ℤ)
    (bot top : α) (M : Finset α) (Y : Finset (Fin (rk top - rk bot))) :
    Fin (rk top - rk bot) → ℤ :=
  fun i ↦ if i ∈ Y then chainEdgeLabels rk lam bot top M i
    else -chainEdgeLabels rk lam bot top M i

/-- Definitional expansion of `PosetChain.signedEdgeVal`. -/
theorem signedEdgeVal_def (rk : α → ℕ) (lam : α → α → ℤ)
    (bot top : α) (M : Finset α) (Y : Finset (Fin (rk top - rk bot))) :
    signedEdgeVal rk lam bot top M Y = fun i ↦ if i ∈ Y then
      chainEdgeLabels rk lam bot top M i else -chainEdgeLabels rk lam bot top M i := by rfl

/-- Pointwise evaluation of `PosetChain.signedEdgeVal`. -/
@[simp]
theorem signedEdgeVal_apply (rk : α → ℕ) (lam : α → α → ℤ) (bot top : α) (M : Finset α)
    (Y : Finset (Fin (rk top - rk bot))) (i : Fin (rk top - rk bot)) :
    signedEdgeVal rk lam bot top M Y i = if i ∈ Y then chainEdgeLabels rk lam bot top M i
      else -chainEdgeLabels rk lam bot top M i := by rfl

/-- Number of strict ascents along `signedEdgeVal rk lam bot top M Y`. -/
noncomputable def signedAscentCount (rk : α → ℕ) (lam : α → α → ℤ)
    (bot top : α) (M : Finset α) (Y : Finset (Fin (rk top - rk bot))) : ℕ :=
  ((univ : Finset (Fin (rk top - rk bot))).filter fun i ↦
    if h : i.1 + 1 < rk top - rk bot then
      signedEdgeVal rk lam bot top M Y i < signedEdgeVal rk lam bot top M Y ⟨i.1 + 1, h⟩
    else False).card

/-- Definitional expansion of `PosetChain.signedAscentCount`. -/
theorem signedAscentCount_def (rk : α → ℕ) (lam : α → α → ℤ)
    (bot top : α) (M : Finset α) (Y : Finset (Fin (rk top - rk bot))) :
    signedAscentCount rk lam bot top M Y = ((univ : Finset (Fin (rk top - rk bot))).filter fun i ↦
      if h : i.1 + 1 < rk top - rk bot then signedEdgeVal rk lam bot top M Y i <
        signedEdgeVal rk lam bot top M Y ⟨i.1 + 1, h⟩ else False).card := by rfl

local notation "pX" => (Polynomial.X : Polynomial ℤ)
local notation "pX₂" => (Polynomial.X : Polynomial (Polynomial ℤ))
local notation "pC" => (Polynomial.C : Polynomial ℤ → Polynomial (Polynomial ℤ))

private lemma maxStrict [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] {a b : α}
    {M : Finset α} (hM : M ∈ maximalChainFinsetsIcc a b) : M ∈ strictChainFinsetsIcc a b :=
  (mem_maximalChainFinsetsIcc.1 hM).1

private lemma maxSub [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] {a b : α}
    {M : Finset α} (hM : M ∈ maximalChainFinsetsIcc a b) : M ⊆ Icc a b :=
  (mem_strictChainFinsetsIcc.1 (maxStrict hM)).1

private lemma maxCard [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] {rk : α → ℕ}
    (hrk : IsRankedBy α rk) {a b : α} {M : Finset α} (hM : M ∈ maximalChainFinsetsIcc a b) :
    M.card = rk b - rk a + 1 :=
  card_eq_rk_sub_add_one_of_mem_maximalChainFinsetsIcc hrk hM

private lemma maxLbl [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] {rk : α → ℕ}
    (hrk : IsRankedBy α rk) (lam : α → α → ℤ) {a b : α} {M : Finset α}
    (hM : M ∈ maximalChainFinsetsIcc a b) (i : Fin (rk b - rk a)) :
    chainEdgeLabels rk lam a b M i = lam (chainSeq M ⟨i.1, by have := maxCard hrk hM; omega⟩)
      (chainSeq M ⟨i.1 + 1, by have := maxCard hrk hM; omega⟩) :=
  chainEdgeLabels_apply_of_mem_maximalChainFinsetsIcc hrk lam hM i

private noncomputable def ascSet (rk : α → ℕ) (lam : α → α → ℤ) (bot top : α) (M : Finset α)
    (Y : Finset (Fin (rk top - rk bot))) : Finset (Fin (rk top - rk bot)) :=
  univ.filter fun i ↦ if h : i.1 + 1 < rk top - rk bot then
    signedEdgeVal rk lam bot top M Y i < signedEdgeVal rk lam bot top M Y ⟨i.1 + 1, h⟩ else False

private lemma mem_ascSet {rk : α → ℕ} {lam : α → α → ℤ} {bot top : α} {M : Finset α}
    {Y : Finset (Fin (rk top - rk bot))} {i : Fin (rk top - rk bot)} :
    i ∈ ascSet rk lam bot top M Y ↔ ∃ h : i.1 + 1 < rk top - rk bot,
      signedEdgeVal rk lam bot top M Y i < signedEdgeVal rk lam bot top M Y ⟨i.1 + 1, h⟩ := by
  rw [ascSet, mem_filter]; by_cases h : i.1 + 1 < rk top - rk bot <;> simp [h]

private noncomputable def rkSet (rk : α → ℕ) (a b : α) (C : Finset α) :
    Finset (Fin (rk b - rk a)) := by
  classical exact univ.filter fun i ↦ ∃ c ∈ C, rk c - rk a = i.1 + 1

omit [PartialOrder α] in
private lemma mem_rkSet {rk : α → ℕ} {a b : α} {C : Finset α} {i : Fin (rk b - rk a)} :
    i ∈ rkSet rk a b C ↔ ∃ c ∈ C, rk c - rk a = i.1 + 1 := by classical simp [rkSet]

private lemma sum_superset_poly_eq (n : ℕ) (A : Finset (Fin n)) :
    ∑ S : Finset (Fin n), (if A ⊆ S then pX₂ ^ S.card * (1 - pX₂) ^ (n - S.card) else 0) =
      pX₂ ^ A.card := by
  have hd : ∀ T ∈ (univ \ A).powerset, Disjoint A T :=
    fun _ h ↦ disjoint_sdiff_self_right.mono_right (mem_powerset.1 h)
  have hb : ∑ T ∈ (univ \ A).powerset, pX₂ ^ A.card * (pX₂ ^ T.card *
        (1 - pX₂) ^ (#(univ \ A) - T.card)) =
      ∑ S ∈ univ.filter (A ⊆ ·), pX₂ ^ S.card * (1 - pX₂) ^ (n - S.card) :=
    sum_bij (fun T _ ↦ A ∪ T) (fun _ _ ↦ mem_filter.2 ⟨mem_univ _, subset_union_left⟩)
      (fun _ h₁ _ h₂ h ↦ by have h' := congrArg (· \ A) h; rwa [
        union_sdiff_cancel_left (hd _ h₁), union_sdiff_cancel_left (hd _ h₂)] at h')
      (fun S hS ↦ ⟨S \ A, mem_powerset.2 (sdiff_subset_sdiff (subset_univ _) Subset.rfl),
        union_sdiff_of_subset (mem_filter.1 hS).2⟩) fun T hT ↦ by rw [card_union_of_disjoint
        (hd T hT), show #(univ \ A) = n - A.card by simp [card_sdiff], pow_add, mul_assoc,
        Nat.sub_add_eq]
  rw [← sum_filter, ← hb, ← mul_sum, sum_powerset_apply_card
    fun m ↦ pX₂ ^ m * (1 - pX₂) ^ (#(univ \ A) - m)]
  simp_rw [nsmul_eq_mul, mul_comm _ (pX₂ ^ _ * _)]; rw [← add_pow]; simp

private lemma card_filter_lt_fin (n k : ℕ) (hk : k ≤ n) :
    ((univ : Finset (Fin n)).filter fun i ↦ i.1 < k).card = k :=
  (card_bij (t := (univ : Finset (Fin k))) (fun i hi ↦ ⟨i.1, (mem_filter.1 hi).2⟩)
    (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
    fun i _ ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩, mem_filter.2 ⟨mem_univ _, i.2⟩, rfl⟩).trans
    (by simp)

private lemma downward_closed_fin_eq {n : ℕ} (Y : Finset (Fin n))
    (hdown : ∀ (i : ℕ) (h : i + 1 < n), ⟨i + 1, h⟩ ∈ Y → ⟨i, by omega⟩ ∈ Y) :
    Y = univ.filter fun i : Fin n ↦ i.1 < Y.card := by
  have hsub (d : ℕ) : ∀ (i j : Fin n), j ∈ Y → i.1 + d = j.1 → i ∈ Y := by
    induction d with
    | zero => exact fun i j hj h ↦ (Fin.ext (by omega) : j = i) ▸ hj
    | succ d ih =>
      intro i j hj h
      exact hdown i.1 (by omega) (ih ⟨i.1 + 1, by omega⟩ j hj (by dsimp; omega))
  refine eq_of_subset_of_card_le (fun j hj ↦ ?_)
    (by rw [card_filter_lt_fin n Y.card (le_trans (card_le_univ Y) (by simp))])
  have hc := card_le_card (s := (univ : Finset (Fin n)).filter (·.1 < j.1 + 1)) (t := Y)
    fun i hi ↦ hsub (j.1 - i.1) i j hj (by have := (mem_filter.1 hi).2; omega)
  rw [card_filter_lt_fin n (j.1 + 1) (by omega)] at hc; exact mem_filter.2 ⟨mem_univ _, by omega⟩

private def joinFin {d m n : ℕ} (_ : d + m = n) (Y₁ : Finset (Fin d)) (Y₂ : Finset (Fin m)) :
    Finset (Fin n) :=
  univ.filter fun i : Fin n ↦ if h : i.1 < d then ⟨i.1, h⟩ ∈ Y₁ else ⟨i.1 - d, by omega⟩ ∈ Y₂

private lemma mem_joinFin {d m n : ℕ} (hd : d + m = n) {Y₁ : Finset (Fin d)}
    {Y₂ : Finset (Fin m)} {i : Fin n} : i ∈ joinFin hd Y₁ Y₂ ↔
      if h : i.1 < d then ⟨i.1, h⟩ ∈ Y₁ else ⟨i.1 - d, by omega⟩ ∈ Y₂ := by
  rw [joinFin, mem_filter]; simp

private lemma card_joinFin {d m n : ℕ} (hd : d + m = n) (Y₁ : Finset (Fin d))
    (Y₂ : Finset (Fin m)) : (joinFin hd Y₁ Y₂).card = Y₁.card + Y₂.card := by
  have h1 {k} (S : Finset (Fin k)) : S.card = ∑ i : Fin k, if i ∈ S then (1 : ℕ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
  rw [h1, ← Equiv.sum_comp (finCongr hd), Fin.sum_univ_add, h1 Y₁, h1 Y₂]
  congr 1 <;> exact sum_congr rfl fun i _ ↦ by
    simp [mem_joinFin, i.2, show ¬ d + i.1 < d by omega]

private lemma joinFin_inj {d m n : ℕ} (hd : d + m = n) {Y₁ Z₁ : Finset (Fin d)}
    {Y₂ Z₂ : Finset (Fin m)} (h : joinFin hd Y₁ Y₂ = joinFin hd Z₁ Z₂) : Y₁ = Z₁ ∧ Y₂ = Z₂ :=
  ⟨by ext k; simpa [mem_joinFin, k.2] using Finset.ext_iff.1 h ⟨k.1, by omega⟩, by
    ext k; have hk := Finset.ext_iff.1 h ⟨d + k.1, by omega⟩
    simp only [mem_joinFin, show ¬ d + k.1 < d by omega, dite_false] at hk
    rwa [show (⟨d + k.1 - d, by omega⟩ : Fin m) = k from Fin.ext (by dsimp; omega)] at hk⟩

private def splitRk {n : ℕ} (d m : ℕ) (S : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun j ↦ ∃ h : d + j.1 < n, ⟨d + j.1, h⟩ ∈ S

omit [PartialOrder α] in
private lemma mem_splitRk {n d m : ℕ} {S : Finset (Fin n)} {j : Fin m} :
    j ∈ splitRk d m S ↔ ∃ h : d + j.1 < n, ⟨d + j.1, h⟩ ∈ S := by rw [splitRk, mem_filter]; simp

section CoarsePrivate
variable [LocallyFiniteOrder α]
private lemma isChainInjective_of_Icc_subset {lam : α → α → ℤ} {bot top a b : α}
    (hbot : bot ≤ a) (hab : a ≤ b) (htop : b ≤ top) (hinj : IsChainInjective lam bot top) :
    IsChainInjective lam a b := by
  classical
  rw [isChainInjective_iff] at hinj ⊢; intro M hM _ _ _ _ hx₁ hy₁ hx₂ hy₂ h1 h2 heq
  obtain ⟨L, hL⟩ := maximalChainFinsetsIcc_nonempty_of_le hbot
  obtain ⟨R, hR⟩ := maximalChainFinsetsIcc_nonempty_of_le htop
  exact hinj (L ∪ (M ∪ R)) (maximalChainFinsetsIcc_union hbot (hab.trans htop) hL
    (maximalChainFinsetsIcc_union hab htop hM hR)) _ _ _ _ (by simp [hx₁]) (by simp [hy₁])
    (by simp [hx₂]) (by simp [hy₂]) h1 h2 heq

private lemma rk_Ioc {rk : α → ℕ} (hrk : IsRankedBy α rk) {a b c : α} (hc : c ∈ Ioc a b) :
    rk a < rk c ∧ rk c ≤ rk b :=
  ⟨rk_lt_of_lt hrk (mem_Ioc.1 hc).1, rk_le_of_le hrk (mem_Ioc.1 hc).2⟩

private lemma hw_rk_mem {rk : α → ℕ} (hrk : IsRankedBy α rk) {a b w : α} {d : ℕ}
    (hw : w ∈ (Ioo a b).filter fun w ↦ rk w - rk a = d) : a < w ∧ w < b ∧ rk w = rk a + d := by
  have hI := mem_Ioo.1 (mem_filter.1 hw).1; have := rk_lt_of_lt hrk hI.1
  exact ⟨hI.1, hI.2, by have := (mem_filter.1 hw).2; omega⟩

private lemma rk_sub_sum {rk : α → ℕ} (hrk : IsRankedBy α rk) {a w b : α} (haw : a ≤ w)
    (hwb : w ≤ b) : (rk w - rk a) + (rk b - rk w) = rk b - rk a := by
  have := rk_le_of_le hrk haw; have := rk_le_of_le hrk hwb; omega

variable [DecidableEq α] [DecidableLT α]
private noncomputable def lhsSum (rk : α → ℕ) (a b : α) (S : Finset (Fin (rk b - rk a))) :
    Polynomial ℤ :=
  ∑ C ∈ (strictChainsIoc a b).filter (fun C ↦ rkSet rk a b C = S), chainIntervalPoincare rk a b C

private noncomputable def rhsSum (rk : α → ℕ) (lam : α → α → ℤ) (a b : α)
    (S : Finset (Fin (rk b - rk a))) : Polynomial ℤ :=
  ∑ M ∈ maximalChainFinsetsIcc a b, ∑ Y : Finset (Fin (rk b - rk a)),
    if ascSet rk lam a b M Y ⊆ S then pX ^ Y.card else 0

private lemma rhsSum_eq (rk : α → ℕ) (lam : α → α → ℤ) (a b : α)
    (S : Finset (Fin (rk b - rk a))) : rhsSum rk lam a b S =
      ∑ p ∈ ((maximalChainFinsetsIcc a b ×ˢ univ).filter fun p ↦ ascSet rk lam a b p.1 p.2 ⊆ S),
        pX ^ p.2.card := by classical rw [rhsSum, ← sum_product', sum_filter]

private lemma insert_strictChainsIoc {a w b : α} (haw : a < w) (hwb : w ≤ b) {C : Finset α}
    (hC : C ∈ strictChainsIoc w b) : insert w C ∈ strictChainsIoc a b := by
  rcases mem_strictChainsIoc.1 hC with ⟨hsub, hch⟩
  exact mem_strictChainsIoc.2 ⟨insert_subset_iff.2 ⟨mem_Ioc.2 ⟨haw, hwb⟩, hsub.trans
    (Ioc_subset_Ioc_left haw.le)⟩, coe_insert w C ▸ hch.insert fun _ hy _ ↦ Or.inl
    (mem_Ioc.1 (hsub hy)).1⟩

private lemma erase_strictChainsIoc {a w b : α} {C : Finset α} (hC : C ∈ strictChainsIoc a b)
    (hmin : ∀ c ∈ C, w ≤ c) : C.erase w ∈ strictChainsIoc w b := by
  rcases mem_strictChainsIoc.1 hC with ⟨hsub, hch⟩
  refine mem_strictChainsIoc.2 ⟨fun c hc ↦ ?_, hch.mono (coe_subset.2 (erase_subset _ _))⟩
  rcases mem_erase.1 hc with ⟨hne, hcC⟩
  exact mem_Ioc.2 ⟨lt_of_le_of_ne (hmin c hcC) hne.symm, (mem_Ioc.1 (hsub hcC)).2⟩

private lemma insert_strictChainsIoc_mem {a b : α} (hab : a ≤ b) {C : Finset α}
    (hC : C ∈ strictChainsIoc a b) : insert a (insert b C) ∈ strictChainFinsetsIcc a b := by
  rcases mem_strictChainsIoc.1 hC with ⟨hsub, hch⟩
  refine mem_strictChainFinsetsIcc.2 ⟨insert_subset_iff.2 ⟨mem_Icc.2 ⟨le_rfl, hab⟩,
    insert_subset_iff.2 ⟨mem_Icc.2 ⟨hab, le_rfl⟩, hsub.trans Ioc_subset_Icc_self⟩⟩, ?_,
    mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩; rw [coe_insert, coe_insert]
  exact (hch.insert fun _ hy h ↦ Or.inr (lt_of_le_of_ne (mem_Ioc.1 (hsub hy)).2 h.symm)).insert
    fun _ hy h ↦ (Set.mem_insert_iff.1 hy).elim (fun e ↦ Or.inl (lt_of_le_of_ne (e ▸ hab) h))
      fun e ↦ Or.inl (mem_Ioc.1 (hsub e)).1

private lemma chainIntervalPoincare_eq_of_insert_eq_pair (rk : α → ℕ) {a b : α} (hab : a < b)
    {C : Finset α} (hC : C ∈ strictChainsIoc a b) (hpair : insert a (insert b C) = {a, b}) :
    chainIntervalPoincare rk a b C = intervalRankPoincare rk a b := by
  rw [chainIntervalPoincare_def]; dsimp; have hE := insert_strictChainsIoc_mem hab.le hC
  have hc : (insert a (insert b C)).card = 2 := by rw [hpair, card_pair hab.ne]
  have h0 := chainSeq_zero_of_mem_strictChainFinsetsIcc hE (by omega)
  have h1 : chainSeq (insert a (insert b C)) ⟨1, by omega⟩ = b := (Fin.ext (by dsimp; omega) :
    (⟨(insert a (insert b C)).card - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin _) =
      ⟨1, by omega⟩) ▸ chainSeq_last_of_mem_strictChainFinsetsIcc hE (by omega)
  rw [Fintype.prod_equiv (finCongr (show (insert a (insert b C)).card - 1 = 1 by omega)) _
    (fun _ ↦ intervalRankPoincare rk a b) fun i ↦ by
      have : i.1 = 0 := by omega
      rw [(Fin.ext (by dsimp; omega) : (⟨i.1, by omega⟩ : Fin _) = ⟨0, by omega⟩),
        (Fin.ext (by dsimp; omega) : (⟨i.1 + 1, by omega⟩ : Fin _) = ⟨1, by omega⟩), h0, h1],
    Fin.prod_univ_one]

omit [DecidableLT α] in
private lemma chainIntervalPoincare_empty (rk : α → ℕ) {a b : α} (hab : a < b) :
    chainIntervalPoincare rk a b ∅ = intervalRankPoincare rk a b := by
  classical
  exact chainIntervalPoincare_eq_of_insert_eq_pair rk hab
    (mem_strictChainsIoc.2 ⟨empty_subset _, by simp⟩) (by simp)

private lemma chainIntervalPoincare_cons (rk : α → ℕ) {a w b : α} (haw : a < w) (hwb : w < b)
    {C : Finset α} (hC : C ∈ strictChainsIoc a b) (hwC : w ∈ C) (hmin : ∀ c ∈ C, w ≤ c) :
    chainIntervalPoincare rk a b C =
      intervalRankPoincare rk a w * chainIntervalPoincare rk w b (C.erase w) := by
  let E := insert a (insert b C); let E' := insert w (insert b (C.erase w))
  have hE'mem : E' ∈ strictChainFinsetsIcc w b :=
    insert_strictChainsIoc_mem hwb.le (erase_strictChainsIoc hC hmin)
  have hEeq : E = insert a E' := by
    ext x; simp only [E, E', mem_insert, mem_erase]; by_cases hxw : x = w <;> simp [hxw, hwC]
  have hcardE : E.card = E'.card + 1 := by rw [hEeq, card_insert_of_notMem fun ha ↦
    haw.not_ge (mem_Icc.1 ((mem_strictChainFinsetsIcc.1 hE'mem).1 ha)).1]
  have hcardE' : 2 ≤ E'.card := by
    simpa [card_pair hwb.ne] using card_le_card (insert_subset_iff.2 ⟨mem_insert_self w _,
      singleton_subset_iff.2 (mem_insert_of_mem (mem_insert_self b _))⟩ : {w, b} ⊆ E')
  let f : Fin (E'.card + 1) → α := Fin.cases a (chainSeq E')
  have hE'ch : IsChain (· < ·) (E' : Set α) := (mem_strictChainFinsetsIcc.1 hE'mem).2.1
  have h0 : chainSeq E' ⟨0, by omega⟩ = w :=
    chainSeq_zero_of_mem_strictChainFinsetsIcc hE'mem (by omega)
  have hfmono : StrictMono f := Fin.strictMono_iff_lt_succ.2 fun ⟨i, _⟩ ↦ by cases i with
    | zero => simpa [f, h0] using haw
    | succ _ => exact chainSeq_strictMono hE'ch (Fin.lt_def.2 (by simp))
  obtain ⟨_, hseq⟩ := chainSeq_eq_of_strictMono (C := E) hfmono fun x ↦ by
    rw [hEeq, mem_insert]; refine ⟨?_, fun ⟨i, hi⟩ ↦ hi ▸ Fin.cases (Or.inl rfl)
      (fun j ↦ Or.inr (chainSeq_mem E' j)) i⟩
    rintro (rfl | hx); · exact ⟨0, rfl⟩
    rcases mem_image.1 ((image_chainSeq_univ hE'ch).symm ▸ hx) with ⟨j, _, rfl⟩; exact ⟨j.succ, rfl⟩
  rw [chainIntervalPoincare_def, chainIntervalPoincare_def]; dsimp only
  rw [Fintype.prod_equiv (finCongr (show E.card - 1 = (E'.card - 1) + 1 by omega)) _
    (fun i ↦ intervalRankPoincare rk (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)) fun i ↦ by
      simp only [finCongr_apply, Fin.val_cast]; rw [hseq ⟨i.1, by omega⟩, hseq ⟨i.1 + 1, by omega⟩]
      rfl, Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun i _ ↦ ?_)
  · rw [show (⟨(0 : Fin (E'.card - 1 + 1)).1, by omega⟩ : Fin (E'.card + 1)) = 0 from rfl,
      show (⟨(0 : Fin (E'.card - 1 + 1)).1 + 1, by omega⟩ : Fin (E'.card + 1)) =
        Fin.succ ⟨0, by omega⟩ from rfl]; simp [f, h0]
  · rw [show (⟨i.succ.1, by omega⟩ : Fin (E'.card + 1)) = Fin.succ ⟨i.1, by omega⟩ from rfl,
      show (⟨i.succ.1 + 1, by omega⟩ : Fin (E'.card + 1)) = Fin.succ ⟨i.1 + 1, by omega⟩ from rfl]
    simp [f]; rfl

private lemma card_eq_card_rkSet {rk : α → ℕ} (hrk : IsRankedBy α rk) {a b : α}
    {C : Finset α} (hC : C ∈ strictChainsIoc a b) : C.card = (rkSet rk a b C).card := by
  rcases mem_strictChainsIoc.1 hC with ⟨hsub, hch⟩
  refine card_bij (fun c hc ↦ ⟨rk c - rk a - 1, by have := rk_Ioc hrk (hsub hc); omega⟩)
    (fun c hc ↦ by have := (rk_Ioc hrk (hsub hc)).1; exact mem_rkSet.2 ⟨c, hc, by dsimp; omega⟩)
    (fun c₁ hc₁ c₂ hc₂ heq ↦ by
      have := (rk_Ioc hrk (hsub hc₁)).1; have := (rk_Ioc hrk (hsub hc₂)).1
      have hre : rk c₁ = rk c₂ := by have := Fin.ext_iff.1 heq; dsimp at this; omega
      by_contra h; exact (hch hc₁ hc₂ h).elim (fun e ↦ (rk_lt_of_lt hrk e).ne hre)
        fun e ↦ (rk_lt_of_lt hrk e).ne' hre)
    fun _ hi ↦ by rcases mem_rkSet.1 hi with ⟨c, hc, _⟩; exact ⟨c, hc, Fin.ext (by dsimp; omega)⟩

private lemma chainEdgeLabels_pos {rk : α → ℕ} (hrk : IsRankedBy α rk) {lam : α → α → ℤ}
    (hpos : ∀ ⦃x y : α⦄, x ⋖ y → 0 < lam x y) {a b : α} {M : Finset α}
    (hM : M ∈ maximalChainFinsetsIcc a b) (i : Fin (rk b - rk a)) :
    0 < chainEdgeLabels rk lam a b M i := by
  have := maxCard hrk hM; rw [maxLbl hrk lam hM]
  exact hpos (chainSeq_covBy_succ_of_mem_maximalChainFinsetsIcc hM i.1 (by omega))

private lemma strictChainsIoc_filter_rkSet_empty {rk : α → ℕ} (hrk : IsRankedBy α rk) {a b : α} :
    (strictChainsIoc a b).filter (fun C ↦ rkSet rk a b C = ∅) = {∅} := by
  ext C; simp only [mem_filter, mem_strictChainsIoc, mem_singleton]
  refine ⟨fun ⟨⟨hsub, _⟩, hr⟩ ↦ eq_empty_iff_forall_notMem.2 fun c hc ↦ ?_,
    fun h ↦ h ▸ ⟨⟨empty_subset _, by simp⟩, by ext i; simp [mem_rkSet]⟩⟩
  have := rk_Ioc hrk (hsub hc)
  have hm : ⟨rk c - rk a - 1, by omega⟩ ∈ rkSet rk a b C := mem_rkSet.2 ⟨c, hc, by dsimp; omega⟩
  rw [hr] at hm; simp at hm

private lemma signedEdgeVal_joinFin {rk : α → ℕ} (hrk : IsRankedBy α rk) (lam : α → α → ℤ)
    {a w b : α} (haw : a ≤ w) (hwb : w ≤ b) {M₁ M₂ : Finset α}
    (hM₁ : M₁ ∈ maximalChainFinsetsIcc a w) (hM₂ : M₂ ∈ maximalChainFinsetsIcc w b)
    {hd : (rk w - rk a) + (rk b - rk w) = rk b - rk a} (Y₁ : Finset (Fin (rk w - rk a)))
    (Y₂ : Finset (Fin (rk b - rk w))) (i : Fin (rk b - rk a)) :
    signedEdgeVal rk lam a b (M₁ ∪ M₂) (joinFin hd Y₁ Y₂) i =
      if h : i.1 < rk w - rk a then signedEdgeVal rk lam a w M₁ Y₁ ⟨i.1, h⟩
      else signedEdgeVal rk lam w b M₂ Y₂ ⟨i.1 - (rk w - rk a), by omega⟩ := by
  split_ifs with h
  · simp only [signedEdgeVal_apply, mem_joinFin, h, dite_true,
      chainEdgeLabels_union_left hrk lam haw hwb hM₁ hM₂ i h]
  · simp only [signedEdgeVal_apply, mem_joinFin, h, dite_false,
      chainEdgeLabels_union_right hrk lam haw hwb hM₁ hM₂ i (Nat.le_of_not_lt h)]

omit [DecidableLT α] in
private lemma rkSet_insert_eq_iff {rk : α → ℕ} (hrk : IsRankedBy α rk) {a w b : α}
    (haw : a < w) (hwb : w < b) {S : Finset (Fin (rk b - rk a))} {i₀ : Fin (rk b - rk a)}
    (hi₀_mem : i₀ ∈ S) (hi₀_min : ∀ i ∈ S, i.1 + 1 < rk b - rk a → i₀.1 ≤ i.1)
    (hrw : rk w - rk a = i₀.1 + 1) {C' : Finset α} (hC' : C' ⊆ Ioc w b) :
    rkSet rk a b (insert w C') = S ↔ rkSet rk w b C' = splitRk (i₀.1 + 1) (rk b - rk w) S := by
  have := rk_lt_of_lt hrk haw; have := rk_lt_of_lt hrk hwb
  refine ⟨fun h ↦ ext fun j ↦ ?_, fun h ↦ ext fun j ↦ ?_⟩ <;>
    simp only [mem_rkSet, mem_splitRk, mem_insert]
  · refine ⟨fun ⟨c, hc, _⟩ ↦ ⟨by omega, h ▸ mem_rkSet.2 ⟨c, mem_insert_of_mem hc, by
        dsimp; omega⟩⟩, fun ⟨_, hj⟩ ↦ ?_⟩
    rcases mem_rkSet.1 (h.symm ▸ hj) with ⟨c, hc', hrc⟩; rcases mem_insert.1 hc' with rfl | hc
    · dsimp at hrc; omega
    · have := rk_Ioc hrk (hC' hc); exact ⟨c, hc, by dsimp at hrc ⊢; omega⟩
  · refine ⟨fun ⟨c, hc, _⟩ ↦ ?_, fun hj ↦ ?_⟩
    · rcases hc with rfl | hc'; · exact (Fin.ext (by omega) : j = i₀) ▸ hi₀_mem
      have := rk_Ioc hrk (hC' hc')
      obtain ⟨hd, hS⟩ := mem_splitRk.1 (h ▸ (mem_rkSet.2 ⟨c, hc', by dsimp; omega⟩ :
        (⟨rk c - rk w - 1, by omega⟩ : Fin (rk b - rk w)) ∈ rkSet rk w b C'))
      exact (Fin.ext (by dsimp; omega) : j = ⟨(i₀.1 + 1) + (rk c - rk w - 1), hd⟩).symm ▸ hS
    · rcases lt_trichotomy j.1 i₀.1 with hlt | _ | hgt
      · exact ((hi₀_min j hj (by omega)).not_gt hlt).elim
      · exact ⟨w, Or.inl rfl, by omega⟩
      · have hsp : (⟨j.1 - (i₀.1 + 1), by have := j.2; omega⟩ : Fin _) ∈
            splitRk (i₀.1 + 1) (rk b - rk w) S := mem_splitRk.2 ⟨by have := j.2; omega,
          (Fin.ext (by dsimp; omega) : (⟨(i₀.1 + 1) + (j.1 - (i₀.1 + 1)), by
            have := j.2; omega⟩ : Fin _) = j) ▸ hj⟩
        rcases mem_rkSet.1 (h ▸ hsp) with ⟨c, hc', hrc⟩
        have := rk_Ioc hrk (hC' hc'); exact ⟨c, Or.inr hc', by dsimp at hrc ⊢; omega⟩

private lemma ascSet_joinFin_subset_iff {rk : α → ℕ} (hrk : IsRankedBy α rk) (lam : α → α → ℤ)
    {a w b : α} (haw : a < w) (hwb : w < b) {S : Finset (Fin (rk b - rk a))}
    {i₀ : Fin (rk b - rk a)} (hi₀_mem : i₀ ∈ S)
    (hi₀_min : ∀ i ∈ S, i.1 + 1 < rk b - rk a → i₀.1 ≤ i.1) (hrw : rk w - rk a = i₀.1 + 1)
    {M₁ M₂ : Finset α} (hM₁ : M₁ ∈ maximalChainFinsetsIcc a w)
    (hM₂ : M₂ ∈ maximalChainFinsetsIcc w b) (hd : (rk w - rk a) + (rk b - rk w) = rk b - rk a)
    (Y₁ : Finset (Fin (rk w - rk a))) (Y₂ : Finset (Fin (rk b - rk w))) :
    ascSet rk lam a b (M₁ ∪ M₂) (joinFin hd Y₁ Y₂) ⊆ S ↔
      ascSet rk lam a w M₁ Y₁ ⊆ ∅ ∧
      ascSet rk lam w b M₂ Y₂ ⊆ splitRk (i₀.1 + 1) (rk b - rk w) S := by
  have := rk_lt_of_lt hrk haw; have := rk_lt_of_lt hrk hwb
  have hJ := signedEdgeVal_joinFin hrk lam haw.le hwb.le hM₁ hM₂ (hd := hd) Y₁ Y₂
  have hJ1 (i : Fin (rk w - rk a)) : signedEdgeVal rk lam a b (M₁ ∪ M₂) (joinFin hd Y₁ Y₂)
      ⟨i.1, by omega⟩ = signedEdgeVal rk lam a w M₁ Y₁ i := by rw [hJ]; simp only [i.2, dite_true]
  have hJ2 (j : Fin (rk b - rk w)) : signedEdgeVal rk lam a b (M₁ ∪ M₂) (joinFin hd Y₁ Y₂)
      ⟨(i₀.1 + 1) + j.1, by omega⟩ = signedEdgeVal rk lam w b M₂ Y₂ j := by
    rw [hJ]; simp only [show ¬ (i₀.1 + 1) + j.1 < rk w - rk a by omega, dite_false]
    exact congrArg _ (Fin.ext (by dsimp; omega))
  refine ⟨fun hasc ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨h1, h2⟩ i hi ↦ ?_⟩
  · rcases mem_ascSet.1 hi with ⟨hilt, hcmp⟩; rw [← hJ1 i, ← hJ1 ⟨i.1 + 1, hilt⟩] at hcmp
    have := hi₀_min ⟨i.1, by omega⟩ (hasc (mem_ascSet.2 ⟨by dsimp; omega, hcmp⟩))
      (by dsimp; omega); dsimp at this; omega
  · rcases mem_ascSet.1 hj with ⟨hjlt, hcmp⟩; rw [← hJ2 j, ← hJ2 ⟨j.1 + 1, hjlt⟩] at hcmp
    have hlt : (i₀.1 + 1) + j.1 + 1 < rk b - rk a := by omega
    rw [show (⟨(i₀.1 + 1) + (j.1 + 1), by omega⟩ : Fin _) = ⟨(i₀.1 + 1) + j.1 + 1, hlt⟩
      from Fin.ext (by dsimp; omega)] at hcmp
    exact mem_splitRk.2 ⟨by omega, hasc (mem_ascSet.2 ⟨hlt, hcmp⟩)⟩
  · rcases mem_ascSet.1 hi with ⟨hilt, hcmp⟩
    rcases lt_trichotomy (i.1 + 1) (rk w - rk a) with hid | _ | hgt
    · have hiw : i.1 < rk w - rk a := by omega
      have hmem : (⟨i.1, hiw⟩ : Fin (rk w - rk a)) ∈ ascSet rk lam a w M₁ Y₁ :=
        mem_ascSet.2 ⟨hid, by rw [← hJ1 ⟨i.1, hiw⟩, ← hJ1 ⟨i.1 + 1, hid⟩]; exact hcmp⟩
      exact absurd (h1 hmem) (notMem_empty _)
    · exact (Fin.ext (by omega) : i = i₀) ▸ hi₀_mem
    · rw [hJ i, hJ ⟨i.1 + 1, hilt⟩] at hcmp
      simp only [show ¬ i.1 < rk w - rk a by omega, show ¬ i.1 + 1 < rk w - rk a by omega,
        dite_false] at hcmp
      rw [show (⟨i.1 + 1 - (rk w - rk a), by omega⟩ : Fin _) =
        ⟨i.1 - (rk w - rk a) + 1, by omega⟩ from Fin.ext (by dsimp; omega)] at hcmp
      obtain ⟨hd', hS⟩ := mem_splitRk.1 (h2 (mem_ascSet.2 ⟨by dsimp; omega, hcmp⟩))
      exact (Fin.ext (by dsimp; omega) :
        (⟨(i₀.1 + 1) + (i.1 - (rk w - rk a)), hd'⟩ : Fin _) = i) ▸ hS

private lemma sum_falling_eq_sum_asc_empty {rk : α → ℕ} (hrk : IsRankedBy α rk) {lam : α → α → ℤ}
    (hlam : IsRLabeling lam) (hpos : ∀ ⦃x y : α⦄, x ⋖ y → 0 < lam x y) {a b : α} (hab : a ≤ b)
    (hinj : IsChainInjective lam a b) : intervalRankPoincare rk a b = rhsSum rk lam a b ∅ := by
  classical
  have hlhs : intervalRankPoincare rk a b =
      ∑ p ∈ (Icc a b).sigma (fallingChainsIcc lam a), pX ^ (rk p.1 - rk a) := by
    rw [intervalRankPoincare_def, ← sum_sigma' (s := Icc a b) (t := fallingChainsIcc lam a)
      (f := fun z _ ↦ pX ^ (rk z - rk a))]
    exact sum_congr rfl fun z hz ↦ by rw [IncidenceAlgebra.signed_mu_eq_card_fallingChains hrk
      hlam a z (mem_Icc.1 hz).1, Polynomial.C_eq_natCast, sum_const, nsmul_eq_mul]
  rw [hlhs, rhsSum_eq]; simp_rw [subset_empty]
  refine sum_bij (fun p hp ↦ (p.2 ∪ risingChain hlam (mem_Icc.1 (mem_sigma.1 hp).1).2,
      univ.filter fun i : Fin (rk b - rk a) ↦ i.1 < rk p.1 - rk a)) ?_ ?_ ?_ ?_
  · intro p hp
    rcases mem_sigma.1 hp with ⟨hz, hF⟩
    obtain ⟨haz, hzb⟩ := mem_Icc.1 hz; have hs := falling_union_rising_spec hrk hlam haz hzb hF
    refine mem_filter.2 ⟨mem_product.2 ⟨hs.1, mem_univ _⟩,
      eq_empty_iff_forall_notMem.2 fun i hi ↦ ?_⟩
    rcases mem_ascSet.1 hi with ⟨hlt, hcmp⟩
    have := chainEdgeLabels_pos hrk hpos hs.1 i; have := chainEdgeLabels_pos hrk hpos hs.1
      ⟨i.1 + 1, hlt⟩
    simp only [signedEdgeVal_apply, mem_filter, mem_univ, true_and] at hcmp
    split_ifs at hcmp with h0 h1 <;> [exact (hs.2.1 i.1 hlt h1).not_ge hcmp.le; linarith; omega;
      exact (hs.2.2 i.1 hlt (by omega)).not_gt (by linarith)]
  · rintro ⟨z₁, F₁⟩ hp₁ ⟨z₂, F₂⟩ hp₂ heq; rcases Prod.ext_iff.1 heq with ⟨hM, hY⟩
    obtain ⟨haz₁, hzb₁⟩ := mem_Icc.1 (mem_sigma.1 hp₁).1
    obtain ⟨haz₂, hzb₂⟩ := mem_Icc.1 (mem_sigma.1 hp₂).1
    have := rk_sub_sum hrk haz₁ hzb₁; have := rk_sub_sum hrk haz₂ hzb₂
    have := rk_le_of_le hrk hab; have hc := congrArg Finset.card hY
    rw [card_filter_lt_fin _ _ (by omega), card_filter_lt_fin _ _ (by omega)] at hc
    obtain ⟨rfl, hFeq, _⟩ := union_eq_splits_and_mid hrk haz₁ hzb₁ haz₂ hzb₂
      (mem_fallingChainsIcc.1 (mem_sigma.1 hp₁).2).1 (risingChain_mem hlam _)
      (mem_fallingChainsIcc.1 (mem_sigma.1 hp₂).2).1 (risingChain_mem hlam _) hM hc
    subst hFeq; rfl
  · rintro ⟨M, Y⟩ hp; rcases mem_filter.1 hp with ⟨hp', hasc⟩
    have hMm := (mem_product.1 hp').1; dsimp at hMm
    have hno (i : ℕ) (h : i + 1 < rk b - rk a) : signedEdgeVal rk lam a b M Y ⟨i + 1, h⟩ ≤
        signedEdgeVal rk lam a b M Y ⟨i, by omega⟩ := le_of_not_gt fun hlt ↦
      (eq_empty_iff_forall_notMem.1 hasc ⟨i, by omega⟩) (mem_ascSet.2 ⟨h, hlt⟩)
    have hdown (i : ℕ) (h : i + 1 < rk b - rk a) (hi1 : ⟨i + 1, h⟩ ∈ Y) : ⟨i, by omega⟩ ∈ Y :=
      by_contra fun hi0 ↦ by
        have := chainEdgeLabels_pos hrk hpos hMm ⟨i, by omega⟩
        have := chainEdgeLabels_pos hrk hpos hMm ⟨i + 1, h⟩; have hc := hno i h
        simp only [signedEdgeVal_apply, hi1, hi0, ite_true, ite_false] at hc; linarith
    have hmemY (m : ℕ) (hm : m < rk b - rk a) : (⟨m, hm⟩ : Fin _) ∈ Y ↔ m < Y.card := by
      nth_rw 1 [downward_closed_fin_eq Y hdown]; simp only [mem_filter, mem_univ, true_and]
    have hcM := maxCard hrk hMm; have hYn : Y.card ≤ rk b - rk a := (card_le_univ Y).trans (by simp)
    have hinjM := (isChainInjective_iff_injective_chainEdgeLabels hrk).1 hinj M hMm
    obtain ⟨hzIcc, hrk_z, hLm, hunion⟩ := split_maximalChain_at_rank hrk hlam hMm hYn (by omega)
      (fun j hj ↦ lt_of_le_of_ne (by
        have hc := hno j (by omega); simp only [signedEdgeVal_apply, (hmemY j _).2 (by omega),
          (hmemY (j + 1) _).2 hj, ite_true] at hc; exact hc)
        fun he ↦ by have := hinjM he; simp [Fin.ext_iff] at this)
      fun j hj _ ↦ by
        have hc := hno j hj
        simp only [signedEdgeVal_apply, mt (hmemY j _).1 (by omega),
          mt (hmemY (j + 1) _).1 (by omega), ite_false] at hc; linarith
    refine ⟨⟨chainSeq M ⟨Y.card, by omega⟩, M.filter (· ≤ chainSeq M ⟨Y.card, by omega⟩)⟩,
      mem_sigma.2 ⟨hzIcc, hLm⟩, Prod.ext hunion ?_⟩; dsimp; ext i
    have hiY : i ∈ Y ↔ i.1 < Y.card := hmemY i.1 i.2
    have := rk_le_of_le hrk (mem_Icc.1 hzIcc).1
    simp only [mem_filter, mem_univ, true_and, hrk_z, hiY]; omega
  · rintro ⟨z, _⟩ hp; rcases mem_sigma.1 hp with ⟨hz, _⟩; dsimp at hz ⊢
    have := rk_le_of_le hrk (mem_Icc.1 hz).2; rw [card_filter_lt_fin _ (rk z - rk a) (by omega)]

private lemma fixed_rkSet_zero {rk : α → ℕ} (hrk : IsRankedBy α rk) {lam : α → α → ℤ}
    (hlam : IsRLabeling lam) (hpos : ∀ ⦃x y : α⦄, x ⋖ y → 0 < lam x y) {a b : α} (hab : a ≤ b)
    (hinj : IsChainInjective lam a b) {S : Finset (Fin (rk b - rk a))}
    (hm : (S.filter fun i ↦ i.1 + 1 < rk b - rk a).card = 0) :
    lhsSum rk a b S = rhsSum rk lam a b S := by
  have hno : ∀ i ∈ S, ¬ (i.1 + 1 < rk b - rk a) :=
    fun i hi hlt ↦ (filter_eq_empty_iff.1 (card_eq_zero.1 hm)) hi hlt
  have hasc_sub (M Y) : ascSet rk lam a b M Y ⊆ S ↔ ascSet rk lam a b M Y ⊆ ∅ :=
    ⟨fun hsub ↦ subset_empty.2 (eq_empty_iff_forall_notMem.2 fun i hi ↦
      hno i (hsub hi) (mem_ascSet.1 hi).1), fun he ↦ (subset_empty.1 he).symm ▸ empty_subset _⟩
  rw [rhsSum]; simp_rw [hasc_sub]; rw [← rhsSum, ← sum_falling_eq_sum_asc_empty hrk hlam hpos hab
    hinj]
  obtain rfl | hlt := hab.eq_or_lt
  · have hS : S = ∅ := eq_empty_iff_forall_notMem.2 fun i _ ↦ Fin.elim0
      (Fin.cast (Nat.sub_self _) i)
    subst hS; rw [lhsSum, strictChainsIoc_filter_rkSet_empty hrk]; simp
  · have hrpos : 0 < rk b - rk a := by have := rk_lt_of_lt hrk hlt; omega
    let itop : Fin (rk b - rk a) := ⟨rk b - rk a - 1, Nat.sub_lt hrpos Nat.zero_lt_one⟩
    have hS_sub : ∀ i ∈ S, i = itop :=
      fun i hi ↦ Fin.ext (by have := i.2; have := hno i hi; dsimp [itop]; omega)
    by_cases htop : itop ∈ S
    · have hf : (strictChainsIoc a b).filter (fun C ↦ rkSet rk a b C = S) = {{b}} := by
        ext C; simp only [mem_filter, mem_strictChainsIoc, mem_singleton]
        refine ⟨fun ⟨⟨hsub, _⟩, hr⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨singleton_subset_iff.2 (mem_Ioc.2
          ⟨hlt, le_rfl⟩), by simp⟩, by
            ext i; simp only [mem_rkSet, mem_singleton, exists_eq_left]
            exact ⟨fun hi ↦ (Fin.ext (by dsimp [itop]; omega) : i = itop) ▸ htop,
              fun hi ↦ by rw [hS_sub i hi]; dsimp [itop]; omega⟩⟩⟩
        rcases mem_rkSet.1 (hr.symm ▸ htop) with ⟨c₀, hc₀, _⟩
        have hcb : ∀ c ∈ C, c = b := fun c hc ↦ by
          have := rk_Ioc hrk (hsub hc); have heq := congrArg Fin.val
            (hS_sub ⟨rk c - rk a - 1, by omega⟩ (hr ▸ mem_rkSet.2 ⟨c, hc, by dsimp; omega⟩))
          exact eq_of_le_of_rk_eq hrk (mem_Ioc.1 (hsub hc)).2 (by dsimp [itop] at heq; omega)
        exact eq_singleton_iff_unique_mem.2 ⟨hcb c₀ hc₀ ▸ hc₀, hcb⟩
      rw [lhsSum, hf, sum_singleton]; exact chainIntervalPoincare_eq_of_insert_eq_pair rk hlt
        (mem_strictChainsIoc.2 ⟨singleton_subset_iff.2 (mem_Ioc.2 ⟨hlt, le_rfl⟩), by simp⟩)
        (by ext x; simp)
    · have hS : S = ∅ := eq_empty_iff_forall_notMem.2 fun i hi ↦ htop (hS_sub i hi ▸ hi)
      subst hS; rw [lhsSum, strictChainsIoc_filter_rkSet_empty hrk, sum_singleton,
        chainIntervalPoincare_empty rk hlt]

private lemma fixed_rkSet_lhs_split {rk : α → ℕ} (hrk : IsRankedBy α rk) {a b : α}
    (S : Finset (Fin (rk b - rk a))) {i₀ : Fin (rk b - rk a)} (hi₀_mem : i₀ ∈ S)
    (_hi₀_lt : i₀.1 + 1 < rk b - rk a) (hi₀_min : ∀ i ∈ S, i.1 + 1 < rk b - rk a → i₀.1 ≤ i.1) :
    lhsSum rk a b S = ∑ w ∈ (Ioo a b).filter (fun w ↦ rk w - rk a = i₀.1 + 1),
      intervalRankPoincare rk a w * lhsSum rk w b (splitRk (i₀.1 + 1) (rk b - rk w) S) := by
  let d := i₀.1 + 1; let W := (Ioo a b).filter fun w ↦ rk w - rk a = d
  let S' (w : α) := splitRk d (rk b - rk w) S
  rw [lhsSum]; symm; simp_rw [lhsSum, mul_sum]
  change (∑ w ∈ W, ∑ C' ∈ (strictChainsIoc w b).filter (fun C' ↦ rkSet rk w b C' = S' w),
    intervalRankPoincare rk a w * chainIntervalPoincare rk w b C') = _
  rw [sum_sigma']; refine sum_bij (fun p _ ↦ insert p.1 p.2) ?_ ?_ ?_ ?_
  · rintro ⟨w, C'⟩ hp; rcases mem_sigma.1 hp with ⟨hw, hC'⟩
    obtain ⟨haw, hwb, hrw⟩ := hw_rk_mem hrk hw; rcases mem_filter.1 hC' with ⟨hC's, hC'rk⟩
    have := rk_lt_of_lt hrk haw
    exact mem_filter.2 ⟨insert_strictChainsIoc haw hwb.le hC's, (rkSet_insert_eq_iff hrk haw hwb
      hi₀_mem hi₀_min (by omega) (mem_strictChainsIoc.1 hC's).1).2 hC'rk⟩
  · rintro ⟨w₁, C₁⟩ hp₁ ⟨w₂, C₂⟩ hp₂ heq
    rcases mem_sigma.1 hp₁ with ⟨hw₁, hC₁⟩; rcases mem_sigma.1 hp₂ with ⟨hw₂, hC₂⟩
    obtain ⟨_, _, hrw₁⟩ := hw_rk_mem hrk hw₁; obtain ⟨_, _, hrw₂⟩ := hw_rk_mem hrk hw₂
    have hsub₁ := (mem_strictChainsIoc.1 (mem_filter.1 hC₁).1).1
    have hsub₂ := (mem_strictChainsIoc.1 (mem_filter.1 hC₂).1).1
    have hw : w₁ = w₂ := (mem_insert.1 (heq ▸ mem_insert_self w₁ C₁)).elim id fun h ↦ by
      have hlt := rk_lt_of_lt hrk (mem_Ioc.1 (hsub₂ h)).1
      rw [hrw₁, hrw₂] at hlt; exact absurd hlt (lt_irrefl _)
    subst hw; have hCeq := congrArg (·.erase w₁) heq
    rw [erase_insert (fun h ↦ (mem_Ioc.1 (hsub₁ h)).1.ne rfl),
      erase_insert (fun h ↦ (mem_Ioc.1 (hsub₂ h)).1.ne rfl)] at hCeq; subst hCeq; rfl
  · intro C hC; rcases mem_filter.1 hC with ⟨hCs, hCrk⟩
    rcases mem_strictChainsIoc.1 hCs with ⟨hsub, hch⟩
    rcases mem_rkSet.1 (hCrk ▸ hi₀_mem) with ⟨w, hwC, hrw⟩; have hwIoc := mem_Ioc.1 (hsub hwC)
    have hwb : w < b := lt_of_le_of_ne hwIoc.2 fun h ↦ by subst h; omega
    have hw_min : ∀ c ∈ C, w ≤ c := fun c hc ↦ if hcw : c = w then hcw.ge else
      (hch hc hwC hcw).elim (fun hlt ↦ by
        have := (rk_Ioc hrk (hsub hc)).1; have := rk_lt_of_lt hrk hlt
        have := hi₀_min ⟨rk c - rk a - 1, by omega⟩
          (hCrk ▸ mem_rkSet.2 ⟨c, hc, by dsimp; omega⟩) (by dsimp; omega)
        dsimp at this; omega) le_of_lt
    have her := erase_strictChainsIoc hCs hw_min
    exact ⟨⟨w, C.erase w⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_Ioo.2 ⟨hwIoc.1, hwb⟩, hrw⟩,
      mem_filter.2 ⟨her, (rkSet_insert_eq_iff hrk hwIoc.1 hwb hi₀_mem hi₀_min hrw
        (mem_strictChainsIoc.1 her).1).1 (by rwa [insert_erase hwC])⟩⟩, insert_erase hwC⟩
  · rintro ⟨w, C'⟩ hp; rcases mem_sigma.1 hp with ⟨hw, hC'⟩
    obtain ⟨haw, hwb, _⟩ := hw_rk_mem hrk hw
    have hsub := (mem_strictChainsIoc.1 (mem_filter.1 hC').1).1
    have hcons := chainIntervalPoincare_cons rk haw hwb
      (insert_strictChainsIoc haw hwb.le (mem_filter.1 hC').1) (mem_insert_self _ _)
      fun c hc ↦ (mem_insert.1 hc).elim (· ▸ le_rfl) fun hc' ↦ (mem_Ioc.1 (hsub hc')).1.le
    rwa [erase_insert (fun h ↦ (mem_Ioc.1 (hsub h)).1.ne rfl), eq_comm] at hcons

private lemma fixed_rkSet_rhs_split {rk : α → ℕ} (hrk : IsRankedBy α rk) {lam : α → α → ℤ}
    {a b : α} (S : Finset (Fin (rk b - rk a))) {i₀ : Fin (rk b - rk a)} (hi₀_mem : i₀ ∈ S)
    (hi₀_lt : i₀.1 + 1 < rk b - rk a) (hi₀_min : ∀ i ∈ S, i.1 + 1 < rk b - rk a → i₀.1 ≤ i.1) :
    rhsSum rk lam a b S = ∑ w ∈ (Ioo a b).filter (fun w ↦ rk w - rk a = i₀.1 + 1),
      rhsSum rk lam a w ∅ * rhsSum rk lam w b (splitRk (i₀.1 + 1) (rk b - rk w) S) := by
  classical
  let d := i₀.1 + 1; let W := (Ioo a b).filter fun w ↦ rk w - rk a = d
  let ascP (u v : α) (A : Finset (Fin (rk v - rk u))) :=
    (maximalChainFinsetsIcc u v ×ˢ univ).filter fun q ↦ ascSet rk lam u v q.1 q.2 ⊆ A
  let T := W.sigma fun w ↦ ascP a w ∅ ×ˢ ascP w b (splitRk d (rk b - rk w) S)
  have hprod : ∑ w ∈ W, rhsSum rk lam a w ∅ * rhsSum rk lam w b (splitRk d (rk b - rk w) S) =
      ∑ p ∈ T, pX ^ (p.2.1.2.card + p.2.2.2.card) := by
    dsimp only [T]; simp_rw [rhsSum_eq, sum_mul_sum, ← sum_product', ← pow_add]
    rw [← sum_sigma' (s := W) (t := fun w ↦ ascP a w ∅ ×ˢ ascP w b (splitRk d (rk b - rk w) S))
      (f := fun _ q ↦ pX ^ (q.1.2.card + q.2.2.card))]
  have hrank_sum : ∀ p ∈ T, (rk p.1 - rk a) + (rk b - rk p.1) = rk b - rk a := fun p hp ↦ by
    obtain ⟨haw, hwb, _⟩ := hw_rk_mem hrk (mem_sigma.1 hp).1; exact rk_sub_sum hrk haw.le hwb.le
  rw [rhsSum_eq, hprod]; symm
  refine sum_bij (s := T) (fun p hp ↦ (p.2.1.1 ∪ p.2.2.1,
    joinFin (hrank_sum p hp) p.2.1.2 p.2.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨w, ⟨⟨M₁, Y₁⟩, ⟨M₂, Y₂⟩⟩⟩ hp; rcases mem_sigma.1 hp with ⟨hw, h12⟩
    obtain ⟨haw, hwb, hrw⟩ := hw_rk_mem hrk hw; have := rk_lt_of_lt hrk haw
    rcases mem_product.1 h12 with ⟨hq₁, hq₂⟩; rcases mem_filter.1 hq₁ with ⟨hp₁, hasc₁⟩
    rcases mem_filter.1 hq₂ with ⟨hp₂, hasc₂⟩
    have hM₁ := (mem_product.1 hp₁).1; have hM₂ := (mem_product.1 hp₂).1
    exact mem_filter.2 ⟨mem_product.2 ⟨maximalChainFinsetsIcc_union haw.le hwb.le hM₁ hM₂,
      mem_univ _⟩, (ascSet_joinFin_subset_iff hrk lam haw hwb hi₀_mem hi₀_min (by omega) hM₁ hM₂
      (hrank_sum _ hp) Y₁ Y₂).2 ⟨hasc₁, hasc₂⟩⟩
  · rintro ⟨w₁, ⟨⟨M₁, Y₁⟩, ⟨M₂, Y₂⟩⟩⟩ h₁ ⟨w₂, ⟨⟨N₁, Z₁⟩, ⟨N₂, Z₂⟩⟩⟩ h₂ heq
    rcases Prod.ext_iff.1 heq with ⟨hM, hY⟩; rcases mem_sigma.1 h₁ with ⟨hw₁, h12₁⟩
    rcases mem_sigma.1 h₂ with ⟨hw₂, h12₂⟩; dsimp at hM hY hw₁ h12₁ hw₂ h12₂
    obtain ⟨haw₁, hwb₁, _⟩ := hw_rk_mem hrk hw₁; obtain ⟨haw₂, hwb₂, _⟩ := hw_rk_mem hrk hw₂
    have hm {u v A M Z} (h : (M, Z) ∈ ascP u v A) := (mem_product.1 (mem_filter.1 h).1).1
    obtain ⟨rfl, hM₁, hM₂⟩ := union_eq_splits_and_mid hrk haw₁.le hwb₁.le haw₂.le hwb₂.le
      (hm (mem_product.1 h12₁).1) (hm (mem_product.1 h12₁).2)
      (hm (mem_product.1 h12₂).1) (hm (mem_product.1 h12₂).2) hM (by omega)
    obtain ⟨hY₁, hY₂⟩ := joinFin_inj _ hY; subst hM₁ hM₂ hY₁ hY₂; rfl
  · rintro ⟨M, Y⟩ hp; rcases mem_filter.1 hp with ⟨hp', hasc⟩
    have hMm := (mem_product.1 hp').1; dsimp at hMm hasc; have := maxCard hrk hMm
    let w := chainSeq M ⟨d, by omega⟩; have hwM : w ∈ M := chainSeq_mem M _
    have hwIcc := mem_Icc.1 (maxSub hMm hwM)
    have hrk_w : rk w = rk a + d :=
      rk_chainSeq_of_mem_maximalChainFinsetsIcc hrk hMm ⟨d, by omega⟩
    have haw : a < w := lt_of_le_of_ne hwIcc.1 fun h ↦ by rw [← h] at hrk_w; omega
    have hwb : w < b := lt_of_le_of_ne hwIcc.2 fun h ↦ by rw [h] at hrk_w; omega
    have hd_sum : (rk w - rk a) + (rk b - rk w) = rk b - rk a := by omega
    let M₁ := M.filter (· ≤ w); let M₂ := M.filter (w ≤ ·)
    have hM₁ := maximalChainFinsetsIcc_filter_le hMm hwM
    have hM₂ := maximalChainFinsetsIcc_filter_ge hMm hwM
    let Y₁ : Finset (Fin (rk w - rk a)) := univ.filter fun i ↦ ⟨i.1, by omega⟩ ∈ Y
    let Y₂ : Finset (Fin (rk b - rk w)) := univ.filter fun j ↦ ⟨d + j.1, by omega⟩ ∈ Y
    have hM_eq := maximalChainFinsetsIcc_filter_union_filter hMm hwM
    have hY_eq : joinFin hd_sum Y₁ Y₂ = Y := by
      ext i; rw [mem_joinFin]; simp only [Y₁, Y₂, mem_filter, mem_univ, true_and]
      split_ifs <;> first | rfl | exact iff_of_eq (congrArg (· ∈ Y) (Fin.ext (by dsimp; omega)))
    obtain ⟨hasc₁, hasc₂⟩ := (ascSet_joinFin_subset_iff hrk lam haw hwb hi₀_mem hi₀_min
      (by omega) hM₁ hM₂ hd_sum Y₁ Y₂).1 (by rwa [hM_eq, hY_eq])
    exact ⟨⟨w, ⟨⟨M₁, Y₁⟩, ⟨M₂, Y₂⟩⟩⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_Ioo.2 ⟨haw, hwb⟩,
      by dsimp; omega⟩, mem_product.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hM₁, mem_univ _⟩, hasc₁⟩,
      mem_filter.2 ⟨mem_product.2 ⟨hM₂, mem_univ _⟩, hasc₂⟩⟩⟩, Prod.ext hM_eq hY_eq⟩
  · rintro ⟨w, ⟨⟨M₁, Y₁⟩, ⟨M₂, Y₂⟩⟩⟩ _; dsimp; rw [card_joinFin]

private lemma fixed_rkSet_identity {rk : α → ℕ} (hrk : IsRankedBy α rk) {lam : α → α → ℤ}
    (hlam : IsRLabeling lam) (hpos : ∀ ⦃x y : α⦄, x ⋖ y → 0 < lam x y) :
    ∀ (m : ℕ) (a b : α), a ≤ b → IsChainInjective lam a b →
      ∀ S : Finset (Fin (rk b - rk a)), (S.filter fun i ↦ i.1 + 1 < rk b - rk a).card = m →
        lhsSum rk a b S = rhsSum rk lam a b S := by
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b hab hinj S hm; cases m with
    | zero => exact fixed_rkSet_zero hrk hlam hpos hab hinj hm
    | succ m' =>
      let intS := S.filter fun i : Fin (rk b - rk a) ↦ i.1 + 1 < rk b - rk a
      have hne : intS.Nonempty := card_pos.1 (by dsimp [intS]; omega); let i₀ := intS.min' hne
      have hi₀_mem : i₀ ∈ S := (mem_filter.1 (intS.min'_mem hne)).1
      have hi₀_lt : i₀.1 + 1 < rk b - rk a := (mem_filter.1 (intS.min'_mem hne)).2
      have hi₀_min : ∀ i ∈ S, i.1 + 1 < rk b - rk a → i₀.1 ≤ i.1 := fun i hi hlt ↦
        Fin.le_def.1 (intS.min'_le i (mem_filter.2 ⟨hi, hlt⟩))
      rw [fixed_rkSet_lhs_split hrk S hi₀_mem hi₀_lt hi₀_min,
        fixed_rkSet_rhs_split hrk S hi₀_mem hi₀_lt hi₀_min]
      refine sum_congr rfl fun w hw ↦ ?_
      obtain ⟨haw, hwb, _⟩ := hw_rk_mem hrk hw; have := rk_lt_of_lt hrk haw
      have hbase := ih 0 (by omega) a w haw.le
        (isChainInjective_of_Icc_subset le_rfl haw.le hwb.le hinj) ∅ (by simp)
      rw [lhsSum, strictChainsIoc_filter_rkSet_empty hrk, sum_singleton,
        chainIntervalPoincare_empty rk haw] at hbase
      have hle : ((splitRk (i₀.1 + 1) (rk b - rk w) S).filter
            fun j ↦ j.1 + 1 < rk b - rk w).card ≤ (intS.erase i₀).card :=
        card_le_card_of_injOn (fun j ↦ ⟨(i₀.1 + 1) + j.1, by have := j.2; omega⟩)
          (fun j hj ↦ by
            rcases mem_filter.1 hj with ⟨hjS', _⟩; obtain ⟨_, h2⟩ := mem_splitRk.1 hjS'
            exact mem_erase.2 ⟨Fin.ne_of_val_ne (by dsimp; omega), mem_filter.2 ⟨h2, by
              dsimp; omega⟩⟩)
          fun _ _ _ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
      have hlt_erase := card_erase_lt_of_mem (intS.min'_mem hne)
      rw [← hbase, ih _ (by dsimp [intS, i₀] at hle hlt_erase hm ⊢; omega) w b hwb.le
        (isChainInjective_of_Icc_subset haw.le hwb.le le_rfl hinj) _ rfl]

end CoarsePrivate

/-- **Signed $R$-labeling expansion of the coarse flag Poincaré numerator**: on a ranked
interval `[bot, top]` with a positive chain-injective $R$-labeling `lam`,
`posetCoarseFlagNumerator rk bot top` equals the sum over maximal chains `M` and subset
choices `Y` of `Polynomial.C (Polynomial.X ^ Y.card) * Polynomial.X ^ signedAscentCount ...`. -/
theorem posetCoarseFlagNumerator_eq_sum_maximalChains [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] {rk : α → ℕ} {lam : α → α → ℤ} {bot top : α}
    (hbot : bot ≤ top) (hrk : IsRankedBy α rk) (hlam : IsRLabeling lam)
    (hpos : ∀ ⦃x y : α⦄, x ⋖ y → 0 < lam x y) (hinj : IsChainInjective lam bot top) :
    posetCoarseFlagNumerator rk bot top =
      ∑ M ∈ maximalChainFinsetsIcc bot top, ∑ Y : Finset (Fin (rk top - rk bot)),
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ Y.card) *
          Polynomial.X ^ signedAscentCount rk lam bot top M Y := by
  classical
  have hlhs : posetCoarseFlagNumerator rk bot top = ∑ S : Finset (Fin (rk top - rk bot)),
      pC (lhsSum rk bot top S) * pX₂ ^ S.card * (1 - pX₂) ^ (rk top - rk bot - S.card) := by
    rw [posetCoarseFlagNumerator_def, ← sum_fiberwise_of_maps_to (s := strictChainsIoc bot top)
      (t := univ) (g := rkSet rk bot top) (fun _ _ ↦ mem_univ _)]
    refine sum_congr rfl fun S _ ↦ ?_; rw [lhsSum, map_sum, sum_mul, sum_mul]
    exact sum_congr rfl fun C hC ↦ by
      rcases mem_filter.1 hC with ⟨hCs, hCrk⟩; rw [← hCrk, card_eq_card_rkSet hrk hCs]
  rw [hlhs]; have hfixed : ∀ S : Finset (Fin (rk top - rk bot)),
      lhsSum rk bot top S = rhsSum rk lam bot top S :=
    fun S ↦ fixed_rkSet_identity hrk hlam hpos _ bot top hbot hinj S rfl
  simp_rw [hfixed, rhsSum, map_sum, apply_ite pC, Polynomial.C_0, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun M _ ↦ ?_; rw [sum_comm]; refine sum_congr rfl fun Y _ ↦ ?_
  rw [show signedAscentCount rk lam bot top M Y = (ascSet rk lam bot top M Y).card from rfl,
    ← sum_superset_poly_eq (rk top - rk bot) (ascSet rk lam bot top M Y), mul_sum]
  refine sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring

end CoarseFlag

/-! ### Concrete R-labeling numerator witnesses -/

section Witnesses

local notation "pX" => (Polynomial.X : Polynomial ℤ)
local notation "pX₂" => (Polynomial.X : Polynomial (Polynomial ℤ))
local notation "pC" => (Polynomial.C : Polynomial ℤ → Polynomial (Polynomial ℤ))

private lemma fin2_eval_helper {α : Type*} [PartialOrder α] {rk : α → ℕ}
    {lam : α → α → ℤ} {bot top : α} {M : Finset α} (hn : rk top - rk bot = 2) (v0 v1 : ℤ)
    (h0 : chainEdgeLabels rk lam bot top M ⟨0, by omega⟩ = v0)
    (h1 : chainEdgeLabels rk lam bot top M ⟨1, by omega⟩ = v1) :
    ∑ Y : Finset (Fin (rk top - rk bot)),
        pC (pX ^ Y.card) * pX₂ ^ signedAscentCount rk lam bot top M Y =
      (1 : Polynomial (Polynomial ℤ)) * pX₂ ^ (if -v0 < -v1 then 1 else 0) +
      pC pX * pX₂ ^ (if v0 < -v1 then 1 else 0) + pC pX * pX₂ ^ (if -v0 < v1 then 1 else 0) +
      pC (pX ^ 2) * pX₂ ^ (if v0 < v1 then 1 else 0) := by
  classical
  have hcnt (Y : Finset (Fin (rk top - rk bot))) : signedAscentCount rk lam bot top M Y =
      if (if ⟨0, by omega⟩ ∈ Y then v0 else -v0) <
        (if ⟨1, by omega⟩ ∈ Y then v1 else -v1) then 1 else 0 := by
    rw [signedAscentCount_def, card_eq_sum_ones, sum_filter, Fintype.sum_equiv (finCongr hn) _
      (fun i : Fin 2 ↦ if i = 0 then if (if ⟨0, by omega⟩ ∈ Y then v0 else -v0) <
        (if ⟨1, by omega⟩ ∈ Y then v1 else -v1) then 1 else 0 else 0)
      fun ⟨k, _⟩ ↦ by rcases k with _ | _ | _ <;> simp [signedEdgeVal_apply, h0, h1, hn]]; simp
  simp_rw [hcnt]
  rw [Fintype.sum_equiv (Equiv.finsetCongr (finCongr hn)) _ (fun Y : Finset (Fin 2) ↦
    pC (pX ^ Y.card) * pX₂ ^ (if (if (0 : Fin 2) ∈ Y then v0 else -v0) <
      (if (1 : Fin 2) ∈ Y then v1 else -v1) then 1 else 0))
    (fun _ ↦ by simp [Equiv.finsetCongr_apply, Fin.cast]),
    show (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp; ring

private lemma isWeaklyInc_of_sub_pair {α β : Type*} [PartialOrder α] [DecidableEq α] [LE β]
    (lam : α → α → β) {C : Finset α} {a b : α} (hsub : C ⊆ {a, b}) :
    IsWeaklyIncreasingChain lam C :=
  isWeaklyIncreasingChain_iff.2 fun x hx y hy z hz hxy hyz _ _ ↦ by
  have h : ∀ u ∈ C, u = a ∨ u = b := fun u hu ↦ by simpa using hsub hu
  rcases h x hx with rfl | rfl <;> rcases h y hy with rfl | rfl <;> rcases h z hz with rfl | rfl
    <;> exact (lt_irrefl _ (by first | exact hxy | exact hyz | exact hxy.trans hyz)).elim

private lemma chainEdgeLabels_fin3_eq {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] {rk : α → ℕ} (hrk : IsRankedBy α rk) (lam : α → α → ℤ)
    {bot top : α} {M : Finset α} (hM : M ∈ maximalChainFinsetsIcc bot top)
    (_hc : rk top - rk bot = 2) (f : Fin 3 → α) (hf : StrictMono f)
    (himg : ∀ x, x ∈ M ↔ ∃ i : Fin 3, f i = x) (v0 v1 : ℤ) (hv0 : lam (f 0) (f 1) = v0)
    (hv1 : lam (f 1) (f 2) = v1) (i : Fin (rk top - rk bot)) :
    chainEdgeLabels rk lam bot top M i = if i.1 = 0 then v0 else v1 := by
  obtain ⟨_, hseq⟩ := chainSeq_eq_of_strictMono hf himg
  rw [chainEdgeLabels_apply_of_mem_maximalChainFinsetsIcc hrk lam hM i, hseq, hseq]
  rcases i with ⟨_ | _ | _, hi⟩ <;> [simpa using hv0; simpa using hv1; omega]

/-- Non-vacuity witness on the linear poset `Fin 3` with `rk = Fin.val` and
`lam _ y = (y.1 : ℤ) + 1`: verifies `IsRankedBy`, `IsRLabeling`, positive cover labels,
`IsChainInjective`, `mu ℤ 0 2 = 0`, and the coarse flag Poincaré numerator expansion. -/
theorem fin3_rLabeling_witness :
    let lam : Fin 3 → Fin 3 → ℤ := fun _ y ↦ (y.1 : ℤ) + 1
    IsRankedBy (Fin 3) Fin.val ∧ IsRLabeling lam ∧
      (∀ ⦃x y : Fin 3⦄, x ⋖ y → 0 < lam x y) ∧ IsChainInjective lam 0 2 ∧
      IncidenceAlgebra.mu ℤ (0 : Fin 3) 2 = 0 ∧
      posetCoarseFlagNumerator Fin.val (0 : Fin 3) 2 =
        ∑ M ∈ maximalChainFinsetsIcc (0 : Fin 3) 2,
          ∑ Y : Finset (Fin (Fin.val (2 : Fin 3) - Fin.val (0 : Fin 3))),
            Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ Y.card) *
              Polynomial.X ^ signedAscentCount Fin.val lam 0 2 M Y ∧
      posetCoarseFlagNumerator Fin.val (0 : Fin 3) 2 =
        1 + Polynomial.C Polynomial.X + Polynomial.C Polynomial.X * Polynomial.X +
          Polynomial.C (Polynomial.X ^ 2) * Polynomial.X := by
  let lam : Fin 3 → Fin 3 → ℤ := fun _ y ↦ (y.1 : ℤ) + 1
  have hrk : IsRankedBy (Fin 3) Fin.val := isRankedBy_iff.2 fun _ _ _ ↦ by decide +revert
  have hlam : IsRLabeling lam := isRLabeling_iff.2 fun a b hab ↦ ⟨Icc a b,
    ⟨mem_maximalChainFinsetsIcc.2 ⟨mem_strictChainFinsetsIcc.2 ⟨Subset.rfl, fun _ _ _ _ h ↦
      lt_or_gt_of_ne h, left_mem_Icc.2 hab, right_mem_Icc.2 hab⟩, fun _ h n _ ↦ (n h).elim⟩,
      isWeaklyIncreasingChain_iff.2 fun _ _ _ _ _ _ _ hyz _ _ ↦ by
        dsimp [lam]; have : _ < _ := hyz; omega⟩,
    fun C ⟨hC, _⟩ ↦ Subset.antisymm (mem_strictChainFinsetsIcc.1
      (mem_maximalChainFinsetsIcc.1 hC).1).1 fun x hx ↦ by_contra fun hnx ↦
      (mem_maximalChainFinsetsIcc.1 hC).2 x hx hnx fun _ _ _ _ hne ↦ lt_or_gt_of_ne hne⟩
  have hpos : ∀ ⦃x y : Fin 3⦄, x ⋖ y → 0 < lam x y := fun _ y _ ↦ by dsimp [lam]; omega
  have hinj : IsChainInjective lam 0 2 := isChainInjective_iff.2 fun _ _ _ _ _ _ _ _ _ _ h1 h2
      he ↦ by
    have := isRankedBy_iff.1 hrk h1; have := isRankedBy_iff.1 hrk h2; dsimp [lam] at he
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have hcf := posetCoarseFlagNumerator_eq_sum_maximalChains (show (0 : Fin 3) ≤ 2 by decide)
    hrk hlam hpos hinj
  have hmax : maximalChainFinsetsIcc (0 : Fin 3) 2 = {{0, 1, 2}} := by decide
  have hM0 : ({0, 1, 2} : Finset (Fin 3)) ∈ maximalChainFinsetsIcc 0 2 := by decide
  have hlbl := chainEdgeLabels_fin3_eq hrk lam hM0 rfl id strictMono_id
    (fun x ↦ ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ by revert x; decide⟩) 2 3 rfl rfl
  have hmu : IncidenceAlgebra.mu ℤ (0 : Fin 3) 2 = 0 := by
    have h02 := IncidenceAlgebra.signed_mu_eq_card_fallingChains hrk hlam (0 : Fin 3) 2 (by decide)
    have hf : fallingChainsIcc lam (0 : Fin 3) 2 = ∅ := eq_empty_iff_forall_notMem.2 fun M hM ↦ by
      rcases mem_fallingChainsIcc.1 hM with ⟨hMm, hdec⟩; rw [hmax, mem_singleton] at hMm; subst hMm
      have h01 : chainEdgeLabels Fin.val lam (0 : Fin 3) 2 {0, 1, 2} ⟨1, by decide⟩ <
          chainEdgeLabels Fin.val lam (0 : Fin 3) 2 {0, 1, 2} ⟨0, by decide⟩ :=
        (isStrictlyDecreasingChain_iff_strictAnti_chainEdgeLabels hrk hM0).1 hdec
          (Fin.lt_def.2 Nat.zero_lt_one)
      rw [hlbl, hlbl] at h01; simp at h01
    rw [hf, card_empty, Nat.cast_zero] at h02; simpa using h02
  refine ⟨hrk, hlam, hpos, hinj, hmu, hcf, hcf.trans ?_⟩
  rw [hmax, sum_singleton, fin2_eval_helper rfl 2 3 (hlbl ⟨0, by decide⟩) (hlbl ⟨1, by decide⟩)]
  simp

/-- Non-vacuity witness on the Boolean lattice `Finset (Fin 2)` with `rk = Finset.card` and
`lam S T = if (0 : Fin 2) ∈ T \ S then 1 else 2`: verifies `IsRankedBy`, `IsRLabeling`,
positive cover labels, `IsChainInjective`, `fallingChainsIcc`, `mu ℤ ∅ univ = 1`, and the
coarse flag Poincaré numerator expansion `C ((1 + X)^2) * (1 + X)`. -/
theorem finset_fin2_rLabeling_witness :
    let lam : Finset (Fin 2) → Finset (Fin 2) → ℤ :=
      fun S T ↦ if (0 : Fin 2) ∈ T \ S then 1 else 2
    IsRankedBy (Finset (Fin 2)) Finset.card ∧ IsRLabeling lam ∧
      (∀ ⦃S T : Finset (Fin 2)⦄, S ⋖ T → 0 < lam S T) ∧
      IsChainInjective lam (∅ : Finset (Fin 2)) univ ∧
      fallingChainsIcc lam (∅ : Finset (Fin 2)) univ = {{∅, {1}, univ}} ∧
      IncidenceAlgebra.mu ℤ (∅ : Finset (Fin 2)) univ = 1 ∧
      posetCoarseFlagNumerator Finset.card (∅ : Finset (Fin 2)) univ =
        ∑ M ∈ maximalChainFinsetsIcc (∅ : Finset (Fin 2)) univ,
          ∑ Y : Finset (Fin ((univ : Finset (Fin 2)).card - (∅ : Finset (Fin 2)).card)),
            Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ Y.card) *
              Polynomial.X ^ signedAscentCount Finset.card lam ∅ univ M Y ∧
      posetCoarseFlagNumerator Finset.card (∅ : Finset (Fin 2)) univ =
        Polynomial.C ((1 + Polynomial.X) ^ 2) * (1 + Polynomial.X) := by
  let lam : Finset (Fin 2) → Finset (Fin 2) → ℤ := fun S T ↦ if (0 : Fin 2) ∈ T \ S then 1 else 2
  have hrk : IsRankedBy (Finset (Fin 2)) Finset.card := isRankedBy_iff.2 fun _ _ _ ↦ by
    decide +revert
  have hpos : ∀ ⦃S T : Finset (Fin 2)⦄, S ⋖ T → 0 < lam S T :=
    fun _ _ _ ↦ by dsimp [lam]; split_ifs <;> omega
  have hmax : maximalChainFinsetsIcc (∅ : Finset (Fin 2)) univ =
      {{∅, {0}, univ}, {∅, {1}, univ}} := by decide
  have hM0 : ({∅, {0}, univ} : Finset (Finset (Fin 2))) ∈ maximalChainFinsetsIcc ∅ univ := by
    simp [hmax]
  have hM1 : ({∅, {1}, univ} : Finset (Finset (Fin 2))) ∈ maximalChainFinsetsIcc ∅ univ := by
    simp [hmax]
  have hc2 : (univ : Finset (Fin 2)).card - (∅ : Finset (Fin 2)).card = 2 := by decide
  have hlbl0 := chainEdgeLabels_fin3_eq hrk lam hM0 hc2 ![∅, {0}, univ] (by decide)
    (fun x ↦ by revert x; decide) 1 2 (by decide) (by decide)
  have hlbl1 := chainEdgeLabels_fin3_eq hrk lam hM1 hc2 ![∅, {1}, univ] (by decide)
    (fun x ↦ by revert x; decide) 2 1 (by decide) (by decide)
  have hlam : IsRLabeling lam := isRLabeling_iff.2 fun a b hab ↦ by
    rcases (by revert a b hab; decide : a = b ∨ a ⋖ b ∨ (a = ∅ ∧ b = univ)) with
      rfl | hcov | ⟨rfl, rfl⟩
    · exact ⟨{a}, ⟨by simp, isWeaklyInc_of_sub_pair lam (a := a) (b := a) (by simp)⟩,
        fun _ ⟨h, _⟩ ↦ by simpa using h⟩
    · exact ⟨{a, b}, ⟨by simp [maximalChainFinsetsIcc_of_covBy hcov], isWeaklyInc_of_sub_pair lam
        Subset.rfl⟩, fun _ ⟨h, _⟩ ↦ by simpa [maximalChainFinsetsIcc_of_covBy hcov] using h⟩
    · refine ⟨{∅, {0}, univ}, ⟨hM0, (isWeaklyIncreasingChain_iff_monotone_chainEdgeLabels hrk
        hM0).2 fun i j hij ↦ by rw [hlbl0 i, hlbl0 j]; have : i.1 ≤ j.1 := hij; split_ifs <;>
        omega⟩, fun C' ⟨hC', hinc⟩ ↦ (by simpa [hmax] using hC' : C' = _ ∨ C' = _).elim id
        fun h ↦ by
          subst h
          have h01 : chainEdgeLabels Finset.card lam (∅ : Finset (Fin 2)) univ {∅, {1}, univ}
                ⟨0, by decide⟩ ≤
              chainEdgeLabels Finset.card lam (∅ : Finset (Fin 2)) univ {∅, {1}, univ}
                ⟨1, by decide⟩ :=
            (isWeaklyIncreasingChain_iff_monotone_chainEdgeLabels hrk hM1).1 hinc
              (Fin.le_def.2 (Nat.zero_le 1))
          rw [hlbl1, hlbl1] at h01; simp at h01⟩
  have hinj : IsChainInjective lam ∅ univ := by
    rw [isChainInjective_iff_injective_chainEdgeLabels hrk, hmax]; rintro M hM i j heq
    have := i.2; have := j.2; rcases (by simpa using hM : M = _ ∨ M = _) with rfl | rfl
    · rw [hlbl0, hlbl0] at heq; exact Fin.ext (by split_ifs at heq <;> omega)
    · rw [hlbl1, hlbl1] at heq; exact Fin.ext (by split_ifs at heq <;> omega)
  have hcf := posetCoarseFlagNumerator_eq_sum_maximalChains (show (∅ : Finset (Fin 2)) ≤ univ by
    decide) hrk hlam hpos hinj
  have hfall : fallingChainsIcc lam (∅ : Finset (Fin 2)) univ = {{∅, {1}, univ}} := by
    ext M; rw [mem_fallingChainsIcc, hmax, mem_insert, mem_singleton]
    refine ⟨fun ⟨hM, hdec⟩ ↦ hM.elim (fun h ↦ ?_) id, fun h ↦ ⟨Or.inr h, ?_⟩⟩
    · subst h
      have h01 : chainEdgeLabels Finset.card lam (∅ : Finset (Fin 2)) univ {∅, {0}, univ}
            ⟨1, by decide⟩ <
          chainEdgeLabels Finset.card lam (∅ : Finset (Fin 2)) univ {∅, {0}, univ}
            ⟨0, by decide⟩ :=
        (isStrictlyDecreasingChain_iff_strictAnti_chainEdgeLabels hrk hM0).1 hdec
          (Fin.lt_def.2 Nat.zero_lt_one)
      rw [hlbl0, hlbl0] at h01; simp at h01
    · subst h; rw [isStrictlyDecreasingChain_iff_strictAnti_chainEdgeLabels hrk hM1]
      intro i j hij; rw [hlbl1 i, hlbl1 j]; have : i.1 < j.1 := hij; split_ifs <;> omega
  have hmu : IncidenceAlgebra.mu ℤ (∅ : Finset (Fin 2)) univ = 1 := by
    have h01 := IncidenceAlgebra.signed_mu_eq_card_fallingChains hrk hlam
      (∅ : Finset (Fin 2)) univ (by decide)
    rw [hfall, card_singleton, Nat.cast_one, hc2] at h01; simpa using h01
  refine ⟨hrk, hlam, hpos, hinj, hfall, hmu, hcf, hcf.trans ?_⟩
  rw [hmax, sum_pair (by decide),
    fin2_eval_helper hc2 1 2 (hlbl0 ⟨0, by omega⟩) (hlbl0 ⟨1, by omega⟩),
    fin2_eval_helper hc2 2 1 (hlbl1 ⟨0, by omega⟩) (hlbl1 ⟨1, by omega⟩)]
  simp [map_pow, map_add, map_one]; ring

end Witnesses

end PosetChain
