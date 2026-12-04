/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayBound.LexSegment
public import PaperLib.Combinatorics.SimplePolytope.GTheorem

/-!
# Billera--Lee Macaulay Order Ideal and Gale-Even Facet Embedding

This module formalizes the first half of the Billera--Lee combinatorial ball construction
underlying the sufficiency half of McMullen's $g$-theorem, working strictly under standard Lean
axioms without invoking any megatheorem pillar:

1. **Macaulay order ideal**: Given $d \ge 1$ and $f : \mathbb{N} \to \mathbb{Z}$ satisfying
   `CombPolytope.IsMcMullenFVector d f`, the difference sequence $g_0 = 1$,
   $g_i = h_i(f) - h_{i - 1}(f)$ ($1 \le i \le \lfloor d / 2 \rfloor$) determines a
   downward-closed lexicographic order ideal `CombPolytope.billeraLeeOrderIdeal d f` of exponent
   vectors of degree $\le \lfloor d / 2 \rfloor$ in $g_1$ variables with exact degree-$i$ slice
   cardinality $g_i$.
2. **Gale-even facet embedding and moment-curve supporting hyperplanes**: Each exponent vector $e$
   of degree $\le k = \lfloor d / 2 \rfloor$ maps injectively via its rank sequence
   `CombPolytope.billeraLeeRank` (with inverse `CombPolytope.billeraLeeRankToExp`) to a
   $(d + 1)$-element Gale-even subset `CombPolytope.billeraLeeFacet d m e` of
   $\mathrm{Fin}(m + d + 1)$ (`CombPolytope.IsGaleEvenSubset`), every $d$-element subset of
   $\mathrm{Fin}\,n$ lies in at most two Gale-even $(d + 1)$-element subsets, and every Gale-even
   $(d + 1)$-element subset (in particular `CombPolytope.billeraLeeFacet d m e`) is exposed by an
   explicit nonzero supporting hyperplane on the $(d + 1)$-dimensional moment curve
   $t \mapsto (t, t^2, \dots, t^{d + 1})$.

## Main declarations

* `CombPolytope.billeraLeeG`, `CombPolytope.lexOrderIdeal`, `CombPolytope.billeraLeeOrderIdeal`,
  `CombPolytope.billeraLeeOrderIdeal_downward_closed`,
  `CombPolytope.billeraLeeOrderIdeal_of_le`, `CombPolytope.billeraLeeOrderIdeal_lex_downward`,
  `CombPolytope.card_filter_degree_billeraLeeOrderIdeal`
* `CombPolytope.IsGaleEvenSubset`, `CombPolytope.isGaleEvenSubset_def`,
  `CombPolytope.isGaleEvenSubset_iff`, `CombPolytope.billeraLeePrefixSum`,
  `CombPolytope.billeraLeeRank`, `CombPolytope.billeraLeeRankToExp`,
  `CombPolytope.billeraLeePairLeft`, `CombPolytope.billeraLeeFacet`,
  `CombPolytope.card_billeraLeeFacet`, `CombPolytope.isGaleEvenSubset_billeraLeeFacet`,
  `CombPolytope.exists_supportingHyperplane_momentCurve_of_isGaleEvenSubset`,
  `CombPolytope.exists_supportingHyperplane_momentCurve_billeraLeeFacet`,
  `CombPolytope.billeraLeeFacet_injOn`, `CombPolytope.card_filter_isGaleEvenSubset_supset_le_two`
* `CombPolytope.isGaleEvenSubset_billeraLeeFacet_witness`,
  `CombPolytope.not_isGaleEvenSubset_witness`
-/

public section

namespace PaperLib.CombPolytope
open PaperLib _root_.CombPolytope

open Finset

/-! ### 1. Macaulay order ideal from McMullen's conditions -/

section OrderIdeal

private lemma degree_eq_sum_univ {m : ℕ} (e : Fin m →₀ ℕ) : e.degree = ∑ a : Fin m, e a := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (subset_univ _) fun _ _ ha ↦ by simpa using ha

private lemma tsub_single_add {m : ℕ} {e : Fin m →₀ ℕ} {j : Fin m} (hj : 1 ≤ e j) :
    (e - Finsupp.single j 1) + Finsupp.single j 1 = e := by
  ext a; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with h <;> subst_vars <;> omega

private lemma degree_tsub_single {m : ℕ} {e : Fin m →₀ ℕ} {j : Fin m} (hj : 1 ≤ e j) :
    (e - Finsupp.single j 1).degree = e.degree - 1 := by
  have h := congrArg Finsupp.degree (tsub_single_add hj)
  rw [map_add, Finsupp.degree_single] at h; omega

private lemma card_fin_lt {k c : ℕ} (hc : c ≤ k) :
    (Finset.univ.filter fun j : Fin k ↦ j.val < c).card = c := by
  have hmap : (Finset.univ.filter fun j : Fin k ↦ j.val < c).map
      ⟨Fin.val, Fin.val_injective⟩ = range c := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_range]
    exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ hj, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hc⟩, hx, rfl⟩⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, card_range]

/-- The Billera--Lee difference sequence ($g$-vector): `g 0 = 1` and
`g i = (mcmullenG d f i - mcmullenG d f (i - 1)).toNat` for `i ≥ 1`. -/
def billeraLeeG (d : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℕ :=
  if i = 0 then 1 else (mcmullenG d f i - mcmullenG d f (i - 1)).toNat

/-- Definitional unfolding of `CombPolytope.billeraLeeG`. -/
theorem billeraLeeG_def (d : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    billeraLeeG d f i =
      if i = 0 then 1 else (mcmullenG d f i - mcmullenG d f (i - 1)).toNat := by
  rfl

/-- `billeraLeeG d f 0` equals `1`. -/
@[simp, grind =]
theorem billeraLeeG_zero (d : ℕ) (f : ℕ → ℤ) : billeraLeeG d f 0 = 1 := by rfl

/-- `billeraLeeG d f (i + 1)` equals `(mcmullenG d f (i + 1) - mcmullenG d f i).toNat`. -/
@[simp]
theorem billeraLeeG_succ (d : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    billeraLeeG d f (i + 1) = (mcmullenG d f (i + 1) - mcmullenG d f i).toNat := by rfl

/-- Under `IsMcMullenFVector d f`, `billeraLeeG d f (i + 1)` casts cleanly to
`mcmullenG d f (i + 1) - mcmullenG d f i` for `i < d / 2`. -/
theorem billeraLeeG_succ_intCast {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    {i : ℕ} (hi : i < d / 2) :
    (billeraLeeG d f (i + 1) : ℤ) = mcmullenG d f (i + 1) - mcmullenG d f i := by
  rw [billeraLeeG_succ, Int.toNat_of_nonneg]; have := hf.mono i hi; omega

/-- Partial sums of `billeraLeeG` recover `mcmullenG d f i` for `i ≤ d / 2`. -/
theorem sum_billeraLeeG_eq_mcmullenG {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    {i : ℕ} (hi : i ≤ d / 2) :
    (∑ j ∈ range (i + 1), (billeraLeeG d f j : ℤ)) = mcmullenG d f i := by
  induction i with
  | zero => simp [hf.g_zero_eq_one]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih (by omega), billeraLeeG_succ_intCast hf (by omega)]; ring

/-- Macaulay growth on `billeraLeeG`: for `1 ≤ i < d / 2`,
`billeraLeeG d f (i + 1) ≤ Nat.macaulayUpper i (billeraLeeG d f i)`. -/
theorem billeraLeeG_le_macaulayUpper {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    {i : ℕ} (h1 : 1 ≤ i) (hi : i < d / 2) :
    billeraLeeG d f (i + 1) ≤ Nat.macaulayUpper i (billeraLeeG d f i) := by
  have hm := hf.macaulay i h1 hi
  have hcast := billeraLeeG_succ_intCast hf hi
  have hprev : billeraLeeG d f i = (mcmullenG d f i - mcmullenG d f (i - 1)).toNat := by
    rw [billeraLeeG_def, ite_eq_right_iff.mpr (by omega)]
  rw [← hprev] at hm; omega

/-- Binomial upper bound: when `1 ≤ billeraLeeG d f 1`, every `i ≤ d / 2` satisfies
`billeraLeeG d f i ≤ (billeraLeeG d f 1 - 1 + i).choose i`. -/
theorem billeraLeeG_le_choose {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    (hg1 : 1 ≤ billeraLeeG d f 1) {i : ℕ} (hi : i ≤ d / 2) :
    billeraLeeG d f i ≤ (billeraLeeG d f 1 - 1 + i).choose i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rcases i with _ | i'
    · simp only [zero_add, Nat.choose_one_right]; omega
    · have hle := billeraLeeG_le_macaulayUpper hf (by omega : 1 ≤ i' + 1) (by omega)
      have hmono := Nat.macaulayUpper_mono (i' + 1) (ih (by omega))
      have hch := Nat.macaulayUpper_choose (d := i' + 1)
        (m := billeraLeeG d f 1 - 1 + (i' + 1)) (by omega) (by omega)
      rw [show billeraLeeG d f 1 - 1 + (i' + 1) + 1 = billeraLeeG d f 1 - 1 + (i' + 2)
        by omega] at hch
      exact hle.trans (hmono.trans hch.le)

/-- Simplex collapse: when `billeraLeeG d f 1 = 0`, all higher entries vanish for
`1 ≤ i ≤ d / 2`. -/
theorem billeraLeeG_eq_zero_of_g1_eq_zero {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    (hg1 : billeraLeeG d f 1 = 0) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ d / 2) :
    billeraLeeG d f i = 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases i with _ | i'
    · exact hg1
    · have hle := billeraLeeG_le_macaulayUpper hf (by omega : 1 ≤ i' + 1) (by omega)
      rw [ih (by omega) (by omega), Nat.macaulayUpper_zero_right] at hle; omega

/-- Lexicographic order ideal in `m` variables of degree at most `k` with slice sizes `g`. -/
noncomputable def lexOrderIdeal : (m k : ℕ) → (ℕ → ℕ) → Finset (Fin m →₀ ℕ)
  | 0, _, _ => {0}
  | r + 1, k, g => (range (k + 1)).biUnion fun i ↦ MvPolynomial.lexSeg r i (g i)

/-- The canonical Macaulay order ideal attached to `(d, f)` on `Fin (billeraLeeG d f 1) →₀ ℕ`. -/
noncomputable def billeraLeeOrderIdeal (d : ℕ) (f : ℕ → ℤ) :
    Finset (Fin (billeraLeeG d f 1) →₀ ℕ) :=
  lexOrderIdeal (billeraLeeG d f 1) (d / 2) (billeraLeeG d f)

/-- Definitional unfolding of `CombPolytope.billeraLeeOrderIdeal`. -/
theorem billeraLeeOrderIdeal_def (d : ℕ) (f : ℕ → ℤ) :
    billeraLeeOrderIdeal d f = lexOrderIdeal (billeraLeeG d f 1) (d / 2) (billeraLeeG d f) := by
  rfl

private lemma lexSeg_mono_right {r i c₁ c₂ : ℕ} (h12 : c₁ ≤ c₂)
    (hc₂ : c₂ ≤ (r + i).choose i) :
    MvPolynomial.lexSeg r i c₁ ⊆ MvPolynomial.lexSeg r i c₂ := by
  have h := MvPolynomial.lexSeg_inter_lexSeg r i c₁ c₂ (h12.trans hc₂) hc₂
  rw [Nat.min_eq_left h12] at h; rw [← h]; exact Finset.inter_subset_right

private lemma zero_mem_lexOrderIdeal {m k : ℕ} {g : ℕ → ℕ} (hg0 : g 0 = 1) :
    (0 : Fin m →₀ ℕ) ∈ lexOrderIdeal m k g := by
  cases m with
  | zero => simp [lexOrderIdeal]
  | succ r =>
    simp only [lexOrderIdeal, mem_biUnion, mem_range]
    refine ⟨0, Nat.succ_pos k, ?_⟩
    have hprops := MvPolynomial.lexSeg_props r 0 (g 0) (by simp [hg0])
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [hprops.2.1, hg0])
    have hx0 : x = 0 := by
      have hdeg := MvPolynomial.mem_monomialExpFinset.mp (hprops.1 (hx ▸ mem_singleton_self x))
      rw [degree_eq_sum_univ] at hdeg
      ext j; exact Finset.sum_eq_zero_iff.mp hdeg j (mem_univ j)
    rw [hx, hx0]; exact mem_singleton_self 0

/-- The zero exponent vector belongs to `billeraLeeOrderIdeal d f`. -/
theorem zero_mem_billeraLeeOrderIdeal (d : ℕ) (f : ℕ → ℤ) :
    (0 : Fin (billeraLeeG d f 1) →₀ ℕ) ∈ billeraLeeOrderIdeal d f :=
  zero_mem_lexOrderIdeal (billeraLeeG_zero d f)

private lemma mem_lexOrderIdeal_succ_iff {r k : ℕ} {g : ℕ → ℕ}
    (hg : ∀ i ≤ k, g i ≤ (r + i).choose i) {e : Fin (r + 1) →₀ ℕ} :
    e ∈ lexOrderIdeal (r + 1) k g ↔
      e.degree ≤ k ∧ e ∈ MvPolynomial.lexSeg r e.degree (g e.degree) := by
  simp only [lexOrderIdeal, mem_biUnion, mem_range]
  constructor
  · rintro ⟨i, hi, hei⟩
    have hsub := (MvPolynomial.lexSeg_props r i (g i) (hg i (by omega))).1 hei
    have hdeg : e.degree = i := MvPolynomial.mem_monomialExpFinset.mp hsub
    subst hdeg; exact ⟨by omega, hei⟩
  · rintro ⟨hdeg, hei⟩; exact ⟨e.degree, by omega, hei⟩

/-- Every exponent vector in `billeraLeeOrderIdeal d f` has total degree at most `d / 2`. -/
theorem degree_le_of_mem_billeraLeeOrderIdeal {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    {e : Fin (billeraLeeG d f 1) →₀ ℕ} (he : e ∈ billeraLeeOrderIdeal d f) :
    e.degree ≤ d / 2 := by
  rw [billeraLeeOrderIdeal_def] at he
  generalize hm : billeraLeeG d f 1 = m at e he
  cases m with
  | zero =>
    simp only [lexOrderIdeal, mem_singleton] at he
    subst he; simp
  | succ r =>
    have hgb : ∀ i ≤ d / 2, billeraLeeG d f i ≤ (r + i).choose i := fun i hi ↦ by
      have h := billeraLeeG_le_choose hf (by omega) hi
      rw [hm] at h; simpa using h
    rw [mem_lexOrderIdeal_succ_iff hgb] at he
    exact he.1

/-- `billeraLeeOrderIdeal d f` is downward closed under coordinate decrements. -/
theorem billeraLeeOrderIdeal_downward_closed {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    {e : Fin (billeraLeeG d f 1) →₀ ℕ} (he : e ∈ billeraLeeOrderIdeal d f)
    (j : Fin (billeraLeeG d f 1)) (hj : 1 ≤ e j) :
    e - Finsupp.single j 1 ∈ billeraLeeOrderIdeal d f := by
  rw [billeraLeeOrderIdeal_def] at he ⊢
  generalize hm : billeraLeeG d f 1 = m at e he j hj ⊢
  cases m with
  | zero => exact j.elim0
  | succ r =>
    have hgb : ∀ i ≤ d / 2, billeraLeeG d f i ≤ (r + i).choose i := fun i hi ↦ by
      have h := billeraLeeG_le_choose hf (by omega) hi
      rw [hm] at h; simpa using h
    obtain ⟨hdeg, heseg⟩ := (mem_lexOrderIdeal_succ_iff hgb).mp he
    have hdeg_pos : 1 ≤ e.degree := by
      rw [degree_eq_sum_univ]
      exact hj.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j))
    have hdeg_sub := degree_tsub_single hj
    rcases eq_or_lt_of_le hdeg_pos with hd1 | hd2
    · have hzero : e - Finsupp.single j 1 = 0 := by
        rw [degree_eq_sum_univ, ← hd1, Nat.sub_self] at hdeg_sub
        ext a; exact Finset.sum_eq_zero_iff.mp hdeg_sub a (mem_univ a)
      rw [hzero]; exact zero_mem_lexOrderIdeal (billeraLeeG_zero d f)
    · set i' := e.degree - 1
      have hi'_eq : i' + 1 = e.degree := by omega
      have hmac := billeraLeeG_le_macaulayUpper hf (by omega : 1 ≤ i') (by omega : i' < d / 2)
      have hexp := MvPolynomial.expDownExt_lexSeg r i' (billeraLeeG d f i')
        (by omega) (hgb i' (by omega))
      have he_up : e ∈ MvPolynomial.lexSeg r (i' + 1)
          (Nat.macaulayUpper i' (billeraLeeG d f i')) := by
        rw [← hi'_eq] at heseg
        exact lexSeg_mono_right hmac hexp.1 heseg
      rw [← hexp.2, MvPolynomial.mem_expDownExt] at he_up
      exact (mem_lexOrderIdeal_succ_iff hgb).mpr ⟨by omega, by rw [hdeg_sub]; exact he_up.2 j hj⟩

/-- Downward closure of `billeraLeeOrderIdeal d f` under coordinatewise `≤`. -/
theorem billeraLeeOrderIdeal_of_le {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    {e₁ e₂ : Fin (billeraLeeG d f 1) →₀ ℕ} (hle : e₁ ≤ e₂)
    (he₂ : e₂ ∈ billeraLeeOrderIdeal d f) : e₁ ∈ billeraLeeOrderIdeal d f := by
  induction hdiff : e₂.degree - e₁.degree generalizing e₂ with
  | zero =>
    have hdeg : e₁.degree ≤ e₂.degree := by
      rw [degree_eq_sum_univ, degree_eq_sum_univ]; exact Finset.sum_le_sum fun a _ ↦ hle a
    have heq : e₁ = e₂ := by
      have hsub : ∑ a : Fin (billeraLeeG d f 1), (e₂ a - e₁ a) = 0 := by
        have h1 := Finset.sum_add_distrib (s := Finset.univ)
          (f := fun a : Fin (billeraLeeG d f 1) ↦ e₁ a)
          (g := fun a : Fin (billeraLeeG d f 1) ↦ e₂ a - e₁ a)
        have h2 : ∑ a : Fin (billeraLeeG d f 1), (e₁ a + (e₂ a - e₁ a)) = ∑ a, e₂ a :=
          Finset.sum_congr rfl fun a _ ↦ Nat.add_sub_of_le (hle a)
        rw [h2, ← degree_eq_sum_univ e₁, ← degree_eq_sum_univ e₂] at h1; omega
      ext a; have := Finset.sum_eq_zero_iff.mp hsub a (mem_univ a); have := hle a; omega
    exact heq ▸ he₂
  | succ t ih =>
    have hex : ∃ j : Fin (billeraLeeG d f 1), e₁ j < e₂ j := by
      by_contra h; push Not at h
      have : e₂.degree ≤ e₁.degree := by
        rw [degree_eq_sum_univ, degree_eq_sum_univ]; exact Finset.sum_le_sum fun a _ ↦ h a
      omega
    obtain ⟨j, hj⟩ := hex
    have hj1 : 1 ≤ e₂ j := by omega
    have hle' : e₁ ≤ e₂ - Finsupp.single j 1 := fun a ↦ by
      simp only [Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · simpa using hle a
    exact ih hle' (billeraLeeOrderIdeal_downward_closed hf he₂ j hj1)
      (by rw [degree_tsub_single hj1]; omega)

/-- Within each fixed degree, `billeraLeeOrderIdeal d f` is downward closed in `toLex`. -/
theorem billeraLeeOrderIdeal_lex_downward {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    {e₁ e₂ : Fin (billeraLeeG d f 1) →₀ ℕ} (hdeg : e₁.degree = e₂.degree)
    (he₂ : e₂ ∈ billeraLeeOrderIdeal d f) (hlex : toLex e₁ ≤ toLex e₂) :
    e₁ ∈ billeraLeeOrderIdeal d f := by
  rw [billeraLeeOrderIdeal_def] at he₂ ⊢
  generalize hm : billeraLeeG d f 1 = m at e₁ e₂ hdeg he₂ hlex ⊢
  cases m with
  | zero =>
    have h0 : e₁ = 0 := by ext j; exact j.elim0
    rw [h0]; exact mem_singleton_self 0
  | succ r =>
    have hgb : ∀ i ≤ d / 2, billeraLeeG d f i ≤ (r + i).choose i := fun i hi ↦ by
      have h := billeraLeeG_le_choose hf (by omega) hi
      rw [hm] at h; simpa using h
    obtain ⟨hdeg₂, he₂seg⟩ := (mem_lexOrderIdeal_succ_iff hgb).mp he₂
    have hprops := MvPolynomial.lexSeg_props r e₂.degree (billeraLeeG d f e₂.degree)
      (hgb e₂.degree hdeg₂)
    exact (mem_lexOrderIdeal_succ_iff hgb).mpr
      ⟨hdeg ▸ hdeg₂,
        hdeg ▸ hprops.2.2 e₁ (MvPolynomial.mem_monomialExpFinset.mpr hdeg) e₂ he₂seg hlex⟩

/-- Exact degree-slice cardinality: for every `i ≤ d / 2`, the number of degree-`i` exponent
vectors in `billeraLeeOrderIdeal d f` equals `billeraLeeG d f i`. -/
theorem card_filter_degree_billeraLeeOrderIdeal {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    {i : ℕ} (hi : i ≤ d / 2) :
    ((billeraLeeOrderIdeal d f).filter fun e ↦ e.degree = i).card = billeraLeeG d f i := by
  rw [billeraLeeOrderIdeal_def]
  generalize hm : billeraLeeG d f 1 = m
  cases m with
  | zero =>
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp only [lexOrderIdeal, filter_singleton, map_zero, ↓reduceIte, card_singleton,
        billeraLeeG_zero]
    · rw [billeraLeeG_eq_zero_of_g1_eq_zero hf hm hi_pos hi]
      simp only [lexOrderIdeal, filter_singleton, map_zero, hi_pos.ne, ↓reduceIte, card_empty]
  | succ r =>
    have hgb : ∀ j ≤ d / 2, billeraLeeG d f j ≤ (r + j).choose j := fun j hj ↦ by
      have h := billeraLeeG_le_choose hf (by omega) hj
      rw [hm] at h; simpa using h
    have heq : (lexOrderIdeal (r + 1) (d / 2) (billeraLeeG d f)).filter (fun e ↦ e.degree = i) =
        MvPolynomial.lexSeg r i (billeraLeeG d f i) := by
      ext e; rw [mem_filter, mem_lexOrderIdeal_succ_iff hgb]
      refine ⟨fun ⟨⟨_, hseg⟩, hdeg⟩ ↦ hdeg ▸ hseg, fun hseg ↦ ?_⟩
      have hdeg : e.degree = i := MvPolynomial.mem_monomialExpFinset.mp
        ((MvPolynomial.lexSeg_props r i (billeraLeeG d f i) (hgb i hi)).1 hseg)
      exact ⟨⟨hdeg ▸ hi, hdeg ▸ hseg⟩, hdeg⟩
    rw [heq, (MvPolynomial.lexSeg_props r i (billeraLeeG d f i) (hgb i hi)).2.1]

end OrderIdeal

/-! ### 2. Gale's evenness condition, Billera--Lee facet embedding, and supporting hyperplanes -/

section GaleEmbedding

/-- Gale's evenness condition on a subset `F` of `Fin m`: between any two elements `u < v`
outside `F`, the number of elements of `F` strictly between `u` and `v` is even. -/
def IsGaleEvenSubset {m : ℕ} (F : Finset (Fin m)) : Prop :=
  ∀ u ∈ Fᶜ, ∀ v ∈ Fᶜ, u < v → Even ((F.filter fun k ↦ u < k ∧ k < v).card)

/-- Definitional unfolding of `CombPolytope.IsGaleEvenSubset`. -/
theorem isGaleEvenSubset_def {m : ℕ} (F : Finset (Fin m)) :
    IsGaleEvenSubset F =
      (∀ u ∈ Fᶜ, ∀ v ∈ Fᶜ, u < v → Even ((F.filter fun k ↦ u < k ∧ k < v).card)) := by
  rfl

/-- Characterization of `CombPolytope.IsGaleEvenSubset`. -/
theorem isGaleEvenSubset_iff {m : ℕ} {F : Finset (Fin m)} :
    IsGaleEvenSubset F ↔
      ∀ u ∈ Fᶜ, ∀ v ∈ Fᶜ, u < v → Even ((F.filter fun k ↦ u < k ∧ k < v).card) := by
  rfl

/-- Prefix sum `∑ b ≤ a, e b` of an exponent vector `e : Fin m →₀ ℕ` up to coordinate `a`. -/
def billeraLeePrefixSum {m : ℕ} (e : Fin m →₀ ℕ) (a : Fin m) : ℕ :=
  ∑ b ∈ Finset.univ.filter (· ≤ a), e b

/-- Definitional unfolding of `CombPolytope.billeraLeePrefixSum`. -/
theorem billeraLeePrefixSum_def {m : ℕ} (e : Fin m →₀ ℕ) (a : Fin m) :
    billeraLeePrefixSum e a = ∑ b ∈ Finset.univ.filter (· ≤ a), e b := by rfl

/-- `billeraLeePrefixSum e` is monotone in the coordinate `a`. -/
theorem monotone_billeraLeePrefixSum {m : ℕ} (e : Fin m →₀ ℕ) :
    Monotone (billeraLeePrefixSum e) :=
  fun _ _ hab ↦ Finset.sum_le_sum_of_subset fun c hc ↦
    mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2.trans hab⟩

/-- Every prefix sum `billeraLeePrefixSum e a` is bounded above by `e.degree`. -/
theorem billeraLeePrefixSum_le_degree {m : ℕ} (e : Fin m →₀ ℕ) (a : Fin m) :
    billeraLeePrefixSum e a ≤ e.degree := by
  rw [degree_eq_sum_univ]; exact Finset.sum_le_sum_of_subset (filter_subset _ _)

private lemma billeraLeePrefixSum_last {r : ℕ} (e : Fin (r + 1) →₀ ℕ) :
    billeraLeePrefixSum e (Fin.last r) = e.degree := by
  rw [degree_eq_sum_univ, billeraLeePrefixSum]; congr 1; ext b; simp [Fin.le_last]

private lemma fin_antitone_filter_iff {m : ℕ} {P : Fin m → Prop} [DecidablePred P]
    (hP : ∀ {a b : Fin m}, a ≤ b → P b → P a) (a : Fin m) :
    P a ↔ a.val < (Finset.univ.filter P).card := by
  constructor
  · intro ha
    have hsub : Finset.univ.filter (fun b : Fin m ↦ b.val < a.val + 1) ⊆ Finset.univ.filter P :=
      fun b hb ↦ mem_filter.mpr ⟨mem_univ b, hP (by have := (mem_filter.mp hb).2; omega) ha⟩
    have hle := (card_fin_lt (k := m) (c :=
      a.val + 1) a.isLt).symm.le.trans (Finset.card_le_card hsub)
    omega
  · intro hlt; by_contra hna
    have hsub : Finset.univ.filter P ⊆ Finset.univ.filter (fun b : Fin m ↦ b.val < a.val) :=
      fun b hb ↦ mem_filter.mpr ⟨mem_univ b, by
        by_contra hba; exact hna (hP (Fin.le_def.mpr (not_lt.mp hba)) (mem_filter.mp hb).2)⟩
    have hle := (Finset.card_le_card hsub).trans (card_fin_lt (k := m) (c := a.val) a.isLt.le).le
    omega

/-- The weakly increasing rank sequence `q_j(e) ∈ {0, ..., m}` associated to an exponent vector
`e : Fin m →₀ ℕ`: `billeraLeeRank e j` counts coordinates `a : Fin m` whose prefix sum is `≤ j`. -/
def billeraLeeRank {m : ℕ} (e : Fin m →₀ ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin m ↦ billeraLeePrefixSum e a ≤ j).card

/-- Definitional unfolding of `CombPolytope.billeraLeeRank`. -/
theorem billeraLeeRank_def {m : ℕ} (e : Fin m →₀ ℕ) (j : ℕ) :
    billeraLeeRank e j =
      (Finset.univ.filter fun a : Fin m ↦ billeraLeePrefixSum e a ≤ j).card := by rfl

/-- `billeraLeeRank e j` is bounded above by `m`. -/
theorem billeraLeeRank_le {m : ℕ} (e : Fin m →₀ ℕ) (j : ℕ) : billeraLeeRank e j ≤ m :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- `billeraLeeRank e` is monotone in `j`. -/
theorem monotone_billeraLeeRank {m : ℕ} (e : Fin m →₀ ℕ) : Monotone (billeraLeeRank e) :=
  fun _ _ hij ↦ Finset.card_le_card fun a ha ↦
    mem_filter.mpr ⟨mem_univ a, (mem_filter.mp ha).2.trans hij⟩

/-- Galois connection between prefix sums and the rank sequence:
`billeraLeePrefixSum e a ≤ j ↔ a.val < billeraLeeRank e j`. -/
theorem billeraLeePrefixSum_le_iff_lt_billeraLeeRank {m : ℕ} (e : Fin m →₀ ℕ) (a : Fin m)
    (j : ℕ) :
    billeraLeePrefixSum e a ≤ j ↔ a.val < billeraLeeRank e j :=
  fin_antitone_filter_iff (fun hle h ↦ (monotone_billeraLeePrefixSum e hle).trans h) a

/-- `billeraLeeRank e j = m` if and only if `e.degree ≤ j`. -/
theorem billeraLeeRank_eq_m_iff {m : ℕ} (e : Fin m →₀ ℕ) (j : ℕ) :
    billeraLeeRank e j = m ↔ e.degree ≤ j := by
  cases m with
  | zero =>
    have h0 : e = 0 := by ext a; exact a.elim0
    simp [billeraLeeRank, h0]
  | succ r =>
    have hle := billeraLeeRank_le e j
    rw [← billeraLeePrefixSum_last e, billeraLeePrefixSum_le_iff_lt_billeraLeeRank,
      Fin.val_last]; omega

/-- `billeraLeeRank e j < m` if and only if `j < e.degree`. -/
theorem billeraLeeRank_lt_m_iff {m : ℕ} (e : Fin m →₀ ℕ) (j : ℕ) :
    billeraLeeRank e j < m ↔ j < e.degree := by
  have := billeraLeeRank_le e j; have := billeraLeeRank_eq_m_iff e j; omega

/-- Exponent vector reconstructed from a rank sequence `q : Fin k → ℕ` by counting occurrences of
each coordinate `a : Fin m`. -/
noncomputable def billeraLeeRankToExp {m k : ℕ} (q : Fin k → ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun a : Fin m ↦
    (Finset.univ.filter fun j : Fin k ↦ q j = a.val).card

/-- Coordinate evaluation of `CombPolytope.billeraLeeRankToExp`. -/
theorem billeraLeeRankToExp_apply {m k : ℕ} (q : Fin k → ℕ) (a : Fin m) :
    billeraLeeRankToExp q a = (Finset.univ.filter fun j : Fin k ↦ q j = a.val).card := by
  simp [billeraLeeRankToExp]

private lemma billeraLeePrefixSum_rankToExp {m k : ℕ} (q : Fin k → ℕ) (a : Fin m) :
    billeraLeePrefixSum (billeraLeeRankToExp q) a =
      (Finset.univ.filter fun j : Fin k ↦ q j ≤ a.val).card := by
  rw [billeraLeePrefixSum]; simp_rw [billeraLeeRankToExp_apply]; rw [← Finset.card_biUnion]
  · congr 1; ext j; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨b, hba, hqb⟩ ↦ hqb ▸ hba, fun hqa ↦ ⟨⟨q j, lt_of_le_of_lt hqa a.isLt⟩, hqa, rfl⟩⟩
  · intro b₁ _ b₂ _ hne _ hs₁ hs₂ j hj
    exact False.elim
      (hne (Fin.ext ((mem_filter.mp (hs₁ hj)).2.symm.trans (mem_filter.mp (hs₂ hj)).2)))

/-- The degree of `billeraLeeRankToExp q` equals the number of indices `j : Fin k` with
`q j < m`. -/
theorem degree_billeraLeeRankToExp {m k : ℕ} (q : Fin k → ℕ) :
    (billeraLeeRankToExp (m := m) q).degree =
      (Finset.univ.filter fun j : Fin k ↦ q j < m).card := by
  rw [degree_eq_sum_univ]; simp_rw [billeraLeeRankToExp_apply]; rw [← Finset.card_biUnion]
  · congr 1; ext j; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨a, hqa⟩ ↦ hqa ▸ a.isLt, fun hqm ↦ ⟨⟨q j, hqm⟩, rfl⟩⟩
  · intro b₁ _ b₂ _ hne _ hs₁ hs₂ j hj
    exact False.elim
      (hne (Fin.ext ((mem_filter.mp (hs₁ hj)).2.symm.trans (mem_filter.mp (hs₂ hj)).2)))

/-- The degree of `billeraLeeRankToExp q` is at most `k`. -/
theorem degree_billeraLeeRankToExp_le {m k : ℕ} (q : Fin k → ℕ) :
    (billeraLeeRankToExp (m := m) q).degree ≤ k := by
  rw [degree_billeraLeeRankToExp]; exact (Finset.card_filter_le _ _).trans (by simp)

/-- Taking `billeraLeeRank` of `billeraLeeRankToExp q` recovers `q` for any monotone `q ≤ m`. -/
theorem billeraLeeRank_billeraLeeRankToExp {m k : ℕ} {q : Fin k → ℕ}
    (hq_mono : Monotone q) (hq_le : ∀ j : Fin k, q j ≤ m) (j : Fin k) :
    billeraLeeRank (billeraLeeRankToExp (m := m) q) j.val = q j := by
  have hiff : ∀ a : Fin m,
      a.val < billeraLeeRank (billeraLeeRankToExp (m := m) q) j.val ↔ a.val < q j := fun a ↦ by
    rw [← billeraLeePrefixSum_le_iff_lt_billeraLeeRank, billeraLeePrefixSum_rankToExp]
    have h := (fin_antitone_filter_iff (P := fun r : Fin k ↦ q r ≤ a.val)
      (fun hle h' ↦ (hq_mono hle).trans h') j).symm
    omega
  have h1 := billeraLeeRank_le (billeraLeeRankToExp (m := m) q) j.val; have h2 := hq_le j
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl _
      ((hiff ⟨billeraLeeRank (billeraLeeRankToExp (m := m) q) j.val, lt_of_lt_of_le hlt h2⟩).mpr
        hlt)
  · exact lt_irrefl _ ((hiff ⟨q j, lt_of_lt_of_le hgt h1⟩).mp hgt)

/-- Applying `billeraLeeRankToExp` to the rank sequence of `e` recovers `e` whenever
`e.degree ≤ k`. -/
theorem billeraLeeRankToExp_billeraLeeRank {m k : ℕ} {e : Fin m →₀ ℕ} (he : e.degree ≤ k) :
    billeraLeeRankToExp (fun j : Fin k ↦ billeraLeeRank e j.val) = e := by
  ext a; rw [billeraLeeRankToExp_apply]
  let lo := ∑ b ∈ Finset.univ.filter (· < a), e b
  let hi := billeraLeePrefixSum e a
  have hhi_eq : hi = lo + e a := by
    have hpart : Finset.univ.filter (· ≤ a) = insert a (Finset.univ.filter (· < a)) := by
      ext b; simp [le_iff_eq_or_lt]
    rw [show hi = ∑ b ∈ Finset.univ.filter (· ≤ a), e b from rfl, hpart,
      Finset.sum_insert (by simp), add_comm]
  have hhi_le : hi ≤ k := (billeraLeePrefixSum_le_degree e a).trans he
  have hlo_iff : ∀ j : ℕ, lo ≤ j ↔ a.val ≤ billeraLeeRank e j := fun j ↦ by
    cases ha0 : a.val with
    | zero =>
      have : lo = 0 := Finset.sum_eq_zero fun b hb ↦ by have := (mem_filter.mp hb).2; omega
      simp [this]
    | succ a' =>
      let prev : Fin m := ⟨a', by omega⟩
      have hfilt : Finset.univ.filter (· < a) = Finset.univ.filter (· ≤ prev) := by
        ext b; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def, prev]; omega
      rw [show lo = billeraLeePrefixSum e prev by simp [lo, billeraLeePrefixSum, hfilt],
        billeraLeePrefixSum_le_iff_lt_billeraLeeRank]; simp only [prev]; omega
  have hhi_iff : ∀ j : ℕ, j < hi ↔ billeraLeeRank e j ≤ a.val := fun j ↦ by
    have := billeraLeePrefixSum_le_iff_lt_billeraLeeRank e a j; omega
  have hmap : (Finset.univ.filter fun j : Fin k ↦ billeraLeeRank e j.val = a.val).map
      ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico lo hi := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_Ico]
    refine ⟨fun ⟨j, hj, h⟩ ↦ h ▸ ⟨(hlo_iff j.val).mpr hj.ge, (hhi_iff j.val).mpr hj.le⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨⟨x, lt_of_lt_of_le hx2 hhi_le⟩, ?_, rfl⟩⟩
    dsimp only
    have := (hlo_iff x).mp hx1; have := (hhi_iff x).mp hx2; omega
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Nat.card_Ico, hhi_eq]; omega

/-- Left vertex index `p_j(e) = q_j(e) + 2 j + (d % 2)` of the `j`-th consecutive pair in the
Billera--Lee facet associated to `e : Fin m →₀ ℕ`. -/
def billeraLeePairLeft (d m : ℕ) (e : Fin m →₀ ℕ) (j : ℕ) : ℕ :=
  billeraLeeRank e j + 2 * j + d % 2

/-- Definitional unfolding of `CombPolytope.billeraLeePairLeft`. -/
theorem billeraLeePairLeft_def (d m : ℕ) (e : Fin m →₀ ℕ) (j : ℕ) :
    billeraLeePairLeft d m e j = billeraLeeRank e j + 2 * j + d % 2 := by rfl

/-- The right endpoint index `billeraLeePairLeft d m e j + 1` is strictly less than `m + d`. -/
theorem billeraLeePairLeft_succ_lt (d m : ℕ) (e : Fin m →₀ ℕ) (j : Fin (d / 2)) :
    billeraLeePairLeft d m e j.val + 1 < m + d := by
  have := billeraLeeRank_le e j.val; have := j.isLt; rw [billeraLeePairLeft_def]; omega

private def billeraLeePair (d m : ℕ) (e : Fin m →₀ ℕ) (j : Fin (d / 2)) :
    Finset (Fin (m + d + 1)) :=
  {⟨billeraLeePairLeft d m e j.val,
      Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_of_lt (billeraLeePairLeft_succ_lt d m e j))⟩,
   ⟨billeraLeePairLeft d m e j.val + 1,
      Nat.lt_succ_of_lt (billeraLeePairLeft_succ_lt d m e j)⟩}

private lemma card_billeraLeePair (d m : ℕ) (e : Fin m →₀ ℕ) (j : Fin (d / 2)) :
    (billeraLeePair d m e j).card = 2 := by
  refine Finset.card_pair fun h ↦ ?_
  have := congrArg Fin.val h; dsimp at this; omega

private lemma pairwiseDisjoint_billeraLeePair (d m : ℕ) (e : Fin m →₀ ℕ)
    (J : Finset (Fin (d / 2))) :
    (J : Set (Fin (d / 2))).PairwiseDisjoint (billeraLeePair d m e) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [billeraLeePair, mem_insert, mem_singleton, Fin.ext_iff,
    billeraLeePairLeft_def] at hx₁ hx₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := monotone_billeraLeeRank e hlt.le; omega
  · have := monotone_billeraLeeRank e hgt.le; omega

/-- The Billera--Lee `(d + 1)`-element facet subset of `Fin (m + d + 1)` attached to an exponent
vector `e : Fin m →₀ ℕ`: `d / 2` disjoint consecutive pairs `{p_j(e), p_j(e) + 1}` together with
`Fin.last (m + d)` (and `0` when `d` is odd). -/
def billeraLeeFacet (d m : ℕ) (e : Fin m →₀ ℕ) : Finset (Fin (m + d + 1)) :=
  (Finset.univ.biUnion (billeraLeePair d m e)) ∪
    ({Fin.last (m + d)} ∪ if d % 2 = 1 then {0} else ∅)

/-- Membership characterization for `CombPolytope.billeraLeeFacet`. -/
theorem mem_billeraLeeFacet_iff {d m : ℕ} {e : Fin m →₀ ℕ} {x : Fin (m + d + 1)} :
    x ∈ billeraLeeFacet d m e ↔
      (∃ j : Fin (d / 2), x.val = billeraLeePairLeft d m e j.val ∨
        x.val = billeraLeePairLeft d m e j.val + 1) ∨
      x.val = m + d ∨ (d % 2 = 1 ∧ x.val = 0) := by
  simp only [billeraLeeFacet, billeraLeePair, mem_union, mem_biUnion, mem_univ, true_and,
    mem_insert, mem_singleton, Fin.ext_iff, Fin.val_last]
  split_ifs with hodd <;> simp [hodd]

/-- Every Billera--Lee facet has cardinality `d + 1`. -/
theorem card_billeraLeeFacet (d m : ℕ) (e : Fin m →₀ ℕ) :
    (billeraLeeFacet d m e).card = d + 1 := by
  let P := Finset.univ.biUnion (billeraLeePair d m e)
  let B : Finset (Fin (m + d + 1)) := {Fin.last (m + d)} ∪ if d % 2 = 1 then {0} else ∅
  change (P ∪ B).card = d + 1
  have hdisjPB : Disjoint P B := by
    rw [Finset.disjoint_left]; intro x hxP hxB
    simp only [P, billeraLeePair, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton,
      Fin.ext_iff] at hxP
    obtain ⟨j, hxj⟩ := hxP
    have hlt := billeraLeePairLeft_succ_lt d m e j
    simp only [B, mem_union, mem_singleton] at hxB
    rcases hxB with rfl | hx0
    · simp only [Fin.val_last] at hxj; omega
    · split_ifs at hx0 with hodd
      · rw [mem_singleton.mp hx0] at hxj; simp only [Fin.val_zero, billeraLeePairLeft_def] at hxj
        omega
      · exact absurd hx0 (notMem_empty _)
  have hcardP : P.card = 2 * (d / 2) := by
    rw [Finset.card_biUnion (pairwiseDisjoint_billeraLeePair d m e Finset.univ)]
    simp [card_billeraLeePair, mul_comm]
  have hcardB : B.card = 1 + d % 2 := by
    dsimp only [B]; split_ifs with hodd
    · rw [Finset.card_union_of_disjoint]
      · simp [hodd]
      · rw [Finset.disjoint_singleton]; intro h
        have := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at this; omega
    · have : d % 2 = 0 := by omega
      simp [this]
  rw [Finset.card_union_of_disjoint hdisjPB, hcardP, hcardB]; omega

/-- Every Billera--Lee facet is Gale-even (`CombPolytope.IsGaleEvenSubset`). -/
theorem isGaleEvenSubset_billeraLeeFacet (d m : ℕ) (e : Fin m →₀ ℕ) :
    IsGaleEvenSubset (billeraLeeFacet d m e) := by
  rw [isGaleEvenSubset_iff]; intro u hu v hv huv; rw [mem_compl] at hu hv
  let J : Finset (Fin (d / 2)) :=
    Finset.univ.filter fun j ↦ u.val < billeraLeePairLeft d m e j.val ∧
      billeraLeePairLeft d m e j.val + 1 < v.val
  have hpart : (billeraLeeFacet d m e).filter (fun k ↦ u < k ∧ k < v) =
      J.biUnion (billeraLeePair d m e) := by
    ext x
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, billeraLeePair, mem_insert,
      mem_singleton, Fin.ext_iff, Fin.lt_def, J]
    constructor
    · rintro ⟨hxF, hux, hxv⟩
      rcases mem_billeraLeeFacet_iff.mp hxF with ⟨j, hxj⟩ | hlast | ⟨_, hx0⟩
      · refine ⟨j, ⟨?_, ?_⟩, hxj⟩
        · by_contra hle
          exact hu (mem_billeraLeeFacet_iff.mpr (Or.inl ⟨j, Or.inl (by omega)⟩))
        · by_contra hle
          exact hv (mem_billeraLeeFacet_iff.mpr (Or.inl ⟨j, Or.inr (by omega)⟩))
      · have := v.isLt; omega
      · omega
    · rintro ⟨j, ⟨huj, hjv⟩, hxj⟩
      exact ⟨mem_billeraLeeFacet_iff.mpr (Or.inl ⟨j, hxj⟩), by omega, by omega⟩
  rw [hpart, Finset.card_biUnion (pairwiseDisjoint_billeraLeePair d m e J)]
  simp only [card_billeraLeePair, Finset.sum_const, smul_eq_mul]
  exact ⟨J.card, by ring⟩

private lemma neg_one_pow_filter_gt_eq_of_isGaleEvenSubset {n : ℕ} {F : Finset (Fin n)}
    (hgale : IsGaleEvenSubset F) {u v : Fin n} (hu : u ∉ F) (hv : v ∉ F) :
    (-1 : ℝ) ^ (F.filter (u < ·)).card = (-1 : ℝ) ^ (F.filter (v < ·)).card := by
  have hlt : ∀ {a b : Fin n}, a ∉ F → b ∉ F → a < b →
      (-1 : ℝ) ^ (F.filter (a < ·)).card = (-1 : ℝ) ^ (F.filter (b < ·)).card := by
    intro a b ha hb hab
    have hsplit : F.filter (a < ·) =
        (F.filter fun k ↦ a < k ∧ k < b) ∪ F.filter (b < ·) := by
      ext k; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hkF, hak⟩
        rcases lt_trichotomy k b with hkb | rfl | hbk
        · exact Or.inl ⟨hkF, hak, hkb⟩
        · exact absurd hkF hb
        · exact Or.inr ⟨hkF, hbk⟩
      · rintro (⟨hkF, hak, _⟩ | ⟨hkF, hbk⟩)
        · exact ⟨hkF, hak⟩
        · exact ⟨hkF, hab.trans hbk⟩
    have hdisj : Disjoint (F.filter fun k ↦ a < k ∧ k < b) (F.filter (b < ·)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (mem_filter.mp h1).2.2 (mem_filter.mp h2).2
    rw [hsplit, Finset.card_union_of_disjoint hdisj, pow_add]
    have hev := (isGaleEvenSubset_iff.mp hgale) a (mem_compl.mpr ha) b (mem_compl.mpr hb) hab
    rw [hev.neg_one_pow, one_mul]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact hlt hu hv huv
  · rfl
  · exact (hlt hv hu hvu).symm

private lemma sign_prod_sub_pos_of_notMem {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t)
    {F : Finset (Fin n)} {i : Fin n} (hi : i ∉ F) :
    0 < (-1 : ℝ) ^ (F.filter (i < ·)).card * ∏ k ∈ F, (t i - t k) := by
  have hsplit : F = F.filter (· < i) ∪ F.filter (i < ·) := by
    ext k; simp only [mem_union, mem_filter]
    constructor
    · intro hk
      rcases lt_trichotomy k i with hki | rfl | hik
      · exact Or.inl ⟨hk, hki⟩
      · exact absurd hk hi
      · exact Or.inr ⟨hk, hik⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hdisj : Disjoint (F.filter (· < i)) (F.filter (i < ·)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hprod : ∏ k ∈ F, (t i - t k) =
      (∏ k ∈ F.filter (· < i), (t i - t k)) * ∏ k ∈ F.filter (i < ·), (t i - t k) := by
    rw [← Finset.prod_union hdisj, ← hsplit]
  rw [hprod]
  have hneg : (-1 : ℝ) ^ (F.filter (i < ·)).card * ∏ k ∈ F.filter (i < ·), (t i - t k) =
      ∏ k ∈ F.filter (i < ·), (t k - t i) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ (F.filter (i < ·)).card), mul_assoc, hneg]
  refine mul_pos ?_ ?_
  · exact Finset.prod_pos fun k hk ↦ sub_pos.mpr (ht (mem_filter.mp hk).2)
  · exact Finset.prod_pos fun k hk ↦ sub_pos.mpr (ht (mem_filter.mp hk).2)

/-- **Gale supporting-hyperplane theorem on the moment curve**: for every strictly monotone
parameter sequence `t : Fin n → ℝ` and every Gale-even `(d + 1)`-element subset `F` of `Fin n`,
there exist a nonzero linear functional `a : Fin (d + 1) → ℝ` and scalar `c : ℝ` such that the
moment-curve points `γ(t i) = (t i, (t i)^2, ..., (t i)^(d + 1))` satisfy `⟨a, γ(t i)⟩ = c` for
all `i ∈ F` and `⟨a, γ(t i)⟩ < c` for all `i ∉ F`. -/
theorem exists_supportingHyperplane_momentCurve_of_isGaleEvenSubset {d n : ℕ}
    {t : Fin n → ℝ} (ht : StrictMono t) {F : Finset (Fin n)} (hcard : F.card = d + 1)
    (hgale : IsGaleEvenSubset F) :
    ∃ (a : Fin (d + 1) → ℝ) (c : ℝ),
      a ≠ 0 ∧
      (∀ i ∈ F, ∑ j : Fin (d + 1), a j * (t i) ^ (j.val + 1) = c) ∧
      (∀ i ∉ F, ∑ j : Fin (d + 1), a j * (t i) ^ (j.val + 1) < c) := by
  let P : Polynomial ℝ := ∏ k ∈ F, (Polynomial.X - Polynomial.C (t k))
  have hmonic : P.Monic :=
    Polynomial.monic_prod_of_monic F _ fun k _ ↦ Polynomial.monic_X_sub_C (t k)
  have hdeg : P.natDegree = d + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (t k)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, hcard]
  have hlead : P.coeff (d + 1) = 1 := by
    rw [← hdeg]; exact hmonic.coeff_natDegree
  have hs_ex : ∃ s : ℝ, s ≠ 0 ∧ ∀ i ∉ F, s * P.eval (t i) < 0 := by
    by_cases hex : ∃ u : Fin n, u ∉ F
    · obtain ⟨u₀, hu₀⟩ := hex
      refine ⟨-((-1 : ℝ) ^ (F.filter (u₀ < ·)).card), ?_, fun i hi ↦ ?_⟩
      · exact neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))
      · rw [neg_mul, neg_lt_zero,
          neg_one_pow_filter_gt_eq_of_isGaleEvenSubset hgale hu₀ hi]
        have heval : P.eval (t i) = ∏ k ∈ F, (t i - t k) := by
          simp [P, Polynomial.eval_prod]
        rw [heval]
        exact sign_prod_sub_pos_of_notMem ht hi
    · push Not at hex
      exact ⟨1, one_ne_zero, fun i hi ↦ absurd (hex i) hi⟩
  obtain ⟨s, hs_ne, hs_neg⟩ := hs_ex
  let a : Fin (d + 1) → ℝ := fun j ↦ s * P.coeff (j.val + 1)
  let c : ℝ := -(s * P.coeff 0)
  have hlin : ∀ x : ℝ, ∑ j : Fin (d + 1), a j * x ^ (j.val + 1) - c = s * P.eval x := by
    intro x
    have hev : P.eval x = ∑ r ∈ range (d + 2), P.coeff r * x ^ r :=
      Polynomial.eval_eq_sum_range' (p := P) (n := d + 2) (by omega) x
    rw [hev, Finset.sum_range_succ', pow_zero, mul_one, mul_add, Finset.mul_sum]
    have hsum : ∑ j : Fin (d + 1), a j * x ^ (j.val + 1) =
        ∑ r ∈ range (d + 1), s * (P.coeff (r + 1) * x ^ (r + 1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ s * P.coeff (r + 1) * x ^ (r + 1))]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum]; dsimp only [c]; ring
  refine ⟨a, c, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · intro ha0
    have hlast := congrFun ha0 (Fin.last d)
    simp only [a, Fin.val_last, hlead, mul_one, Pi.zero_apply] at hlast
    exact hs_ne hlast
  · have hzero : P.eval (t i) = 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero hi (sub_self (t i))
    have hl := hlin (t i)
    rw [hzero, mul_zero] at hl
    linarith
  · have hl := hlin (t i)
    have hlt := hs_neg i hi
    linarith

/-- **Moment-curve geometric realization of Billera--Lee facets**: for any `d`, `m`, strictly
monotone parameter sequence `t : Fin (m + d + 1) → ℝ`, and exponent vector `e : Fin m →₀ ℕ`,
there exist a nonzero linear functional `a : Fin (d + 1) → ℝ` and scalar `c : ℝ` exposing
`billeraLeeFacet d m e` as the exact supporting face on the `(d + 1)`-dimensional moment curve. -/
theorem exists_supportingHyperplane_momentCurve_billeraLeeFacet (d m : ℕ)
    {t : Fin (m + d + 1) → ℝ} (ht : StrictMono t) (e : Fin m →₀ ℕ) :
    ∃ (a : Fin (d + 1) → ℝ) (c : ℝ),
      a ≠ 0 ∧
      (∀ i ∈ billeraLeeFacet d m e, ∑ j : Fin (d + 1), a j * (t i) ^ (j.val + 1) = c) ∧
      (∀ i ∉ billeraLeeFacet d m e, ∑ j : Fin (d + 1), a j * (t i) ^ (j.val + 1) < c) :=
  exists_supportingHyperplane_momentCurve_of_isGaleEvenSubset ht
    (card_billeraLeeFacet d m e) (isGaleEvenSubset_billeraLeeFacet d m e)

/-- If every right pair-endpoint of `billeraLeeFacet d m e₁` belongs to `billeraLeeFacet d m e₂`,
then `billeraLeeRank e₁ j ≤ billeraLeeRank e₂ j ≤ billeraLeeRank e₁ j + 1` for every
`j : Fin (d / 2)`. -/
theorem billeraLeeRank_bounds_of_right_endpoints_mem {d m : ℕ} {e₁ e₂ : Fin m →₀ ℕ}
    (hmem : ∀ j : Fin (d / 2),
      (⟨billeraLeePairLeft d m e₁ j.val + 1,
        Nat.lt_succ_of_lt (billeraLeePairLeft_succ_lt d m e₁ j)⟩ : Fin (m + d + 1)) ∈
        billeraLeeFacet d m e₂) :
    ∀ j : Fin (d / 2),
      billeraLeeRank e₁ j.val ≤ billeraLeeRank e₂ j.val ∧
        billeraLeeRank e₂ j.val ≤ billeraLeeRank e₁ j.val + 1 := by
  have hupper : ∀ j : Fin (d / 2), billeraLeeRank e₂ j.val ≤ billeraLeeRank e₁ j.val + 1 := by
    by_contra hall; push Not at hall
    let S := Finset.univ.filter fun j : Fin (d / 2) ↦
      billeraLeeRank e₁ j.val + 2 ≤ billeraLeeRank e₂ j.val
    have hSne : S.Nonempty := let ⟨j, hj⟩ := hall; ⟨j, mem_filter.mpr ⟨mem_univ j, by omega⟩⟩
    let j := S.min' hSne
    have hj_bad : billeraLeeRank e₁ j.val + 2 ≤ billeraLeeRank e₂ j.val :=
      (mem_filter.mp (min'_mem S hSne)).2
    have hmin : ∀ r : Fin (d / 2), r < j →
        billeraLeeRank e₂ r.val ≤ billeraLeeRank e₁ r.val + 1 := fun r hr ↦ by
      by_contra h
      exact (not_lt.mpr (min'_le S r (mem_filter.mpr ⟨mem_univ r, by omega⟩))) hr
    have hlt := billeraLeePairLeft_succ_lt d m e₁ j
    rcases mem_billeraLeeFacet_iff.mp (hmem j) with ⟨r, hr⟩ | hlast | ⟨_, h0⟩
    · rcases le_or_gt j r with hjr | hrj
      · have := monotone_billeraLeeRank e₂ (Fin.le_def.mp hjr)
        have : j.val ≤ r.val := hjr; simp only [billeraLeePairLeft_def] at hr; omega
      · have := hmin r hrj; have := monotone_billeraLeeRank e₁ (Fin.le_def.mp hrj.le)
        have : r.val < j.val := hrj; simp only [billeraLeePairLeft_def] at hr; omega
    · dsimp at hlast; omega
    · dsimp [billeraLeePairLeft_def] at h0; omega
  have hlower : ∀ j : Fin (d / 2), billeraLeeRank e₁ j.val ≤ billeraLeeRank e₂ j.val := by
    by_contra hall; push Not at hall
    let S := Finset.univ.filter fun j : Fin (d / 2) ↦
      billeraLeeRank e₂ j.val < billeraLeeRank e₁ j.val
    have hSne : S.Nonempty := let ⟨j, hj⟩ := hall; ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
    let j := S.max' hSne
    have hj_bad : billeraLeeRank e₂ j.val < billeraLeeRank e₁ j.val :=
      (mem_filter.mp (max'_mem S hSne)).2
    have hmax : ∀ r : Fin (d / 2), j < r → billeraLeeRank e₁ r.val ≤ billeraLeeRank e₂ r.val :=
      fun r hr ↦ by
        by_contra h
        exact (not_lt.mpr (le_max' S r (mem_filter.mpr ⟨mem_univ r, by omega⟩))) hr
    have hlt := billeraLeePairLeft_succ_lt d m e₁ j
    rcases mem_billeraLeeFacet_iff.mp (hmem j) with ⟨r, hr⟩ | hlast | ⟨_, h0⟩
    · rcases le_or_gt r j with hrj | hjr
      · have := monotone_billeraLeeRank e₂ (Fin.le_def.mp hrj)
        have : r.val ≤ j.val := hrj; simp only [billeraLeePairLeft_def] at hr; omega
      · have := hmax r hjr; have := monotone_billeraLeeRank e₁ (Fin.le_def.mp hjr.le)
        have : j.val < r.val := hjr; simp only [billeraLeePairLeft_def] at hr; omega
    · dsimp at hlast; omega
    · dsimp [billeraLeePairLeft_def] at h0; omega
  exact fun j ↦ ⟨hlower j, hupper j⟩

/-- `billeraLeeFacet d m` is injective on exponent vectors of degree at most `d / 2`. -/
theorem billeraLeeFacet_injOn (d m : ℕ) :
    Set.InjOn (billeraLeeFacet d m) {e : Fin m →₀ ℕ | e.degree ≤ d / 2} := by
  intro e₁ he₁ e₂ he₂ heq
  have h12 := billeraLeeRank_bounds_of_right_endpoints_mem (d := d) (m := m) (e₁ := e₁) (e₂ := e₂)
    fun j ↦ heq ▸ mem_billeraLeeFacet_iff.mpr (Or.inl ⟨j, Or.inr rfl⟩)
  have h21 := billeraLeeRank_bounds_of_right_endpoints_mem (d := d) (m := m) (e₁ := e₂) (e₂ := e₁)
    fun j ↦ heq.symm ▸ mem_billeraLeeFacet_iff.mpr (Or.inl ⟨j, Or.inr rfl⟩)
  have hr : (fun j : Fin (d / 2) ↦ billeraLeeRank e₁ j.val) =
      (fun j : Fin (d / 2) ↦ billeraLeeRank e₂ j.val) :=
    funext fun j ↦ le_antisymm (h12 j).1 (h21 j).1
  rw [← billeraLeeRankToExp_billeraLeeRank (k := d / 2) he₁,
    ← billeraLeeRankToExp_billeraLeeRank (k := d / 2) he₂, hr]

private lemma not_isGaleEvenSubset_three_inserts {n : ℕ} {G : Finset (Fin n)}
    {a b c : Fin n} (hab : a < b) (hbc : b < c) (ha : a ∉ G) (hb : b ∉ G) (hc : c ∉ G)
    (hFa : IsGaleEvenSubset (insert a G)) (hFb : IsGaleEvenSubset (insert b G))
    (hFc : IsGaleEvenSubset (insert c G)) : False := by
  have hmem_c : ∀ {x y : Fin n}, x ≠ y → y ∉ G → y ∈ (insert x G)ᶜ := fun hxy hy ↦
    mem_compl.mpr fun h ↦ (mem_insert.mp h).elim (fun h' ↦ hxy h'.symm) hy
  have hbc_even : Even ((G.filter fun k ↦ b < k ∧ k < c).card) := by
    have h1 := (isGaleEvenSubset_iff.mp hFa) b (hmem_c hab.ne hb) c
      (hmem_c (hab.trans hbc).ne hc) hbc
    have hf : (insert a G).filter (fun k ↦ b < k ∧ k < c) = G.filter (fun k ↦ b < k ∧ k < c) := by
      ext k; simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨h.resolve_left (fun hka ↦ (hka ▸ hab.trans h1).false), h1, h2⟩,
        fun ⟨h, h1, h2⟩ ↦ ⟨Or.inr h, h1, h2⟩⟩
    rwa [hf] at h1
  have hab_even : Even ((G.filter fun k ↦ a < k ∧ k < b).card) := by
    have h1 := (isGaleEvenSubset_iff.mp hFc) a (hmem_c (hab.trans hbc).ne' ha) b
      (hmem_c hbc.ne' hb) hab
    have hf : (insert c G).filter (fun k ↦ a < k ∧ k < b) = G.filter (fun k ↦ a < k ∧ k < b) := by
      ext k; simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨h.resolve_left (fun hkc ↦ lt_asymm hbc (hkc ▸ h2)), h1, h2⟩,
        fun ⟨h, h1, h2⟩ ↦ ⟨Or.inr h, h1, h2⟩⟩
    rwa [hf] at h1
  have hac_even := (isGaleEvenSubset_iff.mp hFb) a (hmem_c hab.ne' ha) c (hmem_c hbc.ne hc)
    (hab.trans hbc)
  have hpart : (insert b G).filter (fun k ↦ a < k ∧ k < c) =
      insert b ((G.filter fun k ↦ a < k ∧ k < b) ∪ (G.filter fun k ↦ b < k ∧ k < c)) := by
    ext k; simp only [mem_filter, mem_insert, mem_union]
    constructor
    · rintro ⟨rfl | hk, hak, hkc⟩
      · exact Or.inl rfl
      · rcases lt_trichotomy k b with hkb | rfl | hbk
        · exact Or.inr (Or.inl ⟨hk, hak, hkb⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hk, hbk, hkc⟩)
    · rintro (rfl | ⟨hk, hak, hkb⟩ | ⟨hk, hbk, hkc⟩)
      · exact ⟨Or.inl rfl, hab, hbc⟩
      · exact ⟨Or.inr hk, hak, hkb.trans hbc⟩
      · exact ⟨Or.inr hk, hab.trans hbk, hkc⟩
  have hdisj : Disjoint (G.filter fun k ↦ a < k ∧ k < b) (G.filter fun k ↦ b < k ∧ k < c) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.1
  rw [hpart, Finset.card_insert_of_notMem (by simp),
    Finset.card_union_of_disjoint hdisj] at hac_even
  obtain ⟨r, hr⟩ := hab_even; obtain ⟨s, hs⟩ := hbc_even; obtain ⟨t, ht⟩ := hac_even; omega

/-- **Pseudomanifold ridge bound for Gale-even facets**: in any family `ℱ` of `(d + 1)`-element
Gale-even subsets of `Fin n`, every `d`-element subset `G` is contained in at most `2` members of
`ℱ`. -/
theorem card_filter_isGaleEvenSubset_supset_le_two {n d : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ_card : ∀ F ∈ ℱ, F.card = d + 1) (hℱ_gale : ∀ F ∈ ℱ, IsGaleEvenSubset F)
    {G : Finset (Fin n)} (hG : G.card = d) :
    (ℱ.filter fun F ↦ G ⊆ F).card ≤ 2 := by
  by_contra hgt
  set S := ℱ.filter (G ⊆ ·)
  have hS3 : 3 ≤ S.card := by omega
  obtain ⟨F₁, hF₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hc1 : (S.erase F₁).card = S.card - 1 := Finset.card_erase_of_mem hF₁
  obtain ⟨F₂, hF₂'⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase F₁).card)
  obtain ⟨h21, hF₂⟩ := Finset.mem_erase.mp hF₂'
  have hc2 : ((S.erase F₁).erase F₂).card = (S.erase F₁).card - 1 := Finset.card_erase_of_mem hF₂'
  obtain ⟨F₃, hF₃'⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase F₁).erase F₂).card)
  obtain ⟨h32, hF₃''⟩ := Finset.mem_erase.mp hF₃'
  obtain ⟨h31, hF₃⟩ := Finset.mem_erase.mp hF₃''
  have hex_ins : ∀ F ∈ S, ∃ x, x ∉ G ∧ F = insert x G := fun F hF ↦ by
    obtain ⟨hFℱ, hGF⟩ := mem_filter.mp hF
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff_of_subset hGF, hℱ_card F hFℱ, hG]; omega)
    refine ⟨x, (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2, ?_⟩
    rw [← Finset.sdiff_union_of_subset hGF, hx, singleton_union]
  obtain ⟨x₁, hx₁, rfl⟩ := hex_ins F₁ hF₁
  obtain ⟨x₂, hx₂, rfl⟩ := hex_ins F₂ hF₂
  obtain ⟨x₃, hx₃, rfl⟩ := hex_ins F₃ hF₃
  have hx12 : x₁ ≠ x₂ := fun h ↦ h21 (h ▸ rfl)
  have hx13 : x₁ ≠ x₃ := fun h ↦ h31 (h ▸ rfl)
  have hx23 : x₂ ≠ x₃ := fun h ↦ h32 (h ▸ rfl)
  have hg1 := hℱ_gale _ (mem_filter.mp hF₁).1
  have hg2 := hℱ_gale _ (mem_filter.mp hF₂).1
  have hg3 := hℱ_gale _ (mem_filter.mp hF₃).1
  rcases lt_or_gt_of_ne hx12 with h12' | h21'
  · rcases lt_or_gt_of_ne hx23 with h23' | h32'
    · exact not_isGaleEvenSubset_three_inserts h12' h23' hx₁ hx₂ hx₃ hg1 hg2 hg3
    · rcases lt_or_gt_of_ne hx13 with h13' | h31'
      · exact not_isGaleEvenSubset_three_inserts h13' h32' hx₁ hx₃ hx₂ hg1 hg3 hg2
      · exact not_isGaleEvenSubset_three_inserts h31' h12' hx₃ hx₁ hx₂ hg3 hg1 hg2
  · rcases lt_or_gt_of_ne hx13 with h13' | h31'
    · exact not_isGaleEvenSubset_three_inserts h21' h13' hx₂ hx₁ hx₃ hg2 hg1 hg3
    · rcases lt_or_gt_of_ne hx23 with h23' | h32'
      · exact not_isGaleEvenSubset_three_inserts h23' h31' hx₂ hx₃ hx₁ hg2 hg3 hg1
      · exact not_isGaleEvenSubset_three_inserts h32' h21' hx₃ hx₂ hx₁ hg3 hg2 hg1

/-! ### 3. Non-degenerate positive and negative witnesses -/

/-- Positive witness: for `d = 3`, `m = 2`, and `e = Finsupp.single 1 1`, the Billera--Lee facet
`billeraLeeFacet 3 2 e` equals `{0, 2, 3, 5} ⊆ Fin 6`, satisfies `IsGaleEvenSubset`, and admits
a nonzero supporting hyperplane on the moment curve `i ↦ (i : ℝ)`. -/
private theorem isGaleEvenSubset_billeraLeeFacet_witness :
    let e : Fin 2 →₀ ℕ := Finsupp.single (1 : Fin 2) 1
    billeraLeeFacet 3 2 e = {0, 2, 3, 5} ∧
      IsGaleEvenSubset (billeraLeeFacet 3 2 e) ∧
      ∃ (a : Fin 4 → ℝ) (c : ℝ),
        a ≠ 0 ∧
        (∀ i ∈ billeraLeeFacet 3 2 e, ∑ j : Fin 4, a j * (i.val : ℝ) ^ (j.val + 1) = c) ∧
        (∀ i ∉ billeraLeeFacet 3 2 e, ∑ j : Fin 4, a j * (i.val : ℝ) ^ (j.val + 1) < c) := by
  intro e
  have hrank : billeraLeeRank e 0 = 1 := by
    have h0 : billeraLeePrefixSum e (0 : Fin 2) = 0 := by
      rw [billeraLeePrefixSum_def]
      have hf : Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} := by decide
      rw [hf, Finset.sum_singleton]; simp [e]
    have h1 : billeraLeePrefixSum e (1 : Fin 2) = 1 := by
      rw [billeraLeePrefixSum_def]
      have hf : Finset.univ.filter (· ≤ (1 : Fin 2)) = {0, 1} := by decide
      rw [hf, Finset.sum_pair (by decide)]; simp [e]
    have hlt0 := (billeraLeePrefixSum_le_iff_lt_billeraLeeRank e 0 0).mp (by omega)
    have hge1 : ¬((1 : Fin 2).val < billeraLeeRank e 0) := by
      rw [← billeraLeePrefixSum_le_iff_lt_billeraLeeRank]; omega
    change 0 < billeraLeeRank e 0 at hlt0
    change ¬(1 < billeraLeeRank e 0) at hge1
    omega
  have hfac : billeraLeeFacet 3 2 e = {0, 2, 3, 5} := by
    ext x
    rw [mem_billeraLeeFacet_iff]
    simp only [mem_insert, mem_singleton, Fin.ext_iff]
    constructor
    · rintro (⟨j, hj⟩ | h5 | ⟨_, h0⟩)
      · have hj0 : j = 0 := Fin.ext (by omega)
        subst hj0
        simp only [billeraLeePairLeft_def, Fin.val_zero, hrank] at hj
        rcases hj with h | h <;> [exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))]
      · exact Or.inr (Or.inr (Or.inr h5))
      · exact Or.inl h0
    · rintro (h0 | h2 | h3 | h5)
      · exact Or.inr (Or.inr ⟨by decide, h0⟩)
      · exact Or.inl ⟨0, Or.inl (by
          simp only [billeraLeePairLeft_def, Fin.val_zero, hrank]; rw [h2]; decide)⟩
      · exact Or.inl ⟨0, Or.inr (by
          simp only [billeraLeePairLeft_def, Fin.val_zero, hrank]; rw [h3]; decide)⟩
      · exact Or.inr (Or.inl h5)
  have ht : StrictMono (fun i : Fin 6 ↦ (i.val : ℝ)) := fun _ _ h ↦ Nat.cast_lt.mpr h
  exact ⟨hfac, isGaleEvenSubset_billeraLeeFacet 3 2 e,
    exists_supportingHyperplane_momentCurve_billeraLeeFacet 3 2 ht e⟩

/-- Negative witness: the `4`-element subset `{0, 2, 4, 5}` of `Fin 6` fails `IsGaleEvenSubset`,
since `1, 3 ∉ {0, 2, 4, 5}` enclose the single element `2`. -/
private theorem not_isGaleEvenSubset_witness :
    ¬ IsGaleEvenSubset ({0, 2, 4, 5} : Finset (Fin 6)) := by
  intro hgale
  have hev := (isGaleEvenSubset_iff.mp hgale) (1 : Fin 6) (by decide) (3 : Fin 6) (by decide)
    (by decide)
  have hcard : (({0, 2, 4, 5} : Finset (Fin 6)).filter fun k ↦ (1 : Fin 6) < k ∧ k < 3).card = 1 :=
    by decide
  rw [hcard] at hev
  exact Nat.not_even_one hev

end GaleEmbedding

end PaperLib.CombPolytope
