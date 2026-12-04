module

public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Persistence Tents, $k$-th Maxima, Persistence Landscapes, and Silhouettes

This module develops persistence tent functions and their $C^1$ primitives, $1$-indexed
$k$-th maximum order statistics on multisets of real numbers, Bubenik's persistence landscapes
(both on finite indexed diagrams and descended to `PlanarDiagramSpace`), and $p$-th power
persistence silhouettes, together with Lipschitz continuity, exact interval integrals, and
$L^\infty$ / planar $\ell_1$ bottleneck stability.

## Main definitions

- `PaperLib.Multiset.kthMax`: $1$-indexed $k$-th largest element of a multiset of real numbers
  ($0$ for $k = 0$ or $k > |s|$).
- `PaperLib.AlgebraicTopology.persistenceTent`,
  `PaperLib.AlgebraicTopology.persistenceTentPrimitive`: persistence tent function
  $\Lambda_p(t) = \max(0, \min(t - p_1, p_2 - t))$ and its explicit piecewise quadratic $C^1$
  primitive.
- `PaperLib.AlgebraicTopology.persistenceLandscape`,
  `PaperLib.AlgebraicTopology.PlanarDiagramSpace.persistenceLandscape`: $k$-th order persistence
  landscape on finite diagrams and descended to `PlanarDiagramSpace`.
- `PaperLib.AlgebraicTopology.persistenceSilhouette`,
  `PaperLib.AlgebraicTopology.PlanarDiagramSpace.persistenceSilhouette`: $p$-th power persistence
  silhouette on finite diagrams and descended to `PlanarDiagramSpace`.

## Main results

- `PaperLib.Multiset.kthMax_le_iff_card_filter_lt`, `PaperLib.Multiset.kthMax_antitone`,
  `PaperLib.Multiset.kthMax_cons_zero`, `PaperLib.Multiset.kthMax_one_eq_sup'`,
  `PaperLib.Multiset.abs_kthMax_map_sub_le_of_equiv`, `PaperLib.Multiset.abs_kthMax_map_sub_le`:
  order-theoretic and matching-stability bounds for descending order statistics.
- `PaperLib.AlgebraicTopology.lipschitzWith_persistenceTent`,
  `PaperLib.AlgebraicTopology.abs_persistenceTent_sub_le_dist`,
  `PaperLib.AlgebraicTopology.hasDerivAt_persistenceTentPrimitive`,
  `PaperLib.AlgebraicTopology.contDiff_persistenceTentPrimitive`,
  `PaperLib.AlgebraicTopology.intervalIntegral_persistenceTent`,
  `PaperLib.AlgebraicTopology.intervalIntegral_persistenceTent_full`:
  Lipschitz stability, $C^1$ primitives, and exact interval integrals of persistence tents.
- `PaperLib.AlgebraicTopology.abs_persistenceLandscape_sub_le_of_isDiagBottleneckMatched`,
  `PaperLib.AlgebraicTopology.abs_persistenceLandscape_sub_le_planarBottleneckDist`,
  `PaperLib.AlgebraicTopology.PlanarDiagramSpace.lipschitzWith_persistenceLandscape`:
  Bubenik's $L^\infty$ and planar $\ell_1$ bottleneck stability for persistence landscapes.
- `PaperLib.AlgebraicTopology.persistenceSilhouette_le_persistenceLandscape_one`,
  `PaperLib.AlgebraicTopology.lipschitzWith_persistenceSilhouette`,
  `PaperLib.AlgebraicTopology.intervalIntegral_persistenceSilhouette`,
  `PaperLib.AlgebraicTopology.intervalIntegral_persistenceSilhouette_of_subset`:
  domination by the first landscape, $1$-Lipschitz continuity, and exact closed-form integrals
  for persistence silhouettes.

## References

- P. Bubenik, *Statistical topological data analysis using persistence landscapes*,
  J. Mach. Learn. Res. **16** (2015), 77–102. DOI: `10.5555/2789272.2789275`.
- P. Bubenik, *The Persistence Landscape and Some of Its Properties*,
  Abel Symposia **15** (2020), 97–117. DOI: `10.1007/978-3-030-43408-3_4`.
- F. Chazal, B. T. Fasy, F. Lecci, A. Rinaldo, and L. Wasserman,
  *Stochastic Convergence of Persistence Landscapes and Silhouettes*,
  Proc. 30th Annu. Symp. Comput. Geom. (SoCG 2014), 474–483. DOI: `10.1145/2582112.2582128`.
-/

public section

namespace PaperLib

namespace Multiset

open _root_.Multiset

/-! ### Order statistics `PaperLib.Multiset.kthMax` -/

section KthMax

/-- The $1$-indexed $k$-th largest element of `s : Multiset ℝ`, returning $0$ when $k = 0$ or
`s.card < k`. -/
noncomputable def kthMax (k : ℕ) (s : Multiset ℝ) : ℝ :=
  if k = 0 then 0 else (s.sort (· ≥ ·)).getD (k - 1) 0

/-- Definitional formula for `Multiset.kthMax`. -/
lemma kthMax_def (k : ℕ) (s : Multiset ℝ) :
    kthMax k s = if k = 0 then 0 else (s.sort (· ≥ ·)).getD (k - 1) 0 := by
  unfold kthMax; rfl

@[simp, grind =]
lemma kthMax_zero (s : Multiset ℝ) : kthMax 0 s = 0 := by simp [kthMax_def]

@[simp, grind =]
lemma kthMax_zero_multiset (k : ℕ) : kthMax k (0 : Multiset ℝ) = 0 := by
  rw [kthMax_def]; split_ifs <;> simp

/-- Out-of-bounds index characterization: `kthMax k s = 0` when `s.card < k`. -/
lemma kthMax_of_card_lt {k : ℕ} {s : Multiset ℝ} (h : s.card < k) : kthMax k s = 0 := by
  rw [kthMax_def, ite_eq_right (by omega)]
  exact List.getD_eq_default _ _ (by rw [length_sort]; omega)

/-- Evaluation of `kthMax k s` as the `(k - 1)`-th entry of `s.sort (· ≥ ·)` for
`1 ≤ k ≤ s.card`. -/
lemma kthMax_eq_getElem {k : ℕ} {s : Multiset ℝ} (hk : 1 ≤ k) (hcard : k ≤ s.card) :
    kthMax k s = (s.sort (· ≥ ·))[k - 1]'(by rw [length_sort]; omega) := by
  rw [kthMax_def, ite_eq_right (by omega)]
  exact List.getD_eq_getElem _ _ (by rw [length_sort]; omega)

/-- On a singleton multiset `{x}`, `kthMax k {x}` equals `x` at `k = 1` and $0$ otherwise. -/
lemma kthMax_singleton (k : ℕ) (x : ℝ) : kthMax k ({x} : Multiset ℝ) = if k = 1 then x else 0 := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk1 : k = 1
    · subst hk1; rw [kthMax_eq_getElem le_rfl (by simp)]; simp
    · rw [ite_eq_right hk1]; exact kthMax_of_card_lt (by simp; omega)

/-- Nonnegativity of `kthMax k s` when all elements of `s` are nonnegative. -/
lemma kthMax_nonneg {k : ℕ} {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x) : 0 ≤ kthMax k s := by
  by_cases hbound : 1 ≤ k ∧ k ≤ s.card
  · rw [kthMax_eq_getElem hbound.1 hbound.2]
    exact hs _ ((mem_sort (· ≥ ·)).mp (List.getElem_mem (by rw [length_sort]; omega)))
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [kthMax_of_card_lt (by omega)]

private lemma pairwise_ge_getElem_le {l : List ℝ} (hl : l.Pairwise (· ≥ ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) : l[j] ≤ l[i] := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hl i j hi hj hlt

/-- Counting threshold characterization in-bounds: for $1 \le k \le |s|$ and any $c \in \mathbb{R}$,
`kthMax k s ≤ c` holds iff fewer than $k$ elements of `s` strictly exceed $c$. -/
lemma kthMax_le_iff_card_filter_lt_of_le_card {k : ℕ} {s : Multiset ℝ} {c : ℝ}
    (hk : 1 ≤ k) (hcard : k ≤ s.card) :
    kthMax k s ≤ c ↔ (s.filter fun x ↦ c < x).card < k := by
  rw [kthMax_eq_getElem hk hcard]
  set L := s.sort (· ≥ ·)
  have hLlen : L.length = s.card := length_sort (· ≥ ·)
  have hLpw : L.Pairwise (· ≥ ·) := pairwise_sort s (· ≥ ·)
  have hcard_eq : (s.filter fun x ↦ c < x).card = (L.filter fun x ↦ decide (c < x)).length := by
    rw [← sort_eq s (· ≥ ·), filter_coe, coe_card]
  rw [hcard_eq]
  constructor
  · intro hle
    have hdrop : (L.drop (k - 1)).filter (fun x ↦ decide (c < x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      simp only [decide_eq_true_eq, not_lt]
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_drop]; rw [List.length_drop] at hj
      exact (pairwise_ge_getElem_le hLpw (by rw [hLlen]; omega) (by omega)
        (Nat.le_add_right _ _)).trans hle
    have hlen : (L.filter fun x ↦ decide (c < x)).length =
        ((L.take (k - 1)).filter fun x ↦ decide (c < x)).length := by
      conv_lhs => rw [← List.take_append_drop (k - 1) L]
      rw [List.filter_append, List.length_append, hdrop]; simp
    rw [hlen]
    exact (List.length_filter_le _ _).trans_lt (Nat.lt_of_le_pred hk (List.length_take_le _ _))
  · intro hlt
    by_contra! hgt
    have htake : (L.take k).filter (fun x ↦ decide (c < x)) = L.take k := by
      rw [List.filter_eq_self]
      intro x hx
      simp only [decide_eq_true_eq]
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hik : i ≤ k - 1 := by have := List.length_take_le (i := k) (l := L); omega
      rw [List.getElem_take]
      exact hgt.trans_le (pairwise_ge_getElem_le hLpw (by omega) (by rw [hLlen]; omega) hik)
    have hge : k ≤ (L.filter fun x ↦ decide (c < x)).length := by
      conv_rhs => rw [← List.take_append_drop k L]
      rw [List.filter_append, List.length_append, htake,
        List.length_take_of_le (by rw [hLlen]; exact hcard)]
      exact Nat.le_add_right _ _
    omega

/-- Counting threshold characterization: for $k \ge 1$ and $c \ge 0$, `kthMax k s ≤ c` holds iff
fewer than $k$ elements of `s` strictly exceed $c$. -/
theorem kthMax_le_iff_card_filter_lt {k : ℕ} {s : Multiset ℝ} {c : ℝ}
    (hk : 1 ≤ k) (hc : 0 ≤ c) :
    kthMax k s ≤ c ↔ (s.filter fun x ↦ c < x).card < k := by
  by_cases hcard : s.card < k
  · rw [kthMax_of_card_lt hcard]
    exact iff_of_true hc ((card_le_card (filter_le _ _)).trans_lt hcard)
  · exact kthMax_le_iff_card_filter_lt_of_le_card hk (not_lt.mp hcard)

/-- Order antitonicity: for $1 \le k \le l$ on a multiset of nonnegative reals,
`kthMax l s ≤ kthMax k s`. -/
theorem kthMax_antitone {k l : ℕ} {s : Multiset ℝ} (hk : 1 ≤ k) (hkl : k ≤ l)
    (hs : ∀ x ∈ s, 0 ≤ x) : kthMax l s ≤ kthMax k s := by
  rw [kthMax_le_iff_card_filter_lt (hk.trans hkl) (kthMax_nonneg hs)]
  exact ((kthMax_le_iff_card_filter_lt hk (kthMax_nonneg hs)).mp le_rfl).trans_le hkl

/-- Zero-padding invariance: prepending $0$ to a multiset of nonnegative reals leaves `kthMax k`
unchanged for every `k : ℕ`. -/
theorem kthMax_cons_zero {k : ℕ} {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x) :
    kthMax k (0 ::ₘ s) = kthMax k s := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hs0 : ∀ x ∈ (0 ::ₘ s), 0 ≤ x := by
      rintro x hx; rcases mem_cons.mp hx with rfl | hxs <;> [exact le_rfl; exact hs x hxs]
    apply le_antisymm
    · rw [kthMax_le_iff_card_filter_lt hk (kthMax_nonneg hs),
        filter_cons_of_neg _ (not_lt.mpr (kthMax_nonneg hs))]
      exact (kthMax_le_iff_card_filter_lt hk (kthMax_nonneg hs)).mp le_rfl
    · rw [kthMax_le_iff_card_filter_lt hk (kthMax_nonneg hs0),
        ← filter_cons_of_neg s (not_lt.mpr (kthMax_nonneg hs0))]
      exact (kthMax_le_iff_card_filter_lt hk (kthMax_nonneg hs0)).mp le_rfl

/-- Multi-zero-padding invariance on multisets of nonnegative reals. -/
lemma kthMax_replicate_zero_add {k n : ℕ} {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x) :
    kthMax k (replicate n 0 + s) = kthMax k s := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [replicate_succ, cons_add, kthMax_cons_zero, ih]
      intro x hx
      rcases mem_add.mp hx with hrep | hxs
      · exact le_of_eq (eq_of_mem_replicate hrep).symm
      · exact hs x hxs

/-- Filtering out elements where `g a = 0` preserves `kthMax k (m.map g)` whenever `g` is
nonnegative on `m`. -/
lemma kthMax_map_filter_eq {α : Type*} (k : ℕ) (m : Multiset α) (g : α → ℝ)
    (p : α → Prop) [DecidablePred p]
    (hg : ∀ a ∈ m, 0 ≤ g a) (hzero : ∀ a ∈ m, ¬ p a → g a = 0) :
    kthMax k (m.map g) = kthMax k ((m.filter p).map g) := by
  have hrep : (m.filter (fun a ↦ ¬ p a)).map g =
      replicate (m.filter (fun a ↦ ¬ p a)).card 0 := by
    rw [eq_replicate]
    refine ⟨by simp, fun x hx ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    exact hzero a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  conv_lhs => rw [← filter_add_not p m, map_add, add_comm, hrep]
  refine kthMax_replicate_zero_add fun x hx ↦ ?_
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  exact hg a (mem_of_mem_filter ha)

/-- Every element of `s` is bounded above by `kthMax 1 s`. -/
lemma le_kthMax_one {s : Multiset ℝ} {x : ℝ} (hx : x ∈ s) : x ≤ kthMax 1 s := by
  rw [kthMax_eq_getElem le_rfl (card_pos.mpr (by rintro rfl; simp at hx))]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((mem_sort (· ≥ ·)).mpr hx)
  exact pairwise_ge_getElem_le (pairwise_sort s (· ≥ ·))
    (by rw [length_sort]; exact card_pos.mpr (by rintro rfl; simp at hx)) hi (Nat.zero_le i)

/-- For a nonempty multiset `s`, `kthMax 1 s` is attained in `s`. -/
lemma kthMax_one_mem {s : Multiset ℝ} (hs : s ≠ 0) : kthMax 1 s ∈ s := by
  have hcard : 1 ≤ s.card := Nat.one_le_iff_ne_zero.mpr (mt card_eq_zero.mp hs)
  rw [kthMax_eq_getElem le_rfl hcard, ← mem_sort (· ≥ ·)]
  exact List.getElem_mem (by rw [length_sort]; omega)

/-- On any nonempty finite family `f : ι → ℝ`, `kthMax 1` equals `Finset.univ.sup'`. -/
theorem kthMax_one_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    kthMax 1 (Finset.univ.val.map f) = Finset.univ.sup' Finset.univ_nonempty f := by
  apply le_antisymm
  · have hne : Finset.univ.val.map f ≠ 0 := by
      rw [← card_pos, card_map, Finset.card_val, Finset.card_univ]; exact Fintype.card_pos
    obtain ⟨i, _, hi⟩ := mem_map.mp (kthMax_one_mem hne)
    exact hi ▸ Finset.le_sup' f (Finset.mem_univ i)
  · exact (Finset.sup'_le_iff Finset.univ_nonempty f).mpr fun i _ ↦
      le_kthMax_one (mem_map_of_mem f (Finset.mem_univ i))

private lemma kthMax_map_le_add_of_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {f : ι₁ → ℝ} {g : ι₂ → ℝ} (σ : ι₁ ≃ ι₂) {δ : ℝ}
    (hpair : ∀ i, f i - g (σ i) ≤ δ) {k : ℕ} (hk : 1 ≤ k) (hcard : k ≤ Fintype.card ι₁) :
    kthMax k (Finset.univ.val.map f) ≤ kthMax k (Finset.univ.val.map g) + δ := by
  classical
  set c := kthMax k (Finset.univ.val.map g)
  have hcard₁ : k ≤ (Finset.univ.val.map f).card := by simpa using hcard
  have hcard₂ : k ≤ (Finset.univ.val.map g).card := by
    simpa [Fintype.card_congr σ] using hcard
  rw [kthMax_le_iff_card_filter_lt_of_le_card hk hcard₁]
  have hc_lt : ((Finset.univ.val.map g).filter fun y ↦ c < y).card < k :=
    (kthMax_le_iff_card_filter_lt_of_le_card hk hcard₂).mp le_rfl
  let S₁ : Finset ι₁ := Finset.univ.filter fun i ↦ c + δ < f i
  let S₂ : Finset ι₂ := Finset.univ.filter fun j ↦ c < g j
  have hS₁ : ((Finset.univ.val.map f).filter fun x ↦ c + δ < x).card = S₁.card := by
    rw [filter_map, card_map]; rfl
  have hS₂ : ((Finset.univ.val.map g).filter fun y ↦ c < y).card = S₂.card := by
    rw [filter_map, card_map]; rfl
  rw [hS₁]; rw [hS₂] at hc_lt
  have hmaps : Set.MapsTo σ (S₁ : Set ι₁) (S₂ : Set ι₂) := fun i hi ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂] at hi ⊢
    linarith [hpair i]
  exact (Finset.card_le_card_of_injOn σ hmaps σ.injective.injOn).trans_lt hc_lt

/-- Bijective matching stability for `Multiset.kthMax` on arbitrary real-valued finite families
(without sign restrictions). -/
theorem abs_kthMax_map_sub_le_of_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {f : ι₁ → ℝ} {g : ι₂ → ℝ} (σ : ι₁ ≃ ι₂) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpair : ∀ i, |f i - g (σ i)| ≤ δ) (k : ℕ) :
    |kthMax k (Finset.univ.val.map f) - kthMax k (Finset.univ.val.map g)| ≤ δ := by
  by_cases hk0 : k = 0
  · subst hk0; simpa using hδ
  · by_cases hcard : Fintype.card ι₁ < k
    · have hcard₁ : (Finset.univ.val.map f).card < k := by simpa using hcard
      have hcard₂ : (Finset.univ.val.map g).card < k := by
        simpa [← Fintype.card_congr σ] using hcard
      rw [kthMax_of_card_lt hcard₁, kthMax_of_card_lt hcard₂]; simpa using hδ
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hle : k ≤ Fintype.card ι₁ := not_lt.mp hcard
      rw [abs_sub_le_iff]
      refine ⟨?_, ?_⟩
      · linarith [kthMax_map_le_add_of_equiv σ
          (fun i ↦ (le_abs_self _).trans (hpair i)) hk hle]
      · have hpair' : ∀ j, g j - f (σ.symm j) ≤ δ := fun j ↦ by
          have h := (neg_le_abs _).trans (hpair (σ.symm j))
          simpa [σ.apply_symm_apply, neg_sub] using h
        linarith [kthMax_map_le_add_of_equiv σ.symm hpair' hk
          (by rwa [← Fintype.card_congr σ])]

private lemma kthMax_map_le_add_of_pequiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {f : ι₁ → ℝ} {g : ι₂ → ℝ} (hg : ∀ j, 0 ≤ g j) (m : ι₁ ≃. ι₂) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpair : ∀ i j, m i = some j → f i - g j ≤ δ)
    (hleft : ∀ i, m i = none → f i ≤ δ) {k : ℕ} (hk : 1 ≤ k) :
    kthMax k (Finset.univ.val.map f) ≤ kthMax k (Finset.univ.val.map g) + δ := by
  classical
  set c := kthMax k (Finset.univ.val.map g)
  have hc : 0 ≤ c := kthMax_nonneg fun x hx ↦ by obtain ⟨j, _, rfl⟩ := mem_map.mp hx; exact hg j
  rw [kthMax_le_iff_card_filter_lt hk (add_nonneg hc hδ)]
  have hc_lt : ((Finset.univ.val.map g).filter fun y ↦ c < y).card < k :=
    (kthMax_le_iff_card_filter_lt hk hc).mp le_rfl
  let S₁ : Finset ι₁ := Finset.univ.filter fun i ↦ c + δ < f i
  let S₂ : Finset ι₂ := Finset.univ.filter fun j ↦ c < g j
  have hcard₁ : ((Finset.univ.val.map f).filter fun x ↦ c + δ < x).card = S₁.card := by
    rw [filter_map, card_map]; rfl
  have hcard₂ : ((Finset.univ.val.map g).filter fun y ↦ c < y).card = S₂.card := by
    rw [filter_map, card_map]; rfl
  rw [hcard₁]; rw [hcard₂] at hc_lt
  have hsome : ∀ i : ι₁, i ∈ S₁ → ∃ j : ι₂, m i = some j ∧ j ∈ S₂ := by
    intro i hi
    have hfi : c + δ < f i := (Finset.mem_filter.mp hi).2
    rcases hmi : m i with _ | j
    · exfalso; linarith [hleft i hmi]
    · exact ⟨j, rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by linarith [hpair i j hmi]⟩⟩
  let fSub : {i : ι₁ // i ∈ S₁} → {j : ι₂ // j ∈ S₂} :=
    fun ⟨i, hi⟩ ↦ ⟨(hsome i hi).choose, (hsome i hi).choose_spec.2⟩
  have hfSub_inj : Function.Injective fSub := by
    rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
    have hm₁ := (hsome i₁ hi₁).choose_spec.1
    have hm₂ := (hsome i₂ hi₂).choose_spec.1
    have hval : (hsome i₁ hi₁).choose = (hsome i₂ hi₂).choose := congrArg Subtype.val heq
    rw [hval] at hm₁
    exact Subtype.ext (Option.some.inj (((m.eq_some_iff).mpr hm₁).symm.trans
      ((m.eq_some_iff).mpr hm₂)))
  have hS : S₁.card ≤ S₂.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective fSub hfSub_inj
  exact hS.trans_lt hc_lt

/-- `PEquiv` matching stability for `Multiset.kthMax` on finite nonnegative families. -/
theorem abs_kthMax_map_sub_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {f : ι₁ → ℝ} {g : ι₂ → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    (m : ι₁ ≃. ι₂) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpair : ∀ i j, m i = some j → |f i - g j| ≤ δ)
    (hleft : ∀ i, m i = none → f i ≤ δ)
    (hright : ∀ j, m.symm j = none → g j ≤ δ) (k : ℕ) :
    |kthMax k (Finset.univ.val.map f) - kthMax k (Finset.univ.val.map g)| ≤ δ := by
  by_cases hk0 : k = 0
  · subst hk0; simpa using hδ
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · linarith [kthMax_map_le_add_of_pequiv hg m hδ
        (fun i j hij ↦ (le_abs_self _).trans (hpair i j hij)) hleft hk]
    · have hpair' : ∀ j i, m.symm j = some i → g j - f i ≤ δ := fun j i hji ↦ by
        rw [← neg_sub (f i) (g j)]
        exact (neg_le_abs _).trans (hpair i j ((m.eq_some_iff).mp hji))
      linarith [kthMax_map_le_add_of_pequiv hf m.symm hδ hpair' hright hk]

end KthMax

end Multiset

namespace AlgebraicTopology

open _root_.AlgebraicTopology

/-! ### Persistence tent functions and their $C^1$ primitives -/

section PersistenceTent

/-- Persistence tent function $\Lambda_p(t) = \max(0, \min(t - p_1, p_2 - t))$ associated to a
planar point $p = (p_1, p_2) \in \mathbb{R} \times \mathbb{R}$. -/
def persistenceTent (p : ℝ × ℝ) (t : ℝ) : ℝ := max 0 (min (t - p.1) (p.2 - t))

/-- Definitional unfolding of `persistenceTent`. -/
lemma persistenceTent_def (p : ℝ × ℝ) (t : ℝ) :
    persistenceTent p t = max 0 (min (t - p.1) (p.2 - t)) := by
  unfold persistenceTent; rfl

/-- Evaluation formula for `persistenceTent`. -/
lemma persistenceTent_apply (p : ℝ × ℝ) (t : ℝ) :
    persistenceTent p t = max 0 (min (t - p.1) (p.2 - t)) :=
  persistenceTent_def p t

/-- Piecewise linear characterization of `persistenceTent` (holding unconditionally for every
$p \in \mathbb{R} \times \mathbb{R}$, and reducing to $0$ when $p_2 < p_1$). -/
theorem persistenceTent_eq_ite (p : ℝ × ℝ) (t : ℝ) :
    persistenceTent p t =
      if t ∈ Set.Icc p.1 ((p.1 + p.2) / 2) then t - p.1
      else if t ∈ Set.Ioc ((p.1 + p.2) / 2) p.2 then p.2 - t
      else 0 := by
  rw [persistenceTent_apply]; simp only [Set.mem_Icc, Set.mem_Ioc]
  split_ifs with h1 h2
  · rw [min_eq_left (by linarith [h1.2]), max_eq_right (by linarith [h1.1])]
  · rw [min_eq_right (by linarith [h2.1]), max_eq_right (by linarith [h2.2])]
  · by_cases ht1 : t < p.1
    · exact max_eq_left ((min_le_left _ _).trans (by linarith))
    · push Not at ht1
      have hmid : (p.1 + p.2) / 2 < t := by by_contra! hle; exact h1 ⟨ht1, hle⟩
      have ht2 : p.2 < t := by by_contra! hle; exact h2 ⟨hmid, hle⟩
      exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- Points with $p_2 \le p_1$ have identically zero persistence tent function. -/
lemma persistenceTent_of_le {p : ℝ × ℝ} (hp : p.2 ≤ p.1) (t : ℝ) : persistenceTent p t = 0 := by
  rw [persistenceTent_apply, max_eq_left]
  linarith [min_le_left (t - p.1) (p.2 - t), min_le_right (t - p.1) (p.2 - t)]

/-- Points on `Set.diagonal ℝ` have identically zero persistence tent function. -/
@[simp, grind =]
lemma persistenceTent_of_mem_diagonal {p : ℝ × ℝ} (hp : p ∈ Set.diagonal ℝ) (t : ℝ) :
    persistenceTent p t = 0 :=
  persistenceTent_of_le (le_of_eq (Set.mem_diagonal_iff.mp hp).symm) t

/-- Nonnegativity of `persistenceTent`. -/
lemma persistenceTent_nonneg (p : ℝ × ℝ) (t : ℝ) : 0 ≤ persistenceTent p t := le_max_left _ _

/-- Any birth-death pair satisfies $\Lambda_p(t) \le \mathrm{diagSignedDist}(p)$. -/
lemma persistenceTent_le_diagSignedDist {p : ℝ × ℝ} (hp : IsBirthDeathPair p) (t : ℝ) :
    persistenceTent p t ≤ diagSignedDist p := by
  rw [isBirthDeathPair_iff] at hp
  rw [persistenceTent_apply, diagSignedDist_apply, max_le_iff]
  refine ⟨div_nonneg (sub_nonneg.mpr hp) zero_le_two, ?_⟩
  linarith [min_le_left (t - p.1) (p.2 - t), min_le_right (t - p.1) (p.2 - t)]

/-- Every point $p \in \mathbb{R} \times \mathbb{R}$ satisfies
$\Lambda_p(t) \le \mathrm{dist}(p, \pi_\Delta(p))$. -/
lemma persistenceTent_le_dist_diagonalProj (p : ℝ × ℝ) (t : ℝ) :
    persistenceTent p t ≤ dist p (diagonalProj p) := by
  by_cases hp : IsBirthDeathPair p
  · exact (persistenceTent_le_diagSignedDist hp t).trans_eq hp.dist_diagonalProj_eq.symm
  · rw [isBirthDeathPair_iff, not_le] at hp; rw [persistenceTent_of_le hp.le]; exact dist_nonneg

/-- Peak value at the midpoint for $p_1 \le p_2$:
$\Lambda_p((p_1 + p_2)/2) = \mathrm{diagSignedDist}(p)$. -/
@[simp, grind =]
lemma persistenceTent_midpoint_of_le {p : ℝ × ℝ} (hp : p.1 ≤ p.2) :
    persistenceTent p ((p.1 + p.2) / 2) = diagSignedDist p := by
  have h1 : (p.1 + p.2) / 2 - p.1 = (p.2 - p.1) / 2 := by ring
  have h2 : p.2 - (p.1 + p.2) / 2 = (p.2 - p.1) / 2 := by ring
  rw [persistenceTent_apply, diagSignedDist_apply, h1, h2, min_self,
    max_eq_right (div_nonneg (sub_nonneg.mpr hp) zero_le_two)]

/-- Peak value at the midpoint for any birth-death pair $p$:
$\Lambda_p((p_1 + p_2)/2) = \mathrm{diagSignedDist}(p)$. -/
@[grind =]
lemma persistenceTent_midpoint {p : ℝ × ℝ} (hp : IsBirthDeathPair p) :
    persistenceTent p ((p.1 + p.2) / 2) = diagSignedDist p :=
  persistenceTent_midpoint_of_le ((isBirthDeathPair_iff p).mp hp)

/-- `persistenceTent p t` vanishes for $t \le p_1$. -/
lemma persistenceTent_eq_zero_of_le_fst {p : ℝ × ℝ} {t : ℝ} (ht : t ≤ p.1) :
    persistenceTent p t = 0 :=
  (persistenceTent_apply p t).trans (max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr ht)))

/-- `persistenceTent p t` vanishes for $t \ge p_2$. -/
lemma persistenceTent_eq_zero_of_snd_le {p : ℝ × ℝ} {t : ℝ} (ht : p.2 ≤ t) :
    persistenceTent p t = 0 :=
  (persistenceTent_apply p t).trans (max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ht)))

private lemma abs_max_zero_sub_max_zero_le (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [max_le (add_nonneg (le_max_left 0 v) (abs_nonneg _))
      (by linarith [le_max_right 0 v, le_abs_self (u - v)] : u ≤ max 0 v + |u - v|)]
  · linarith [max_le (add_nonneg (le_max_left 0 u) (abs_nonneg _))
      (by linarith [le_max_right 0 u, neg_le_abs (u - v)] : v ≤ max 0 u + |u - v|)]

private lemma abs_min_sub_min_le_max (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h1 : min a₁ b₁ - max |a₁ - a₂| |b₁ - b₂| ≤ min a₂ b₂ := le_min
      (by linarith [min_le_left a₁ b₁, le_abs_self (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|])
      (by linarith [min_le_right a₁ b₁, le_abs_self (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|])
    linarith
  · have h2 : min a₂ b₂ - max |a₁ - a₂| |b₁ - b₂| ≤ min a₁ b₁ := le_min
      (by linarith [min_le_left a₂ b₂, neg_le_abs (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|])
      (by linarith [min_le_right a₂ b₂, neg_le_abs (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|])
    linarith

/-- Explicit $1$-Lipschitz inequality in time for `persistenceTent`. -/
lemma abs_persistenceTent_sub_time_le (p : ℝ × ℝ) (s t : ℝ) :
    |persistenceTent p s - persistenceTent p t| ≤ |s - t| := by
  rw [persistenceTent_apply, persistenceTent_apply]
  refine (abs_max_zero_sub_max_zero_le _ _).trans ?_
  refine (abs_min_sub_min_le_max (s - p.1) (p.2 - s) (t - p.1) (p.2 - t)).trans ?_
  rw [show (s - p.1) - (t - p.1) = s - t by ring,
    show (p.2 - s) - (p.2 - t) = -(s - t) by ring, abs_neg, max_self]

/-- Every persistence tent function `persistenceTent p` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_persistenceTent (p : ℝ × ℝ) : LipschitzWith 1 (persistenceTent p) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    simpa [Real.dist_eq] using abs_persistenceTent_sub_time_le p s t

/-- Continuity of `persistenceTent p` on $\mathbb{R}$. -/
theorem continuous_persistenceTent (p : ℝ × ℝ) : Continuous (persistenceTent p) :=
  (lipschitzWith_persistenceTent p).continuous

/-- Point-perturbation stability: $|\Lambda_p(t) - \Lambda_q(t)| \le \mathrm{dist}(p, q)$ in the
planar $L^\infty$ metric. -/
theorem abs_persistenceTent_sub_le_dist (p q : ℝ × ℝ) (t : ℝ) :
    |persistenceTent p t - persistenceTent q t| ≤ dist p q := by
  rw [persistenceTent_apply, persistenceTent_apply, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine (abs_max_zero_sub_max_zero_le _ _).trans ?_
  refine (abs_min_sub_min_le_max (t - p.1) (p.2 - t) (t - q.1) (q.2 - t)).trans ?_
  rw [show (t - p.1) - (t - q.1) = -(p.1 - q.1) by ring, abs_neg,
    show (p.2 - t) - (q.2 - t) = p.2 - q.2 by ring]

/-- Every persistence tent function `persistenceTent p` is interval-integrable on every interval
`u..v`. -/
theorem intervalIntegrable_persistenceTent (p : ℝ × ℝ) (u v : ℝ) :
    IntervalIntegrable (persistenceTent p) MeasureTheory.volume u v :=
  (continuous_persistenceTent p).intervalIntegrable u v

/-- Explicit piecewise quadratic $C^1$ primitive of `persistenceTent p`. -/
noncomputable def persistenceTentPrimitive (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  if p.1 ≤ p.2 then
    if t ≤ p.1 then 0
    else if t ≤ (p.1 + p.2) / 2 then (t - p.1) ^ 2 / 2
    else if t ≤ p.2 then (p.2 - p.1) ^ 2 / 4 - (p.2 - t) ^ 2 / 2
    else (p.2 - p.1) ^ 2 / 4
  else 0

/-- Definitional unfolding of `persistenceTentPrimitive`. -/
lemma persistenceTentPrimitive_def (p : ℝ × ℝ) (t : ℝ) :
    persistenceTentPrimitive p t =
      if p.1 ≤ p.2 then
        if t ≤ p.1 then 0
        else if t ≤ (p.1 + p.2) / 2 then (t - p.1) ^ 2 / 2
        else if t ≤ p.2 then (p.2 - p.1) ^ 2 / 4 - (p.2 - t) ^ 2 / 2
        else (p.2 - p.1) ^ 2 / 4
      else 0 := by
  unfold persistenceTentPrimitive; rfl

/-- When $p_2 < p_1$, `persistenceTentPrimitive p` vanishes identically. -/
lemma persistenceTentPrimitive_of_lt {p : ℝ × ℝ} (hp : p.2 < p.1) (t : ℝ) :
    persistenceTentPrimitive p t = 0 := by
  rw [persistenceTentPrimitive_def, ite_eq_right (not_le.mpr hp)]

/-- For $t \le p_1$, `persistenceTentPrimitive p t = 0`. -/
lemma persistenceTentPrimitive_of_le_fst {p : ℝ × ℝ} {t : ℝ} (ht : t ≤ p.1) :
    persistenceTentPrimitive p t = 0 := by
  rw [persistenceTentPrimitive_def]; split_ifs <;> rfl

/-- For $p_1 \le p_2$ and $p_2 \le t$, `persistenceTentPrimitive p t = (p_2 - p_1)^2 / 4`. -/
lemma persistenceTentPrimitive_of_snd_le {p : ℝ × ℝ} (hp : p.1 ≤ p.2) {t : ℝ} (ht : p.2 ≤ t) :
    persistenceTentPrimitive p t = (p.2 - p.1) ^ 2 / 4 := by
  rw [persistenceTentPrimitive_def, ite_eq_left hp]
  split_ifs with h1 h2 h3
  · have : p.1 = p.2 := le_antisymm hp (ht.trans h1); simp [this]
  · have h12 : p.1 = p.2 := by linarith
    have htp : t = p.2 := by linarith
    simp [h12, htp]
  · have : t = p.2 := le_antisymm h3 ht; simp [this]
  · rfl

/-- Symmetric clamped quadratic formula for `persistenceTentPrimitive p` whenever $p_1 \le p_2$. -/
theorem persistenceTentPrimitive_eq_clamp {p : ℝ × ℝ} (hp : p.1 ≤ p.2) (t : ℝ) :
    persistenceTentPrimitive p t =
      (min (max (t - p.1) 0) ((p.2 - p.1) / 2)) ^ 2 / 2 + (p.2 - p.1) ^ 2 / 8 -
        (min (max (p.2 - t) 0) ((p.2 - p.1) / 2)) ^ 2 / 2 := by
  rw [persistenceTentPrimitive_def, ite_eq_left hp]
  split_ifs with h1 h2 h3
  · rw [max_eq_right (by linarith), min_eq_left (by linarith),
      max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), min_eq_right (by linarith),
      max_eq_left (by linarith), min_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith), min_eq_left (by linarith)]; ring

private lemma persistenceTentPrimitive_eq_hinge {p : ℝ × ℝ} (hp : p.1 ≤ p.2) (t : ℝ) :
    persistenceTentPrimitive p t =
      ((max 0 (t - p.1)) ^ 2 - 2 * (max 0 (t - (p.1 + p.2) / 2)) ^ 2 +
        (max 0 (t - p.2)) ^ 2) / 2 := by
  rw [persistenceTentPrimitive_def, ite_eq_left hp]
  split_ifs with h1 h2 h3
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring

private lemma persistenceTent_eq_hinge {p : ℝ × ℝ} (hp : p.1 ≤ p.2) (t : ℝ) :
    persistenceTent p t =
      max 0 (t - p.1) - 2 * max 0 (t - (p.1 + p.2) / 2) + max 0 (t - p.2) := by
  rw [persistenceTent_eq_ite]; simp only [Set.mem_Icc, Set.mem_Ioc]
  split_ifs with h1 h2
  · rw [max_eq_right (by linarith [h1.1]), max_eq_left (by linarith [h1.2]),
      max_eq_left (by linarith [h1.2])]; ring
  · rw [max_eq_right (by linarith [h2.1]), max_eq_right (by linarith [h2.1]),
      max_eq_left (by linarith [h2.2])]; ring
  · by_cases ht1 : t < p.1
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · push Not at ht1
      have hmid : (p.1 + p.2) / 2 < t := by by_contra! hle; exact h1 ⟨ht1, hle⟩
      have ht2 : p.2 < t := by by_contra! hle; exact h2 ⟨hmid, hle⟩
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring

private lemma hasDerivAt_half_sq_max_zero (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ 2 / 2) (max 0 u) u := by
  have hsq : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := fun x ↦ by
    have h1 := (hasDerivAt_pow 2 x).div_const 2
    rw [show (↑(2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = x by norm_num] at h1
    exact h1
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [max_eq_left hu.le]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with x hx; rw [max_eq_left hx.le]; norm_num
  · have hL : HasDerivWithinAt (fun x : ℝ ↦ (max 0 x) ^ 2 / 2) 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
        (fun x hx ↦ by rw [max_eq_left hx]; norm_num) (by norm_num)
    have hR : HasDerivWithinAt (fun x : ℝ ↦ (max 0 x) ^ 2 / 2) 0 (Set.Ici 0) 0 :=
      (hsq 0).hasDerivWithinAt.congr (fun x hx ↦ by rw [max_eq_right hx]) (by norm_num)
    rw [max_self, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hL.union hR
  · rw [max_eq_right hu.le]
    refine (hsq u).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with x hx; rw [max_eq_right hx.le]

private lemma hasDerivAt_half_sq_max_zero_sub (c t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max 0 (x - c)) ^ 2 / 2) (max 0 (t - c)) t := by
  have h := (hasDerivAt_half_sq_max_zero (t - c)).comp t ((hasDerivAt_id t).sub_const c)
  rw [mul_one] at h; exact h

/-- Everywhere differentiability: `persistenceTentPrimitive p` has derivative `persistenceTent p t`
at every `t : ℝ`. -/
theorem hasDerivAt_persistenceTentPrimitive (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (persistenceTentPrimitive p) (persistenceTent p t) t := by
  by_cases hp : p.1 ≤ p.2
  · have hfun : persistenceTentPrimitive p = fun x ↦
        (max 0 (x - p.1)) ^ 2 / 2 - 2 * ((max 0 (x - (p.1 + p.2) / 2)) ^ 2 / 2) +
          (max 0 (x - p.2)) ^ 2 / 2 := by
      ext x; rw [persistenceTentPrimitive_eq_hinge hp x]; ring
    rw [hfun, persistenceTent_eq_hinge hp t]
    exact ((hasDerivAt_half_sq_max_zero_sub p.1 t).sub
      ((hasDerivAt_half_sq_max_zero_sub ((p.1 + p.2) / 2) t).const_mul 2)).add
      (hasDerivAt_half_sq_max_zero_sub p.2 t)
  · rw [not_le] at hp
    rw [show persistenceTentPrimitive p = fun _ ↦ 0 from funext (persistenceTentPrimitive_of_lt hp),
      persistenceTent_of_le hp.le]
    exact hasDerivAt_const t 0

/-- Pointwise derivative formula: `deriv (persistenceTentPrimitive p) t = persistenceTent p t` for
every $t \in \mathbb{R}$. -/
lemma deriv_persistenceTentPrimitive (p : ℝ × ℝ) (t : ℝ) :
    deriv (persistenceTentPrimitive p) t = persistenceTent p t :=
  (hasDerivAt_persistenceTentPrimitive p t).deriv

/-- Continuous differentiability ($C^1$ regularity) of `persistenceTentPrimitive p` on
$\mathbb{R}$. -/
theorem contDiff_persistenceTentPrimitive (p : ℝ × ℝ) :
    ContDiff ℝ 1 (persistenceTentPrimitive p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_persistenceTentPrimitive p t).differentiableAt, ?_⟩
  rw [show deriv (persistenceTentPrimitive p) = persistenceTent p from
    funext (deriv_persistenceTentPrimitive p)]
  exact continuous_persistenceTent p

/-- Exact closed-form interval integral of `persistenceTent p` on any interval `u..v`. -/
theorem intervalIntegral_persistenceTent (p : ℝ × ℝ) (u v : ℝ) :
    ∫ t in u..v, persistenceTent p t =
      persistenceTentPrimitive p v - persistenceTentPrimitive p u :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_persistenceTentPrimitive p t) (intervalIntegrable_persistenceTent p u v)

/-- Total mass under `persistenceTent p` over any interval `[u, v]` containing `[p.1, p.2]`: for
$p_1 \le p_2$, $u \le p_1$, and $p_2 \le v$, $\int_u^v \Lambda_p(t)\,dt = (p_2 - p_1)^2 / 4$. -/
theorem intervalIntegral_persistenceTent_of_subset {p : ℝ × ℝ} {u v : ℝ} (hp : p.1 ≤ p.2)
    (hu : u ≤ p.1) (hv : p.2 ≤ v) :
    ∫ t in u..v, persistenceTent p t = (p.2 - p.1) ^ 2 / 4 := by
  rw [intervalIntegral_persistenceTent, persistenceTentPrimitive_of_snd_le hp hv,
    persistenceTentPrimitive_of_le_fst hu, sub_zero]

/-- Total mass under a persistence tent: for $p_1 \le p_2$,
$\int_{p_1}^{p_2} \Lambda_p(t)\,dt = (p_2 - p_1)^2 / 4$. -/
theorem intervalIntegral_persistenceTent_full {p : ℝ × ℝ} (hp : p.1 ≤ p.2) :
    ∫ t in p.1..p.2, persistenceTent p t = (p.2 - p.1) ^ 2 / 4 :=
  intervalIntegral_persistenceTent_of_subset hp le_rfl le_rfl

end PersistenceTent

/-! ### Persistence landscapes on finite diagrams and `PlanarDiagramSpace` -/

section PersistenceLandscape

variable {ι ι₁ ι₂ κ : Type*}

/-- The $k$-th order persistence landscape $\lambda_k(D; t) = \mathrm{kmax}_{i} \Lambda_{D(i)}(t)$
of a finite planar diagram $D : \iota \to \mathbb{R} \times \mathbb{R}$. -/
noncomputable def persistenceLandscape [Fintype ι] (k : ℕ) (D : ι → ℝ × ℝ) (t : ℝ) : ℝ :=
  Multiset.kthMax k (Finset.univ.val.map fun i ↦ persistenceTent (D i) t)

/-- Definitional unfolding of `persistenceLandscape`. -/
lemma persistenceLandscape_def [Fintype ι] (k : ℕ) (D : ι → ℝ × ℝ) (t : ℝ) :
    persistenceLandscape k D t =
      Multiset.kthMax k (Finset.univ.val.map fun i ↦ persistenceTent (D i) t) := by
  unfold persistenceLandscape; rfl

/-- The $0$-th order persistence landscape vanishes identically. -/
@[simp, grind =]
lemma persistenceLandscape_zero [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) :
    persistenceLandscape 0 D t = 0 := by simp [persistenceLandscape_def]

/-- On an empty index type, `persistenceLandscape` vanishes identically. -/
@[simp, grind =]
lemma persistenceLandscape_of_isEmpty [Fintype ι] [IsEmpty ι] (k : ℕ) (D : ι → ℝ × ℝ) (t : ℝ) :
    persistenceLandscape k D t = 0 := by simp [persistenceLandscape_def]

/-- Bijective reindexing invariance of `persistenceLandscape`. -/
theorem persistenceLandscape_comp_equiv [Fintype ι] [Fintype κ] (k : ℕ) (D : ι → ℝ × ℝ)
    (e : κ ≃ ι) (t : ℝ) :
    persistenceLandscape k (D ∘ e) t = persistenceLandscape k D t := by
  rw [persistenceLandscape_def, persistenceLandscape_def]
  have hval : Finset.univ.val.map e = (Finset.univ : Finset ι).val := by
    simp [← congrArg Finset.val (Finset.map_univ_equiv e)]
  have hmap : (Finset.univ.val.map fun i : κ ↦ persistenceTent ((D ∘ e) i) t) =
      (Finset.univ.val.map e).map fun i : ι ↦ persistenceTent (D i) t := by
    rw [Multiset.map_map]; rfl
  rw [hmap, hval]

/-- Appending any family of diagonal points leaves `persistenceLandscape` unchanged. -/
theorem persistenceLandscape_sumElim_diagonal_right [Fintype ι] [Fintype κ] (k : ℕ)
    (D : ι → ℝ × ℝ) {ΔK : κ → ℝ × ℝ} (hΔ : ∀ j : κ, ΔK j ∈ Set.diagonal ℝ) (t : ℝ) :
    persistenceLandscape k (Sum.elim D ΔK) t = persistenceLandscape k D t := by
  rw [persistenceLandscape_def, persistenceLandscape_def]
  have huniv : (Finset.univ : Finset (ι ⊕ κ)).val =
      Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr := by
    rw [← Finset.univ_disjSum_univ]; rfl
  have hrep : (Finset.univ.val.map Sum.inr).map (fun x ↦ persistenceTent (Sum.elim D ΔK x) t) =
      Multiset.replicate (Fintype.card κ) 0 := by
    rw [Multiset.map_map, Multiset.eq_replicate]
    refine ⟨by simp, fun y hy ↦ ?_⟩
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hy
    exact persistenceTent_of_mem_diagonal (hΔ j) t
  have hleft : (Finset.univ.val.map Sum.inl).map (fun x ↦ persistenceTent (Sum.elim D ΔK x) t) =
      Finset.univ.val.map fun i ↦ persistenceTent (D i) t := by
    rw [Multiset.map_map]; rfl
  rw [huniv, Multiset.map_add, add_comm, hrep, hleft]
  exact Multiset.kthMax_replicate_zero_add fun y hy ↦ by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hy; exact persistenceTent_nonneg _ _

/-- Representation of `persistenceLandscape` via `offDiagMultiset`. -/
theorem persistenceLandscape_eq_kthMax_offDiagMultiset [Fintype ι] (k : ℕ) (D : ι → ℝ × ℝ)
    (t : ℝ) :
    persistenceLandscape k D t =
      Multiset.kthMax k ((offDiagMultiset D).map fun p ↦ persistenceTent p t) := by
  classical
  rw [persistenceLandscape_def, offDiagMultiset_def,
    show (Finset.univ.val.map fun i ↦ persistenceTent (D i) t) =
      (Finset.univ.val.map D).map fun p ↦ persistenceTent p t by rw [Multiset.map_map]; rfl]
  exact Multiset.kthMax_map_filter_eq k (Finset.univ.val.map D) (fun p ↦ persistenceTent p t)
    (fun p ↦ p.1 ≠ p.2) (fun p _ ↦ persistenceTent_nonneg p t) fun p _ hp ↦ by
      push Not at hp; exact persistenceTent_of_mem_diagonal hp t

/-- Off-diagonal multiset invariance: equal `offDiagMultiset` implies identical persistence
landscapes. -/
theorem persistenceLandscape_eq_of_offDiagMultiset_eq [Fintype ι₁] [Fintype ι₂]
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} (h : offDiagMultiset D₁ = offDiagMultiset D₂)
    (k : ℕ) (t : ℝ) :
    persistenceLandscape k D₁ t = persistenceLandscape k D₂ t := by
  rw [persistenceLandscape_eq_kthMax_offDiagMultiset,
    persistenceLandscape_eq_kthMax_offDiagMultiset, h]

/-- Descent of the $k$-th order persistence landscape to `PlanarDiagramSpace`. -/
noncomputable def PlanarDiagramSpace.persistenceLandscape (k : ℕ) (P : PlanarDiagramSpace)
    (t : ℝ) : ℝ :=
  Multiset.kthMax k (P.offDiagMultiset.map fun p ↦ persistenceTent p t)

/-- Definitional formula for `PlanarDiagramSpace.persistenceLandscape`. -/
lemma PlanarDiagramSpace.persistenceLandscape_def (k : ℕ) (P : PlanarDiagramSpace) (t : ℝ) :
    PlanarDiagramSpace.persistenceLandscape k P t =
      Multiset.kthMax k (P.offDiagMultiset.map fun p ↦ persistenceTent p t) := by
  unfold PlanarDiagramSpace.persistenceLandscape; rfl

/-- Evaluation of `PlanarDiagramSpace.persistenceLandscape` on `PlanarDiagramSpace.ofFamily D`. -/
@[simp, grind =]
theorem PlanarDiagramSpace.persistenceLandscape_ofFamily [Fintype ι] (k : ℕ)
    (D : ι → ℝ × ℝ) (t : ℝ) :
    PlanarDiagramSpace.persistenceLandscape k (PlanarDiagramSpace.ofFamily D) t =
      AlgebraicTopology.persistenceLandscape k D t := by
  rw [PlanarDiagramSpace.persistenceLandscape_def, PlanarDiagramSpace.offDiagMultiset_ofFamily,
    persistenceLandscape_eq_kthMax_offDiagMultiset]

/-- Nonnegativity of `persistenceLandscape`. -/
theorem persistenceLandscape_nonneg [Fintype ι] (k : ℕ) (D : ι → ℝ × ℝ) (t : ℝ) :
    0 ≤ persistenceLandscape k D t :=
  Multiset.kthMax_nonneg fun y hy ↦ by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hy; exact persistenceTent_nonneg _ _

/-- Order antitonicity: for $1 \le k \le l$,
`persistenceLandscape l D t ≤ persistenceLandscape k D t`. -/
theorem persistenceLandscape_antitone_order [Fintype ι] {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l)
    (D : ι → ℝ × ℝ) (t : ℝ) :
    persistenceLandscape l D t ≤ persistenceLandscape k D t :=
  Multiset.kthMax_antitone hk hkl fun y hy ↦ by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hy; exact persistenceTent_nonneg _ _

/-- Explicit $1$-Lipschitz bound in time for `persistenceLandscape k D`. -/
lemma abs_persistenceLandscape_sub_time_le [Fintype ι] (k : ℕ) (D : ι → ℝ × ℝ) (s t : ℝ) :
    |persistenceLandscape k D s - persistenceLandscape k D t| ≤ |s - t| := by
  rw [persistenceLandscape_def, persistenceLandscape_def]
  refine Multiset.abs_kthMax_map_sub_le (fun _ ↦ persistenceTent_nonneg _ _)
    (fun _ ↦ persistenceTent_nonneg _ _) (PEquiv.refl ι) (abs_nonneg (s - t))
    (fun i j hij ↦ ?_) (by simp) (by simp) k
  simp only [PEquiv.refl_apply, Option.some.injEq] at hij; subst hij
  exact abs_persistenceTent_sub_time_le (D i) s t

/-- Every persistence landscape function `persistenceLandscape k D` is $1$-Lipschitz in time. -/
theorem lipschitzWith_persistenceLandscape_time [Fintype ι] (k : ℕ) (D : ι → ℝ × ℝ) :
    LipschitzWith 1 (persistenceLandscape k D) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    simpa [Real.dist_eq] using abs_persistenceLandscape_sub_time_le k D s t

/-- Continuity in time of `persistenceLandscape k D`. -/
theorem continuous_persistenceLandscape_time [Fintype ι] (k : ℕ) (D : ι → ℝ × ℝ) :
    Continuous (persistenceLandscape k D) :=
  (lipschitzWith_persistenceLandscape_time k D).continuous

/-- Interval integrability of `persistenceLandscape k D` on every interval `u..v`. -/
theorem intervalIntegrable_persistenceLandscape [Fintype ι] (k : ℕ) (D : ι → ℝ × ℝ)
    (u v : ℝ) : IntervalIntegrable (persistenceLandscape k D) MeasureTheory.volume u v :=
  (continuous_persistenceLandscape_time k D).intervalIntegrable u v

/-- Bubenik's $L^\infty$ bottleneck stability: a diagonal-padded $L^\infty$ $\delta$-matching
between $D_1$ and $D_2$ bounds $|\lambda_k(D_1; t) - \lambda_k(D_2; t)| \le \delta$. -/
theorem abs_persistenceLandscape_sub_le_of_isDiagBottleneckMatched [Fintype ι₁] [Fintype ι₂]
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {δ : ℝ} (h : IsDiagBottleneckMatched D₁ D₂ δ)
    (k : ℕ) (t : ℝ) :
    |persistenceLandscape k D₁ t - persistenceLandscape k D₂ t| ≤ δ := by
  rcases (isDiagBottleneckMatched_iff D₁ D₂ δ).mp h with ⟨hδ, m, hpair, hleft, hright⟩
  rw [persistenceLandscape_def, persistenceLandscape_def]
  exact Multiset.abs_kthMax_map_sub_le (fun _ ↦ persistenceTent_nonneg _ _)
    (fun _ ↦ persistenceTent_nonneg _ _) m hδ
    (fun i j hij ↦ (abs_persistenceTent_sub_le_dist (D₁ i) (D₂ j) t).trans (hpair i j hij))
    (fun i hi ↦ (persistenceTent_le_dist_diagonalProj (D₁ i) t).trans (hleft i hi))
    (fun j hj ↦ (persistenceTent_le_dist_diagonalProj (D₂ j) t).trans (hright j hj)) k

/-- Planar $\ell_1$ bottleneck stability: $|\lambda_k(D_1; t) - \lambda_k(D_2; t)| \le
\mathrm{planarBottleneckDist}(D_1, D_2)$. -/
theorem abs_persistenceLandscape_sub_le_planarBottleneckDist [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (k : ℕ) (t : ℝ) :
    |persistenceLandscape k D₁ t - persistenceLandscape k D₂ t| ≤ planarBottleneckDist D₁ D₂ :=
  abs_persistenceLandscape_sub_le_of_isDiagBottleneckMatched
    (isDiagBottleneckMatched_of_planarBottleneckDist_le le_rfl) k t

private lemma exists_ofFamily_eq (P : PlanarDiagramSpace) :
    ∃ (n : ℕ) (D : Fin n → ℝ × ℝ), PlanarDiagramSpace.ofFamily D = P := by
  obtain ⟨x, hx⟩ := @Quotient.exists_rep RawPlanarDiagram instSetoidRawPlanarDiagram P
  refine ⟨x.1, x.2, ?_⟩
  rw [← hx, PlanarDiagramSpace.ofFamily_def]
  refine Quotient.sound ((rawPlanarDiagram_equiv_iff _ x).mpr ?_)
  have h := planarBottleneckDist_comp_equiv_left x.2 x.2 (Fintype.equivFin (Fin x.1)).symm
  simpa [planarBottleneckDist_self] using h

/-- Stability on `PlanarDiagramSpace`: `fun P ↦ PlanarDiagramSpace.persistenceLandscape k P t` is
$1$-Lipschitz in the planar $\ell_1$ bottleneck metric. -/
theorem PlanarDiagramSpace.lipschitzWith_persistenceLandscape (k : ℕ) (t : ℝ) :
    LipschitzWith 1 (fun P : PlanarDiagramSpace ↦
      PlanarDiagramSpace.persistenceLandscape k P t) := by
  refine LipschitzWith.of_dist_le_mul fun P Q ↦ ?_
  obtain ⟨_, D₁, rfl⟩ := exists_ofFamily_eq P; obtain ⟨_, D₂, rfl⟩ := exists_ofFamily_eq Q
  rw [NNReal.coe_one, one_mul, Real.dist_eq, PlanarDiagramSpace.persistenceLandscape_ofFamily,
    PlanarDiagramSpace.persistenceLandscape_ofFamily, PlanarDiagramSpace.dist_ofFamily]
  exact abs_persistenceLandscape_sub_le_planarBottleneckDist D₁ D₂ k t

/-- Nonnegativity of `PlanarDiagramSpace.persistenceLandscape`. -/
theorem PlanarDiagramSpace.persistenceLandscape_nonneg (k : ℕ) (P : PlanarDiagramSpace) (t : ℝ) :
    0 ≤ PlanarDiagramSpace.persistenceLandscape k P t := by
  obtain ⟨_, D, rfl⟩ := exists_ofFamily_eq P
  rw [PlanarDiagramSpace.persistenceLandscape_ofFamily]
  exact AlgebraicTopology.persistenceLandscape_nonneg k D t

/-- Order antitonicity on `PlanarDiagramSpace` for $1 \le k \le l$. -/
theorem PlanarDiagramSpace.persistenceLandscape_antitone_order {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l)
    (P : PlanarDiagramSpace) (t : ℝ) :
    PlanarDiagramSpace.persistenceLandscape l P t ≤
      PlanarDiagramSpace.persistenceLandscape k P t := by
  obtain ⟨_, D, rfl⟩ := exists_ofFamily_eq P
  simp_rw [PlanarDiagramSpace.persistenceLandscape_ofFamily]
  exact AlgebraicTopology.persistenceLandscape_antitone_order hk hkl D t

/-- Time $1$-Lipschitz continuity of `PlanarDiagramSpace.persistenceLandscape k P`. -/
theorem PlanarDiagramSpace.lipschitzWith_persistenceLandscape_time (k : ℕ)
    (P : PlanarDiagramSpace) : LipschitzWith 1 (PlanarDiagramSpace.persistenceLandscape k P) := by
  obtain ⟨_, D, rfl⟩ := exists_ofFamily_eq P
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  simp_rw [PlanarDiagramSpace.persistenceLandscape_ofFamily]
  simpa [Real.dist_eq] using abs_persistenceLandscape_sub_time_le k D s t

/-- Interval integrability of `PlanarDiagramSpace.persistenceLandscape k P`. -/
theorem PlanarDiagramSpace.intervalIntegrable_persistenceLandscape (k : ℕ)
    (P : PlanarDiagramSpace) (u v : ℝ) :
    IntervalIntegrable (PlanarDiagramSpace.persistenceLandscape k P) MeasureTheory.volume u v :=
  (PlanarDiagramSpace.lipschitzWith_persistenceLandscape_time k P).continuous.intervalIntegrable
    u v

end PersistenceLandscape

/-! ### Persistence silhouettes on finite diagrams and `PlanarDiagramSpace` -/

section PersistenceSilhouette

variable {ι κ : Type*}

/-- The $p$-th power persistence silhouette
$\phi_p(D; t) = \frac{\sum_i |d_i - b_i|^p \Lambda_{(b_i, d_i)}(t)}{\sum_i |d_i - b_i|^p}$
of a finite planar diagram $D : \iota \to \mathbb{R} \times \mathbb{R}$, returning $0$ when the
total weight vanishes. -/
noncomputable def persistenceSilhouette [Fintype ι] (p : ℝ) (D : ι → ℝ × ℝ) (t : ℝ) : ℝ :=
  (∑ i, |(D i).2 - (D i).1| ^ p * persistenceTent (D i) t) / (∑ i, |(D i).2 - (D i).1| ^ p)

/-- Definitional unfolding of `persistenceSilhouette`. -/
lemma persistenceSilhouette_def [Fintype ι] (p : ℝ) (D : ι → ℝ × ℝ) (t : ℝ) :
    persistenceSilhouette p D t =
      (∑ i, |(D i).2 - (D i).1| ^ p * persistenceTent (D i) t) /
        (∑ i, |(D i).2 - (D i).1| ^ p) := by
  unfold persistenceSilhouette; rfl

/-- On an empty index type, `persistenceSilhouette` vanishes identically. -/
@[simp, grind =]
lemma persistenceSilhouette_of_isEmpty [Fintype ι] [IsEmpty ι] (p : ℝ) (D : ι → ℝ × ℝ)
    (t : ℝ) : persistenceSilhouette p D t = 0 := by simp [persistenceSilhouette_def]

/-- Bijective reindexing invariance of `persistenceSilhouette`. -/
theorem persistenceSilhouette_comp_equiv [Fintype ι] [Fintype κ] (p : ℝ) (D : ι → ℝ × ℝ)
    (e : κ ≃ ι) (t : ℝ) :
    persistenceSilhouette p (D ∘ e) t = persistenceSilhouette p D t := by
  rw [persistenceSilhouette_def, persistenceSilhouette_def]
  have hnum := Equiv.sum_comp e fun i ↦ |(D i).2 - (D i).1| ^ p * persistenceTent (D i) t
  have hden := Equiv.sum_comp e fun i ↦ |(D i).2 - (D i).1| ^ p
  simp only [Function.comp_apply]
  rw [hnum, hden]

/-- For $p > 0$, appending any family of diagonal points leaves `persistenceSilhouette`
unchanged. -/
theorem persistenceSilhouette_sumElim_diagonal_right [Fintype ι] [Fintype κ] {p : ℝ} (hp : 0 < p)
    (D : ι → ℝ × ℝ) {ΔK : κ → ℝ × ℝ} (hΔ : ∀ j : κ, ΔK j ∈ Set.diagonal ℝ) (t : ℝ) :
    persistenceSilhouette p (Sum.elim D ΔK) t = persistenceSilhouette p D t := by
  rw [persistenceSilhouette_def, persistenceSilhouette_def, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hzero_num : ∑ j : κ, |(ΔK j).2 - (ΔK j).1| ^ p * persistenceTent (ΔK j) t = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hj : (ΔK j).1 = (ΔK j).2 := hΔ j; simp [hj, Real.zero_rpow hp.ne']
  have hzero_den : ∑ j : κ, |(ΔK j).2 - (ΔK j).1| ^ p = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hj : (ΔK j).1 = (ΔK j).2 := hΔ j; simp [hj, Real.zero_rpow hp.ne']
  rw [hzero_num, hzero_den, add_zero, add_zero]

/-- Persistence silhouette descended to `PlanarDiagramSpace` via `offDiagMultiset`. -/
noncomputable def PlanarDiagramSpace.persistenceSilhouette (p : ℝ) (P : PlanarDiagramSpace)
    (t : ℝ) : ℝ :=
  (P.offDiagMultiset.map fun q ↦ |q.2 - q.1| ^ p * persistenceTent q t).sum /
    (P.offDiagMultiset.map fun q ↦ |q.2 - q.1| ^ p).sum

/-- Definitional formula for `PlanarDiagramSpace.persistenceSilhouette`. -/
lemma PlanarDiagramSpace.persistenceSilhouette_def (p : ℝ) (P : PlanarDiagramSpace) (t : ℝ) :
    PlanarDiagramSpace.persistenceSilhouette p P t =
      (P.offDiagMultiset.map fun q ↦ |q.2 - q.1| ^ p * persistenceTent q t).sum /
        (P.offDiagMultiset.map fun q ↦ |q.2 - q.1| ^ p).sum := by
  unfold PlanarDiagramSpace.persistenceSilhouette; rfl

private lemma multiset_map_sum_filter_eq {α : Type*} (m : Multiset α) (g : α → ℝ)
    (pred : α → Prop) [DecidablePred pred] (hzero : ∀ a ∈ m, ¬ pred a → g a = 0) :
    ((m.filter pred).map g).sum = (m.map g).sum := by
  have hkill : ((m.filter fun a ↦ ¬ pred a).map g).sum = 0 := by
    refine Multiset.sum_eq_zero fun y hy ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
    exact hzero a (Multiset.mem_filter.mp ha).1 (Multiset.mem_filter.mp ha).2
  conv_rhs => rw [← Multiset.filter_add_not pred m, Multiset.map_add, Multiset.sum_add,
    hkill, add_zero]

/-- For $p > 0$, `PlanarDiagramSpace.persistenceSilhouette` evaluates on
`PlanarDiagramSpace.ofFamily D` to `persistenceSilhouette p D t`. -/
@[simp, grind =]
theorem PlanarDiagramSpace.persistenceSilhouette_ofFamily [Fintype ι] {p : ℝ} (hp : 0 < p)
    (D : ι → ℝ × ℝ) (t : ℝ) :
    PlanarDiagramSpace.persistenceSilhouette p (PlanarDiagramSpace.ofFamily D) t =
      AlgebraicTopology.persistenceSilhouette p D t := by
  classical
  rw [PlanarDiagramSpace.persistenceSilhouette_def, PlanarDiagramSpace.offDiagMultiset_ofFamily,
    offDiagMultiset_def, AlgebraicTopology.persistenceSilhouette_def]
  have hsum : ∀ g : ℝ × ℝ → ℝ, (∀ q : ℝ × ℝ, q.1 = q.2 → g q = 0) →
      (((Finset.univ.val.map D).filter fun q ↦ q.1 ≠ q.2).map g).sum = ∑ i : ι, g (D i) := by
    intro g hg
    rw [multiset_map_sum_filter_eq _ g _ fun q _ hq ↦ hg q (not_not.mp hq),
      Multiset.map_map, ← Finset.sum_eq_multiset_sum]
    rfl
  rw [hsum _ fun q hq ↦ by simp [hq, Real.zero_rpow hp.ne'],
    hsum _ fun q hq ↦ by simp [hq, Real.zero_rpow hp.ne']]

/-- Nonnegativity of `persistenceSilhouette`. -/
theorem persistenceSilhouette_nonneg [Fintype ι] (p : ℝ) (D : ι → ℝ × ℝ) (t : ℝ) :
    0 ≤ persistenceSilhouette p D t := by
  rw [persistenceSilhouette_def]
  exact div_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
      (persistenceTent_nonneg _ _))
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)

/-- Any $p$-th power persistence silhouette is bounded above by the first-order persistence
landscape: $\phi_p(D; t) \le \lambda_1(D; t)$. -/
theorem persistenceSilhouette_le_persistenceLandscape_one [Fintype ι] (p : ℝ) (D : ι → ℝ × ℝ)
    (t : ℝ) : persistenceSilhouette p D t ≤ persistenceLandscape 1 D t := by
  rw [persistenceSilhouette_def]
  set W : ℝ := ∑ i : ι, |(D i).2 - (D i).1| ^ p
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rcases hW_nonneg.eq_or_lt with hW0 | hWpos
  · rw [← hW0, div_zero]; exact persistenceLandscape_nonneg 1 D t
  · rw [div_le_iff₀ hWpos]
    calc ∑ i : ι, |(D i).2 - (D i).1| ^ p * persistenceTent (D i) t
        ≤ ∑ i : ι, |(D i).2 - (D i).1| ^ p * persistenceLandscape 1 D t := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) p)
          rw [persistenceLandscape_def]
          exact Multiset.le_kthMax_one (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
      _ = persistenceLandscape 1 D t * W := by rw [← Finset.sum_mul, mul_comm]

/-- Explicit $1$-Lipschitz inequality in time for `persistenceSilhouette p D`. -/
lemma abs_persistenceSilhouette_sub_time_le [Fintype ι] (p : ℝ) (D : ι → ℝ × ℝ) (s t : ℝ) :
    |persistenceSilhouette p D s - persistenceSilhouette p D t| ≤ |s - t| := by
  rw [persistenceSilhouette_def, persistenceSilhouette_def]
  set W : ℝ := ∑ i : ι, |(D i).2 - (D i).1| ^ p
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rcases hW_nonneg.eq_or_lt with hW0 | hWpos
  · rw [← hW0, div_zero, div_zero, sub_self, abs_zero]; exact abs_nonneg _
  · rw [← sub_div, abs_div, abs_of_pos hWpos, div_le_iff₀ hWpos]
    have hsub : (∑ i : ι, |(D i).2 - (D i).1| ^ p * persistenceTent (D i) s) -
          (∑ i : ι, |(D i).2 - (D i).1| ^ p * persistenceTent (D i) t) =
        ∑ i : ι, |(D i).2 - (D i).1| ^ p * (persistenceTent (D i) s - persistenceTent (D i) t) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsub]
    calc |∑ i : ι, |(D i).2 - (D i).1| ^ p * (persistenceTent (D i) s - persistenceTent (D i) t)|
        ≤ ∑ i : ι, |(|(D i).2 - (D i).1| ^ p *
            (persistenceTent (D i) s - persistenceTent (D i) t))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : ι,
            |(D i).2 - (D i).1| ^ p * |persistenceTent (D i) s - persistenceTent (D i) t| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      _ ≤ ∑ i : ι, |(D i).2 - (D i).1| ^ p * |s - t| :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (abs_persistenceTent_sub_time_le (D i) s t) (Real.rpow_nonneg (abs_nonneg _) p)
      _ = |s - t| * W := by rw [← Finset.sum_mul, mul_comm]

/-- Every persistence silhouette function `persistenceSilhouette p D` is $1$-Lipschitz in time. -/
theorem lipschitzWith_persistenceSilhouette [Fintype ι] (p : ℝ) (D : ι → ℝ × ℝ) :
    LipschitzWith 1 (persistenceSilhouette p D) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    simpa [Real.dist_eq] using abs_persistenceSilhouette_sub_time_le p D s t

/-- Continuity in time of `persistenceSilhouette p D`. -/
theorem continuous_persistenceSilhouette [Fintype ι] (p : ℝ) (D : ι → ℝ × ℝ) :
    Continuous (persistenceSilhouette p D) :=
  (lipschitzWith_persistenceSilhouette p D).continuous

/-- Interval integrability of `persistenceSilhouette p D` on every interval `u..v`. -/
theorem intervalIntegrable_persistenceSilhouette [Fintype ι] (p : ℝ) (D : ι → ℝ × ℝ)
    (u v : ℝ) : IntervalIntegrable (persistenceSilhouette p D) MeasureTheory.volume u v :=
  (continuous_persistenceSilhouette p D).intervalIntegrable u v

/-- Exact closed-form interval integral of `persistenceSilhouette p D` on `u..v`. -/
theorem intervalIntegral_persistenceSilhouette [Fintype ι] (p : ℝ) (D : ι → ℝ × ℝ)
    (u v : ℝ) :
    ∫ t in u..v, persistenceSilhouette p D t =
      (∑ i, |(D i).2 - (D i).1| ^ p *
          (persistenceTentPrimitive (D i) v - persistenceTentPrimitive (D i) u)) /
        (∑ i, |(D i).2 - (D i).1| ^ p) := by
  simp_rw [persistenceSilhouette_def]
  rw [intervalIntegral.integral_div]
  congr 1
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (intervalIntegrable_persistenceTent (D i) u v).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral_persistenceTent]

/-- Exact closed-form interval integral of `persistenceSilhouette p D` for $p \ge 0$ over any
interval `[u, v]` containing every bar `[D(i)_1, D(i)_2]` (with $D(i)_1 \le D(i)_2$):
$\int_u^v \phi_p(D; t)\,dt = \frac{\sum_i (d_i - b_i)^{p + 2}}{4 \sum_i (d_i - b_i)^p}$. -/
theorem intervalIntegral_persistenceSilhouette_of_subset [Fintype ι] {p : ℝ} (hp : 0 ≤ p)
    {D : ι → ℝ × ℝ} {u v : ℝ} (hD : ∀ i, (D i).1 ≤ (D i).2)
    (hu : ∀ i, u ≤ (D i).1) (hv : ∀ i, (D i).2 ≤ v) :
    ∫ t in u..v, persistenceSilhouette p D t =
      (∑ i, ((D i).2 - (D i).1) ^ (p + 2)) / (4 * ∑ i, ((D i).2 - (D i).1) ^ p) := by
  rw [intervalIntegral_persistenceSilhouette]
  have hden : (∑ i, |(D i).2 - (D i).1| ^ p) = ∑ i, ((D i).2 - (D i).1) ^ p :=
    Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (sub_nonneg.mpr (hD i))]
  have hnum : (∑ i, |(D i).2 - (D i).1| ^ p *
        (persistenceTentPrimitive (D i) v - persistenceTentPrimitive (D i) u)) =
      (∑ i, ((D i).2 - (D i).1) ^ (p + 2)) / 4 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (hD i)), persistenceTentPrimitive_of_snd_le (hD i) (hv i),
      persistenceTentPrimitive_of_le_fst (hu i), sub_zero]
    rcases (sub_nonneg.mpr (hD i)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith : p + 2 ≠ 0)]; ring
    · rw [Real.rpow_add hpos p 2, Real.rpow_two]; ring
  rw [hnum, hden, div_div, mul_comm 4]

private lemma persistenceSilhouette_eq_offDiag_family (p : ℝ) (P : PlanarDiagramSpace) :
    ∃ (n : ℕ) (D : Fin n → ℝ × ℝ),
      PlanarDiagramSpace.persistenceSilhouette p P =
        AlgebraicTopology.persistenceSilhouette p D := by
  set L := P.offDiagMultiset.toList
  refine ⟨L.length, fun i ↦ L[i], ?_⟩
  have hof : List.ofFn (fun i : Fin L.length ↦ L[i]) = L := List.ofFn_getElem
  have hmap : Finset.univ.val.map (fun i : Fin L.length ↦ L[i]) = P.offDiagMultiset := by
    rw [Fin.univ_val_map, hof, Multiset.coe_toList]
  ext t
  rw [PlanarDiagramSpace.persistenceSilhouette_def, AlgebraicTopology.persistenceSilhouette_def]
  conv_lhs => rw [← hmap]
  rw [Multiset.map_map, Multiset.map_map, ← Finset.sum_eq_multiset_sum,
    ← Finset.sum_eq_multiset_sum]
  rfl

/-- Nonnegativity of `PlanarDiagramSpace.persistenceSilhouette`. -/
theorem PlanarDiagramSpace.persistenceSilhouette_nonneg (p : ℝ) (P : PlanarDiagramSpace)
    (t : ℝ) : 0 ≤ PlanarDiagramSpace.persistenceSilhouette p P t := by
  obtain ⟨_, D, hD⟩ := persistenceSilhouette_eq_offDiag_family p P
  rw [hD]
  exact AlgebraicTopology.persistenceSilhouette_nonneg p D t

/-- For $p > 0$, `PlanarDiagramSpace.persistenceSilhouette p P t` is bounded above by
`PlanarDiagramSpace.persistenceLandscape 1 P t`. -/
theorem PlanarDiagramSpace.persistenceSilhouette_le_persistenceLandscape_one {p : ℝ} (hp : 0 < p)
    (P : PlanarDiagramSpace) (t : ℝ) :
    PlanarDiagramSpace.persistenceSilhouette p P t ≤
      PlanarDiagramSpace.persistenceLandscape 1 P t := by
  obtain ⟨_, D, rfl⟩ := exists_ofFamily_eq P
  rw [PlanarDiagramSpace.persistenceSilhouette_ofFamily hp,
    PlanarDiagramSpace.persistenceLandscape_ofFamily]
  exact AlgebraicTopology.persistenceSilhouette_le_persistenceLandscape_one p D t

/-- Time $1$-Lipschitz continuity of `PlanarDiagramSpace.persistenceSilhouette p P`. -/
theorem PlanarDiagramSpace.lipschitzWith_persistenceSilhouette (p : ℝ) (P : PlanarDiagramSpace) :
    LipschitzWith 1 (PlanarDiagramSpace.persistenceSilhouette p P) := by
  obtain ⟨_, D, hD⟩ := persistenceSilhouette_eq_offDiag_family p P
  rw [hD]
  exact AlgebraicTopology.lipschitzWith_persistenceSilhouette p D

/-- Interval integrability of `PlanarDiagramSpace.persistenceSilhouette p P`. -/
theorem PlanarDiagramSpace.intervalIntegrable_persistenceSilhouette (p : ℝ)
    (P : PlanarDiagramSpace) (u v : ℝ) :
    IntervalIntegrable (PlanarDiagramSpace.persistenceSilhouette p P) MeasureTheory.volume u v :=
  (PlanarDiagramSpace.lipschitzWith_persistenceSilhouette p P).continuous.intervalIntegrable u v

end PersistenceSilhouette

/-! ### Positive and negative benchmarks on `{(0, 4), (1, 3)}` -/

section Benchmarks

/-- Concrete positive evaluations of `persistenceLandscape` at $t = 2$ on the two-bar diagram
$\{(0, 4), (1, 3)\}$: $\lambda_1(2) = 2$, $\lambda_2(2) = 1$, $\lambda_3(2) = 0$. -/
theorem persistenceLandscape_twoBar_eval :
    let D : Fin 2 → ℝ × ℝ := ![((0 : ℝ), 4), ((1 : ℝ), 3)]
    persistenceLandscape 1 D 2 = 2 ∧
      persistenceLandscape 2 D 2 = 1 ∧
      persistenceLandscape 3 D 2 = 0 := by
  intro D
  have hmap : (Finset.univ.val.map fun i : Fin 2 ↦ persistenceTent (D i) 2) =
      ({2, 1} : Multiset ℝ) := by
    rw [Fin.univ_val_map, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [Fin.isValue, Matrix.cons_val_zero, persistenceTent_apply, D]
    norm_num; rfl
  have hsort : ({2, 1} : Multiset ℝ).sort (· ≥ ·) = [2, 1] := by
    rw [show ({2, 1} : Multiset ℝ) = (2 : ℝ) ::ₘ {(1 : ℝ)} from rfl]
    rw [Multiset.sort_cons (2 : ℝ) {(1 : ℝ)} (· ≥ ·) (fun b hb ↦ by simp at hb; linarith),
      Multiset.sort_singleton]
  refine ⟨?_, ?_, ?_⟩
  · rw [persistenceLandscape_def, hmap, Multiset.kthMax_def, ite_eq_right (by omega), hsort]; simp
  · rw [persistenceLandscape_def, hmap, Multiset.kthMax_def, ite_eq_right (by omega), hsort]; simp
  · rw [persistenceLandscape_def, hmap]; exact Multiset.kthMax_of_card_lt (by simp)

/-- Concrete evaluation of `persistenceSilhouette 1` at $t = 2$ on $\{(0, 4), (1, 3)\}$:
$\phi_1(2) = 5/3$. -/
theorem persistenceSilhouette_twoBar_eval :
    persistenceSilhouette 1 (![((0 : ℝ), 4), ((1 : ℝ), 3)] : Fin 2 → ℝ × ℝ) 2 = 5 / 3 := by
  rw [persistenceSilhouette_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    persistenceTent_apply, Real.rpow_one]
  norm_num

/-- Exact integral of `persistenceSilhouette 1` over $[0, 4]$ on $\{(0, 4), (1, 3)\}$:
$\int_0^4 \phi_1(t)\,dt = 3$. -/
theorem intervalIntegral_persistenceSilhouette_twoBar :
    ∫ t in (0 : ℝ)..4,
      persistenceSilhouette 1 (![((0 : ℝ), 4), ((1 : ℝ), 3)] : Fin 2 → ℝ × ℝ) t = 3 := by
  rw [intervalIntegral_persistenceSilhouette, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    persistenceTentPrimitive_def, Real.rpow_one]
  norm_num

/-- Negative benchmark (sharpness of nonnegativity in `Multiset.kthMax`): on `{-2}`, both
order antitonicity and zero-padding invariance fail. -/
theorem kthMax_neg_counterexample :
    ¬ (Multiset.kthMax 2 ({(-2 : ℝ)} : Multiset ℝ) ≤
        Multiset.kthMax 1 ({(-2 : ℝ)} : Multiset ℝ)) ∧
      Multiset.kthMax 1 (0 ::ₘ ({(-2 : ℝ)} : Multiset ℝ)) ≠
        Multiset.kthMax 1 ({(-2 : ℝ)} : Multiset ℝ) := by
  have h1 : Multiset.kthMax 1 ({(-2 : ℝ)} : Multiset ℝ) = -2 := by simp [Multiset.kthMax_singleton]
  have h2 : Multiset.kthMax 2 ({(-2 : ℝ)} : Multiset ℝ) = 0 := by simp [Multiset.kthMax_singleton]
  have hsort : ((0 : ℝ) ::ₘ {(-2 : ℝ)}).sort (· ≥ ·) = [0, -2] := by
    rw [Multiset.sort_cons (0 : ℝ) {(-2 : ℝ)} (· ≥ ·) (fun b hb ↦ by simp at hb; linarith),
      Multiset.sort_singleton]
  have h0 : Multiset.kthMax 1 ((0 : ℝ) ::ₘ {(-2 : ℝ)}) = 0 := by
    rw [Multiset.kthMax_def, ite_eq_right (by omega), hsort]; simp
  exact ⟨by rw [h1, h2]; norm_num, by rw [h0, h1]; norm_num⟩

/-- Negative benchmark (sharpness of $p > 0$ for diagonal invariance of `persistenceSilhouette`):
at $p = 0$, appending the diagonal point $(2, 2)$ changes the silhouette value at $t = 2$. -/
theorem persistenceSilhouette_zero_not_diagonal_invariant :
    persistenceSilhouette 0 (![((0 : ℝ), 4), ((1 : ℝ), 3), ((2 : ℝ), 2)] : Fin 3 → ℝ × ℝ) 2 ≠
      persistenceSilhouette 0 (![((0 : ℝ), 4), ((1 : ℝ), 3)] : Fin 2 → ℝ × ℝ) 2 := by
  rw [persistenceSilhouette_def, persistenceSilhouette_def, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_fin_one, persistenceTent_apply, Real.rpow_zero]
  norm_num

/-- Sharpness of bottleneck stability on `{(0, 4), (1, 3)}` vs `{(0, 4)}`: they are $1$-matched
(and not $1/2$-matched), and their second persistence landscapes at $t = 2$ differ by $1$. -/
theorem persistenceLandscape_twoBar_stability_sharp :
    let D₀ : Fin 2 → ℝ × ℝ := ![((0 : ℝ), 4), ((1 : ℝ), 3)]
    let D₂ : Fin 1 → ℝ × ℝ := ![((0 : ℝ), 4)]
    IsDiagBottleneckMatched D₀ D₂ 1 ∧
      ¬ IsDiagBottleneckMatched D₀ D₂ (1 / 2) ∧
      |persistenceLandscape 2 D₀ 2 - persistenceLandscape 2 D₂ 2| = 1 := by
  intro D₀ D₂
  let m : Fin 2 ≃. Fin 1 :=
    { toFun := fun i ↦ if i = 0 then some 0 else none
      invFun := fun _ ↦ some 0
      inv := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp }
  have hmatch : IsDiagBottleneckMatched D₀ D₂ 1 := by
    rw [isDiagBottleneckMatched_iff]
    refine ⟨zero_le_one, m, fun i j hij ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [m] at hij ⊢; simp [D₀, D₂]
    · fin_cases i <;> simp [m] at hi; rw [dist_diagonalProj]; norm_num [D₀]
    · fin_cases j; simp [m, PEquiv.symm] at hj
  have hnot : ¬ IsDiagBottleneckMatched D₀ D₂ (1 / 2) := by
    rw [isDiagBottleneckMatched_iff]
    rintro ⟨_, m', _, hleft, _⟩
    rcases h0 : m' 0 with _ | j0
    · have hL := hleft 0 h0; rw [dist_diagonalProj] at hL; norm_num [D₀] at hL
    · rcases h1 : m' 1 with _ | j1
      · have hL := hleft 1 h1; rw [dist_diagonalProj] at hL; norm_num [D₀] at hL
      · have hj01 : j0 = j1 := Subsingleton.elim j0 j1; subst hj01
        exact absurd (Option.some.inj (((m'.eq_some_iff).mpr h0).symm.trans
          ((m'.eq_some_iff).mpr h1))) (by decide)
  have hval : |persistenceLandscape 2 D₀ 2 - persistenceLandscape 2 D₂ 2| = 1 := by
    have hD₂ : persistenceLandscape 2 D₂ 2 = 0 := by
      rw [persistenceLandscape_def]; exact Multiset.kthMax_of_card_lt (by simp)
    rw [persistenceLandscape_twoBar_eval.2.1, hD₂]; norm_num
  exact ⟨hmatch, hnot, hval⟩

example : persistenceLandscape 1 (![((0 : ℝ), 4), ((1 : ℝ), 3)] : Fin 2 → ℝ × ℝ) 2 = 2 :=
  persistenceLandscape_twoBar_eval.1

example :
    PlanarDiagramSpace.ofFamily (![((0 : ℝ), 4), ((1 : ℝ), 3), ((2 : ℝ), 2)] : Fin 3 → ℝ × ℝ) =
      PlanarDiagramSpace.ofFamily (![((0 : ℝ), 4), ((1 : ℝ), 3)] : Fin 2 → ℝ × ℝ) := by
  let D₃ : Fin 3 → ℝ × ℝ := ![((0 : ℝ), 4), ((1 : ℝ), 3), ((2 : ℝ), 2)]
  let D₂ : Fin 2 → ℝ × ℝ := ![((0 : ℝ), 4), ((1 : ℝ), 3)]
  let e : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv
  have heq : D₃ ∘ e = Sum.elim D₂ (fun _ : Fin 1 ↦ ((2 : ℝ), 2)) := by
    funext x
    rcases x with i | j
    · fin_cases i <;> rfl
    · fin_cases j; rfl
  rw [← PlanarDiagramSpace.ofFamily_comp_equiv D₃ e, heq]
  exact PlanarDiagramSpace.ofFamily_sumElim_diagonal_right D₂ fun _ ↦ rfl

end Benchmarks

end AlgebraicTopology

end PaperLib
