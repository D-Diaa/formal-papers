/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGirthRegular
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.GroupTheory.TriangleGroup.Basic

import PaperLib.GroupTheory.Coxeter.TriangleShortWords
import PaperLib.GroupTheory.TriangleGroup.Coxeter
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Edge-Girth-Regular Quotient Graphs of `(2, k, g)` Triangle Groups

This module constructs the coset graph `PaperLib.SimpleGraph.triangleQuotientGraph` associated
with a finite-index normal subgroup `N` of the orientation-preserving `(2, k, g)` triangle group
`Δ(2, k, g)` and proves that whenever `k ≥ 3`, `g ≥ 6`, and `N` avoids the finite set
`PaperLib.SimpleGraph.triangleForbiddenSet k g` of nontrivial short alternating words, the
resulting graph is edge-girth-regular with parameters `(v, k, g, 2)` and order
`v = [Δ(2, k, g) : N] / k`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SimpleGraph.triangleQuotientVertex`: the vertex coset space
  `(Δ(2, k, g) ⧸ N) ⧸ ⟨y N⟩` of a normal subgroup `N ⊴ Δ(2, k, g)`.
* `PaperLib.SimpleGraph.triangleQuotientGraph`: the simple graph on `triangleQuotientVertex k g N`
  joining distinct cosets `q H` and `(q · x̄) H`.
* `PaperLib.SimpleGraph.triangleForbiddenSet`: the finite set of nontrivial words of the form
  `y^b` (`b < k`) or `∏_{i < L} (x · y^{a_i})` (`1 ≤ L ≤ g`, `a_i < k`).

## Main results

* `PaperLib.SimpleGraph.triangleQuotientGraph_adj`,
  `PaperLib.SimpleGraph.one_notMem_triangleForbiddenSet`,
  `PaperLib.SimpleGraph.triangleForbiddenSet_zero_left`,
  `PaperLib.SimpleGraph.mem_triangleForbiddenSet_iff`: adjacency and forbidden-set
  characterizations.
* `PaperLib.SimpleGraph.card_triangleQuotientVertex_mul_eq_index`: the vertex-count formula
  `|V| · k = [Δ(2, k, g) : N]` for finite-index `N` disjoint from `triangleForbiddenSet k g`.
* `PaperLib.SimpleGraph.isEdgeGirthRegular_triangleQuotientGraph`: for `k ≥ 3`, `g ≥ 6`, and
  finite-index normal `N ⊴ Δ(2, k, g)` avoiding `triangleForbiddenSet k g`,
  `triangleQuotientGraph k g N` is `egr(|V|, k, g, 2)`.

## References

* R. Jajcay, G. Kiss, and Š. Miklavič, *Edge-girth-regular graphs*,
  European J. Combin. **72** (2018), 70–82.
* H. S. M. Coxeter and W. O. J. Moser, *Generators and Relations for Discrete Groups*,
  4th ed., Springer, 1980.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open PaperLib.TriangleGroup
open TauCeti.TriangleGroup

/-! ### 1. Definitions -/

/-- The vertex set `(Δ(2, k, g) ⧸ N) ⧸ ⟨y N⟩` of the triangle group quotient graph associated with
a normal subgroup `N` of `Δ(2, k, g)`. -/
abbrev triangleQuotientVertex (k g : ℕ) (N : Subgroup (TauCeti.TriangleGroup 2 k g))
    [N.Normal] : Type :=
  (TauCeti.TriangleGroup 2 k g ⧸ N) ⧸
    Subgroup.zpowers (QuotientGroup.mk (y 2 k g) : TauCeti.TriangleGroup 2 k g ⧸ N)

/-- The coset graph on `triangleQuotientVertex k g N` whose edges join distinct cosets `q H` and
`(q · x̄) H`, where `x̄` is the image of the involution `x 2 k g` in `Δ(2, k, g) ⧸ N`. -/
def triangleQuotientGraph (k g : ℕ) (N : Subgroup (TauCeti.TriangleGroup 2 k g))
    [N.Normal] : _root_.SimpleGraph (triangleQuotientVertex k g N) where
  Adj u v :=
    u ≠ v ∧ ∃ q : TauCeti.TriangleGroup 2 k g ⧸ N,
      u = QuotientGroup.mk q ∧
      v = QuotientGroup.mk (q * QuotientGroup.mk (x 2 k g))
  symm := ⟨by
    rintro u v ⟨hne, q, rfl, rfl⟩
    refine ⟨hne.symm, q * QuotientGroup.mk (x 2 k g), rfl, ?_⟩
    have hx2 : (QuotientGroup.mk (x 2 k g) : TauCeti.TriangleGroup 2 k g ⧸ N) *
        QuotientGroup.mk (x 2 k g) = 1 := by
      rw [← QuotientGroup.mk_mul, ← pow_two, x_pow, QuotientGroup.mk_one]
    rw [mul_assoc, hx2, mul_one]⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Characterization of adjacency in `PaperLib.SimpleGraph.triangleQuotientGraph`. -/
theorem triangleQuotientGraph_adj (k g : ℕ) (N : Subgroup (TauCeti.TriangleGroup 2 k g))
    [N.Normal] (u v : triangleQuotientVertex k g N) :
    (triangleQuotientGraph k g N).Adj u v ↔
      u ≠ v ∧ ∃ q : TauCeti.TriangleGroup 2 k g ⧸ N,
        u = QuotientGroup.mk q ∧
        v = QuotientGroup.mk (q * QuotientGroup.mk (x 2 k g)) := Iff.rfl

/-- The finite set of nontrivial elements of `Δ(2, k, g)` of the form `y ^ b` (`b < k`) or
`∏_{i < L} (x * y ^ (a i))` (`1 ≤ L ≤ g`, `a i < k`). Avoiding this set ensures that the
quotient graph `triangleQuotientGraph k g N` is `k`-regular of girth `g` with exactly `2`
shortest cycles per edge. -/
noncomputable def triangleForbiddenSet (k g : ℕ) : Finset (TauCeti.TriangleGroup 2 k g) := by
  classical
  exact (((Finset.univ : Finset (Fin k)).image fun b : Fin k ↦ y 2 k g ^ (b : ℕ)) ∪
    (Finset.Icc 1 g).biUnion fun L ↦
      (Finset.univ : Finset (Fin L → Fin k)).image fun a ↦
        (List.ofFn fun i : Fin L ↦ x 2 k g * y 2 k g ^ (a i : ℕ)).prod).filter
    (· ≠ 1)

/-- The identity element does not belong to `PaperLib.SimpleGraph.triangleForbiddenSet`. -/
@[simp]
theorem one_notMem_triangleForbiddenSet (k g : ℕ) :
    (1 : TauCeti.TriangleGroup 2 k g) ∉ triangleForbiddenSet k g := by
  classical simp [triangleForbiddenSet]

/-- For degree `0`, the forbidden word set `PaperLib.SimpleGraph.triangleForbiddenSet 0 g` is
empty. -/
@[simp]
theorem triangleForbiddenSet_zero_left (g : ℕ) : triangleForbiddenSet 0 g = ∅ := by
  classical
  ext w
  simp only [triangleForbiddenSet, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc, Finset.notMem_empty,
    iff_false, not_and]
  rintro (⟨b, _⟩ | ⟨L, ⟨hL1, _⟩, a, _⟩) _
  · exact b.elim0
  · exact (a ⟨0, hL1⟩).elim0

/-- Membership characterization for `PaperLib.SimpleGraph.triangleForbiddenSet`. -/
theorem mem_triangleForbiddenSet_iff (k g : ℕ) (w : TauCeti.TriangleGroup 2 k g) :
    w ∈ triangleForbiddenSet k g ↔
      w ≠ 1 ∧
        ((∃ b : Fin k, y 2 k g ^ (b : ℕ) = w) ∨
          ∃ L ∈ Finset.Icc 1 g, ∃ a : Fin L → Fin k,
            (List.ofFn fun i : Fin L ↦ x 2 k g * y 2 k g ^ (a i : ℕ)).prod = w) := by
  classical
  simp only [triangleForbiddenSet, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_biUnion, and_comm]

/-! ### 2. Group-Theoretic Preliminaries on the Quotient -/

section QuotientStructure

variable {k g : ℕ} {N : Subgroup (TauCeti.TriangleGroup 2 k g)} [N.Normal]

private abbrev qx (k g : ℕ) (N : Subgroup (TauCeti.TriangleGroup 2 k g)) :
    TauCeti.TriangleGroup 2 k g ⧸ N := QuotientGroup.mk (x 2 k g)

private abbrev qy (k g : ℕ) (N : Subgroup (TauCeti.TriangleGroup 2 k g)) :
    TauCeti.TriangleGroup 2 k g ⧸ N := QuotientGroup.mk (y 2 k g)

private abbrev ySub (k g : ℕ) (N : Subgroup (TauCeti.TriangleGroup 2 k g)) [N.Normal] :
    Subgroup (TauCeti.TriangleGroup 2 k g ⧸ N) := Subgroup.zpowers (qy k g N)

private lemma x_mul_x : x 2 k g * x 2 k g = 1 := by rw [← pow_two, x_pow]

private lemma x_inv_eq : (x 2 k g)⁻¹ = x 2 k g := inv_eq_of_mul_eq_one_right x_mul_x

private lemma qx_mul_qx : qx k g N * qx k g N = 1 := by
  rw [qx, ← QuotientGroup.mk_mul, x_mul_x, QuotientGroup.mk_one]

private lemma qy_pow_k : qy k g N ^ k = 1 := by
  rw [qy, ← QuotientGroup.mk_pow, y_pow, QuotientGroup.mk_one]

private lemma qy_pow_mod (n : ℕ) : qy k g N ^ n = qy k g N ^ (n % k) := by
  conv_lhs => rw [← Nat.div_add_mod n k]
  rw [pow_add, pow_mul, qy_pow_k, one_pow, one_mul]

private lemma y_pow_mod (n : ℕ) : y 2 k g ^ n = y 2 k g ^ (n % k) := by
  conv_lhs => rw [← Nat.div_add_mod n k]
  rw [pow_add, pow_mul, y_pow, one_pow, one_mul]

private lemma qy_pow_inv_eq (b : Fin k) :
    (qy k g N ^ (b : ℕ))⁻¹ = qy k g N ^ ((k - (b : ℕ)) % k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, qy_pow_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    Nat.add_sub_of_le (le_of_lt b.isLt), Nat.mod_self, pow_zero]

private lemma qy_zpow_eq_pow_fin (hk : 0 < k) (n : ℤ) :
    ∃ b : Fin k, qy k g N ^ n = qy k g N ^ (b : ℕ) := by
  have hk0 : (0 : ℤ) < k := Nat.cast_pos.mpr hk
  have hnn : 0 ≤ n % (k : ℤ) := Int.emod_nonneg n (ne_of_gt hk0)
  have hlt : n % (k : ℤ) < k := Int.emod_lt_of_pos n hk0
  refine ⟨⟨(n % (k : ℤ)).toNat, by omega⟩, ?_⟩
  conv_lhs => rw [show n = (k : ℤ) * (n / k) + n % k by linarith [Int.emod_add_mul_ediv n k]]
  rw [zpow_add, zpow_mul, zpow_natCast, qy_pow_k, one_zpow, one_mul, ← zpow_natCast,
    Int.toNat_of_nonneg hnn]

private lemma mem_ySub_iff (hk : 0 < k) (q : TauCeti.TriangleGroup 2 k g ⧸ N) :
    q ∈ ySub k g N ↔ ∃ b : Fin k, q = qy k g N ^ (b : ℕ) :=
  ⟨fun ⟨n, h⟩ ↦ h ▸ qy_zpow_eq_pow_fin (k := k) (g := g) (N := N) hk n,
    fun ⟨b, h⟩ ↦ ⟨(b : ℤ), by simp [h]⟩⟩

private lemma mk_eq_mk_iff (hk : 0 < k) (q₁ q₂ : TauCeti.TriangleGroup 2 k g ⧸ N) :
    (QuotientGroup.mk q₁ : triangleQuotientVertex k g N) = QuotientGroup.mk q₂ ↔
      ∃ b : Fin k, q₂ = q₁ * qy k g N ^ (b : ℕ) := by
  rw [QuotientGroup.eq, mem_ySub_iff hk]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, by rw [← hb, mul_inv_cancel_left]⟩, fun ⟨b, h⟩ ↦ ⟨b, by rw [h]; group⟩⟩

private lemma mk_mul_qy_pow (q : TauCeti.TriangleGroup 2 k g ⧸ N) (n : ℕ) :
    (QuotientGroup.mk (q * qy k g N ^ n) : triangleQuotientVertex k g N) = QuotientGroup.mk q :=
  QuotientGroup.eq.mpr ⟨-(n : ℤ), by dsimp only; rw [zpow_neg, zpow_natCast]; group⟩

private lemma qy_pow_ne_one_of_pos (hk : 3 ≤ k) (hg : 6 ≤ g)
    (hN : ∀ w ∈ triangleForbiddenSet k g, w ∉ N) {b : ℕ} (hb1 : 1 ≤ b) (hbk : b < k) :
    qy k g N ^ b ≠ 1 := by
  intro h
  have hmem : y 2 k g ^ b ∈ N := by
    rw [qy, ← QuotientGroup.mk_pow] at h; exact (QuotientGroup.eq_one_iff _).mp h
  have hord : orderOf (y 2 k g) = k := orderOf_y_of_ne_one (by omega) (by omega) (by omega)
  have hne : y 2 k g ^ b ≠ 1 := fun h1 ↦
    absurd (Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one h1)) (by omega)
  exact hN _ ((mem_triangleForbiddenSet_iff k g _).mpr ⟨hne, Or.inl ⟨⟨b, hbk⟩, rfl⟩⟩) hmem

private lemma orderOf_qy (hk : 3 ≤ k) (hg : 6 ≤ g)
    (hN : ∀ w ∈ triangleForbiddenSet k g, w ∉ N) : orderOf (qy k g N) = k := by
  have hdvd : orderOf (qy k g N) ∣ k := orderOf_dvd_of_pow_eq_one qy_pow_k
  by_contra hne
  exact qy_pow_ne_one_of_pos hk hg hN (Nat.pos_of_dvd_of_pos hdvd (by omega))
    (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne) (pow_orderOf_eq_one _)

/-- The number of vertices of `triangleQuotientGraph k g N` times `k` equals the index
`[Δ(2, k, g) : N]` whenever `k ≥ 3`, `g ≥ 6`, and `N` avoids `triangleForbiddenSet k g`. -/
theorem card_triangleQuotientVertex_mul_eq_index {k g : ℕ}
    (hk : 3 ≤ k) (hg : 6 ≤ g)
    (N : Subgroup (TauCeti.TriangleGroup 2 k g)) [N.Normal]
    (hN : ∀ w ∈ triangleForbiddenSet k g, w ∉ N)
    [Fintype (triangleQuotientVertex k g N)] :
    Fintype.card (triangleQuotientVertex k g N) * k = N.index := by
  have hcardH : Nat.card (ySub k g N) = k := by rw [ySub, Nat.card_zpowers, orderOf_qy hk hg hN]
  have hlag := Subgroup.index_mul_card (ySub k g N)
  rwa [Subgroup.index_eq_card, Nat.card_eq_fintype_card, hcardH, ← Subgroup.index_eq_card] at hlag

/-! ### 3. Regularity and Local Neighborhood Structure -/

omit [N.Normal] in
private lemma x_mul_y_pow_notMem (hk : 3 ≤ k) (hg : 6 ≤ g)
    (hN : ∀ w ∈ triangleForbiddenSet k g, w ∉ N) (b : ℕ) : x 2 k g * y 2 k g ^ b ∉ N := by
  rw [y_pow_mod]
  exact hN _ ((mem_triangleForbiddenSet_iff k g _).mpr ⟨x_mul_y_pow_ne_one hk hg _,
    Or.inr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, fun _ ↦ ⟨b % k, Nat.mod_lt b (by omega)⟩,
      by simp⟩⟩)

private lemma mk_ne_mk_mul_qx (hk : 3 ≤ k) (hg : 6 ≤ g)
    (hN : ∀ w ∈ triangleForbiddenSet k g, w ∉ N) (q : TauCeti.TriangleGroup 2 k g ⧸ N) :
    (QuotientGroup.mk q : triangleQuotientVertex k g N) ≠ QuotientGroup.mk (q * qx k g N) := by
  intro heq
  obtain ⟨b, hb⟩ := (mk_eq_mk_iff (by omega) q (q * qx k g N)).mp heq
  have hprod : qx k g N * qy k g N ^ (b : ℕ) = 1 := by rw [← mul_left_cancel hb, qx_mul_qx]
  rw [qx, qy, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul] at hprod
  exact x_mul_y_pow_notMem hk hg hN b.val ((QuotientGroup.eq_one_iff _).mp hprod)

private lemma adj_mk_mul_qx (hk : 3 ≤ k) (hg : 6 ≤ g)
    (hN : ∀ w ∈ triangleForbiddenSet k g, w ∉ N) (q : TauCeti.TriangleGroup 2 k g ⧸ N) :
    (triangleQuotientGraph k g N).Adj (QuotientGroup.mk q) (QuotientGroup.mk (q * qx k g N)) :=
  ⟨mk_ne_mk_mul_qx hk hg hN q, q, rfl, rfl⟩

private lemma adj_mk_mul_qy_pow_mul_qx (hk : 3 ≤ k) (hg : 6 ≤ g)
    (hN : ∀ w ∈ triangleForbiddenSet k g, w ∉ N) (q : TauCeti.TriangleGroup 2 k g ⧸ N) (n : ℕ) :
    (triangleQuotientGraph k g N).Adj (QuotientGroup.mk q)
      (QuotientGroup.mk (q * qy k g N ^ n * qx k g N)) := by
  rw [← mk_mul_qy_pow q n]; exact adj_mk_mul_qx hk hg hN (q * qy k g N ^ n)

omit [N.Normal] in
private lemma alternating_word_notMem (hk : 3 ≤ k) (hg : 6 ≤ g)
    (hN : ∀ w ∈ triangleForbiddenSet k g, w ∉ N)
    {L : ℕ} (hL1 : 1 ≤ L) (hLg : L < g) (a : Fin L → Fin k) (ha : ∀ i, 1 ≤ (a i).val) :
    (List.ofFn fun i : Fin L ↦ x 2 k g * y 2 k g ^ (a i).val).prod ∉ N := by
  have hne : (List.ofFn fun i : Fin L ↦ x 2 k g * y 2 k g ^ (a i).val).prod ≠ 1 := fun h1 ↦ by
    have := (short_alternating_word_eq_one_iff hk hg hL1 (le_of_lt hLg)
      (fun i ↦ (a i).val) (fun i ↦ ⟨ha i, (a i).isLt⟩)).mp h1
    omega
  exact hN _ ((mem_triangleForbiddenSet_iff k g _).mpr
    ⟨hne, Or.inr ⟨L, Finset.mem_Icc.mpr ⟨hL1, le_of_lt hLg⟩, a, rfl⟩⟩)

private lemma neighborMap_injective_nat (hk : 3 ≤ k) (hg : 6 ≤ g)
    (hN : ∀ w ∈ triangleForbiddenSet k g, w ∉ N) (q : TauCeti.TriangleGroup 2 k g ⧸ N)
    {a b : ℕ} (ha : a < k) (hb : b < k)
    (hab : (QuotientGroup.mk (q * qy k g N ^ a * qx k g N) : triangleQuotientVertex k g N) =
      QuotientGroup.mk (q * qy k g N ^ b * qx k g N)) : a = b := by
  by_contra hne
  obtain ⟨d, hd⟩ := (mk_eq_mk_iff (by omega) _ _).mp hab
  have hcancel : qy k g N ^ b * qx k g N = qy k g N ^ a * qx k g N * qy k g N ^ (d : ℕ) := by
    simpa [mul_assoc] using mul_left_cancel (a := q) (by simpa [mul_assoc] using hd)
  set c : ℕ := (k + b - a) % k
  have hc_pos : 1 ≤ c := by
    dsimp only [c]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [show k + b - a = k + (b - a) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hc_lt : c < k := Nat.mod_lt _ (by omega)
  have hpow_c : qy k g N ^ c = (qy k g N ^ a)⁻¹ * qy k g N ^ b := by
    apply eq_inv_mul_of_mul_eq
    rw [← pow_add, qy_pow_mod]
    have hmod : (a + c) % k = b := by
      dsimp only [c]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a + (k + b - a) = k + b by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hb]
    rw [hmod]
  set d' : ℕ := (k - (d : ℕ)) % k
  have hd'_lt : d' < k := Nat.mod_lt _ (by omega)
  have hprod_q : qx k g N * qy k g N ^ c * qx k g N * qy k g N ^ d' = 1 := by
    rw [← qy_pow_inv_eq d, hpow_c]
    have h2 : qx k g N * ((qy k g N ^ a)⁻¹ * qy k g N ^ b) * qx k g N = qy k g N ^ (d : ℕ) := by
      calc qx k g N * ((qy k g N ^ a)⁻¹ * qy k g N ^ b) * qx k g N
          = qx k g N * (qy k g N ^ a)⁻¹ * (qy k g N ^ b * qx k g N) := by group
        _ = qx k g N * (qy k g N ^ a)⁻¹ * (qy k g N ^ a * qx k g N * qy k g N ^ (d : ℕ)) := by
            rw [hcancel]
        _ = (qx k g N * qx k g N) * qy k g N ^ (d : ℕ) := by group
        _ = qy k g N ^ (d : ℕ) := by rw [qx_mul_qx, one_mul]
    rw [h2, mul_inv_cancel]
  have hmem : x 2 k g * y 2 k g ^ c * x 2 k g * y 2 k g ^ d' ∈ N := by
    rw [qx, qy, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul] at hprod_q
    exact (QuotientGroup.eq_one_iff _).mp hprod_q
  by_cases hd'0 : d' = 0
  · rw [hd'0, pow_zero, mul_one] at hmem
    have hconj := Subgroup.Normal.conj_mem _ hmem (x 2 k g)
    have hyc : y 2 k g ^ c ∈ N := by
      have : x 2 k g * (x 2 k g * y 2 k g ^ c * x 2 k g) * (x 2 k g)⁻¹ = y 2 k g ^ c := by
        rw [x_inv_eq]
        calc x 2 k g * (x 2 k g * y 2 k g ^ c * x 2 k g) * x 2 k g
            = (x 2 k g * x 2 k g) * y 2 k g ^ c * (x 2 k g * x 2 k g) := by group
          _ = y 2 k g ^ c := by rw [x_mul_x, one_mul, mul_one]
      rwa [this] at hconj
    exact qy_pow_ne_one_of_pos hk hg hN hc_pos hc_lt
      (by simpa [qy, QuotientGroup.mk_pow] using (QuotientGroup.eq_one_iff _).mpr hyc)
  · let f : Fin 2 → Fin k := fun i ↦ if i.val = 0 then ⟨c, hc_lt⟩ else ⟨d', hd'_lt⟩
    have hnot := alternating_word_notMem (L := 2) hk hg hN (by omega) (by omega) f (fun i ↦ by
      fin_cases i <;> simp [f, hc_pos]; omega)
    exact hnot (by simpa [f, List.ofFn_succ, mul_assoc] using hmem)

private lemma exists_neighbor_fin (hk : 3 ≤ k)
    {q : TauCeti.TriangleGroup 2 k g ⧸ N} {v : triangleQuotientVertex k g N}
    (hadj : (triangleQuotientGraph k g N).Adj (QuotientGroup.mk q) v) :
    ∃ a : Fin k, v = QuotientGroup.mk (q * qy k g N ^ (a : ℕ) * qx k g N) := by
  obtain ⟨_, q', hq', rfl⟩ := hadj
  obtain ⟨a, rfl⟩ := (mk_eq_mk_iff (by omega) q q').mp hq'
  exact ⟨a, rfl⟩

private lemma isRegularOfDegree_triangleQuotientGraph (hk : 3 ≤ k) (hg : 6 ≤ g)
    (hN : ∀ w ∈ triangleForbiddenSet k g, w ∉ N)
    [(triangleQuotientGraph k g N).LocallyFinite] :
    (triangleQuotientGraph k g N).IsRegularOfDegree k := by
  intro u
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective u
  rw [_root_.SimpleGraph.degree]
  symm
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = ((triangleQuotientGraph k g N).neighborFinset (QuotientGroup.mk q)).card := by
      refine Finset.card_bij
        (fun (a : Fin k) _ ↦ (QuotientGroup.mk (q * qy k g N ^ (a : ℕ) * qx k g N) :
          triangleQuotientVertex k g N)) ?_ ?_ ?_
      · intro a _; exact (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr
          (adj_mk_mul_qy_pow_mul_qx hk hg hN q a.val)
      · intro a _ b _ hab; exact Fin.ext (neighborMap_injective_nat hk hg hN q a.isLt b.isLt hab)
      · intro v hv
        obtain ⟨a, rfl⟩ := exists_neighbor_fin hk
          ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp hv)
        exact ⟨a, Finset.mem_univ a, rfl⟩

/-! ### 4. Facial `g`-Cycles and Their Distinctness -/

private lemma list_ofFn_const_snoc {M : Type*} [Monoid M] (L : ℕ) (u v : M) :
    (List.ofFn fun i : Fin (L + 1) ↦ if i.val < L then u else v).prod = u ^ L * v := by
  rw [List.ofFn_succ', List.prod_concat]
  congr 1
  · rw [show (List.ofFn fun i : Fin L ↦ if i.castSucc.val < L then u else v) =
        List.replicate L u by
        apply List.ext_getElem (by simp)
        intro i _ _; simp, List.prod_replicate]
  · simp

private lemma facial_word_pow_eq_one {t : ℕ} (hk : 3 ≤ k) (ht : t = 1 ∨ t = k - 1) :
    (x 2 k g * y 2 k g ^ t) ^ g = 1 := by
  rw [show (x 2 k g * y 2 k g ^ t) ^ g =
      (List.ofFn fun _ : Fin g ↦ x 2 k g * y 2 k g ^ t).prod by
      rw [show (List.ofFn fun _ : Fin g ↦ x 2 k g * y 2 k g ^ t) =
        List.replicate g (x 2 k g * y 2 k g ^ t) by simp [List.ofFn_const], List.prod_replicate]]
  rcases ht with rfl | rfl
  · exact facial_word_one_prod
  · exact facial_word_pred_prod (by omega)

private lemma facial_qword_pow_eq_one {t : ℕ} (hk : 3 ≤ k) (ht : t = 1 ∨ t = k - 1) :
    (qx k g N * qy k g N ^ t) ^ g = 1 := by
  rw [qx, qy, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow,
    facial_word_pow_eq_one hk ht, QuotientGroup.mk_one]

private def facialVert (q : TauCeti.TriangleGroup 2 k g ⧸ N) (t j : ℕ) :
    triangleQuotientVertex k g N :=
  QuotientGroup.mk (q * (qx k g N * qy k g N ^ t) ^ j)

private lemma facialVert_zero (q : TauCeti.TriangleGroup 2 k g ⧸ N) (t : ℕ) :
    facialVert q t 0 = QuotientGroup.mk q := by simp [facialVert]

private lemma facialVert_one (q : TauCeti.TriangleGroup 2 k g ⧸ N) (t : ℕ) :
    facialVert q t 1 = QuotientGroup.mk (q * qx k g N) := by
  simp only [facialVert, pow_one, ← mul_assoc, mk_mul_qy_pow]

private lemma facialVert_two (q : TauCeti.TriangleGroup 2 k g ⧸ N) (t : ℕ) :
    facialVert q t 2 = QuotientGroup.mk ((q * qx k g N) * qy k g N ^ t * qx k g N) := by
  dsimp only [facialVert]
  rw [pow_two, show q * (qx k g N * qy k g N ^ t * (qx k g N * qy k g N ^ t)) =
    (q * qx k g N * qy k g N ^ t * qx k g N) * qy k g N ^ t by group, mk_mul_qy_pow]

private lemma facialVert_g {t : ℕ} (hk : 3 ≤ k) (ht : t = 1 ∨ t = k - 1)
    (q : TauCeti.TriangleGroup 2 k g ⧸ N) : facialVert q t g = QuotientGroup.mk q := by
  simp [facialVert, facial_qword_pow_eq_one hk ht]

omit [N.Normal] in
private lemma facial_pow_mul_xy_notMem (hk : 3 ≤ k) (hg : 6 ≤ g)
    (hN : ∀ w ∈ triangleForbiddenSet k g, w ∉ N)
    {L t r : ℕ} (hLg : L + 1 < g) (ht1 : 1 ≤ t) (htk : t < k) (hr1 : 1 ≤ r) (hrk : r < k) :
    (x 2 k g * y 2 k g ^ t) ^ L * (x 2 k g * y 2 k g ^ r) ∉ N := by
  let f : Fin (L + 1) → Fin k := fun i ↦ if i.val < L then ⟨t, htk⟩ else ⟨r, hrk⟩
  have hprod : (List.ofFn fun i : Fin (L + 1) ↦ x 2 k g * y 2 k g ^ (f i).val).prod =
      (x 2 k g * y 2 k g ^ t) ^ L * (x 2 k g * y 2 k g ^ r) := by
    have hfun : (fun i : Fin (L + 1) ↦ x 2 k g * y 2 k g ^ (f i).val) =
        (fun i : Fin (L + 1) ↦ if i.val < L then x 2 k g * y 2 k g ^ t
          else x 2 k g * y 2 k g ^ r) := by funext i; dsimp only [f]; split_ifs <;> rfl
    rw [hfun, list_ofFn_const_snoc]
  rw [← hprod]
  exact alternating_word_notMem (L := L + 1) hk hg hN (by omega) hLg f
    (fun i ↦ by dsimp only [f]; split_ifs <;> assumption)

section FacialCycles

variable (hk : 3 ≤ k) (hg : 6 ≤ g) (hN : ∀ w ∈ triangleForbiddenSet k g, w ∉ N)
include hk hg hN

private lemma adj_facialVert (q : TauCeti.TriangleGroup 2 k g ⧸ N) (t j : ℕ) :
    (triangleQuotientGraph k g N).Adj (facialVert q t j) (facialVert q t (j + 1)) := by
  dsimp only [facialVert]
  rw [pow_succ, ← mul_assoc, ← mul_assoc, mk_mul_qy_pow]
  exact adj_mk_mul_qx hk hg hN (q * (qx k g N * qy k g N ^ t) ^ j)

private lemma facial_pow_mul_y_notMem
    {t m : ℕ} (ht : t = 1 ∨ t = k - 1) (hm1 : 1 ≤ m) (hmg : m < g) (d : ℕ) :
    (x 2 k g * y 2 k g ^ t) ^ m * y 2 k g ^ d ∉ N := by
  have ht1 : 1 ≤ t := by rcases ht with rfl | rfl <;> omega
  have htk : t < k := by rcases ht with rfl | rfl <;> omega
  intro hmem
  have hrewrite : (x 2 k g * y 2 k g ^ t) ^ m * y 2 k g ^ d =
      (x 2 k g * y 2 k g ^ t) ^ (m - 1) * (x 2 k g * y 2 k g ^ ((t + d) % k)) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [mul_assoc, mul_assoc, ← pow_add, y_pow_mod (t + d)]
  rw [hrewrite] at hmem
  set r := (t + d) % k
  have hr_lt : r < k := Nat.mod_lt _ (by omega)
  by_cases hr0 : r = 0
  · rw [hr0, pow_zero, mul_one] at hmem
    by_cases hm1' : m = 1
    · rw [hm1', Nat.sub_self, pow_zero, one_mul] at hmem
      exact x_mul_y_pow_notMem hk hg hN 0 (by simpa using hmem)
    · have hconj1 := Subgroup.Normal.conj_mem _ hmem (x 2 k g)
      have hsimp1 : x 2 k g * ((x 2 k g * y 2 k g ^ t) ^ (m - 1) * x 2 k g) * (x 2 k g)⁻¹ =
          y 2 k g ^ t * (x 2 k g * y 2 k g ^ t) ^ (m - 2) := by
        rw [show m - 1 = (m - 2) + 1 by omega, pow_succ', x_inv_eq]
        calc x 2 k g * ((x 2 k g * y 2 k g ^ t) * (x 2 k g * y 2 k g ^ t) ^ (m - 2) * x 2 k g) *
              x 2 k g
            = (x 2 k g * x 2 k g) * (y 2 k g ^ t * (x 2 k g * y 2 k g ^ t) ^ (m - 2)) *
                (x 2 k g * x 2 k g) := by simp only [mul_assoc]
          _ = y 2 k g ^ t * (x 2 k g * y 2 k g ^ t) ^ (m - 2) := by
              rw [x_mul_x, one_mul, mul_one]
      rw [hsimp1] at hconj1
      by_cases hm2' : m = 2
      · rw [hm2', Nat.sub_self, pow_zero, mul_one] at hconj1
        exact qy_pow_ne_one_of_pos hk hg hN ht1 htk
          (by simpa [qy, QuotientGroup.mk_pow] using (QuotientGroup.eq_one_iff _).mpr hconj1)
      · have hconj2 : (y 2 k g ^ t)⁻¹ * (y 2 k g ^ t * (x 2 k g * y 2 k g ^ t) ^ (m - 2)) *
            y 2 k g ^ t ∈ N := by
          simpa only [inv_inv] using Subgroup.Normal.conj_mem _ hconj1 (y 2 k g ^ t)⁻¹
        have hsimp2 : (y 2 k g ^ t)⁻¹ * (y 2 k g ^ t * (x 2 k g * y 2 k g ^ t) ^ (m - 2)) *
            y 2 k g ^ t =
            (x 2 k g * y 2 k g ^ t) ^ (m - 3) * (x 2 k g * y 2 k g ^ ((t + t) % k)) := by
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
            show m - 2 = (m - 3) + 1 by omega, pow_succ, mul_assoc, mul_assoc, ← pow_add,
            y_pow_mod (t + t), ← mul_assoc]
        rw [hsimp2] at hconj2
        have hs_pos : 1 ≤ (t + t) % k := by
          rcases ht with rfl | rfl
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show (k - 1) + (k - 1) = k + (k - 2) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]; omega
        exact facial_pow_mul_xy_notMem hk hg hN (by omega) ht1 htk hs_pos
          (Nat.mod_lt _ (by omega)) hconj2
  · exact facial_pow_mul_xy_notMem hk hg hN (by omega) ht1 htk (by omega) hr_lt hmem

private lemma facialVert_ne_of_lt (q : TauCeti.TriangleGroup 2 k g ⧸ N)
    {t : ℕ} (ht : t = 1 ∨ t = k - 1) {i j : ℕ} (hij : i < j) (hdiff : j - i < g) :
    facialVert q t i ≠ facialVert q t j := by
  intro heq
  obtain ⟨b, hb⟩ := (mk_eq_mk_iff (by omega) _ _).mp heq
  have hmul : (qx k g N * qy k g N ^ t) ^ (j - i) = qy k g N ^ (b : ℕ) := by
    rw [show j = i + (j - i) by omega, pow_add, ← mul_assoc] at hb; exact mul_left_cancel hb
  set d := (k - (b : ℕ)) % k
  have hprod : (qx k g N * qy k g N ^ t) ^ (j - i) * qy k g N ^ d = 1 := by
    rw [hmul, ← qy_pow_inv_eq b, mul_inv_cancel]
  have hmem : (x 2 k g * y 2 k g ^ t) ^ (j - i) * y 2 k g ^ d ∈ N := by
    rw [qx, qy, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow,
      ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul] at hprod
    exact (QuotientGroup.eq_one_iff _).mp hprod
  exact facial_pow_mul_y_notMem hk hg hN ht (by omega) hdiff d hmem

private def facialWalkFrom (q : TauCeti.TriangleGroup 2 k g ⧸ N) (t : ℕ) :
    ∀ (m j : ℕ), (triangleQuotientGraph k g N).Walk (facialVert q t j) (facialVert q t (j + m))
  | 0, _ => Walk.nil
  | m + 1, j =>
    (Walk.cons (adj_facialVert hk hg hN q t j) (facialWalkFrom q t m (j + 1))).copy
      rfl (by congr 1; omega)

private lemma facialWalkFrom_length (q : TauCeti.TriangleGroup 2 k g ⧸ N) (t m j : ℕ) :
    (facialWalkFrom hk hg hN q t m j).length = m := by
  induction m generalizing j with | zero => rfl | succ m ih => simp [facialWalkFrom, ih]

private lemma facialWalkFrom_support (q : TauCeti.TriangleGroup 2 k g ⧸ N) (t m j : ℕ) :
    (facialWalkFrom hk hg hN q t m j).support =
      (List.range (m + 1)).map fun i ↦ facialVert q t (j + i) := by
  induction m generalizing j with
  | zero => simp [facialWalkFrom]
  | succ m ih =>
    rw [facialWalkFrom, Walk.support_copy, Walk.support_cons, ih (j + 1)]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1; apply List.map_congr_left; intro i _; simp only [Function.comp_def]; congr 1; omega

private lemma facialWalkFrom_edges (q : TauCeti.TriangleGroup 2 k g ⧸ N) (t m j : ℕ) :
    (facialWalkFrom hk hg hN q t m j).edges =
      (List.range m).map fun i ↦ s(facialVert q t (j + i), facialVert q t (j + i + 1)) := by
  induction m generalizing j with
  | zero => simp [facialWalkFrom]
  | succ m ih =>
    rw [facialWalkFrom, Walk.edges_copy, Walk.edges_cons, ih (j + 1)]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1; apply List.map_congr_left; intro i _
    simp only [Function.comp_def]; congr 1 <;> congr 1 <;> omega

private def facialCycleWalk (q : TauCeti.TriangleGroup 2 k g ⧸ N)
    (t : ℕ) (ht : t = 1 ∨ t = k - 1) :
    (triangleQuotientGraph k g N).Walk (QuotientGroup.mk q) (QuotientGroup.mk q) :=
  (facialWalkFrom hk hg hN q t g 0).copy (facialVert_zero q t) (by simpa using facialVert_g hk ht q)

private lemma facialCycleWalk_length (q : TauCeti.TriangleGroup 2 k g ⧸ N)
    (t : ℕ) (ht : t = 1 ∨ t = k - 1) : (facialCycleWalk hk hg hN q t ht).length = g := by
  simp [facialCycleWalk, facialWalkFrom_length]

private lemma facialCycleWalk_support (q : TauCeti.TriangleGroup 2 k g ⧸ N)
    (t : ℕ) (ht : t = 1 ∨ t = k - 1) :
    (facialCycleWalk hk hg hN q t ht).support = (List.range (g + 1)).map (facialVert q t) := by
  simp [facialCycleWalk, facialWalkFrom_support]

private lemma facialCycleWalk_edges (q : TauCeti.TriangleGroup 2 k g ⧸ N)
    (t : ℕ) (ht : t = 1 ∨ t = k - 1) :
    (facialCycleWalk hk hg hN q t ht).edges =
      (List.range g).map fun i ↦ s(facialVert q t i, facialVert q t (i + 1)) := by
  simp [facialCycleWalk, facialWalkFrom_edges]

private lemma isCycle_facialCycleWalk (q : TauCeti.TriangleGroup 2 k g ⧸ N)
    (t : ℕ) (ht : t = 1 ∨ t = k - 1) : (facialCycleWalk hk hg hN q t ht).IsCycle := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [facialCycleWalk_edges, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq; rw [List.mem_range] at hi hj; by_contra hne
    wlog hij : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact facialVert_ne_of_lt hk hg hN q ht hij (by omega) h1
    · by_cases hj1 : i + 1 = j
      · subst hj1; exact facialVert_ne_of_lt hk hg hN q ht (by omega : i < i + 2) (by omega) h1
      · exact facialVert_ne_of_lt hk hg hN q ht (by omega : i + 1 < j) (by omega) h2
  · intro hnil; have hlen := facialCycleWalk_length hk hg hN q t ht
    rw [hnil, Walk.length_nil] at hlen; omega
  · rw [facialCycleWalk_support, List.range_succ_eq_map, List.map_cons, List.tail_cons,
      List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq; rw [List.mem_range] at hi hj; simp only [Function.comp_def] at heq
    by_contra hne
    wlog hij : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
    exact facialVert_ne_of_lt hk hg hN q ht (by omega : i + 1 < j + 1) (by omega) heq

private def facialCycle (q : TauCeti.TriangleGroup 2 k g ⧸ N) (t : ℕ) (ht : t = 1 ∨ t = k - 1) :
    SimpleCycle (triangleQuotientGraph k g N) :=
  SimpleCycle.ofWalk (facialCycleWalk hk hg hN q t ht) (isCycle_facialCycleWalk hk hg hN q t ht)

private lemma facialCycle_length (q : TauCeti.TriangleGroup 2 k g ⧸ N)
    (t : ℕ) (ht : t = 1 ∨ t = k - 1) : (facialCycle hk hg hN q t ht).length = g := by
  simp [facialCycle, facialCycleWalk_length]

private lemma mem_edges_facialCycle_base (q : TauCeti.TriangleGroup 2 k g ⧸ N)
    (t : ℕ) (ht : t = 1 ∨ t = k - 1) :
    s(QuotientGroup.mk q,
      QuotientGroup.mk (q * qx k g N)) ∈ (facialCycle hk hg hN q t ht).edges := by
  rw [facialCycle, SimpleCycle.mem_edges_ofWalk_iff, facialCycleWalk_edges, List.mem_map]
  exact ⟨0, List.mem_range.mpr (by omega), by rw [facialVert_zero, Nat.zero_add, facialVert_one]⟩

private lemma facialCycle_one_ne_pred (q : TauCeti.TriangleGroup 2 k g ⧸ N) :
    facialCycle hk hg hN q 1 (Or.inl rfl) ≠ facialCycle hk hg hN q (k - 1) (Or.inr rfl) := by
  intro heq
  have hmem1 : s(facialVert q 1 1, facialVert q 1 2) ∈
      (facialCycle hk hg hN q 1 (Or.inl rfl)).edges := by
    rw [facialCycle, SimpleCycle.mem_edges_ofWalk_iff, facialCycleWalk_edges, List.mem_map]
    exact ⟨1, List.mem_range.mpr (by omega), rfl⟩
  rw [heq, facialCycle, SimpleCycle.mem_edges_ofWalk_iff, facialCycleWalk_edges,
    List.mem_map] at hmem1
  obtain ⟨j, hj, hjeq⟩ := hmem1; rw [List.mem_range] at hj
  rw [facialVert_one, ← facialVert_one q (k - 1)] at hjeq
  rcases Sym2.eq_iff.mp hjeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hj1 : j = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact facialVert_ne_of_lt hk hg hN q (Or.inr rfl) hlt (by omega) h1
      · exact facialVert_ne_of_lt hk hg hN q (Or.inr rfl) hgt (by omega) h1.symm
    subst hj1; rw [facialVert_two, facialVert_two] at h2
    have hval := neighborMap_injective_nat hk hg hN (q * qx k g N) (by omega) (by omega) h2; omega
  · have hj0 : j = 0 := by
      by_cases hj_last : j + 1 = g
      · rw [hj_last, facialVert_g hk (Or.inr rfl) q, ← facialVert_zero q (k - 1)] at h2
        exact absurd h2 (facialVert_ne_of_lt hk hg hN q (Or.inr rfl) (by omega : 0 < 1) (by omega))
      · by_contra hne
        exact facialVert_ne_of_lt hk hg hN q (Or.inr rfl) (by omega : 1 < j + 1) (by omega) h2.symm
    subst hj0; rw [facialVert_zero, facialVert_two] at h1
    have hq_eq : (QuotientGroup.mk q : triangleQuotientVertex k g N) =
        QuotientGroup.mk ((q * qx k g N) * qy k g N ^ 0 * qx k g N) := by
      simp only [pow_zero, mul_one, mul_assoc, qx_mul_qx]
    rw [hq_eq] at h1
    have hval := neighborMap_injective_nat hk hg hN (q * qx k g N) (by omega) (by omega) h1; omega

end FacialCycles

/-! ### 5. Walk Lifting and Classification of Short Simple Cycles -/

private lemma list_prod_shift_alt {M : Type*} [Monoid M] (u v : M) :
    ∀ (m : ℕ) (f : Fin m → M),
      (List.ofFn fun i : Fin (m + 1) ↦
          u * if h : i.val < m then f ⟨i.val, h⟩ else v).prod =
        u * (List.ofFn fun i : Fin m ↦ f i * u).prod * v
  | 0, _ => by simp
  | m + 1, f => by
    conv_lhs => rw [List.ofFn_succ, List.prod_cons]
    conv_rhs => rw [List.ofFn_succ, List.prod_cons]
    have htail : (List.ofFn fun i : Fin (m + 1) ↦
        u * if h : i.succ.val < m + 1 then f ⟨i.succ.val, h⟩ else v).prod =
        u * (List.ofFn fun i : Fin m ↦ f i.succ * u).prod * v := by
      rw [← list_prod_shift_alt u v m (fun i ↦ f i.succ)]
      congr 2; funext i; dsimp only [Fin.val_succ]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl
    rw [htail]
    simp [mul_assoc]

private lemma lift_path_from_coset (hk : 3 ≤ k) {u b : triangleQuotientVertex k g N}
    (p : (triangleQuotientGraph k g N).Walk u b) :
    ∀ {q : TauCeti.TriangleGroup 2 k g ⧸ N},
      u = QuotientGroup.mk q →
      p.IsPath →
      s(QuotientGroup.mk q, QuotientGroup.mk (q * qx k g N)) ∉ p.edges →
      ∃ (a : Fin p.length → Fin k),
        (∀ i, 1 ≤ (a i).val) ∧
        (let qEnd := q * (List.ofFn fun i : Fin p.length ↦ qy k g N ^ (a i).val * qx k g N).prod
         b = QuotientGroup.mk qEnd ∧
         (¬ p.Nil → s(QuotientGroup.mk qEnd, QuotientGroup.mk (qEnd * qx k g N)) ∈ p.edges) ∧
         (∀ t : ℕ, (∀ i, (a i).val = t) →
           p.support = (List.range (p.length + 1)).map fun j ↦
             QuotientGroup.mk (q * (qy k g N ^ t * qx k g N) ^ j))) := by
  induction p with
  | nil =>
    intro q hu _ _
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp [hu], fun h ↦ (h Walk.Nil.nil).elim,
      fun _ _ ↦ by simp [hu]⟩
  | @cons u w v hadj p' ih =>
    intro q hu hp hnot
    subst hu
    obtain ⟨a₀, hw⟩ := exists_neighbor_fin hk hadj
    have ha₀_pos : 1 ≤ (a₀ : ℕ) := by
      by_contra h0
      have ha0 : (a₀ : ℕ) = 0 := by omega
      rw [ha0, pow_zero, mul_one] at hw
      exact hnot (hw ▸ by simp)
    set q' := q * qy k g N ^ (a₀ : ℕ) * qx k g N
    have hq'_x : (QuotientGroup.mk (q' * qx k g N) : triangleQuotientVertex k g N) =
        QuotientGroup.mk q := by
      dsimp only [q']; rw [mul_assoc, mul_assoc, qx_mul_qx, mul_one, mk_mul_qy_pow]
    have hnot' : s(QuotientGroup.mk q', QuotientGroup.mk (q' * qx k g N)) ∉ p'.edges := by
      rw [← hw, hq'_x, Sym2.eq_swap]
      exact ((Walk.isTrail_cons hadj p').mp hp.isTrail).2
    obtain ⟨a', ha'_pos, hb', hlast', hsupp'⟩ := ih (q := q') hw hp.of_cons hnot'
    let a : Fin (Walk.cons hadj p').length → Fin k := Fin.cons a₀ a'
    have hprod_eq :
        q * (List.ofFn fun i : Fin (Walk.cons hadj p').length ↦
              qy k g N ^ (a i).val * qx k g N).prod =
          q' * (List.ofFn fun i : Fin p'.length ↦ qy k g N ^ (a' i).val * qx k g N).prod := by
      change q * (List.ofFn fun i : Fin (p'.length + 1) ↦
          qy k g N ^ ((Fin.cons a₀ a' : Fin (p'.length + 1) → Fin k) i).val * qx k g N).prod = _
      rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.cons_zero, Fin.cons_succ, q', mul_assoc]
    refine ⟨a, Fin.cases ha₀_pos ha'_pos, ?_, ?_, ?_⟩
    · rw [hprod_eq]; exact hb'
    · intro _
      rw [hprod_eq, Walk.edges_cons, List.mem_cons]
      by_cases hnil' : p'.Nil
      · cases p' with
        | nil =>
          left
          have hnil_prod :
              (List.ofFn fun i : Fin (Walk.nil : (triangleQuotientGraph k g N).Walk w w).length ↦
                qy k g N ^ (a' i).val * qx k g N).prod = 1 := rfl
          rw [hnil_prod, mul_one, hq'_x, ← hw, Sym2.eq_swap]
        | cons _ _ => cases hnil'
      · exact Or.inr (hlast' hnil')
    · intro t ht
      have ht0 : (a₀ : ℕ) = t := ht (⟨0, Nat.succ_pos _⟩ : Fin (p'.length + 1))
      rw [Walk.length_cons, Walk.support_cons, hsupp' t (fun i ↦ ht i.succ)]
      conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [pow_zero, mul_one, Function.comp_def]
      congr 1; apply List.map_congr_left; intro j _
      simp only [q', ht0, pow_succ', mul_assoc]

private lemma classify_short_cycle_walk (hk : 3 ≤ k) (hg : 6 ≤ g)
    (hN : ∀ w ∈ triangleForbiddenSet k g, w ∉ N) (q : TauCeti.TriangleGroup 2 k g ⧸ N)
    {c : (triangleQuotientGraph k g N).Walk (QuotientGroup.mk q) (QuotientGroup.mk q)}
    (hc : c.IsCycle) (hLg : c.length ≤ g) (hsnd : c.snd = QuotientGroup.mk (q * qx k g N)) :
    c.length = g ∧
      (c.support = (facialCycleWalk hk hg hN q 1 (Or.inl rfl)).support ∨
        c.support = (facialCycleWalk hk hg hN q (k - 1) (Or.inr rfl)).support) := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ w _ hadj p =>
    have hw : w = QuotientGroup.mk (q * qx k g N) := by simpa using hsnd
    subst hw
    rcases (Walk.cons_isCycle_iff p hadj).mp hc with ⟨hp, hnot⟩
    have hnot_p : s(QuotientGroup.mk (q * qx k g N),
        QuotientGroup.mk ((q * qx k g N) * qx k g N)) ∉ p.edges := by
      rw [mul_assoc, qx_mul_qx, mul_one, Sym2.eq_swap]; exact hnot
    obtain ⟨a, ha_pos, hqend, hlast, hsupp⟩ := lift_path_from_coset hk p rfl hp hnot_p
    set qEnd := (q * qx k g N) *
      (List.ofFn fun i : Fin p.length ↦ qy k g N ^ (a i).val * qx k g N).prod
    obtain ⟨aLast, haLast⟩ := (mk_eq_mk_iff (by omega) qEnd q).mp hqend.symm
    have haLast_pos : 1 ≤ (aLast : ℕ) := by
      by_contra h0
      rw [show (aLast : ℕ) = 0 by omega, pow_zero, mul_one] at haLast
      have hmem := hlast (Walk.not_nil_of_isCycle_cons hc)
      rw [← haLast] at hmem; exact hnot hmem
    let b : Fin (p.length + 1) → Fin k := fun i ↦
      if h : i.val < p.length then a ⟨i.val, h⟩ else aLast
    have hb_pos : ∀ i, 1 ≤ (b i).val := fun i ↦ by
      dsimp only [b]; split_ifs
      · exact ha_pos _
      · exact haLast_pos
    have hqprod : (List.ofFn fun i : Fin (p.length + 1) ↦
        qx k g N * qy k g N ^ (b i).val).prod = 1 := by
      have hfun : (List.ofFn fun i : Fin (p.length + 1) ↦ qx k g N * qy k g N ^ (b i).val) =
          (List.ofFn fun i : Fin (p.length + 1) ↦
            qx k g N * if h : i.val < p.length then qy k g N ^ (a ⟨i.val, h⟩).val
              else qy k g N ^ (aLast : ℕ)) := by
        congr 1; funext i; dsimp only [b]; split_ifs <;> rfl
      rw [hfun, list_prod_shift_alt (qx k g N) (qy k g N ^ (aLast : ℕ)) p.length
        (fun i ↦ qy k g N ^ (a i).val)]
      apply mul_left_cancel (a := q); rw [mul_one]; simpa [qEnd, mul_assoc] using haLast.symm
    have hmemN : (List.ofFn fun i : Fin (p.length + 1) ↦
        x 2 k g * y 2 k g ^ (b i).val).prod ∈ N := by
      rw [← QuotientGroup.eq_one_iff]
      have hhom : (QuotientGroup.mk
          (List.ofFn fun i : Fin (p.length + 1) ↦ x 2 k g * y 2 k g ^ (b i).val).prod :
            TauCeti.TriangleGroup 2 k g ⧸ N) =
          (List.ofFn fun i : Fin (p.length + 1) ↦ qx k g N * qy k g N ^ (b i).val).prod := by
        simpa only [QuotientGroup.mk'_apply, List.map_ofFn, Function.comp_def, map_mul, map_pow,
          qx, qy] using map_list_prod (QuotientGroup.mk' N)
            (List.ofFn fun i : Fin (p.length + 1) ↦ x 2 k g * y 2 k g ^ (b i).val)
      rw [hhom, hqprod]
    have hL1 : 1 ≤ p.length + 1 := Nat.succ_pos _
    have hLg' : p.length + 1 ≤ g := by simpa [Walk.length_cons] using hLg
    have hw1 : (List.ofFn fun i : Fin (p.length + 1) ↦ x 2 k g * y 2 k g ^ (b i).val).prod = 1 := by
      by_contra hne
      exact hN _ ((mem_triangleForbiddenSet_iff k g _).mpr
        ⟨hne, Or.inr ⟨p.length + 1, Finset.mem_Icc.mpr ⟨hL1, hLg'⟩, b, rfl⟩⟩) hmemN
    have ⟨hEqg, hall⟩ := (short_alternating_word_eq_one_iff hk hg hL1 hLg'
      (fun i ↦ (b i).val) (fun i ↦ ⟨hb_pos i, (b i).isLt⟩)).mp hw1
    refine ⟨by simpa [Walk.length_cons] using hEqg, ?_⟩
    have hsupp_of_const : ∀ (t : ℕ) (ht : t = 1 ∨ t = k - 1),
        (∀ i : Fin (p.length + 1), (b i).val = t) →
        (Walk.cons hadj p).support = (facialCycleWalk hk hg hN q t ht).support := by
      intro t ht hbt
      have ha_t : ∀ i : Fin p.length, (a i).val = t := fun i ↦ by
        simpa [b, i.isLt] using hbt ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hrange : List.range (g + 1) = List.range (p.length + 1 + 1) :=
        congrArg (fun n ↦ List.range (n + 1)) hEqg.symm
      rw [Walk.support_cons, hsupp t ha_t, facialCycleWalk_support, hrange]
      conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map, facialVert_zero]
      congr 1; apply List.map_congr_left; intro j _
      simp only [Function.comp_def, facialVert]
      have hshift_pow : ∀ n : ℕ, (qx k g N * qy k g N ^ t) ^ (n + 1) =
            qx k g N * (qy k g N ^ t * qx k g N) ^ n * qy k g N ^ t := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ihn => rw [pow_succ, ihn, pow_succ]; group
      rw [hshift_pow j, ← mul_assoc, ← mul_assoc, mk_mul_qy_pow, mul_assoc]
    exact hall.elim (fun h ↦ Or.inl (hsupp_of_const 1 (Or.inl rfl) h))
      (fun h ↦ Or.inr (hsupp_of_const (k - 1) (Or.inr rfl) h))

private lemma orient_cycle_to_edge {V : Type*} {G : SimpleGraph V}
    {u v : V} (γ : SimpleCycle G) (hmem : s(u, v) ∈ γ.edges) :
    ∃ (c : G.Walk u u) (hc : c.IsCycle),
      SimpleCycle.ofWalk c hc = γ ∧ c.length = γ.length ∧ c.snd = v := by
  classical
  obtain ⟨u₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.mem_edges_ofWalk_iff] at hmem
  have hu : u ∈ c₀.support := c₀.fst_mem_support_of_mem_edges hmem
  generalize hc₁_eq : c₀.rotate u hu = c₁
  have hc₁ : c₁.IsCycle := hc₁_eq ▸ hc₀.rotate hu
  have hof₁ : SimpleCycle.ofWalk c₁ hc₁ = SimpleCycle.ofWalk c₀ hc₀ := by
    subst hc₁_eq; exact SimpleCycle.ofWalk_rotate c₀ hc₀ hu
  have hmem₁ : s(u, v) ∈ c₁.edges := by
    subst hc₁_eq; exact (c₀.rotate_edges u hu).mem_iff.mpr hmem
  cases c₁ with
  | nil => exact (hc₁.ne_nil rfl).elim
  | @cons _ w _ hadj p =>
    by_cases hwv : w = v
    · exact ⟨Walk.cons hadj p, hc₁, hof₁, by rw [← hof₁, SimpleCycle.length_ofWalk],
        by simpa using hwv⟩
    · rcases (Walk.cons_isCycle_iff p hadj).mp hc₁ with ⟨hp, _⟩
      have hmem_p : s(u, v) ∈ p.edges := by
        simp only [Walk.edges_cons, List.mem_cons] at hmem₁
        rcases hmem₁ with heq | hp_mem
        · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd h.symm hwv
          · exact absurd h hadj.ne
        · exact hp_mem
      have hv_rev : v = p.reverse.snd :=
        hp.reverse.eq_snd_of_mem_edges (by rwa [Walk.edges_reverse, List.mem_reverse])
      have hrev_snd : (Walk.cons hadj p).reverse.snd = p.reverse.snd := by
        rw [Walk.reverse_cons]
        cases hpr : p.reverse with
        | nil =>
          exact (Walk.not_nil_of_isCycle_cons hc₁ (by
            rw [← Walk.length_eq_zero_iff, ← Walk.length_reverse, hpr]; rfl)).elim
        | cons _ _ => simp
      refine ⟨(Walk.cons hadj p).reverse, hc₁.reverse,
        by rw [SimpleCycle.ofWalk_reverse (Walk.cons hadj p) hc₁, hof₁],
        by rw [Walk.length_reverse, ← SimpleCycle.length_ofWalk (Walk.cons hadj p) hc₁, hof₁],
        by rw [hrev_snd, ← hv_rev]⟩

private lemma edgeCycleCountOfLength_triangleQuotientGraph (hk : 3 ≤ k) (hg : 6 ≤ g)
    (hN : ∀ w ∈ triangleForbiddenSet k g, w ∉ N) [Fintype (triangleQuotientVertex k g N)]
    {e : Sym2 (triangleQuotientVertex k g N)} (he : e ∈ (triangleQuotientGraph k g N).edgeSet) :
    (triangleQuotientGraph k g N).edgeCycleCountOfLength g e = 2 := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    rw [_root_.SimpleGraph.mem_edgeSet, triangleQuotientGraph_adj] at he
    obtain ⟨_, q, rfl, rfl⟩ := he
    have hset : (triangleQuotientGraph k g N).edgeCyclesOfLength g
        s(QuotientGroup.mk q, QuotientGroup.mk (q * qx k g N)) =
        {facialCycle hk hg hN q 1 (Or.inl rfl), facialCycle hk hg hN q (k - 1) (Or.inr rfl)} := by
      ext γ; simp only [mem_edgeCyclesOfLength, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hlen, hmem⟩
        obtain ⟨c, hc, rfl, _, hsnd⟩ := orient_cycle_to_edge γ hmem
        rw [SimpleCycle.length_ofWalk] at hlen
        have ⟨_, hsupp⟩ := classify_short_cycle_walk hk hg hN q hc (le_of_eq hlen) hsnd
        rcases hsupp with hs | hs
        · left; have hceq := Walk.ext_support hs; subst hceq; rfl
        · right; have hceq := Walk.ext_support hs; subst hceq; rfl
      · rintro (rfl | rfl)
        · exact ⟨facialCycle_length hk hg hN q 1 (Or.inl rfl),
            mem_edges_facialCycle_base hk hg hN q 1 (Or.inl rfl)⟩
        · exact ⟨facialCycle_length hk hg hN q (k - 1) (Or.inr rfl),
            mem_edges_facialCycle_base hk hg hN q (k - 1) (Or.inr rfl)⟩
    rw [edgeCycleCountOfLength_def, hset, Finset.card_pair (facialCycle_one_ne_pred hk hg hN q)]

private lemma egirth_triangleQuotientGraph (hk : 3 ≤ k) (hg : 6 ≤ g)
    (hN : ∀ w ∈ triangleForbiddenSet k g, w ∉ N) :
    (triangleQuotientGraph k g N).egirth = (g : ℕ∞) := by
  apply le_antisymm
  · have hle := (isCycle_facialCycleWalk hk hg hN
      (1 : TauCeti.TriangleGroup 2 k g ⧸ N) 1 (Or.inl rfl)).egirth_le_length
    rwa [facialCycleWalk_length] at hle
  · rw [_root_.SimpleGraph.le_egirth]
    intro u c hc
    by_contra hlt; push Not at hlt; rw [Nat.cast_lt] at hlt
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ v _ hadj p =>
      obtain ⟨_, q, hu, hv⟩ := (triangleQuotientGraph_adj k g N u v).mp hadj
      subst hu
      have ⟨heq, _⟩ := classify_short_cycle_walk hk hg hN q hc (le_of_lt hlt) (by simpa using hv)
      omega

/-- For `k ≥ 3`, `g ≥ 6`, and any normal subgroup `N ⊴ Δ(2, k, g)` with finite vertex quotient
avoiding `PaperLib.SimpleGraph.triangleForbiddenSet k g`, the quotient graph
`PaperLib.SimpleGraph.triangleQuotientGraph k g N` is edge-girth-regular with parameters
`(Fintype.card (triangleQuotientVertex k g N), k, g, 2)`. -/
theorem isEdgeGirthRegular_triangleQuotientGraph {k g : ℕ}
    (hk : 3 ≤ k) (hg : 6 ≤ g)
    (N : Subgroup (TauCeti.TriangleGroup 2 k g)) [N.Normal]
    (hN : ∀ w ∈ triangleForbiddenSet k g, w ∉ N)
    [Fintype (triangleQuotientVertex k g N)] :
    (triangleQuotientGraph k g N).IsEdgeGirthRegular
      (Fintype.card (triangleQuotientVertex k g N)) k g 2 := by
  classical
  rw [isEdgeGirthRegular_iff]
  exact ⟨rfl,
    isRegularOfDegree_triangleQuotientGraph hk hg hN,
    egirth_triangleQuotientGraph hk hg hN,
    fun e he ↦ edgeCycleCountOfLength_triangleQuotientGraph hk hg hN he⟩

end QuotientStructure

end PaperLib.SimpleGraph
