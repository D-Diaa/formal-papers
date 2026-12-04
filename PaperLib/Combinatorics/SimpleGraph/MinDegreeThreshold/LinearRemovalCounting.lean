module

public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import PaperLib.Combinatorics.MinDegreeThreshold.Removal

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Counting and Regularity Primitives for Linear Removal

This module provides reusable quantitative counting tools for bounding unlabelled subgraph copy
counts `G.copyCount H` and edge-pinned copy counts `copyCountContainingEdge H G e`:
1. **Jensen binomial-sum lower bound (`sum_choose_ge_of_sum_ge`)**: convexity of `x ↦ x ^ k` on
   `[0, ∞)` yields `∑ x ∈ s, (f x).choose k ≥ T ^ k / (k ! * 2 ^ k * M ^ (k - 1))`.
2. **Unlabelled subgraph-copy lower bounds from injective homomorphisms and blowup tuples**:
   `one_le_copyCount_of_copy`, `card_injHom_le_copyCount_mul_pow`,
   `card_blowup_le_copyCount_mul_pow`, and `card_blowup_le_copyCountContainingEdge_mul_pow`.
3. **Regularity degree inheritance and general counting lemma**:
   `card_lowDeg_lt_of_isUniform` and `copyCount_ge_of_regular_hom`, showing that any homomorphism
   `ψ : H →g F` into a cluster graph whose edges are `ξ`-uniform of density at least `d` produces
   `Ω_{d, h}(m ^ |W|)` unlabelled copies of `H`.

## Main declarations

* `PaperLib.SimpleGraph.max_sub_pow_le_factorial_mul_choose`
* `PaperLib.SimpleGraph.sum_choose_ge_of_sum_ge`
* `PaperLib.SimpleGraph.one_le_copyCount_of_copy`
* `PaperLib.SimpleGraph.card_injHom_le_copyCount_mul_pow`
* `PaperLib.SimpleGraph.card_blowup_le_copyCount_mul_pow`
* `PaperLib.SimpleGraph.card_blowup_le_copyCountContainingEdge_mul_pow`
* `PaperLib.SimpleGraph.card_lowDeg_lt_of_isUniform`
* `PaperLib.SimpleGraph.copyCount_ge_of_regular_hom`

## References

* L. Gishboliner, Z. Jin, and B. Sudakov, *The minimum degree removal lemma threshold*, J. Combin.
  Theory Ser. B **166** (2024), 203–221.
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib
namespace SimpleGraph

section JensenChoose

private lemma sub_pow_le_descFactorial (m k : ℕ) :
    ∀ j : ℕ, j ≤ k → (m - k) ^ j ≤ m.descFactorial j
  | 0, _ => by simp
  | j + 1, hjk => by
    rw [pow_succ, Nat.descFactorial_succ, mul_comm (m - j)]
    exact Nat.mul_le_mul (sub_pow_le_descFactorial m k j (by omega)) (by omega)

/-- Elementary lower bound `(max (m - k) 0) ^ k ≤ k ! * m.choose k` for `1 ≤ k`. -/
theorem max_sub_pow_le_factorial_mul_choose (m k : ℕ) (hk : 1 ≤ k) :
    (max ((m : ℝ) - (k : ℝ)) 0) ^ k ≤ (Nat.factorial k : ℝ) * (m.choose k : ℝ) := by
  by_cases hkm : k ≤ m
  · have hmax : max ((m : ℝ) - (k : ℝ)) 0 = ((m - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkm, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hkm))]
    rw [hmax]
    have hnat : (m - k) ^ k ≤ Nat.factorial k * m.choose k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact sub_pow_le_descFactorial m k k le_rfl
    exact_mod_cast hnat
  · have hle : (m : ℝ) - (k : ℝ) ≤ 0 := by
      have : m < k := by omega
      have : (m : ℝ) < (k : ℝ) := Nat.cast_lt.mpr this
      linarith
    rw [max_eq_right hle, zero_pow (by omega)]
    positivity

/-- Jensen lower bound for sums of binomial coefficients: if `#s ≤ M`, `1 ≤ k`, and
`2 * k * M ≤ T ≤ ∑ x ∈ s, f x`, then
`T ^ k / (k ! * 2 ^ k * M ^ (k - 1)) ≤ ∑ x ∈ s, (f x).choose k`. -/
theorem sum_choose_ge_of_sum_ge {α : Type*} (s : Finset α) (f : α → ℕ) {k : ℕ} (hk : 1 ≤ k)
    {M T : ℝ} (hM : 0 < M) (hs : (#s : ℝ) ≤ M) (hTM : 2 * (k : ℝ) * M ≤ T)
    (hsum : T ≤ ∑ x ∈ s, (f x : ℝ)) :
    T ^ k / ((Nat.factorial k : ℝ) * (2 : ℝ) ^ k * M ^ (k - 1)) ≤
      ∑ x ∈ s, ((f x).choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : 0 < T := by nlinarith
  let a : α → ℝ := fun x ↦ max ((f x : ℝ) - (k : ℝ)) 0
  have ha_nonneg : ∀ x ∈ s, 0 ≤ a x := fun x _ ↦ le_max_right _ _
  have hsum_a : T / 2 ≤ ∑ x ∈ s, a x := by
    have h1 : ∑ x ∈ s, ((f x : ℝ) - (k : ℝ)) ≤ ∑ x ∈ s, a x :=
      Finset.sum_le_sum fun x _ ↦ le_max_left _ _
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    nlinarith
  have hs_pos : (0 : ℝ) < (#s : ℝ) := by
    by_contra hle
    have hs0 : #s = 0 := by
      have : (#s : ℝ) ≤ 0 := le_of_not_gt hle
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    rw [Finset.card_eq_zero.mp hs0, Finset.sum_empty] at hsum_a
    linarith
  have hjensen : ((∑ x ∈ s, a x) / (#s : ℝ)) ^ k ≤ (∑ x ∈ s, (a x) ^ k) / (#s : ℝ) := by
    have h := Real.pow_arith_mean_le_arith_mean_pow s (fun _ ↦ 1 / (#s : ℝ)) a
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, hs_pos.ne'])
      ha_nonneg k
    simp only [one_div, ← Finset.mul_sum] at h
    simpa [div_eq_inv_mul] using h
  have hpow_ge : (T / 2) ^ k / M ^ (k - 1) ≤ ∑ x ∈ s, (a x) ^ k := by
    have h1 : (T / 2 / (#s : ℝ)) ^ k ≤ ((∑ x ∈ s, a x) / (#s : ℝ)) ^ k := by gcongr
    have h2 : (T / 2 / (#s : ℝ)) ^ k * (#s : ℝ) ≤ ∑ x ∈ s, (a x) ^ k :=
      (le_div_iff₀ hs_pos).mp (h1.trans hjensen)
    have h3 : (T / 2 / (#s : ℝ)) ^ k * (#s : ℝ) = (T / 2) ^ k / (#s : ℝ) ^ (k - 1) := by
      rw [div_pow]
      have hk_eq : (#s : ℝ) ^ k = (#s : ℝ) ^ (k - 1) * (#s : ℝ) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      rw [hk_eq, div_mul_eq_mul_div, mul_div_mul_right _ _ hs_pos.ne']
    rw [h3] at h2
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hs_pos.le hs (k - 1))).trans h2
  have hchoose_ge :
      ∑ x ∈ s, (a x) ^ k ≤ (Nat.factorial k : ℝ) * ∑ x ∈ s, ((f x).choose k : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ ↦ max_sub_pow_le_factorial_mul_choose (f x) k hk
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hcomb : (T / 2) ^ k / M ^ (k - 1) / (Nat.factorial k : ℝ) ≤
      ∑ x ∈ s, ((f x).choose k : ℝ) := by
    rw [div_le_iff₀ hfac_pos]
    exact (hpow_ge.trans hchoose_ge).trans_eq (mul_comm _ _)
  have hrew : (T / 2) ^ k / M ^ (k - 1) / (Nat.factorial k : ℝ) =
      T ^ k / ((Nat.factorial k : ℝ) * (2 : ℝ) ^ k * M ^ (k - 1)) := by
    rw [div_pow, div_div, div_div]
    ring
  rwa [hrew] at hcomb

end JensenChoose

section CopyCountBounds

/-- Any copy `φ : H.Copy G` witnesses `1 ≤ G.copyCount H`. -/
theorem one_le_copyCount_of_copy {W V : Type*} [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H.Copy G) :
    1 ≤ G.copyCount H := by
  classical
  rw [copyCount]
  exact Finset.card_pos.mpr ⟨φ.toSubgraph,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨φ.isoToSubgraph⟩⟩⟩

/-- Any finset `S` of injective graph homomorphisms `H →g G` has cardinality at most
`G.copyCount H * |W| ^ |W|`. -/
theorem card_injHom_le_copyCount_mul_pow {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (S : Finset (W → V))
    (hS : ∀ φ ∈ S, Function.Injective φ ∧ ∀ u v, H.Adj u v → G.Adj (φ u) (φ v)) :
    #S ≤ G.copyCount H * (Fintype.card W) ^ (Fintype.card W) := by
  classical
  let copies : Type _ := {K : G.Subgraph // Nonempty (H ≃g K.coe)}
  have hcopy_eq : G.copyCount H = Fintype.card copies := by
    rw [copyCount, ← Fintype.card_subtype]
  rw [hcopy_eq]
  let toCopy : (φ : W → V) → φ ∈ S → copies := fun φ hφ ↦
    let c : H.Copy G := ⟨⟨φ, fun huv ↦ (hS φ hφ).2 _ _ huv⟩, (hS φ hφ).1⟩
    ⟨c.toSubgraph, ⟨c.isoToSubgraph⟩⟩
  let f : S → copies := fun x ↦ toCopy x.1 x.2
  have hpart : #S = ∑ K : copies, #(Finset.univ.filter fun x : S ↦ f x = K) := by
    rw [← Fintype.card_coe S, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  rw [hpart]
  calc
    ∑ K : copies, #(Finset.univ.filter fun x : S ↦ f x = K)
      ≤ ∑ _K : copies, (Fintype.card W) ^ (Fintype.card W) := by
        refine Finset.sum_le_sum fun K _ ↦ ?_
        obtain ⟨iso⟩ := K.2
        have hcard_verts : Fintype.card K.1.verts = Fintype.card W :=
          Fintype.card_congr iso.symm.toEquiv
        let g : {x : S // f x = K} → (W → K.1.verts) := fun x w ↦
          ⟨x.1.1 w, by
            have hK : (toCopy x.1.1 x.1.2).1 = K.1 := congrArg Subtype.val x.2
            rw [← hK]
            exact ⟨w, trivial, rfl⟩⟩
        have hg_inj : Function.Injective g := fun x y hxy ↦ by
          apply Subtype.ext
          apply Subtype.ext
          funext w
          exact congrArg Subtype.val (congrFun hxy w)
        have hfib :
            #(Finset.univ.filter fun x : S ↦ f x = K) = Fintype.card {x : S // f x = K} := by
          rw [← Fintype.card_subtype]
        rw [hfib]
        calc
          Fintype.card {x : S // f x = K} ≤ Fintype.card (W → K.1.verts) :=
            Fintype.card_le_of_injective g hg_inj
          _ = (Fintype.card K.1.verts) ^ (Fintype.card W) := Fintype.card_fun
          _ = (Fintype.card W) ^ (Fintype.card W) := by rw [hcard_verts]
    _ = Fintype.card copies * (Fintype.card W) ^ (Fintype.card W) := by
        simp [Finset.sum_const]

/-- Blowup-tuple lower bound on `G.copyCount H`: if `part : W → Fin r` partitions `W` and `T` is a
finset of pairwise-disjoint `r`-tuples of vertex subsets of `V` matching the part sizes and
realizing all edges of `H`, then `#T ≤ G.copyCount H * (2 ^ |W|) ^ r`. -/
theorem card_blowup_le_copyCount_mul_pow {W V : Type*} [Fintype W] [Fintype V] {r : ℕ}
    (H : SimpleGraph W) (G : SimpleGraph V) (part : W → Fin r)
    (T : Finset (Fin r → Finset V))
    (hcard : ∀ A ∈ T, ∀ i : Fin r, #(A i) = #(Finset.univ.filter fun w : W ↦ part w = i))
    (hdisj : ∀ A ∈ T, ∀ i j : Fin r, i ≠ j → Disjoint (A i) (A j))
    (hadj : ∀ A ∈ T, ∀ u v : W, H.Adj u v → ∀ x ∈ A (part u), ∀ y ∈ A (part v), G.Adj x y) :
    #T ≤ G.copyCount H * (2 ^ Fintype.card W) ^ r := by
  classical
  let copies : Type _ := {K : G.Subgraph // Nonempty (H ≃g K.coe)}
  have hcopy_eq : G.copyCount H = Fintype.card copies := by
    rw [copyCount, ← Fintype.card_subtype]
  rw [hcopy_eq]
  have hmkCopy : ∀ A ∈ T, ∃ c : H.Copy G, ∀ i : Fin r, ∀ x ∈ A i, x ∈ c.toSubgraph.verts := by
    intro A hA
    let e : ∀ i : Fin r, {w : W // part w = i} ≃ A i := fun i ↦
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard A hA i, Fintype.card_subtype])
    let φ : W → V := fun w ↦ (e (part w) ⟨w, rfl⟩).1
    have hφ_mem : ∀ w : W, φ w ∈ A (part w) := fun w ↦ (e (part w) ⟨w, rfl⟩).2
    have hφ_inj : Function.Injective φ := fun u v huv ↦ by
      have hp : part u = part v := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj A hA _ _ hne) (hφ_mem u) (huv ▸ hφ_mem v)
      have haux : ∀ (i j : Fin r) (hu : part u = i) (hv : part v = j), i = j →
          (e i ⟨u, hu⟩).1 = (e j ⟨v, hv⟩).1 → u = v := by
        rintro i _ hu hv rfl h
        exact congrArg Subtype.val ((e i).injective (Subtype.ext h))
      exact haux (part u) (part v) rfl rfl hp huv
    let c : H.Copy G :=
      ⟨⟨φ, fun {u v} huv ↦ hadj A hA u v huv (φ u) (hφ_mem u) (φ v) (hφ_mem v)⟩, hφ_inj⟩
    refine ⟨c, fun i x hx ↦ ?_⟩
    obtain ⟨⟨w, hw⟩, hwx⟩ := (e i).surjective ⟨x, hx⟩
    refine ⟨w, trivial, ?_⟩
    subst hw
    exact congrArg Subtype.val hwx
  choose cOf hcOf using hmkCopy
  let f : T → copies := fun x ↦ ⟨(cOf x.1 x.2).toSubgraph, ⟨(cOf x.1 x.2).isoToSubgraph⟩⟩
  have hpart : #T = ∑ K : copies, #(Finset.univ.filter fun x : T ↦ f x = K) := by
    rw [← Fintype.card_coe T, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  rw [hpart]
  calc
    ∑ K : copies, #(Finset.univ.filter fun x : T ↦ f x = K)
      ≤ ∑ _K : copies, (2 ^ Fintype.card W) ^ r := by
        refine Finset.sum_le_sum fun K _ ↦ ?_
        obtain ⟨iso⟩ := K.2
        have hcard_verts : #(K.1.verts.toFinset) = Fintype.card W := by
          rw [Set.toFinset_card]
          exact Fintype.card_congr iso.symm.toEquiv
        let g : {x : T // f x = K} → (Fin r → K.1.verts.toFinset.powerset) := fun x i ↦
          ⟨x.1.1 i, Finset.mem_powerset.mpr fun v hv ↦ by
            rw [Set.mem_toFinset]
            have hK : (cOf x.1.1 x.1.2).toSubgraph = K.1 := congrArg Subtype.val x.2
            rw [← hK]
            exact hcOf x.1.1 x.1.2 i v hv⟩
        have hg_inj : Function.Injective g := fun x y hxy ↦ by
          apply Subtype.ext
          apply Subtype.ext
          funext i
          exact congrArg Subtype.val (congrFun hxy i)
        have hfib :
            #(Finset.univ.filter fun x : T ↦ f x = K) = Fintype.card {x : T // f x = K} := by
          rw [← Fintype.card_subtype]
        rw [hfib]
        calc
          Fintype.card {x : T // f x = K}
            ≤ Fintype.card (Fin r → K.1.verts.toFinset.powerset) :=
              Fintype.card_le_of_injective g hg_inj
          _ = (Fintype.card K.1.verts.toFinset.powerset) ^ r := by simp
          _ = (2 ^ Fintype.card W) ^ r := by
            rw [Fintype.card_coe, Finset.card_powerset, hcard_verts]
    _ = Fintype.card copies * (2 ^ Fintype.card W) ^ r := by
        simp [Finset.sum_const]

/-- Edge-pinned blowup-tuple lower bound on `copyCountContainingEdge H G s(p, q)`: when two parts
are singleton parts `{u₀}` and `{v₀}` of an edge `H.Adj u₀ v₀` pinned to `{p}` and `{q}`, every
tuple in `T` yields a copy of `H` containing `s(p, q)`. -/
theorem card_blowup_le_copyCountContainingEdge_mul_pow {W V : Type*} [Fintype W] [Finite V]
    {r : ℕ} (H : SimpleGraph W) (G : SimpleGraph V) (part : W → Fin r)
    {u₀ v₀ : W} (huv₀ : H.Adj u₀ v₀) (p q : V) (T : Finset (Fin r → Finset V))
    (hcard : ∀ A ∈ T, ∀ i : Fin r, #(A i) = #(Finset.univ.filter fun w : W ↦ part w = i))
    (hdisj : ∀ A ∈ T, ∀ i j : Fin r, i ≠ j → Disjoint (A i) (A j))
    (hadj : ∀ A ∈ T, ∀ u v : W, H.Adj u v → ∀ x ∈ A (part u), ∀ y ∈ A (part v), G.Adj x y)
    (hpin : ∀ A ∈ T, A (part u₀) = {p} ∧ A (part v₀) = {q}) :
    #T ≤ copyCountContainingEdge H G s(p, q) * (2 ^ Fintype.card W) ^ r := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let copies : Type _ := {K : G.Subgraph // Nonempty (K.coe ≃g H) ∧ s(p, q) ∈ K.edgeSet}
  have hcopy_eq : copyCountContainingEdge H G s(p, q) = Fintype.card copies := by
    rw [copyCountContainingEdge_def, Nat.card_eq_fintype_card]
  rw [hcopy_eq]
  have hmkCopy : ∀ A ∈ T, ∃ c : H.Copy G,
      s(p, q) ∈ c.toSubgraph.edgeSet ∧ ∀ i : Fin r, ∀ x ∈ A i, x ∈ c.toSubgraph.verts := by
    intro A hA
    let e : ∀ i : Fin r, {w : W // part w = i} ≃ A i := fun i ↦
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard A hA i, Fintype.card_subtype])
    let φ : W → V := fun w ↦ (e (part w) ⟨w, rfl⟩).1
    have hφ_mem : ∀ w : W, φ w ∈ A (part w) := fun w ↦ (e (part w) ⟨w, rfl⟩).2
    have hφ_inj : Function.Injective φ := fun u v huv ↦ by
      have hp : part u = part v := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj A hA _ _ hne) (hφ_mem u) (huv ▸ hφ_mem v)
      have haux : ∀ (i j : Fin r) (hu : part u = i) (hv : part v = j), i = j →
          (e i ⟨u, hu⟩).1 = (e j ⟨v, hv⟩).1 → u = v := by
        rintro i _ hu hv rfl h
        exact congrArg Subtype.val ((e i).injective (Subtype.ext h))
      exact haux (part u) (part v) rfl rfl hp huv
    let c : H.Copy G :=
      ⟨⟨φ, fun {u v} huv ↦ hadj A hA u v huv (φ u) (hφ_mem u) (φ v) (hφ_mem v)⟩, hφ_inj⟩
    have hφu₀ : φ u₀ = p := Finset.mem_singleton.mp ((hpin A hA).1 ▸ hφ_mem u₀)
    have hφv₀ : φ v₀ = q := Finset.mem_singleton.mp ((hpin A hA).2 ▸ hφ_mem v₀)
    have hedge : s(p, q) ∈ c.toSubgraph.edgeSet := by
      rw [edgeSet_toSubgraph_eq_copyEdgeSet]
      exact ⟨s(u₀, v₀), huv₀, by simp [c, hφu₀, hφv₀]⟩
    refine ⟨c, hedge, fun i x hx ↦ ?_⟩
    obtain ⟨⟨w, hw⟩, hwx⟩ := (e i).surjective ⟨x, hx⟩
    refine ⟨w, trivial, ?_⟩
    subst hw
    exact congrArg Subtype.val hwx
  choose cOf hcOf using hmkCopy
  let f : T → copies := fun x ↦
    ⟨(cOf x.1 x.2).toSubgraph, ⟨(cOf x.1 x.2).isoToSubgraph.symm⟩, (hcOf x.1 x.2).1⟩
  have hpart : #T = ∑ K : copies, #(Finset.univ.filter fun x : T ↦ f x = K) := by
    rw [← Fintype.card_coe T, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  rw [hpart]
  calc
    ∑ K : copies, #(Finset.univ.filter fun x : T ↦ f x = K)
      ≤ ∑ _K : copies, (2 ^ Fintype.card W) ^ r := by
        refine Finset.sum_le_sum fun K _ ↦ ?_
        obtain ⟨iso⟩ := K.2.1
        have hcard_verts : #(K.1.verts.toFinset) = Fintype.card W := by
          rw [Set.toFinset_card]
          exact Fintype.card_congr iso.toEquiv
        let g : {x : T // f x = K} → (Fin r → K.1.verts.toFinset.powerset) := fun x i ↦
          ⟨x.1.1 i, Finset.mem_powerset.mpr fun v hv ↦ by
            rw [Set.mem_toFinset]
            have hK : (cOf x.1.1 x.1.2).toSubgraph = K.1 := congrArg Subtype.val x.2
            rw [← hK]
            exact (hcOf x.1.1 x.1.2).2 i v hv⟩
        have hg_inj : Function.Injective g := fun x y hxy ↦ by
          apply Subtype.ext
          apply Subtype.ext
          funext i
          exact congrArg Subtype.val (congrFun hxy i)
        have hfib :
            #(Finset.univ.filter fun x : T ↦ f x = K) = Fintype.card {x : T // f x = K} := by
          rw [← Fintype.card_subtype]
        rw [hfib]
        calc
          Fintype.card {x : T // f x = K}
            ≤ Fintype.card (Fin r → K.1.verts.toFinset.powerset) :=
              Fintype.card_le_of_injective g hg_inj
          _ = (Fintype.card K.1.verts.toFinset.powerset) ^ r := by simp
          _ = (2 ^ Fintype.card W) ^ r := by
            rw [Fintype.card_coe, Finset.card_powerset, hcard_verts]
    _ = Fintype.card copies * (2 ^ Fintype.card W) ^ r := by
        simp [Finset.sum_const]

end CopyCountBounds

section RegularityCounting

/-- In a `ξ`-uniform pair `(X, Y)` of density at least `d`, for any subset `Y' ⊆ Y` with
`#Y * ξ ≤ #Y'`, fewer than `#X * ξ` vertices of `X` have fewer than `(d - ξ) * #Y'` neighbors
in `Y'`. -/
theorem card_lowDeg_lt_of_isUniform {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X Y Y' : Finset V} {ξ d : ℝ}
    (hd0 : 0 < d) (hunif : G.IsUniform ξ X Y) (hd : d ≤ (G.edgeDensity X Y : ℝ))
    (hY'sub : Y' ⊆ Y) (hY'card : (#Y : ℝ) * ξ ≤ (#Y' : ℝ)) :
    (#(X.filter fun x ↦ (#(G.neighborFinset x ∩ Y') : ℝ) < (d - ξ) * (#Y' : ℝ)) : ℝ) <
      (#X : ℝ) * ξ := by
  let B : Finset V := X.filter fun x ↦ (#(G.neighborFinset x ∩ Y') : ℝ) < (d - ξ) * (#Y' : ℝ)
  change (#B : ℝ) < (#X : ℝ) * ξ
  by_contra hge
  push Not at hge
  have hξ_pos : 0 < ξ := hunif.pos
  have hBsub : B ⊆ X := Finset.filter_subset _ _
  have hdens : d - ξ < (G.edgeDensity B Y' : ℝ) := by
    have h := hunif hBsub hY'sub hge hY'card
    have h1 := (abs_sub_lt_iff.mp h).2
    linarith
  have hBpos : 0 < #B := by
    by_contra h0
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
    have hX0 : #X = 0 := by
      have : (#X : ℝ) * ξ ≤ 0 := by simpa [hB0] using hge
      have : (#X : ℝ) ≤ 0 := nonpos_of_mul_nonpos_left this hξ_pos
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    have hXemp : X = ∅ := Finset.card_eq_zero.mp hX0
    simp only [hXemp, SimpleGraph.edgeDensity_empty_left, Rat.cast_zero] at hd
    linarith
  have hY'pos : 0 < #Y' := by
    by_contra h0
    have hY'0 : Y' = ∅ := Finset.card_eq_zero.mp (by omega)
    have hY0 : #Y = 0 := by
      have : (#Y : ℝ) * ξ ≤ 0 := by simpa [hY'0] using hY'card
      have : (#Y : ℝ) ≤ 0 := nonpos_of_mul_nonpos_left this hξ_pos
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    have hYemp : Y = ∅ := Finset.card_eq_zero.mp hY0
    simp only [hYemp, SimpleGraph.edgeDensity_empty_right, Rat.cast_zero] at hd
    linarith
  have hinter : (#(G.interedges B Y') : ℝ) < (#B : ℝ) * ((d - ξ) * (#Y' : ℝ)) := by
    have hsum_eq : #(G.interedges B Y') = ∑ x ∈ B, #(G.neighborFinset x ∩ Y') := by
      rw [SimpleGraph.interedges, Rel.interedges_eq_biUnion, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.card_map]
        congr 1
        ext y
        simp [G.mem_neighborFinset, and_comm]
      · intro x _ y _ hxy
        refine Finset.disjoint_left.mpr fun p hpx hpy ↦ ?_
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hpx hpy
        obtain ⟨_, _, rfl⟩ := hpx
        obtain ⟨_, _, hp⟩ := hpy
        exact hxy (congrArg Prod.fst hp).symm
    rw [hsum_eq, Nat.cast_sum]
    have hlt : ∑ x ∈ B, (#(G.neighborFinset x ∩ Y') : ℝ) <
        ∑ _x ∈ B, ((d - ξ) * (#Y' : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hBpos) fun x hx ↦
        (Finset.mem_filter.mp hx).2
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  have hden_eq : (G.edgeDensity B Y' : ℝ) =
      (#(G.interedges B Y') : ℝ) / ((#B : ℝ) * (#Y' : ℝ)) := by
    rw [SimpleGraph.edgeDensity, Rel.edgeDensity]
    push_cast
    rfl
  rw [hden_eq, lt_div_iff₀ (by positivity)] at hdens
  linarith

/-- **General Regularity Counting Lemma**: if `ψ : H →g F` maps a finite graph `H` on `W`
(`h = |W|`) into a reduced graph `F` whose vertices correspond to clusters `C : U → Finset V`
of size at least `m` with every `F`-edge `ξ`-uniform of density at least `d`, then
`G.copyCount H ≥ ((d / 2) ^ (h * h) / (2 ^ h * h ^ h)) * m ^ h`. -/
theorem copyCount_ge_of_regular_hom {W U V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (F : SimpleGraph U) (G : SimpleGraph V) [DecidableRel G.Adj]
    (ψ : H →g F) (C : U → Finset V) {ξ d : ℝ} {m : ℕ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hξd : ξ ≤ d / 2)
    (hξ : ξ ≤ (d / 2) ^ (Fintype.card W) / (4 * ((Fintype.card W : ℝ) + 1)))
    (hm_size : ∀ u : U, m ≤ #(C u))
    (hm_large : (4 * (Fintype.card W : ℝ)) / (d / 2) ^ (Fintype.card W) ≤ (m : ℝ))
    (hunif : ∀ a b : U, F.Adj a b →
      G.IsUniform ξ (C a) (C b) ∧ d ≤ (G.edgeDensity (C a) (C b) : ℝ)) :
    (((d / 2) ^ (Fintype.card W * Fintype.card W)) /
        ((2 : ℝ) ^ (Fintype.card W) * ((Fintype.card W : ℝ) ^ (Fintype.card W)))) *
        (m : ℝ) ^ (Fintype.card W) ≤
      (G.copyCount H : ℝ) := by
  classical
  set h : ℕ := Fintype.card W
  set β : ℝ := d / 2
  have hβ_pos : 0 < β := by positivity
  have hβ_le1 : β ≤ 1 := by dsimp only [β]; linarith
  have hβh_pos : 0 < β ^ h := pow_pos hβ_pos h
  have hd_sub_ge : β ≤ d - ξ := by dsimp only [β] at hξd ⊢; linarith
  have h4h1_ge1 : (1 : ℝ) ≤ 4 * ((h : ℝ) + 1) := by
    have : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    linarith
  -- Inductive counting on subsets `R : Finset W` of remaining vertices to embed
  have hind : ∀ (R : Finset W) (A : W → Finset V) (B : Finset V),
      (∀ w ∈ R, A w ⊆ C (ψ w)) →
      (∀ w ∈ R, (#(C (ψ w)) : ℝ) * β ^ (h - #R) ≤ (#(A w) : ℝ)) →
      #B ≤ h - #R →
      ((β ^ (h * #R) / (2 : ℝ) ^ #R) * (m : ℝ) ^ #R) ≤
        (#(Finset.univ.filter fun φ : R → V ↦
          Function.Injective φ ∧
          (∀ w : R, φ w ∈ A w.1 ∧ φ w ∉ B) ∧
          (∀ u v : R, H.Adj u.1 v.1 → G.Adj (φ u) (φ v))) : ℝ) := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro A B _ _ _
      simp only [Finset.card_empty, mul_zero, pow_zero, div_one, mul_one]
      let E0 : Finset W := ∅
      have hne : (Finset.univ.filter fun φ : E0 → V ↦
          Function.Injective φ ∧
          (∀ w : E0, φ w ∈ A w.1 ∧ φ w ∉ B) ∧
          (∀ u v : E0, H.Adj u.1 v.1 → G.Adj (φ u) (φ v))).Nonempty :=
        ⟨fun w ↦ False.elim (Finset.notMem_empty w.1 w.2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun u _ ↦ False.elim (Finset.notMem_empty u.1 u.2),
            fun w ↦ False.elim (Finset.notMem_empty w.1 w.2),
            fun u _ _ ↦ False.elim (Finset.notMem_empty u.1 u.2)⟩⟩
      exact_mod_cast Finset.card_pos.mpr hne
    | @insert u R huR ih =>
      intro A B hAsub hAcard hBcard
      let Uins : Finset W := insert u R
      have hcard_ins : #Uins = #R + 1 := Finset.card_insert_of_notMem huR
      have hR_lt_h : #R + 1 ≤ h := by
        rw [← hcard_ins]
        exact Finset.card_le_univ _
      set α : ℝ := β ^ (h - (#R + 1))
      have hα_ge : β ^ h ≤ α := pow_le_pow_of_le_one hβ_pos.le hβ_le1 (Nat.sub_le h (#R + 1))
      have hα_pos : 0 < α := pow_pos hβ_pos _
      -- Bad choices in `A u` for each neighbor `v ∈ R` of `u`
      let nbR : Finset W := R.filter fun v ↦ H.Adj u v
      let bad : W → Finset V := fun v ↦
        (C (ψ u)).filter fun x ↦ (#(G.neighborFinset x ∩ A v) : ℝ) < (d - ξ) * (#(A v) : ℝ)
      let goodU : Finset V := A u \ (B ∪ nbR.biUnion bad)
      have hbad_lt : ∀ v ∈ nbR, (#(bad v) : ℝ) < (#(C (ψ u)) : ℝ) * ξ := by
        intro v hv
        have hvR : v ∈ R := (Finset.mem_filter.mp hv).1
        have huv : H.Adj u v := (Finset.mem_filter.mp hv).2
        have hFadj : F.Adj (ψ u) (ψ v) := ψ.map_adj huv
        obtain ⟨huv_unif, huv_dens⟩ := hunif (ψ u) (ψ v) hFadj
        have hAv_sub : A v ⊆ C (ψ v) := hAsub v (Finset.mem_insert_of_mem hvR)
        have hAv_card : (#(C (ψ v)) : ℝ) * ξ ≤ (#(A v) : ℝ) := by
          have h1 : ξ ≤ α := (hξ.trans (div_le_self hβh_pos.le h4h1_ge1)).trans hα_ge
          have h2 : (#(C (ψ v)) : ℝ) * α ≤ (#(A v) : ℝ) := by
            simpa [Uins, hcard_ins, α] using hAcard v (Finset.mem_insert_of_mem hvR)
          exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans h2
        exact card_lowDeg_lt_of_isUniform G hd0 huv_unif huv_dens hAv_sub hAv_card
      have hgoodU_card : (α / 2) * (m : ℝ) ≤ (#goodU : ℝ) := by
        have hAu_card : (#(C (ψ u)) : ℝ) * α ≤ (#(A u) : ℝ) := by
          simpa [Uins, hcard_ins, α] using hAcard u (Finset.mem_insert_self u R)
        have hBi_bound : (#(nbR.biUnion bad) : ℝ) ≤ (#(C (ψ u)) : ℝ) * (α / 4) := by
          by_cases hnb_emp : nbR = ∅
          · rw [hnb_emp, Finset.biUnion_empty, Finset.card_empty, Nat.cast_zero]
            positivity
          · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hnb_emp
            have hξ_pos : 0 < ξ :=
              (hunif (ψ u) (ψ v₀) (ψ.map_adj (Finset.mem_filter.mp hv₀).2)).1.pos
            have h1 : #(nbR.biUnion bad) ≤ ∑ v ∈ nbR, #(bad v) := Finset.card_biUnion_le
            have h2 : (∑ v ∈ nbR, (#(bad v) : ℝ)) ≤ ∑ _v ∈ nbR, ((#(C (ψ u)) : ℝ) * ξ) :=
              Finset.sum_le_sum fun v hv ↦ (hbad_lt v hv).le
            have hnbR_le : (#nbR : ℝ) ≤ (h : ℝ) :=
              Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega))
            have hRξ : (h : ℝ) * ξ ≤ α / 4 := by
              have hdiv : ((h : ℝ) + 1) * ξ ≤ β ^ h / 4 := by
                have := mul_le_mul_of_nonneg_left hξ (show (0 : ℝ) ≤ (h : ℝ) + 1 by positivity)
                calc
                  ((h : ℝ) + 1) * ξ
                    ≤ ((h : ℝ) + 1) * (β ^ h / (4 * ((h : ℝ) + 1))) := this
                  _ = β ^ h / 4 := by
                    have hne : (h : ℝ) + 1 ≠ 0 := by positivity
                    field_simp [hne]
              nlinarith
            calc
              (#(nbR.biUnion bad) : ℝ) ≤ ∑ v ∈ nbR, (#(bad v) : ℝ) := by exact_mod_cast h1
              _ ≤ (#nbR : ℝ) * ((#(C (ψ u)) : ℝ) * ξ) := by simpa [Finset.sum_const] using h2
              _ ≤ (h : ℝ) * ((#(C (ψ u)) : ℝ) * ξ) :=
                mul_le_mul_of_nonneg_right hnbR_le (by positivity)
              _ = (#(C (ψ u)) : ℝ) * ((h : ℝ) * ξ) := by ring
              _ ≤ (#(C (ψ u)) : ℝ) * (α / 4) :=
                mul_le_mul_of_nonneg_left hRξ (Nat.cast_nonneg _)
        have hB_bound : (#B : ℝ) ≤ (#(C (ψ u)) : ℝ) * (α / 4) := by
          have hB_le_h : (#B : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr (hBcard.trans (Nat.sub_le _ _))
          have hm_le_C : (m : ℝ) ≤ (#(C (ψ u)) : ℝ) := Nat.cast_le.mpr (hm_size (ψ u))
          have h4h : (h : ℝ) ≤ (m : ℝ) * (β ^ h / 4) := by
            have := (div_le_iff₀ hβh_pos).mp hm_large
            linarith
          calc
            (#B : ℝ) ≤ (h : ℝ) := hB_le_h
            _ ≤ (m : ℝ) * (β ^ h / 4) := h4h
            _ ≤ (#(C (ψ u)) : ℝ) * (α / 4) :=
              mul_le_mul hm_le_C (by linarith) (by positivity) (Nat.cast_nonneg _)
        have hsdiff : (#(A u) : ℝ) - (#B : ℝ) - (#(nbR.biUnion bad) : ℝ) ≤ (#goodU : ℝ) := by
          have hnat : #(A u) ≤ #goodU + #(B ∪ nbR.biUnion bad) := by
            have hsub : A u ⊆ goodU ∪ (B ∪ nbR.biUnion bad) := fun x hx ↦ by
              by_cases hmem : x ∈ B ∪ nbR.biUnion bad
              · exact Finset.mem_union_right _ hmem
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hmem⟩)
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hun : #(B ∪ nbR.biUnion bad) ≤ #B + #(nbR.biUnion bad) := Finset.card_union_le _ _
          have hnat' : #(A u) ≤ #goodU + #B + #(nbR.biUnion bad) := by omega
          have hR' : (#(A u) : ℝ) ≤ (#goodU : ℝ) + (#B : ℝ) + (#(nbR.biUnion bad) : ℝ) := by
            exact_mod_cast hnat'
          linarith
        have hm_le_C : (m : ℝ) ≤ (#(C (ψ u)) : ℝ) := Nat.cast_le.mpr (hm_size (ψ u))
        nlinarith
      -- For each `x ∈ goodU`, IH produces many valid extensions on `R`
      let extSet : V → Finset (R → V) := fun x ↦
        let A' : W → Finset V := fun v ↦ if H.Adj u v then G.neighborFinset x ∩ A v else A v
        Finset.univ.filter fun φ : R → V ↦
          Function.Injective φ ∧
          (∀ w : R, φ w ∈ A' w.1 ∧ φ w ∉ insert x B) ∧
          (∀ a b : R, H.Adj a.1 b.1 → G.Adj (φ a) (φ b))
      have hext_card : ∀ x ∈ goodU,
          ((β ^ (h * #R) / (2 : ℝ) ^ #R) * (m : ℝ) ^ #R) ≤ (#(extSet x) : ℝ) := by
        intro x hx
        have hxA : x ∈ A u := (Finset.mem_sdiff.mp hx).1
        have hxNot : x ∉ B ∪ nbR.biUnion bad := (Finset.mem_sdiff.mp hx).2
        have hxNotBad : ∀ v ∈ nbR, x ∉ bad v := fun v hv hbad ↦
          hxNot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv, hbad⟩))
        let A' : W → Finset V := fun v ↦ if H.Adj u v then G.neighborFinset x ∩ A v else A v
        refine ih A' (insert x B) (fun v hv ↦ ?_) (fun v hv ↦ ?_) ?_
        · dsimp only [A']
          split_ifs
          · exact Finset.inter_subset_right.trans (hAsub v (Finset.mem_insert_of_mem hv))
          · exact hAsub v (Finset.mem_insert_of_mem hv)
        · have hv_card : (#(C (ψ v)) : ℝ) * α ≤ (#(A v) : ℝ) := by
            simpa [Uins, hcard_ins, α] using hAcard v (Finset.mem_insert_of_mem hv)
          have hpow_step : β ^ (h - #R) = β * α := by
            dsimp only [α]
            rw [show h - #R = (h - (#R + 1)) + 1 by omega, pow_succ, mul_comm]
          rw [hpow_step]
          dsimp only [A']
          split_ifs with huv
          · have hv_nb : v ∈ nbR := Finset.mem_filter.mpr ⟨hv, huv⟩
            have hxC : x ∈ C (ψ u) := hAsub u (Finset.mem_insert_self u R) hxA
            have hge : (d - ξ) * (#(A v) : ℝ) ≤ (#(G.neighborFinset x ∩ A v) : ℝ) := by
              by_contra hlt
              push Not at hlt
              exact hxNotBad v hv_nb (Finset.mem_filter.mpr ⟨hxC, hlt⟩)
            calc
              (#(C (ψ v)) : ℝ) * (β * α) = β * ((#(C (ψ v)) : ℝ) * α) := by ring
              _ ≤ β * (#(A v) : ℝ) := mul_le_mul_of_nonneg_left hv_card hβ_pos.le
              _ ≤ (d - ξ) * (#(A v) : ℝ) := mul_le_mul_of_nonneg_right hd_sub_ge (Nat.cast_nonneg _)
              _ ≤ (#(G.neighborFinset x ∩ A v) : ℝ) := hge
          · calc
              (#(C (ψ v)) : ℝ) * (β * α) = β * ((#(C (ψ v)) : ℝ) * α) := by ring
              _ ≤ 1 * ((#(C (ψ v)) : ℝ) * α) :=
                mul_le_mul_of_nonneg_right hβ_le1 (by positivity)
              _ = (#(C (ψ v)) : ℝ) * α := one_mul _
              _ ≤ (#(A v) : ℝ) := hv_card
        · have : #(insert x B) ≤ #B + 1 := Finset.card_insert_le x B
          change #B ≤ h - #Uins at hBcard
          rw [hcard_ins] at hBcard
          omega
      -- Inject `Σ x ∈ goodU, extSet x` into the target finset on `Uins`
      let target := Finset.univ.filter fun φ : Uins → V ↦
        Function.Injective φ ∧
        (∀ w : Uins, φ w ∈ A w.1 ∧ φ w ∉ B) ∧
        (∀ a b : Uins, H.Adj a.1 b.1 → G.Adj (φ a) (φ b))
      let emb : (Σ _ : V, R → V) → (Uins → V) := fun ⟨x, φ⟩ w ↦
        if hw : w.1 = u then x else φ ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left hw⟩
      have hcard_sigma : ∑ x ∈ goodU, #(extSet x) ≤ #target := by
        rw [← Finset.card_sigma]
        refine Finset.card_le_card_of_injOn emb (fun ⟨x, φ⟩ hmem ↦ ?_)
          (fun ⟨x₁, φ₁⟩ _ ⟨x₂, φ₂⟩ _ heq ↦ ?_)
        · obtain ⟨hx, hφ⟩ := Finset.mem_sigma.mp hmem
          obtain ⟨_, hφ_inj, hφ_mem, hφ_adj⟩ := Finset.mem_filter.mp hφ
          have hxA : x ∈ A u := (Finset.mem_sdiff.mp hx).1
          have hxB : x ∉ B := fun h ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · intro a b hab
            dsimp only [emb] at hab
            by_cases ha : a.1 = u <;> by_cases hb : b.1 = u
            · exact Subtype.ext (ha.trans hb.symm)
            · simp only [ha, hb, dite_true, dite_false] at hab
              have hnot := (hφ_mem ⟨b.1, (Finset.mem_insert.mp b.2).resolve_left hb⟩).2
              exact (hnot (Finset.mem_insert.mpr (Or.inl hab.symm))).elim
            · simp only [ha, hb, dite_true, dite_false] at hab
              have hnot := (hφ_mem ⟨a.1, (Finset.mem_insert.mp a.2).resolve_left ha⟩).2
              exact (hnot (Finset.mem_insert.mpr (Or.inl hab))).elim
            · simp only [ha, hb, dite_false] at hab
              exact Subtype.ext (by simpa using congrArg Subtype.val (hφ_inj hab))
          · intro w
            dsimp only [emb]
            by_cases hw : w.1 = u
            · simp only [hw, dite_true]; exact ⟨hxA, hxB⟩
            · simp only [hw, dite_false]
              have hwm := hφ_mem ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left hw⟩
              refine ⟨?_, fun hB ↦ hwm.2 (Finset.mem_insert_of_mem hB)⟩
              have h1 := hwm.1
              dsimp only at h1
              split_ifs at h1 with huv
              · exact (Finset.mem_inter.mp h1).2
              · exact h1
          · intro a b hab
            dsimp only [emb]
            by_cases ha : a.1 = u <;> by_cases hb : b.1 = u
            · rw [ha, hb] at hab; exact (H.loopless.irrefl u hab).elim
            · simp only [ha, hb, dite_true, dite_false]
              have h1 := (hφ_mem ⟨b.1, (Finset.mem_insert.mp b.2).resolve_left hb⟩).1
              have huv : H.Adj u b.1 := ha ▸ hab
              dsimp only at h1
              simp only [huv, ite_true] at h1
              exact (G.mem_neighborFinset x _).mp (Finset.mem_inter.mp h1).1
            · simp only [ha, hb, dite_true, dite_false]
              have h1 := (hφ_mem ⟨a.1, (Finset.mem_insert.mp a.2).resolve_left ha⟩).1
              have huv : H.Adj u a.1 := hb ▸ hab.symm
              dsimp only at h1
              simp only [huv, ite_true] at h1
              exact ((G.mem_neighborFinset x _).mp (Finset.mem_inter.mp h1).1).symm
            · simp only [ha, hb, dite_false]
              exact hφ_adj ⟨a.1, _⟩ ⟨b.1, _⟩ hab
        · have hx_eq : x₁ = x₂ := by
            have := congrFun heq ⟨u, Finset.mem_insert_self u R⟩
            simpa [emb] using this
          subst hx_eq
          congr 1
          funext w
          have hwne : w.1 ≠ u := fun h ↦ huR (h ▸ w.2)
          have := congrFun heq ⟨w.1, Finset.mem_insert_of_mem w.2⟩
          simpa [emb, hwne] using this
      -- Combine the product lower bound
      have hprod : ((β ^ (h * (#R + 1)) / (2 : ℝ) ^ (#R + 1)) * (m : ℝ) ^ (#R + 1)) ≤
          ∑ x ∈ goodU, (#(extSet x) : ℝ) := by
        have hstep : (α / 2) * (m : ℝ) * ((β ^ (h * #R) / (2 : ℝ) ^ #R) * (m : ℝ) ^ #R) ≤
            ∑ x ∈ goodU, (#(extSet x) : ℝ) := by
          calc
            (α / 2) * (m : ℝ) * ((β ^ (h * #R) / (2 : ℝ) ^ #R) * (m : ℝ) ^ #R)
              ≤ (#goodU : ℝ) * ((β ^ (h * #R) / (2 : ℝ) ^ #R) * (m : ℝ) ^ #R) :=
                mul_le_mul_of_nonneg_right hgoodU_card (by positivity)
            _ = ∑ _x ∈ goodU, ((β ^ (h * #R) / (2 : ℝ) ^ #R) * (m : ℝ) ^ #R) := by
                simp [Finset.sum_const]
            _ ≤ ∑ x ∈ goodU, (#(extSet x) : ℝ) := Finset.sum_le_sum hext_card
        refine le_trans ?_ hstep
        have hpow_rew : (β ^ (h * (#R + 1)) / (2 : ℝ) ^ (#R + 1)) * (m : ℝ) ^ (#R + 1) =
            (β ^ h / 2) * (m : ℝ) * ((β ^ (h * #R) / (2 : ℝ) ^ #R) * (m : ℝ) ^ #R) := by
          rw [mul_add, mul_one, pow_add, pow_succ, pow_succ]
          ring
        rw [hpow_rew]
        gcongr
      change ((β ^ (h * #Uins) / (2 : ℝ) ^ #Uins) * (m : ℝ) ^ #Uins) ≤ (#target : ℝ)
      rw [hcard_ins]
      exact hprod.trans (by exact_mod_cast hcard_sigma)
  -- Apply `hind` to `R = Finset.univ`, `A w = C (ψ w)`, `B = ∅`
  let Uall : Finset W := Finset.univ
  have hall := hind Uall (fun w ↦ C (ψ w)) ∅
    (fun _ _ ↦ Finset.Subset.refl _)
    (fun w _ ↦ by simp [Uall, h])
    (by simp [Uall])
  have hUall_card : #Uall = h := Finset.card_univ
  rw [hUall_card] at hall
  -- Transfer from `Uall → V` to `W → V`
  let S_hom : Finset (W → V) := Finset.univ.filter fun φ : W → V ↦
    Function.Injective φ ∧ ∀ u v : W, H.Adj u v → G.Adj (φ u) (φ v)
  have hS_ge :
      #(Finset.univ.filter fun φ : Uall → V ↦
        Function.Injective φ ∧
        (∀ w : Uall, φ w ∈ C (ψ w.1) ∧ φ w ∉ (∅ : Finset V)) ∧
        (∀ u v : Uall, H.Adj u.1 v.1 → G.Adj (φ u) (φ v))) ≤ #S_hom := by
    refine Finset.card_le_card_of_injOn (fun φ w ↦ φ ⟨w, Finset.mem_univ w⟩)
      (fun φ hφ ↦ ?_) (fun φ₁ _ φ₂ _ heq ↦ ?_)
    · obtain ⟨_, hinj, _, hadj⟩ := Finset.mem_filter.mp hφ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
      · exact congrArg Subtype.val (hinj huv)
      · exact hadj ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ huv
    · funext ⟨w, _⟩
      exact congrFun heq w
  have hcopy := card_injHom_le_copyCount_mul_pow H G S_hom fun φ hφ ↦ (Finset.mem_filter.mp hφ).2
  have hS_real : (β ^ (h * h) / (2 : ℝ) ^ h) * (m : ℝ) ^ h ≤
      (G.copyCount H : ℝ) * ((h : ℝ) ^ h) := by
    refine hall.trans ?_
    have hnat : #(Finset.univ.filter fun φ : Uall → V ↦
        Function.Injective φ ∧
        (∀ w : Uall, φ w ∈ C (ψ w.1) ∧ φ w ∉ (∅ : Finset V)) ∧
        (∀ u v : Uall, H.Adj u.1 v.1 → G.Adj (φ u) (φ v))) ≤
        G.copyCount H * h ^ h := hS_ge.trans hcopy
    exact_mod_cast hnat
  have hhh_pos : (0 : ℝ) < (h : ℝ) ^ h := by
    cases h with
    | zero => simp
    | succ h' => positivity
  have hdiv : ((β ^ (h * h) / (2 : ℝ) ^ h) * (m : ℝ) ^ h) / ((h : ℝ) ^ h) ≤
      (G.copyCount H : ℝ) := (div_le_iff₀ hhh_pos).mpr hS_real
  refine le_trans ?_ hdiv
  have heq : (β ^ (h * h) / ((2 : ℝ) ^ h * (h : ℝ) ^ h)) * (m : ℝ) ^ h =
      ((β ^ (h * h) / (2 : ℝ) ^ h) * (m : ℝ) ^ h) / ((h : ℝ) ^ h) := by
    ring
  exact heq.le

end RegularityCounting

end SimpleGraph
end PaperLib
