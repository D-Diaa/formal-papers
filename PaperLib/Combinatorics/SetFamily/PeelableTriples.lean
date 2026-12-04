module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Geometric-Progression Triples and Peelable Set Families

This module develops combinatorial elimination properties for finite set families whose members
avoid three-term geometric progressions under a strictly positive weight function:

1. **Geometric-progression triples**: defines `Finset.IsGeomProgTriple q T` for a `3`-element subset
   `T : Finset (Fin n)` forming a geometric progression in some order under `q : Fin n → ℝ`,
   establishes symmetry and transport along embeddings `Fin m ↪ Fin n`, and gives the monotone
   characterization `q y ^ 2 = q x * q z` when `0 < q x < q y < q z`.
2. **Peelable set families and triple selection**: defines the inductive peeling predicate
   `Finset.IsPeelable 𝓙` on `Finset (Finset α)`, proves that every tuple of `n ≥ 4` distinct
   positive reals admits a peelable family of `n - 2` non-geometric-progression triples
   (`Finset.triples_peelable_exists` and `Finset.triples_peelable_finset_exists`), and establishes
   the linear-vanishing elimination principle `Finset.eq_zero_of_sum_mul_eq_zero_of_isPeelable`
   over any semiring without zero divisors.

## Main declarations

- `Finset.IsGeomProgTriple`, `Finset.isGeomProgTriple_def`,
  `Finset.isGeomProgTriple_triple_iff`, `Finset.isGeomProgTriple_map_iff`,
  `Finset.isGeomProgTriple_iff_of_lt`, `Finset.not_isGeomProgTriple_iff_of_lt`,
  `Finset.exists_ordered_triple_of_card_three`: geometric-progression triple predicate and API.
- `Finset.IsPeelable`, `Finset.IsPeelable.two_le_card`,
  `Finset.not_isPeelable_empty`: inductive peeling predicate on finite set families.
- `Finset.triples_peelable_exists`, `Finset.triples_peelable_finset_exists`,
  `Finset.eq_zero_of_sum_mul_eq_zero_of_isPeelable`,
  `Finset.triples_peelable_pow_two_witness`: existence of `n - 2` peelable
  non-geometric-progression triples and linear elimination.
-/

public section

namespace Finset

/-! ### 1. Geometric-Progression Triples -/

section GeomProgTriple

/-- Predicate stating that a `3`-element subset `T` of `Fin n` forms a geometric progression in
some order under the weight map `q : Fin n → ℝ`. -/
@[expose] def IsGeomProgTriple {n : ℕ} (q : Fin n → ℝ) (T : Finset (Fin n)) : Prop :=
  T.card = 3 ∧ ∃ x y z : Fin n, T = {x, y, z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ q y ^ 2 = q x * q z

/-- Definitional characterization of `Finset.IsGeomProgTriple`. -/
theorem isGeomProgTriple_def {n : ℕ} (q : Fin n → ℝ) (T : Finset (Fin n)) :
    IsGeomProgTriple q T ↔
      T.card = 3 ∧ ∃ x y z : Fin n, T = {x, y, z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ q y ^ 2 = q x * q z :=
  Iff.rfl

/-- Explicit three-term characterization of `Finset.IsGeomProgTriple q {x, y, z}` for distinct
indices `x, y, z`. -/
theorem isGeomProgTriple_triple_iff {n : ℕ} (q : Fin n → ℝ) {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    IsGeomProgTriple q {x, y, z} ↔
      q x ^ 2 = q y * q z ∨ q y ^ 2 = q x * q z ∨ q z ^ 2 = q x * q y := by
  have hcard : ({x, y, z} : Finset (Fin n)).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  constructor
  · rintro ⟨_, a, b, c, heq, hab, hac, hbc, hgp⟩
    have ha : a ∈ ({x, y, z} : Finset (Fin n)) := heq ▸ by simp
    have hb : b ∈ ({x, y, z} : Finset (Fin n)) := heq ▸ by simp
    have hc : c ∈ ({x, y, z} : Finset (Fin n)) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases hb with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | exact absurd rfl hac
      | exact absurd rfl hbc
      | exact Or.inl hgp
      | exact Or.inl (hgp.trans (mul_comm _ _))
      | exact Or.inr (Or.inl hgp)
      | exact Or.inr (Or.inl (hgp.trans (mul_comm _ _)))
      | exact Or.inr (Or.inr hgp)
      | exact Or.inr (Or.inr (hgp.trans (mul_comm _ _)))
  · rintro (h | h | h)
    · exact ⟨hcard, y, x, z, by rw [Finset.insert_comm], hxy.symm, hyz, hxz, h⟩
    · exact ⟨hcard, x, y, z, rfl, hxy, hxz, hyz, h⟩
    · exact ⟨hcard, x, z, y, by rw [Finset.pair_comm], hxz, hxy, hyz.symm, h⟩

/-- Transfer of `Finset.IsGeomProgTriple` along an embedding `Fin m ↪ Fin n`. -/
@[simp, grind =]
theorem isGeomProgTriple_map_iff {m n : ℕ} (q : Fin n → ℝ) (f : Fin m ↪ Fin n)
    (T : Finset (Fin m)) :
    IsGeomProgTriple q (T.map f) ↔ IsGeomProgTriple (q ∘ f) T := by
  constructor
  · rintro ⟨hcard, x, y, z, heq, hxy, hxz, hyz, hgp⟩
    have hx : x ∈ T.map f := heq ▸ by simp
    have hy : y ∈ T.map f := heq ▸ by simp
    have hz : z ∈ T.map f := heq ▸ by simp
    rw [Finset.mem_map] at hx hy hz
    rcases hx with ⟨x', _, rfl⟩; rcases hy with ⟨y', _, rfl⟩; rcases hz with ⟨z', _, rfl⟩
    refine ⟨by simpa using hcard, x', y', z', ?_,
      fun h ↦ hxy (by rw [h]), fun h ↦ hxz (by rw [h]), fun h ↦ hyz (by rw [h]), hgp⟩
    apply Finset.map_injective f; simpa [Finset.map_insert, Finset.map_singleton] using heq
  · rintro ⟨hcard, x, y, z, heq, hxy, hxz, hyz, hgp⟩
    refine ⟨by simpa using hcard, f x, f y, f z, ?_,
      f.injective.ne hxy, f.injective.ne hxz, f.injective.ne hyz, hgp⟩
    rw [heq]; simp [Finset.map_insert, Finset.map_singleton]

/-- When `0 < q x < q y < q z`, `{x, y, z}` forms a geometric progression if and only if
`q y ^ 2 = q x * q z`. -/
theorem isGeomProgTriple_iff_of_lt {n : ℕ} {q : Fin n → ℝ} {x y z : Fin n}
    (hx₀ : 0 < q x) (hxy : q x < q y) (hyz : q y < q z) :
    IsGeomProgTriple q {x, y, z} ↔ q y ^ 2 = q x * q z := by
  have hne_xy : x ≠ y := fun h ↦ by rw [h] at hxy; exact lt_irrefl _ hxy
  have hne_xz : x ≠ z := fun h ↦ by rw [h] at hxy; exact lt_asymm hxy hyz
  have hne_yz : y ≠ z := fun h ↦ by rw [h] at hyz; exact lt_irrefl _ hyz
  rw [isGeomProgTriple_triple_iff q hne_xy hne_xz hne_yz]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl h)⟩
  rcases h with h | h | h
  · exfalso; nlinarith
  · exact h
  · exfalso; nlinarith

/-- When `0 < q x < q y < q z`, `{x, y, z}` fails to form a geometric progression if and only if
`q y ^ 2 ≠ q x * q z`. -/
theorem not_isGeomProgTriple_iff_of_lt {n : ℕ} {q : Fin n → ℝ} {x y z : Fin n}
    (hx₀ : 0 < q x) (hxy : q x < q y) (hyz : q y < q z) :
    ¬ IsGeomProgTriple q {x, y, z} ↔ q y ^ 2 ≠ q x * q z :=
  (isGeomProgTriple_iff_of_lt hx₀ hxy hyz).not

/-- Any `3`-element subset `T` of `Fin n` can be ordered as `{x, y, z}` with `q x < q y < q z`
whenever `q : Fin n → ℝ` is injective. -/
theorem exists_ordered_triple_of_card_three {n : ℕ} {q : Fin n → ℝ}
    (hq_inj : Function.Injective q) {T : Finset (Fin n)} (hT : T.card = 3) :
    ∃ x y z : Fin n, T = {x, y, z} ∧ q x < q y ∧ q y < q z := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT
  rcases lt_or_gt_of_ne (hq_inj.ne hab) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hq_inj.ne hac) with h2 | h2 <;>
    rcases lt_or_gt_of_ne (hq_inj.ne hbc) with h3 | h3
  · exact ⟨a, b, c, rfl, h1, h3⟩
  · exact ⟨a, c, b, by rw [Finset.pair_comm], h2, h3⟩
  · exfalso; linarith
  · exact ⟨c, a, b, by rw [Finset.pair_comm b c, Finset.insert_comm], h2, h1⟩
  · exact ⟨b, a, c, by rw [Finset.insert_comm], h1, h2⟩
  · exfalso; linarith
  · exact ⟨b, c, a, by rw [Finset.insert_comm, Finset.pair_comm a c], h3, h2⟩
  · exact ⟨c, b, a, by rw [Finset.insert_comm, Finset.pair_comm a c, Finset.insert_comm], h3, h1⟩

end GeomProgTriple

/-! ### 2. Peelable Set Families and Elimination -/

section Peelable

private def PeelableList {n : ℕ} (q : Fin n → ℝ) (J : List (Finset (Fin n))) : Prop :=
  J.length = n - 2 ∧ J.Nodup ∧ (∀ T ∈ J, T.card = 3 ∧ ¬ IsGeomProgTriple q T) ∧
  (∃ (hne : J ≠ []) (j : Fin n), j ∈ J.head hne ∧ ∀ T ∈ J, j ∈ T → T = J.head hne) ∧
  (∀ k < n - 3, ∀ (hk : k < J.length),
    ∃ j ∈ J[k], ∀ (m : ℕ) (hm : m < J.length), k < m → j ∉ J[m]) ∧
  (∀ (h₁ : n - 4 < J.length) (h₂ : n - 3 < J.length),
    (J[n - 4] ∪ J[n - 3]).card = 4 ∧
    (J[n - 4] \ J[n - 3]).Nonempty ∧ (J[n - 3] \ J[n - 4]).Nonempty)

private lemma triples_peelable_four_pair {q : Fin 4 → ℝ} (T₁ T₂ : Finset (Fin 4))
    (hcard₁ : T₁.card = 3) (hcard₂ : T₂.card = 3)
    (hngp₁ : ¬ IsGeomProgTriple q T₁) (hngp₂ : ¬ IsGeomProgTriple q T₂)
    (hne : T₁ ≠ T₂) (hunion : (T₁ ∪ T₂).card = 4)
    (ha : (T₁ \ T₂).Nonempty) (hb : (T₂ \ T₁).Nonempty) :
    PeelableList q [T₁, T₂] := by
  obtain ⟨a, ha_mem⟩ := ha
  rw [Finset.mem_sdiff] at ha_mem
  refine ⟨rfl, by simp [hne], fun T hT ↦ ?_,
    ⟨by simp, a, ha_mem.1, fun T hT hj ↦ ?_⟩,
    fun k hk _ ↦ ?_, fun _ _ ↦ ⟨hunion, ⟨a, Finset.mem_sdiff.mpr ha_mem⟩, hb⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl <;> [exact ⟨hcard₁, hngp₁⟩; exact ⟨hcard₂, hngp₂⟩]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl <;> [rfl; exact False.elim (ha_mem.2 hj)]
  · obtain rfl : k = 0 := by omega
    refine ⟨a, ha_mem.1, fun m hm _ ↦ ?_⟩
    obtain rfl : m = 1 := by simp only [List.length_cons, List.length_nil] at hm; omega
    exact ha_mem.2

private lemma triples_peelable_four (q : Fin 4 → ℝ) (hq_pos : ∀ i, 0 < q i)
    (hq_mono : StrictMono q) : ∃ J : List (Finset (Fin 4)), PeelableList q J := by
  have h01 : q 0 < q 1 := hq_mono (by decide)
  have h12 : q 1 < q 2 := hq_mono (by decide)
  have h23 : q 2 < q 3 := hq_mono (by decide)
  have h02 : q 0 < q 2 := h01.trans h12
  have h13 : q 1 < q 3 := h12.trans h23
  by_cases h012 : q 1 ^ 2 = q 0 * q 2
  · have h013 : ¬ IsGeomProgTriple q ({0, 1, 3} : Finset (Fin 4)) := by
      rw [not_isGeomProgTriple_iff_of_lt (hq_pos 0) h01 h13]
      intro heq; have := mul_left_cancel₀ (hq_pos 0).ne' (h012.symm.trans heq); linarith
    by_cases h023 : q 2 ^ 2 = q 0 * q 3
    · have h123 : ¬ IsGeomProgTriple q ({1, 2, 3} : Finset (Fin 4)) := by
        rw [not_isGeomProgTriple_iff_of_lt (hq_pos 1) h12 h23]
        intro heq; have := mul_right_cancel₀ (hq_pos 3).ne' (h023.symm.trans heq); linarith
      exact ⟨_, triples_peelable_four_pair {0, 1, 3} {1, 2, 3}
        (by decide) (by decide) h013 h123 (by decide) (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩⟩
    · exact ⟨_, triples_peelable_four_pair {0, 1, 3} {0, 2, 3} (by decide) (by decide) h013
        ((not_isGeomProgTriple_iff_of_lt (hq_pos 0) h02 h23).mpr h023)
        (by decide) (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩⟩
  · have h012' : ¬ IsGeomProgTriple q ({0, 1, 2} : Finset (Fin 4)) :=
      (not_isGeomProgTriple_iff_of_lt (hq_pos 0) h01 h12).mpr h012
    by_cases h123 : q 2 ^ 2 = q 1 * q 3
    · have h023 : ¬ IsGeomProgTriple q ({0, 2, 3} : Finset (Fin 4)) := by
        rw [not_isGeomProgTriple_iff_of_lt (hq_pos 0) h02 h23]
        intro heq; have := mul_right_cancel₀ (hq_pos 3).ne' (heq.symm.trans h123); linarith
      exact ⟨_, triples_peelable_four_pair {0, 1, 2} {0, 2, 3}
        (by decide) (by decide) h012' h023 (by decide) (by decide) ⟨1, by decide⟩ ⟨3, by decide⟩⟩
    · exact ⟨_, triples_peelable_four_pair {0, 1, 2} {1, 2, 3} (by decide) (by decide) h012'
        ((not_isGeomProgTriple_iff_of_lt (hq_pos 1) h12 h23).mpr h123)
        (by decide) (by decide) ⟨0, by decide⟩ ⟨3, by decide⟩⟩

private lemma peelableList_map_equiv {n : ℕ} (q : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    {J : List (Finset (Fin n))} (hJ : PeelableList (q ∘ σ) J) :
    PeelableList q (J.map (Finset.map σ.toEmbedding)) := by
  obtain ⟨hlen, hnodup, htriples, ⟨hne, j, hj_mem, hj_uniq⟩, hii, hiii⟩ := hJ
  refine ⟨by simp [hlen], hnodup.map (Finset.map_injective σ.toEmbedding), ?_, ?_, ?_, ?_⟩
  · intro T hT
    rw [List.mem_map] at hT
    rcases hT with ⟨T', hT', rfl⟩
    obtain ⟨hc, hngp⟩ := htriples T' hT'
    exact ⟨by simp [hc], (isGeomProgTriple_map_iff q σ.toEmbedding T').not.mpr hngp⟩
  · refine ⟨by simp [hne], σ j, ?_, fun T hT hj ↦ ?_⟩
    · rw [List.head_map (by simpa using hne)]
      exact Finset.mem_map.mpr ⟨j, hj_mem, rfl⟩
    · rw [List.mem_map] at hT; rcases hT with ⟨T', hT', rfl⟩
      rw [Finset.mem_map] at hj; rcases hj with ⟨x, hx, hxeq⟩
      obtain rfl := σ.injective hxeq
      rw [List.head_map (by simpa using hne), hj_uniq T' hT' hx]
  · intro k hk hkj
    obtain ⟨j', hj'_mem, hj'_not⟩ := hii k hk (by simpa using hkj)
    refine ⟨σ j', by simp [hj'_mem], fun m hm hkm ↦ ?_⟩
    simp only [List.getElem_map, Finset.mem_map]
    rintro ⟨x, hx, hxeq⟩
    obtain rfl := σ.injective hxeq
    exact hj'_not m (by simpa using hm) hkm hx
  · intro h₁ h₂
    obtain ⟨hcard', ⟨a', ha'⟩, ⟨b', hb'⟩⟩ := hiii (by simpa using h₁) (by simpa using h₂)
    rw [Finset.mem_sdiff] at ha' hb'
    simp only [List.getElem_map]
    refine ⟨by rw [← Finset.map_union, Finset.card_map, hcard'], ?_, ?_⟩
    · refine ⟨σ a', Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨a', ha'.1, rfl⟩, ?_⟩⟩
      rw [Finset.mem_map]; rintro ⟨x, hx, hxa⟩; exact ha'.2 (σ.injective hxa ▸ hx)
    · refine ⟨σ b', Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨b', hb'.1, rfl⟩, ?_⟩⟩
      rw [Finset.mem_map]; rintro ⟨x, hx, hxb⟩; exact hb'.2 (σ.injective hxb ▸ hx)

private lemma triples_peelable_strictMono {n : ℕ} (hn : 4 ≤ n) :
    ∀ (q : Fin n → ℝ), (∀ i, 0 < q i) → StrictMono q →
      ∃ J : List (Finset (Fin n)), PeelableList q J := by
  induction n, hn using Nat.le_induction with
  | base => exact triples_peelable_four
  | succ n hn ih =>
    intro q hq_pos hq_mono
    let q' : Fin n → ℝ := fun i ↦ q i.castSucc
    have hq'_mono : StrictMono q' := fun i j hij ↦ hq_mono (Fin.castSucc_lt_castSucc_iff.mpr hij)
    obtain ⟨J', hlen', hnodup', htriples', _, hii', hiii'⟩ :=
      ih q' (fun i ↦ hq_pos i.castSucc) hq'_mono
    let i₀ : Fin (n + 1) := ⟨0, by omega⟩
    let i₁ : Fin (n + 1) := ⟨1, by omega⟩
    let i₂ : Fin (n + 1) := ⟨2, by omega⟩
    let il : Fin (n + 1) := Fin.last n
    have hi01 : i₀ < i₁ := by simp [i₀, i₁, Fin.lt_def]
    have hi12 : i₁ < i₂ := by simp [i₁, i₂, Fin.lt_def]
    have hi2l : i₂ < il := by simp [i₂, il, Fin.lt_def]; omega
    have hi02 : i₀ < i₂ := hi01.trans hi12
    have hi1l : i₁ < il := hi12.trans hi2l
    have hi0l : i₀ < il := hi01.trans hi1l
    have hlast_not_mem : ∀ T' : Finset (Fin n), il ∉ T'.map Fin.castSuccEmb := by
      rintro T' hmem; rw [Finset.mem_map] at hmem
      rcases hmem with ⟨x, _, hx⟩; exact (Fin.castSucc_lt_last x).ne hx
    have hex_T0 : ∃ T₀ : Finset (Fin (n + 1)),
        il ∈ T₀ ∧ T₀.card = 3 ∧ ¬ IsGeomProgTriple q T₀ := by
      by_cases hgp : q i₁ ^ 2 = q i₀ * q il
      · refine ⟨{i₀, i₂, il}, by simp,
          Finset.card_eq_three.mpr ⟨i₀, i₂, il, hi02.ne, hi0l.ne, hi2l.ne, rfl⟩, ?_⟩
        rw [not_isGeomProgTriple_iff_of_lt (hq_pos i₀) (hq_mono hi02) (hq_mono hi2l)]
        intro heq; have hsq : q i₁ ^ 2 = q i₂ ^ 2 := hgp.trans heq.symm
        have hq12 : q i₁ < q i₂ := hq_mono hi12; nlinarith [hq_pos i₁]
      · exact ⟨{i₀, i₁, il}, by simp,
          Finset.card_eq_three.mpr ⟨i₀, i₁, il, hi01.ne, hi0l.ne, hi1l.ne, rfl⟩,
          (not_isGeomProgTriple_iff_of_lt (hq_pos i₀) (hq_mono hi01) (hq_mono hi1l)).mpr hgp⟩
    obtain ⟨T₀, hil_mem, hT₀_card, hT₀_ngp⟩ := hex_T0
    let J : List (Finset (Fin (n + 1))) := T₀ :: J'.map (Finset.map Fin.castSuccEmb)
    refine ⟨J, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [J, List.length_cons, List.length_map, hlen']; omega
    · rw [List.nodup_cons, List.mem_map]
      refine ⟨?_, hnodup'.map (Finset.map_injective Fin.castSuccEmb)⟩
      rintro ⟨T', _, rfl⟩; exact hlast_not_mem T' hil_mem
    · intro T hT; simp only [J, List.mem_cons, List.mem_map] at hT
      rcases hT with rfl | ⟨T', hT', rfl⟩
      · exact ⟨hT₀_card, hT₀_ngp⟩
      · obtain ⟨hc, hngp⟩ := htriples' T' hT'
        exact ⟨by simp [hc], (isGeomProgTriple_map_iff q Fin.castSuccEmb T').not.mpr hngp⟩
    · refine ⟨List.cons_ne_nil _ _, il, hil_mem, fun T hT hj ↦ ?_⟩
      simp only [J, List.mem_cons, List.mem_map] at hT
      rcases hT with rfl | ⟨T', _, rfl⟩
      · rfl
      · exact False.elim (hlast_not_mem T' hj)
    · intro k hk _
      cases k with
      | zero =>
        refine ⟨il, hil_mem, fun m hm _ ↦ ?_⟩
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        simp only [J, List.getElem_cons_succ, List.getElem_map]; exact hlast_not_mem _
      | succ k' =>
        obtain ⟨j', hj'_mem, hj'_not⟩ := hii' k' (by omega) (by omega)
        refine ⟨j'.castSucc, by simp [J, hj'_mem], fun m hm _ ↦ ?_⟩
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        simp only [J, List.getElem_cons_succ, List.getElem_map, Finset.mem_map]
        rintro ⟨x, hx, hxj⟩
        obtain rfl := Fin.castSucc_injective _ hxj
        exact hj'_not m' (by simp only [J, List.length_cons, List.length_map] at hm; omega)
          (by omega) hx
    · intro h₁ h₂
      have hidx1 : (n + 1) - 4 = (n - 4) + 1 := by omega
      have hidx2 : (n + 1) - 3 = (n - 3) + 1 := by omega
      obtain ⟨hcard', ⟨a', ha'⟩, ⟨b', hb'⟩⟩ := hiii' (by omega) (by omega)
      rw [Finset.mem_sdiff] at ha' hb'
      simp_rw [hidx1, hidx2]
      refine ⟨?_, ?_, ?_⟩
      · simp only [J, List.getElem_cons_succ, List.getElem_map]
        rw [← Finset.map_union, Finset.card_map, hcard']
      · refine ⟨a'.castSucc, Finset.mem_sdiff.mpr ⟨by simp [J, ha'.1], ?_⟩⟩
        simp only [J, List.getElem_cons_succ, List.getElem_map, Finset.mem_map]
        rintro ⟨x, hx, hxa⟩; exact ha'.2 (Fin.castSucc_injective _ hxa ▸ hx)
      · refine ⟨b'.castSucc, Finset.mem_sdiff.mpr ⟨by simp [J, hb'.1], ?_⟩⟩
        simp only [J, List.getElem_cons_succ, List.getElem_map, Finset.mem_map]
        rintro ⟨x, hx, hxb⟩; exact hb'.2 (Fin.castSucc_injective _ hxb ▸ hx)

/-- Combinatorial peeling lemma for `n ≥ 4` distinct positive reals `q : Fin n → ℝ`:
there exists an ordered list `J` of `n - 2` distinct `3`-element subsets of `Fin n`, none
forming a geometric progression, satisfying:
1. `J.head` contains an index appearing in precisely one element of `J`;
2. at every step `k < n - 3`, `J[k]` contains an index appearing in no later `J[m]` (`m > k`);
3. the final two triples `T₁ = J[n - 4]` and `T₂ = J[n - 3]` satisfy `#(T₁ ∪ T₂) = 4` with
   both `T₁ \ T₂` and `T₂ \ T₁` nonempty. -/
theorem triples_peelable_exists {n : ℕ} (hn : 4 ≤ n) (q : Fin n → ℝ)
    (hq_pos : ∀ i, 0 < q i) (hq_inj : Function.Injective q) :
    ∃ J : List (Finset (Fin n)),
      J.length = n - 2 ∧
      J.Nodup ∧
      (∀ T ∈ J, T.card = 3 ∧ ¬ IsGeomProgTriple q T) ∧
      (∃ (hne : J ≠ []) (j : Fin n), j ∈ J.head hne ∧ ∀ T ∈ J, j ∈ T → T = J.head hne) ∧
      (∀ k < n - 3, ∀ (hk : k < J.length),
        ∃ j ∈ J[k], ∀ (m : ℕ) (hm : m < J.length), k < m → j ∉ J[m]) ∧
      (∀ (h₁ : n - 4 < J.length) (h₂ : n - 3 < J.length),
        (J[n - 4] ∪ J[n - 3]).card = 4 ∧
        (J[n - 4] \ J[n - 3]).Nonempty ∧
        (J[n - 3] \ J[n - 4]).Nonempty) := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort q
  have hq'_mono : StrictMono (q ∘ σ) :=
    (Tuple.monotone_sort q).strictMono_of_injective (hq_inj.comp σ.injective)
  obtain ⟨J', hJ'⟩ := triples_peelable_strictMono hn (q ∘ σ) (fun i ↦ hq_pos (σ i)) hq'_mono
  exact ⟨J'.map (Finset.map σ.toEmbedding), peelableList_map_equiv q σ hJ'⟩

/-- Inductive peeling predicate on a `Finset (Finset α)`: either `𝓙 = {T₁, T₂}` is a pair of
distinct sets with `#(T₁ ∪ T₂) = 4` and nonempty `T₁ \ T₂` and `T₂ \ T₁`, or some `T ∈ 𝓙`
contains an element `j` lying in no other set of `𝓙` and `𝓙.erase T` is peelable. -/
inductive IsPeelable {α : Type*} [DecidableEq α] : Finset (Finset α) → Prop
  | pair {T₁ T₂ : Finset α} (hne : T₁ ≠ T₂) (hcard : (T₁ ∪ T₂).card = 4)
      (ha : (T₁ \ T₂).Nonempty) (hb : (T₂ \ T₁).Nonempty) :
      IsPeelable {T₁, T₂}
  | step {𝓙 : Finset (Finset α)} {T : Finset α} {j : α}
      (hT : T ∈ 𝓙) (hj : j ∈ T) (huniq : ∀ T' ∈ 𝓙, j ∈ T' → T' = T)
      (hrest : IsPeelable (𝓙.erase T)) :
      IsPeelable 𝓙

/-- Any peelable family of finite sets contains at least `2` sets. -/
theorem IsPeelable.two_le_card {α : Type*} [DecidableEq α] {𝓙 : Finset (Finset α)}
    (h : IsPeelable 𝓙) : 2 ≤ 𝓙.card := by
  induction h with
  | pair hne _ _ _ => exact (Finset.card_pair hne).ge
  | step hT _ _ _ ih => have := Finset.card_erase_add_one hT; omega

/-- The empty set family is not peelable. -/
theorem not_isPeelable_empty {α : Type*} [DecidableEq α] :
    ¬ IsPeelable (∅ : Finset (Finset α)) := fun h ↦ by
  have hc := h.two_le_card
  simp at hc

/-- `Finset` peeling formulation of `Finset.triples_peelable_exists`: for `n ≥ 4` and distinct
positive reals `q : Fin n → ℝ`, there exists a `Finset (Finset (Fin n))` of cardinality `n - 2`
whose elements are `3`-element subsets not forming a geometric progression and which satisfies
`Finset.IsPeelable`. -/
theorem triples_peelable_finset_exists {n : ℕ} (hn : 4 ≤ n) (q : Fin n → ℝ)
    (hq_pos : ∀ i, 0 < q i) (hq_inj : Function.Injective q) :
    ∃ 𝓙 : Finset (Finset (Fin n)),
      𝓙.card = n - 2 ∧
      (∀ T ∈ 𝓙, T.card = 3 ∧ ¬ IsGeomProgTriple q T) ∧
      IsPeelable 𝓙 := by
  obtain ⟨J, hlen, hnodup, htriples, _, hii, hiii⟩ :=
    triples_peelable_exists hn q hq_pos hq_inj
  refine ⟨J.toFinset, by rw [List.toFinset_card_of_nodup hnodup, hlen],
    fun T hT ↦ htriples T (List.mem_toFinset.mp hT), ?_⟩
  have hdrop_peel : ∀ k ≤ n - 4, IsPeelable (J.drop k).toFinset := by
    intro k hk
    induction hk_diff : (n - 4) - k generalizing k with
    | zero =>
      have hk_eq : k = n - 4 := by omega
      subst hk_eq
      obtain ⟨hcard, ha, hb⟩ := hiii (by omega) (by omega)
      have hdrop_eq : J.drop (n - 4) = [J[n - 4], J[n - 3]] := by
        have hd1 := List.drop_eq_getElem_cons (by omega : n - 4 < J.length)
        have hd2 := List.drop_eq_getElem_cons (by omega : n - 3 < J.length)
        rw [show n - 4 + 1 = n - 3 by omega] at hd1
        rw [show n - 3 + 1 = n - 2 by omega] at hd2
        rw [hd1, hd2, List.drop_of_length_le (by omega)]
      have hdrop_nodup : (J.drop (n - 4)).Nodup := hnodup.sublist (List.drop_sublist _ _)
      rw [hdrop_eq, List.nodup_cons, List.mem_singleton] at hdrop_nodup
      rw [show (J.drop (n - 4)).toFinset = {J[n - 4], J[n - 3]} from by rw [hdrop_eq]; ext T; simp]
      exact IsPeelable.pair hdrop_nodup.1 hcard ha hb
    | succ d ih =>
      have ih_next := ih (k + 1) (by omega) (by omega)
      obtain ⟨j, hj_mem, hj_not⟩ := hii k (by omega) (by omega)
      have hdrop_cons := List.drop_eq_getElem_cons (by omega : k < J.length)
      have hdrop_nodup : (J.drop k).Nodup := hnodup.sublist (List.drop_sublist _ _)
      rw [hdrop_cons, List.nodup_cons] at hdrop_nodup
      have herase : ((J.drop k).toFinset).erase J[k] = (J.drop (k + 1)).toFinset := by
        rw [hdrop_cons]; ext T; simp only [Finset.mem_erase, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro ⟨hne, rfl | hT⟩
          · exact False.elim (hne rfl)
          · exact hT
        · exact fun hT ↦ ⟨fun h ↦ hdrop_nodup.1 (h ▸ hT), Or.inr hT⟩
      refine IsPeelable.step ?_ hj_mem (fun T' hT' hj' ↦ ?_) (herase ▸ ih_next)
      · rw [List.mem_toFinset, hdrop_cons]; exact List.mem_cons_self
      · rw [List.mem_toFinset, hdrop_cons, List.mem_cons] at hT'
        rcases hT' with rfl | hT'_tail
        · rfl
        · rw [List.mem_iff_getElem] at hT'_tail; rcases hT'_tail with ⟨r, hr, hT'_eq⟩
          have hkr_len : k + 1 + r < J.length := by rw [List.length_drop] at hr; omega
          rw [List.getElem_drop] at hT'_eq
          exact False.elim (hj_not (k + 1 + r) hkr_len (by omega) (hT'_eq ▸ hj'))
  simpa using hdrop_peel 0 (Nat.zero_le _)

/-- Linear-vanishing elimination lemma for peelable families: if `𝓙` is peelable, `M T j ≠ 0`
if and only if `j ∈ T`, and `∑ T ∈ 𝓙, d T * M T j = 0` for all `j`, then `d T = 0` for all
`T ∈ 𝓙`. -/
theorem eq_zero_of_sum_mul_eq_zero_of_isPeelable {α R : Type*} [DecidableEq α]
    [Semiring R] [NoZeroDivisors R] {𝓙 : Finset (Finset α)} (hpeel : IsPeelable 𝓙)
    (d : Finset α → R) (M : Finset α → α → R)
    (hsupp : ∀ T ∈ 𝓙, ∀ j, j ∈ T → M T j ≠ 0)
    (hzero : ∀ T ∈ 𝓙, ∀ j, j ∉ T → M T j = 0)
    (hsum : ∀ j, ∑ T ∈ 𝓙, d T * M T j = 0) :
    ∀ T ∈ 𝓙, d T = 0 := by
  induction hpeel with
  | @pair T₁ T₂ hne _ ha hb =>
    intro T hT
    obtain ⟨a, ha_mem⟩ := ha; obtain ⟨b, hb_mem⟩ := hb
    rw [Finset.mem_sdiff] at ha_mem hb_mem
    have hd₁ : d T₁ = 0 := by
      have ha_sum := hsum a
      rw [Finset.sum_pair hne, hzero T₂ (by simp) a ha_mem.2, mul_zero, add_zero] at ha_sum
      exact (mul_eq_zero.mp ha_sum).resolve_right (hsupp T₁ (by simp) a ha_mem.1)
    have hd₂ : d T₂ = 0 := by
      have hb_sum := hsum b
      rw [Finset.sum_pair hne, hzero T₁ (by simp) b hb_mem.2, mul_zero, zero_add] at hb_sum
      exact (mul_eq_zero.mp hb_sum).resolve_right (hsupp T₂ (by simp) b hb_mem.1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl <;> assumption
  | @step 𝓙₀ T₀ j hT₀ hj₀ huniq _ ih =>
    have hj_sum := hsum j
    rw [← Finset.add_sum_erase 𝓙₀ (fun T ↦ d T * M T j) hT₀] at hj_sum
    have herase_zero : ∑ T ∈ 𝓙₀.erase T₀, d T * M T j = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [Finset.mem_erase] at hT
      rw [hzero T hT.2 j (fun hjT ↦ hT.1 (huniq T hT.2 hjT)), mul_zero]
    rw [herase_zero, add_zero] at hj_sum
    have hd₀ : d T₀ = 0 := (mul_eq_zero.mp hj_sum).resolve_right (hsupp T₀ hT₀ j hj₀)
    have ih_res := ih (fun T hT ↦ hsupp T (Finset.erase_subset _ _ hT))
      (fun T hT ↦ hzero T (Finset.erase_subset _ _ hT)) fun k ↦ by
        have hk_sum := hsum k
        rwa [← Finset.add_sum_erase 𝓙₀ (fun T ↦ d T * M T k) hT₀, hd₀, zero_mul, zero_add]
          at hk_sum
    intro T hT
    by_cases hTT₀ : T = T₀
    · exact hTT₀ ▸ hd₀
    · exact ih_res T (Finset.mem_erase.mpr ⟨hTT₀, hT⟩)

/-- Concrete positive witness for `Finset.triples_peelable_finset_exists` on the geometric
progression `i ↦ (2 : ℝ) ^ (i : ℕ)` (`n = 4`), where `{0, 1, 2}` and `{1, 2, 3}` are both
geometric-progression triples yet `Finset.triples_peelable_finset_exists` still produces two
peelable non-geometric-progression triples. -/
theorem triples_peelable_pow_two_witness :
    IsGeomProgTriple (fun i : Fin 4 ↦ (2 : ℝ) ^ (i : ℕ)) {0, 1, 2} ∧
    IsGeomProgTriple (fun i : Fin 4 ↦ (2 : ℝ) ^ (i : ℕ)) {1, 2, 3} ∧
    ∃ 𝓙 : Finset (Finset (Fin 4)),
      𝓙.card = 2 ∧
      (∀ T ∈ 𝓙, T.card = 3 ∧
        ¬ IsGeomProgTriple (fun i : Fin 4 ↦ (2 : ℝ) ^ (i : ℕ)) T) ∧
      IsPeelable 𝓙 := by
  let q : Fin 4 → ℝ := fun i ↦ (2 : ℝ) ^ (i : ℕ)
  have hgp012 : IsGeomProgTriple q {0, 1, 2} := by
    rw [isGeomProgTriple_iff_of_lt (by dsimp [q]; positivity)
      (by dsimp [q]; norm_num) (by dsimp [q]; norm_num)]
    dsimp [q]; norm_num
  have hgp123 : IsGeomProgTriple q {1, 2, 3} := by
    rw [isGeomProgTriple_iff_of_lt (by dsimp [q]; positivity)
      (by dsimp [q]; norm_num) (by dsimp [q]; norm_num)]
    dsimp [q]; norm_num
  have hq_inj : Function.Injective q := fun i j hij ↦ Fin.ext <|
    (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hij
  exact ⟨hgp012, hgp123,
    triples_peelable_finset_exists (by decide) q (fun _ ↦ by positivity) hq_inj⟩

end Peelable

end Finset
