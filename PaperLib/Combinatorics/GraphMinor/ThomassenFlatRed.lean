module

public import PaperLib.Combinatorics.GraphMinor.ThomassenFlatBase

/-!
# Structural Reductions for the Flatness Theorem (Chords and 2-Separations)

This module proves the first two inductive reductions of the planar flatness / 2-paths theorem:

* `SimpleGraph.exists_cross_or_sep2_of_chord` (Reduction 1): any chord on the outer cycle `C`
  (`m ≥ 4`) either yields `HasCross F C` or a `≤ 2`-separation splitting `C`.
* `SimpleGraph.exists_cross_or_flatDecomp_of_sep2` (Reduction 2): any `≤ 2`-separation splitting
  `C` reduces to two strictly smaller vertex subsets whose strict crosses lift back and whose
  `FlatDecomp`s glue along the shared edge via `Q4CMap.exists_glueAlongEdge`.
-/

@[expose] public section

open Equiv Equiv.Perm TauCeti

namespace SimpleGraph

variable {W : Type*}

/-! ### 1. Cyclic Helpers and Reduction 1 (Chords on `C`) -/

/-- Forward cyclic distance from `a` to `finRotate m a` is `1` when `2 ≤ m`. -/
lemma q4cDist_finRotate_self {m : ℕ} (hm : 2 ≤ m) (a : Fin m) :
    q4cDist a (finRotate m a) = 1 := by
  have h1 : finRotate m a = (finRotate m ^ 1) a := by simp
  rw [h1]
  exact q4cDist_pow_finRotate a 1 (by omega)

/-- Forward cyclic distance from `a` to `(finRotate m)⁻¹ a` is `m - 1` when `2 ≤ m`. -/
lemma q4cDist_inv_finRotate_self {m : ℕ} (hm : 2 ≤ m) (a : Fin m) :
    q4cDist a ((finRotate m)⁻¹ a) = m - 1 := by
  have hrot : finRotate m ((finRotate m)⁻¹ a) = a := (finRotate m).apply_symm_apply a
  have hba : q4cDist ((finRotate m)⁻¹ a) a = 1 := by
    have h1 := q4cDist_finRotate_self hm ((finRotate m)⁻¹ a)
    rwa [hrot] at h1
  have hne : a ≠ (finRotate m)⁻¹ a := by
    intro h
    rw [← h, q4cDist_self] at hba
    omega
  have hsum := q4cDist_add_symm hne
  omega

/-- Embedding `Fin m₁` into `Fin m` (`m₁ ≤ m`) via `k ↦ (finRotate m ^ k.1) a` preserves
`CyclicOrder4`. -/
lemma cyclicOrder4_embed_finRotate {m m₁ : ℕ} (hle : m₁ ≤ m) (a : Fin m)
    {x₁ x₂ x₃ x₄ : Fin m₁} (hord : CyclicOrder4 x₁ x₂ x₃ x₄) :
    CyclicOrder4 ((finRotate m ^ x₁.1) a) ((finRotate m ^ x₂.1) a)
      ((finRotate m ^ x₃.1) a) ((finRotate m ^ x₄.1) a) := by
  have hmono : ∀ {u v w z : Fin m₁}, u.1 < v.1 → v.1 < w.1 → w.1 < z.1 →
      CyclicOrder4 ((finRotate m ^ u.1) a) ((finRotate m ^ v.1) a)
        ((finRotate m ^ w.1) a) ((finRotate m ^ z.1) a) := by
    intro u v w z huv hvw hwz
    have hd : ∀ (p q : Fin m₁), p.1 ≤ q.1 →
        q4cDist ((finRotate m ^ p.1) a) ((finRotate m ^ q.1) a) = q.1 - p.1 := by
      intro p q hpq
      have hstep : (finRotate m ^ (q.1 - p.1)) ((finRotate m ^ p.1) a) =
          (finRotate m ^ q.1) a := by
        rw [← Perm.mul_apply, ← pow_add, show q.1 - p.1 + p.1 = q.1 by omega]
      conv_lhs => rw [← hstep]
      exact q4cDist_pow_finRotate _ _ (by omega)
    rw [cyclicOrder4_iff]
    rw [hd u v (le_of_lt huv), hd u w (le_of_lt (lt_trans huv hvw)),
      hd u z (le_of_lt (lt_trans (lt_trans huv hvw) hwz))]
    omega
  have hlt : ∀ {u v w z : Fin m₁}, CyclicOrder4 u v w z →
      u.1 ≤ v.1 → u.1 ≤ w.1 → u.1 ≤ z.1 → u.1 < v.1 ∧ v.1 < w.1 ∧ w.1 < z.1 := by
    intro u v w z h h1 h2 h3
    rw [cyclicOrder4_iff] at h
    rw [q4cDist_of_le h1, q4cDist_of_le h2, q4cDist_of_le h3] at h
    omega
  by_cases h1 : x₁.1 ≤ x₂.1 ∧ x₁.1 ≤ x₃.1 ∧ x₁.1 ≤ x₄.1
  · obtain ⟨a1, a2, a3⟩ := hlt hord h1.1 h1.2.1 h1.2.2
    exact hmono a1 a2 a3
  by_cases h2 : x₂.1 ≤ x₃.1 ∧ x₂.1 ≤ x₄.1 ∧ x₂.1 ≤ x₁.1
  · obtain ⟨a1, a2, a3⟩ := hlt hord.rotate h2.1 h2.2.1 h2.2.2
    exact (hmono a1 a2 a3).rotate.rotate.rotate
  by_cases h3 : x₃.1 ≤ x₄.1 ∧ x₃.1 ≤ x₁.1 ∧ x₃.1 ≤ x₂.1
  · obtain ⟨a1, a2, a3⟩ := hlt hord.rotate.rotate h3.1 h3.2.1 h3.2.2
    exact (hmono a1 a2 a3).rotate.rotate
  · have h4 : x₄.1 ≤ x₁.1 ∧ x₄.1 ≤ x₂.1 ∧ x₄.1 ≤ x₃.1 := by omega
    obtain ⟨a1, a2, a3⟩ := hlt hord.rotate.rotate.rotate h4.1 h4.2.1 h4.2.2
    exact (hmono a1 a2 a3).rotate

/-- In a `CyclicOrder4 a b c d`, the endpoints `a` and `c` are never adjacent along
`finRotate m`. -/
lemma CyclicOrder4.not_adj_ac {m : ℕ} {a b c d : Fin m} (h : CyclicOrder4 a b c d) :
    c ≠ _root_.finRotate m a ∧ a ≠ _root_.finRotate m c := by
  have hm4 : 4 ≤ m := h.four_le
  rcases h with ⟨h1, h2, h3⟩
  have hlt := q4cDist_lt a d
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · subst heq
    have := q4cDist_finRotate_self (by omega) a
    omega
  · have hca : q4cDist c a = 1 := by
      rw [heq]; exact q4cDist_finRotate_self (by omega) c
    have hsum := q4cDist_add_symm (q4cDist_pos_iff.mp (lt_trans h1 h2))
    omega

/-- **Reduction 1 (Chord on `C`)**: If `C a` and `C b` are non-consecutive vertices of `C`
(`m ≥ 4`) joined by an edge in `F`, then either `HasCross F C` or there is a `≤ 2`-separation
`(A, B)` of `F` splitting `C`. -/
theorem exists_cross_or_sep2_of_chord {F : SimpleGraph W} {m : ℕ} (hm : 4 ≤ m)
    {C : Fin m → W} (hC : Function.Injective C)
    {a b : Fin m} (hab : F.Adj (C a) (C b))
    (hnot1 : b ≠ finRotate m a) (hnot2 : a ≠ finRotate m b) :
    HasCross F C ∨
    (∃ A B : Set W, F.IsSeparation A B ∧ (A ∩ B).encard ≤ 2 ∧
      ((A \ B) ∩ Set.range C).Nonempty ∧ ((B \ A) ∩ Set.range C).Nonempty) := by
  classical
  have hab_ne : a ≠ b := fun h ↦ F.ne_of_adj hab (congrArg C h)
  have hdab_pos : 0 < q4cDist a b := q4cDist_pos_iff.mpr hab_ne
  have hdab_gt1 : 1 < q4cDist a b := by
    by_contra hle
    have h1 : q4cDist a b = 1 := by omega
    have hpow := pow_finRotate_q4cDist a b
    rw [h1, pow_one] at hpow
    exact hnot1 hpow.symm
  have hdab_lt : q4cDist a b < m - 1 := by
    by_contra hge
    have hlt := q4cDist_lt a b
    have hm1 : q4cDist a b = m - 1 := by omega
    have hsum := q4cDist_add_symm hab_ne
    have hba1 : q4cDist b a = 1 := by omega
    have hpow := pow_finRotate_q4cDist b a
    rw [hba1, pow_one] at hpow
    exact hnot2 hpow.symm
  let S : Set W := ({C a, C b} : Set W)ᶜ
  let G' : SimpleGraph S := F.induce S
  let I₁ : Set (Fin m) := {i | 0 < q4cDist a i ∧ q4cDist a i < q4cDist a b}
  let I₂ : Set (Fin m) := {i | q4cDist a b < q4cDist a i}
  have hI₁_mem : ∀ i ∈ I₁, C i ∈ S := by
    intro i hi hmem
    change 0 < q4cDist a i ∧ q4cDist a i < q4cDist a b at hi
    rcases hmem with h1 | h2
    · have := hC h1; subst this; rw [q4cDist_self] at hi; exact absurd hi.1 (by omega)
    · have := hC h2; subst this; exact absurd hi.2 (lt_irrefl _)
  have hI₂_mem : ∀ i ∈ I₂, C i ∈ S := by
    intro i hi hmem
    change q4cDist a b < q4cDist a i at hi
    rcases hmem with h1 | h2
    · have := hC h1; subst this; rw [q4cDist_self] at hi; omega
    · have := hC h2; subst this; exact absurd hi (lt_irrefl _)
  have hi₁0 : finRotate m a ∈ I₁ := by
    change 0 < q4cDist a (finRotate m a) ∧ q4cDist a (finRotate m a) < q4cDist a b
    rw [q4cDist_finRotate_self (by omega) a]
    omega
  have hi₂0 : (finRotate m)⁻¹ a ∈ I₂ := by
    change q4cDist a b < q4cDist a ((finRotate m)⁻¹ a)
    rw [q4cDist_inv_finRotate_self (by omega) a]
    omega
  by_cases hreach : ∃ (i₁ : Fin m) (hi₁ : i₁ ∈ I₁) (i₂ : Fin m) (hi₂ : i₂ ∈ I₂),
      G'.Reachable ⟨C i₁, hI₁_mem i₁ hi₁⟩ ⟨C i₂, hI₂_mem i₂ hi₂⟩
  · left
    obtain ⟨i₁, hi₁, i₂, hi₂, ⟨p⟩⟩ := hreach
    let ι : G' →g F := { toFun := Subtype.val, map_rel' := id }
    refine ⟨a, i₁, b, i₂, ⟨hi₁.1, hi₁.2, hi₂⟩, .cons hab .nil, p.map ι, ?_⟩
    rw [List.disjoint_left]
    intro w hw1 hw2
    rw [Walk.support_map] at hw2
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hw2
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw1
    exact u.2 hw1
  · right
    let R : Set W := {w | ∃ hw : w ∈ S, ∃ (i₁ : Fin m) (hi₁ : i₁ ∈ I₁),
      G'.Reachable ⟨C i₁, hI₁_mem i₁ hi₁⟩ ⟨w, hw⟩}
    let A : Set W := {C a, C b} ∪ R
    let B : Set W := {C a, C b} ∪ (S \ R)
    have hAB_univ : A ∪ B = Set.univ := by
      ext w
      simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_sdiff, S, Set.mem_compl_iff]
      by_cases h1 : w ∈ ({C a, C b} : Set W)
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : w ∈ R
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
    have hAB_inter : A ∩ B = {C a, C b} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, A, B]
      constructor
      · rintro ⟨h | h, h' | ⟨_, hnot⟩⟩
        · exact h
        · exact h
        · exact h'
        · exact (hnot h).elim
      · intro h; exact ⟨Or.inl h, Or.inl h⟩
    have hsep : F.IsSeparation A B := by
      refine ⟨hAB_univ, fun u hu v hv huv ↦ ?_⟩
      have huR : u ∈ R := by
        rcases hu.1 with h | h
        · exact (hu.2 (Or.inl h)).elim
        · exact h
      have hvS : v ∈ S := by
        rcases hv.1 with h | h
        · exact (hv.2 (Or.inl h)).elim
        · exact h.1
      have hvNotR : v ∉ R := fun hr ↦ hv.2 (Or.inr hr)
      obtain ⟨huS, i₁, hi₁, hru⟩ := huR
      have hrv : G'.Reachable ⟨C i₁, hI₁_mem i₁ hi₁⟩ ⟨v, hvS⟩ :=
        hru.trans (Adj.reachable huv)
      exact hvNotR ⟨hvS, i₁, hi₁, hrv⟩
    have hcard : (A ∩ B).encard ≤ 2 := by
      rw [hAB_inter]
      exact (Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num)
    have hA_ne : ((A \ B) ∩ Set.range C).Nonempty := by
      refine ⟨C (finRotate m a), ⟨?_, ?_⟩, ⟨finRotate m a, rfl⟩⟩
      · exact Or.inr ⟨hI₁_mem _ hi₁0, finRotate m a, hi₁0, Reachable.rfl⟩
      · rintro (h | ⟨_, hnot⟩)
        · exact hI₁_mem _ hi₁0 h
        · exact hnot ⟨hI₁_mem _ hi₁0, finRotate m a, hi₁0, Reachable.rfl⟩
    have hB_ne : ((B \ A) ∩ Set.range C).Nonempty := by
      have hnotR : C ((finRotate m)⁻¹ a) ∉ R := by
        rintro ⟨_, i₁, hi₁, hr⟩
        exact hreach ⟨i₁, hi₁, (finRotate m)⁻¹ a, hi₂0, hr⟩
      refine ⟨C ((finRotate m)⁻¹ a), ⟨?_, ?_⟩, ⟨(finRotate m)⁻¹ a, rfl⟩⟩
      · exact Or.inr ⟨hI₂_mem _ hi₂0, hnotR⟩
      · rintro (h | h)
        · exact hI₂_mem _ hi₂0 h
        · exact hnotR h
    exact ⟨A, B, hsep, hcard, hA_ne, hB_ne⟩

/-! ### 2. Reduction 2 (`≤ 2`-Separation Splitting `C`) -/

/-- Lift a cross on a sub-arc cycle `C₁` (with one virtual closing chord `{C₁ 0, C₁ (m₁ - 1)}`)
back to `HasCross F C`. -/
private theorem liftCross_of_arcGraph {F : SimpleGraph W} {m m₁ : ℕ}
    (hm₁ : 3 ≤ m₁) (hle : m₁ ≤ m) {C : Fin m → W} {a : Fin m}
    {S : Set W} {C₁ : Fin m₁ → S} (hC₁ : Function.Injective C₁)
    (hC₁_val : ∀ k : Fin m₁, (C₁ k).1 = C ((finRotate m ^ k.1) a))
    {G₁ : SimpleGraph S}
    (hG₁_adj : ∀ u v : S, G₁.Adj u v →
      F.Adj u.1 v.1 ∨
      (u = C₁ ⟨0, by omega⟩ ∧ v = C₁ ⟨m₁ - 1, by omega⟩) ∨
      (u = C₁ ⟨m₁ - 1, by omega⟩ ∧ v = C₁ ⟨0, by omega⟩))
    (hcross : HasCross G₁ C₁) : HasCross F C := by
  obtain ⟨x₁, x₂, x₃, x₄, hord, p₁, p₂, _, _, hdisj, hp₁_int, hp₂_int⟩ :=
    hcross.toStrict hC₁
  have hrot_last : finRotate m₁ ⟨m₁ - 1, by omega⟩ = ⟨0, by omega⟩ := by
    apply Fin.ext
    rw [Q4CMap.finRotate_val_eq]
    have : m₁ - 1 + 1 = m₁ := by omega
    rw [this, Nat.mod_self]
  have liftWalk : ∀ {x y : Fin m₁},
      y ≠ finRotate m₁ x → x ≠ finRotate m₁ y →
      ∀ (p : G₁.Walk (C₁ x) (C₁ y)),
        (∀ w ∈ p.support, w ∈ Set.range C₁ → w = C₁ x ∨ w = C₁ y) →
        ∃ q : F.Walk (C ((finRotate m ^ x.1) a)) (C ((finRotate m ^ y.1) a)),
          q.support = p.support.map Subtype.val := by
    intro x y hxy1 hxy2 p hp_int
    have hedge : ∀ {u v : S}, u ∈ p.support → v ∈ p.support → G₁.Adj u v → F.Adj u.1 v.1 := by
      intro u v hu hv huv
      rcases hG₁_adj u v huv with hreal | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hreal
      · exfalso
        have h1 := hp_int _ hu ⟨⟨0, by omega⟩, rfl⟩
        have h2 := hp_int _ hv ⟨⟨m₁ - 1, by omega⟩, rfl⟩
        have hne : (⟨0, by omega⟩ : Fin m₁) ≠ ⟨m₁ - 1, by omega⟩ := by
          intro h; have hval : (0 : ℕ) = m₁ - 1 := congrArg Fin.val h; omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hne (hC₁ (h1.trans h2.symm))
        · have hx0 := hC₁ h1; have hyl := hC₁ h2
          exact hxy2 (by rw [← hx0, ← hyl, hrot_last])
        · have hy0 := hC₁ h1; have hxl := hC₁ h2
          exact hxy1 (by rw [← hy0, ← hxl, hrot_last])
        · exact hne (hC₁ (h1.trans h2.symm))
      · exfalso
        have h1 := hp_int _ hu ⟨⟨m₁ - 1, by omega⟩, rfl⟩
        have h2 := hp_int _ hv ⟨⟨0, by omega⟩, rfl⟩
        have hne : (⟨m₁ - 1, by omega⟩ : Fin m₁) ≠ ⟨0, by omega⟩ := by
          intro h; have hval : m₁ - 1 = 0 := congrArg Fin.val h; omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hne (hC₁ (h1.trans h2.symm))
        · have hxl := hC₁ h1; have hy0 := hC₁ h2
          exact hxy1 (by rw [← hxl, ← hy0, hrot_last])
        · have hyl := hC₁ h1; have hx0 := hC₁ h2
          exact hxy2 (by rw [← hyl, ← hx0, hrot_last])
        · exact hne (hC₁ (h1.trans h2.symm))
    have hrec : ∀ {u v : S} (r : G₁.Walk u v),
        (∀ a' b', a' ∈ r.support → b' ∈ r.support → G₁.Adj a' b' → F.Adj a'.1 b'.1) →
        ∃ q : F.Walk u.1 v.1, q.support = r.support.map Subtype.val := by
      intro u v r hr
      induction r with
      | nil => exact ⟨.nil, rfl⟩
      | @cons u w v huw r' ih =>
        have hreal := hr u w (Walk.start_mem_support _)
          (List.mem_cons_of_mem _ r'.start_mem_support) huw
        obtain ⟨q', hq'⟩ := ih (fun a' b' ha' hb' hab' ↦
          hr a' b' (List.mem_cons_of_mem _ ha') (List.mem_cons_of_mem _ hb') hab')
        exact ⟨.cons hreal q', by simp [hq']⟩
    obtain ⟨q₀, hq₀⟩ := hrec p (fun _ _ ha hb hab ↦ hedge ha hb hab)
    refine ⟨q₀.copy (hC₁_val x) (hC₁_val y), ?_⟩
    rw [Walk.support_copy, hq₀]
  obtain ⟨h13a, h13b⟩ := hord.not_adj_ac
  obtain ⟨h24a, h24b⟩ := hord.rotate.not_adj_ac
  obtain ⟨q₁, hq₁⟩ := liftWalk h13a h13b p₁ hp₁_int
  obtain ⟨q₂, hq₂⟩ := liftWalk h24a h24b p₂ hp₂_int
  refine ⟨(finRotate m ^ x₁.1) a, (finRotate m ^ x₂.1) a,
    (finRotate m ^ x₃.1) a, (finRotate m ^ x₄.1) a,
    cyclicOrder4_embed_finRotate hle a hord, q₁, q₂, ?_⟩
  rw [hq₁, hq₂, List.disjoint_left]
  intro w hw1 hw2
  obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp hw1
  obtain ⟨u₂, hu₂, heq⟩ := List.mem_map.mp hw2
  exact hdisj hu₁ (Subtype.ext heq ▸ hu₂)

/-- **Reduction 2 (`≤ 2`-Separation Splitting `C`)**: If `(A, B)` is a `≤ 2`-separation of `F`
with cycle vertices in both `A \ B` and `B \ A`, then applying the inductive hypothesis to the
two strictly smaller sides yields either `HasCross F C` or `Nonempty (FlatDecomp F C)`. -/
theorem exists_cross_or_flatDecomp_of_sep2 {F : SimpleGraph W} {m : ℕ} (hm : 3 ≤ m)
    {C : Fin m → W} (hC : Function.Injective C)
    (hCadj : ∀ i : Fin m, F.Adj (C i) (C (finRotate m i)))
    {A B : Set W} (hsep : F.IsSeparation A B) (hcard : (A ∩ B).encard ≤ 2)
    (hA : ((A \ B) ∩ Set.range C).Nonempty) (hB : ((B \ A) ∩ Set.range C).Nonempty)
    (ih : ∀ (S : Set W), (∃ z, z ∉ S) → ∀ (G' : SimpleGraph S) {k : ℕ}, 3 ≤ k →
      ∀ (C' : Fin k → S), Function.Injective C' →
      (∀ i, G'.Adj (C' i) (C' (finRotate k i))) →
      HasCross G' C' ∨ Nonempty (FlatDecomp G' C')) :
    HasCross F C ∨ Nonempty (FlatDecomp F C) := by
  classical
  obtain ⟨_, hiA_diff, iA, rfl⟩ := hA
  obtain ⟨_, hiB_diff, iB, rfl⟩ := hB
  have hiAB_ne : iA ≠ iB := fun h ↦ hiA_diff.2 (h ▸ hiB_diff.1)
  -- Walk forward from `iA` to `iB` to find the first boundary hit `b ∈ A ∩ B`.
  have hex₁ : ∃ t : ℕ, t ≤ q4cDist iA iB ∧ C ((finRotate m ^ t) iA) ∈ B :=
    ⟨q4cDist iA iB, le_rfl, by rw [pow_finRotate_q4cDist]; exact hiB_diff.1⟩
  let t₁ := Nat.find hex₁
  have ht₁_le : t₁ ≤ q4cDist iA iB := (Nat.find_spec hex₁).1
  have ht₁_B : C ((finRotate m ^ t₁) iA) ∈ B := (Nat.find_spec hex₁).2
  have ht₁_pos : 0 < t₁ := by
    by_contra h0
    have ht0 : t₁ = 0 := by omega
    rw [ht0, pow_zero, Perm.one_apply] at ht₁_B
    exact hiA_diff.2 ht₁_B
  have ht₁_prev_notB : C ((finRotate m ^ (t₁ - 1)) iA) ∉ B := fun hB' ↦
    Nat.find_min hex₁ (show t₁ - 1 < t₁ by omega) ⟨by omega, hB'⟩
  have ht₁_prev_A : C ((finRotate m ^ (t₁ - 1)) iA) ∈ A :=
    ((show _ ∈ A ∪ B from hsep.1.symm ▸ Set.mem_univ _)).elim id fun h ↦ (ht₁_prev_notB h).elim
  have ht₁_step : finRotate m ((finRotate m ^ (t₁ - 1)) iA) = (finRotate m ^ t₁) iA := by
    rw [← Perm.mul_apply, ← pow_succ', show t₁ - 1 + 1 = t₁ by omega]
  let b : Fin m := (finRotate m ^ t₁) iA
  have hb_AB : C b ∈ A ∩ B := by
    refine ⟨?_, ht₁_B⟩
    by_contra hnotA
    have hadj := hCadj ((finRotate m ^ (t₁ - 1)) iA)
    rw [ht₁_step] at hadj
    exact hsep.2 ⟨ht₁_prev_A, ht₁_prev_notB⟩ ⟨ht₁_B, hnotA⟩ hadj
  have ht₁_lt : t₁ < q4cDist iA iB := by
    rcases lt_or_eq_of_le ht₁_le with h | h
    · exact h
    · exfalso; apply hiB_diff.2
      have : b = iB := by dsimp only [b]; rw [h, pow_finRotate_q4cDist]
      exact this ▸ hb_AB.1
  -- Walk forward from `iB` to `iA` to find the first boundary hit `a ∈ A ∩ B`.
  have hex₂ : ∃ t : ℕ, t ≤ q4cDist iB iA ∧ C ((finRotate m ^ t) iB) ∈ A :=
    ⟨q4cDist iB iA, le_rfl, by rw [pow_finRotate_q4cDist]; exact hiA_diff.1⟩
  let t₂ := Nat.find hex₂
  have ht₂_le : t₂ ≤ q4cDist iB iA := (Nat.find_spec hex₂).1
  have ht₂_A : C ((finRotate m ^ t₂) iB) ∈ A := (Nat.find_spec hex₂).2
  have ht₂_pos : 0 < t₂ := by
    by_contra h0
    have ht0 : t₂ = 0 := by omega
    rw [ht0, pow_zero, Perm.one_apply] at ht₂_A
    exact hiB_diff.2 ht₂_A
  have ht₂_prev_notA : C ((finRotate m ^ (t₂ - 1)) iB) ∉ A := fun hA' ↦
    Nat.find_min hex₂ (show t₂ - 1 < t₂ by omega) ⟨by omega, hA'⟩
  have ht₂_prev_B : C ((finRotate m ^ (t₂ - 1)) iB) ∈ B :=
    ((show _ ∈ A ∪ B from hsep.1.symm ▸ Set.mem_univ _)).elim (fun h ↦ (ht₂_prev_notA h).elim) id
  have ht₂_step : finRotate m ((finRotate m ^ (t₂ - 1)) iB) = (finRotate m ^ t₂) iB := by
    rw [← Perm.mul_apply, ← pow_succ', show t₂ - 1 + 1 = t₂ by omega]
  let a : Fin m := (finRotate m ^ t₂) iB
  have ha_AB : C a ∈ A ∩ B := by
    refine ⟨ht₂_A, ?_⟩
    by_contra hnotB
    have hadj := hCadj ((finRotate m ^ (t₂ - 1)) iB)
    rw [ht₂_step] at hadj
    exact hsep.2 ⟨ht₂_A, hnotB⟩ ⟨ht₂_prev_B, ht₂_prev_notA⟩ hadj.symm
  have ht₂_lt : t₂ < q4cDist iB iA := by
    rcases lt_or_eq_of_le ht₂_le with h | h
    · exact h
    · exfalso; apply hiA_diff.2
      have : a = iA := by dsimp only [a]; rw [h, pow_finRotate_q4cDist]
      exact this ▸ ha_AB.2
  -- Show `CyclicOrder4 iA b iB a`, hence `a ≠ b` and `A ∩ B = {C a, C b}`.
  have hsum_AB : q4cDist iA iB + q4cDist iB iA = m := q4cDist_add_symm hiAB_ne
  have hd_iA_b : q4cDist iA b = t₁ := q4cDist_pow_finRotate iA t₁ (by omega)
  have hd_iA_a : q4cDist iA a = q4cDist iA iB + t₂ := by
    have hstep : (finRotate m ^ (q4cDist iA iB + t₂)) iA = a := by
      rw [add_comm, pow_add, Perm.mul_apply, pow_finRotate_q4cDist]
    conv_lhs => rw [← hstep]
    exact q4cDist_pow_finRotate iA (q4cDist iA iB + t₂) (by omega)
  have hord4 : CyclicOrder4 iA b iB a := ⟨by omega, by omega, by omega⟩
  have hord_a : CyclicOrder4 a iA b iB := hord4.rotate.rotate.rotate
  have hab_ne : a ≠ b := hord_a.ne_ac
  have hAB_eq : A ∩ B = {C a, C b} := by
    ext z
    constructor
    · intro hz
      by_contra hnot
      have hne_a : z ≠ C a := fun h ↦ hnot (Or.inl h)
      have hne_b : z ≠ C b := fun h ↦ hnot (Or.inr h)
      have hsub : ({z, C a, C b} : Set W) ⊆ A ∩ B := by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact hz
        · exact ha_AB
        · exact hb_AB
      have hne_ab : C a ≠ C b := fun h ↦ hab_ne (hC h)
      have h3 : ({z, C a, C b} : Set W).encard = 3 := by
        rw [Set.encard_insert_of_notMem (by simp [hne_a, hne_b]),
          Set.encard_insert_of_notMem (by simp [hne_ab]),
          Set.encard_singleton]
        norm_num
      have hle3 := Set.encard_le_encard hsub
      rw [h3] at hle3
      have h32 : (3 : ENat) ≤ 2 := hle3.trans hcard
      norm_num at h32
    · rintro (rfl | rfl)
      · exact ha_AB
      · exact hb_AB
  -- Determine exact arc lengths and prove open arcs lie in `A \ B` and `B \ A`.
  let d₁ : ℕ := q4cDist a b
  let d₂ : ℕ := q4cDist b a
  have hd12 : d₁ + d₂ = m := q4cDist_add_symm hab_ne
  have hd1_ge2 : 2 ≤ d₁ := by rcases hord_a with ⟨h1, h2, _⟩; omega
  have hd2_ge2 : 2 ≤ d₂ := by
    rcases hord_a with ⟨_, _, h3⟩
    have := q4cDist_lt a iB
    omega
  have harc_mem : ∀ (u : Fin m) (D : ℕ), D < m →
      (∀ k : ℕ, 0 < k → k < D → C ((finRotate m ^ k) u) ∉ A ∩ B) →
      ∀ (k₀ : ℕ), 0 < k₀ → k₀ < D →
      (C ((finRotate m ^ k₀) u) ∈ A \ B →
        ∀ k, 0 < k → k < D → C ((finRotate m ^ k) u) ∈ A \ B) ∧
      (C ((finRotate m ^ k₀) u) ∈ B \ A →
        ∀ k, 0 < k → k < D → C ((finRotate m ^ k) u) ∈ B \ A) := by
    intro u D _ hno k₀ hk₀_pos hk₀_lt
    have hstep_same : ∀ k, 0 < k → k + 1 < D →
        (C ((finRotate m ^ k) u) ∈ A \ B ↔ C ((finRotate m ^ (k + 1)) u) ∈ A \ B) := by
      intro k hk hkn
      have hadj : F.Adj (C ((finRotate m ^ k) u)) (C ((finRotate m ^ (k + 1)) u)) := by
        have hrot : finRotate m ((finRotate m ^ k) u) = (finRotate m ^ (k + 1)) u := by
          rw [← Perm.mul_apply, ← pow_succ']
        rw [← hrot]; exact hCadj _
      have h1not := hno k hk (by omega)
      have h2not := hno (k + 1) (by omega) hkn
      constructor
      · intro h1
        have h2u : C ((finRotate m ^ (k + 1)) u) ∈ A ∪ B := hsep.1.symm ▸ Set.mem_univ _
        rcases h2u with h2A | h2B
        · exact ⟨h2A, fun h2B ↦ h2not ⟨h2A, h2B⟩⟩
        · exfalso
          exact hsep.2 h1 ⟨h2B, fun h2A ↦ h2not ⟨h2A, h2B⟩⟩ hadj
      · intro h2
        have h1u : C ((finRotate m ^ k) u) ∈ A ∪ B := hsep.1.symm ▸ Set.mem_univ _
        rcases h1u with h1A | h1B
        · exact ⟨h1A, fun h1B ↦ h1not ⟨h1A, h1B⟩⟩
        · exfalso
          exact hsep.2 h2 ⟨h1B, fun h1A ↦ h1not ⟨h1A, h1B⟩⟩ hadj.symm
    have hconst : ∀ k, 0 < k → k < D →
        (C ((finRotate m ^ 1) u) ∈ A \ B ↔ C ((finRotate m ^ k) u) ∈ A \ B) := by
      intro k hk hkd
      induction k with
      | zero => omega
      | succ k' ihk =>
        by_cases hk0 : k' = 0
        · subst hk0; rfl
        · exact (ihk (by omega) (by omega)).trans (hstep_same k' (by omega) hkd)
    refine ⟨fun h0 k hk hkd ↦ (hconst k hk hkd).mp ((hconst k₀ hk₀_pos hk₀_lt).mpr h0),
      fun h0 k hk hkd ↦ ?_⟩
    have h0_not : C ((finRotate m ^ k₀) u) ∉ A \ B := fun h ↦ h0.2 h.1
    have hk_not : C ((finRotate m ^ k) u) ∉ A \ B :=
      fun h ↦ h0_not ((hconst k₀ hk₀_pos hk₀_lt).mp ((hconst k hk hkd).mpr h))
    have hku : C ((finRotate m ^ k) u) ∈ A ∪ B := hsep.1.symm ▸ Set.mem_univ _
    rcases hku with hkA | hkB
    · exfalso; exact hk_not ⟨hkA, fun hkB ↦ hno k hk hkd ⟨hkA, hkB⟩⟩
    · exact ⟨hkB, fun hkA ↦ hno k hk hkd ⟨hkA, hkB⟩⟩
  have harc1_diff : ∀ k : ℕ, 0 < k → k < d₁ → C ((finRotate m ^ k) a) ∈ A \ B := by
    have hno : ∀ k : ℕ, 0 < k → k < d₁ → C ((finRotate m ^ k) a) ∉ A ∩ B := by
      intro k hk hkd hmem
      rw [hAB_eq] at hmem
      have hd := q4cDist_pow_finRotate a k (by omega)
      rcases hmem with h1 | h2
      · have heq := hC h1; rw [heq, q4cDist_self] at hd; omega
      · have heq := hC h2; rw [heq] at hd; omega
    have hiA_eq : (finRotate m ^ q4cDist a iA) a = iA := pow_finRotate_q4cDist a iA
    exact (harc_mem a d₁ (by omega) hno (q4cDist a iA) hord_a.1 hord_a.2.1).1
      (by rwa [hiA_eq])
  have harc2_diff : ∀ k : ℕ, 0 < k → k < d₂ → C ((finRotate m ^ k) b) ∈ B \ A := by
    have hno : ∀ k : ℕ, 0 < k → k < d₂ → C ((finRotate m ^ k) b) ∉ A ∩ B := by
      intro k hk hkd hmem
      rw [hAB_eq] at hmem
      have hd := q4cDist_pow_finRotate b k (by omega)
      rcases hmem with h1 | h2
      · have heq := hC h1; rw [heq] at hd; omega
      · have heq := hC h2; rw [heq, q4cDist_self] at hd; omega
    have hord_b : CyclicOrder4 b iB a iA := hord_a.rotate.rotate
    have hiB_eq : (finRotate m ^ q4cDist b iB) b = iB := pow_finRotate_q4cDist b iB
    exact (harc_mem b d₂ (by omega) hno (q4cDist b iB) hord_b.1 hord_b.2.1).2
      (by rwa [hiB_eq])
  -- Build the two subproblems `(A, F₁, C₁)` and `(B, F₂, C₂)`.
  let m₁ : ℕ := d₁ + 1
  let m₂ : ℕ := d₂ + 1
  have hm₁ : 3 ≤ m₁ := by omega
  have hm₂ : 3 ≤ m₂ := by omega
  have hC₁_mem : ∀ k : Fin m₁, C ((finRotate m ^ k.1) a) ∈ A := fun k ↦ by
    by_cases h0 : k.1 = 0
    · rw [h0, pow_zero, Perm.one_apply]; exact ha_AB.1
    · by_cases hl : k.1 = d₁
      · rw [hl, pow_finRotate_q4cDist]; exact hb_AB.1
      · exact (harc1_diff k.1 (by omega) (by omega)).1
  have hC₂_mem : ∀ k : Fin m₂, C ((finRotate m ^ k.1) b) ∈ B := fun k ↦ by
    by_cases h0 : k.1 = 0
    · rw [h0, pow_zero, Perm.one_apply]; exact hb_AB.2
    · by_cases hl : k.1 = d₂
      · rw [hl, pow_finRotate_q4cDist]; exact ha_AB.2
      · exact (harc2_diff k.1 (by omega) (by omega)).1
  let C₁ : Fin m₁ → A := fun k ↦ ⟨C ((finRotate m ^ k.1) a), hC₁_mem k⟩
  let C₂ : Fin m₂ → B := fun k ↦ ⟨C ((finRotate m ^ k.1) b), hC₂_mem k⟩
  have hC₁_inj : Function.Injective C₁ := fun i j h ↦ by
    have hij := hC (congrArg Subtype.val h)
    have h1 := q4cDist_pow_finRotate a i.1 (by omega)
    have h2 := q4cDist_pow_finRotate a j.1 (by omega)
    rw [hij] at h1
    exact Fin.ext (h1.symm.trans h2)
  have hC₂_inj : Function.Injective C₂ := fun i j h ↦ by
    have hij := hC (congrArg Subtype.val h)
    have h1 := q4cDist_pow_finRotate b i.1 (by omega)
    have h2 := q4cDist_pow_finRotate b j.1 (by omega)
    rw [hij] at h1
    exact Fin.ext (h1.symm.trans h2)
  let c1_0 : A := C₁ ⟨0, by omega⟩
  let c1_last : A := C₁ ⟨m₁ - 1, by omega⟩
  let c2_0 : B := C₂ ⟨0, by omega⟩
  let c2_last : B := C₂ ⟨m₂ - 1, by omega⟩
  have hc1_0_val : c1_0.1 = C a := by simp [c1_0, C₁]
  have hc1_last_val : c1_last.1 = C b := by
    change C ((finRotate m ^ (m₁ - 1)) a) = C b
    rw [show m₁ - 1 = d₁ by omega, pow_finRotate_q4cDist]
  have hc2_0_val : c2_0.1 = C b := by simp [c2_0, C₂]
  have hc2_last_val : c2_last.1 = C a := by
    change C ((finRotate m ^ (m₂ - 1)) b) = C a
    rw [show m₂ - 1 = d₂ by omega, pow_finRotate_q4cDist]
  have hc1_ne : c1_0 ≠ c1_last := fun h ↦ hab_ne (hC (by rw [← hc1_0_val, ← hc1_last_val, h]))
  have hc2_ne : c2_0 ≠ c2_last := fun h ↦ hab_ne (hC (by rw [← hc2_last_val, ← hc2_0_val, h]))
  let F₁ : SimpleGraph A :=
    { Adj := fun u v ↦ F.Adj u.1 v.1 ∨ (u = c1_0 ∧ v = c1_last) ∨ (u = c1_last ∧ v = c1_0)
      symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm)
        (fun h ↦ Or.inr (h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)))⟩
      loopless := ⟨fun u h ↦ h.elim (fun h ↦ F.loopless.irrefl u.1 h)
        (fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ hc1_ne (h1.symm.trans h2))
          (fun ⟨h1, h2⟩ ↦ hc1_ne (h2.symm.trans h1)))⟩ }
  let F₂ : SimpleGraph B :=
    { Adj := fun u v ↦ F.Adj u.1 v.1 ∨ (u = c2_0 ∧ v = c2_last) ∨ (u = c2_last ∧ v = c2_0)
      symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm)
        (fun h ↦ Or.inr (h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)))⟩
      loopless := ⟨fun u h ↦ h.elim (fun h ↦ F.loopless.irrefl u.1 h)
        (fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ hc2_ne (h1.symm.trans h2))
          (fun ⟨h1, h2⟩ ↦ hc2_ne (h2.symm.trans h1)))⟩ }
  have hF₁_adj : ∀ k : Fin m₁, F₁.Adj (C₁ k) (C₁ (finRotate m₁ k)) := fun k ↦ by
    by_cases hlt : k.1 + 1 < m₁
    · left
      have hval : (finRotate m₁ k).1 = k.1 + 1 := by
        rw [Q4CMap.finRotate_val_eq, Nat.mod_eq_of_lt hlt]
      change F.Adj (C ((finRotate m ^ k.1) a)) (C ((finRotate m ^ (finRotate m₁ k).1) a))
      rw [hval, pow_succ', Perm.mul_apply]
      exact hCadj _
    · right; right
      have hk_val : k.1 = m₁ - 1 := by omega
      have hk : k = ⟨m₁ - 1, by omega⟩ := Fin.ext hk_val
      have hrot : finRotate m₁ k = ⟨0, by omega⟩ := by
        apply Fin.ext
        rw [Q4CMap.finRotate_val_eq, hk_val, show m₁ - 1 + 1 = m₁ by omega, Nat.mod_self]
      exact ⟨by rw [hk], by rw [hrot]⟩
  have hF₂_adj : ∀ k : Fin m₂, F₂.Adj (C₂ k) (C₂ (finRotate m₂ k)) := fun k ↦ by
    by_cases hlt : k.1 + 1 < m₂
    · left
      have hval : (finRotate m₂ k).1 = k.1 + 1 := by
        rw [Q4CMap.finRotate_val_eq, Nat.mod_eq_of_lt hlt]
      change F.Adj (C ((finRotate m ^ k.1) b)) (C ((finRotate m ^ (finRotate m₂ k).1) b))
      rw [hval, pow_succ', Perm.mul_apply]
      exact hCadj _
    · right; right
      have hk_val : k.1 = m₂ - 1 := by omega
      have hk : k = ⟨m₂ - 1, by omega⟩ := Fin.ext hk_val
      have hrot : finRotate m₂ k = ⟨0, by omega⟩ := by
        apply Fin.ext
        rw [Q4CMap.finRotate_val_eq, hk_val, show m₂ - 1 + 1 = m₂ by omega, Nat.mod_self]
      exact ⟨by rw [hk], by rw [hrot]⟩
  -- Recurse on both strictly smaller sides `A` and `B`.
  rcases ih A ⟨C iB, hiB_diff.2⟩ F₁ hm₁ C₁ hC₁_inj hF₁_adj with hc₁ | hfd₁
  · exact Or.inl (liftCross_of_arcGraph hm₁ (by omega) hC₁_inj (fun _ ↦ rfl) (fun _ _ h ↦ h) hc₁)
  rcases ih B ⟨C iA, hiA_diff.2⟩ F₂ hm₂ C₂ hC₂_inj hF₂_adj with hc₂ | hfd₂
  · exact Or.inl (liftCross_of_arcGraph hm₂ (by omega) hC₂_inj (fun _ ↦ rfl) (fun _ _ h ↦ h) hc₂)
  obtain ⟨fd₁⟩ := hfd₁
  obtain ⟨fd₂⟩ := hfd₂
  -- Glue `fd₁` and `fd₂` along their shared edge `{C a, C b}`.
  right
  let U : Set W := (Subtype.val '' fd₁.U) ∪ (Subtype.val '' fd₂.U)
  let f₁ : fd₁.U ↪ U :=
    ⟨fun u ↦ ⟨u.1.1, Or.inl ⟨u.1, u.2, rfl⟩⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : U → W) h))⟩
  let f₂ : fd₂.U ↪ U :=
    ⟨fun u ↦ ⟨u.1.1, Or.inr ⟨u.1, u.2, rfl⟩⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : U → W) h))⟩
  have hcov_U : ∀ w : U, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂ := by
    rintro ⟨w, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩⟩
    · exact Or.inl ⟨⟨u, hu⟩, rfl⟩
    · exact Or.inr ⟨⟨u, hu⟩, rfl⟩
  have hmatch0 : f₁ ⟨C₁ ⟨m₁ - 1, by omega⟩, fd₁.hCU _⟩ = f₂ ⟨C₂ ⟨0, by omega⟩, fd₂.hCU _⟩ :=
    Subtype.ext (hc1_last_val.trans hc2_0_val.symm)
  have hmatch1 : f₁ ⟨C₁ ⟨0, by omega⟩, fd₁.hCU _⟩ = f₂ ⟨C₂ ⟨m₂ - 1, by omega⟩, fd₂.hCU _⟩ :=
    Subtype.ext (hc1_0_val.trans hc2_last_val.symm)
  have hagree : ∀ (u₁ : fd₁.U) (u₂ : fd₂.U), f₁ u₁ = f₂ u₂ →
      (u₁ = ⟨C₁ ⟨m₁ - 1, by omega⟩, fd₁.hCU _⟩ ∧ u₂ = ⟨C₂ ⟨0, by omega⟩, fd₂.hCU _⟩) ∨
      (u₁ = ⟨C₁ ⟨0, by omega⟩, fd₁.hCU _⟩ ∧ u₂ = ⟨C₂ ⟨m₂ - 1, by omega⟩, fd₂.hCU _⟩) := by
    intro u₁ u₂ heq
    have hval : u₁.1.1 = u₂.1.1 := congrArg Subtype.val heq
    have hmem : u₁.1.1 ∈ A ∩ B := ⟨u₁.1.2, hval ▸ u₂.1.2⟩
    rw [hAB_eq] at hmem
    rcases hmem with ha' | hb'
    · right
      exact ⟨Subtype.ext (Subtype.ext (ha'.trans hc1_0_val.symm)),
        Subtype.ext (Subtype.ext ((hval.symm.trans ha').trans hc2_last_val.symm))⟩
    · left
      exact ⟨Subtype.ext (Subtype.ext (hb'.trans hc1_last_val.symm)),
        Subtype.ext (Subtype.ext ((hval.symm.trans hb').trans hc2_0_val.symm))⟩
  have hC₁_u_inj : Function.Injective (fun k : Fin m₁ ↦ (⟨C₁ k, fd₁.hCU k⟩ : fd₁.U)) :=
    fun i j h ↦ hC₁_inj (congrArg Subtype.val h)
  have hC₂_u_inj : Function.Injective (fun k : Fin m₂ ↦ (⟨C₂ k, fd₂.hCU k⟩ : fd₂.U)) :=
    fun i j h ↦ hC₂_inj (congrArg Subtype.val h)
  obtain ⟨M, fc_raw, ι₁, ι₂, hι_disj, hv₁, hv₂, hadj₁, hadj₂,
    hnc₁, hsc₁, hnc₂, hsc₂, hnc₁₂⟩ :=
    Q4CMap.exists_glueAlongEdge (by omega) (by omega) fd₁.M fd₂.M
      hC₁_u_inj fd₁.fc hC₂_u_inj fd₂.fc f₁ f₂ hcov_U hmatch0 hmatch1 hagree
  -- Relate `C_new` to `C` via the cyclic shift `shift i = q4cDist b i`.
  have hm_eq : m₁ + m₂ - 2 = m := by omega
  let shift : Fin m → Fin (m₁ + m₂ - 2) := fun i ↦ ⟨q4cDist b i, by have := q4cDist_lt b i; omega⟩
  have hshift_inj : Function.Injective shift := fun i j h ↦ by
    have hd : q4cDist b i = q4cDist b j := congrArg Fin.val h
    rw [← pow_finRotate_q4cDist b i, ← pow_finRotate_q4cDist b j, hd]
  have hshift_rot : ∀ i : Fin m, shift (finRotate m i) = finRotate (m₁ + m₂ - 2) (shift i) := by
    intro i
    apply Fin.ext
    rw [Q4CMap.finRotate_val_eq]
    dsimp only [shift]
    have hrot_step : (finRotate m ^ (q4cDist b i + 1)) b = finRotate m i := by
      rw [pow_succ', Perm.mul_apply, pow_finRotate_q4cDist]
    by_cases hlast : q4cDist b i + 1 < m
    · rw [← hrot_step, q4cDist_pow_finRotate b (q4cDist b i + 1) hlast,
        Nat.mod_eq_of_lt (by omega)]
    · have hlt := q4cDist_lt b i
      have hval_m : q4cDist b i + 1 = m := by omega
      have hrot_b : finRotate m i = b := by
        rw [← hrot_step, hval_m]
        apply Fin.ext
        rw [finRotate_pow_val, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
      rw [hrot_b, q4cDist_self, show q4cDist b i + 1 = m₁ + m₂ - 2 by omega, Nat.mod_self]
  have hC_new_val : ∀ i : Fin m,
      (if h : (shift i).1 < m₂ - 1 then f₂ ⟨C₂ ⟨(shift i).1, by omega⟩, fd₂.hCU _⟩
       else if (shift i).1 = m₂ - 1 then f₂ ⟨C₂ ⟨m₂ - 1, by omega⟩, fd₂.hCU _⟩
       else f₁ ⟨C₁ ⟨(shift i).1 - (m₂ - 1), by omega⟩, fd₁.hCU _⟩).1 = C i := by
    intro i
    dsimp only [shift]
    split_ifs with h1 h2
    · change C ((finRotate m ^ q4cDist b i) b) = C i
      rw [pow_finRotate_q4cDist]
    · change C ((finRotate m ^ (m₂ - 1)) b) = C i
      rw [← h2, pow_finRotate_q4cDist]
    · change C ((finRotate m ^ (q4cDist b i - (m₂ - 1))) a) = C i
      have ha_eq : (finRotate m ^ d₂) b = a := pow_finRotate_q4cDist b a
      rw [← ha_eq, ← Perm.mul_apply, ← pow_add,
        show q4cDist b i - (m₂ - 1) + d₂ = q4cDist b i by omega, pow_finRotate_q4cDist]
  have hCU : ∀ i : Fin m, C i ∈ U := fun i ↦ by
    rw [← hC_new_val i]; exact Subtype.coe_prop _
  let fc : M.FaceCycle (fun i ↦ ⟨C i, hCU i⟩) :=
    { dart := fun i ↦ fc_raw.dart (shift i)
      hstep := fun i ↦ by rw [fc_raw.hstep (shift i), ← hshift_rot i]
      hvtx := fun i ↦ by
        apply Subtype.ext
        rw [fc_raw.hvtx (shift i)]
        exact hC_new_val i
      hinj := fun i j h ↦ hshift_inj (fc_raw.hinj h) }
  have hfc_sc : ∀ d, M.facePerm.SameCycle (fc.dart ⟨0, by omega⟩) d ↔
      M.facePerm.SameCycle (fc_raw.dart ⟨0, by omega⟩) d := fun d ↦
    ⟨fun h ↦ (fc_raw.sameCycle_dart ⟨0, by omega⟩ (shift ⟨0, by omega⟩)).trans h,
     fun h ↦ (fc_raw.sameCycle_dart (shift ⟨0, by omega⟩) ⟨0, by omega⟩).trans h⟩
  have hU_inter_A : ∀ w : W, w ∈ U → ∀ hwA : w ∈ A, ⟨w, hwA⟩ ∈ fd₁.U := by
    intro w hwU hwA
    rcases hwU with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact hu
    · have hmem : u.1 ∈ A ∩ B := ⟨hwA, u.2⟩
      rw [hAB_eq] at hmem
      rcases hmem with ha' | hb'
      · have : (⟨u.1, hwA⟩ : A) = c1_0 := Subtype.ext (ha'.trans hc1_0_val.symm)
        rw [this]; exact fd₁.hCU ⟨0, by omega⟩
      · have : (⟨u.1, hwA⟩ : A) = c1_last := Subtype.ext (hb'.trans hc1_last_val.symm)
        rw [this]; exact fd₁.hCU ⟨m₁ - 1, by omega⟩
  have hU_inter_B : ∀ w : W, w ∈ U → ∀ hwB : w ∈ B, ⟨w, hwB⟩ ∈ fd₂.U := by
    intro w hwU hwB
    rcases hwU with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · have hmem : u.1 ∈ A ∩ B := ⟨u.2, hwB⟩
      rw [hAB_eq] at hmem
      rcases hmem with ha' | hb'
      · have : (⟨u.1, hwB⟩ : B) = c2_last := Subtype.ext (ha'.trans hc2_last_val.symm)
        rw [this]; exact fd₂.hCU ⟨m₂ - 1, by omega⟩
      · have : (⟨u.1, hwB⟩ : B) = c2_0 := Subtype.ext (hb'.trans hc2_0_val.symm)
        rw [this]; exact fd₂.hCU ⟨0, by omega⟩
    · exact hu
  have hflap1_sub : ∀ j : Fin fd₁.r, ∀ x ∈ fd₁.flap j, x.1 ∈ A \ B := by
    intro j x hx
    refine ⟨x.2, fun hxB ↦ ?_⟩
    have hmem : x.1 ∈ A ∩ B := ⟨x.2, hxB⟩
    rw [hAB_eq] at hmem
    rcases hmem with ha' | hb'
    · have : x = c1_0 := Subtype.ext (ha'.trans hc1_0_val.symm)
      exact fd₁.hflap_sub j hx (this ▸ fd₁.hCU ⟨0, by omega⟩)
    · have : x = c1_last := Subtype.ext (hb'.trans hc1_last_val.symm)
      exact fd₁.hflap_sub j hx (this ▸ fd₁.hCU ⟨m₁ - 1, by omega⟩)
  have hflap2_sub : ∀ j : Fin fd₂.r, ∀ x ∈ fd₂.flap j, x.1 ∈ B \ A := by
    intro j x hx
    refine ⟨x.2, fun hxA ↦ ?_⟩
    have hmem : x.1 ∈ A ∩ B := ⟨hxA, x.2⟩
    rw [hAB_eq] at hmem
    rcases hmem with ha' | hb'
    · have : x = c2_last := Subtype.ext (ha'.trans hc2_last_val.symm)
      exact fd₂.hflap_sub j hx (this ▸ fd₂.hCU ⟨m₂ - 1, by omega⟩)
    · have : x = c2_0 := Subtype.ext (hb'.trans hc2_0_val.symm)
      exact fd₂.hflap_sub j hx (this ▸ fd₂.hCU ⟨0, by omega⟩)
  let eJ : Fin (fd₁.r + fd₂.r) ≃ Fin fd₁.r ⊕ Fin fd₂.r := finSumFinEquiv.symm
  refine ⟨{
    U := U
    hCU := hCU
    M := M
    fc := fc
    hle := fun u v huv ↦ by
      have huAB : u.1 ∈ A ∪ B := hsep.1.symm ▸ Set.mem_univ _
      have hvAB : v.1 ∈ A ∪ B := hsep.1.symm ▸ Set.mem_univ _
      by_cases hbothA : u.1 ∈ A ∧ v.1 ∈ A
      · have hu1 := hU_inter_A u.1 u.2 hbothA.1
        have hv1 := hU_inter_A v.1 v.2 hbothA.2
        have h1 : fd₁.M.toSimpleGraph.Adj ⟨⟨u.1, hbothA.1⟩, hu1⟩ ⟨⟨v.1, hbothA.2⟩, hv1⟩ :=
          fd₁.hle _ _ (Or.inl huv)
        exact hadj₁ _ _ h1
      · have hbothB : u.1 ∈ B ∧ v.1 ∈ B := by
          constructor
          · by_contra huB
            have huA : u.1 ∈ A := huAB.elim id fun h ↦ (huB h).elim
            have hvA : v.1 ∉ A := fun h ↦ hbothA ⟨huA, h⟩
            have hvB : v.1 ∈ B := hvAB.elim (fun h ↦ (hvA h).elim) id
            exact hsep.2 ⟨huA, huB⟩ ⟨hvB, hvA⟩ huv
          · by_contra hvB
            have hvA : v.1 ∈ A := hvAB.elim id fun h ↦ (hvB h).elim
            have huA : u.1 ∉ A := fun h ↦ hbothA ⟨h, hvA⟩
            have huB : u.1 ∈ B := huAB.elim (fun h ↦ (huA h).elim) id
            exact hsep.2 ⟨hvA, hvB⟩ ⟨huB, huA⟩ huv.symm
        have hu2 := hU_inter_B u.1 u.2 hbothB.1
        have hv2 := hU_inter_B v.1 v.2 hbothB.2
        have h2 : fd₂.M.toSimpleGraph.Adj ⟨⟨u.1, hbothB.1⟩, hu2⟩ ⟨⟨v.1, hbothB.2⟩, hv2⟩ :=
          fd₂.hle _ _ (Or.inl huv)
        exact hadj₂ _ _ h2
    r := fd₁.r + fd₂.r
    flap := fun k ↦ match eJ k with
      | Sum.inl j₁ => Subtype.val '' fd₁.flap j₁
      | Sum.inr j₂ => Subtype.val '' fd₂.flap j₂
    fdart := fun k ↦ match eJ k with
      | Sum.inl j₁ => ι₁ (fd₁.fdart j₁)
      | Sum.inr j₂ => ι₂ (fd₂.fdart j₂)
    Ω := fun k ↦ match eJ k with
      | Sum.inl j₁ => f₁ '' fd₁.Ω j₁
      | Sum.inr j₂ => f₂ '' fd₂.Ω j₂
    hflap_sub := fun k ↦ by
      cases hk : eJ k with
      | inl j₁ =>
        rintro _ ⟨x, hx, rfl⟩ hwU
        exact fd₁.hflap_sub j₁ hx (hU_inter_A x.1 hwU x.2)
      | inr j₂ =>
        rintro _ ⟨x, hx, rfl⟩ hwU
        exact fd₂.hflap_sub j₂ hx (hU_inter_B x.1 hwU x.2)
    hflap_disj := fun k₁ k₂ hne ↦ by
      dsimp only
      rw [Set.disjoint_left]
      cases hk₁ : eJ k₁ with
      | inl j₁ =>
        cases hk₂ : eJ k₂ with
        | inl j₁' =>
          rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', heq⟩
          have hjj : j₁ ≠ j₁' := fun h ↦ hne (eJ.injective (by rw [hk₁, hk₂, h]))
          exact Set.disjoint_left.mp (fd₁.hflap_disj hjj) hx (Subtype.ext heq.symm ▸ hx')
        | inr j₂ =>
          rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
          exact (hflap1_sub j₁ x hx).2 (heq ▸ y.2)
      | inr j₂ =>
        cases hk₂ : eJ k₂ with
        | inl j₁ =>
          rintro _ ⟨y, hy, rfl⟩ ⟨x, hx, heq⟩
          exact (hflap2_sub j₂ y hy).2 (heq ▸ x.2)
        | inr j₂' =>
          rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', heq⟩
          have hjj : j₂ ≠ j₂' := fun h ↦ hne (eJ.injective (by rw [hk₁, hk₂, h]))
          exact Set.disjoint_left.mp (fd₂.hflap_disj hjj) hx (Subtype.ext heq.symm ▸ hx')
    hcov := fun w ↦ by
      have hwAB : w ∈ A ∪ B := hsep.1.symm ▸ Set.mem_univ _
      rcases hwAB with hwA | hwB
      · rcases fd₁.hcov ⟨w, hwA⟩ with hu | ⟨j₁, hj₁⟩
        · exact Or.inl (Or.inl ⟨⟨w, hwA⟩, hu, rfl⟩)
        · refine Or.inr ⟨eJ.symm (Sum.inl j₁), ?_⟩
          simp only [eJ.apply_symm_apply]
          exact ⟨⟨w, hwA⟩, hj₁, rfl⟩
      · rcases fd₂.hcov ⟨w, hwB⟩ with hu | ⟨j₂, hj₂⟩
        · exact Or.inl (Or.inr ⟨⟨w, hwB⟩, hu, rfl⟩)
        · refine Or.inr ⟨eJ.symm (Sum.inr j₂), ?_⟩
          simp only [eJ.apply_symm_apply]
          exact ⟨⟨w, hwB⟩, hj₂, rfl⟩
    hfdart_not_out := fun k _ ↦ by
      rw [hfc_sc]
      cases hk : eJ k with
      | inl j₁ => exact (hnc₁ _ (fd₁.hfdart_not_out j₁ (by omega))).1
      | inr j₂ => exact (hnc₂ _ (fd₂.hfdart_not_out j₂ (by omega))).1
    hfdart_disj := fun k₁ k₂ hne ↦ by
      dsimp only
      cases hk₁ : eJ k₁ with
      | inl j₁ =>
        cases hk₂ : eJ k₂ with
        | inl j₁' =>
          have hjj : j₁ ≠ j₁' := fun h ↦ hne (eJ.injective (by rw [hk₁, hk₂, h]))
          rw [hsc₁ _ _ (fd₁.hfdart_not_out j₁ (by omega))]
          exact fd₁.hfdart_disj hjj
        | inr j₂ =>
          exact hnc₁₂ _ _ (fd₁.hfdart_not_out j₁ (by omega)) (fd₂.hfdart_not_out j₂ (by omega))
      | inr j₂ =>
        cases hk₂ : eJ k₂ with
        | inl j₁ =>
          intro hsc
          exact hnc₁₂ _ _ (fd₁.hfdart_not_out j₁ (by omega))
            (fd₂.hfdart_not_out j₂ (by omega)) hsc.symm
        | inr j₂' =>
          have hjj : j₂ ≠ j₂' := fun h ↦ hne (eJ.injective (by rw [hk₁, hk₂, h]))
          rw [hsc₂ _ _ (fd₂.hfdart_not_out j₂ (by omega))]
          exact fd₂.hfdart_disj hjj
    hΩ_card := fun k ↦ by
      cases hk : eJ k with
      | inl j₁ => rw [f₁.injective.encard_image]; exact fd₁.hΩ_card j₁
      | inr j₂ => rw [f₂.injective.encard_image]; exact fd₂.hΩ_card j₂
    hΩ_sub := fun k ↦ by
      cases hk : eJ k with
      | inl j₁ =>
        rw [(hnc₁ _ (fd₁.hfdart_not_out j₁ (by omega))).2]
        exact Set.image_mono (fd₁.hΩ_sub j₁)
      | inr j₂ =>
        rw [(hnc₂ _ (fd₂.hfdart_not_out j₂ (by omega))).2]
        exact Set.image_mono (fd₂.hΩ_sub j₂)
    hflap_adj := fun k v w hv hvw ↦ by
      cases hk : eJ k with
      | inl j₁ =>
        simp only [hk] at hv ⊢
        obtain ⟨x, hx, rfl⟩ := hv
        have hxAB := hflap1_sub j₁ x hx
        have hwA : w ∈ A := by
          by_contra hwA'
          have hwB : w ∈ B := (show w ∈ A ∪ B from hsep.1.symm ▸ Set.mem_univ _).elim
            (fun h ↦ (hwA' h).elim) id
          exact hsep.2 hxAB ⟨hwB, hwA'⟩ hvw
        rcases fd₁.hflap_adj j₁ x ⟨w, hwA⟩ hx (Or.inl hvw) with h1 | ⟨u, hu, heq⟩
        · exact Or.inl ⟨⟨w, hwA⟩, h1, rfl⟩
        · exact Or.inr ⟨f₁ u, ⟨u, hu, rfl⟩, congrArg Subtype.val heq⟩
      | inr j₂ =>
        simp only [hk] at hv ⊢
        obtain ⟨x, hx, rfl⟩ := hv
        have hxBA := hflap2_sub j₂ x hx
        have hwB : w ∈ B := by
          by_contra hwB'
          have hwA : w ∈ A := (show w ∈ A ∪ B from hsep.1.symm ▸ Set.mem_univ _).elim
            id (fun h ↦ (hwB' h).elim)
          exact hsep.2 ⟨hwA, hwB'⟩ hxBA hvw.symm
        rcases fd₂.hflap_adj j₂ x ⟨w, hwB⟩ hx (Or.inl hvw) with h2 | ⟨u, hu, heq⟩
        · exact Or.inl ⟨⟨w, hwB⟩, h2, rfl⟩
        · exact Or.inr ⟨f₂ u, ⟨u, hu, rfl⟩, congrArg Subtype.val heq⟩
  }⟩

end SimpleGraph
