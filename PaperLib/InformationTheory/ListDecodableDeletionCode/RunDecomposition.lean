module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Sublists

import Mathlib.Order.Interval.Finset.Nat

/-!
# Maximal Contiguous Run Decomposition and Monotone Sublist Embeddings

This module establishes general list-combinatorial primitives underlying block-synchronization
decoders for adversarial deletion channels:

* `TauCeti.runsByKey`: partitions any `xs : List γ` into maximal non-empty contiguous runs on which
  a key function `key : γ → δ` is constant, together with exact flatten (`flatten_runsByKey`),
  non-emptiness (`ne_nil_of_mem_runsByKey`), within-run key constancy (`key_eq_of_mem_runsByKey`),
  and adjacent-run key inequality (`isChain_runsByKey`).
* `TauCeti.exists_strictMono_of_sublist_ofFn` and `TauCeti.ofFn_comp_strictMono_sublist`: exact
  correspondence between sublists `y <+ List.ofFn X` of a fixed-length word and strictly monotone
  coordinate embeddings `φ : Fin y.length → Fin N`.
* `TauCeti.flatten_getElem_add`, `TauCeti.slice_eq_getElem_runsByKey`, and
  `TauCeti.cover_runsByKey_index`: cumulative prefix-length indexing and contiguous slice
  reconstruction for flattened run decompositions.
-/

@[expose] public section

open scoped List

namespace TauCeti

/-- Partitions `xs : List γ` into maximal non-empty contiguous runs on which `key : γ → δ` is
constant. -/
def runsByKey {γ δ : Type*} [DecidableEq δ] (key : γ → δ) : List γ → List (List γ)
  | [] => []
  | x :: xs =>
    match runsByKey key xs with
    | [] => [[x]]
    | [] :: rs => [x] :: rs
    | (z :: zs) :: rs =>
      if key x = key z then (x :: z :: zs) :: rs else [x] :: (z :: zs) :: rs

/-- Definitional unfolding of `TauCeti.runsByKey` on `[]`. -/
@[simp, grind =]
theorem runsByKey_nil {γ δ : Type*} [DecidableEq δ] (key : γ → δ) :
    runsByKey key ([] : List γ) = [] := rfl

/-- Every run produced by `runsByKey` is non-empty. -/
theorem ne_nil_of_mem_runsByKey {γ δ : Type*} [DecidableEq δ] (key : γ → δ) :
    ∀ {xs : List γ} {r : List γ}, r ∈ runsByKey key xs → r ≠ []
  | [], _, hr => by simp at hr
  | x :: xs, r, hr => by
    dsimp [runsByKey] at hr
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr; simp
    · rename_i rs heq
      exfalso; exact ne_nil_of_mem_runsByKey key (heq ▸ List.mem_cons_self) rfl
    · rename_i z zs rs heq
      split_ifs at hr
      · rcases List.mem_cons.mp hr with rfl | hr'
        · simp
        · exact ne_nil_of_mem_runsByKey key (heq ▸ List.mem_cons_of_mem _ hr')
      · rcases List.mem_cons.mp hr with rfl | hr'
        · simp
        · exact ne_nil_of_mem_runsByKey key (heq ▸ hr')

/-- Flattening `runsByKey key xs` recovers `xs` identically. -/
@[simp, grind =]
theorem flatten_runsByKey {γ δ : Type*} [DecidableEq δ] (key : γ → δ) :
    ∀ xs : List γ, (runsByKey key xs).flatten = xs
  | [] => rfl
  | x :: xs => by
    have ih := flatten_runsByKey key xs
    dsimp [runsByKey]
    split
    · rename_i heq; rw [heq] at ih; simp [← ih]
    · rename_i rs heq
      exfalso; exact ne_nil_of_mem_runsByKey key (heq ▸ List.mem_cons_self) rfl
    · rename_i z zs rs heq
      rw [heq] at ih
      split_ifs <;> simpa [List.flatten] using ih

/-- `key` is constant on every run in `runsByKey key xs`. -/
theorem key_eq_of_mem_runsByKey {γ δ : Type*} [DecidableEq δ] (key : γ → δ) :
    ∀ {xs : List γ} {r : List γ}, r ∈ runsByKey key xs → ∀ ⦃u : γ⦄, u ∈ r → ∀ ⦃v : γ⦄, v ∈ r →
      key u = key v
  | [], _, hr => by simp at hr
  | x :: xs, r, hr => by
    dsimp [runsByKey] at hr
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr
      intro u hu v hv
      simp only [List.mem_singleton] at hu hv
      rw [hu, hv]
    · rename_i rs heq
      exfalso; exact ne_nil_of_mem_runsByKey key (heq ▸ List.mem_cons_self) rfl
    · rename_i z zs rs heq
      have hhead := key_eq_of_mem_runsByKey key (xs := xs) (r := z :: zs)
        (heq ▸ List.mem_cons_self)
      split_ifs at hr with hxz
      · rcases List.mem_cons.mp hr with rfl | hr'
        · intro u hu v hv
          have hu_z : key u = key z := by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hxz
            · exact hhead hu' List.mem_cons_self
          have hv_z : key v = key z := by
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact hxz
            · exact hhead hv' List.mem_cons_self
          exact hu_z.trans hv_z.symm
        · exact key_eq_of_mem_runsByKey key (heq ▸ List.mem_cons_of_mem _ hr')
      · rcases List.mem_cons.mp hr with rfl | hr'
        · intro u hu v hv
          simp only [List.mem_singleton] at hu hv
          rw [hu, hv]
        · exact key_eq_of_mem_runsByKey key (heq ▸ hr')

/-- Adjacent runs in `runsByKey key xs` have strictly distinct keys on all elements. -/
theorem isChain_runsByKey {γ δ : Type*} [DecidableEq δ] (key : γ → δ) :
    ∀ xs : List γ,
      List.IsChain (fun r₁ r₂ ↦ ∀ u ∈ r₁, ∀ v ∈ r₂, key u ≠ key v) (runsByKey key xs)
  | [] => List.IsChain.nil
  | x :: xs => by
    have ih := isChain_runsByKey key xs
    dsimp [runsByKey]
    split
    · exact List.IsChain.singleton _
    · rename_i rs heq
      exfalso; exact ne_nil_of_mem_runsByKey key (heq ▸ List.mem_cons_self) rfl
    · rename_i z zs rs heq
      rw [heq] at ih
      have hhead := key_eq_of_mem_runsByKey key (xs := xs) (r := z :: zs)
        (heq ▸ List.mem_cons_self)
      split_ifs with hxz
      · cases rs with
        | nil => exact List.IsChain.singleton _
        | cons r₂ rs' =>
          rcases List.isChain_cons_cons.mp ih with ⟨hne_z, htail⟩
          refine List.isChain_cons_cons.mpr ⟨fun u hu v hv ↦ ?_, htail⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · rw [hxz]; exact hne_z z List.mem_cons_self v hv
          · exact hne_z u hu' v hv
      · refine List.isChain_cons_cons.mpr ⟨fun u hu v hv ↦ ?_, ih⟩
        simp only [List.mem_singleton] at hu
        rw [hu, hhead hv List.mem_cons_self]
        exact hxz

/-- Every sublist `y <+ List.ofFn X` arises from a strictly monotone index embedding
`φ : Fin y.length → Fin N`. -/
theorem exists_strictMono_of_sublist_ofFn {γ : Type*} :
    ∀ {N : ℕ} {X : Fin N → γ} {y : List γ},
      y <+ List.ofFn X →
      ∃ φ : Fin y.length → Fin N, StrictMono φ ∧ y = List.ofFn (fun t ↦ X (φ t))
  | 0, X, y, hsub => by
    simp only [List.ofFn_zero, List.sublist_nil] at hsub
    subst hsub
    exact ⟨Fin.elim0, fun a ↦ Fin.elim0 a, rfl⟩
  | N + 1, X, y, hsub => by
    rw [List.ofFn_succ] at hsub
    cases hsub with
    | cons _ hrest =>
      rcases exists_strictMono_of_sublist_ofFn hrest with ⟨φ₀, hφ₀, hy_eq⟩
      refine ⟨fun t ↦ (φ₀ t).succ, fun a b hab ↦ Fin.succ_lt_succ_iff.mpr (hφ₀ hab), ?_⟩
      simpa using hy_eq
    | cons_cons _ hrest =>
      rename_i y'
      rcases exists_strictMono_of_sublist_ofFn hrest with ⟨φ₀, hφ₀, hy_eq⟩
      let φ : Fin (y'.length + 1) → Fin (N + 1) := Fin.cons 0 (fun t ↦ (φ₀ t).succ)
      have hmono : StrictMono φ := by
        intro a b
        refine Fin.cases ?_ (fun a' ↦ ?_) a
        · refine Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun b' _ ↦ Fin.succ_pos _) b
        · refine Fin.cases (fun h ↦ (Nat.not_lt_zero _ h).elim) (fun b' hab' ↦ ?_) b
          exact Fin.succ_lt_succ_iff.mpr (hφ₀ (Fin.succ_lt_succ_iff.mp hab'))
      refine ⟨φ, hmono, ?_⟩
      rw [List.ofFn_succ]
      exact congrArg (X 0 :: ·) hy_eq

/-- Any word formed by composing `u : Fin m → γ` with a strictly monotone index map
`ψ : Fin len → Fin m` is a sublist of `List.ofFn u`. -/
theorem ofFn_comp_strictMono_sublist {γ : Type*} :
    ∀ {m len : ℕ} (u : Fin m → γ) {ψ : Fin len → Fin m},
      StrictMono ψ → List.ofFn (fun s ↦ u (ψ s)) <+ List.ofFn u
  | 0, len, u, ψ, _ => by
    have h0 : len = 0 := by
      by_contra hne
      exact Fin.elim0 (ψ ⟨0, Nat.pos_of_ne_zero hne⟩)
    subst h0; simp
  | m' + 1, len, u, ψ, hψ_mono => by
    by_cases hlen0 : len = 0
    · subst hlen0; simp
    · obtain ⟨len', rfl⟩ : ∃ len', len = len' + 1 := ⟨len - 1, by omega⟩
      by_cases hlast : (ψ ⟨len', Nat.lt_succ_self _⟩).1 = m'
      · have hinit_lt : ∀ s : Fin len', (ψ s.castSucc).1 < m' := fun s ↦ by
          have hlt := hψ_mono (Fin.castSucc_lt_last s)
          change (ψ s.castSucc).1 < (ψ ⟨len', _⟩).1 at hlt
          omega
        let ψ' : Fin len' → Fin m' := fun s ↦ ⟨(ψ s.castSucc).1, hinit_lt s⟩
        have hψ'_mono : StrictMono ψ' :=
          fun s₁ s₂ hs ↦ hψ_mono (Fin.castSucc_lt_castSucc_iff.mpr hs)
        have h1 := ofFn_comp_strictMono_sublist (fun j : Fin m' ↦ u j.castSucc) hψ'_mono
        have hsplit_u : List.ofFn u =
            List.ofFn (fun j : Fin m' ↦ u j.castSucc) ++ [u (Fin.last m')] := by
          rw [List.ofFn_succ']; simp
        have hsplit_lhs : List.ofFn (fun s : Fin (len' + 1) ↦ u (ψ s)) =
            List.ofFn (fun s : Fin len' ↦ u (ψ' s).castSucc) ++ [u (Fin.last m')] := by
          rw [List.ofFn_succ']
          simp only [List.concat_eq_append]
          congr 2
          exact congrArg u (Fin.ext hlast)
        rw [hsplit_lhs, hsplit_u]
        exact h1.append (List.Sublist.refl _)
      · have hall_lt : ∀ s : Fin (len' + 1), (ψ s).1 < m' := fun s ↦ by
          have hle : (ψ s).1 ≤ (ψ ⟨len', Nat.lt_succ_self _⟩).1 := by
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ s.2) with hlt | heq
            · exact (hψ_mono (Fin.mk_lt_mk.mpr hlt)).le
            · exact le_of_eq (congrArg (fun x ↦ (ψ x).1) (Fin.ext heq))
          have := (ψ ⟨len', Nat.lt_succ_self _⟩).2
          omega
        let ψ' : Fin (len' + 1) → Fin m' := fun s ↦ ⟨(ψ s).1, hall_lt s⟩
        have hψ'_mono : StrictMono ψ' := fun s₁ s₂ hs ↦ hψ_mono hs
        have h1 := ofFn_comp_strictMono_sublist (fun j : Fin m' ↦ u j.castSucc) hψ'_mono
        have hsplit_u : List.ofFn u =
            List.ofFn (fun j : Fin m' ↦ u j.castSucc) ++ [u (Fin.last m')] := by
          rw [List.ofFn_succ']; simp
        have hlhs : List.ofFn (fun s : Fin (len' + 1) ↦ u (ψ s)) =
            List.ofFn (fun s : Fin (len' + 1) ↦ u (ψ' s).castSucc) := by congr 1
        rw [hlhs, hsplit_u]
        exact h1.trans (List.sublist_append_left _ _)

/-- Pointwise element lookup along a list equality `y = List.ofFn f` without dependent motive
rewrites. -/
theorem getElem_of_eq_ofFn {γ : Type*} {y : List γ} {f : Fin y.length → γ}
    (hy_eq : y = List.ofFn f) (t : ℕ) (ht : t < y.length) :
    y[t]'ht = f ⟨t, ht⟩ := by
  have hopt := congrArg (fun l ↦ l[t]?) hy_eq
  rw [List.getElem?_eq_getElem ht,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact ht),
    List.getElem_ofFn] at hopt
  exact Option.some.inj hopt

/-- Indexing into a flattened list `rs.flatten` via cumulative prefix lengths
`(rs.take k).flatten`. -/
theorem flatten_getElem_add {γ : Type*} :
    ∀ (rs : List (List γ)) (k : ℕ) (hk : k < rs.length) (j : ℕ) (hj : j < rs[k].length)
      (hbound : (rs.take k).flatten.length + j < rs.flatten.length),
      rs.flatten[(rs.take k).flatten.length + j] = rs[k][j]
  | [], k, hk, _, _, _ => by simp at hk
  | r :: rs, 0, _, j, hj, _ => by
    simp only [List.take_zero, List.flatten_nil, List.length_nil, zero_add, List.flatten_cons,
      List.getElem_cons_zero]
    exact List.getElem_append_left hj
  | r :: rs, k + 1, hk, j, hj, hbound => by
    have hlt_tail : (rs.take k).flatten.length + j < rs.flatten.length := by
      simp only [List.take_succ_cons, List.flatten_cons, List.length_append] at hbound
      omega
    have hidx : ((r :: rs).take (k + 1)).flatten.length + j =
        r.length + ((rs.take k).flatten.length + j) := by
      simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
      omega
    have h1 : (r ++ rs.flatten)[((r :: rs).take (k + 1)).flatten.length + j] =
        (r ++ rs.flatten)[r.length + ((rs.take k).flatten.length + j)]'(by
          rw [List.length_append]; omega) := by
      congr 1
    simp only [List.flatten_cons, List.getElem_cons_succ]
    rw [h1, List.getElem_append_right (by omega)]
    simpa [Nat.add_sub_cancel_left] using
      flatten_getElem_add rs k (Nat.lt_of_succ_lt_succ hk) j hj hlt_tail

/-- Prefix-flatten plus `k`-th run length is at most `rs.flatten.length`. -/
theorem prefix_flatten_add_le {γ : Type*} :
    ∀ (rs : List (List γ)) (k : ℕ) (hk : k < rs.length),
      (rs.take k).flatten.length + rs[k].length ≤ rs.flatten.length
  | [], k, hk => by simp at hk
  | r :: rs, 0, _ => by simp [List.flatten_cons]
  | r :: rs, k + 1, hk => by
    have ih := prefix_flatten_add_le rs k (Nat.lt_of_succ_lt_succ hk)
    simp only [List.take_succ_cons, List.flatten_cons, List.length_append, List.getElem_cons_succ]
    omega

/-- Recurrence for `(rs.take (k + 1)).flatten.length`. -/
theorem prefix_flatten_succ_eq {γ : Type*} :
    ∀ (rs : List (List γ)) (k : ℕ) (hk : k < rs.length),
      (rs.take (k + 1)).flatten.length = (rs.take k).flatten.length + rs[k].length
  | [], k, hk => by simp at hk
  | r :: rs, 0, _ => by simp
  | r :: rs, k + 1, hk => by
    have ih := prefix_flatten_succ_eq rs k (Nat.lt_of_succ_lt_succ hk)
    simp only [List.take_succ_cons, List.flatten_cons, List.length_append, List.getElem_cons_succ]
    omega

/-- Slicing `rs.flatten` from `(rs.take k).flatten.length` for `rs[k].length` elements recovers
`rs[k]` identically. -/
theorem slice_eq_getElem_runsByKey {γ : Type*} :
    ∀ (rs : List (List γ)) (k : ℕ) (hk : k < rs.length),
      (rs.flatten.drop (rs.take k).flatten.length).take rs[k].length = rs[k]
  | [], k, hk => by simp at hk
  | r :: rs, 0, _ => by simp [List.flatten_cons]
  | r :: rs, k + 1, hk => by
    simp only [List.take_succ_cons, List.flatten_cons, List.length_append, List.getElem_cons_succ]
    rw [← List.drop_drop, List.drop_left]
    exact slice_eq_getElem_runsByKey rs k (Nat.lt_of_succ_lt_succ hk)

/-- Every index `t : Fin y.length` lies in the contiguous coordinate slice of some run in
`runsByKey key y`. -/
theorem cover_runsByKey_index {γ δ : Type*} [DecidableEq δ] (key : γ → δ)
    (y : List γ) (t : Fin y.length) :
    ∃ r : Fin (runsByKey key y).length,
      ((runsByKey key y).take r.1).flatten.length ≤ t.1 ∧
      t.1 ≤ ((runsByKey key y).take r.1).flatten.length + (runsByKey key y)[r.1].length - 1 := by
  let rs := runsByKey key y
  have hflat : rs.flatten = y := flatten_runsByKey key y
  by_contra hall; push Not at hall
  suffices ∀ k : ℕ, k ≤ rs.length → (rs.take k).flatten.length ≤ t.1 by
    have hge := this rs.length le_rfl
    rw [List.take_of_length_le le_rfl, hflat] at hge
    exact absurd hge (not_le_of_gt t.2)
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hle_a := ih (Nat.le_of_succ_le hk)
    have hgt_b : ((runsByKey key y).take k).flatten.length + (runsByKey key y)[k].length - 1 <
        t.1 := hall ⟨k, hk⟩ hle_a
    dsimp only [rs] at hle_a
    have hpos : 1 ≤ (runsByKey key y)[k].length :=
      List.length_pos_iff.mpr (ne_nil_of_mem_runsByKey key (List.getElem_mem hk))
    change ((runsByKey key y).take (k + 1)).flatten.length ≤ t.1
    rw [prefix_flatten_succ_eq (runsByKey key y) k hk]
    omega

/-- Cardinality of a closed interval `[a, b]` inside `Fin N` (`a ≤ b < N`). -/
theorem fin_filter_Icc_card {N a b : ℕ} (hab : a ≤ b) (hb : b < N) :
    ((Finset.univ : Finset (Fin N)).filter fun i ↦ a ≤ i.1 ∧ i.1 ≤ b).card = b - a + 1 := by
  have hbij : ((Finset.univ : Finset (Fin N)).filter fun i ↦ a ≤ i.1 ∧ i.1 ≤ b) =
      (Finset.Icc a b).attach.image
        (fun x ↦ ⟨x.1, lt_of_le_of_lt (Finset.mem_Icc.mp x.2).2 hb⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨i.1, h, Fin.ext rfl⟩, fun ⟨v, hv, heq⟩ ↦ heq ▸ hv⟩
  rw [hbij, Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ Subtype.ext (Fin.mk.inj h)),
    Finset.card_attach, Nat.card_Icc]
  omega

end TauCeti
