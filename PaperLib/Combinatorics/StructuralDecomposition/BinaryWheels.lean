/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.WheelMatroid

/-!
# Tutte's Wheels Theorem for Binary Matroids

Building on `WheelMatroid`, this module proves Tutte's Binary Wheels Theorem via maximal
alternating triangle-triad fans: every finite `3`-connected binary non-graphic matroid `M` on at
least `4` elements has an element `e ∈ M.E` such that `M ＼ {e}` or `M ／ {e}` is `3`-connected.

## Main declarations

- `Matroid.ThreeConnected.exists_delete_or_contract_threeConnected_of_not_isGraphic`: Tutte's
  Binary Wheels Theorem (plus all foundational results re-exported from `WheelMatroid`).
-/

@[expose] public section

open Set Function Submodule
open scoped Graph symmDiff

namespace Matroid

section BinaryWheelsTheorem

variable {α : Type*} {M : Matroid α}

private lemma not_inter_eq_singleton_of_isBinary (hbin : M.IsBinary)
    {C D : Set α} (hC : M.IsCircuit C) (hD : M.IsCocircuit D) {a : α}
    (h : C ∩ D = {a}) : False := by
  have hev := hbin.even_ncard_inter_isCocircuit hC hD
  rw [h, ncard_singleton] at hev; exact Nat.not_even_one hev

private lemma not_inter_triples_single (hbin : M.IsBinary) {a b c d e : α}
    (hC : M.IsCircuit {a, b, c}) (hD : M.IsCocircuit {a, d, e})
    (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) : False :=
  not_inter_eq_singleton_of_isBinary hbin hC hD (a := a) (Set.ext fun z ↦ by
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hL, hR⟩ ↦ ?_, fun hza ↦ hza ▸ ⟨Or.inl rfl, Or.inl rfl⟩⟩
    rcases hL with rfl | rfl | rfl
    · rfl
    · rcases hR with rfl | rfl | rfl <;> first | rfl | exact (hbd rfl).elim | exact (hbe rfl).elim
    · rcases hR with rfl | rfl | rfl <;> first | rfl | exact (hcd rfl).elim | exact (hce rfl).elim)

private lemma not_inter_triples_emb (hbin : M.IsBinary) {k : ℕ} (f : Fin k ↪ α)
    {a b c d e : Fin k} (hC : M.IsCircuit {f a, f b, f c}) (hD : M.IsCocircuit {f a, f d, f e})
    (h1 : b.val ≠ d.val) (h2 : b.val ≠ e.val) (h3 : c.val ≠ d.val)
    (h4 : c.val ≠ e.val) : False :=
  not_inter_triples_single hbin hC hD (f.injective.ne (Fin.ne_of_val_ne h1))
    (f.injective.ne (Fin.ne_of_val_ne h2)) (f.injective.ne (Fin.ne_of_val_ne h3))
    (f.injective.ne (Fin.ne_of_val_ne h4))

private lemma mem_pair_of_inter_triples (hbin : M.IsBinary) {a b c d x : α}
    (hC : M.IsCircuit {a, b, c}) (hD : M.IsCocircuit {a, d, x})
    (hdb : d ≠ b) (hdc : d ≠ c) : x = b ∨ x = c := by
  by_contra hnot; push Not at hnot
  exact not_inter_triples_single hbin hC hD hdb.symm (Ne.symm hnot.1) hdc.symm (Ne.symm hnot.2)

private lemma not_isCircuit_triple_pair_shared [M.Finite] (hbin : M.IsBinary)
    (h3 : M.ThreeConnected) (h4 : 4 ≤ M.E.ncard) {a b c d : α}
    (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d)
    (h1 : M.IsCircuit {a, b, c}) (h2 : M.IsCircuit {a, b, d}) : False := by
  have hne : ({a, b, c} : Set α) ≠ {a, b, d} := fun h ↦ by
    have : c ∈ ({a, b, d} : Set α) := h ▸ by simp
    simp [hca, hcb, hcd] at this
  obtain ⟨C, hC, hCsd⟩ := hbin.exists_isCircuit_subset_symmDiff h1 h2 hne
  have hsd : ({a, b, c} : Set α) ∆ {a, b, d} ⊆ {c, d} := fun z hz ↦ by
    rw [Set.mem_symmDiff] at hz; simp only [mem_insert_iff, mem_singleton_iff] at hz ⊢; tauto
  have := h3.three_le_ncard_isCircuit h4 hC
  have := (ncard_le_ncard (hCsd.trans hsd) (toFinite _)).trans_eq (ncard_pair hcd); omega

private lemma three_le_rank_of_isBinary [M.Finite] (hbin : M.IsBinary)
    (h3 : M.ThreeConnected) (h4 : 4 ≤ M.E.ncard) : 3 ≤ M.rank := by
  by_contra hlt
  have hpick : ∀ {S : Set α}, S ⊆ M.E → S.ncard < 4 → ∃ x ∈ M.E, x ∉ S := by
    intro S hS h4'
    have hpos : 0 < (M.E \ S).ncard := by have := ncard_add_ncard_compl hS; omega
    obtain ⟨x, hx⟩ := (ncard_pos M.ground_finite.sdiff).mp hpos
    exact ⟨x, hx.1, hx.2⟩
  obtain ⟨a, ha, _⟩ := hpick (empty_subset M.E) (by simp)
  obtain ⟨b, hb, hba⟩ := hpick (singleton_subset_iff.mpr ha) (by simp)
  obtain ⟨c, hc, hcab⟩ := hpick (insert_subset ha (singleton_subset_iff.mpr hb))
    ((ncard_insert_le _ _).trans_lt (by rw [ncard_singleton]; omega))
  obtain ⟨d, hd, hdabc⟩ :=
    hpick (insert_subset hc (insert_subset ha (singleton_subset_iff.mpr hb)))
      ((ncard_insert_le _ _).trans_lt (Nat.add_lt_add_right
        ((ncard_insert_le _ _).trans_lt (by rw [ncard_singleton]; omega)) 1))
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hba hcab hdabc
  have htri : ∀ {x : α}, x ∈ M.E → x ≠ a → x ≠ b → M.IsCircuit {a, b, x} := by
    intro x hx hxa hxb
    have hcard : ({a, b, x} : Set α).ncard = 3 := by
      rw [ncard_insert_of_notMem (by simp [Ne.symm hba, Ne.symm hxa]), ncard_pair hxb.symm]
    exact isCircuit_of_rk_le_two_ncard_three h3 h4
      (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hx))) hcard
      ((M.rk_le_rank _).trans (by omega))
  exact not_isCircuit_triple_pair_shared hbin h3 h4 hcab.1 hcab.2 (Ne.symm hdabc.1)
    (htri hc hcab.1 hcab.2) (htri hd hdabc.2.1 hdabc.2.2)

private lemma isCircuit_of_three_triangles_six [M.Finite] (hbin : M.IsBinary)
    (h3 : M.ThreeConnected) (h4 : 4 ≤ M.E.ncard) (f : Fin 6 ↪ α)
    (h1 : M.IsCircuit {f 0, f 1, f 2}) (h2 : M.IsCircuit {f 2, f 3, f 4})
    (h3' : M.IsCircuit {f 1, f 3, f 5}) : M.IsCircuit {f 4, f 5, f 0} := by
  classical
  have _ : Finite M.E := M.ground_finite.to_subtype
  obtain ⟨t₁, ht₁, h11, h10⟩ := exists_indicator_mem_binaryCycleSpace hbin h1
  obtain ⟨t₂, ht₂, h21, h20⟩ := exists_indicator_mem_binaryCycleSpace hbin h2
  obtain ⟨t₃, ht₃, h31, h30⟩ := exists_indicator_mem_binaryCycleSpace hbin h3'
  have hsubE : ({f 4, f 5, f 0} : Set α) ⊆ M.E :=
    insert_subset (h2.subset_ground (by simp))
      (insert_subset (h3'.subset_ground (by simp))
        (singleton_subset_iff.mpr (h1.subset_ground (by simp))))
  have hsupp : ∀ e : M.E, (t₁ + t₂ + t₃) e ≠ 0 →
      (e : α) ∈ ({f 4, f 5, f 0} : Set α) := fun e he ↦ by
    by_contra hnot; simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    by_cases he1 : (e : α) = f 1
    · exact he (by rw [Pi.add_apply, Pi.add_apply, h11 e (by simp [he1]),
        h20 e (by simp [he1, f.injective.eq_iff]), h31 e (by simp [he1])]; decide)
    · by_cases he2 : (e : α) = f 2
      · exact he (by rw [Pi.add_apply, Pi.add_apply, h11 e (by simp [he2]),
          h21 e (by simp [he2]), h30 e (by simp [he2, f.injective.eq_iff])]; decide)
      · by_cases he3 : (e : α) = f 3
        · exact he (by rw [Pi.add_apply, Pi.add_apply, h10 e (by simp [he3, f.injective.eq_iff]),
            h21 e (by simp [he3]), h31 e (by simp [he3])]; decide)
        · exact he (by rw [Pi.add_apply, Pi.add_apply, h10 e (by simp [hnot.2.2, he1, he2]),
            h20 e (by simp [he2, he3, hnot.1]), h30 e (by simp [he1, he3, hnot.2.1])]; decide)
  have htne : t₁ + t₂ + t₃ ≠ 0 := fun h0 ↦ by
    have hv := congr_fun h0 ⟨f 0, h1.subset_ground (by simp)⟩
    rw [Pi.add_apply, Pi.add_apply, Pi.zero_apply, h11 _ (by simp),
      h20 _ (by simp [f.injective.eq_iff]), h30 _ (by simp [f.injective.eq_iff])] at hv
    exact absurd hv (by decide)
  have hdep : M.Dep {f 4, f 5, f 0} := by
    rw [dep_iff, and_iff_left hsubE, ← ofBinaryCycleSpace_binaryCycleSpace_eq hbin,
      ofBinaryCycleSpace_indep_iff]
    rintro ⟨_, hzero⟩
    exact htne
      (hzero _ (M.binaryCycleSpace.add_mem (M.binaryCycleSpace.add_mem ht₁ ht₂) ht₃) hsupp)
  obtain ⟨C, hCsub, hC⟩ := hdep.exists_isCircuit_subset
  have := h3.three_le_ncard_isCircuit h4 hC
  have hle3 : ({f 4, f 5, f 0} : Set α).ncard ≤ 3 := (ncard_insert_le _ _).trans
    (Nat.add_le_add_right ((ncard_insert_le _ _).trans (by rw [ncard_singleton])) 1)
  exact eq_of_subset_of_ncard_le hCsub (by omega) (toFinite _) ▸ hC

private lemma triple_rot {a b c : α} : ({a, b, c} : Set α) = {b, c, a} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private lemma triple_swap12 {a b c : α} : ({a, b, c} : Set α) = {b, a, c} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private lemma triple_swap23 {a b c : α} : ({a, b, c} : Set α) = {a, c, b} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private lemma triple_rev {a b c : α} : ({a, b, c} : Set α) = {c, b, a} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private def IsAltFan (M : Matroid α) {k : ℕ} (f : Fin k ↪ α) : Prop :=
  3 ≤ k ∧ Set.range f ⊆ M.E ∧
    (∀ (i : ℕ) (hi : i + 2 < k), Even i →
      M.IsCircuit {f ⟨i, by omega⟩, f ⟨i + 1, by omega⟩, f ⟨i + 2, by omega⟩}) ∧
    (∀ (i : ℕ) (hi : i + 2 < k), Odd i →
      M.IsCocircuit {f ⟨i, by omega⟩, f ⟨i + 1, by omega⟩, f ⟨i + 2, by omega⟩})

private def snocEmb {k : ℕ} (f : Fin k ↪ α) (x : α) (hx : x ∉ Set.range f) :
    Fin (k + 1) ↪ α :=
  ⟨fun i ↦ if h : i.val < k then f ⟨i.val, h⟩ else x, fun i j hij ↦ by
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (by have := f.injective hij; simpa [Fin.ext_iff] using this)
    · simp only [hi, hj, ↓reduceDIte] at hij; exact (hx ⟨⟨i.val, hi⟩, hij⟩).elim
    · simp only [hi, hj, ↓reduceDIte] at hij; exact (hx ⟨⟨j.val, hj⟩, hij.symm⟩).elim
    · exact Fin.ext (by omega)⟩

private lemma snocEmb_mk_lt {k : ℕ} (f : Fin k ↪ α) (x : α) (hx : x ∉ Set.range f)
    {i : ℕ} (hi : i < k) : snocEmb f x hx ⟨i, by omega⟩ = f ⟨i, hi⟩ := by
  change (if h : i < k then f ⟨i, h⟩ else x) = f ⟨i, hi⟩; simp [hi]

private lemma snocEmb_last {k : ℕ} (f : Fin k ↪ α) (x : α) (hx : x ∉ Set.range f) :
    snocEmb f x hx ⟨k, Nat.lt_succ_self k⟩ = x := by
  change (if h : k < k then f ⟨k, h⟩ else x) = x; simp

private lemma IsAltFan.tri {k : ℕ} {f : Fin k ↪ α} (hf : IsAltFan M f) {i j l : Fin k}
    (hj : j.val = i.val + 1) (hl : l.val = i.val + 2) (hev : Even i.val) :
    M.IsCircuit {f i, f j, f l} := by
  have h := hf.2.2.1 i.val (by omega) hev
  rwa [show (⟨i.val, by omega⟩ : Fin k) = i from Fin.ext rfl,
    show (⟨i.val + 1, by omega⟩ : Fin k) = j from Fin.ext hj.symm,
    show (⟨i.val + 2, by omega⟩ : Fin k) = l from Fin.ext hl.symm] at h

private lemma IsAltFan.triad {k : ℕ} {f : Fin k ↪ α} (hf : IsAltFan M f) {i j l : Fin k}
    (hj : j.val = i.val + 1) (hl : l.val = i.val + 2) (hod : Odd i.val) :
    M.IsCocircuit {f i, f j, f l} := by
  have h := hf.2.2.2 i.val (by omega) hod
  rwa [show (⟨i.val, by omega⟩ : Fin k) = i from Fin.ext rfl,
    show (⟨i.val + 1, by omega⟩ : Fin k) = j from Fin.ext hj.symm,
    show (⟨i.val + 2, by omega⟩ : Fin k) = l from Fin.ext hl.symm] at h

private lemma IsAltFan.snoc {k : ℕ} {f : Fin k ↪ α} (hf : IsAltFan M f) {x : α}
    (hxE : x ∈ M.E) (hx : x ∉ Set.range f)
    (heven : Even (k - 2) → M.IsCircuit {f ⟨k - 2, by have := hf.1; omega⟩,
      f ⟨k - 1, by have := hf.1; omega⟩, x})
    (hodd : Odd (k - 2) → M.IsCocircuit {f ⟨k - 2, by have := hf.1; omega⟩,
      f ⟨k - 1, by have := hf.1; omega⟩, x}) :
    IsAltFan M (snocEmb f x hx) := by
  have hstep : ∀ {P : Set α → Prop} {Q : ℕ → Prop} (i : ℕ) (hi : i + 2 < k + 1), Q i →
      (∀ j (hj : j + 2 < k), Q j →
        P {f ⟨j, by omega⟩, f ⟨j + 1, by omega⟩, f ⟨j + 2, by omega⟩}) →
      (Q (k - 2) →
        P {f ⟨k - 2, by have := hf.1; omega⟩, f ⟨k - 1, by have := hf.1; omega⟩, x}) →
      P {snocEmb f x hx ⟨i, by omega⟩, snocEmb f x hx ⟨i + 1, by omega⟩,
        snocEmb f x hx ⟨i + 2, hi⟩} := by
    intro P Q i hi hQi hold hnew
    by_cases hilt : i + 2 < k
    · rw [snocEmb_mk_lt f x hx (by omega), snocEmb_mk_lt f x hx (by omega),
        snocEmb_mk_lt f x hx hilt]; exact hold i hilt hQi
    · have hi_eq : i = k - 2 := by omega
      rw [snocEmb_mk_lt f x hx (by omega), snocEmb_mk_lt f x hx (by omega),
        show (⟨i + 2, hi⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ from
          Fin.ext (by dsimp; omega),
        snocEmb_last,
        show (⟨i, by omega⟩ : Fin k) = ⟨k - 2, by have := hf.1; omega⟩ from Fin.ext hi_eq,
        show (⟨i + 1, by omega⟩ : Fin k) = ⟨k - 1, by have := hf.1; omega⟩ from
          Fin.ext (by dsimp; omega)]
      exact hnew (hi_eq ▸ hQi)
  refine ⟨by have := hf.1; omega, ?_,
    fun i hi hev ↦ hstep i hi hev hf.2.2.1 heven,
    fun i hi hod ↦ hstep i hi hod hf.2.2.2 hodd⟩
  rintro _ ⟨j, rfl⟩
  by_cases hj : j.val < k
  · rw [show j = ⟨j.val, by omega⟩ from rfl, snocEmb_mk_lt f x hx hj]
    exact hf.2.1 (Set.mem_range_self _)
  · rw [show j = ⟨k, Nat.lt_succ_self k⟩ from Fin.ext (by dsimp; omega), snocEmb_last]
    exact hxE

private lemma rk_le_of_wheel_triangles [M.Finite] (hbin : M.IsBinary) {n : ℕ} (hn : 3 ≤ n)
    (f : Fin (2 * n) ↪ α) (hsub : Set.range f ⊆ M.E)
    (htri : ∀ i : Fin n, M.IsCircuit
      {f ⟨2 * i.val, by omega⟩, f ⟨2 * i.val + 1, by omega⟩,
        f ⟨2 * ((i.val + 1) % n),
          by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega⟩}) :
    M.rk (Set.range f) ≤ n := by
  have hScard : (Set.range f).ncard = 2 * n := by
    rw [Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h := rk_add_le_of_independent_circuits (k := n) hbin hsub
    (fun i : Fin n ↦ {f ⟨2 * i.val, by omega⟩, f ⟨2 * i.val + 1, by omega⟩,
      f ⟨2 * ((i.val + 1) % n), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega⟩})
    (fun j : Fin n ↦ f ⟨2 * j.val + 1, by omega⟩) htri
    (fun i ↦ insert_subset (Set.mem_range_self _)
      (insert_subset (Set.mem_range_self _) (singleton_subset_iff.mpr (Set.mem_range_self _))))
    (fun i j ↦ by
      simp only [mem_insert_iff, mem_singleton_iff, f.injective.eq_iff, Fin.ext_iff]
      exact ⟨fun h ↦ by rcases h with h | h | h <;> omega,
        fun h ↦ Or.inr (Or.inl (by omega))⟩)
  omega

private lemma isGraphic_and_dual_of_wheel_fan [M.Finite] (hbin : M.IsBinary)
    (h3 : M.ThreeConnected) {n : ℕ} (hn : 3 ≤ n)
    (f : Fin (2 * n) ↪ α) (hsub : Set.range f ⊆ M.E)
    (htri : ∀ i : Fin n, M.IsCircuit
      {f ⟨2 * i.val, by omega⟩, f ⟨2 * i.val + 1, by omega⟩,
        f ⟨2 * ((i.val + 1) % n),
          by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega⟩})
    (htriad : ∀ i : Fin n, M.IsCocircuit {f ⟨2 * i.val + 1, by omega⟩,
      f ⟨2 * ((i.val + 1) % n), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega⟩,
      f ⟨2 * ((i.val + 1) % n) + 1,
        by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega⟩}) :
    M.IsGraphic ∧ M✶.IsGraphic := by
  let rot : Fin (2 * n) ↪ Fin (2 * n) :=
    ⟨fun k ↦ ⟨(k.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩, fun x y hxy ↦ by
      have hv : (x.val + 1) % (2 * n) = (y.val + 1) % (2 * n) := congr_arg Fin.val hxy
      by_cases hx : x.val + 1 < 2 * n <;> by_cases hy : y.val + 1 < 2 * n
      · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt hx, show y.val + 1 = 2 * n by omega, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt hy, show x.val + 1 = 2 * n by omega, Nat.mod_self] at hv; omega
      · exact Fin.ext (by omega)⟩
  let g : Fin (2 * n) ↪ α := rot.trans f
  have hrot : ∀ k : Fin (2 * n), (rot k).val = (k.val + 1) % (2 * n) := fun _ ↦ rfl
  have hrg : Set.range g = Set.range f := by
    ext z; simp only [Set.mem_range, g, Function.Embedding.trans_apply]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨rot k, hk⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    obtain ⟨m, hm⟩ := Finite.injective_iff_surjective.mp rot.injective k
    exact ⟨m, by rw [hm, hk]⟩
  have hgtri : ∀ i : Fin n, M✶.IsCircuit
      {g ⟨2 * i.val, by omega⟩, g ⟨2 * i.val + 1, by omega⟩,
        g ⟨2 * ((i.val + 1) % n),
          by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega⟩} := by
    intro i
    have ha : rot ⟨2 * i.val, by omega⟩ = ⟨2 * i.val + 1, by omega⟩ :=
      Fin.ext (by rw [hrot]; dsimp only; exact Nat.mod_eq_of_lt (by omega))
    have hb : rot ⟨2 * i.val + 1, by omega⟩ =
        ⟨2 * ((i.val + 1) % n),
          by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega⟩ := by
      apply Fin.ext; rw [hrot]; dsimp only
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt]; omega
      · have hi : i.val + 1 = n := by omega
        rw [hi, Nat.mod_self, show 2 * i.val + 1 + 1 = 2 * n by omega, Nat.mod_self]
    have hc : rot ⟨2 * ((i.val + 1) % n),
          by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega⟩ =
        ⟨2 * ((i.val + 1) % n) + 1,
          by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega⟩ := by
      apply Fin.ext; rw [hrot]; dsimp only; have := Nat.mod_lt (i.val + 1) (by omega : 0 < n)
      exact Nat.mod_eq_of_lt (by omega)
    simpa only [g, Function.Embedding.trans_apply, ha, hb, hc] using htriad i
  have hScard : (Set.range f).ncard = 2 * n := by
    rw [Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hrkM : M.rk (Set.range f) ≤ n := rk_le_of_wheel_triangles hbin hn f hsub htri
  have hrkD : M✶.rk (Set.range f) ≤ n :=
    hrg ▸ rk_le_of_wheel_triangles hbin.dual hn g (by rw [dual_ground, hrg]; exact hsub) hgtri
  have hSE : Set.range f = M.E := by
    have htc0 : M.tutteConn (Set.range f) = 0 := by
      have := M.tutteConn_add_rank (Set.range f); have := M.dual_rk_add_rank hsub; omega
    have _ : M.Connected := h3.connected
    have hsep : M.IsSeparator (Set.range f) := isSeparator_iff_tutteConn_eq_zero.mpr ⟨hsub, htc0⟩
    exact hsep.eq_empty_or_eq_ground.resolve_left
      (Set.Nonempty.ne_empty ⟨f ⟨0, by omega⟩, Set.mem_range_self _⟩)
  have hrk_eq : M.rank = n ∧ M✶.rank = n := by
    have h1 : M.rank ≤ n := by rw [← rk_ground, ← hSE]; exact hrkM
    have h2 : M✶.rank ≤ n := by rw [← rk_ground, dual_ground, ← hSE]; exact hrkD
    have h3' := M.rank_add_dual_rank; rw [← hSE, hScard] at h3'; omega
  exact ⟨wheelGraph_cycleMatroid_eq hbin n hn f hSE.symm (by omega) htri ▸
      IsGraphic.of_cycleMatroid (wheelGraph n hn f),
    wheelGraph_cycleMatroid_eq hbin.dual n hn g (by rw [dual_ground, hrg, hSE]) (by omega) hgtri ▸
      IsGraphic.of_cycleMatroid (wheelGraph n hn g)⟩

private lemma rk_union_two_triangles_le_three [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) {a b c d e : α}
    (h1 : M.IsCircuit {a, b, c}) (h2 : M.IsCircuit {c, d, e}) :
    M.rk ({a, b, c} ∪ {c, d, e}) ≤ 3 := by
  have hsub := M.rk_submod {a, b, c} {c, d, e}
  have hr1 : M.rk {a, b, c} ≤ 2 := by
    have := isCircuit_rk_add_one h1
    have : ({a, b, c} : Set α).ncard ≤ 3 := (ncard_insert_le _ _).trans
      (Nat.add_le_add_right ((ncard_insert_le _ _).trans (by rw [ncard_singleton])) 1)
    omega
  have hr2 : M.rk {c, d, e} ≤ 2 := by
    have := isCircuit_rk_add_one h2
    have : ({c, d, e} : Set α).ncard ≤ 3 := (ncard_insert_le _ _).trans
      (Nat.add_le_add_right ((ncard_insert_le _ _).trans (by rw [ncard_singleton])) 1)
    omega
  have hc : 1 ≤ M.rk ({a, b, c} ∩ {c, d, e}) := by
    have hnl : M.IsNonloop c := by
      rw [← not_isLoop_iff (h1.subset_ground (by simp))]; exact h3.not_isLoop h4
    have h1c : M.rk {c} = 1 := by rw [hnl.indep.rk_eq_ncard, ncard_singleton]
    exact h1c ▸ M.rk_mono (singleton_subset_iff.mpr ⟨by simp, by simp⟩)
  omega

private lemma isGraphic_and_dual_of_fan5_wrap [M.Finite] (hbin : M.IsBinary)
    (h3 : M.ThreeConnected) (h4 : 4 ≤ M.E.ncard) (f : Fin 5 ↪ α) (hsub : Set.range f ⊆ M.E)
    (hT0 : M.IsCircuit {f 0, f 1, f 2}) (hT2 : M.IsCircuit {f 2, f 3, f 4})
    (hD1 : M.IsCocircuit {f 1, f 2, f 3}) (hDwrap : M.IsCocircuit {f 0, f 2, f 4}) :
    M.IsGraphic ∧ M✶.IsGraphic := by
  have hScard : (Set.range f).ncard = 5 := by
    rw [Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hrkM : M.rk (Set.range f) ≤ 3 := by
    have heq : Set.range f = {f 0, f 1, f 2} ∪ {f 2, f 3, f 4} := Set.ext fun z ↦
      ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
        by rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> exact Set.mem_range_self _⟩
    exact heq ▸ rk_union_two_triangles_le_three h3 h4 hT0 hT2
  have hrkD : M✶.rk (Set.range f) ≤ 3 := by
    have heq : Set.range f = {f 1, f 3, f 2} ∪ {f 2, f 0, f 4} := Set.ext fun z ↦
      ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
        by rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> exact Set.mem_range_self _⟩
    exact heq ▸ rk_union_two_triangles_le_three h3.dual (by simpa only [dual_ground] using h4)
      (triple_swap23 ▸ hD1) (triple_swap12 ▸ hDwrap)
  have htc : M.tutteConn (Set.range f) ≤ 1 := by
    have := M.tutteConn_add_rank (Set.range f); have := M.dual_rk_add_rank hsub; omega
  have hcompl_lt2 : (M.E \ Set.range f).ncard < 2 := by
    by_contra hge2; exact (h3 (Set.range f)).2 ⟨by omega, hsub, by omega, by omega, htc⟩
  have := three_le_rank_of_isBinary hbin h3 h4
  have := three_le_rank_of_isBinary hbin.dual h3.dual (by simpa only [dual_ground] using h4)
  have hcompl1 : (M.E \ Set.range f).ncard = 1 := by
    have := M.rank_add_dual_rank; have := ncard_add_ncard_compl hsub; omega
  obtain ⟨x, hxEq⟩ := ncard_eq_one.mp hcompl1
  have hxE : x ∈ M.E := (hxEq ▸ mem_singleton x : x ∈ M.E \ Set.range f).1
  have hxnot : x ∉ Set.range f := (hxEq ▸ mem_singleton x : x ∈ M.E \ Set.range f).2
  have hxne : ∀ i : Fin 5, x ≠ f i := fun i h ↦ hxnot ⟨i, h.symm⟩
  have hrk3 : M.rank = 3 ∧ M✶.rank = 3 := by
    have := M.rank_add_dual_rank; have := ncard_add_ncard_compl hsub; omega
  let g : Fin 6 ↪ α := snocEmb f x hxnot
  have hstep : ∀ {M' : Matroid α} [M'.Finite], M'.IsBinary → M'.ThreeConnected →
      4 ≤ M'.E.ncard → M'.rank = 3 → ∀ {u v w z : α}, u ∈ M'.E → v ∈ M'.E →
      w ∈ M'.E → z ∈ M'.E → u ≠ v → u ≠ w → u ≠ z → v ≠ w → v ≠ z → w ≠ z →
      ∀ {D : Set α}, M'.IsCocircuit D → w ∈ D → u ∉ D → v ∉ D → z ∉ D →
      M'.IsCircuit {u, v, z} := by
    intro M' _ hbin' h3' h4' hrk' u v w z hu hv hw hz huv huw huz hvw hvz hwz D hD hwD huD hvD hzD
    have hcard4 : ({u, v, w, z} : Set α).ncard = 4 := by
      rw [ncard_insert_of_notMem (by simp [huv, huw, huz]),
        ncard_insert_of_notMem (by simp [hvw, hvz]), ncard_pair hwz]
    have hdep : M'.Dep {u, v, w, z} := dep_iff.mpr ⟨fun hind ↦ by
      have := hind.rk_eq_ncard; have := M'.rk_le_rank {u, v, w, z}; omega,
      insert_subset hu (insert_subset hv (insert_subset hw (singleton_subset_iff.mpr hz)))⟩
    obtain ⟨C, hCsub, hC⟩ := hdep.exists_isCircuit_subset
    have hwC : w ∉ C := fun hwC' ↦
      not_inter_eq_singleton_of_isBinary hbin' hC hD (a := w) (Set.ext fun y ↦ by
        simp only [mem_inter_iff, mem_singleton_iff]
        refine ⟨fun ⟨hyC, hyD⟩ ↦ ?_, fun hyw ↦ hyw ▸ ⟨hwC', hwD⟩⟩
        rcases hCsub hyC with rfl | rfl | rfl | rfl
        · exact (huD hyD).elim
        · exact (hvD hyD).elim
        · rfl
        · exact (hzD hyD).elim)
    have hCsub3 : C ⊆ {u, v, z} := fun y hyC ↦ by
      rcases hCsub hyC with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (hwC hyC).elim
      · exact Or.inr (Or.inr rfl)
    have := h3'.three_le_ncard_isCircuit h4' hC
    have hle3 : ({u, v, z} : Set α).ncard ≤ 3 := (ncard_insert_le _ _).trans
      (Nat.add_le_add_right ((ncard_insert_le _ _).trans (by rw [ncard_singleton])) 1)
    exact eq_of_subset_of_ncard_le hCsub3 (by omega) (toFinite _) ▸ hC
  have hg0 : g 0 = f 0 := snocEmb_mk_lt f x hxnot (i := 0) (by omega)
  have hg1 : g 1 = f 1 := snocEmb_mk_lt f x hxnot (i := 1) (by omega)
  have hg2 : g 2 = f 2 := snocEmb_mk_lt f x hxnot (i := 2) (by omega)
  have hg3 : g 3 = f 3 := snocEmb_mk_lt f x hxnot (i := 3) (by omega)
  have hg4 : g 4 = f 4 := snocEmb_mk_lt f x hxnot (i := 4) (by omega)
  have hg5 : g 5 = x := snocEmb_last f x hxnot
  have hT_13x : M.IsCircuit {f 1, f 3, x} :=
    hstep hbin h3 h4 hrk3.1 (hsub (Set.mem_range_self 1)) (hsub (Set.mem_range_self 3))
      (hsub (Set.mem_range_self 0)) hxE (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (hxne 1).symm (f.injective.ne (by decide)) (hxne 3).symm (hxne 0).symm
      hDwrap (by simp) (by simp [f.injective.eq_iff]) (by simp [f.injective.eq_iff])
      (by simp [hxne])
  have hT_4x0 : M.IsCircuit {f 4, x, f 0} := by
    have h := isCircuit_of_three_triangles_six hbin h3 h4 g
      (by rwa [hg0, hg1, hg2]) (by rwa [hg2, hg3, hg4]) (by rwa [hg1, hg3, hg5])
    rwa [hg4, hg5, hg0] at h
  have hD_01x : M.IsCocircuit {f 0, f 1, x} :=
    hstep hbin.dual h3.dual (by simpa only [dual_ground] using h4) hrk3.2
      (hsub (Set.mem_range_self 0)) (hsub (Set.mem_range_self 1))
      (hsub (Set.mem_range_self 4)) hxE (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (hxne 0).symm (f.injective.ne (by decide)) (hxne 1).symm (hxne 4).symm
      (by simpa only [isCocircuit_def, dual_dual] using hT2) (by simp)
      (by simp [f.injective.eq_iff]) (by simp [f.injective.eq_iff]) (by simp [hxne])
  let p6 : Fin 6 ↪ Fin 6 := ⟨![3, 1, 2, 0, 4, 5], by decide⟩
  have hD_34x : M.IsCocircuit {f 3, f 4, x} := by
    have h := isCircuit_of_three_triangles_six hbin.dual h3.dual
      (by simpa only [dual_ground] using h4) (p6.trans g)
      (by change M.IsCocircuit {g 3, g 1, g 2}; rw [hg3, hg1, hg2]
          exact triple_rot ▸ triple_rot ▸ hD1)
      (by change M.IsCocircuit {g 2, g 0, g 4}; rw [hg2, hg0, hg4]; exact triple_swap12 ▸ hDwrap)
      (by change M.IsCocircuit {g 1, g 0, g 5}; rw [hg1, hg0, hg5]; exact triple_swap12 ▸ hD_01x)
    change M.IsCocircuit {g 4, g 5, g 3} at h; rw [hg4, hg5, hg3] at h
    exact triple_rot ▸ triple_rot ▸ h
  refine isGraphic_and_dual_of_wheel_fan hbin h3 (n := 3) le_rfl g ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    by_cases hi : i.val < 5
    · rw [show i = ⟨i.val, by omega⟩ from rfl, snocEmb_mk_lt f x hxnot hi]
      exact hsub (Set.mem_range_self _)
    · rw [show i = ⟨5, by omega⟩ from Fin.ext (by dsimp; omega), snocEmb_last]; exact hxE
  · intro i; fin_cases i
    · change M.IsCircuit {g 0, g 1, g 2}; rw [hg0, hg1, hg2]; exact hT0
    · change M.IsCircuit {g 2, g 3, g 4}; rw [hg2, hg3, hg4]; exact hT2
    · change M.IsCircuit {g 4, g 5, g 0}; rw [hg4, hg5, hg0]; exact hT_4x0
  · intro i; fin_cases i
    · change M.IsCocircuit {g 1, g 2, g 3}; rw [hg1, hg2, hg3]; exact hD1
    · change M.IsCocircuit {g 3, g 4, g 5}; rw [hg3, hg4, hg5]; exact hD_34x
    · change M.IsCocircuit {g 5, g 0, g 1}; rw [hg5, hg0, hg1]
      exact triple_rot ▸ triple_rot ▸ hD_01x

private lemma max_fan_even [M.Finite] (hbin : M.IsBinary) (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard)
    (hfail : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected)
    {k : ℕ} (hk4 : 4 ≤ k) (hevk : Even k) (f : Fin k ↪ α) (hf : IsAltFan M f)
    (hmax : ∀ f' : Fin (k + 1) ↪ α, ¬ IsAltFan M f') : M.IsGraphic ∧ M✶.IsGraphic := by
  have hne : ∀ {i j : Fin k}, i.val ≠ j.val → f i ≠ f j :=
    fun h ↦ f.injective.ne (Fin.ne_of_val_ne h)
  have hDlast : M.IsCocircuit
      {f ⟨k - 1, by omega⟩, f ⟨k - 2, by omega⟩, f ⟨k - 3, by omega⟩} := by
    have hod : Odd (k - 3) := by obtain ⟨m, hm⟩ := hevk; exact ⟨m - 2, by omega⟩
    exact triple_rev ▸ hf.triad (by dsimp; omega) (by dsimp; omega) hod
  obtain ⟨x, hxE, ⟨hxn1, hxn2, hxn3⟩, hTx⟩ := h3.exists_triangle_of_triad h4
    (hne (by dsimp; omega)) (hne (by dsimp; omega)) (hne (by dsimp; omega)) hDlast
    (hfail _ (hf.2.1 (Set.mem_range_self _))).2 (hfail _ (hf.2.1 (Set.mem_range_self _))).2
  have hTwrap : M.IsCircuit
      {f ⟨k - 2, by omega⟩, f ⟨k - 1, by omega⟩, f ⟨0, by omega⟩} := by
    rcases hTx with h12 | h13
    · by_cases hxmem : x ∈ Set.range f
      · obtain ⟨j, rfl⟩ := hxmem
        have hjlt : j.val < k - 3 := by
          have : j.val ≠ k - 1 := fun h ↦ hxn1 (congr_arg f (Fin.ext h))
          have : j.val ≠ k - 2 := fun h ↦ hxn2 (congr_arg f (Fin.ext h))
          have : j.val ≠ k - 3 := fun h ↦ hxn3 (congr_arg f (Fin.ext h)); omega
        have hj0 : j.val = 0 := by
          by_contra hjne0
          rcases Nat.even_or_odd j.val with hevj | hodj
          · have hod : Odd (j.val - 1) := by
              obtain ⟨r, hr⟩ := hevj; exact ⟨r - 1, by omega⟩
            exact not_inter_triples_emb hbin f (triple_rot ▸ triple_rot ▸ h12)
              (triple_swap12 ▸ hf.triad (i := ⟨j.val - 1, by omega⟩) (j := j)
                (l := ⟨j.val + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega) hod)
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          · have : j.val + 2 < k - 2 := by
              obtain ⟨r, hr⟩ := hodj; obtain ⟨m, hm⟩ := hevk; omega
            exact not_inter_triples_emb hbin f (triple_rot ▸ triple_rot ▸ h12)
              (hf.triad (j := ⟨j.val + 1, by omega⟩) (l := ⟨j.val + 2, by omega⟩)
                rfl rfl hodj)
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        rw [show j = ⟨0, by omega⟩ from Fin.ext hj0] at h12; exact triple_swap12 ▸ h12
      · exact (hmax (snocEmb f x hxmem) (hf.snoc hxE hxmem (fun _ ↦ triple_swap12 ▸ h12)
          (fun hod ↦ by obtain ⟨m, hm⟩ := hevk; obtain ⟨r, hr⟩ := hod; omega))).elim
    · by_cases hk4eq : k = 4
      · subst hk4eq
        have hT0 : M.IsCircuit {f 0, f 1, f 2} := hf.tri rfl rfl ⟨0, rfl⟩
        have hD1 : M.IsCocircuit {f 1, f 2, f 3} := hf.triad rfl rfl ⟨0, rfl⟩
        by_cases hx0 : x = f 0
        · subst hx0; have h13' : M.IsCircuit {f 3, f 1, f 0} := h13
          exact (not_isCircuit_triple_pair_shared hbin h3 h4 (f.injective.ne (by decide))
            (f.injective.ne (by decide)) (f.injective.ne (by decide))
            hT0 (triple_swap12 ▸ triple_rot ▸ h13')).elim
        · exfalso
          let f' : Fin 4 ↪ α := (⟨![0, 2, 1, 3], by decide⟩ : Fin 4 ↪ Fin 4).trans f
          have hxnot : x ∉ Set.range f' := fun ⟨j, hj⟩ ↦ by
            fin_cases j <;> change f _ = x at hj
            exacts [hx0 hj.symm, hxn2 hj.symm, hxn3 hj.symm, hxn1 hj.symm]
          have hf' : IsAltFan M f' := ⟨by omega,
            by rintro _ ⟨j, rfl⟩; exact hf.2.1 (Set.mem_range_self _),
            fun i hi hev ↦ by
              have hi0 : i = 0 := by obtain ⟨r, hr⟩ := hev; omega
              subst hi0; change M.IsCircuit {f 0, f 2, f 1}; exact triple_swap23 ▸ hT0,
            fun i hi hod ↦ by
              have hi1 : i = 1 := by obtain ⟨r, hr⟩ := hod; omega
              subst hi1; change M.IsCocircuit {f 2, f 1, f 3}; exact triple_swap12 ▸ hD1⟩
          exact hmax (snocEmb f' x hxnot) (hf'.snoc hxE hxnot
            (fun _ ↦ by change M.IsCircuit {f 1, f 3, x}; exact triple_swap12 ▸ h13)
            (fun hod ↦ by obtain ⟨r, hr⟩ := hod; omega))
      · have hk6 : 6 ≤ k := by obtain ⟨m, hm⟩ := hevk; omega
        have hod5 : Odd (k - 5) := by obtain ⟨m, hm⟩ := hevk; exact ⟨m - 3, by omega⟩
        have hD5 : M.IsCocircuit
            {f ⟨k - 3, by omega⟩, f ⟨k - 5, by omega⟩, f ⟨k - 4, by omega⟩} :=
          triple_rot ▸ triple_rot ▸ hf.triad (i := ⟨k - 5, by omega⟩)
            (j := ⟨k - 4, by omega⟩) (l := ⟨k - 3, by omega⟩)
            (by dsimp; omega) (by dsimp; omega) hod5
        rcases mem_pair_of_inter_triples hbin.dual (by simpa only [isCocircuit_def] using hD5)
            (by simpa only [isCocircuit_def, dual_dual] using triple_swap12 ▸ h13)
            (hne (by dsimp; omega)) (hne (by dsimp; omega)) with rfl | rfl
        · by_cases hk6eq : k = 6
          · subst hk6eq
            exact isCircuit_of_three_triangles_six hbin h3 h4 f
              (hf.tri rfl rfl ⟨0, rfl⟩) (hf.tri rfl rfl ⟨1, rfl⟩) (triple_rev ▸ h13)
          · have hk8 : 8 ≤ k := by obtain ⟨m, hm⟩ := hevk; omega
            have hod7 : Odd (k - 7) := by obtain ⟨m, hm⟩ := hevk; exact ⟨m - 4, by omega⟩
            exact (not_inter_triples_emb hbin f (triple_rot ▸ triple_rot ▸ h13)
              (triple_rot ▸ triple_rot ▸ hf.triad (i := ⟨k - 7, by omega⟩)
                (j := ⟨k - 6, by omega⟩) (l := ⟨k - 5, by omega⟩)
                (by dsimp; omega) (by dsimp; omega) hod7)
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).elim
        · have hev4 : Even (k - 4) := by obtain ⟨m, hm⟩ := hevk; exact ⟨m - 2, by omega⟩
          exact (not_isCircuit_triple_pair_shared hbin h3 h4
            (hne (by dsimp; omega)) (hne (by dsimp; omega)) (hne (by dsimp; omega))
            (hf.tri (i := ⟨k - 4, by omega⟩) (j := ⟨k - 3, by omega⟩)
              (l := ⟨k - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega) hev4)
            (triple_rev ▸ h13)).elim
  have hk6 : 6 ≤ k := by
    by_contra hlt6; have hk4eq : k = 4 := by obtain ⟨m, hm⟩ := hevk; omega
    subst hk4eq; have hTw : M.IsCircuit {f 2, f 3, f 0} := hTwrap
    have hT0 : M.IsCircuit {f 0, f 1, f 2} := hf.tri rfl rfl ⟨0, rfl⟩
    exact not_isCircuit_triple_pair_shared hbin h3 h4 (f.injective.ne (by decide))
      (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (triple_swap23 ▸ hT0) (triple_rot ▸ triple_rot ▸ hTw)
  have hT0 : M.IsCircuit {f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩} :=
    hf.tri rfl rfl ⟨0, rfl⟩
  obtain ⟨y, _, ⟨hy0, hy1, hy2⟩, hDy⟩ := h3.exists_triad_of_triangle h4
    (hne (by dsimp; omega)) (hne (by dsimp; omega)) (hne (by dsimp; omega)) hT0
    (hfail _ (hf.2.1 (Set.mem_range_self _))).1 (hfail _ (hf.2.1 (Set.mem_range_self _))).1
  have hTwrap' : M.IsCircuit
      {f ⟨0, by omega⟩, f ⟨k - 2, by omega⟩, f ⟨k - 1, by omega⟩} :=
    triple_rot ▸ triple_rot ▸ hTwrap
  have hDwrap : M.IsCocircuit
      {f ⟨k - 1, by omega⟩, f ⟨0, by omega⟩, f ⟨1, by omega⟩} := by
    rcases hDy with h01 | h02
    · rcases mem_pair_of_inter_triples hbin hTwrap' h01
          (hne (by dsimp; omega)) (hne (by dsimp; omega)) with rfl | rfl
      · have hev4 : Even (k - 4) := by obtain ⟨m, hm⟩ := hevk; exact ⟨m - 2, by omega⟩
        exact (not_inter_triples_emb hbin f
          (triple_rot ▸ triple_rot ▸ hf.tri (i := ⟨k - 4, by omega⟩)
            (j := ⟨k - 3, by omega⟩) (l := ⟨k - 2, by omega⟩)
            (by dsimp; omega) (by dsimp; omega) hev4)
          (triple_rot ▸ triple_rot ▸ h01)
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).elim
      · exact triple_rot ▸ triple_rot ▸ h01
    · have hT2 : M.IsCircuit {f ⟨2, by omega⟩, f ⟨3, by omega⟩, f ⟨4, by omega⟩} :=
        hf.tri rfl rfl ⟨1, rfl⟩
      rcases mem_pair_of_inter_triples hbin hTwrap' h02
          (hne (by dsimp; omega)) (hne (by dsimp; omega)) with rfl | rfl
      · by_cases hk6eq : k = 6
        · subst hk6eq; let p6 : Fin 6 ↪ Fin 6 := ⟨![1, 2, 3, 4, 5, 0], by decide⟩
          have h := isCircuit_of_three_triangles_six hbin.dual h3.dual
            (by simpa only [dual_ground] using h4) (p6.trans f)
            (by change M.IsCocircuit {f 1, f 2, f 3}; exact hf.triad rfl rfl ⟨0, rfl⟩)
            (by change M.IsCocircuit {f 3, f 4, f 5}; exact hf.triad rfl rfl ⟨1, rfl⟩)
            (by change M.IsCocircuit {f 2, f 4, f 0}; exact triple_rot ▸ h02)
          change M.IsCocircuit {f 5, f 0, f 1} at h; exact h
        · have hk8 : 8 ≤ k := by obtain ⟨m, hm⟩ := hevk; omega
          exact (not_inter_triples_emb hbin f hT2 (triple_swap12 ▸ h02)
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).elim
      · exact (not_inter_triples_emb hbin f hT2 (triple_swap12 ▸ h02)
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).elim
  obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := by obtain ⟨m, hm⟩ := hevk; exact ⟨m, by omega⟩
  refine isGraphic_and_dual_of_wheel_fan hbin h3 (n := n) (by omega) f hf.2.1
    (fun i ↦ ?_) (fun i ↦ ?_)
  · by_cases hlt : i.val + 1 < n
    · exact hf.tri rfl (by dsimp; rw [Nat.mod_eq_of_lt hlt]; omega) ⟨i.val, by dsimp; omega⟩
    · have hi : i.val + 1 = n := by omega
      rwa [show (⟨2 * i.val, by omega⟩ : Fin (2 * n)) = ⟨2 * n - 2, by omega⟩ from
          Fin.ext (by dsimp; omega),
        show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * n - 1, by omega⟩ from
          Fin.ext (by dsimp; omega),
        show (⟨2 * ((i.val + 1) % n), _⟩ : Fin (2 * n)) = ⟨0, by omega⟩ from
          Fin.ext (by dsimp; rw [hi, Nat.mod_self])]
  · by_cases hlt : i.val + 1 < n
    · exact hf.triad (by dsimp; rw [Nat.mod_eq_of_lt hlt]; omega)
        (by dsimp; rw [Nat.mod_eq_of_lt hlt]; omega) ⟨i.val, rfl⟩
    · have hi : i.val + 1 = n := by omega
      rwa [show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * n - 1, by omega⟩ from
          Fin.ext (by dsimp; omega),
        show (⟨2 * ((i.val + 1) % n), _⟩ : Fin (2 * n)) = ⟨0, by omega⟩ from
          Fin.ext (by dsimp; rw [hi, Nat.mod_self]),
        show (⟨2 * ((i.val + 1) % n) + 1, _⟩ : Fin (2 * n)) = ⟨1, by omega⟩ from
          Fin.ext (by dsimp; rw [hi, Nat.mod_self])]

private lemma max_fan_odd [M.Finite] (hbin : M.IsBinary) (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard)
    (hfail : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected)
    {k : ℕ} (hk4 : 4 ≤ k) (hodk : Odd k) (f : Fin k ↪ α) (hf : IsAltFan M f)
    (hmax : ∀ f' : Fin (k + 1) ↪ α, ¬ IsAltFan M f') : M.IsGraphic ∧ M✶.IsGraphic := by
  have hk5 : 5 ≤ k := by obtain ⟨m, hm⟩ := hodk; omega
  have hne : ∀ {i j : Fin k}, i.val ≠ j.val → f i ≠ f j :=
    fun h ↦ f.injective.ne (Fin.ne_of_val_ne h)
  have hTlast : M.IsCircuit
      {f ⟨k - 1, by omega⟩, f ⟨k - 2, by omega⟩, f ⟨k - 3, by omega⟩} := by
    have hev : Even (k - 3) := by obtain ⟨m, hm⟩ := hodk; exact ⟨m - 1, by omega⟩
    exact triple_rev ▸ hf.tri (by dsimp; omega) (by dsimp; omega) hev
  obtain ⟨x, hxE, ⟨hxn1, hxn2, hxn3⟩, hDx12 | hDx13⟩ := h3.exists_triad_of_triangle h4
    (hne (by dsimp; omega)) (hne (by dsimp; omega)) (hne (by dsimp; omega)) hTlast
    (hfail _ (hf.2.1 (Set.mem_range_self _))).1 (hfail _ (hf.2.1 (Set.mem_range_self _))).1
  · exfalso
    by_cases hxmem : x ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hxmem
      have hjlt : j.val < k - 3 := by
        have : j.val ≠ k - 1 := fun h ↦ hxn1 (congr_arg f (Fin.ext h))
        have : j.val ≠ k - 2 := fun h ↦ hxn2 (congr_arg f (Fin.ext h))
        have : j.val ≠ k - 3 := fun h ↦ hxn3 (congr_arg f (Fin.ext h)); omega
      rcases Nat.even_or_odd j.val with hevj | hodj
      · have : j.val + 2 < k - 2 := by
          obtain ⟨r, hr⟩ := hevj; obtain ⟨m, hm⟩ := hodk; omega
        exact not_inter_triples_emb hbin f
          (hf.tri (j := ⟨j.val + 1, by omega⟩) (l := ⟨j.val + 2, by omega⟩) rfl rfl hevj)
          (triple_rot ▸ triple_rot ▸ hDx12)
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      · obtain ⟨r, hr⟩ := hodj
        have hev : Even (j.val - 1) := ⟨r, by omega⟩
        exact not_inter_triples_emb hbin f
          (triple_swap12 ▸ hf.tri (i := ⟨j.val - 1, by omega⟩) (j := j)
            (l := ⟨j.val + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega) hev)
          (triple_rot ▸ triple_rot ▸ hDx12)
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    · exact hmax (snocEmb f x hxmem) (hf.snoc hxE hxmem
        (fun hev ↦ by obtain ⟨m, hm⟩ := hodk; obtain ⟨r, hr⟩ := hev; omega)
        (fun _ ↦ triple_swap12 ▸ hDx12))
  · have hev5 : Even (k - 5) := by obtain ⟨m, hm⟩ := hodk; exact ⟨m - 2, by omega⟩
    have hT5 : M.IsCircuit
        {f ⟨k - 3, by omega⟩, f ⟨k - 5, by omega⟩, f ⟨k - 4, by omega⟩} :=
      triple_rot ▸ triple_rot ▸ hf.tri (i := ⟨k - 5, by omega⟩) (j := ⟨k - 4, by omega⟩)
        (l := ⟨k - 3, by omega⟩) (by dsimp; omega) (by dsimp; omega) hev5
    rcases mem_pair_of_inter_triples hbin hT5 (triple_swap12 ▸ hDx13)
        (hne (by dsimp; omega)) (hne (by dsimp; omega)) with rfl | rfl
    · by_cases hk5eq : k = 5
      · subst hk5eq
        exact isGraphic_and_dual_of_fan5_wrap hbin h3 h4 f hf.2.1 (hf.tri rfl rfl ⟨0, rfl⟩)
          (hf.tri rfl rfl ⟨1, rfl⟩) (hf.triad rfl rfl ⟨0, rfl⟩) (triple_rev ▸ hDx13)
      · have hk7 : 7 ≤ k := by obtain ⟨m, hm⟩ := hodk; omega
        have hev7 : Even (k - 7) := by obtain ⟨m, hm⟩ := hodk; exact ⟨m - 3, by omega⟩
        exact (not_inter_triples_emb hbin f
          (triple_rot ▸ triple_rot ▸ hf.tri (i := ⟨k - 7, by omega⟩)
            (j := ⟨k - 6, by omega⟩) (l := ⟨k - 5, by omega⟩)
            (by dsimp; omega) (by dsimp; omega) hev7)
          (triple_rot ▸ triple_rot ▸ hDx13)
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).elim
    · have hod4 : Odd (k - 4) := by obtain ⟨m, hm⟩ := hodk; exact ⟨m - 2, by omega⟩
      exact (not_isCircuit_triple_pair_shared hbin.dual h3.dual
        (by simpa only [dual_ground] using h4)
        (hne (by dsimp; omega)) (hne (by dsimp; omega)) (hne (by dsimp; omega))
        (hf.triad (i := ⟨k - 4, by omega⟩) (j := ⟨k - 3, by omega⟩)
          (l := ⟨k - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega) hod4)
        (triple_rev ▸ hDx13)).elim

private lemma isGraphic_and_dual_of_exists_triangle [M.Finite] (hbin : M.IsBinary)
    (h3 : M.ThreeConnected) (h4 : 4 ≤ M.E.ncard)
    (hfail : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected)
    {T : Set α} (hT : M.IsCircuit T) (hT3 : T.ncard = 3) :
    M.IsGraphic ∧ M✶.IsGraphic := by
  classical
  have hex : ∃ d, ∃ k, ∃ f : Fin k ↪ α, IsAltFan M f ∧ M.E.ncard - k = d := by
    have hfinT : T.Finite := M.ground_finite.subset hT.subset_ground
    obtain ⟨a, haT⟩ := (ncard_pos hfinT).mp (by omega)
    have hT2 : (T \ {a}).ncard = 2 := by have := ncard_sdiff_singleton_add_one haT hfinT; omega
    obtain ⟨b, hbT⟩ :=
      (ncard_pos (hfinT.subset sdiff_subset)).mp (by omega : 0 < (T \ {a}).ncard)
    have hT1 : ((T \ {a}) \ {b}).ncard = 1 := by
      have := ncard_sdiff_singleton_add_one hbT (hfinT.subset sdiff_subset); omega
    obtain ⟨c, hcEq⟩ := ncard_eq_one.mp hT1
    have hcT : c ∈ (T \ {a}) \ {b} := hcEq ▸ mem_singleton c
    have hba : b ≠ a := hbT.2; have hca : c ≠ a := hcT.1.2; have hcb : c ≠ b := hcT.2
    have hTeq : T = {a, b, c} := (eq_of_subset_of_ncard_le
      (insert_subset haT (insert_subset hbT.1 (singleton_subset_iff.mpr hcT.1.1)))
      (by rw [hT3, ncard_insert_of_notMem (by simp [hba.symm, hca.symm]), ncard_pair hcb.symm])
      hfinT).symm
    let f0 : Fin 3 ↪ α := ⟨![a, b, c], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp at hij
      all_goals first
        | rfl | exact (hba hij).elim | exact (hba hij.symm).elim | exact (hca hij).elim
        | exact (hca hij.symm).elim | exact (hcb hij).elim | exact (hcb hij.symm).elim⟩
    refine ⟨M.E.ncard - 3, 3, f0, ⟨le_rfl, ?_, fun i hi _ ↦ ?_, fun i hi hod ↦ ?_⟩, rfl⟩
    · rintro _ ⟨j, rfl⟩; fin_cases j
      exacts [hT.subset_ground haT, hT.subset_ground hbT.1, hT.subset_ground hcT.1.1]
    · have hi0 : i = 0 := by omega
      subst hi0; change M.IsCircuit {a, b, c}; rwa [← hTeq]
    · have hi0 : i = 0 := by omega
      rw [hi0] at hod; exact (Nat.not_odd_zero hod).elim
  obtain ⟨k, f, hf, hkdef⟩ := Nat.find_spec hex
  have hmax : ∀ f' : Fin (k + 1) ↪ α, ¬ IsAltFan M f' := fun f' hf' ↦ by
    have h1 : (Set.range f).ncard = k := by
      rw [Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h2 : (Set.range f').ncard = k + 1 := by
      rw [Set.ncard_range_of_injective f'.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    have := h1 ▸ ncard_le_ncard hf.2.1 M.ground_finite
    have := h2 ▸ ncard_le_ncard hf'.2.1 M.ground_finite
    have := Nat.find_min' hex ⟨k + 1, f', hf', rfl⟩; omega
  have hk4 : 4 ≤ k := by
    by_contra hlt4; have hk3 : k = 3 := by have := hf.1; omega
    subst hk3
    have hT0 : M.IsCircuit {f 1, f 2, f 0} := triple_rot ▸ hf.tri rfl rfl ⟨0, rfl⟩
    obtain ⟨x, hxE, ⟨hx1, hx2, hx0⟩, hD12 | hD10⟩ := h3.exists_triad_of_triangle h4
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide)) hT0
      (hfail (f 1) (hf.2.1 (Set.mem_range_self 1))).1
      (hfail (f 2) (hf.2.1 (Set.mem_range_self 2))).1
    · have hxnot : x ∉ Set.range f := fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp_all
      exact hmax (snocEmb f x hxnot) (hf.snoc hxE hxnot (fun h ↦ by simp at h) (fun _ ↦ hD12))
    · let fr : Fin 3 ↪ α := (⟨![2, 1, 0], by decide⟩ : Fin 3 ↪ Fin 3).trans f
      have hfr : IsAltFan M fr := ⟨le_rfl,
        by rintro _ ⟨j, rfl⟩; exact hf.2.1 (Set.mem_range_self _),
        fun i hi _ ↦ by
          have hi0 : i = 0 := by omega
          subst hi0; change M.IsCircuit {f 2, f 1, f 0}
          exact triple_rev ▸ hf.tri rfl rfl ⟨0, rfl⟩,
        fun i hi hod ↦ by
          have hi0 : i = 0 := by omega
          rw [hi0] at hod; exact (Nat.not_odd_zero hod).elim⟩
      have hxnot : x ∉ Set.range fr := fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp_all [fr]
      exact hmax (snocEmb fr x hxnot) (hfr.snoc hxE hxnot (fun h ↦ by simp at h)
        (fun _ ↦ by change M.IsCocircuit {f 1, f 0, x}; exact hD10))
  rcases Nat.even_or_odd k with hevk | hodk
  · exact max_fan_even hbin h3 h4 hfail hk4 hevk f hf hmax
  · exact max_fan_odd hbin h3 h4 hfail hk4 hodk f hf hmax

/-- **Tutte's Binary Wheels Theorem**: every finite `3`-connected binary non-graphic matroid `M` on
at least `4` elements has an element `e ∈ M.E` such that `M ＼ {e}` or `M ／ {e}` is
`3`-connected. -/
theorem ThreeConnected.exists_delete_or_contract_threeConnected_of_not_isGraphic
    {α : Type*} {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary) (h3 : M.ThreeConnected) (h4 : 4 ≤ M.E.ncard)
    (hng : ¬ M.IsGraphic) :
    ∃ e ∈ M.E, (M ＼ {e}).ThreeConnected ∨ (M ／ {e}).ThreeConnected := by
  by_contra hfail; push Not at hfail
  obtain ⟨e, he⟩ := (ncard_pos M.ground_finite).mp (by omega : 0 < M.E.ncard)
  rcases h3.exists_triangle_or_triad_of_not_threeConnected h4 he (hfail e he).1 (hfail e he).2
    with ⟨T, hT, hT3, _⟩ | ⟨D, hD, hD3, _⟩
  · exact hng (isGraphic_and_dual_of_exists_triangle hbin h3 h4 hfail hT hT3).1
  · have hfail_dual : ∀ x ∈ M✶.E,
        ¬ (M✶ ＼ {x}).ThreeConnected ∧ ¬ (M✶ ／ {x}).ThreeConnected := by
      intro x hx; rw [dual_ground] at hx
      exact ⟨fun h ↦ (hfail x hx).2 (by rwa [← dual_contract, threeConnected_dual_iff] at h),
        fun h ↦ (hfail x hx).1 (by rwa [← dual_delete, threeConnected_dual_iff] at h)⟩
    have hdual := isGraphic_and_dual_of_exists_triangle hbin.dual h3.dual
      (by simpa only [dual_ground] using h4) hfail_dual hD hD3
    exact hng (by simpa only [dual_dual] using hdual.2)

end BinaryWheelsTheorem

end Matroid
