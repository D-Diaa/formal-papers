module

public import PaperLib.Algebra.Hyperstructure.NAry.BinaryBridge

import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-!
# Extending Binary Commutative Krasner Hyperrings to Krasner $(m, n)$-Hyperrings

This module provides the converse direction of the binary equivalence in
`PaperLib.Algebra.Hyperstructure.NAry.BinaryBridge`: every commutative binary Krasner hyperring
`(R, ⊕, 0, -, ·, 1)` induces a commutative unital Krasner `(m, n)`-hyperring for arbitrary arities
`m, n ≥ 2` by setting `haddN v := haddList (List.ofFn v)` and `mulN v := ∏ i : Fin n, v i`.
Taking binary slices recovers the original `HyperAdd.hadd` and `Mul.mul`.

## Main declarations
- `NAryHyperstructure.ofCommKrasnerHyperring`: constructs a `CommKrasnerNAryHyperring R m n` from
  any `CommKrasnerHyperring R` and `2 ≤ m`, `2 ≤ n`.
- `NAryHyperstructure.ofCommKrasnerHyperring_haddN`,
  `NAryHyperstructure.ofCommKrasnerHyperring_mulN`: evaluation formulas for the induced
  operations.
- `NAryHyperstructure.ofCommKrasnerHyperring_add2_mul2`: mutual-inverse recovery of the binary
  operations `HyperAdd.hadd` and `Mul.mul`.
-/

public section

namespace NAryHyperstructure

section FromBinary
variable {R : Type*} [CommKrasnerHyperring R]

private lemma haddList_append (l₁ l₂ : List R) :
    haddList (l₁ ++ l₂) = haddSet (haddList l₁) (haddList l₂) := by
  induction l₁ with
  | nil =>
    rw [List.nil_append, haddList_nil, haddSet_singleton_left]
    ext z; simp [mem_haddLeft_iff]
  | cons a xs ih =>
    rw [List.cons_append, Polygroup.haddList_cons, Polygroup.haddList_cons, ih,
      ← haddSet_singleton_left, ← haddSet_singleton_left, AddMartyHypergroup.haddSet_assoc]

private lemma haddList_nonempty (l : List R) : (haddList l).Nonempty := by
  induction l with
  | nil => exact ⟨0, Set.mem_singleton 0⟩
  | cons a xs ih =>
    rcases ih with ⟨y, hy⟩
    rcases Polygroup.hadd_nonempty a y with ⟨z, hz⟩
    rw [Polygroup.haddList_cons]
    exact ⟨z, mem_haddLeft_iff.mpr ⟨y, hy, hz⟩⟩

private lemma haddList_perm {l₁ l₂ : List R} (h : l₁.Perm l₂) : haddList l₁ = haddList l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [Polygroup.haddList_cons, Polygroup.haddList_cons, ih]
  | swap x y l =>
    rw [Polygroup.haddList_cons, Polygroup.haddList_cons, Polygroup.haddList_cons,
      Polygroup.haddList_cons, ← haddSet_singleton_left, ← haddSet_singleton_left,
      ← haddSet_singleton_left, ← haddSet_singleton_left, ← AddMartyHypergroup.haddSet_assoc,
      ← AddMartyHypergroup.haddSet_assoc, AddCanonicalHypergroup.haddSet_comm {y} {x}]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [CommKrasnerHyperring R] in
private lemma ofFn_eq_map_finRange {k : ℕ} (f : Fin k → R) :
    List.ofFn f = (List.finRange k).map f := by
  apply List.ext_getElem
  · simp
  · intro idx h1 h2; simp

private lemma haddList_ofFn_comp_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (x : Fin k → R) :
    haddList (List.ofFn (x ∘ σ)) = haddList (List.ofFn x) := by
  apply haddList_perm
  rw [ofFn_eq_map_finRange, ofFn_eq_map_finRange, ← List.map_map]
  exact List.Perm.map x (Equiv.Perm.map_finRange_perm σ)

private lemma haddList_ofFn_assocEval {m : ℕ} (x : Fin (2 * m - 1) → R) (i : Fin m) :
    NAryHyperop.assocEval (fun v : Fin m → R ↦ haddList (List.ofFn v)) x i =
      haddList (List.ofFn x) := by
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun hm0 ↦ by subst hm0; exact Fin.elim0 i)
  let L₁ : List R := List.ofFn (fun t : Fin i.1 ↦ x ⟨t.1, by omega⟩)
  let L₂ : List R := List.ofFn (NAryTuple.innerSlice x i)
  let L₃ : List R := List.ofFn (fun t : Fin (m - 1 - i.1) ↦ x ⟨i.1 + m + t.1, by omega⟩)
  have hsplit_x : List.ofFn x = L₁ ++ L₂ ++ L₃ := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_append, L₁, L₂, L₃]; omega
    · intro idx h1 h2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_ofFn,
        L₁, L₂, L₃]
      by_cases hlt1 : idx < i.1
      · have hlt12 : idx < i.1 + m := by omega
        simp only [hlt12, ↓reduceDIte, hlt1]
      · by_cases hlt2 : idx < i.1 + m
        · simp only [hlt2, ↓reduceDIte, hlt1, NAryTuple.innerSlice_apply]
          congr 1; exact Fin.ext (by simp; omega)
        · simp only [hlt2, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp; omega)
  have hsplit_outer : ∀ y : R, List.ofFn (NAryTuple.outerTuple x i y) = L₁ ++ [y] ++ L₃ := by
    intro y
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_append, List.length_singleton, L₁, L₃]; omega
    · intro idx h1 h2
      have hidx_m : idx < m := by simpa [List.length_ofFn] using h1
      simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_ofFn,
        List.length_singleton, L₁, L₃]
      by_cases hlt1 : idx < i.1
      · have hlt12 : idx < i.1 + 1 := by omega
        simp only [hlt12, ↓reduceDIte, hlt1]
        exact NAryTuple.outerTuple_of_lt x i y hlt1
      · by_cases heq : idx = i.1
        · have hlt12 : idx < i.1 + 1 := by omega
          have hidx0 : idx - i.1 = 0 := by omega
          simp only [hlt12, ↓reduceDIte, hlt1, hidx0, List.getElem_singleton]
          rw [show (⟨idx, hidx_m⟩ : Fin m) = i from Fin.ext heq, NAryTuple.outerTuple_self]
        · have hlt12 : ¬idx < i.1 + 1 := by omega
          have hgt : i.1 < (⟨idx, hidx_m⟩ : Fin m).1 := by simp; omega
          simp only [hlt12, ↓reduceDIte]
          rw [NAryTuple.outerTuple_of_gt x i y hgt]
          congr 1; exact Fin.ext (by simp; omega)
  ext z
  rw [NAryHyperop.mem_assocEval_iff, hsplit_x, haddList_append, haddList_append]
  simp only [hsplit_outer, haddList_append, haddList_singleton, mem_haddSet_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw, a, ⟨b, hb, c, hcw, hba⟩, d, hd, hzad⟩
    subst hcw
    exact ⟨a, ⟨b, hb, c, hw, hba⟩, d, hd, hzad⟩
  · rintro ⟨a, ⟨b, hb, w, hw, hba⟩, d, hd, hzad⟩
    exact ⟨w, hw, a, ⟨b, hb, w, rfl, hba⟩, d, hd, hzad⟩

private lemma haddList_ofFn_zero_single {m : ℕ} (hm : 2 ≤ m) (x : R) :
    haddList (List.ofFn (NAryTuple.single hm x 0)) = {x} := by
  have hcons : List.ofFn (NAryTuple.single hm x 0) = x :: List.replicate (m - 1) 0 := by
    apply List.ext_getElem
    · simp; omega
    · intro idx h1 h2
      cases idx with
      | zero => simp
      | succ j =>
        simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_replicate]
        exact NAryTuple.single_of_ne_zero hm x 0 (Nat.succ_ne_zero j)
  have hrep : ∀ k : ℕ, haddList (List.replicate k (0 : R)) = {0} := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, Polygroup.haddList_cons, ih]; simp
  rw [hcons, Polygroup.haddList_cons, hrep]; simp

private lemma haddList_ofFn_pair {m : ℕ} (hm : 2 ≤ m) (x y : R) :
    haddList (List.ofFn (NAryTuple.pair hm x y 0)) = HyperAdd.hadd x y := by
  have hcons : List.ofFn (NAryTuple.pair hm x y 0) = x :: y :: List.replicate (m - 2) 0 := by
    apply List.ext_getElem
    · simp; omega
    · intro idx h1 h2
      match idx with
      | 0 => simp
      | 1 => simp
      | j + 2 =>
        simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_replicate]
        have h2le : 2 ≤ (⟨j + 2, by simpa using h1⟩ : Fin m).1 := by simp
        exact NAryTuple.pair_of_two_le hm x y 0 h2le
  have hrep : ∀ k : ℕ, haddList (List.replicate k (0 : R)) = {0} := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, Polygroup.haddList_cons, ih]; simp
  rw [hcons, Polygroup.haddList_cons, Polygroup.haddList_cons, hrep]; simp

/-- Converse construction: every commutative binary Krasner hyperring `R` induces a commutative
unital Krasner `(m, n)`-hyperring structure for any `2 ≤ m` and `2 ≤ n` via finite hypersums
`haddList (List.ofFn v)` and finite products `∏ i : Fin n, v i`. -/
@[instance_reducible] def ofCommKrasnerHyperring {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    CommKrasnerNAryHyperring R m n := by
  let haddInst : HasNAryHyperAdd R m := ⟨fun v ↦ haddList (List.ofFn v)⟩
  let mulInst : HasNAryMul R n := ⟨fun v ↦ ∏ i : Fin n, v i⟩
  let hcanon : CanonicalNAryHypergroup R m :=
    @CanonicalNAryHypergroup.mkOfAxioms R m haddInst _ _ hm
      (NAryHyperop.isTotal_iff.mpr fun v ↦ haddList_nonempty _)
      (NAryHyperop.isAssoc_iff.mpr fun x i j ↦ by
        change NAryHyperop.assocEval (fun v : Fin m → R ↦ haddList (List.ofFn v)) x i =
          NAryHyperop.assocEval (fun v : Fin m → R ↦ haddList (List.ofFn v)) x j
        rw [haddList_ofFn_assocEval, haddList_ofFn_assocEval])
      (NAryHyperop.isComm_iff.mpr fun σ x ↦ haddList_ofFn_comp_perm σ x)
      (fun x ↦ haddList_ofFn_zero_single hm x)
      (fun x ↦ by
        change (0 : R) ∈ haddList (List.ofFn (NAryTuple.pair hm x (-x) 0))
        rw [haddList_ofFn_pair]
        exact Polygroup.zero_mem_hadd_neg x)
      (fun {x y} h ↦ by
        change (0 : R) ∈ haddList (List.ofFn (NAryTuple.pair hm x y 0)) at h
        rw [haddList_ofFn_pair] at h
        exact Polygroup.zero_mem_hadd_iff.mp h)
      (fun {x v} i hx ↦ by
        change x ∈ haddList (List.ofFn v) at hx
        change v i ∈ haddList (List.ofFn (Function.update (fun j ↦ -v j) i x))
        let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ i
        rw [← haddList_ofFn_comp_perm σ v] at hx
        rw [← haddList_ofFn_comp_perm σ]
        have hcons1 : List.ofFn (v ∘ σ) =
            v i :: List.ofFn (fun k : Fin (m - 1) ↦ v (σ ⟨k.1 + 1, by omega⟩)) := by
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 h2
            cases idx with
            | zero => simp [σ]
            | succ j => simp
        have hcons2 : List.ofFn (Function.update (fun j ↦ -v j) i x ∘ σ) =
            x :: List.ofFn (fun k : Fin (m - 1) ↦ -v (σ ⟨k.1 + 1, by omega⟩)) := by
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 h2
            cases idx with
            | zero => simp [σ]
            | succ j =>
              have hj_lt : j + 1 < m := by simpa using h1
              have hne : σ ⟨j + 1, hj_lt⟩ ≠ i := fun h ↦ by
                have hinj := σ.injective (h.trans (Equiv.swap_apply_left ⟨0, by omega⟩ i).symm)
                have hv := congrArg Fin.val hinj; simp at hv
              simp [hne]
        rw [hcons1, Polygroup.haddList_cons, mem_haddLeft_iff] at hx
        rcases hx with ⟨s, hs, hxs⟩
        rw [hcons2, Polygroup.haddList_cons, mem_haddLeft_iff]
        refine ⟨-s, ?_, (Polygroup.mem_hadd_rev hxs).1⟩
        have hmap : List.ofFn (fun k : Fin (m - 1) ↦ -v (σ ⟨k.1 + 1, by omega⟩)) =
            (List.ofFn (fun k : Fin (m - 1) ↦ v (σ ⟨k.1 + 1, by omega⟩))).map (- ·) := by
          rw [List.map_ofFn]; rfl
        rw [hmap, ← AddCanonicalHypergroup.image_neg_haddList]
        exact ⟨s, hs, rfl⟩)
  exact @CommKrasnerNAryHyperring.mkOfZeroSlot R m n hcanon mulInst _ hn
    (NAryOp.isAssoc_iff.mpr fun x i j ↦ by
      have hval : ∀ a : Fin n,
          (∏ k : Fin n, NAryTuple.outerTuple x a (∏ l : Fin n, NAryTuple.innerSlice x a l) k) =
            ∏ t : Fin (2 * n - 1), x t := fun a ↦ by
        let e : Fin (2 * n - 1) ≃ (Fin a.1 ⊕ Fin n) ⊕ Fin (n - 1 - a.1) :=
          { toFun := fun t ↦
              if h1 : t.1 < a.1 then Sum.inl (Sum.inl ⟨t.1, h1⟩)
              else if h2 : t.1 < a.1 + n then Sum.inl (Sum.inr ⟨t.1 - a.1, by omega⟩)
              else Sum.inr ⟨t.1 - (a.1 + n), by omega⟩
            invFun := fun
              | Sum.inl (Sum.inl k) => ⟨k.1, by omega⟩
              | Sum.inl (Sum.inr k) => ⟨a.1 + k.1, by omega⟩
              | Sum.inr k => ⟨a.1 + n + k.1, by omega⟩
            left_inv := fun t ↦ by
              by_cases h1 : t.1 < a.1
              · simp [h1]
              · by_cases h2 : t.1 < a.1 + n
                · simp only [h1, h2, ↓reduceDIte]; ext; simp; omega
                · simp only [h1, h2, ↓reduceDIte]; ext; simp; omega
            right_inv := fun s ↦ by
              rcases s with (k | k) | k
              · simp [k.isLt]
              · have h1 : ¬a.1 + k.1 < a.1 := by omega
                have h2 : a.1 + k.1 < a.1 + n := by omega
                simp [h1, h2]
              · have h1 : ¬a.1 + n + k.1 < a.1 := by omega
                have h2 : ¬a.1 + n + k.1 < a.1 + n := by omega
                simp [h1, h2] }
        let e' : Fin n ≃ (Fin a.1 ⊕ Unit) ⊕ Fin (n - 1 - a.1) :=
          { toFun := fun k ↦
              if h1 : k.1 < a.1 then Sum.inl (Sum.inl ⟨k.1, h1⟩)
              else if h2 : k.1 = a.1 then Sum.inl (Sum.inr ())
              else Sum.inr ⟨k.1 - a.1 - 1, by omega⟩
            invFun := fun
              | Sum.inl (Sum.inl k) => ⟨k.1, by omega⟩
              | Sum.inl (Sum.inr ()) => a
              | Sum.inr k => ⟨a.1 + 1 + k.1, by omega⟩
            left_inv := fun k ↦ by
              by_cases h1 : k.1 < a.1
              · simp [h1]
              · by_cases h2 : k.1 = a.1
                · simp [h2, Fin.ext_iff]
                · dsimp only; split_ifs; ext; simp; omega
            right_inv := fun s ↦ by
              rcases s with (k | ⟨⟩) | k
              · simp [k.isLt]
              · simp
              · have h1 : ¬a.1 + 1 + k.1 < a.1 := by omega
                have h2 : a.1 + 1 + k.1 ≠ a.1 := by omega
                dsimp only; split_ifs; congr 1; ext; simp; omega }
        rw [← Equiv.prod_comp e'.symm, ← Equiv.prod_comp e.symm]
        simp only [Fintype.prod_sum_type, Fintype.prod_unique, e, e', Equiv.coe_fn_symm_mk]
        congr 1
        · congr 1
          · apply Finset.prod_congr rfl; intro k _
            exact NAryTuple.outerTuple_of_lt x a _ k.isLt
          · rw [NAryTuple.outerTuple_self]
            apply Finset.prod_congr rfl; intro l _
            exact NAryTuple.innerSlice_apply x a l
        · apply Finset.prod_congr rfl; intro k _
          have hgt : a.1 < (⟨a.1 + 1 + k.1, by omega⟩ : Fin n).1 := by simp; omega
          rw [NAryTuple.outerTuple_of_gt x a _ hgt]
          congr 1; exact Fin.ext (by simp; omega)
      change (∏ k : Fin n, NAryTuple.outerTuple x i (∏ l : Fin n, NAryTuple.innerSlice x i l) k) =
        ∏ k : Fin n, NAryTuple.outerTuple x j (∏ l : Fin n, NAryTuple.innerSlice x j l) k
      rw [hval i, hval j])
    (NAryOp.isComm_iff.mpr fun σ x ↦ Equiv.prod_comp σ x)
    (fun a x ↦ by
      let i₀ : Fin n := ⟨0, by omega⟩
      let c : R := ∏ k ∈ Finset.univ.erase i₀, a k
      have hprod : ∀ y : R, (∏ k : Fin n, Function.update a i₀ y k) = y * c := fun y ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
        congr 1
        apply Finset.prod_congr rfl; intro k hk
        exact Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
      change (fun y ↦ ∏ k : Fin n, Function.update a i₀ y k) '' haddList (List.ofFn x) =
        haddList (List.ofFn fun j ↦ ∏ k : Fin n, Function.update a i₀ (x j) k)
      simp only [hprod]
      rw [NonUnitalKrasnerHyperring.image_mul_right_haddList, List.map_ofFn]
      rfl)
    (fun a ↦ by
      let i₀ : Fin n := ⟨0, by omega⟩
      change (∏ k : Fin n, Function.update a i₀ 0 k) = 0
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self,
        zero_mul])
    (fun x ↦ by
      let i₀ : Fin n := ⟨0, by omega⟩
      change (∏ k : Fin n, Function.update (fun _ ↦ (1 : R)) i₀ x k) = x
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
      have h1 : (∏ k ∈ Finset.univ.erase i₀, Function.update (fun _ ↦ (1 : R)) i₀ x k) = 1 := by
        apply Finset.prod_eq_one; intro k hk
        exact Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
      rw [h1, mul_one])

/-- Evaluation formula for `haddN` in `ofCommKrasnerHyperring`. -/
@[simp] theorem ofCommKrasnerHyperring_haddN {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (v : Fin m → R) :
    @HasNAryHyperAdd.haddN R m (ofCommKrasnerHyperring (R := R) hm hn).toHasNAryHyperAdd v =
      haddList (List.ofFn v) := by rfl

/-- Evaluation formula for `mulN` in `ofCommKrasnerHyperring`. -/
@[simp] theorem ofCommKrasnerHyperring_mulN {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (v : Fin n → R) :
    @HasNAryMul.mulN R n (ofCommKrasnerHyperring (R := R) hm hn).toHasNAryMul v =
      ∏ i : Fin n, v i := by rfl

/-- Mutual-inverse law (binary → `(m, n)`-ary → binary): the binary slices `add2` and `mul2` of
`ofCommKrasnerHyperring` recover the original `HyperAdd.hadd` and `Mul.mul`. -/
theorem ofCommKrasnerHyperring_add2_mul2 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (x y : R) :
    let _ := ofCommKrasnerHyperring (R := R) hm hn
    add2 (m := m) x y = HyperAdd.hadd x y ∧ mul2 (m := m) (n := n) x y = x * y := by
  let _ := ofCommKrasnerHyperring (R := R) hm hn
  refine ⟨?_, ?_⟩
  · rw [add2_def, ofCommKrasnerHyperring_haddN, haddList_ofFn_pair]
  · rw [mul2_def, ofCommKrasnerHyperring_mulN]
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have h10 : i₁ ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i₁⟩)]
    have hrest : (∏ k ∈ (Finset.univ.erase i₀).erase i₁, NAryTuple.pair hn x y 1 k) = 1 := by
      apply Finset.prod_eq_one; intro k hk
      have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hge : 2 ≤ k.1 := by
        have h0' : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have h1' : k.1 ≠ 1 := fun h ↦ hk1 (Fin.ext h)
        omega
      exact NAryTuple.pair_of_two_le hn x y 1 hge
    rw [hrest, mul_one]
    exact congrArg₂ (· * ·) (NAryTuple.pair_zero hn x y 1) (NAryTuple.pair_one hn x y 1)

end FromBinary

end NAryHyperstructure

end
