module

public import PaperLib.Computability.Complexity.BacktrackMemory
public import PaperLib.Computability.Complexity.LogWidthTuring

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith

/-!
# Prefix-Tree Ranking and Backtrack Child-Selection Primitives

Develops the prefix-extension decision problem `ExtProblem`, `EnumP` membership from tractable
prefix extension, base-`d` lexicographic ranking (`vecRank`), pure depth-first traversal operators
(`greedyExtend`, `findBacktrackLvl`, `backtrackNext`, `buildEnumSeq`), and the odd/even memory
machine primitives (`WorkState`, `ReadyLeafState`, `queryExt`, `findChildCode`) under standard Lean
axioms.

## Main definitions

* `PaperLib.Complexity.ExtProblem`: prefix-extension decision problem
  `{(a, u) | ∃ v ∈ A a, u <+: v}`.
* `PaperLib.Complexity.vecRank`, `PaperLib.Complexity.greedyExtend`,
  `PaperLib.Complexity.findBacktrackLvl`, `PaperLib.Complexity.backtrackNext`,
  `PaperLib.Complexity.buildEnumSeq`: base-`d` rank and pure lexicographic backtrack traversal.
* `PaperLib.Complexity.WorkState`, `PaperLib.Complexity.ReadyLeafState`,
  `PaperLib.Complexity.storeVecAt`, `PaperLib.Complexity.loadVecAt`,
  `PaperLib.Complexity.queryExt`, `PaperLib.Complexity.findChildCode`: machine invariants and
  prefix-extension query / child-scan routines.

## Main results

* `PaperLib.Complexity.mem_EnumP_of_ext_mem_P`: tractable prefix extension implies `A ∈ EnumP`.
* `PaperLib.Complexity.vecRank_lt_pow`, `PaperLib.Complexity.eq_of_vecRank_eq`,
  `PaperLib.Complexity.vecRank_lt_of_prefix_lt`, `PaperLib.Complexity.buildEnumSeq_spec`: rank
  monotonicity and completeness of `buildEnumSeq`.
* `PaperLib.Complexity.execWithin_queryExt`, `PaperLib.Complexity.execWithin_findChildCode`:
  bounded-time specifications for even-memory extension queries and child scanning.

## References

* R. C. Read and R. E. Tarjan, *Bounds on backtrack algorithms for listing cycles, paths, and
  spanning trees*, Networks **5**(3) (1975), 237–252, `doi:10.1002/net.1975.5.3.237`.
* Y. Strozecki, *Enumeration complexity and matroid decomposition*, PhD thesis, Université Paris
  Diderot – Paris 7 (2010).

## Tags

backtrack search, prefix extension, EnumP, lexicographic rank, word RAM
-/

public section

namespace PaperLib.Complexity

open Cslib
open Cslib.WordRAM
open Turing.MultiTapeTM


/-- The prefix-extension decision problem associated to a vector enumeration problem
`A : α → Set (List ℕ)`: an instance `(a, u)` belongs to `ExtProblem A` iff `u` is a prefix of some
solution `v ∈ A a`. -/
@[expose]
def ExtProblem {α : Type*} (A : α → Set (List ℕ)) : Set (α × List ℕ) :=
  {p | ∃ v ∈ A p.1, p.2 <+: v}

theorem mem_extProblem_iff {α : Type*} {A : α → Set (List ℕ)} {a : α} {u : List ℕ} :
    (a, u) ∈ ExtProblem A ↔ ∃ v ∈ A a, u <+: v :=
  Iff.rfl

/-- If solutions in `A a` are vectors of length `vecLen a` over `[0, domSize a)` with
polynomial-time, polynomially bounded `vecLen` and `domSize`, and `ExtProblem A ∈ P`, then
`A ∈ EnumP encIn (encList encNat)`. -/
theorem mem_EnumP_of_ext_mem_P {α : Type} {encIn : α ↪ List Bool}
    {A : α → Set (List ℕ)} {vecLen domSize : α → ℕ}
    (hsol : ∀ a v, v ∈ A a → v.length = vecLen a ∧ ∀ x ∈ v, x < domSize a)
    (hn_comp : ComputableInPolyTime vecLen encIn encNat)
    (hn_poly : PolyBounded (fun a ↦ (encIn a).length) vecLen)
    (hd_poly : PolyBounded (fun a ↦ (encIn a).length) domSize)
    (hext : ExtProblem A ∈ Cslib.Complexity.P (encPair encIn (encList encNat))) :
    A ∈ EnumP encIn (encList encNat) := by
  obtain ⟨c₁, d₁, hc₁⟩ := hn_poly.exists_le
  obtain ⟨c₂, d₂, hc₂⟩ := hd_poly.exists_le
  refine ⟨⟨fun m ↦ c₁ * (m + 1) ^ d₁ * (2 * (c₂ * (m + 1) ^ d₂) + 1), ?_, ?_⟩, ?_⟩
  · exact ((PolynomiallyBounded.const c₁).mul (PolynomiallyBounded.id.add (.const 1) |>.pow d₁)).mul
      (((PolynomiallyBounded.const 2).mul
        ((PolynomiallyBounded.const c₂).mul
          (PolynomiallyBounded.id.add (.const 1) |>.pow d₂))).add (.const 1))
  · intro a v hv
    obtain ⟨hlen, hdom⟩ := hsol a v hv
    have h1 := length_encList_encNat_le fun x hx ↦ (hdom x hx).le
    rw [hlen] at h1
    exact h1.trans (Nat.mul_le_mul (hc₁ a) (by have := hc₂ a; omega))
  · obtain ⟨f_ext, hf_ext, hf_iff⟩ := hext
    let encP := encPair encIn (encList encNat)
    have hlen_v : ComputableInPolyTime (fun q : α × List ℕ ↦ q.2.length) encP encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp
          (ComputableInPolyTime.snd encIn (encList encNat)))
    have hn_q : ComputableInPolyTime (fun q : α × List ℕ ↦ vecLen q.1) encP encNat :=
      hn_comp.comp (ComputableInPolyTime.fst encIn (encList encNat))
    let decMem : α × List ℕ → Bool := fun q ↦
      (decide (q.2.length ≤ vecLen q.1) && decide (vecLen q.1 ≤ q.2.length)) && f_ext q
    have hdec_poly : ComputableInPolyTime decMem encP encBool :=
      ((ComputableInPolyTime.binary_le' hlen_v hn_q).bool_and'
        (ComputableInPolyTime.binary_le' hn_q hlen_v)).bool_and' hf_ext
    refine ⟨decMem, hdec_poly, fun ⟨a, v⟩ ↦ ?_⟩
    simp only [Set.mem_ofPred, decMem, Bool.and_eq_true, decide_eq_true_eq, ← hf_iff,
      mem_extProblem_iff]
    constructor
    · intro hv
      obtain ⟨hlen, _⟩ := hsol a v hv
      exact ⟨⟨hlen.le, hlen.ge⟩, v, hv, List.prefix_refl v⟩
    · rintro ⟨⟨hle, hge⟩, w, hw, t, rfl⟩
      have hlen_w : (v ++ t).length = vecLen a := (hsol a (v ++ t) hw).1
      have htnil : t = [] := List.eq_nil_of_length_eq_zero (by simp at hlen_w; omega)
      simpa [htnil] using hw

/-! ### 2. Base-`d` Lexicographic Ranking and Pure Traversal Operators -/

/-- Base-`d` big-endian rank of a vector `v : List ℕ`, mapping `[0, d)^n` strictly monotonically
into `[0, d^n)`. -/
def vecRank (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * d ^ xs.length + vecRank d xs

@[simp]
theorem vecRank_nil (d : ℕ) : vecRank d [] = 0 := by
  rfl

@[simp]
theorem vecRank_cons (d x : ℕ) (xs : List ℕ) :
    vecRank d (x :: xs) = x * d ^ xs.length + vecRank d xs := by
  rfl

/-- When `1 ≤ d` and all entries of `v` lie in `[0, d)`, `vecRank d v < d ^ v.length`. -/
theorem vecRank_lt_pow {d : ℕ} (hd : 1 ≤ d) :
    ∀ {v : List ℕ}, (∀ x ∈ v, x < d) → vecRank d v < d ^ v.length
  | [], _ => by simp
  | x :: xs, hv => by
    have hx : x + 1 ≤ d := hv x List.mem_cons_self
    have hxs : vecRank d xs < d ^ xs.length :=
      vecRank_lt_pow hd fun y hy ↦ hv y (List.mem_cons_of_mem x hy)
    calc vecRank d (x :: xs) = x * d ^ xs.length + vecRank d xs := rfl
      _ < x * d ^ xs.length + d ^ xs.length := Nat.add_lt_add_left hxs _
      _ = (x + 1) * d ^ xs.length := by ring
      _ ≤ d * d ^ xs.length := Nat.mul_le_mul_right _ hx
      _ = d ^ (x :: xs).length := by simp [Nat.pow_succ']

/-- Equal-length `[0, d)`-vectors with equal `vecRank` are equal. -/
theorem eq_of_vecRank_eq {d : ℕ} :
    ∀ {u v : List ℕ}, u.length = v.length →
      (∀ x ∈ u, x < d) → (∀ x ∈ v, x < d) → vecRank d u = vecRank d v → u = v
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, hlen, hu, hv, hrank => by
    have hlen' : xs.length = ys.length := by simpa using hlen
    have hd : 1 ≤ d := by have := hu x List.mem_cons_self; omega
    have hr_xs : vecRank d xs < d ^ xs.length :=
      vecRank_lt_pow hd fun z hz ↦ hu z (List.mem_cons_of_mem x hz)
    have hr_ys : vecRank d ys < d ^ xs.length := by
      rw [hlen']
      exact vecRank_lt_pow hd fun z hz ↦ hv z (List.mem_cons_of_mem y hz)
    simp only [vecRank_cons, ← hlen'] at hrank
    have hxy : x = y := by
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · have h1 : (x + 1) * d ^ xs.length ≤ y * d ^ xs.length := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, one_mul] at h1; omega
      · rfl
      · have h1 : (y + 1) * d ^ xs.length ≤ x * d ^ xs.length := Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, one_mul] at h1; omega
    subst hxy
    exact congrArg (x :: ·) (eq_of_vecRank_eq hlen'
      (fun z hz ↦ hu z (List.mem_cons_of_mem x hz))
      (fun z hz ↦ hv z (List.mem_cons_of_mem x hz)) (by omega))

/-- If `u` and `v` have equal length over `[0, d)`, agree on the first `k` coordinates, and
`u[k] < v[k]`, then `vecRank d u < vecRank d v`. -/
theorem vecRank_lt_of_prefix_lt {d : ℕ} :
    ∀ {u v : List ℕ} {k : ℕ} (hku : k < u.length) (hlen : u.length = v.length),
      (∀ x ∈ u, x < d) → (∀ x ∈ v, x < d) →
      u.take k = v.take k → u[k]'hku < v[k]'(hlen ▸ hku) →
      vecRank d u < vecRank d v
  | [], _, _, hku, _, _, _, _, _ => absurd hku (Nat.not_lt_zero _)
  | x :: xs, [], _, _, hlen, _, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, 0, _, hlen, hu, _, _, hlt => by
    have hlen' : xs.length = ys.length := by simpa using hlen
    have hd : 1 ≤ d := by have := hu x List.mem_cons_self; omega
    have hr_xs : vecRank d xs < d ^ xs.length :=
      vecRank_lt_pow hd fun z hz ↦ hu z (List.mem_cons_of_mem x hz)
    simp only [List.getElem_cons_zero] at hlt
    have h1 : (x + 1) * d ^ xs.length ≤ y * d ^ xs.length := Nat.mul_le_mul_right _ hlt
    simp only [vecRank_cons, ← hlen']
    rw [Nat.add_mul, one_mul] at h1; omega
  | x :: xs, y :: ys, k + 1, hku, hlen, hu, hv, htake, hlt => by
    have hxy : x = y := by simpa using congrArg List.head? htake
    subst hxy
    have hlen' : xs.length = ys.length := by simpa using hlen
    have hku' : k < xs.length := by simpa using hku
    have hrec := vecRank_lt_of_prefix_lt hku' hlen'
      (fun z hz ↦ hu z (List.mem_cons_of_mem x hz))
      (fun z hz ↦ hv z (List.mem_cons_of_mem x hz))
      (by simpa using htake) (by simpa using hlt)
    simp only [vecRank_cons, ← hlen']
    omega

private theorem exists_first_diff {u v : List ℕ} (hlen : u.length = v.length) (hne : u ≠ v) :
    ∃ k : ℕ, ∃ hk : k < u.length, u.take k = v.take k ∧ u[k]'hk ≠ v[k]'(hlen ▸ hk) := by
  induction u generalizing v with
  | nil => cases v <;> [exact absurd rfl hne; simp at hlen]
  | cons x xs ih =>
    cases v with
    | nil => simp at hlen
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨k, hk, htake, hne_k⟩ := ih (by simpa using hlen) (fun h ↦ hne (congrArg _ h))
        exact ⟨k + 1, Nat.succ_lt_succ hk, by simp [htake], by simpa using hne_k⟩
      · exact ⟨0, Nat.zero_lt_succ _, rfl, by simpa using hxy⟩

private theorem prefix_lt_of_vecRank_lt {d : ℕ} {u v : List ℕ} (hlen : u.length = v.length)
    (hu : ∀ x ∈ u, x < d) (hv : ∀ x ∈ v, x < d) (hlt : vecRank d u < vecRank d v) :
    ∃ k : ℕ, ∃ hk : k < u.length, u.take k = v.take k ∧ u[k]'hk < v[k]'(hlen ▸ hk) := by
  have hne : u ≠ v := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
  obtain ⟨k, hk, htake, hne_k⟩ := exists_first_diff hlen hne
  rcases Nat.lt_or_gt_of_ne hne_k with hlt_k | hgt_k
  · exact ⟨k, hk, htake, hlt_k⟩
  · have hrev := vecRank_lt_of_prefix_lt (hlen ▸ hk) hlen.symm hv hu htake.symm hgt_k
    exact absurd hlt (Nat.not_lt.mpr hrev.le)

/-- Pure greedy leaf-completion operator: starting from `pref` of length `≤ n` with
`(a, pref) ∈ ExtProblem A`, appends the smallest extensible value `c < d` for `rem` steps. -/
noncomputable def greedyExtend {α : Type*} (A : α → Set (List ℕ)) (a : α) (n d : ℕ) :
    ℕ → List ℕ → List ℕ
  | 0, pref => pref
  | rem + 1, pref =>
    let _ := Classical.propDecidable
    match (List.range d).find? (fun c ↦ decide ((a, pref ++ [c]) ∈ ExtProblem A)) with
    | some c => greedyExtend A a n d rem (pref ++ [c])
    | none => pref

@[simp]
theorem greedyExtend_zero {α : Type*} (A : α → Set (List ℕ)) (a : α) (n d : ℕ) (pref : List ℕ) :
    greedyExtend A a n d 0 pref = pref := by
  rfl

theorem greedyExtend_succ_of_find_some {α : Type*} {A : α → Set (List ℕ)} {a : α} {n d rem c : ℕ}
    {pref : List ℕ} {inst : DecidablePred fun x ↦ (a, pref ++ [x]) ∈ ExtProblem A}
    (hfind : ((List.range d).find?
      fun x ↦ @decide ((a, pref ++ [x]) ∈ ExtProblem A) (inst x)) = some c) :
    greedyExtend A a n d (rem + 1) pref = greedyExtend A a n d rem (pref ++ [c]) := by
  have hfn : (fun x ↦ @decide ((a, pref ++ [x]) ∈ ExtProblem A) (Classical.propDecidable _)) =
      (fun x ↦ @decide ((a, pref ++ [x]) ∈ ExtProblem A) (inst x)) :=
    funext fun x ↦ congrArg (@decide _) (Subsingleton.elim _ _)
  dsimp only [greedyExtend]
  rw [hfn, hfind]

/-- Completeness and lexicographic minimality of `greedyExtend`. -/
theorem greedyExtend_spec {α : Type*} {A : α → Set (List ℕ)} {a : α} {n d : ℕ}
    (hsol : ∀ v ∈ A a, v.length = n ∧ ∀ x ∈ v, x < d) :
    ∀ (rem : ℕ) (pref : List ℕ),
      pref.length + rem = n →
      (∀ x ∈ pref, x < d) →
      (a, pref) ∈ ExtProblem A →
      let leaf := greedyExtend A a n d rem pref
      leaf ∈ A a ∧ pref <+: leaf ∧
        ∀ w ∈ A a, pref <+: w → vecRank d leaf ≤ vecRank d w := by
  classical
  intro rem
  induction rem with
  | zero =>
    intro pref _ _ ⟨v, hv, t, hvt⟩
    have hvlen := (hsol v hv).1
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hvt; simp at this; omega)
    subst ht0
    rw [List.append_nil] at hvt
    subst hvt
    refine ⟨hv, List.prefix_refl _, fun w hw ⟨s, hs⟩ ↦ ?_⟩
    subst hs
    have hslen := (hsol (pref ++ s) hw).1
    have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by simp at hslen; omega)
    simp [hs0]
  | succ rem ih =>
    intro pref hlen hpref_dom ⟨v, hv, hpref_v⟩
    obtain ⟨hv_len, hv_dom⟩ := hsol v hv
    have hlt_v : pref.length < v.length := by omega
    let c_wit := v[pref.length]'hlt_v
    have hc_wit_lt : c_wit < d := hv_dom c_wit (List.getElem_mem hlt_v)
    have hpref_c_v : pref ++ [c_wit] <+: v := by
      obtain ⟨rest, hrest⟩ := hpref_v
      cases rest with
      | nil => have := congrArg List.length hrest; simp at this; omega
      | cons r rs =>
        have hr : c_wit = r := by
          simp only [c_wit, ← hrest, List.getElem_append_right le_rfl, Nat.sub_self,
            List.getElem_cons_zero]
        rw [hr, ← hrest]
        exact ⟨rs, by simp [List.append_assoc]⟩
    have hex_find : ∃ x ∈ List.range d,
        (fun c ↦ decide ((a, pref ++ [c]) ∈ ExtProblem A)) x = true :=
      ⟨c_wit, List.mem_range.mpr hc_wit_lt, decide_eq_true ⟨v, hv, hpref_c_v⟩⟩
    cases hfind : (List.range d).find? (fun c ↦ decide ((a, pref ++ [c]) ∈ ExtProblem A)) with
    | none =>
      obtain ⟨x, hx1, hx2⟩ := hex_find
      exact absurd hx2 (by simpa using List.find?_eq_none.mp hfind x hx1)
    | some c =>
      have hc_lt : c < d := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hc_ext : (a, pref ++ [c]) ∈ ExtProblem A := by
        have hp := List.find?_some hfind
        exact of_decide_eq_true hp
      have hc_min : ∀ c' < c, (a, pref ++ [c']) ∉ ExtProblem A := by
        intro c' hc'
        obtain ⟨_, i, _, hget_i, hnone_before⟩ := List.find?_eq_some_iff_getElem.mp hfind
        have hi_eq : i = c := by simpa using hget_i
        subst hi_eq
        simpa using hnone_before c' hc'
      have hdom' : ∀ x ∈ pref ++ [c], x < d := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hpref_dom x hx
        · rw [List.mem_singleton.mp hx]; exact hc_lt
      obtain ⟨hleaf_mem, hleaf_pref, hleaf_min⟩ :=
        ih (pref ++ [c]) (by simp; omega) hdom' hc_ext
      dsimp only [greedyExtend]
      rw [hfind]
      refine ⟨hleaf_mem, (List.prefix_append pref [c]).trans hleaf_pref, fun w hw hpw ↦ ?_⟩
      obtain ⟨hw_len, hw_dom⟩ := hsol w hw
      obtain ⟨hleaf_len, hleaf_dom⟩ := hsol _ hleaf_mem
      have hlt_w : pref.length < w.length := by omega
      let cw := w[pref.length]'hlt_w
      have hcw_ext : (a, pref ++ [cw]) ∈ ExtProblem A := by
        obtain ⟨rest, hrest⟩ := hpw
        cases rest with
        | nil => have := congrArg List.length hrest; simp at this; omega
        | cons r rs =>
          have hr : cw = r := by
            simp only [cw, ← hrest, List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_cons_zero]
          exact ⟨w, hw, rs, by dsimp; rw [hr, List.append_assoc]; exact hrest⟩
      have hle_cw : c ≤ cw := by
        by_contra hlt'
        exact hc_min cw (by omega) hcw_ext
      rcases eq_or_lt_of_le hle_cw with rfl | hstrict
      · apply hleaf_min w hw
        obtain ⟨rest, hrest⟩ := hpw
        cases rest with
        | nil => have := congrArg List.length hrest; simp at this; omega
        | cons r rs =>
          have hr : cw = r := by
            simp only [cw, ← hrest, List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_cons_zero]
          exact ⟨rs, by rw [hr, List.append_assoc]; exact hrest⟩
      · have htake_leaf : (greedyExtend A a n d rem (pref ++ [c])).take pref.length = pref := by
          obtain ⟨t, ht⟩ := (List.prefix_append pref [c]).trans hleaf_pref
          rw [← ht, List.take_left]
        have htake_w : w.take pref.length = pref := by
          obtain ⟨t, ht⟩ := hpw
          rw [← ht, List.take_left]
        have hget_leaf : (greedyExtend A a n d rem (pref ++ [c]))[pref.length]'(by omega) = c := by
          obtain ⟨t, ht⟩ := hleaf_pref
          simp only [← ht, List.append_assoc, List.getElem_append_right le_rfl, Nat.sub_self,
            List.cons_append, List.getElem_cons_zero]
        exact (vecRank_lt_of_prefix_lt (k := pref.length) (by omega)
          (hleaf_len.trans hw_len.symm) hleaf_dom hw_dom
          (htake_leaf.trans htake_w.symm) (by rw [hget_leaf]; exact hstrict)).le

/-- Scan levels `k - 1` down to `0` for the largest level `ℓ < k` admitting an extensible value
`c ∈ (u[ℓ], d)`, choosing the smallest such `c`. -/
noncomputable def findBacktrackLvl {α : Type*} (A : α → Set (List ℕ)) (a : α) (d : ℕ)
    (u : List ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => none
  | ℓ + 1 =>
    let _ := Classical.propDecidable
    if hℓ : ℓ < u.length then
      let candList := (List.range (d - (u[ℓ] + 1))).map (u[ℓ] + 1 + ·)
      match candList.find? fun c ↦ decide ((a, u.take ℓ ++ [c]) ∈ ExtProblem A) with
      | some c => some (ℓ, c)
      | none => findBacktrackLvl A a d u ℓ
    else findBacktrackLvl A a d u ℓ

@[simp]
theorem findBacktrackLvl_zero {α : Type*} (A : α → Set (List ℕ)) (a : α) (d : ℕ) (u : List ℕ) :
    findBacktrackLvl A a d u 0 = none := by
  rfl

theorem findBacktrackLvl_succ_of_lt {α : Type*} {A : α → Set (List ℕ)} {a : α} {d ℓ : ℕ}
    {u : List ℕ} (hℓ : ℓ < u.length)
    [inst : DecidablePred fun c ↦ (a, u.take ℓ ++ [c]) ∈ ExtProblem A] :
    findBacktrackLvl A a d u (ℓ + 1) =
      match ((List.range (d - (u[ℓ] + 1))).map (u[ℓ] + 1 + ·)).find?
        (fun c ↦ decide ((a, u.take ℓ ++ [c]) ∈ ExtProblem A)) with
      | some c => some (ℓ, c)
      | none => findBacktrackLvl A a d u ℓ := by
  have hfn : (fun c ↦ @decide ((a, u.take ℓ ++ [c]) ∈ ExtProblem A) (Classical.propDecidable _)) =
      (fun c ↦ @decide ((a, u.take ℓ ++ [c]) ∈ ExtProblem A) (inst c)) :=
    funext fun c ↦ congrArg (@decide _) (Subsingleton.elim _ _)
  dsimp only [findBacktrackLvl]
  simp only [hℓ, ↓reduceDIte, hfn]
  rfl

/-- Specification of `findBacktrackLvl`: locates the deepest extensible level and least child. -/
theorem findBacktrackLvl_spec {α : Type*} {A : α → Set (List ℕ)} {a : α} {d : ℕ}
    {u : List ℕ} :
    ∀ (k : ℕ) (hk : k ≤ u.length),
      match findBacktrackLvl A a d u k with
      | none => ∀ ℓ (hℓ : ℓ < k), ∀ c, u[ℓ]'(hℓ.trans_le hk) < c → c < d →
          (a, u.take ℓ ++ [c]) ∉ ExtProblem A
      | some (ℓ, c) =>
        ∃ hℓ : ℓ < k,
          u[ℓ]'(hℓ.trans_le hk) < c ∧ c < d ∧
          (a, u.take ℓ ++ [c]) ∈ ExtProblem A ∧
          (∀ c', u[ℓ]'(hℓ.trans_le hk) < c' → c' < c →
            (a, u.take ℓ ++ [c']) ∉ ExtProblem A) ∧
          (∀ ℓ' (_ : ℓ < ℓ') (hℓ'k : ℓ' < k), ∀ c',
            u[ℓ']'(hℓ'k.trans_le hk) < c' → c' < d →
            (a, u.take ℓ' ++ [c']) ∉ ExtProblem A) := by
  classical
  intro k
  induction k with
  | zero => intro _ ℓ hℓ; exact absurd hℓ (Nat.not_lt_zero _)
  | succ ℓ₀ ih =>
    intro hk
    have hℓ₀ : ℓ₀ < u.length := hk
    dsimp only [findBacktrackLvl]
    simp only [hℓ₀, ↓reduceDIte]
    set u0 := u[ℓ₀]'hℓ₀
    let candList := (List.range (d - (u0 + 1))).map (u0 + 1 + ·)
    cases hfind : candList.find? fun c ↦ decide ((a, u.take ℓ₀ ++ [c]) ∈ ExtProblem A) with
    | some c =>
      obtain ⟨_, idx, hidx_lt, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hfind
      have hlen_c : candList.length = d - (u0 + 1) := by simp [candList]
      have hc_eq : u0 + 1 + idx = c := by simpa [candList] using hget
      have hc_ext : (a, u.take ℓ₀ ++ [c]) ∈ ExtProblem A := by
        have hp := List.find?_some hfind
        exact of_decide_eq_true hp
      refine ⟨Nat.lt_succ_self ℓ₀, by omega, by omega,
        hc_ext, ?_, fun _ h1 h2 ↦ by omega⟩
      intro c' hc'_lo hc'_hi
      let j := c' - (u0 + 1)
      have hj : j < idx := by omega
      have hget_j : candList[j]'(by omega) = c' := by simp [candList, j]; omega
      simpa [hget_j] using hbefore j hj
    | none =>
      have hnone_top : ∀ c, u0 < c → c < d → (a, u.take ℓ₀ ++ [c]) ∉ ExtProblem A := by
        intro c hlo hhi hext_c
        rw [List.find?_eq_none] at hfind
        have hmem : c ∈ candList :=
          List.mem_map.mpr ⟨c - (u0 + 1), List.mem_range.mpr (by omega), by omega⟩
        exact absurd (decide_eq_true hext_c) (hfind c hmem)
      have hrec := ih (Nat.le_of_lt hk)
      cases hres : findBacktrackLvl A a d u ℓ₀ with
      | none =>
        rw [hres] at hrec
        intro ℓ hℓ c hlo hhi
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hℓ) with rfl | hlt
        · exact hnone_top c hlo hhi
        · exact hrec ℓ hlt c hlo hhi
      | some pair =>
        rcases pair with ⟨ℓ, c⟩
        rw [hres] at hrec
        obtain ⟨hℓ_lt, hlo, hhi, hext_c, hmin_c, habove⟩ := hrec
        refine ⟨Nat.lt_succ_of_lt hℓ_lt, hlo, hhi, hext_c, hmin_c, ?_⟩
        intro ℓ' hℓ_ℓ' hℓ'_succ c' hc'_lo hc'_hi
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hℓ'_succ) with rfl | hlt
        · exact hnone_top c' hc'_lo hc'_hi
        · exact habove ℓ' hℓ_ℓ' hlt c' hc'_lo hc'_hi

/-- Pure backtracking step from a solution `u` to the immediate `vecRank`-successor in `A a` (or
`none` if `u` is maximal). -/
noncomputable def backtrackNext {α : Type*} (A : α → Set (List ℕ)) (a : α) (n d : ℕ)
    (u : List ℕ) : Option (List ℕ) :=
  match findBacktrackLvl A a d u n with
  | none => none
  | some (ℓ, c) => some (greedyExtend A a n d (n - (ℓ + 1)) (u.take ℓ ++ [c]))

theorem backtrackNext_of_find_none {α : Type*} {A : α → Set (List ℕ)} {a : α} {n d : ℕ}
    {u : List ℕ} (h : findBacktrackLvl A a d u n = none) :
    backtrackNext A a n d u = none := by
  unfold backtrackNext; rw [h]

theorem backtrackNext_of_find_some {α : Type*} {A : α → Set (List ℕ)} {a : α} {n d ℓ c : ℕ}
    {u : List ℕ} (h : findBacktrackLvl A a d u n = some (ℓ, c)) :
    backtrackNext A a n d u = some (greedyExtend A a n d (n - (ℓ + 1)) (u.take ℓ ++ [c])) := by
  unfold backtrackNext; rw [h]

/-- Specification of `backtrackNext`: steps to the immediate `vecRank`-successor in `A a`. -/
theorem backtrackNext_spec {α : Type*} {A : α → Set (List ℕ)} {a : α} {n d : ℕ}
    (hsol : ∀ v ∈ A a, v.length = n ∧ ∀ x ∈ v, x < d)
    {u : List ℕ} (hu : u ∈ A a) :
    match backtrackNext A a n d u with
    | none => ∀ w ∈ A a, vecRank d w ≤ vecRank d u
    | some u' =>
      u' ∈ A a ∧ vecRank d u < vecRank d u' ∧
        ∀ w ∈ A a, vecRank d u < vecRank d w → vecRank d u' ≤ vecRank d w := by
  obtain ⟨hu_len, hu_dom⟩ := hsol u hu
  have hf := findBacktrackLvl_spec (A := A) (a := a) (d := d) (u := u) n hu_len.symm.le
  unfold backtrackNext
  cases hres : findBacktrackLvl A a d u n with
  | none =>
    rw [hres] at hf
    intro w hw
    obtain ⟨hw_len, hw_dom⟩ := hsol w hw
    by_contra hgt
    obtain ⟨ℓ, hℓ_u, htake, hlt_ℓ⟩ :=
      prefix_lt_of_vecRank_lt (hu_len.trans hw_len.symm) hu_dom hw_dom (by omega)
    have hℓ_n : ℓ < n := hu_len ▸ hℓ_u
    have hw_ext : (a, u.take ℓ ++ [w[ℓ]'(hw_len ▸ hℓ_n)]) ∈ ExtProblem A := by
      refine ⟨w, hw, ?_⟩
      rw [htake]
      exact ⟨w.drop (ℓ + 1), by simp⟩
    exact hf ℓ hℓ_n (w[ℓ]'(hw_len ▸ hℓ_n)) hlt_ℓ (hw_dom _ (List.getElem_mem _)) hw_ext
  | some pair =>
    rcases pair with ⟨ℓ, c⟩
    rw [hres] at hf
    obtain ⟨hℓ_n, hlo, hhi, hext_c, hmin_c, habove⟩ := hf
    have hpref_len : (u.take ℓ ++ [c]).length + (n - (ℓ + 1)) = n := by
      simp [List.length_take_of_le (hu_len ▸ hℓ_n.le)]; omega
    have hpref_dom : ∀ x ∈ u.take ℓ ++ [c], x < d := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hu_dom x (List.mem_of_mem_take hx)
      · rw [List.mem_singleton.mp hx]; exact hhi
    obtain ⟨hu'_mem, hu'_pref, hu'_min⟩ :=
      greedyExtend_spec hsol (n - (ℓ + 1)) (u.take ℓ ++ [c]) hpref_len hpref_dom hext_c
    obtain ⟨hu'_len, hu'_dom⟩ := hsol _ hu'_mem
    set u' := greedyExtend A a n d (n - (ℓ + 1)) (u.take ℓ ++ [c])
    have hu'_take : u'.take ℓ = u.take ℓ := by
      obtain ⟨rest, hrest⟩ := hu'_pref
      have hlen_t : (u.take ℓ).length = ℓ := List.length_take_of_le (hu_len ▸ hℓ_n.le)
      rw [← hrest, List.append_assoc, List.take_append_of_le_length hlen_t.ge]
      exact List.take_of_length_le hlen_t.le
    have hu'_at_ℓ : u'[ℓ]'(hu'_len ▸ hℓ_n) = c := by
      obtain ⟨rest, hrest⟩ := hu'_pref
      have hlen_t : (u.take ℓ).length = ℓ := List.length_take_of_le (hu_len ▸ hℓ_n.le)
      have hget : (u.take ℓ ++ ([c] ++ rest))[ℓ]'(by simp [hlen_t]) = c := by
        rw [List.getElem_append_right hlen_t.le]
        simp [hlen_t]
      simpa [← hrest, List.append_assoc] using hget
    have hrank_lt : vecRank d u < vecRank d u' :=
      vecRank_lt_of_prefix_lt (hu_len ▸ hℓ_n) (hu_len.trans hu'_len.symm) hu_dom hu'_dom
        hu'_take.symm (by rw [hu'_at_ℓ]; exact hlo)
    refine ⟨hu'_mem, hrank_lt, fun w hw hlt_w ↦ ?_⟩
    obtain ⟨hw_len, hw_dom⟩ := hsol w hw
    obtain ⟨k, hk_u, htake_uw, hlt_k⟩ :=
      prefix_lt_of_vecRank_lt (hu_len.trans hw_len.symm) hu_dom hw_dom hlt_w
    have hk_n : k < n := hu_len ▸ hk_u
    have hw_ext_k : (a, u.take k ++ [w[k]'(hw_len ▸ hk_n)]) ∈ ExtProblem A := by
      refine ⟨w, hw, ?_⟩
      rw [htake_uw]
      exact ⟨w.drop (k + 1), by simp⟩
    have hk_le_ℓ : k ≤ ℓ := by
      by_contra hgt
      exact habove k (by omega) hk_n (w[k]'(hw_len ▸ hk_n)) hlt_k
        (hw_dom _ (List.getElem_mem _)) hw_ext_k
    rcases lt_or_eq_of_le hk_le_ℓ with hk_lt | rfl
    · have hu'_take_k : u'.take k = w.take k := by
        have h1 : (u'.take ℓ).take k = (u.take ℓ).take k := congrArg (List.take k) hu'_take
        simp only [List.take_take, Nat.min_eq_left hk_lt.le] at h1
        exact h1.trans htake_uw
      have hu'_at_k : u'[k]'(hu'_len ▸ hk_n) = u[k]'hk_u := by
        have hget1 :
            (u'.take ℓ)[k]'(by
              rw [hu'_take, List.length_take_of_le (hu_len ▸ hℓ_n.le)]; exact hk_lt) =
            (u.take ℓ)[k]'(by
              rw [List.length_take_of_le (hu_len ▸ hℓ_n.le)]; exact hk_lt) := by
          simp only [hu'_take]
        simpa using hget1
      exact (vecRank_lt_of_prefix_lt (hu'_len ▸ hk_n) (hu'_len.trans hw_len.symm) hu'_dom hw_dom
        hu'_take_k (by rw [hu'_at_k]; exact hlt_k)).le
    · have hc_le_wk : c ≤ w[k]'(hw_len ▸ hk_n) := by
        by_contra hlt_wk
        exact hmin_c (w[k]'(hw_len ▸ hk_n)) hlt_k (by omega) hw_ext_k
      rcases eq_or_lt_of_le hc_le_wk with rfl | hc_lt_wk
      · apply hu'_min w hw
        rw [htake_uw]
        exact ⟨w.drop (k + 1), by simp⟩
      · exact (vecRank_lt_of_prefix_lt (hu'_len ▸ hk_n) (hu'_len.trans hw_len.symm) hu'_dom hw_dom
          (hu'_take.trans htake_uw) (by rw [hu'_at_ℓ]; exact hc_lt_wk)).le

/-- Fuel-bounded enumeration sequence stepping repeatedly via `backtrackNext`. -/
@[expose]
noncomputable def buildEnumSeq {α : Type*} (A : α → Set (List ℕ)) (a : α) (n d : ℕ) :
    ℕ → List ℕ → List (List ℕ)
  | 0, u => [u]
  | fuel + 1, u =>
    match backtrackNext A a n d u with
    | none => [u]
    | some u' => u :: buildEnumSeq A a n d fuel u'

/-- Completeness, strict ordering, and duplicate-freedom of `buildEnumSeq`. -/
theorem buildEnumSeq_spec {α : Type*} {A : α → Set (List ℕ)} {a : α} {n d : ℕ}
    (hsol : ∀ v ∈ A a, v.length = n ∧ ∀ x ∈ v, x < d) :
    ∀ (fuel : ℕ) (u : List ℕ) (_ : u ∈ A a),
      (max d 1) ^ n - vecRank d u ≤ fuel →
      let seq := buildEnumSeq A a n d fuel u
      ∃ hpos : 0 < seq.length,
        seq[0]'hpos = u ∧
        (∀ i (hi : i < seq.length), seq[i] ∈ A a) ∧
        (∀ i (hi : i + 1 < seq.length),
          backtrackNext A a n d (seq[i]'(by omega)) = some (seq[i + 1]'hi)) ∧
        backtrackNext A a n d (seq.getLast (List.ne_nil_of_length_pos hpos)) = none ∧
        seq.Nodup ∧
        (∀ w, w ∈ seq ↔ w ∈ A a ∧ vecRank d u ≤ vecRank d w) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hu hfuel
    obtain ⟨hu_len, hu_dom⟩ := hsol u hu
    have hmax : ∀ w ∈ A a, vecRank d w ≤ vecRank d u := by
      intro w hw
      obtain ⟨hw_len, hw_dom⟩ := hsol w hw
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hw0 : w = [] := List.eq_nil_of_length_eq_zero hw_len
        have hu0 : u = [] := List.eq_nil_of_length_eq_zero hu_len
        simp [hw0, hu0]
      · have hd1 : 1 ≤ d := by
          have := hu_dom (u[0]'(by omega)) (List.getElem_mem _); omega
        have hmax_eq : max d 1 = d := Nat.max_eq_left hd1
        rw [hmax_eq] at hfuel
        have hr_u : vecRank d u < d ^ n := hu_len ▸ vecRank_lt_pow hd1 hu_dom
        omega
    have hbn : backtrackNext A a n d u = none := by
      have hs := backtrackNext_spec hsol hu
      cases h : backtrackNext A a n d u with
      | none => rfl
      | some u' =>
        rw [h] at hs
        have := hmax u' hs.1
        omega
    dsimp only [buildEnumSeq]
    refine ⟨by simp, rfl,
      fun i hi ↦ by
        have hi0 : i = 0 := by simpa using hi
        subst hi0; exact hu,
      fun i hi ↦ absurd hi (by simp), by simpa using hbn, List.nodup_singleton u, fun w ↦ ?_⟩
    simp only [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨hu, le_rfl⟩
    · rintro ⟨hw, hge⟩
      have hle := hmax w hw
      exact eq_of_vecRank_eq ((hsol w hw).1.trans hu_len.symm) (hsol w hw).2 hu_dom (by omega)
  | succ fuel ih =>
    intro u hu hfuel
    obtain ⟨hu_len, hu_dom⟩ := hsol u hu
    have hs := backtrackNext_spec hsol hu
    cases hbn : backtrackNext A a n d u with
    | none =>
      rw [hbn] at hs
      simp only [buildEnumSeq, hbn]
      refine ⟨by simp, rfl,
        fun i hi ↦ by
          have hi0 : i = 0 := by simpa using hi
          subst hi0; exact hu,
        fun i hi ↦ absurd hi (by simp), by simpa using hbn, List.nodup_singleton u, fun w ↦ ?_⟩
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨hu, le_rfl⟩
      · rintro ⟨hw, hge⟩
        have hle := hs w hw
        exact eq_of_vecRank_eq ((hsol w hw).1.trans hu_len.symm) (hsol w hw).2 hu_dom (by omega)
    | some u' =>
      rw [hbn] at hs
      simp only [buildEnumSeq, hbn]
      obtain ⟨hu'_mem, hlt_rank, hnext_min⟩ := hs
      obtain ⟨hu'_len, _⟩ := hsol u' hu'_mem
      have hfuel' : (max d 1) ^ n - vecRank d u' ≤ fuel := by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · have hu0 : u = [] := List.eq_nil_of_length_eq_zero hu_len
          have hu'0 : u' = [] := List.eq_nil_of_length_eq_zero hu'_len
          simp [hu0, hu'0] at hlt_rank
        · have hd1 : 1 ≤ d := by
            have := hu_dom (u[0]'(by omega)) (List.getElem_mem _); omega
          have hr_u : vecRank d u < (max d 1) ^ n := by
            rw [Nat.max_eq_left hd1]; exact hu_len ▸ vecRank_lt_pow hd1 hu_dom
          omega
      obtain ⟨hlen_pos, h0_rest, hmem_all, hsteps, hlast, hnodup, hiff⟩ := ih u' hu'_mem hfuel'
      set rest := buildEnumSeq A a n d fuel u'
      have hrest_ne : rest ≠ [] := List.ne_nil_of_length_pos hlen_pos
      refine ⟨by simp, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact hu
        | succ j => exact hmem_all j (by simpa using hi)
      · intro i hi
        cases i with
        | zero => simpa [h0_rest] using hbn
        | succ j => exact hsteps j (by simpa using hi)
      · rw [List.getLast_cons hrest_ne]
        exact hlast
      · refine List.nodup_cons.mpr ⟨?_, hnodup⟩
        intro hu_in_rest
        have := (hiff u).mp hu_in_rest
        omega
      · intro w
        rw [List.mem_cons, hiff]
        constructor
        · rintro (rfl | ⟨hw, hge'⟩)
          · exact ⟨hu, le_rfl⟩
          · exact ⟨hw, hlt_rank.le.trans hge'⟩
        · rintro ⟨hw, hge⟩
          rcases eq_or_lt_of_le hge with h_eq | h_gt
          · left
            exact eq_of_vecRank_eq ((hsol w hw).1.trans hu_len.symm)
              (hsol w hw).2 hu_dom h_eq.symm
          · right
            exact ⟨hw, hnext_min w hw h_gt⟩

/-! ### 3. Iterative WordRAM Backtrack Search and Membership in `DelayP` -/

/-- Odd-memory input/prefix invariant with clean even memory cells for subroutine calls. -/
structure WorkState {s : ℕ} (orig : List Bool) (n d clrExt : ℕ)
    (x : Data (s + 21)) : Prop where
  hz : x.regs (btZ s) = 0
  ho : x.regs (btOne s) = 1
  htwo : x.regs (btTwo s) = 2
  hL0 : x.regs (btL0 s) = orig.length
  hN : x.regs (btN s) = n
  hD : x.regs (btD s) = d
  hClr : x.regs (btClearExt s) = clrExt
  hOut : x.regs (btOutPtr s) = 2 * (orig.length + n + 4)
  horig : ∀ i (hi : i < orig.length), x.mem (2 * (i + 1) + 1) = orig[i].toNat
  heven : ∀ k, x.mem (2 * k) = 0
  hhi_odd : ∀ k, orig.length + n + 2 ≤ k → x.mem (2 * k + 1) = 0

/-- Ready-to-emit leaf state with formatted contiguous output slice at `[btOutPtr .. +btOutLen)`. -/
structure ReadyLeafState {s : ℕ} (orig : List Bool) (n d clrExt : ℕ)
    (u : List ℕ) (x : Data (s + 21)) : Prop where
  hz : x.regs (btZ s) = 0
  ho : x.regs (btOne s) = 1
  htwo : x.regs (btTwo s) = 2
  hL0 : x.regs (btL0 s) = orig.length
  hN : x.regs (btN s) = n
  hD : x.regs (btD s) = d
  hClr : x.regs (btClearExt s) = clrExt
  hOut : x.regs (btOutPtr s) = 2 * (orig.length + n + 4)
  hCont : x.regs (btCont s) = 1
  hOutLen : x.regs (btOutLen s) = (encList encNat u).length
  hSlice : readSlice x.mem (x.regs (btOutPtr s)) (x.regs (btOutLen s)) =
    (encList encNat u).map Bool.toNat
  horig : ∀ i (hi : i < orig.length), x.mem (2 * (i + 1) + 1) = orig[i].toNat
  hu_mem : ∀ j (hj : j < u.length), x.mem (2 * (orig.length + 2 + j) + 1) = u[j]
  heven_lo : ∀ k, 2 * k < 2 * (orig.length + n + 4) → x.mem (2 * k) = 0
  hhi_odd_lo : ∀ k, orig.length + n + 2 ≤ k → 2 * k + 1 < 2 * (orig.length + n + 4) →
    x.mem (2 * k + 1) = 0
  habove : ∀ a, 2 * (orig.length + n + 4) + (encList encNat u).length ≤ a → x.mem a = 0

/-- Write `regs valReg` into odd prefix slot `2 * (L₀ + 2 + regs idxReg) + 1`. -/
def storeVecAt (s : ℕ) (idxReg valReg : Fin (s + 21)) : Code .arithmetic (s + 21) :=
  .seq (arithAdd (btScr s) (btL0 s) (btTwo s)) <|
  .seq (arithAdd (btScr s) (btScr s) idxReg) <|
  .seq (arithAdd (btScr s) (btScr s) (btScr s)) <|
  .seq (arithAdd (btScr s) (btScr s) (btOne s)) <|
  arithStore (btScr s) valReg

/-- Read odd prefix slot `2 * (L₀ + 2 + regs idxReg) + 1` into `dst`. -/
def loadVecAt (s : ℕ) (dst idxReg : Fin (s + 21)) : Code .arithmetic (s + 21) :=
  .seq (arithAdd (btScr s) (btL0 s) (btTwo s)) <|
  .seq (arithAdd (btScr s) (btScr s) idxReg) <|
  .seq (arithAdd (btScr s) (btScr s) (btScr s)) <|
  .seq (arithAdd (btScr s) (btScr s) (btOne s)) <|
  arithLoad dst (btScr s)

/-- `storeVecAt` is randomization-free. -/
theorem isRandFree_storeVecAt (s : ℕ) (idxReg valReg : Fin (s + 21)) :
    (storeVecAt s idxReg valReg).IsRandFree :=
  ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- `loadVecAt` is randomization-free. -/
theorem isRandFree_loadVecAt (s : ℕ) (dst idxReg : Fin (s + 21)) :
    (loadVecAt s dst idxReg).IsRandFree :=
  ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- Bounded-time specification of `storeVecAt` preserving `WorkState`. -/
theorem execWithin_storeVecAt {s w : ℕ} (idxReg valReg : Fin (s + 21))
    (hidx_scr : idxReg ≠ btScr s) (hval_scr : valReg ≠ btScr s)
    {orig : List Bool} {n d clrExt : ℕ} {x : Data (s + 21)}
    (hwk : WorkState orig n d clrExt x) (hidx_lt : x.regs idxReg < n)
    (hfit : Fits w (2 * (orig.length + n + 4))) :
    ∃ y, ExecWithin w (storeVecAt s idxReg valReg) x y 5 ∧
      WorkState orig n d clrExt y ∧
      (∀ r, r ≠ btScr s → y.regs r = x.regs r) ∧
      y.mem (2 * (orig.length + 2 + x.regs idxReg) + 1) = x.regs valReg ∧
      (∀ a, a ≠ 2 * (orig.length + 2 + x.regs idxReg) + 1 → y.mem a = x.mem a) := by
  set L₀ := orig.length
  set idx := x.regs idxReg
  have hf1 : Fits w (x.regs (btL0 s) + x.regs (btTwo s)) := by
    rw [hwk.hL0, hwk.htwo]; exact hfit.of_le (by omega)
  let x₁ := x.set (btScr s) (x.regs (btL0 s) + x.regs (btTwo s))
  have hx₁_scr : x₁.regs (btScr s) = L₀ + 2 := by simp [x₁, hwk.hL0, hwk.htwo, L₀]
  have hx₁_idx : x₁.regs idxReg = idx := by simp [x₁, Function.update_of_ne hidx_scr, idx]
  have hf2 : Fits w (x₁.regs (btScr s) + x₁.regs idxReg) := by
    rw [hx₁_scr, hx₁_idx]; exact hfit.of_le (by omega)
  let x₂ := x₁.set (btScr s) (x₁.regs (btScr s) + x₁.regs idxReg)
  have hx₂_scr : x₂.regs (btScr s) = L₀ + 2 + idx := by simp [x₂, hx₁_scr, hx₁_idx]
  have hf3 : Fits w (x₂.regs (btScr s) + x₂.regs (btScr s)) := by
    rw [hx₂_scr]; exact hfit.of_le (by omega)
  let x₃ := x₂.set (btScr s) (x₂.regs (btScr s) + x₂.regs (btScr s))
  have hx₃_scr : x₃.regs (btScr s) = 2 * (L₀ + 2 + idx) := by simp [x₃, hx₂_scr, ← two_mul]
  have hx₃_o : x₃.regs (btOne s) = 1 := by
    simp [x₃, x₂, x₁, hwk.ho]
  have hf4 : Fits w (x₃.regs (btScr s) + x₃.regs (btOne s)) := by
    rw [hx₃_scr, hx₃_o]; exact hfit.of_le (by omega)
  let x₄ := x₃.set (btScr s) (x₃.regs (btScr s) + x₃.regs (btOne s))
  let y := x₄.write (x₄.regs (btScr s)) (x₄.regs valReg)
  have hy_regs : ∀ r, r ≠ btScr s → y.regs r = x.regs r := by
    intro r hrs; simp [y, x₄, x₃, x₂, x₁, Function.update_of_ne hrs]
  have hy_mem_eq : y.mem = Function.update x.mem (2 * (L₀ + 2 + idx) + 1) (x.regs valReg) := by
    have hx₄_scr : x₄.regs (btScr s) = 2 * (L₀ + 2 + idx) + 1 := by simp [x₄, hx₃_scr, hx₃_o]
    have hx₄_val : x₄.regs valReg = x.regs valReg := by
      simp [x₄, x₃, x₂, x₁, Function.update_of_ne hval_scr]
    simp [y, hx₄_scr, hx₄_val]
    rfl
  refine ⟨y, (execWithin_arithAdd hf1).seq <| (execWithin_arithAdd hf2).seq <|
    (execWithin_arithAdd hf3).seq <| (execWithin_arithAdd hf4).seq ExecWithin.store,
    ?_, hy_regs, by simp [hy_mem_eq], fun a ha ↦ by simp [hy_mem_eq, Function.update_of_ne ha]⟩
  refine ⟨(hy_regs _ (btReg_ne s (by decide))).trans hwk.hz,
    (hy_regs _ (btReg_ne s (by decide))).trans hwk.ho,
    (hy_regs _ (btReg_ne s (by decide))).trans hwk.htwo,
    (hy_regs _ (btReg_ne s (by decide))).trans hwk.hL0,
    (hy_regs _ (btReg_ne s (by decide))).trans hwk.hN,
    (hy_regs _ (btReg_ne s (by decide))).trans hwk.hD,
    (hy_regs _ (btReg_ne s (by decide))).trans hwk.hClr,
    (hy_regs _ (btReg_ne s (by decide))).trans hwk.hOut,
    fun i hi ↦ by rw [hy_mem_eq, Function.update_of_ne (by omega)]; exact hwk.horig i hi,
    fun k ↦ by rw [hy_mem_eq, Function.update_of_ne (by omega)]; exact hwk.heven k,
    fun k hk ↦ by rw [hy_mem_eq, Function.update_of_ne (by omega)]; exact hwk.hhi_odd k hk⟩

/-- Bounded-time specification of `loadVecAt` preserving `WorkState`. -/
theorem execWithin_loadVecAt {s w : ℕ} (dst idxReg : Fin (s + 21))
    (hidx_scr : idxReg ≠ btScr s)
    {orig : List Bool} {n d clrExt : ℕ} {x : Data (s + 21)}
    (hwk : WorkState orig n d clrExt x) (hidx_lt : x.regs idxReg < n)
    (hdst_inv : dst ≠ btZ s ∧ dst ≠ btOne s ∧ dst ≠ btTwo s ∧ dst ≠ btL0 s ∧
      dst ≠ btN s ∧ dst ≠ btD s ∧ dst ≠ btClearExt s ∧ dst ≠ btOutPtr s)
    (hfit : Fits w (2 * (orig.length + n + 4))) :
    ∃ y, ExecWithin w (loadVecAt s dst idxReg) x y 5 ∧
      WorkState orig n d clrExt y ∧
      y.regs dst = x.mem (2 * (orig.length + 2 + x.regs idxReg) + 1) ∧
      (∀ r, r ≠ dst → r ≠ btScr s → y.regs r = x.regs r) ∧
      y.mem = x.mem := by
  set L₀ := orig.length
  set idx := x.regs idxReg
  have hf1 : Fits w (x.regs (btL0 s) + x.regs (btTwo s)) := by
    rw [hwk.hL0, hwk.htwo]; exact hfit.of_le (by omega)
  let x₁ := x.set (btScr s) (x.regs (btL0 s) + x.regs (btTwo s))
  have hx₁_scr : x₁.regs (btScr s) = L₀ + 2 := by simp [x₁, hwk.hL0, hwk.htwo, L₀]
  have hx₁_idx : x₁.regs idxReg = idx := by simp [x₁, Function.update_of_ne hidx_scr, idx]
  have hf2 : Fits w (x₁.regs (btScr s) + x₁.regs idxReg) := by
    rw [hx₁_scr, hx₁_idx]; exact hfit.of_le (by omega)
  let x₂ := x₁.set (btScr s) (x₁.regs (btScr s) + x₁.regs idxReg)
  have hx₂_scr : x₂.regs (btScr s) = L₀ + 2 + idx := by simp [x₂, hx₁_scr, hx₁_idx]
  have hf3 : Fits w (x₂.regs (btScr s) + x₂.regs (btScr s)) := by
    rw [hx₂_scr]; exact hfit.of_le (by omega)
  let x₃ := x₂.set (btScr s) (x₂.regs (btScr s) + x₂.regs (btScr s))
  have hx₃_scr : x₃.regs (btScr s) = 2 * (L₀ + 2 + idx) := by simp [x₃, hx₂_scr, ← two_mul]
  have hx₃_o : x₃.regs (btOne s) = 1 := by
    simp [x₃, x₂, x₁, hwk.ho]
  have hf4 : Fits w (x₃.regs (btScr s) + x₃.regs (btOne s)) := by
    rw [hx₃_scr, hx₃_o]; exact hfit.of_le (by omega)
  let x₄ := x₃.set (btScr s) (x₃.regs (btScr s) + x₃.regs (btOne s))
  let y := x₄.set dst (x₄.mem (x₄.regs (btScr s)))
  have hy_regs : ∀ r, r ≠ dst → r ≠ btScr s → y.regs r = x.regs r := by
    intro r hrd hrs; simp [y, x₄, x₃, x₂, x₁, Function.update_of_ne hrd, Function.update_of_ne hrs]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hdst_inv
  refine ⟨y, (execWithin_arithAdd hf1).seq <| (execWithin_arithAdd hf2).seq <|
    (execWithin_arithAdd hf3).seq <| (execWithin_arithAdd hf4).seq ExecWithin.load,
    ⟨(hy_regs _ h1.symm (btReg_ne s (by decide))).trans hwk.hz,
     (hy_regs _ h2.symm (btReg_ne s (by decide))).trans hwk.ho,
     (hy_regs _ h3.symm (btReg_ne s (by decide))).trans hwk.htwo,
     (hy_regs _ h4.symm (btReg_ne s (by decide))).trans hwk.hL0,
     (hy_regs _ h5.symm (btReg_ne s (by decide))).trans hwk.hN,
     (hy_regs _ h6.symm (btReg_ne s (by decide))).trans hwk.hD,
     (hy_regs _ h7.symm (btReg_ne s (by decide))).trans hwk.hClr,
     (hy_regs _ h8.symm (btReg_ne s (by decide))).trans hwk.hOut,
     hwk.horig, hwk.heven, hwk.hhi_odd⟩,
    by
      have hx₄_scr : x₄.regs (btScr s) = 2 * (L₀ + 2 + idx) + 1 := by simp [x₄, hx₃_scr, hx₃_o]
      simp [y, hx₄_scr]
      rfl,
    hy_regs, rfl⟩

private theorem btReg_list_nodup (s : ℕ) {ks : List (Fin 21)} (h : ks.Nodup) :
    (ks.map (btReg s)).Nodup :=
  h.map fun _ _ heq ↦ by_contra fun hne ↦ btReg_ne s hne heq

/-- Stage `(a, u.take btQueryLen)` onto even memory and invoke the extension decider `c_ext`. -/
def queryExt (s : ℕ) {r_ext : ℕ} (hs_ext : r_ext + 1 ≤ s)
    (c_ext : Code .arithmetic r_ext) (out_ext : Fin r_ext) : Code .arithmetic (s + 21) :=
  .seq
    (stageExtOnEven (zero := btZ s) (one := btOne s) (two := btTwo s) (origLen := btL0 s)
      (prefLen := btQueryLen s) (idx := btIdx s) (ptr := btPtr s) (val := btVal s)
      (rem := btRem s) (scr := btScr s)) <|
  callEvenSub s hs_ext c_ext out_ext (btAns s) (btClearExt s)

/-- `queryExt` is randomization-free whenever `c_ext` is. -/
theorem isRandFree_queryExt (s : ℕ) {r_ext : ℕ} (hs_ext : r_ext + 1 ≤ s)
    {c_ext : Code .arithmetic r_ext} (hc : c_ext.IsRandFree) (out_ext : Fin r_ext) :
    (queryExt s hs_ext c_ext out_ext).IsRandFree :=
  ⟨isRandFree_stageExtOnEven (zero := btZ s) (one := btOne s) (two := btTwo s)
      (origLen := btL0 s) (prefLen := btQueryLen s) (idx := btIdx s) (ptr := btPtr s)
      (val := btVal s) (rem := btRem s) (scr := btScr s),
    isRandFree_callEvenSub s hs_ext hc out_ext _ _⟩

/-- Bounded-time specification of `queryExt` restoring `WorkState` and setting `btAns`. -/
theorem execWithin_queryExt {α : Type} {encIn : α ↪ List Bool}
    {f_ext : α × List ℕ → Bool}
    {s r_ext K_ext B_ext w : ℕ} {T_ext : ℕ → ℕ}
    (hs_ext : r_ext + 1 ≤ s) {c_ext : Code .arithmetic r_ext} {out_ext : Fin r_ext}
    (hsim_ext : ∀ q : α × List ℕ,
      let encP := encPair encIn (encList encNat)
      let w_sub := logWidth K_ext (encP q).length
      InputFits w_sub ((encP q).map Bool.toNat) ∧
      ∃ y, ExecWithin w_sub c_ext (Data.init ((encP q).map Bool.toNat)) y
        (T_ext (encP q).length) ∧ y.regs out_ext = (f_ext q).toNat)
    {a : α} {n d clrExt : ℕ}
    (hText_le : ∀ L ≤ 2 * (encIn a).length + 1 + n * (2 * d + 1), T_ext L ≤ B_ext)
    (hclr_ge : 2 ^ logWidth K_ext (2 * (encIn a).length + 1 + n * (2 * d + 1)) ≤ clrExt)
    (hw_clr : clrExt ≤ w) (hfit_2clr : Fits w (2 * clrExt))
    (hfit_d : Fits w d)
    (hfit_stage : Fits w (2 * (2 * (encIn a).length + 2 + n * (2 * d + 1) + n)))
    {qVec : List ℕ} {x : Data (s + 21)}
    (hwk : WorkState (encIn a) n d clrExt x)
    (hq_len : qVec.length = x.regs (btQueryLen s))
    (hq_le_n : qVec.length ≤ n)
    (hq_d : ∀ v ∈ qVec, v ≤ d)
    (hq_mem : ∀ j (hj : j < qVec.length), x.mem (2 * ((encIn a).length + 2 + j) + 1) = qVec[j]) :
    ∃ y, ExecWithin w (queryExt s hs_ext c_ext out_ext) x y
      (16 * (encIn a).length + n * (12 * d + 22) + 2 * B_ext + 5 * clrExt + r_ext + 26) ∧
      WorkState (encIn a) n d clrExt y ∧
      y.regs (btAns s) = (f_ext (a, qVec)).toNat ∧
      (∀ r : Fin (s + 21), s ≤ r.1 → r ≠ btAns s → r ≠ btPtr s → r ≠ btIdx s →
        r ≠ btScr s → r ≠ btVal s → r ≠ btRem s → y.regs r = x.regs r) ∧
      (∀ k, y.mem (2 * k + 1) = x.mem (2 * k + 1)) := by
  set orig := encIn a
  set qLen := qVec.length
  have hfit_addr : Fits w (2 * (2 * orig.length + 2 + qLen * (2 * d + 1) + qVec.length)) := by
    refine hfit_stage.of_le ?_
    have := Nat.mul_le_mul_right (2 * d + 1) hq_le_n
    omega
  obtain ⟨x₁, he_st, hx₁_pres, hx₁_odd, hx₁_even⟩ :=
    execWithin_stageExtOnEven (zero := btZ s) (one := btOne s) (two := btTwo s)
      (origLen := btL0 s) (prefLen := btQueryLen s) (idx := btIdx s) (ptr := btPtr s)
      (val := btVal s) (rem := btRem s) (scr := btScr s)
      (btReg_list_nodup s (ks := [0, 1, 2, 3, 8, 16, 17, 18, 19, 20]) (by decide))
      orig qVec hq_d hwk.hz hwk.ho hwk.htwo hwk.hL0 hq_len.symm
      hwk.horig hq_mem hwk.heven hfit_d hfit_addr
  let encP := encPair encIn (encList encNat)
  have hbits_eq : frame orig ++ encList encNat qVec = encP (a, qVec) := by
    simp [encP, orig]
  have hLq_le : (encP (a, qVec)).length ≤ 2 * orig.length + 1 + n * (2 * d + 1) := by
    simp only [encP, length_encPair, orig]
    have h1 := (length_encList_encNat_le hq_d).trans (Nat.mul_le_mul_right _ hq_le_n)
    omega
  set w_sub := logWidth K_ext (encP (a, qVec)).length
  have hw_mono : w_sub ≤ logWidth K_ext (2 * orig.length + 1 + n * (2 * d + 1)) :=
    logWidth_mono le_rfl hLq_le
  have hpow_sub : 2 ^ w_sub ≤ clrExt :=
    (Nat.pow_le_pow_right (by omega) hw_mono).trans hclr_ge
  have hw_sub_lt : w_sub + 1 ≤ w :=
    (Nat.succ_le_of_lt (@Nat.lt_two_pow_self w_sub)).trans (hpow_sub.trans hw_clr)
  obtain ⟨hfit_in, y_sub, he_sub, hy_out⟩ := hsim_ext (a, qVec)
  have hx₁_z : x₁.regs (btZ s) = 0 :=
    (hx₁_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hwk.hz
  have hx₁_o : x₁.regs (btOne s) = 1 :=
    (hx₁_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hwk.ho
  have hx₁_clr : x₁.regs (btClearExt s) = clrExt :=
    (hx₁_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hwk.hClr
  obtain ⟨y, he_call, hy_ans, hy_pres, hy_even, hy_odd⟩ :=
    execWithin_callEvenSub hs_ext out_ext (btAns s) (btClearExt s)
      (btReg_ge s 10) (btReg_ge s 9)
      (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide))
      hx₁_z hx₁_o
      (fun k ↦ by rw [hx₁_even r_ext k, hbits_eq])
      hfit_in (he_sub.mono (hText_le _ hLq_le)) hw_sub_lt
      (hx₁_clr ▸ hpow_sub) (hx₁_clr ▸ hfit_2clr)
  have hcaller : ∀ r : Fin (s + 21), s ≤ r.1 → r ≠ btAns s → r ≠ btPtr s → r ≠ btIdx s →
      r ≠ btScr s → r ≠ btVal s → r ≠ btRem s → y.regs r = x.regs r := by
    intro r hr h1 h2 h3 h4 h5 h6
    exact (hy_pres r hr h1 h3 h4).trans (hx₁_pres r h2 h3 h4 h5 h6)
  have htime : 16 * orig.length + qLen * (12 * d + 22) + 20 +
      (2 * B_ext + 5 * x₁.regs (btClearExt s) + r_ext + 6) ≤
      16 * orig.length + n * (12 * d + 22) + 2 * B_ext + 5 * clrExt + r_ext + 26 := by
    rw [hx₁_clr]
    have := Nat.mul_le_mul_right (12 * d + 22) hq_le_n
    omega
  refine ⟨y, (he_st.seq he_call).mono htime, ?_, hy_ans.trans hy_out, hcaller,
    fun k ↦ (hy_odd k).trans (hx₁_odd k)⟩
  refine ⟨(hcaller _ (btReg_ge s 0) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans hwk.hz,
    (hcaller _ (btReg_ge s 1) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans hwk.ho,
    (hcaller _ (btReg_ge s 2) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans hwk.htwo,
    (hcaller _ (btReg_ge s 3) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans hwk.hL0,
    (hcaller _ (btReg_ge s 4) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans hwk.hN,
    (hcaller _ (btReg_ge s 5) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans hwk.hD,
    (hcaller _ (btReg_ge s 9) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans hwk.hClr,
    (hcaller _ (btReg_ge s 14) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans hwk.hOut,
    fun i hi ↦ by rw [hy_odd (i + 1), hx₁_odd (i + 1)]; exact hwk.horig i hi,
    hy_even,
    fun k hk ↦ by rw [hy_odd k, hx₁_odd k]; exact hwk.hhi_odd k hk⟩

/-- Scan candidate entries `btCand .. btD - 1` at depth `btLvl` for the first extensible child. -/
def findChildCode (s : ℕ) {r_ext : ℕ} (hs_ext : r_ext + 1 ≤ s)
    (c_ext : Code .arithmetic r_ext) (out_ext : Fin r_ext) : Code .arithmetic (s + 21) :=
  .seq
    (.seq (arithConst (btAns s) 0) <|
     .branch (.lt (btCand s) (btD s))
       (arithConst (btFlag1 s) 0)
       (arithConst (btFlag1 s) 1)) <|
  .loop (.eq (btFlag1 s) (btZ s))
    (.seq (storeVecAt s (btLvl s) (btCand s)) <|
     .seq (arithAdd (btQueryLen s) (btLvl s) (btOne s)) <|
     .seq (queryExt s hs_ext c_ext out_ext) <|
     .branch (.eq (btAns s) (btZ s))
       (.seq (arithAdd (btCand s) (btCand s) (btOne s)) <|
        .branch (.lt (btCand s) (btD s))
          (arithSkip (btZ s))
          (arithConst (btFlag1 s) 1))
       (arithConst (btFlag1 s) 1))

/-- `findChildCode` is randomization-free whenever `c_ext` is. -/
theorem isRandFree_findChildCode (s : ℕ) {r_ext : ℕ} (hs_ext : r_ext + 1 ≤ s)
    {c_ext : Code .arithmetic r_ext} (hc : c_ext.IsRandFree) (out_ext : Fin r_ext) :
    (findChildCode s hs_ext c_ext out_ext).IsRandFree :=
  ⟨⟨trivial, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial,
      isRandFree_queryExt s hs_ext hc out_ext,
      ⟨⟨trivial, trivial, trivial⟩, trivial⟩⟩⟩

/-- Bounded-time specification of `findChildCode` matching `List.find?` over `[btCand, d)`. -/
theorem execWithin_findChildCode {α : Type} {encIn : α ↪ List Bool}
    {A : α → Set (List ℕ)} {f_ext : α × List ℕ → Bool}
    (hf_iff : ∀ q, f_ext q = true ↔ q ∈ ExtProblem A)
    {s r_ext K_ext B_ext w : ℕ} {T_ext : ℕ → ℕ}
    (hs_ext : r_ext + 1 ≤ s) {c_ext : Code .arithmetic r_ext} {out_ext : Fin r_ext}
    (hsim_ext : ∀ q : α × List ℕ,
      let encP := encPair encIn (encList encNat)
      let w_sub := logWidth K_ext (encP q).length
      InputFits w_sub ((encP q).map Bool.toNat) ∧
      ∃ y, ExecWithin w_sub c_ext (Data.init ((encP q).map Bool.toNat)) y
        (T_ext (encP q).length) ∧ y.regs out_ext = (f_ext q).toNat)
    {a : α} {n d clrExt : ℕ}
    (hText_le : ∀ L ≤ 2 * (encIn a).length + 1 + n * (2 * d + 1), T_ext L ≤ B_ext)
    (hclr_ge : 2 ^ logWidth K_ext (2 * (encIn a).length + 1 + n * (2 * d + 1)) ≤ clrExt)
    (hw_clr : clrExt ≤ w) (hfit_2clr : Fits w (2 * clrExt))
    (hfit_d : Fits w d)
    (hfit_stage : Fits w (2 * (2 * (encIn a).length + 2 + n * (2 * d + 1) + n)))
    (hfit_outbase : Fits w (2 * ((encIn a).length + n + 4)))
    {pref : List ℕ} {x : Data (s + 21)}
    (hwk : WorkState (encIn a) n d clrExt x)
    (hℓ_lt : x.regs (btLvl s) < n)
    (hpref_len : pref.length = x.regs (btLvl s))
    (hpref_d : ∀ v ∈ pref, v < d)
    (hpref_mem : ∀ j (hj : j < pref.length),
      x.mem (2 * ((encIn a).length + 2 + j) + 1) = pref[j]) :
    let _ := Classical.propDecidable
    let c₀ := x.regs (btCand s)
    let candList := (List.range (d - c₀)).map (c₀ + ·)
    let T_q := 16 * (encIn a).length + n * (12 * d + 22) + 2 * B_ext + 5 * clrExt + r_ext + 26
    ∃ y, ExecWithin w (findChildCode s hs_ext c_ext out_ext) x y
      ((d + 1) * (T_q + 15) + 6) ∧
      WorkState (encIn a) n d clrExt y ∧
      y.regs (btLvl s) = x.regs (btLvl s) ∧
      y.regs (btFlag2 s) = x.regs (btFlag2 s) ∧
      (∀ j (hj : j < pref.length),
        y.mem (2 * ((encIn a).length + 2 + j) + 1) = pref[j]) ∧
      match candList.find? fun c ↦ decide ((a, pref ++ [c]) ∈ ExtProblem A) with
      | none => y.regs (btAns s) = 0
      | some c =>
        y.regs (btAns s) = 1 ∧ y.regs (btCand s) = c ∧
        y.mem (2 * ((encIn a).length + 2 + x.regs (btLvl s)) + 1) = c := by
  classical
  set orig := encIn a
  set ℓ := x.regs (btLvl s)
  set c₀ := x.regs (btCand s)
  set T_q := 16 * orig.length + n * (12 * d + 22) + 2 * B_ext + 5 * clrExt + r_ext + 26
  have hf1 : Fits w 1 := hfit_outbase.of_le (by omega)
  let Inv : Data (s + 21) → Prop := fun z ↦
    WorkState orig n d clrExt z ∧
    z.regs (btLvl s) = ℓ ∧
    z.regs (btFlag2 s) = x.regs (btFlag2 s) ∧
    (∀ j (hj : j < pref.length), z.mem (2 * (orig.length + 2 + j) + 1) = pref[j]) ∧
    ((z.regs (btFlag1 s) = 0 ∧
        c₀ ≤ z.regs (btCand s) ∧ z.regs (btCand s) < d ∧
        ∀ c', c₀ ≤ c' → c' < z.regs (btCand s) → (a, pref ++ [c']) ∉ ExtProblem A) ∨
     (z.regs (btFlag1 s) = 1 ∧ z.regs (btAns s) = 0 ∧
        ∀ c', c₀ ≤ c' → c' < d → (a, pref ++ [c']) ∉ ExtProblem A) ∨
     (z.regs (btFlag1 s) = 1 ∧ z.regs (btAns s) = 1 ∧
        c₀ ≤ z.regs (btCand s) ∧ z.regs (btCand s) < d ∧
        (a, pref ++ [z.regs (btCand s)]) ∈ ExtProblem A ∧
        z.mem (2 * (orig.length + 2 + ℓ) + 1) = z.regs (btCand s) ∧
        ∀ c', c₀ ≤ c' → c' < z.regs (btCand s) → (a, pref ++ [c']) ∉ ExtProblem A))
  let meas : Data (s + 21) → ℕ := fun z ↦
    if z.regs (btFlag1 s) = 0 then d - z.regs (btCand s) + 1 else 0
  let x₁ := x.set (btAns s) 0
  have hx₁_wk : WorkState orig n d clrExt x₁ :=
    ⟨by simp [x₁, hwk.hz],
     by simp [x₁, hwk.ho],
     by simp [x₁, hwk.htwo],
     by simp [x₁, hwk.hL0],
     by simp [x₁, hwk.hN],
     by simp [x₁, hwk.hD],
     by simp [x₁, hwk.hClr],
     by simp [x₁, hwk.hOut],
     hwk.horig, hwk.heven, hwk.hhi_odd⟩
  have hinit_step : ∃ x₂,
      ExecWithin w (.seq (arithConst (btAns s) 0)
        (.branch (.lt (btCand s) (btD s))
          (arithConst (btFlag1 s) 0) (arithConst (btFlag1 s) 1))) x x₂ 4 ∧
      Inv x₂ ∧ meas x₂ ≤ d + 1 := by
    by_cases hlt : c₀ < d
    · have hcond : (Cond.lt (btCand s) (btD s)).Holds x₁ := by
        simp [x₁, hwk.hD, c₀, hlt]
      let x₂ := x₁.set (btFlag1 s) 0
      refine ⟨x₂, ((ExecWithin.const (fits_zero w)).seq
        (ExecWithin.branch_pos hcond (ExecWithin.const (fits_zero w)))).mono (by omega),
        ⟨⟨by simp [x₂, hx₁_wk.hz],
          by simp [x₂, hx₁_wk.ho],
          by simp [x₂, hx₁_wk.htwo],
          by simp [x₂, hx₁_wk.hL0],
          by simp [x₂, hx₁_wk.hN],
          by simp [x₂, hx₁_wk.hD],
          by simp [x₂, hx₁_wk.hClr],
          by simp [x₂, hx₁_wk.hOut],
          hwk.horig, hwk.heven, hwk.hhi_odd⟩,
         by simp [x₂, x₁, ℓ],
         by simp [x₂, x₁],
         hpref_mem,
         Or.inl ⟨by simp [x₂],
           by simp [x₂, x₁, c₀],
           by simp [x₂, x₁, c₀, hlt],
           fun c' h1 h2 ↦ by
             have hx₂_c : x₂.regs (btCand s) = c₀ := by simp [x₂, x₁, c₀]
             rw [hx₂_c] at h2; omega⟩⟩,
        by simp [meas, x₂, x₁]⟩
    · have hncond : ¬(Cond.lt (btCand s) (btD s)).Holds x₁ := by
        simp [x₁, hwk.hD, c₀, hlt]
      let x₂ := x₁.set (btFlag1 s) 1
      refine ⟨x₂, ((ExecWithin.const (fits_zero w)).seq
        (ExecWithin.branch_neg hncond (ExecWithin.const hf1))).mono (by omega),
        ⟨⟨by simp [x₂, hx₁_wk.hz],
          by simp [x₂, hx₁_wk.ho],
          by simp [x₂, hx₁_wk.htwo],
          by simp [x₂, hx₁_wk.hL0],
          by simp [x₂, hx₁_wk.hN],
          by simp [x₂, hx₁_wk.hD],
          by simp [x₂, hx₁_wk.hClr],
          by simp [x₂, hx₁_wk.hOut],
          hwk.horig, hwk.heven, hwk.hhi_odd⟩,
         by simp [x₂, x₁, ℓ],
         by simp [x₂, x₁],
         hpref_mem,
         Or.inr (Or.inl ⟨by simp [x₂],
           by simp [x₂, x₁],
           fun _ h1 h2 ↦ by omega⟩)⟩,
        by simp [meas, x₂]⟩
  obtain ⟨x₂, he_init, hInv2, hmeas2⟩ := hinit_step
  obtain ⟨y, hloop, ⟨hy_wk, hy_lvl, hy_f2, hy_pref, hy_tri⟩, hncond⟩ :=
    ExecWithin.loop_invariant (cond := .eq (btFlag1 s) (btZ s)) Inv meas (T := T_q + 13)
      (fun z ⟨hz_wk, hz_lvl, hz_f2, hz_pref, hz_tri⟩ hcond ↦ by
        have hz_f1 : z.regs (btFlag1 s) = 0 := by simpa [hz_wk.hz] using hcond
        rcases hz_tri with ⟨_, hc_ge, hc_lt, hc_prev⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · set c := z.regs (btCand s)
          obtain ⟨u₁, he_st, hu₁_wk, hu₁_pres, hu₁_at, hu₁_other⟩ :=
            execWithin_storeVecAt (btLvl s) (btCand s)
              (btReg_ne s (by decide)) (btReg_ne s (by decide)) hz_wk (hz_lvl ▸ hℓ_lt) hfit_outbase
          have hu₁_lvl : u₁.regs (btLvl s) = ℓ :=
            (hu₁_pres _ (btReg_ne s (by decide))).trans hz_lvl
          have hf_qlen : Fits w (u₁.regs (btLvl s) + u₁.regs (btOne s)) := by
            rw [hu₁_lvl, hu₁_wk.ho]; exact hfit_outbase.of_le (by omega)
          let u₂ := u₁.set (btQueryLen s) (u₁.regs (btLvl s) + u₁.regs (btOne s))
          have hu₂_wk : WorkState orig n d clrExt u₂ :=
            ⟨by simp [u₂, hu₁_wk.hz],
             by simp [u₂, hu₁_wk.ho],
             by simp [u₂, hu₁_wk.htwo],
             by simp [u₂, hu₁_wk.hL0],
             by simp [u₂, hu₁_wk.hN],
             by simp [u₂, hu₁_wk.hD],
             by simp [u₂, hu₁_wk.hClr],
             by simp [u₂, hu₁_wk.hOut],
             hu₁_wk.horig, hu₁_wk.heven, hu₁_wk.hhi_odd⟩
          have hqVec_mem : ∀ j (hj : j < (pref ++ [c]).length),
              u₂.mem (2 * (orig.length + 2 + j) + 1) = (pref ++ [c])[j] := by
            intro j hj
            simp only [List.length_append, List.length_singleton] at hj
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj_lt
            · have hu₂_m : u₂.mem (2 * (orig.length + 2 + pref.length) + 1) = c := by
                simpa [u₂, hz_lvl, ← hpref_len] using hu₁_at
              rw [hu₂_m, List.getElem_append_right le_rfl]
              simp
            · simp only [u₂, Data.set_mem]
              rw [hu₁_other _ (by rw [hz_lvl, ← hpref_len]; omega), hz_pref j hj_lt,
                List.getElem_append_left hj_lt]
          have hqVec_d : ∀ v ∈ pref ++ [c], v ≤ d := by
            intro v hv
            rcases List.mem_append.mp hv with hv | hv
            · exact (hpref_d v hv).le
            · rw [List.mem_singleton.mp hv]; exact hc_lt.le
          obtain ⟨u₃, he_q, hu₃_wk, hu₃_ans, hu₃_pres, hu₃_odd⟩ :=
            execWithin_queryExt hs_ext hsim_ext hText_le hclr_ge hw_clr hfit_2clr hfit_d
              hfit_stage hu₂_wk
              (by simp [u₂, hu₁_lvl, hu₁_wk.ho, hpref_len])
              (by simp [hpref_len]; omega) hqVec_d hqVec_mem
          have hu₃_cand : u₃.regs (btCand s) = c := by
            rw [hu₃_pres _ (btReg_ge s 12) (btReg_ne s (by decide)) (btReg_ne s (by decide))
              (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
              (btReg_ne s (by decide))]
            have h1 := hu₁_pres (btCand s) (btReg_ne s (by decide))
            simp [u₂, h1, c]
          have hu₃_lvl : u₃.regs (btLvl s) = ℓ := by
            rw [hu₃_pres _ (btReg_ge s 11) (btReg_ne s (by decide)) (btReg_ne s (by decide))
              (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
              (btReg_ne s (by decide))]
            simp [u₂, hu₁_lvl]
          have hu₃_f1 : u₃.regs (btFlag1 s) = 0 := by
            rw [hu₃_pres _ (btReg_ge s 6) (btReg_ne s (by decide)) (btReg_ne s (by decide))
              (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
              (btReg_ne s (by decide))]
            have h1 := hu₁_pres (btFlag1 s) (btReg_ne s (by decide))
            simp [u₂, h1, hz_f1]
          have hu₃_f2 : u₃.regs (btFlag2 s) = x.regs (btFlag2 s) := by
            rw [hu₃_pres _ (btReg_ge s 7) (btReg_ne s (by decide)) (btReg_ne s (by decide))
              (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
              (btReg_ne s (by decide))]
            have h1 := hu₁_pres (btFlag2 s) (btReg_ne s (by decide))
            simp [u₂, h1, hz_f2]
          have hu₃_pref : ∀ j (hj : j < pref.length),
              u₃.mem (2 * (orig.length + 2 + j) + 1) = pref[j] := by
            intro j hj
            rw [hu₃_odd, show u₂.mem _ = u₁.mem _ from rfl,
              hu₁_other _ (by rw [hz_lvl, ← hpref_len]; omega)]
            exact hz_pref j hj
          cases hf_val : f_ext (a, pref ++ [c]) with
          | false =>
            have hans0 : (Cond.eq (btAns s) (btZ s)).Holds u₃ := by
              simp [hu₃_ans, hf_val, hu₃_wk.hz]
            have hnot_ext : (a, pref ++ [c]) ∉ ExtProblem A := by
              rw [← hf_iff]; simp [hf_val]
            have hf_cinc : Fits w (u₃.regs (btCand s) + u₃.regs (btOne s)) := by
              rw [hu₃_cand, hu₃_wk.ho]; exact hfit_d.of_le (by omega)
            let u₄ := u₃.set (btCand s) (u₃.regs (btCand s) + u₃.regs (btOne s))
            have hu₄_cand : u₄.regs (btCand s) = c + 1 := by simp [u₄, hu₃_cand, hu₃_wk.ho]
            have hu₄_wk : WorkState orig n d clrExt u₄ :=
              ⟨by simp [u₄, hu₃_wk.hz],
               by simp [u₄, hu₃_wk.ho],
               by simp [u₄, hu₃_wk.htwo],
               by simp [u₄, hu₃_wk.hL0, orig],
               by simp [u₄, hu₃_wk.hN],
               by simp [u₄, hu₃_wk.hD],
               by simp [u₄, hu₃_wk.hClr],
               by simp [u₄, hu₃_wk.hOut, orig],
               hu₃_wk.horig, hu₃_wk.heven, hu₃_wk.hhi_odd⟩
            by_cases hc1_lt : c + 1 < d
            · have hlt_u₄ : (Cond.lt (btCand s) (btD s)).Holds u₄ := by
                simp [hu₄_cand, hu₄_wk.hD, hc1_lt]
              refine ⟨u₄, (he_st.seq <| (execWithin_arithAdd hf_qlen).seq <|
                he_q.seq (ExecWithin.branch_pos (neg := arithConst (btFlag1 s) 1) hans0 <|
                  (execWithin_arithAdd hf_cinc).seq
                    (ExecWithin.branch_pos (neg := arithConst (btFlag1 s) 1) hlt_u₄
                      (execWithin_arithSkip (btZ s) u₄)))).mono (by dsimp [T_q, orig]; omega),
                ⟨hu₄_wk,
                 by simp [u₄, hu₃_lvl],
                 by simp [u₄, hu₃_f2],
                 hu₃_pref,
                 Or.inl ⟨by simp [u₄, hu₃_f1],
                   by rw [hu₄_cand]; omega,
                   by rw [hu₄_cand]; exact hc1_lt,
                   fun c' h1 h2 ↦ by
                     rw [hu₄_cand] at h2
                     rcases eq_or_lt_of_le (Nat.le_of_lt_succ h2) with rfl | hlt'
                     · exact hnot_ext
                     · exact hc_prev c' h1 hlt'⟩⟩,
                by simp [meas, hz_f1, u₄,
                  hu₃_f1, hu₄_cand]; omega⟩
            · have hnlt_u₄ : ¬(Cond.lt (btCand s) (btD s)).Holds u₄ := by
                simp [hu₄_cand, hu₄_wk.hD, hc1_lt]
              let u₅ := u₄.set (btFlag1 s) 1
              refine ⟨u₅, (he_st.seq <| (execWithin_arithAdd hf_qlen).seq <|
                he_q.seq (ExecWithin.branch_pos (neg := arithConst (btFlag1 s) 1) hans0 <|
                  (execWithin_arithAdd hf_cinc).seq
                    (ExecWithin.branch_neg (pos := arithSkip (btZ s)) hnlt_u₄
                      (ExecWithin.const hf1)))).mono (by dsimp [T_q, orig]; omega),
                ⟨⟨by simp [u₅, hu₄_wk.hz],
                  by simp [u₅, hu₄_wk.ho],
                  by simp [u₅, hu₄_wk.htwo],
                  by simp [u₅, hu₄_wk.hL0],
                  by simp [u₅, hu₄_wk.hN],
                  by simp [u₅, hu₄_wk.hD],
                  by simp [u₅, hu₄_wk.hClr],
                  by simp [u₅, hu₄_wk.hOut],
                  hu₄_wk.horig, hu₄_wk.heven, hu₄_wk.hhi_odd⟩,
                 by simp [u₅, u₄, hu₃_lvl],
                 by simp [u₅, u₄, hu₃_f2],
                 hu₃_pref,
                 Or.inr (Or.inl ⟨by simp [u₅],
                   by simp [u₅, u₄, hu₃_ans,
                     hf_val],
                   fun c' h1 h2 ↦ by
                     have hc_eq : c + 1 = d := by omega
                     rcases eq_or_lt_of_le (show c' ≤ c by omega) with rfl | hlt'
                     · exact hnot_ext
                     · exact hc_prev c' h1 hlt'⟩)⟩,
                by simp [meas, hz_f1, u₅]⟩
          | true =>
            have hnans0 : ¬(Cond.eq (btAns s) (btZ s)).Holds u₃ := by
              simp [hu₃_ans, hf_val, hu₃_wk.hz]
            have hext_c : (a, pref ++ [c]) ∈ ExtProblem A := (hf_iff _).mp hf_val
            let u₄ := u₃.set (btFlag1 s) 1
            refine ⟨u₄, (he_st.seq <| (execWithin_arithAdd hf_qlen).seq <|
              he_q.seq (ExecWithin.branch_neg
                (pos := .seq (arithAdd (btCand s) (btCand s) (btOne s))
                  (.branch (.lt (btCand s) (btD s))
                    (arithSkip (btZ s)) (arithConst (btFlag1 s) 1)))
                hnans0 (ExecWithin.const hf1))).mono (by dsimp [T_q, orig]; omega),
              ⟨⟨by simp [u₄, hu₃_wk.hz],
                by simp [u₄, hu₃_wk.ho],
                by simp [u₄, hu₃_wk.htwo],
                by simp [u₄, hu₃_wk.hL0, orig],
                by simp [u₄, hu₃_wk.hN],
                by simp [u₄, hu₃_wk.hD],
                by simp [u₄, hu₃_wk.hClr],
                by simp [u₄, hu₃_wk.hOut, orig],
                hu₃_wk.horig, hu₃_wk.heven, hu₃_wk.hhi_odd⟩,
               by simp [u₄, hu₃_lvl],
               by simp [u₄, hu₃_f2],
               hu₃_pref,
               Or.inr (Or.inr ⟨by simp [u₄],
                 by simp [u₄, hu₃_ans, hf_val],
                 by simp [u₄, hu₃_cand, hc_ge],
                 by simp [u₄, hu₃_cand, hc_lt],
                 by simpa [u₄, hu₃_cand]
                   using hext_c,
                 by have hm : u₄.mem (2 * (orig.length + 2 + ℓ) + 1) = c := by
                      rw [show u₄.mem _ = u₃.mem _ from rfl, hu₃_odd,
                        show u₂.mem _ = u₁.mem _ from rfl, ← hz_lvl]
                      exact hu₁_at
                    have hr : u₄.regs (btCand s) = c := by simp [u₄, hu₃_cand]
                    exact hm.trans hr.symm,
                 by simpa [u₄, hu₃_cand]
                   using hc_prev⟩)⟩,
              by simp [meas, hz_f1, u₄]⟩
        · omega
        · omega)
      hInv2
  have hy_f1_ne : y.regs (btFlag1 s) ≠ 0 := by simpa [hy_wk.hz] using hncond
  have htot_le : 4 + (meas x₂ * (T_q + 13 + 2) + 2) ≤ (d + 1) * (T_q + 15) + 6 := by
    simp only [show T_q + 13 + 2 = T_q + 15 from rfl]
    have := Nat.mul_le_mul_right (T_q + 15) hmeas2
    omega
  refine ⟨y, (he_init.seq hloop).mono htot_le, hy_wk, hy_lvl, hy_f2, hy_pref, ?_⟩
  let candList := (List.range (d - c₀)).map (c₀ + ·)
  rcases hy_tri with ⟨hf0, _⟩ | ⟨_, hy_ans0, hy_none⟩ |
      ⟨_, hy_ans1, hc_ge, hc_lt, hext_c, hy_mem_c, hy_min⟩
  · exact absurd hf0 hy_f1_ne
  · cases hfind : candList.find? fun c ↦ decide ((a, pref ++ [c]) ∈ ExtProblem A) with
    | none => exact hy_ans0
    | some c =>
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfind)
      have hidx_lt := List.mem_range.mp hidx
      have hc_ext : (a, pref ++ [c₀ + idx]) ∈ ExtProblem A := by
        have hp := List.find?_some hfind
        exact of_decide_eq_true hp
      exact absurd hc_ext (hy_none _ (by omega) (by omega))
  · cases hfind : candList.find? fun c ↦ decide ((a, pref ++ [c]) ∈ ExtProblem A) with
    | none =>
      have hmem_c : y.regs (btCand s) ∈ candList :=
        List.mem_map.mpr ⟨y.regs (btCand s) - c₀, List.mem_range.mpr (by omega), by omega⟩
      exact absurd (decide_eq_true hext_c)
        (List.find?_eq_none.mp hfind _ hmem_c)
    | some c_star =>
      obtain ⟨_, idx, hidx_lt, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hfind
      have hlen_cl : candList.length = d - c₀ := by simp [candList]
      have hc_star_eq : c₀ + idx = c_star := by simpa [candList] using hget
      have hc_star_ext : (a, pref ++ [c_star]) ∈ ExtProblem A := by
        have hp := List.find?_some hfind
        exact of_decide_eq_true hp
      have hc_eq : y.regs (btCand s) = c_star := by
        rcases lt_trichotomy (y.regs (btCand s)) c_star with hlt | heq | hgt
        · let j := y.regs (btCand s) - c₀
          have hj : j < idx := by omega
          have hget_j : candList[j]'(by omega) = y.regs (btCand s) := by simp [candList, j]; omega
          have hfalse := hbefore j hj
          rw [hget_j, decide_eq_true hext_c] at hfalse
          cases hfalse
        · exact heq
        · exact absurd hc_star_ext (hy_min c_star (by omega) hgt)
      exact ⟨hy_ans1, hc_eq, hy_mem_c.trans hc_eq⟩


-- Private non-vacuity check: strict rank monotonicity on `2`-tuples over `[0, 3)`.
private example : vecRank 3 [1, 2] < vecRank 3 [2, 0] :=
  vecRank_lt_of_prefix_lt (k := 0) (by decide) rfl (by decide) (by decide) rfl (by decide)

end PaperLib.Complexity
