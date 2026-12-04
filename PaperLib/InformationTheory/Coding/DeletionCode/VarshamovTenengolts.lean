module

public import PaperLib.InformationTheory.Coding.DeletionCode.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Varshamov–Tenengolts Single-Deletion Codes and Ginzburg's Cardinality Bound

This module develops the Varshamov–Tenengolts codes `VT_a(N)` (`PaperLib.DeletionCode.vtCode N a`)
for single-deletion correction on binary words `Fin N → Bool`. All results are proved under standard
Lean axioms.

1. **Single-deletion coordinate characterization
   (`PaperLib.DeletionCode.mem_deletionChannel_one_iff`)**: proves that `y ∈ deletionChannel 1 x`
   holds if and only if `y = d.removeNth x` for some deleted coordinate `d : Fin (n + 1)`.
2. **Levenshtein's shift identity and explicit linear-time decoder
   (`PaperLib.DeletionCode.vtWeight`, `PaperLib.DeletionCode.vtSyndrome`,
   `PaperLib.DeletionCode.vtCode`, `PaperLib.DeletionCode.vtDecode`,
   `PaperLib.DeletionCode.vtDecode_eq`, `PaperLib.DeletionCode.isDeletionCode_vtCode`)**:
   establishes the exact syndrome shift upon inserting a bit `b` at position `d`, run-invariance
   of `Fin.insertNth`, constructive unique recovery of every codeword `x ∈ vtCode (m + 1) a` from
   any single-deletion output, and `IsDeletionCode 1` together with `IsInsdelCode 1` for all `N`
   and syndromes `a : ZMod (N + 1)`.
3. **Ginzburg's exact lower bound and zero-syndrome maximality
   (`PaperLib.DeletionCode.two_pow_le_succ_mul_ncard_vtCode_zero`,
   `PaperLib.DeletionCode.ncard_vtCode_le_ncard_vtCode_zero`)**: proves via cyclotomic character
   sums over `ℂ` that `|VT_a(N)| ≤ |VT_0(N)|` for every `a : ZMod (N + 1)` and
   `2 ^ N ≤ (N + 1) * |VT_0(N)|` (sharpening pigeonhole to `VT_0(N)` itself), together with the
   concrete `2`-deletion failure `¬ IsDeletionCode 2 (vtCode 4 0)`
   (`PaperLib.DeletionCode.not_isDeletionCode_two_vtCode_zero`).

## Main definitions

- `PaperLib.DeletionCode.vtWeight`, `PaperLib.DeletionCode.vtSyndrome`,
  `PaperLib.DeletionCode.vtCode`: the 1-indexed Varshamov–Tenengolts weight, modular syndrome in
  `ZMod (N + 1)`, and Varshamov–Tenengolts code `VT_a(N)`.
- `PaperLib.DeletionCode.vtOnesCount`, `PaperLib.DeletionCode.vtOnesRight`,
  `PaperLib.DeletionCode.vtZerosLeft`: bit-counting statistics used by Levenshtein's decoder.
- `PaperLib.DeletionCode.vtDecode`: Levenshtein's constructive single-deletion decoder for
  `vtCode (m + 1) a`.

## Main results

- `PaperLib.DeletionCode.mem_deletionChannel_one_iff`
- `PaperLib.DeletionCode.vtWeight_insertNth`
- `PaperLib.DeletionCode.vtDecode_eq`, `PaperLib.DeletionCode.isDeletionCode_vtCode`,
  `PaperLib.DeletionCode.isInsdelCode_vtCode`
- `PaperLib.DeletionCode.ncard_vtCode_le_ncard_vtCode_zero`,
  `PaperLib.DeletionCode.two_pow_le_succ_mul_ncard_vtCode_zero`,
  `PaperLib.DeletionCode.two_pow_le_succ_mul_maxDeletionCodeCard_one`,
  `PaperLib.DeletionCode.not_isDeletionCode_two_vtCode_zero`

## References

- V. I. Levenshtein, *Binary codes capable of correcting deletions, insertions, and reversals*,
  Doklady Akademii Nauk SSSR 163 (1965), 845–848 (English translation: Soviet Physics Doklady 10
  (1966), 707–710), Zbl 0149.15905.
- M. Mitzenmacher, *A survey of results for deletion channels and related synchronization
  channels*, Probability Surveys 6 (2009), 1–33, doi:10.1214/08-ps141.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN 0-444-85193-3.
- S. Lin and D. J. Costello, Jr., *Error Control Coding*, Pearson Prentice Hall, 2004,
  ISBN 978-0-13-042672-7.
-/

public section

open Finset Function

namespace PaperLib.DeletionCode

section SingleDeletionChannel

private lemma strictMono_add_diff_le {m n : ℕ} {g : Fin m → Fin n} (hg : StrictMono g) :
    ∀ {i j : Fin m}, i ≤ j → (g i).1 + (j.1 - i.1) ≤ (g j).1 := by
  intro i j hij
  suffices ∀ d : ℕ, ∀ b : Fin m, i.1 ≤ b.1 → b.1 - i.1 = d → (g i).1 + d ≤ (g b).1 from
    this (j.1 - i.1) j hij rfl
  intro d
  induction d with
  | zero =>
    intro b hle hdiff
    have hb : i = b := Fin.ext (by omega)
    subst hb; omega
  | succ d ih =>
    intro b hle hdiff
    let b' : Fin m := ⟨b.1 - 1, by omega⟩
    have hstep : (g i).1 + d ≤ (g b').1 := ih b' (by dsimp [b']; omega) (by dsimp [b']; omega)
    have hlt : (g b').1 < (g b).1 := hg (show b' < b by change b'.1 < b.1; dsimp [b']; omega)
    omega

/-- A length-`n` word `y` belongs to the single-deletion channel `deletionChannel 1 x` of
`x : Fin (n + 1) → α` if and only if `y = d.removeNth x` for some deleted index `d`. -/
theorem mem_deletionChannel_one_iff {α : Type*} {n : ℕ} {x : Fin (n + 1) → α} {y : Fin n → α} :
    y ∈ deletionChannel 1 x ↔ ∃ d : Fin (n + 1), y = d.removeNth x := by
  rw [mem_deletionChannel_iff, ofFn_sublist_ofFn_iff]
  constructor
  · rintro ⟨g₀, hg₀_mono, hg₀_eq⟩
    let e : Fin n ≃o Fin (n + 1 - 1) := Fin.castOrderIso (Nat.add_sub_cancel n 1).symm
    let g : Fin n → Fin (n + 1) := g₀ ∘ e
    have hg_mono : StrictMono g := hg₀_mono.comp e.strictMono
    have hg_eq : ∀ i : Fin n, x (g i) = y i := fun i ↦ by
      have h := hg₀_eq (e i)
      simpa [g, e] using h
    let S : Finset (Fin (n + 1)) := Finset.univ.image g
    have hcard_S : S.card = n := by
      rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_fin]
    have hne : (Finset.univ \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_fin, hcard_S]
      omega
    obtain ⟨d, hd_mem⟩ := hne
    have hd : ∀ i : Fin n, g i ≠ d := fun i hgi ↦
      (Finset.mem_sdiff.mp hd_mem).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hgi⟩)
    have hgd : ∀ i : Fin n, g i = d.succAbove i := fun i ↦ by
      obtain ⟨hlb, hub⟩ := strictMono_fin_bounds hg_mono i
      have hub1 : (g i).1 ≤ i.1 + 1 := by omega
      by_cases hlt : i.1 < d.1
      · have hgi_eq : (g i).1 = i.1 := by
          by_contra hne_val
          have hgi1 : (g i).1 = i.1 + 1 := by omega
          let j : Fin n := ⟨d.1 - 1, by have := d.isLt; omega⟩
          have hj_val : j.1 = d.1 - 1 := rfl
          have hij : i ≤ j := by change i.1 ≤ j.1; omega
          have hstep := strictMono_add_diff_le hg_mono hij
          obtain ⟨_, hub_j⟩ := strictMono_fin_bounds hg_mono j
          have hub_j1 : (g j).1 ≤ j.1 + 1 := by omega
          exact hd j (Fin.ext (by omega))
        ext
        rw [hgi_eq, Fin.succAbove_of_castSucc_lt d i (by exact hlt)]
        rfl
      · have hgi_eq : (g i).1 = i.1 + 1 := by
          by_contra hne_val
          have hgi0 : (g i).1 = i.1 := by omega
          let j : Fin n := ⟨d.1, by have := i.isLt; omega⟩
          have hji : j ≤ i := by change d.1 ≤ i.1; omega
          have hstep := strictMono_add_diff_le hg_mono hji
          obtain ⟨hlb_j, _⟩ := strictMono_fin_bounds hg_mono j
          have hlb_j1 : d.1 ≤ (g j).1 := hlb_j
          have hstep1 : (g j).1 + (i.1 - d.1) ≤ (g i).1 := hstep
          exact hd j (Fin.ext (by omega))
        ext
        rw [hgi_eq, Fin.succAbove_of_le_castSucc d i (by exact not_lt.mp hlt)]
        rfl
    refine ⟨d, funext fun i ↦ ?_⟩
    rw [Fin.removeNth_apply, ← hgd i, hg_eq i]
  · rintro ⟨d, rfl⟩
    let e : Fin (n + 1 - 1) ≃o Fin n := Fin.castOrderIso (Nat.add_sub_cancel n 1)
    refine ⟨d.succAbove ∘ e, (Fin.strictMono_succAbove d).comp e.strictMono, fun i ↦ ?_⟩
    simp [e, Fin.removeNth_apply]

end SingleDeletionChannel

section VTDecoding

/-- 1-indexed Varshamov–Tenengolts weight `∑_{i=0}^{N-1} (i + 1) x_i` of a binary word. -/
def vtWeight {N : ℕ} (x : Fin N → Bool) : ℕ :=
  ∑ i : Fin N, if x i then i.1 + 1 else 0

/-- Definitional unfolding of `PaperLib.DeletionCode.vtWeight`. -/
lemma vtWeight_def {N : ℕ} (x : Fin N → Bool) :
    vtWeight x = ∑ i : Fin N, if x i then i.1 + 1 else 0 := by rfl

/-- Varshamov–Tenengolts syndrome `vtWeight x mod (N + 1)` in `ZMod (N + 1)`. -/
def vtSyndrome {N : ℕ} (x : Fin N → Bool) : ZMod (N + 1) :=
  (vtWeight x : ZMod (N + 1))

/-- Definitional unfolding of `PaperLib.DeletionCode.vtSyndrome`. -/
lemma vtSyndrome_def {N : ℕ} (x : Fin N → Bool) :
    vtSyndrome x = (vtWeight x : ZMod (N + 1)) := by rfl

/-- The Varshamov–Tenengolts single-deletion code `VT_a(N)` of length `N` and syndrome `a`. -/
def vtCode (N : ℕ) (a : ZMod (N + 1)) : Set (Fin N → Bool) :=
  {x : Fin N → Bool | vtSyndrome x = a}

/-- Definitional unfolding of `PaperLib.DeletionCode.vtCode`. -/
lemma vtCode_def (N : ℕ) (a : ZMod (N + 1)) :
    vtCode N a = {x : Fin N → Bool | vtSyndrome x = a} := by rfl

/-- Membership characterization for `PaperLib.DeletionCode.vtCode`. -/
@[simp, grind =]
theorem mem_vtCode_iff {N : ℕ} {a : ZMod (N + 1)} {x : Fin N → Bool} :
    x ∈ vtCode N a ↔ vtSyndrome x = a := by rfl

/-- Decidability of membership in `PaperLib.DeletionCode.vtCode N a`. -/
instance instDecidablePredMemVtCode (N : ℕ) (a : ZMod (N + 1)) :
    DecidablePred (· ∈ vtCode N a) :=
  fun x ↦ inferInstanceAs (Decidable (vtSyndrome x = a))

/-- Number of `true` bits in a binary word `y : Fin m → Bool`. -/
def vtOnesCount {m : ℕ} (y : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ y i = true).card

/-- Definitional unfolding of `PaperLib.DeletionCode.vtOnesCount`. -/
lemma vtOnesCount_def {m : ℕ} (y : Fin m → Bool) :
    vtOnesCount y = (Finset.univ.filter fun i : Fin m ↦ y i = true).card := by rfl

/-- Number of `true` bits at indices `≥ d.1` in `y : Fin m → Bool` (`r₁(d)`). -/
def vtOnesRight {m : ℕ} (y : Fin m → Bool) (d : Fin (m + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ d.1 ≤ i.1 ∧ y i = true).card

/-- Definitional unfolding of `PaperLib.DeletionCode.vtOnesRight`. -/
lemma vtOnesRight_def {m : ℕ} (y : Fin m → Bool) (d : Fin (m + 1)) :
    vtOnesRight y d = (Finset.univ.filter fun i : Fin m ↦ d.1 ≤ i.1 ∧ y i = true).card := by rfl

/-- Number of `false` bits strictly before `d.1` in `y : Fin m → Bool` (`l₀(d)`). -/
def vtZerosLeft {m : ℕ} (y : Fin m → Bool) (d : Fin (m + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ i.1 < d.1 ∧ y i = false).card

/-- Definitional unfolding of `PaperLib.DeletionCode.vtZerosLeft`. -/
lemma vtZerosLeft_def {m : ℕ} (y : Fin m → Bool) (d : Fin (m + 1)) :
    vtZerosLeft y d = (Finset.univ.filter fun i : Fin m ↦ i.1 < d.1 ∧ y i = false).card := by rfl

/-- Upper bound `vtOnesRight y d ≤ vtOnesCount y`. -/
theorem vtOnesRight_le_vtOnesCount {m : ℕ} (y : Fin m → Bool) (d : Fin (m + 1)) :
    vtOnesRight y d ≤ vtOnesCount y :=
  Finset.card_le_card fun _ hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩

/-- Upper bound `vtOnesCount y + vtZerosLeft y d ≤ m`. -/
theorem vtOnesCount_add_vtZerosLeft_le {m : ℕ} (y : Fin m → Bool) (d : Fin (m + 1)) :
    vtOnesCount y + vtZerosLeft y d ≤ m := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin m ↦ y i = true)
      (Finset.univ.filter fun i : Fin m ↦ i.1 < d.1 ∧ y i = false) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have hy1 := (Finset.mem_filter.mp h1).2
    have hy2 := (Finset.mem_filter.mp h2).2.2
    rw [hy1] at hy2; cases hy2
  rw [vtOnesCount_def, vtZerosLeft_def, ← Finset.card_union_of_disjoint hdisj]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

private lemma add_vtOnesRight_eq_vtOnesCount_add_vtZerosLeft {m : ℕ} (y : Fin m → Bool)
    (d : Fin (m + 1)) :
    d.1 + vtOnesRight y d = vtOnesCount y + vtZerosLeft y d := by
  let L : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.1 < d.1
  let L₁ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.1 < d.1 ∧ y i = true
  let L₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.1 < d.1 ∧ y i = false
  let R₁ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ d.1 ≤ i.1 ∧ y i = true
  have hL_card : L.card = d.1 := by
    have hd_le : d.1 ≤ m := Nat.le_of_lt_succ d.isLt
    rw [← Finset.card_range d.1]
    refine Finset.card_bij (fun (i : Fin m) _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
    have hk_lt : k < d.1 := Finset.mem_range.mp hk
    exact ⟨⟨k, lt_of_lt_of_le hk_lt hd_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt⟩, rfl⟩
  have hL_part : L = L₁ ∪ L₀ := by
    ext i; simp only [L, L₁, L₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases y i <;> simp
  have hL_disj : Disjoint L₁ L₀ := by
    rw [Finset.disjoint_left]
    intro i h1 h0
    have := (Finset.mem_filter.mp h1).2.2
    have := (Finset.mem_filter.mp h0).2.2
    grind
  have hO_part : (Finset.univ.filter fun i : Fin m ↦ y i = true) = L₁ ∪ R₁ := by
    ext i; simp only [L₁, R₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hy; exact (lt_or_ge i.1 d.1).imp (fun h ↦ ⟨h, hy⟩) (fun h ↦ ⟨h, hy⟩)
    · rintro (⟨_, hy⟩ | ⟨_, hy⟩) <;> exact hy
  have hO_disj : Disjoint L₁ R₁ := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have := (Finset.mem_filter.mp h1).2.1
    have := (Finset.mem_filter.mp h2).2.1
    omega
  have h1 : d.1 = L₁.card + vtZerosLeft y d := by
    rw [← hL_card, hL_part, Finset.card_union_of_disjoint hL_disj, vtZerosLeft_def]
  have h2 : vtOnesCount y = L₁.card + vtOnesRight y d := by
    rw [vtOnesCount_def, hO_part, Finset.card_union_of_disjoint hO_disj, vtOnesRight_def]
  omega

/-- Levenshtein's exact shift identity: inserting bit `b` at coordinate `d : Fin (m + 1)` into
`y : Fin m → Bool` shifts `vtWeight y` by `vtOnesRight y d` when `b = false` and by
`vtOnesCount y + 1 + vtZerosLeft y d` when `b = true`. -/
theorem vtWeight_insertNth {m : ℕ} (d : Fin (m + 1)) (b : Bool) (y : Fin m → Bool) :
    vtWeight (d.insertNth (α := fun _ ↦ Bool) b y) =
      vtWeight y + if b then vtOnesCount y + 1 + vtZerosLeft y d else vtOnesRight y d := by
  rw [vtWeight_def, Fin.sum_univ_succAbove _ d, Fin.insertNth_apply_same]
  have hsum : (∑ i : Fin m,
      if d.insertNth (α := fun _ ↦ Bool) b y (d.succAbove i) then
        (d.succAbove i).1 + 1 else 0) =
      vtWeight y + vtOnesRight y d := by
    simp only [Fin.insertNth_apply_succAbove]
    have hterm : ∀ i : Fin m,
        (if y i then (d.succAbove i).1 + 1 else 0) =
          (if y i then i.1 + 1 else 0) + (if d.1 ≤ i.1 ∧ y i = true then 1 else 0) := fun i ↦ by
      by_cases hlt : i.1 < d.1
      · have hs : (d.succAbove i).1 = i.1 := by
          rw [Fin.succAbove_of_castSucc_lt d i hlt]; rfl
        have hnot : ¬ d.1 ≤ i.1 := by omega
        simp [hs, hnot]
      · have hle : d.1 ≤ i.1 := not_lt.mp hlt
        have hs : (d.succAbove i).1 = i.1 + 1 := by
          rw [Fin.succAbove_of_le_castSucc d i hle]; rfl
        cases y i <;> simp [hs, hle]
    simp_rw [hterm, Finset.sum_add_distrib, ← vtWeight_def]
    congr 1
    simp [vtOnesRight_def]
  rw [hsum]
  cases b
  · simp
  · simp only [ ↓reduceIte]
    have hrel := add_vtOnesRight_eq_vtOnesCount_add_vtZerosLeft y d
    omega

private lemma insertNth_eval_cases {α : Type*} {m : ℕ} (d : Fin (m + 1)) (b : α)
    (y : Fin m → α) (j : Fin (m + 1)) :
    d.insertNth (α := fun _ ↦ α) b y j =
      if hj_lt : j.1 < d.1 then y ⟨j.1, lt_of_lt_of_le hj_lt (Nat.le_of_lt_succ d.isLt)⟩
      else if hj_eq : j.1 = d.1 then b
      else y ⟨j.1 - 1, by have := j.isLt; omega⟩ := by
  by_cases hj_lt : j.1 < d.1
  · simp only [hj_lt, ↓reduceDIte]
    let i : Fin m := ⟨j.1, lt_of_lt_of_le hj_lt (Nat.le_of_lt_succ d.isLt)⟩
    have hj_sa : j = d.succAbove i := by
      ext; rw [Fin.succAbove_of_castSucc_lt d i hj_lt]; rfl
    exact (congrArg (d.insertNth (α := fun _ ↦ α) b y) hj_sa).trans
      (Fin.insertNth_apply_succAbove (α := fun _ ↦ α) d b y i)
  · simp only [hj_lt, ↓reduceDIte]
    by_cases hj_eq : j.1 = d.1
    · simp only [hj_eq, ↓reduceDIte]
      exact (congrArg (d.insertNth (α := fun _ ↦ α) b y) (Fin.ext hj_eq)).trans
        (Fin.insertNth_apply_same (α := fun _ ↦ α) d b y)
    · simp only [hj_eq, ↓reduceDIte]
      let i : Fin m := ⟨j.1 - 1, by have := j.isLt; omega⟩
      have hle : d ≤ i.castSucc := by change d.1 ≤ j.1 - 1; omega
      have hj_sa : j = d.succAbove i := by
        ext; rw [Fin.succAbove_of_le_castSucc d i hle]; change j.1 = j.1 - 1 + 1; omega
      exact (congrArg (d.insertNth (α := fun _ ↦ α) b y) hj_sa).trans
        (Fin.insertNth_apply_succAbove (α := fun _ ↦ α) d b y i)

private lemma insertNth_eq_of_interval_const {m : ℕ} (y : Fin m → Bool) (c : Bool)
    {a b : Fin (m + 1)} (hab : a ≤ b)
    (hmid : ∀ i : Fin m, a.1 ≤ i.1 → i.1 < b.1 → y i = c) :
    a.insertNth (α := fun _ ↦ Bool) c y = b.insertNth (α := fun _ ↦ Bool) c y := by
  ext j
  rw [insertNth_eval_cases, insertNth_eval_cases]
  have hab_val : a.1 ≤ b.1 := hab
  have hb_le_m : b.1 ≤ m := Nat.le_of_lt_succ b.isLt
  by_cases hja : j.1 < a.1
  · have hjb : j.1 < b.1 := lt_of_lt_of_le hja hab_val
    simp [hja, hjb]
  · simp only [hja, ↓reduceDIte]
    by_cases hja_eq : j.1 = a.1
    · simp only [hja_eq, ↓reduceDIte]
      by_cases hab_lt : a.1 < b.1
      · simp only [hab_lt, ↓reduceDIte]
        exact (hmid ⟨a.1, lt_of_lt_of_le hab_lt hb_le_m⟩ le_rfl hab_lt).symm
      · have hab_eq : a.1 = b.1 := by omega
        simp [hab_eq]
    · simp only [hja_eq, ↓reduceDIte]
      by_cases hjb : j.1 < b.1
      · simp only [hjb, ↓reduceDIte]
        have h1 : y ⟨j.1 - 1, by have := j.isLt; omega⟩ = c :=
          hmid ⟨j.1 - 1, by have := j.isLt; omega⟩ (by dsimp; omega) (by dsimp; omega)
        have h2 : y ⟨j.1, lt_of_lt_of_le hjb hb_le_m⟩ = c :=
          hmid ⟨j.1, lt_of_lt_of_le hjb hb_le_m⟩ (by dsimp; omega) hjb
        exact h1.trans h2.symm
      · simp only [hjb, ↓reduceDIte]
        by_cases hjb_eq : j.1 = b.1
        · simp only [hjb_eq, ↓reduceDIte]
          exact hmid ⟨b.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        · simp [hjb_eq]

private lemma insertNth_false_eq_of_vtOnesRight_eq {m : ℕ} (y : Fin m → Bool)
    {d₁ d₂ : Fin (m + 1)} (heq : vtOnesRight y d₁ = vtOnesRight y d₂) :
    d₁.insertNth (α := fun _ ↦ Bool) false y = d₂.insertNth (α := fun _ ↦ Bool) false y := by
  suffices ∀ {a b : Fin (m + 1)}, a ≤ b → vtOnesRight y a = vtOnesRight y b →
      a.insertNth (α := fun _ ↦ Bool) false y = b.insertNth (α := fun _ ↦ Bool) false y by
    rcases le_total d₁ d₂ with h | h
    · exact this h heq
    · exact (this h heq.symm).symm
  intro a b hab hcard
  have hsub : (Finset.univ.filter fun i : Fin m ↦ b.1 ≤ i.1 ∧ y i = true) ⊆
      (Finset.univ.filter fun i : Fin m ↦ a.1 ≤ i.1 ∧ y i = true) := by
    intro i hi
    obtain ⟨_, hb_le, hy⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_trans hab hb_le, hy⟩
  have hset_eq := Finset.eq_of_subset_of_card_le hsub
    (by rw [← vtOnesRight_def, ← vtOnesRight_def, hcard])
  refine insertNth_eq_of_interval_const y false hab fun i ha hb ↦ ?_
  cases hy : y i
  · rfl
  · have hmem : i ∈ Finset.univ.filter (fun i : Fin m ↦ a.1 ≤ i.1 ∧ y i = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha, hy⟩
    rw [← hset_eq] at hmem
    have hb_le := (Finset.mem_filter.mp hmem).2.1
    omega

private lemma insertNth_true_eq_of_vtZerosLeft_eq {m : ℕ} (y : Fin m → Bool)
    {d₁ d₂ : Fin (m + 1)} (heq : vtZerosLeft y d₁ = vtZerosLeft y d₂) :
    d₁.insertNth (α := fun _ ↦ Bool) true y = d₂.insertNth (α := fun _ ↦ Bool) true y := by
  suffices ∀ {a b : Fin (m + 1)}, a ≤ b → vtZerosLeft y a = vtZerosLeft y b →
      a.insertNth (α := fun _ ↦ Bool) true y = b.insertNth (α := fun _ ↦ Bool) true y by
    rcases le_total d₁ d₂ with h | h
    · exact this h heq
    · exact (this h heq.symm).symm
  intro a b hab hcard
  have hsub : (Finset.univ.filter fun i : Fin m ↦ i.1 < a.1 ∧ y i = false) ⊆
      (Finset.univ.filter fun i : Fin m ↦ i.1 < b.1 ∧ y i = false) := by
    intro i hi
    obtain ⟨_, ha_lt, hy⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_lt_of_le ha_lt hab, hy⟩
  have hset_eq := Finset.eq_of_subset_of_card_le hsub
    (by rw [← vtZerosLeft_def, ← vtZerosLeft_def, hcard])
  refine insertNth_eq_of_interval_const y true hab fun i ha hb ↦ ?_
  cases hy : y i
  · have hmem : i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < b.1 ∧ y i = false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb, hy⟩
    rw [← hset_eq] at hmem
    have ha_lt := (Finset.mem_filter.mp hmem).2.1
    omega
  · rfl

/-- Constructive Levenshtein single-deletion decoder for `vtCode (m + 1) a`: computes the modular
syndrome deficit `Δ = (a - vtWeight y).val` in `ZMod (m + 2)` and inserts `false` when
`Δ ≤ vtOnesCount y` or `true` otherwise at the canonical matching position. -/
def vtDecode {m : ℕ} (a : ZMod (m + 2)) (y : Fin m → Bool) : Fin (m + 1) → Bool :=
  let Δ := (a - (vtWeight y : ZMod (m + 2))).val
  if Δ ≤ vtOnesCount y then
    if h : ∃ d : Fin (m + 1), vtOnesRight y d = Δ then
      let d₀ := Fin.find (fun d : Fin (m + 1) ↦ vtOnesRight y d = Δ) h
      d₀.insertNth (α := fun _ ↦ Bool) false y
    else fun _ ↦ false
  else
    let target := Δ - vtOnesCount y - 1
    if h : ∃ d : Fin (m + 1), vtZerosLeft y d = target then
      let d₀ := Fin.find (fun d : Fin (m + 1) ↦ vtZerosLeft y d = target) h
      d₀.insertNth (α := fun _ ↦ Bool) true y
    else fun _ ↦ false

/-- Definitional unfolding of `PaperLib.DeletionCode.vtDecode`. -/
lemma vtDecode_def {m : ℕ} (a : ZMod (m + 2)) (y : Fin m → Bool) :
    vtDecode a y =
      let Δ := (a - (vtWeight y : ZMod (m + 2))).val
      if Δ ≤ vtOnesCount y then
        if h : ∃ d : Fin (m + 1), vtOnesRight y d = Δ then
          let d₀ := Fin.find (fun d : Fin (m + 1) ↦ vtOnesRight y d = Δ) h
          d₀.insertNth (α := fun _ ↦ Bool) false y
        else fun _ ↦ false
      else
        let target := Δ - vtOnesCount y - 1
        if h : ∃ d : Fin (m + 1), vtZerosLeft y d = target then
          let d₀ := Fin.find (fun d : Fin (m + 1) ↦ vtZerosLeft y d = target) h
          d₀.insertNth (α := fun _ ↦ Bool) true y
        else fun _ ↦ false := by rfl

/-- Exact single-deletion recovery: for every codeword `x ∈ vtCode (m + 1) a` and every
`y ∈ deletionChannel 1 x`, `vtDecode a y = x`. -/
theorem vtDecode_eq {m : ℕ} {a : ZMod (m + 2)} {x : Fin (m + 1) → Bool}
    (hx : x ∈ vtCode (m + 1) a) {y : Fin m → Bool} (hy : y ∈ deletionChannel 1 x) :
    vtDecode a y = x := by
  obtain ⟨d, rfl⟩ := mem_deletionChannel_one_iff.mp hy
  have hx_ins : d.insertNth (α := fun _ ↦ Bool) (x d) (d.removeNth x) = x :=
    (Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩)
  have hw := vtWeight_insertNth d (x d) (d.removeNth x)
  rw [hx_ins] at hw
  have hsynd : (vtWeight x : ZMod (m + 2)) = a := mem_vtCode_iff.mp hx
  rw [vtDecode_def]
  cases hxd : x d
  · simp only [hxd, Bool.false_eq_true, ↓reduceIte] at hw
    have hr_lt : vtOnesRight (d.removeNth x) d < m + 2 := by
      have h1 := vtOnesRight_le_vtOnesCount (d.removeNth x) d
      have h2 := vtOnesCount_add_vtZerosLeft_le (d.removeNth x) d
      omega
    have hΔ_eq : (a - (vtWeight (d.removeNth x) : ZMod (m + 2))).val =
        vtOnesRight (d.removeNth x) d := by
      have hz : a - (vtWeight (d.removeNth x) : ZMod (m + 2)) =
          (vtOnesRight (d.removeNth x) d : ZMod (m + 2)) := by
        rw [← hsynd, hw, Nat.cast_add, add_sub_cancel_left]
      rw [hz, ZMod.val_natCast_of_lt hr_lt]
    have hΔ_le : (a - (vtWeight (d.removeNth x) : ZMod (m + 2))).val ≤
        vtOnesCount (d.removeNth x) := by
      rw [hΔ_eq]; exact vtOnesRight_le_vtOnesCount _ _
    have hex : ∃ d' : Fin (m + 1), vtOnesRight (d.removeNth x) d' =
        (a - (vtWeight (d.removeNth x) : ZMod (m + 2))).val := ⟨d, hΔ_eq.symm⟩
    simp only [hΔ_le, ↓reduceIte, hex, ↓reduceDIte]
    have hspec := (Fin.find_spec hex).trans hΔ_eq
    rw [insertNth_false_eq_of_vtOnesRight_eq _ hspec, ← hxd, hx_ins]
  · simp only [hxd, ↓reduceIte] at hw
    let shift := vtOnesCount (d.removeNth x) + 1 + vtZerosLeft (d.removeNth x) d
    have hshift_lt : shift < m + 2 := by
      have h2 := vtOnesCount_add_vtZerosLeft_le (d.removeNth x) d
      dsimp [shift]; omega
    have hΔ_eq : (a - (vtWeight (d.removeNth x) : ZMod (m + 2))).val = shift := by
      have hz : a - (vtWeight (d.removeNth x) : ZMod (m + 2)) = (shift : ZMod (m + 2)) := by
        rw [← hsynd, hw, Nat.cast_add, add_sub_cancel_left]
      rw [hz, ZMod.val_natCast_of_lt hshift_lt]
    have hΔ_not_le : ¬ (a - (vtWeight (d.removeNth x) : ZMod (m + 2))).val ≤
        vtOnesCount (d.removeNth x) := by
      rw [hΔ_eq]; dsimp [shift]; omega
    have htarget : (a - (vtWeight (d.removeNth x) : ZMod (m + 2))).val -
        vtOnesCount (d.removeNth x) - 1 = vtZerosLeft (d.removeNth x) d := by
      rw [hΔ_eq]; dsimp [shift]; omega
    have hex : ∃ d' : Fin (m + 1), vtZerosLeft (d.removeNth x) d' =
        (a - (vtWeight (d.removeNth x) : ZMod (m + 2))).val -
          vtOnesCount (d.removeNth x) - 1 := ⟨d, htarget.symm⟩
    simp only [hΔ_not_le, ↓reduceIte, hex, ↓reduceDIte]
    have hspec := (Fin.find_spec hex).trans htarget
    rw [insertNth_true_eq_of_vtZerosLeft_eq _ hspec, ← hxd, hx_ins]

/-- Every Varshamov–Tenengolts code `vtCode N a` is a single-deletion code. -/
theorem isDeletionCode_vtCode (N : ℕ) (a : ZMod (N + 1)) : IsDeletionCode 1 (vtCode N a) := by
  rw [isDeletionCode_def]
  cases N with
  | zero =>
    intro c₁ _ c₂ _ hne
    exact (hne (Subsingleton.elim c₁ c₂)).elim
  | succ m =>
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    exact hne ((vtDecode_eq hc₁ hy₁).symm.trans (vtDecode_eq hc₂ hy₂))

/-- By Levenshtein's equivalence, every `vtCode N a` corrects any single insertion or deletion. -/
theorem isInsdelCode_vtCode (N : ℕ) (a : ZMod (N + 1)) : IsInsdelCode 1 (vtCode N a) :=
  (isDeletionCode_iff_isInsdelCode (vtCode N a)).mp (isDeletionCode_vtCode N a)

end VTDecoding

section GinzburgBound

private noncomputable def vtRoot (M k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / M)

private lemma vtRoot_zero (M : ℕ) : vtRoot M 0 = 1 := by
  simp [vtRoot]

private lemma vtRoot_add (M a b : ℕ) : vtRoot M (a + b) = vtRoot M a * vtRoot M b := by
  rw [vtRoot, vtRoot, vtRoot, Nat.cast_add, mul_add, add_div, Complex.exp_add]

private lemma vtRoot_pow (M s r : ℕ) : (vtRoot M s) ^ r = vtRoot M (r * s) := by
  induction r with
  | zero => simp [vtRoot_zero]
  | succ r ih => rw [pow_succ, ih, Nat.succ_mul, vtRoot_add]

private lemma norm_vtRoot (M k : ℕ) : ‖vtRoot M k‖ = 1 := by
  have heq : (2 : ℂ) * Real.pi * Complex.I * k / M =
      ((2 * Real.pi * k / M : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [vtRoot, heq, Complex.norm_exp_ofReal_mul_I]

private lemma sum_vtRoot_orthogonality {M : ℕ} (hM : M ≠ 0) (s : ℕ) :
    (∑ r ∈ Finset.range M, vtRoot M (r * s)) = if M ∣ s then (M : ℂ) else 0 := by
  simp_rw [← vtRoot_pow]
  split_ifs with hdvd
  · have h1 : vtRoot M s = 1 :=
      (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hM).mpr hdvd
    simp [h1]
  · have hne : vtRoot M s ≠ 1 :=
      mt (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hM).mp hdvd
    rw [geom_sum_eq hne, vtRoot_pow]
    have hM1 : vtRoot M (M * s) = 1 :=
      (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hM).mpr (dvd_mul_right M s)
    simp [hM1]

private lemma sum_bool_vtRoot (M r : ℕ) :
    ∀ N : ℕ, (∑ x : Fin N → Bool, vtRoot M (r * vtWeight x)) =
      ∏ i : Fin N, (1 + vtRoot M (r * (i.1 + 1)))
  | 0 => by simp [vtWeight, vtRoot_zero]
  | N + 1 => by
    have hsnoc : ∀ (b : Bool) (y : Fin N → Bool),
        vtRoot M (r * vtWeight ((Fin.snocEquiv fun _ : Fin (N + 1) ↦ Bool) (b, y))) =
          vtRoot M (r * vtWeight y) * if b then vtRoot M (r * (N + 1)) else 1 := by
      intro b y
      have hw : vtWeight ((Fin.snocEquiv fun _ : Fin (N + 1) ↦ Bool) (b, y)) =
          vtWeight y + if b then N + 1 else 0 := by
        rw [vtWeight_def, Fin.sum_univ_castSucc]
        simp [Fin.snocEquiv, vtWeight_def]
      rw [hw, mul_add, vtRoot_add]
      cases b <;> simp [vtRoot_zero]
    calc
      (∑ x : Fin (N + 1) → Bool, vtRoot M (r * vtWeight x))
          = ∑ p : Bool × (Fin N → Bool),
              vtRoot M (r * vtWeight ((Fin.snocEquiv fun _ : Fin (N + 1) ↦ Bool) p)) := by
            rw [← (Fin.snocEquiv fun _ : Fin (N + 1) ↦ Bool).sum_comp]
      _ = ∑ b : Bool, ∑ y : Fin N → Bool,
            vtRoot M (r * vtWeight y) * (if b then vtRoot M (r * (N + 1)) else 1) := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun y _ ↦ hsnoc b y
      _ = (∑ y : Fin N → Bool, vtRoot M (r * vtWeight y)) * (1 + vtRoot M (r * (N + 1))) := by
            simp_rw [← Finset.sum_mul]
            rw [Fintype.sum_bool]
            simp only [Bool.false_eq_true, ↓reduceIte]
            ring
      _ = ∏ i : Fin (N + 1), (1 + vtRoot M (r * (i.1 + 1))) := by
            rw [sum_bool_vtRoot M r N, Fin.prod_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]

private noncomputable def vtProdReal (N r : ℕ) : ℝ :=
  (∏ j ∈ Finset.Icc 1 (N / 2),
      (2 * (1 + Real.cos (2 * Real.pi * r * j / (N + 1))))) *
    (if Odd N then (if Even r then 2 else 0) else 1)

private lemma vtProdReal_nonneg (N r : ℕ) : 0 ≤ vtProdReal N r := by
  rw [vtProdReal]
  refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (by split_ifs <;> norm_num)
  linarith [Real.neg_one_le_cos (2 * Real.pi * r * j / (N + 1))]

private lemma vtProdReal_zero (N : ℕ) : vtProdReal N 0 = (2 : ℝ) ^ N := by
  rw [vtProdReal]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, Even.zero, ↓reduceIte]
  have hprod : (∏ _j ∈ Finset.Icc 1 (N / 2), (2 * (1 + 1) : ℝ)) = (2 : ℝ) ^ (2 * (N / 2)) := by
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, pow_mul]
    norm_num
  rw [hprod]
  by_cases hodd : Odd N
  · simp only [hodd, ↓reduceIte, ← pow_succ]
    congr 1; have ⟨k, hk⟩ := hodd; omega
  · simp only [hodd, ↓reduceIte, mul_one]
    congr 1; have ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd; omega

private lemma vtRoot_conj_pair {N r j : ℕ} (hj : j ≤ N + 1) :
    (1 + vtRoot (N + 1) (r * j)) * (1 + vtRoot (N + 1) (r * (N + 1 - j))) =
      ((2 * (1 + Real.cos (2 * Real.pi * r * j / (N + 1))) : ℝ) : ℂ) := by
  let θ : ℝ := 2 * Real.pi * r * j / (N + 1)
  have h1 : vtRoot (N + 1) (r * j) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [vtRoot]; congr 1; dsimp [θ]; push_cast; ring
  have h2 : vtRoot (N + 1) (r * (N + 1 - j)) = Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [vtRoot, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨r, ?_⟩
    have hcast : ((N + 1 - j : ℕ) : ℂ) = (N : ℂ) + 1 - j := by
      rw [Nat.cast_sub hj]; push_cast; rfl
    have hM : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    dsimp [θ]
    push_cast [hcast]
    field_simp [hM]
    ring
  rw [h1, h2]
  calc
    (1 + Complex.exp (↑θ * Complex.I)) * (1 + Complex.exp (-↑θ * Complex.I))
        = 1 + (Complex.exp (↑θ * Complex.I) + Complex.exp (-↑θ * Complex.I)) +
            Complex.exp (↑θ * Complex.I) * Complex.exp (-↑θ * Complex.I) := by ring
    _ = 1 + (Complex.exp (↑θ * Complex.I) + Complex.exp (-↑θ * Complex.I)) +
            Complex.exp (↑θ * Complex.I + -↑θ * Complex.I) := by rw [← Complex.exp_add]
    _ = 2 + 2 * Complex.cos θ := by rw [← Complex.two_cos]; simp; ring
    _ = ((2 * (1 + Real.cos θ) : ℝ) : ℂ) := by push_cast [Complex.ofReal_cos]; ring

private lemma vtRoot_mid_factor {k : ℕ} (r : ℕ) :
    (1 + vtRoot (2 * k + 2) (r * (k + 1))) = ((if Even r then (2 : ℝ) else 0) : ℂ) := by
  have hM : (2 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast (show 2 * k + 2 ≠ 0 by omega)
  by_cases hr : Even r
  · simp only [hr, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hr
    have heq : vtRoot (2 * k + 2) ((m + m) * (k + 1)) = Complex.exp 0 := by
      rw [vtRoot, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨m, ?_⟩
      push_cast; field_simp [hM]; ring
    rw [heq, Complex.exp_zero]; norm_num
  · simp only [hr, ↓reduceIte]
    have hodd : Odd r := Nat.not_even_iff_odd.mp hr
    obtain ⟨m, rfl⟩ := hodd
    have heq : vtRoot (2 * k + 2) ((2 * m + 1) * (k + 1)) =
        Complex.exp (Real.pi * Complex.I) := by
      rw [vtRoot, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨m, ?_⟩
      push_cast; field_simp [hM]; ring
    rw [heq, Complex.exp_pi_mul_I]; norm_num

private lemma prod_vtRoot_eq_vtProdReal (N r : ℕ) :
    (∏ i : Fin N, (1 + vtRoot (N + 1) (r * (i.1 + 1)))) = (vtProdReal N r : ℂ) := by
  have hreindex : (∏ i : Fin N, (1 + vtRoot (N + 1) (r * (i.1 + 1)))) =
      ∏ j ∈ Finset.Icc 1 N, (1 + vtRoot (N + 1) (r * j)) := by
    refine Finset.prod_bij (fun (i : Fin N) _ ↦ i.1 + 1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  rw [hreindex, vtProdReal, Complex.ofReal_mul, Complex.ofReal_prod]
  let L := Finset.Icc 1 (N / 2)
  let R := Finset.Icc (N - N / 2 + 1) N
  have hR_bij : (∏ j ∈ R, (1 + vtRoot (N + 1) (r * j))) =
      ∏ j ∈ L, (1 + vtRoot (N + 1) (r * (N + 1 - j))) := by
    refine (Finset.prod_bij (fun j _ ↦ N + 1 - j)
      (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · obtain ⟨_, h1⟩ := Finset.mem_Icc.mp hj₁
      obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hj₂
      omega
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      exact ⟨N + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  by_cases hodd : Odd N
  · simp only [hodd, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hodd
    have hk_div : (2 * k + 1) / 2 = k := by omega
    have hsplit : Finset.Icc 1 (2 * k + 1) = L ∪ ({k + 1} ∪ R) := by
      ext j; simp only [L, R, hk_div, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    have hd1 : Disjoint L ({k + 1} ∪ R) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [L, R, hk_div, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hj1 hj2
      omega
    have hd2 : Disjoint ({k + 1} : Finset ℕ) R := by
      rw [Finset.disjoint_singleton_left, Finset.mem_Icc]
      change ¬ (2 * k + 1 - (2 * k + 1) / 2 + 1 ≤ k + 1 ∧ k + 1 ≤ 2 * k + 1)
      omega
    rw [hsplit, Finset.prod_union hd1, Finset.prod_union hd2,
      Finset.prod_singleton, mul_comm (1 + vtRoot _ _) _, ← mul_assoc, hR_bij,
      ← Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ 2 * k + 1 + 1 := by
        obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hj; omega
      exact vtRoot_conj_pair hj_le
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
      exact (vtRoot_mid_factor (k := k) r).trans (by split_ifs <;> simp)
  · simp only [hodd, ↓reduceIte, Complex.ofReal_one, mul_one]
    have heven : Even N := Nat.not_odd_iff_even.mp hodd
    obtain ⟨k, hk⟩ := heven
    have hN2 : N = 2 * k := by omega
    subst hN2
    have hk_div : (2 * k) / 2 = k := by omega
    have hsplit : Finset.Icc 1 (2 * k) = L ∪ R := by
      ext j; simp only [L, R, hk_div, Finset.mem_Icc, Finset.mem_union]; omega
    have hd : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [L, R, hk_div, Finset.mem_Icc] at hj1 hj2; omega
    rw [hsplit, Finset.prod_union hd, hR_bij, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ 2 * k + 1 := by
      obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hj; omega
    exact vtRoot_conj_pair hj_le

private lemma vtCode_card_character_formula (N : ℕ) (a : ZMod (N + 1)) :
    ((N + 1 : ℕ) : ℂ) * ((vtCode N a).ncard : ℂ) =
      ∑ r ∈ Finset.range (N + 1),
        vtRoot (N + 1) (r * (N + 1 - a.val)) * (vtProdReal N r : ℂ) := by
  let M := N + 1
  have hM : M ≠ 0 := Nat.succ_ne_zero N
  let t := M - a.val
  have ha_lt : a.val < M := ZMod.val_lt a
  have hdvd_iff : ∀ x : Fin N → Bool, M ∣ vtWeight x + t ↔ x ∈ vtCode N a := fun x ↦ by
    rw [mem_vtCode_iff, vtSyndrome_def, ← ZMod.natCast_eq_zero_iff]
    push_cast
    have ht_cast : (t : ZMod M) = -a := by
      have hsub : ((M - a.val : ℕ) : ZMod M) = (M : ZMod M) - (a.val : ZMod M) :=
        Nat.cast_sub (le_of_lt ha_lt)
      dsimp [t]; rw [hsub, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    rw [ht_cast]
    exact ⟨fun h ↦ eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h),
      fun h ↦ by simp [h]⟩
  have hncard : (vtCode N a).ncard =
      (Finset.univ.filter fun x : Fin N → Bool ↦ x ∈ vtCode N a).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext x; simp
  calc
    ((M : ℕ) : ℂ) * ((vtCode N a).ncard : ℂ)
        = ∑ x : Fin N → Bool, if x ∈ vtCode N a then (M : ℂ) else 0 := by
          rw [hncard, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul, mul_comm]
    _ = ∑ x : Fin N → Bool, ∑ r ∈ Finset.range M, vtRoot M (r * (vtWeight x + t)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [sum_vtRoot_orthogonality hM, if_congr (hdvd_iff x) rfl rfl]
    _ = ∑ r ∈ Finset.range M, ∑ x : Fin N → Bool,
          vtRoot M (r * t) * vtRoot M (r * vtWeight x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          rw [mul_add, vtRoot_add, mul_comm]
    _ = ∑ r ∈ Finset.range M, vtRoot M (r * t) * (vtProdReal N r : ℂ) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.mul_sum, sum_bool_vtRoot, prod_vtRoot_eq_vtProdReal]

private lemma real_card_vtCode_zero (N : ℕ) :
    (((N + 1) * (vtCode N 0).ncard : ℕ) : ℝ) =
      ∑ r ∈ Finset.range (N + 1), vtProdReal N r := by
  have h0 := vtCode_card_character_formula N 0
  have hroot : ∀ r : ℕ, vtRoot (N + 1) (r * (N + 1 - (0 : ZMod (N + 1)).val)) = 1 := fun r ↦ by
    rw [ZMod.val_zero, Nat.sub_zero]
    exact (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (Nat.succ_ne_zero N)).mpr (dvd_mul_left _ _)
  simp_rw [hroot, one_mul] at h0
  have hcast : (((N + 1) * (vtCode N 0).ncard : ℕ) : ℂ) =
      (((∑ r ∈ Finset.range (N + 1), vtProdReal N r : ℝ)) : ℂ) := by
    rw [Nat.cast_mul, h0, Complex.ofReal_sum]
  exact Complex.ofReal_injective (by simpa using hcast)

/-- Zero-syndrome maximality: for every block length `N` and every syndrome `a : ZMod (N + 1)`,
`|VT_a(N)| ≤ |VT_0(N)|`. -/
theorem ncard_vtCode_le_ncard_vtCode_zero (N : ℕ) (a : ZMod (N + 1)) :
    (vtCode N a).ncard ≤ (vtCode N 0).ncard := by
  have hchar := congrArg Norm.norm (vtCode_card_character_formula N a)
  have hnorm_lhs : ‖((N + 1 : ℕ) : ℂ) * ((vtCode N a).ncard : ℂ)‖ =
      (((N + 1) * (vtCode N a).ncard : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Complex.norm_natCast]
  rw [hnorm_lhs] at hchar
  have hle : (((N + 1) * (vtCode N a).ncard : ℕ) : ℝ) ≤
      ∑ r ∈ Finset.range (N + 1), vtProdReal N r := by
    rw [hchar]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_))
    rw [norm_mul, norm_vtRoot, one_mul, Complex.norm_of_nonneg (vtProdReal_nonneg N r)]
  rw [← real_card_vtCode_zero N] at hle
  have hnat : (N + 1) * (vtCode N a).ncard ≤ (N + 1) * (vtCode N 0).ncard := by
    exact_mod_cast hle
  exact Nat.le_of_mul_le_mul_left hnat (Nat.succ_pos N)

/-- Ginzburg's exact lower bound (1967): for every block length `N`, the zero-syndrome
Varshamov–Tenengolts code `VT_0(N)` satisfies `2 ^ N ≤ (N + 1) * |VT_0(N)|`. -/
theorem two_pow_le_succ_mul_ncard_vtCode_zero (N : ℕ) :
    2 ^ N ≤ (N + 1) * (vtCode N 0).ncard := by
  have h0_mem : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
  have hreal : (2 : ℝ) ^ N ≤ (((N + 1) * (vtCode N 0).ncard : ℕ) : ℝ) := by
    rw [real_card_vtCode_zero N, ← vtProdReal_zero N]
    exact Finset.single_le_sum (fun r _ ↦ vtProdReal_nonneg N r) h0_mem
  exact_mod_cast hreal

/-- Consequently `maxDeletionCodeCard N 1 * (N + 1) ≥ 2 ^ N` for every `N`. -/
theorem two_pow_le_succ_mul_maxDeletionCodeCard_one (N : ℕ) :
    2 ^ N ≤ (N + 1) * maxDeletionCodeCard N 1 := by
  have hbdd : BddAbove {M : ℕ | ∃ C : Set (Fin N → Bool), IsDeletionCode 1 C ∧ C.ncard = M} := by
    refine ⟨2 ^ N, ?_⟩
    rintro M ⟨C, -, rfl⟩
    calc C.ncard ≤ (Set.univ : Set (Fin N → Bool)).ncard := Set.ncard_le_ncard (Set.subset_univ C)
      _ = 2 ^ N := by simp [Set.ncard_univ]
  have hle : (vtCode N 0).ncard ≤ maxDeletionCodeCard N 1 := by
    rw [maxDeletionCodeCard_def]
    exact le_csSup hbdd ⟨vtCode N 0, isDeletionCode_vtCode N 0, rfl⟩
  exact (two_pow_le_succ_mul_ncard_vtCode_zero N).trans (Nat.mul_le_mul_left (N + 1) hle)

/-- Sharpness of single-deletion capability: `VT_0(4)` fails to correct `2` deletions, witnessed by
`0110` and `1001` sharing the length-`2` subsequence `01`. -/
theorem not_isDeletionCode_two_vtCode_zero : ¬ IsDeletionCode 2 (vtCode 4 0) := by
  let c₁ : Fin 4 → Bool := ![false, true, true, false]
  let c₂ : Fin 4 → Bool := ![true, false, false, true]
  let y : Fin 2 → Bool := ![false, true]
  have hc₁ : c₁ ∈ vtCode 4 0 := by decide
  have hc₂ : c₂ ∈ vtCode 4 0 := by decide
  have hne : c₁ ≠ c₂ := fun h ↦ by simpa [c₁, c₂] using congrFun h 0
  have hy₁ : y ∈ deletionChannel 2 c₁ := by
    rw [mem_deletionChannel_iff]; decide
  have hy₂ : y ∈ deletionChannel 2 c₂ := by
    rw [mem_deletionChannel_iff]; decide
  intro hcode
  rw [isDeletionCode_def] at hcode
  exact Set.disjoint_left.mp (hcode c₁ hc₁ c₂ hc₂ hne) hy₁ hy₂

end GinzburgBound

end PaperLib.DeletionCode
