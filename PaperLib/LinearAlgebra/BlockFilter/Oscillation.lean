module

public import PaperLib.LinearAlgebra.BlockFilter.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Coordinate Oscillation and Asymptotic Pairs on Block Subspaces

This module develops coordinate oscillation invariants with respect to an `ℕ`-indexed basis
`e : Module.Basis ℕ F E` over a field `F`, proves the oscillation thickness theorem of
Laflamme--Nguyen Van Thé--Pouzet--Sauer [MR2737185] on `supportOsc` and existence of
nonzero-scalar-invariant asymptotic pairs when `2 < Cardinal.mk F`, and contrasts this with
index-adjacent oscillation `literalOsc` and field-size sharpness over `ZMod 2`:

1. **Thick sets of natural numbers (`Set.IsThickNat`) and field-size characterization**:
   `Set.IsThickNat S` (`∀ n, ∃ a, Set.Ico a (a + n) ⊆ S`), `Set.exists_even_odd_of_isThickNat`,
   and the equivalence `two_lt_cardinal_iff_exists_ne_zero_ne_one` (`(2 : Cardinal) < #F ↔
   ∃ c : F, c ≠ 0 ∧ c ≠ 1`).
2. **Literal vs support oscillation (`literalOsc`, `supportOsc`, `firstCoeff`, `lastCoeff`)**:
   - `literalOsc e v`: index-adjacent count `|{i ∈ supp e v | e.repr v i ≠ e.repr v (i + 1)}|`.
   - `supportOsc e v`: the support-adjacent count of coefficient changes along the strictly
     increasing enumeration `(supp e v).sort (· ≤ ·)`.
   - Zero evaluation (`literalOsc_zero`, `supportOsc_zero`), nonzero-scalar invariance
     (`literalOsc_smul`, `supportOsc_smul`), and block-concatenation additivity
     (`supportOsc_add_of_supp_lt`, `supportOsc_sum_range`).
3. **Oscillation thickness (`supportOsc_thick_on_infinite_submodule`)**: whenever
   `2 < Cardinal.mk F` (equivalently `∃ c : F, c ≠ 0 ∧ c ≠ 1`) and `V : Submodule F E` satisfies
   `¬ Module.Finite F V`, the image `supportOsc e '' ((V : Set E) \ {0})` contains arbitrarily
   long contiguous intervals (`supportOsc_thick_on_infinite_submodule`,
   `isThickNat_image_supportOsc`).
4. **Asymptotic pair (`evenSupportOscSet`, `oddSupportOscSet`)**: disjointness, nonzero-scalar
   invariance, and nontrivial intersection with `(V : Set E) \ {0}` for every non-finitely-generated
   submodule `V`.
5. **Separation and sharpness witnesses**:
   - `not_even_odd_asymptotic_literalOsc`: on `V = span {e (4 * n) + e (4 * n + 2)}` in `ℕ →₀ F`,
     `¬ Module.Finite F V` while `literalOsc` is everywhere even on `V \ {0}` and fails thickness.
   - `supportOsc_eq_zero_of_card_two` and `oddSupportOscSet_eq_empty_of_card_two`: when
     `Cardinal.mk F ≤ 2` (in particular over `ZMod 2`), `supportOsc e v = 0` for all `v` and
     `oddSupportOscSet e = ∅`.
   - `exists_supportOsc_zmod3_witness`: positive witness over `ZMod 3`.

## Main declarations

- `Set.IsThickNat`, `Set.isThickNat_def`, `Set.isThickNat_iff`,
  `Set.exists_even_odd_of_isThickNat`
- `LinearAlgebra.two_lt_cardinal_iff_exists_ne_zero_ne_one`
- `LinearAlgebra.literalOsc`, `LinearAlgebra.literalOsc_def`, `LinearAlgebra.literalOsc_zero`,
  `LinearAlgebra.literalOsc_smul`
- `LinearAlgebra.firstCoeff`, `LinearAlgebra.lastCoeff`, `LinearAlgebra.supportOsc`,
  `LinearAlgebra.supportOsc_def`, `LinearAlgebra.supportOsc_zero`, `LinearAlgebra.supportOsc_smul`,
  `LinearAlgebra.supportOsc_add_of_supp_lt`, `LinearAlgebra.supportOsc_sum_range`
- `LinearAlgebra.supportOsc_thick_on_infinite_submodule`,
  `LinearAlgebra.isThickNat_image_supportOsc`
- `LinearAlgebra.evenSupportOscSet`, `LinearAlgebra.oddSupportOscSet`,
  `LinearAlgebra.disjoint_evenSupportOscSet_oddSupportOscSet`,
  `LinearAlgebra.smul_mem_evenSupportOscSet_iff`, `LinearAlgebra.smul_mem_oddSupportOscSet_iff`,
  `LinearAlgebra.exists_mem_evenSupportOscSet_of_not_finite`,
  `LinearAlgebra.exists_mem_oddSupportOscSet_of_not_finite`
- `LinearAlgebra.not_even_odd_asymptotic_literalOsc`,
  `LinearAlgebra.supportOsc_eq_zero_of_card_two`,
  `LinearAlgebra.oddSupportOscSet_eq_empty_of_card_two`,
  `LinearAlgebra.exists_supportOsc_zmod3_witness`
-/

@[expose] public section

/-! ### 1. Thick subsets of `ℕ` (`Set.IsThickNat`) -/

namespace Set

/-- A subset `S : Set ℕ` is *thick* if it contains contiguous intervals `[a, a + n)` of every
length `n : ℕ`. -/
def IsThickNat (S : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ a : ℕ, Set.Ico a (a + n) ⊆ S

lemma isThickNat_def (S : Set ℕ) :
    S.IsThickNat = (∀ n : ℕ, ∃ a : ℕ, Set.Ico a (a + n) ⊆ S) := rfl

@[simp, grind =] lemma isThickNat_iff {S : Set ℕ} :
    S.IsThickNat ↔ ∀ n : ℕ, ∃ a : ℕ, Set.Ico a (a + n) ⊆ S := Iff.rfl

lemma IsThickNat.mono {S T : Set ℕ} (hS : S.IsThickNat) (hST : S ⊆ T) : T.IsThickNat :=
  fun n ↦ let ⟨a, ha⟩ := hS n; ⟨a, ha.trans hST⟩

/-- Every thick subset of `ℕ` contains both an even natural number and an odd natural number. -/
theorem exists_even_odd_of_isThickNat {S : Set ℕ} (hS : S.IsThickNat) :
    (∃ m ∈ S, Even m) ∧ (∃ k ∈ S, Odd k) := by
  obtain ⟨a, ha⟩ := hS 2
  have ha0 : a ∈ S := ha (Set.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  have ha1 : a + 1 ∈ S := ha (Set.mem_Ico.mpr ⟨by omega, by omega⟩)
  rcases Nat.even_or_odd a with heven | hodd
  · exact ⟨⟨a, ha0, heven⟩, ⟨a + 1, ha1, heven.add_one⟩⟩
  · exact ⟨⟨a + 1, ha1, hodd.add_one⟩, ⟨a, ha0, hodd⟩⟩

lemma not_isThickNat_of_forall_even {S : Set ℕ} (hS : ∀ k ∈ S, Even k) : ¬ S.IsThickNat := by
  intro hthick
  obtain ⟨_, k, hkS, hk_odd⟩ := exists_even_odd_of_isThickNat hthick
  exact (Nat.not_odd_iff_even.mpr (hS k hkS)) hk_odd

end Set

namespace LinearAlgebra

/-! ### 2. Field cardinality threshold (`2 < Cardinal.mk F`) -/

section FieldCardinality

/-- A nontrivial ring `F` has cardinality strictly greater than `2` if and only if there exists
an element `c : F` distinct from `0` and `1`. -/
theorem two_lt_cardinal_iff_exists_ne_zero_ne_one {F : Type*} [Ring F] [Nontrivial F] :
    (2 : Cardinal) < Cardinal.mk F ↔ ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
  classical
  constructor
  · intro hlt
    have hthree : (3 : Cardinal) ≤ Cardinal.mk F := by
      rw [← show ((2 : ℕ) + 1 : Cardinal) = 3 by norm_num]
      exact Cardinal.natCast_add_one_le_iff.mpr (by simpa using hlt)
    exact Cardinal.exists_ne_ne_of_three_le hthree 0 1
  · rintro ⟨c, hc0, hc1⟩
    let s : Finset F := {0, 1, c}
    have hcard : s.card = 3 := by
      have h01 : (0 : F) ∉ ({1, c} : Finset F) := by
        simp [zero_ne_one, hc0.symm]
      have h1c : (1 : F) ∉ ({c} : Finset F) := by
        simp [hc1.symm]
      simp [s, Finset.card_insert_of_notMem, h01, h1c]
    have hle : (3 : Cardinal) ≤ Cardinal.mk F := by
      calc
        (3 : Cardinal) = (s.card : Cardinal) := by rw [hcard]; norm_num
        _ = Cardinal.mk (s : Set F) := Cardinal.mk_coe_finset.symm
        _ ≤ Cardinal.mk F := Cardinal.mk_set_le (s : Set F)
    have hlt : (2 : Cardinal) < (3 : Cardinal) := by norm_num
    exact lt_of_lt_of_le hlt hle

lemma cardinal_le_two_iff_forall_eq_zero_or_one {F : Type*} [Ring F] [Nontrivial F] :
    Cardinal.mk F ≤ 2 ↔ ∀ c : F, c = 0 ∨ c = 1 := by
  rw [← not_lt, two_lt_cardinal_iff_exists_ne_zero_ne_one]
  push Not
  exact ⟨fun h c ↦ Classical.or_iff_not_imp_left.mpr (h c),
    fun h c hc0 ↦ (h c).resolve_left hc0⟩

end FieldCardinality

/-! ### 3. Literal and support oscillation, boundary coefficients, and additivity -/

section OscillationDefs

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Index-adjacent oscillation count `|{i ∈ supp e v | e.repr v i ≠ e.repr v (i + 1)}|`.
Comparing `i` and `i + 1` in `ℕ` rather than consecutive elements of `supp e v` makes this
invariant fail thickness on gapped block subspaces (`not_even_odd_asymptotic_literalOsc`). -/
noncomputable def literalOsc (e : Module.Basis ℕ F E) (v : E) : ℕ :=
  (@Finset.filter ℕ (fun i ↦ e.repr v i ≠ e.repr v (i + 1)) (Classical.decPred _)
    (supp e v)).card

lemma literalOsc_def (e : Module.Basis ℕ F E) (v : E) :
    literalOsc e v =
      (@Finset.filter ℕ (fun i ↦ e.repr v i ≠ e.repr v (i + 1)) (Classical.decPred _)
        (supp e v)).card := rfl

lemma literalOsc_eq_card_filter [DecidableEq F] (e : Module.Basis ℕ F E) (v : E) :
    literalOsc e v = ((supp e v).filter (fun i ↦ e.repr v i ≠ e.repr v (i + 1))).card := by
  rw [literalOsc_def]; convert rfl

@[simp, grind =] lemma literalOsc_zero (e : Module.Basis ℕ F E) : literalOsc e 0 = 0 := by
  simp [literalOsc_def]

/-- Scaling by a nonzero scalar preserves `literalOsc e v`. -/
@[simp, grind =] lemma literalOsc_smul (e : Module.Basis ℕ F E) {c : F} (hc : c ≠ 0) (v : E) :
    literalOsc e (c • v) = literalOsc e v := by
  classical
  rw [literalOsc_eq_card_filter, literalOsc_eq_card_filter, supp_smul e hc]
  congr 1; ext i
  simp only [Finset.mem_filter, map_smul, Finsupp.smul_apply, smul_eq_mul, ne_eq,
    mul_eq_mul_left_iff, hc, or_false]

@[simp, grind =] lemma literalOsc_neg (e : Module.Basis ℕ F E) (v : E) :
    literalOsc e (-v) = literalOsc e v := by
  rw [← neg_one_smul F v, literalOsc_smul e (neg_ne_zero.mpr one_ne_zero)]

@[simp, grind =] lemma literalOsc_basis (e : Module.Basis ℕ F E) (n : ℕ) :
    literalOsc e (e n) = 1 := by
  classical
  rw [literalOsc_eq_card_filter, supp_basis]
  simp [Finset.filter_singleton]

lemma literalOsc_le_card_supp (e : Module.Basis ℕ F E) (v : E) :
    literalOsc e v ≤ (supp e v).card := by
  classical
  rw [literalOsc_eq_card_filter]
  exact Finset.card_filter_le _ _

lemma literalOsc_eq_card_supp_of_forall_add_one_notMem {e : Module.Basis ℕ F E} {v : E}
    (h : ∀ i ∈ supp e v, i + 1 ∉ supp e v) : literalOsc e v = (supp e v).card := by
  classical
  rw [literalOsc_eq_card_filter]
  congr 1
  rw [Finset.filter_eq_self]
  intro i hi
  have hi1 : e.repr v (i + 1) = 0 := not_not.mp ((mem_supp_iff.not).mp (h i hi))
  rw [hi1]
  exact mem_supp_iff.mp hi

/-- First nonzero coordinate coefficient of a nonzero vector `v : E` with respect to `e`. -/
noncomputable def firstCoeff (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) : F :=
  e.repr v (suppMin e v hv)

lemma firstCoeff_def (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) :
    firstCoeff e v hv = e.repr v (suppMin e v hv) := rfl

lemma firstCoeff_ne_zero (e : Module.Basis ℕ F E) {v : E} (hv : v ≠ 0) :
    firstCoeff e v hv ≠ 0 := mem_supp_iff.mp (suppMin_mem e hv)

@[simp, grind =] lemma firstCoeff_smul (e : Module.Basis ℕ F E) {c : F} (hc : c ≠ 0) {v : E}
    (hv : v ≠ 0) (hcv : c • v ≠ 0 := smul_ne_zero hc hv) :
    firstCoeff e (c • v) hcv = c * firstCoeff e v hv := by
  simp [firstCoeff_def, suppMin_smul e hc hv]

@[simp, grind =] lemma firstCoeff_basis (e : Module.Basis ℕ F E) (n : ℕ) :
    firstCoeff e (e n) (basis_ne_zero e n) = 1 := by simp [firstCoeff_def]

/-- Last nonzero coordinate coefficient of a nonzero vector `v : E` with respect to `e`. -/
noncomputable def lastCoeff (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) : F :=
  e.repr v (suppMax e v hv)

lemma lastCoeff_def (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) :
    lastCoeff e v hv = e.repr v (suppMax e v hv) := rfl

lemma lastCoeff_ne_zero (e : Module.Basis ℕ F E) {v : E} (hv : v ≠ 0) :
    lastCoeff e v hv ≠ 0 := mem_supp_iff.mp (suppMax_mem e hv)

@[simp, grind =] lemma lastCoeff_smul (e : Module.Basis ℕ F E) {c : F} (hc : c ≠ 0) {v : E}
    (hv : v ≠ 0) (hcv : c • v ≠ 0 := smul_ne_zero hc hv) :
    lastCoeff e (c • v) hcv = c * lastCoeff e v hv := by
  simp [lastCoeff_def, suppMax_smul e hc hv]

@[simp, grind =] lemma lastCoeff_basis (e : Module.Basis ℕ F E) (n : ℕ) :
    lastCoeff e (e n) (basis_ne_zero e n) = 1 := by simp [lastCoeff_def]

/-- Number of index jumps along the strictly increasing enumeration `(supp e v).sort (· ≤ ·)` of
`supp e v`: counts `k < l.length - 1` (equivalently `k + 1 < l.length`) such that
`e.repr v l[k] ≠ e.repr v l[k + 1]`. -/
noncomputable def supportOsc (e : Module.Basis ℕ F E) (v : E) : ℕ :=
  let l := (supp e v).sort (· ≤ ·)
  (@Finset.filter (Fin (l.length - 1))
    (fun k ↦ e.repr v (l[k.1]'(by omega)) ≠ e.repr v (l[k.1 + 1]'(by omega)))
    (Classical.decPred _) Finset.univ).card

lemma supportOsc_def (e : Module.Basis ℕ F E) (v : E) :
    supportOsc e v =
      let l := (supp e v).sort (· ≤ ·)
      (@Finset.filter (Fin (l.length - 1))
        (fun k ↦ e.repr v (l[k.1]'(by omega)) ≠ e.repr v (l[k.1 + 1]'(by omega)))
        (Classical.decPred _) Finset.univ).card := rfl

lemma supportOsc_eq_card_fin [DecidableEq F] (e : Module.Basis ℕ F E) (v : E) :
    supportOsc e v =
      let l := (supp e v).sort (· ≤ ·)
      (Finset.univ.filter fun k : Fin (l.length - 1) ↦
        e.repr v (l[k.1]'(by omega)) ≠ e.repr v (l[k.1 + 1]'(by omega))).card := by
  rw [supportOsc_def]
  dsimp only
  rw [Finset.card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : e.repr v (((supp e v).sort (· ≤ ·))[k.1]'(by omega)) ≠
      e.repr v (((supp e v).sort (· ≤ ·))[k.1 + 1]'(by omega)) <;>
    simp [hk]

private def adjCount {α : Type*} (p : α → α → Prop) [DecidableRel p] : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if p a b then 1 else 0) + adjCount p (b :: t)

private lemma adjCount_congr {α : Type*} {p q : α → α → Prop} [DecidableRel p] [DecidableRel q]
    {l : List α} (h : ∀ a ∈ l, ∀ b ∈ l, p a b ↔ q a b) : adjCount p l = adjCount q l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      simp only [adjCount]
      have hab : p a b ↔ q a b :=
        h a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
      have htail := ih fun x hx y hy ↦
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      simp only [hab, htail]

private lemma adjCount_append {α : Type*} (p : α → α → Prop) [DecidableRel p] :
    ∀ {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      adjCount p (l₁ ++ l₂) =
        adjCount p l₁ + adjCount p l₂ + if p (l₁.getLast h₁) (l₂.head h₂) then 1 else 0
  | [], _, h₁, _ => False.elim (h₁ rfl)
  | [a], l₂, _, h₂ => by
    cases l₂ with
    | nil => exact False.elim (h₂ rfl)
    | cons b t₂ =>
      simp only [List.cons_append, List.nil_append, adjCount, List.getLast_singleton,
        List.head_cons, zero_add]
      exact Nat.add_comm _ _
  | a :: a' :: t₁, l₂, _, h₂ => by
    have h₁' : a' :: t₁ ≠ [] := List.cons_ne_nil _ _
    have ih := adjCount_append p h₁' h₂
    have hcons : ((a :: a' :: t₁) ++ l₂) = a :: ((a' :: t₁) ++ l₂) := rfl
    have hhead : ((a' :: t₁) ++ l₂) = a' :: (t₁ ++ l₂) := rfl
    have hlast : (a :: a' :: t₁).getLast (List.cons_ne_nil _ _) = (a' :: t₁).getLast h₁' :=
      List.getLast_cons h₁'
    rw [hcons, hhead]
    simp only [adjCount]
    rw [← hhead, ih, hlast]
    omega

private lemma card_fin_filter_eq_adjCount {α : Type*} (p : α → α → Prop) [DecidableRel p] :
    ∀ l : List α,
      (Finset.univ.filter fun k : Fin (l.length - 1) ↦
        p (l[k.1]'(by omega)) (l[k.1 + 1]'(by omega))).card = adjCount p l
  | [] => by simp [adjCount]
  | [a] => by simp [adjCount]
  | a :: b :: t => by
    rw [Finset.card_filter]
    have hlen1 : (a :: b :: t).length - 1 = t.length + 1 := by simp
    have hlen2 : (b :: t).length - 1 = t.length := by simp
    let f : Fin ((a :: b :: t).length - 1) → ℕ := fun k ↦
      if p ((a :: b :: t)[k.1]'(by have hk := k.2; simp only [List.length_cons] at hk; omega))
          ((a :: b :: t)[k.1 + 1]'(by have hk := k.2; simp only [List.length_cons] at hk; omega))
      then 1 else 0
    have hcast :
        (∑ k : Fin ((a :: b :: t).length - 1), f k) =
          ∑ k : Fin (t.length + 1), f (k.cast hlen1.symm) := (Fin.sum_congr' f hlen1).symm
    change (∑ k : Fin ((a :: b :: t).length - 1), f k) =
      (if p a b then 1 else 0) + adjCount p (b :: t)
    rw [hcast, Fin.sum_univ_succ]
    congr 1
    have ih := card_fin_filter_eq_adjCount p (b :: t)
    rw [Finset.card_filter] at ih
    let g : Fin ((b :: t).length - 1) → ℕ := fun k ↦
      if p ((b :: t)[k.1]'(by have hk := k.2; simp only [List.length_cons] at hk; omega))
          ((b :: t)[k.1 + 1]'(by have hk := k.2; simp only [List.length_cons] at hk; omega))
      then 1 else 0
    have hcast2 :
        (∑ k : Fin t.length, f (k.succ.cast hlen1.symm)) =
          ∑ k : Fin ((b :: t).length - 1), g k := by
      rw [← Fin.sum_congr' g hlen2]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    exact hcast2.trans ih

private lemma card_range_filter_eq_adjCount {α : Type*} (p : α → α → Prop) [DecidableRel p] :
    ∀ l : List α,
      ((Finset.range (l.length - 1)).filter fun k ↦
        if hk : k + 1 < l.length then p (l[k]'(Nat.lt_of_succ_lt hk)) (l[k + 1]'hk)
        else False).card = adjCount p l
  | [] => by simp [adjCount]
  | [a] => by simp [adjCount]
  | a :: b :: t => by
    rw [Finset.card_filter, show (a :: b :: t).length - 1 = t.length + 1 by simp,
      Finset.sum_range_succ']
    have ih := card_range_filter_eq_adjCount p (b :: t)
    rw [Finset.card_filter, show (b :: t).length - 1 = t.length by simp] at ih
    simp only [Nat.zero_add, List.length_cons, lt_add_iff_pos_left, add_pos_iff, zero_lt_one,
      or_true, ↓reduceDIte, List.getElem_cons_zero]
    rw [Nat.add_comm]
    simp only [adjCount]
    congr 1
    rw [← ih]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    simp [show k + 1 + 1 < t.length + 1 + 1 by omega, show k + 1 < t.length + 1 by omega]

private lemma supportOsc_eq_adjCount [DecidableEq F] (e : Module.Basis ℕ F E) (v : E) :
    supportOsc e v =
      adjCount (fun a b ↦ e.repr v a ≠ e.repr v b) ((supp e v).sort (· ≤ ·)) := by
  rw [supportOsc_eq_card_fin]
  exact card_fin_filter_eq_adjCount (fun a b ↦ e.repr v a ≠ e.repr v b)
    ((supp e v).sort (· ≤ ·))

lemma supportOsc_eq_card_range [DecidableEq F] (e : Module.Basis ℕ F E) (v : E) :
    supportOsc e v =
      let l := (supp e v).sort (· ≤ ·)
      ((Finset.range (l.length - 1)).filter fun k ↦
        if hk : k + 1 < l.length then
          e.repr v (l[k]'(Nat.lt_of_succ_lt hk)) ≠ e.repr v (l[k + 1]'hk)
        else False).card := by
  dsimp only
  rw [supportOsc_eq_adjCount,
    ← card_range_filter_eq_adjCount (fun a b ↦ e.repr v a ≠ e.repr v b) ((supp e v).sort (· ≤ ·))]

@[simp, grind =] lemma supportOsc_zero (e : Module.Basis ℕ F E) : supportOsc e 0 = 0 := by
  classical
  rw [supportOsc_eq_adjCount, supp_zero, Finset.sort_empty, adjCount]

@[simp, grind =] lemma supportOsc_basis (e : Module.Basis ℕ F E) (n : ℕ) :
    supportOsc e (e n) = 0 := by
  classical
  rw [supportOsc_eq_adjCount, supp_basis, Finset.sort_singleton, adjCount]

lemma supportOsc_eq_zero_of_card_supp_le_one {e : Module.Basis ℕ F E} {v : E}
    (hcard : (supp e v).card ≤ 1) : supportOsc e v = 0 := by
  classical
  rw [supportOsc_eq_card_fin]
  have hlen : ((supp e v).sort (· ≤ ·)).length - 1 = 0 := by rw [Finset.length_sort]; omega
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro k; have hk := k.2; omega

/-- Scaling by a nonzero scalar preserves `supportOsc e v`. -/
@[simp, grind =] lemma supportOsc_smul (e : Module.Basis ℕ F E) {c : F} (hc : c ≠ 0) (v : E) :
    supportOsc e (c • v) = supportOsc e v := by
  classical
  rw [supportOsc_eq_adjCount, supportOsc_eq_adjCount, supp_smul e hc]
  refine adjCount_congr fun a _ b _ ↦ ?_
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, ne_eq, mul_eq_mul_left_iff, hc, or_false]

@[simp, grind =] lemma supportOsc_neg (e : Module.Basis ℕ F E) (v : E) :
    supportOsc e (-v) = supportOsc e v := by
  rw [← neg_one_smul F v, supportOsc_smul e (neg_ne_zero.mpr one_ne_zero)]

lemma supp_add_eq_union_of_disjoint (e : Module.Basis ℕ F E) {x y : E}
    (hdisj : Disjoint (supp e x) (supp e y)) :
    supp e (x + y) = supp e x ∪ supp e y := by
  refine Finset.Subset.antisymm (supp_add_subset e x y) fun i hi ↦ ?_
  rw [mem_supp_iff, map_add, Finsupp.add_apply]
  rcases Finset.mem_union.mp hi with hx | hy
  · have hiy : e.repr y i = 0 :=
      not_not.mp ((mem_supp_iff.not).mp (Finset.disjoint_left.mp hdisj hx))
    rw [hiy, add_zero]
    exact mem_supp_iff.mp hx
  · have hix : e.repr x i = 0 :=
      not_not.mp ((mem_supp_iff.not).mp (Finset.disjoint_right.mp hdisj hy))
    rw [hix, zero_add]
    exact mem_supp_iff.mp hy

lemma supp_add_eq_union_of_lt (e : Module.Basis ℕ F E) {x y : E}
    (hlt : ∀ a ∈ supp e x, ∀ b ∈ supp e y, a < b) :
    supp e (x + y) = supp e x ∪ supp e y :=
  supp_add_eq_union_of_disjoint e
    (Finset.disjoint_left.mpr fun a ha hb ↦ (hlt a ha a hb).ne rfl)

lemma add_ne_zero_of_supp_lt (e : Module.Basis ℕ F E) {x y : E} (hx : x ≠ 0)
    (hlt : ∀ a ∈ supp e x, ∀ b ∈ supp e y, a < b) : x + y ≠ 0 := by
  obtain ⟨a, ha⟩ := (supp_nonempty_iff (e := e)).mpr hx
  refine (supp_nonempty_iff (e := e)).mp ⟨a, ?_⟩
  rw [supp_add_eq_union_of_lt e hlt]
  exact Finset.mem_union_left _ ha

lemma suppMin_add_of_supp_lt (e : Module.Basis ℕ F E) {x y : E} (hx : x ≠ 0)
    (hlt : ∀ a ∈ supp e x, ∀ b ∈ supp e y, a < b)
    (hxy : x + y ≠ 0 := add_ne_zero_of_supp_lt e hx hlt) :
    suppMin e (x + y) hxy = suppMin e x hx := by
  have hmem_min : suppMin e x hx ∈ supp e (x + y) := by
    rw [supp_add_eq_union_of_lt e hlt]
    exact Finset.mem_union_left _ (suppMin_mem e hx)
  refine le_antisymm (suppMin_le e hxy hmem_min) ?_
  have hmem := suppMin_mem e hxy
  rw [supp_add_eq_union_of_lt e hlt, Finset.mem_union] at hmem
  rcases hmem with hmemx | hmemy
  · exact suppMin_le e hx hmemx
  · exact (hlt (suppMin e x hx) (suppMin_mem e hx) _ hmemy).le

lemma suppMax_add_of_supp_lt (e : Module.Basis ℕ F E) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : ∀ a ∈ supp e x, ∀ b ∈ supp e y, a < b)
    (hxy : x + y ≠ 0 := add_ne_zero_of_supp_lt e hx hlt) :
    suppMax e (x + y) hxy = suppMax e y hy := by
  have hmem_max : suppMax e y hy ∈ supp e (x + y) := by
    rw [supp_add_eq_union_of_lt e hlt]
    exact Finset.mem_union_right _ (suppMax_mem e hy)
  refine le_antisymm ?_ (le_suppMax e hxy hmem_max)
  have hmem := suppMax_mem e hxy
  rw [supp_add_eq_union_of_lt e hlt, Finset.mem_union] at hmem
  rcases hmem with hmemx | hmemy
  · exact (hlt _ hmemx (suppMax e y hy) (suppMax_mem e hy)).le
  · exact le_suppMax e hy hmemy

lemma firstCoeff_add_of_supp_lt (e : Module.Basis ℕ F E) {x y : E} (hx : x ≠ 0)
    (hlt : ∀ a ∈ supp e x, ∀ b ∈ supp e y, a < b)
    (hxy : x + y ≠ 0 := add_ne_zero_of_supp_lt e hx hlt) :
    firstCoeff e (x + y) hxy = firstCoeff e x hx := by
  rw [firstCoeff_def, firstCoeff_def, suppMin_add_of_supp_lt e hx hlt hxy, map_add,
    Finsupp.add_apply]
  have hnot : suppMin e x hx ∉ supp e y := fun hmem ↦
    (hlt (suppMin e x hx) (suppMin_mem e hx) (suppMin e x hx) hmem).ne rfl
  have hy0 : e.repr y (suppMin e x hx) = 0 := not_not.mp ((mem_supp_iff.not).mp hnot)
  rw [hy0, add_zero]

lemma lastCoeff_add_of_supp_lt (e : Module.Basis ℕ F E) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : ∀ a ∈ supp e x, ∀ b ∈ supp e y, a < b)
    (hxy : x + y ≠ 0 := add_ne_zero_of_supp_lt e hx hlt) :
    lastCoeff e (x + y) hxy = lastCoeff e y hy := by
  rw [lastCoeff_def, lastCoeff_def, suppMax_add_of_supp_lt e hx hy hlt hxy, map_add,
    Finsupp.add_apply]
  have hnot : suppMax e y hy ∉ supp e x := fun hmem ↦
    (hlt (suppMax e y hy) hmem (suppMax e y hy) (suppMax_mem e hy)).ne rfl
  have hx0 : e.repr x (suppMax e y hy) = 0 := not_not.mp ((mem_supp_iff.not).mp hnot)
  rw [hx0, zero_add]

private lemma sort_supp_add_eq_append (e : Module.Basis ℕ F E) {x y : E}
    (hlt : ∀ a ∈ supp e x, ∀ b ∈ supp e y, a < b) :
    (supp e (x + y)).sort (· ≤ ·) = (supp e x).sort (· ≤ ·) ++ (supp e y).sort (· ≤ ·) := by
  let l₁ := (supp e x).sort (· ≤ ·)
  let l₂ := (supp e y).sort (· ≤ ·)
  have hnodup : (l₁ ++ l₂).Nodup := by
    refine List.nodup_append.mpr ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, ?_⟩
    intro a ha b hb hEq
    rw [Finset.mem_sort] at ha hb
    subst hEq
    exact (hlt a ha a hb).ne rfl
  have hpair : (l₁ ++ l₂).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, ?_⟩
    intro a ha b hb
    rw [Finset.mem_sort] at ha hb
    exact (hlt a ha b hb).le
  have hto : (l₁ ++ l₂).toFinset = supp e (x + y) := by
    ext a
    simp only [List.mem_toFinset, List.mem_append, Finset.mem_sort, supp_add_eq_union_of_lt e hlt,
      Finset.mem_union, l₁, l₂]
  have hsort := (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
  rwa [hto] at hsort

private lemma sort_supp_ne_nil (e : Module.Basis ℕ F E) {v : E} (hv : v ≠ 0) :
    (supp e v).sort (· ≤ ·) ≠ [] := by
  intro hnil
  have hcard := (supp e v).length_sort (· ≤ ·)
  rw [hnil, List.length_nil] at hcard
  exact hv (supp_eq_empty_iff.mp (Finset.card_eq_zero.mp hcard.symm))

/-- Block-concatenation additivity of `supportOsc`: when `x` and `y` are nonzero vectors with
`supp e x < supp e y`, `supportOsc e (x + y)` equals the sum of `supportOsc e x`, `supportOsc e y`,
and `1` if `lastCoeff e x hx ≠ firstCoeff e y hy` (or `0` otherwise). -/
theorem supportOsc_add_of_supp_lt [DecidableEq F] (e : Module.Basis ℕ F E) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : ∀ a ∈ supp e x, ∀ b ∈ supp e y, a < b) :
    supportOsc e (x + y) =
      supportOsc e x + supportOsc e y +
        if lastCoeff e x hx ≠ firstCoeff e y hy then 1 else 0 := by
  let l₁ := (supp e x).sort (· ≤ ·)
  let l₂ := (supp e y).sort (· ≤ ·)
  have hl₁_ne : l₁ ≠ [] := sort_supp_ne_nil e hx
  have hl₂_ne : l₂ ≠ [] := sort_supp_ne_nil e hy
  rw [supportOsc_eq_adjCount, sort_supp_add_eq_append e hlt,
    adjCount_append (fun a b ↦ e.repr (x + y) a ≠ e.repr (x + y) b) hl₁_ne hl₂_ne]
  have h1 : adjCount (fun a b ↦ e.repr (x + y) a ≠ e.repr (x + y) b) l₁ = supportOsc e x := by
    rw [supportOsc_eq_adjCount]
    refine adjCount_congr fun a ha b hb ↦ ?_
    rw [Finset.mem_sort] at ha hb
    have hay : e.repr y a = 0 := not_not.mp ((mem_supp_iff.not).mp fun h ↦ (hlt a ha a h).ne rfl)
    have hby : e.repr y b = 0 := not_not.mp ((mem_supp_iff.not).mp fun h ↦ (hlt b hb b h).ne rfl)
    simp [map_add, Finsupp.add_apply, hay, hby]
  have h2 : adjCount (fun a b ↦ e.repr (x + y) a ≠ e.repr (x + y) b) l₂ = supportOsc e y := by
    rw [supportOsc_eq_adjCount]
    refine adjCount_congr fun a ha b hb ↦ ?_
    rw [Finset.mem_sort] at ha hb
    have hax : e.repr x a = 0 := not_not.mp ((mem_supp_iff.not).mp fun h ↦ (hlt a h a ha).ne rfl)
    have hbx : e.repr x b = 0 := not_not.mp ((mem_supp_iff.not).mp fun h ↦ (hlt b h b hb).ne rfl)
    simp [map_add, Finsupp.add_apply, hax, hbx]
  have hlast : l₁.getLast hl₁_ne = suppMax e x hx := by
    rw [List.getLast_eq_getElem]
    exact (Finset.sorted_last_eq_max' (s := supp e x)
      (h := by simpa [l₁] using List.length_pos_of_ne_nil hl₁_ne)).trans (by simp [suppMax_def])
  have hhead : l₂.head hl₂_ne = suppMin e y hy := by
    rw [List.head_eq_getElem]
    exact (Finset.sorted_zero_eq_min' (s := supp e y)
      (h := by simpa [l₂] using List.length_pos_of_ne_nil hl₂_ne)).trans (by simp [suppMin_def])
  have hrepr_last : e.repr (x + y) (l₁.getLast hl₁_ne) = lastCoeff e x hx := by
    rw [hlast, lastCoeff_def, map_add, Finsupp.add_apply]
    have hy0 : e.repr y (suppMax e x hx) = 0 := not_not.mp ((mem_supp_iff.not).mp fun h ↦
      (hlt (suppMax e x hx) (suppMax_mem e hx) (suppMax e x hx) h).ne rfl)
    rw [hy0, add_zero]
  have hrepr_head : e.repr (x + y) (l₂.head hl₂_ne) = firstCoeff e y hy := by
    rw [hhead, firstCoeff_def, map_add, Finsupp.add_apply]
    have hx0 : e.repr x (suppMin e y hy) = 0 := not_not.mp ((mem_supp_iff.not).mp fun h ↦
      (hlt (suppMin e y hy) h (suppMin e y hy) (suppMin_mem e hy)).ne rfl)
    rw [hx0, zero_add]
  rw [h1, h2, hrepr_last, hrepr_head]

lemma supportOsc_add_of_supp_lt_of_ne (e : Module.Basis ℕ F E) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : ∀ a ∈ supp e x, ∀ b ∈ supp e y, a < b)
    (hne : lastCoeff e x hx ≠ firstCoeff e y hy) :
    supportOsc e (x + y) = supportOsc e x + supportOsc e y + 1 := by
  classical
  simp [supportOsc_add_of_supp_lt e hx hy hlt, hne]

lemma supportOsc_add_of_supp_lt_of_eq (e : Module.Basis ℕ F E) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : ∀ a ∈ supp e x, ∀ b ∈ supp e y, a < b)
    (heq : lastCoeff e x hx = firstCoeff e y hy) :
    supportOsc e (x + y) = supportOsc e x + supportOsc e y := by
  classical
  simp [supportOsc_add_of_supp_lt e hx hy hlt, heq]

private lemma sum_range_succ_ne_zero {e : Module.Basis ℕ F E} (X : BlockSeq e) {c : ℕ → F}
    (hc : ∀ k : ℕ, c k ≠ 0) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), c k • X k ≠ 0 :=
  (X.sum_mem_span ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ fun k _ ↦ hc k).2

private lemma supp_sum_range_lt_succ {e : Module.Basis ℕ F E} (X : BlockSeq e) {c : ℕ → F}
    (hc : ∀ k : ℕ, c k ≠ 0) (m : ℕ) :
    ∀ a ∈ supp e (∑ k ∈ Finset.range (m + 1), c k • X k),
      ∀ b ∈ supp e (c (m + 1) • X (m + 1)), a < b := by
  intro a ha b hb
  rw [X.supp_sum_eq_biUnion (fun k _ ↦ hc k), Finset.mem_biUnion] at ha
  obtain ⟨k, hk, hak⟩ := ha
  rw [supp_smul e (hc (m + 1))] at hb
  exact X.lt_of_lt (Finset.mem_range.mp hk) hak hb

private lemma lastCoeff_sum_range {e : Module.Basis ℕ F E} (X : BlockSeq e) {c : ℕ → F}
    (hc : ∀ k : ℕ, c k ≠ 0) :
    ∀ m : ℕ,
      lastCoeff e (∑ k ∈ Finset.range (m + 1), c k • X k) (sum_range_succ_ne_zero X hc m) =
        c m * lastCoeff e (X m) (X.ne_zero m)
  | 0 => by
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    exact lastCoeff_smul e (hc 0) (X.ne_zero 0)
  | m + 1 => by
    have hsum_eq :
        ∑ k ∈ Finset.range (m + 2), c k • X k =
          (∑ k ∈ Finset.range (m + 1), c k • X k) + c (m + 1) • X (m + 1) :=
      Finset.sum_range_succ (fun k ↦ c k • X k) (m + 1)
    have hx := sum_range_succ_ne_zero X hc m
    have hy : c (m + 1) • X (m + 1) ≠ 0 := smul_ne_zero (hc (m + 1)) (X.ne_zero (m + 1))
    have hlt := supp_sum_range_lt_succ X hc m
    rw [show lastCoeff e (∑ k ∈ Finset.range (m + 2), c k • X k) _ =
        lastCoeff e ((∑ k ∈ Finset.range (m + 1), c k • X k) + c (m + 1) • X (m + 1))
          (add_ne_zero_of_supp_lt e hx hlt) by simp only [hsum_eq],
      lastCoeff_add_of_supp_lt e hx hy hlt (add_ne_zero_of_supp_lt e hx hlt)]
    exact lastCoeff_smul e (hc (m + 1)) (X.ne_zero (m + 1))

/-- Block-concatenation oscillation formula for a finite linear combination
`∑ k ∈ Finset.range (m + 1), c k • X k` of entries of a block sequence `X` with nonzero
coefficients `c k ≠ 0`. -/
theorem supportOsc_sum_range [DecidableEq F] {e : Module.Basis ℕ F E} (X : BlockSeq e)
    (c : ℕ → F) (hc : ∀ k : ℕ, c k ≠ 0) (m : ℕ) :
    supportOsc e (∑ k ∈ Finset.range (m + 1), c k • X k) =
      (∑ k ∈ Finset.range (m + 1), supportOsc e (X k)) +
        ((Finset.range m).filter fun k ↦
          c k * lastCoeff e (X k) (X.ne_zero k) ≠
            c (k + 1) * firstCoeff e (X (k + 1)) (X.ne_zero (k + 1))).card := by
  induction m with
  | zero => simp [supportOsc_smul e (hc 0)]
  | succ m ih =>
    rw [Finset.sum_range_succ (fun k ↦ c k • X k) (m + 1)]
    have hx := sum_range_succ_ne_zero X hc m
    have hy : c (m + 1) • X (m + 1) ≠ 0 := smul_ne_zero (hc (m + 1)) (X.ne_zero (m + 1))
    have hlt := supp_sum_range_lt_succ X hc m
    rw [supportOsc_add_of_supp_lt e hx hy hlt, ih, supportOsc_smul e (hc (m + 1)),
      lastCoeff_sum_range X hc m, firstCoeff_smul e (hc (m + 1)) (X.ne_zero (m + 1))]
    conv_rhs => arg 1; rw [Finset.sum_range_succ (fun k ↦ supportOsc e (X k)) (m + 1)]
    conv_rhs => arg 2; rw [Finset.card_filter, Finset.sum_range_succ, ← Finset.card_filter]
    omega

end OscillationDefs

/-! ### 4. Oscillation thickness and asymptotic pairs ([MR2737185]) -/

section ThicknessAndAsymptoticPair

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

private noncomputable def oscCoeffSeq {e : Module.Basis ℕ F E} (X : BlockSeq e) (c₀ : F)
    (t : ℕ) : ℕ → F
  | 0 => 1
  | k + 1 =>
    (if k < t then c₀ else 1) *
      (oscCoeffSeq X c₀ t k * lastCoeff e (X k) (X.ne_zero k) /
        firstCoeff e (X (k + 1)) (X.ne_zero (k + 1)))

private lemma oscCoeffSeq_ne_zero {e : Module.Basis ℕ F E} (X : BlockSeq e) {c₀ : F}
    (hc0 : c₀ ≠ 0) (t : ℕ) : ∀ k : ℕ, oscCoeffSeq X c₀ t k ≠ 0
  | 0 => one_ne_zero
  | k + 1 => by
    have hfac : (if k < t then c₀ else 1) ≠ 0 := by
      split_ifs <;> [exact hc0; exact one_ne_zero]
    exact mul_ne_zero hfac
      (div_ne_zero
        (mul_ne_zero (oscCoeffSeq_ne_zero X hc0 t k) (lastCoeff_ne_zero e (X.ne_zero k)))
        (firstCoeff_ne_zero e (X.ne_zero (k + 1))))

private lemma oscCoeffSeq_mul_firstCoeff {e : Module.Basis ℕ F E} (X : BlockSeq e) (c₀ : F)
    (t k : ℕ) :
    oscCoeffSeq X c₀ t (k + 1) * firstCoeff e (X (k + 1)) (X.ne_zero (k + 1)) =
      (if k < t then c₀ else 1) *
        (oscCoeffSeq X c₀ t k * lastCoeff e (X k) (X.ne_zero k)) := by
  simp only [oscCoeffSeq, mul_assoc]
  rw [div_mul_cancel₀ _ (firstCoeff_ne_zero e (X.ne_zero (k + 1)))]

/-- Elementary form of the Laflamme--Nguyen Van Thé--Pouzet--Sauer oscillation thickness theorem:
whenever `F` has an element `c ≠ 0, 1` and `V : Submodule F E` is not finitely generated,
the range of `supportOsc e` on `V \ {0}` contains arbitrarily long intervals `[M, M + m]`. -/
theorem supportOsc_thick_on_infinite_submodule_of_exists (e : Module.Basis ℕ F E)
    (hc : ∃ c : F, c ≠ 0 ∧ c ≠ 1) {V : Submodule F E} (hV : ¬ Module.Finite F V) (m : ℕ) :
    ∃ M : ℕ, ∀ t ≤ m, ∃ v ∈ V, v ≠ 0 ∧ supportOsc e v = M + t := by
  classical
  obtain ⟨c₀, hc0, hc1⟩ := hc
  obtain ⟨X, hXV⟩ := V.exists_blockSeq_span_subset hV e
  refine ⟨∑ k ∈ Finset.range (m + 1), supportOsc e (X k), fun t ht ↦ ?_⟩
  let c := oscCoeffSeq X c₀ t
  have hcnz : ∀ k : ℕ, c k ≠ 0 := oscCoeffSeq_ne_zero X hc0 t
  let v : E := ∑ k ∈ Finset.range (m + 1), c k • X k
  have hv_V := hXV (X.sum_mem_span ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ fun k _ ↦ hcnz k)
  refine ⟨v, hv_V.1, hv_V.2, ?_⟩
  rw [show v = ∑ k ∈ Finset.range (m + 1), c k • X k from rfl,
    supportOsc_sum_range X c hcnz m]
  congr 1
  have hfilt :
      ((Finset.range m).filter fun k ↦
          c k * lastCoeff e (X k) (X.ne_zero k) ≠
            c (k + 1) * firstCoeff e (X (k + 1)) (X.ne_zero (k + 1))) =
        Finset.range t := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    have hmul := oscCoeffSeq_mul_firstCoeff X c₀ t k
    change c (k + 1) * firstCoeff e (X (k + 1)) (X.ne_zero (k + 1)) =
      (if k < t then c₀ else 1) * (c k * lastCoeff e (X k) (X.ne_zero k)) at hmul
    constructor
    · rintro ⟨_, hne⟩
      by_contra hkt
      simp only [hkt, ↓reduceIte, one_mul] at hmul
      exact hne hmul.symm
    · intro hkt
      refine ⟨lt_of_lt_of_le hkt ht, fun heq ↦ hc1 ?_⟩
      simp only [hkt, ↓reduceIte] at hmul
      rw [← heq] at hmul
      have hnz : c k * lastCoeff e (X k) (X.ne_zero k) ≠ 0 :=
        mul_ne_zero (hcnz k) (lastCoeff_ne_zero e (X.ne_zero k))
      have hmul1 : 1 * (c k * lastCoeff e (X k) (X.ne_zero k)) =
          c₀ * (c k * lastCoeff e (X k) (X.ne_zero k)) := by simpa [one_mul] using hmul
      exact (mul_right_cancel₀ hnz hmul1).symm
  rw [hfilt, Finset.card_range]

/-- Repaired oscillation thickness theorem of Laflamme--Nguyen Van Thé--Pouzet--Sauer [MR2737185]:
whenever `2 < Cardinal.mk F` and `V : Submodule F E` is not finitely generated, for every `m : ℕ`
there exists `M : ℕ` such that every `M + t` with `t ≤ m` is realized as `supportOsc e v` for
some nonzero `v ∈ V`. -/
theorem supportOsc_thick_on_infinite_submodule (e : Module.Basis ℕ F E)
    (hF : (2 : Cardinal) < Cardinal.mk F) {V : Submodule F E} (hV : ¬ Module.Finite F V)
    (m : ℕ) :
    ∃ M : ℕ, ∀ t ≤ m, ∃ v ∈ V, v ≠ 0 ∧ supportOsc e v = M + t :=
  supportOsc_thick_on_infinite_submodule_of_exists e
    (two_lt_cardinal_iff_exists_ne_zero_ne_one.mp hF) hV m

/-- Whenever `2 < Cardinal.mk F` and `V : Submodule F E` is not finitely generated, the range
`supportOsc e '' ((V : Set E) \ {0})` is thick in `ℕ`. -/
theorem isThickNat_image_supportOsc (e : Module.Basis ℕ F E)
    (hF : (2 : Cardinal) < Cardinal.mk F) {V : Submodule F E} (hV : ¬ Module.Finite F V) :
    (supportOsc e '' ((V : Set E) \ {0})).IsThickNat := by
  intro n
  obtain ⟨M, hM⟩ := supportOsc_thick_on_infinite_submodule e hF hV n
  refine ⟨M, fun k hk ↦ ?_⟩
  rw [Set.mem_Ico] at hk
  obtain ⟨v, hvV, hv0, hosc⟩ := hM (k - M) (by omega)
  exact ⟨v, ⟨hvV, hv0⟩, by rw [hosc]; omega⟩

/-- The set of nonzero vectors in `E` with even `supportOsc` with respect to `e`. -/
def evenSupportOscSet (e : Module.Basis ℕ F E) : Set E :=
  {v : E | v ≠ 0 ∧ Even (supportOsc e v)}

lemma evenSupportOscSet_def (e : Module.Basis ℕ F E) :
    evenSupportOscSet e = {v : E | v ≠ 0 ∧ Even (supportOsc e v)} := rfl

@[simp, grind =] lemma mem_evenSupportOscSet_iff {e : Module.Basis ℕ F E} {v : E} :
    v ∈ evenSupportOscSet e ↔ v ≠ 0 ∧ Even (supportOsc e v) := Iff.rfl

@[grind .] lemma zero_notMem_evenSupportOscSet (e : Module.Basis ℕ F E) :
    (0 : E) ∉ evenSupportOscSet e := fun h ↦ h.1 rfl

lemma evenSupportOscSet_subset_compl_zero (e : Module.Basis ℕ F E) :
    evenSupportOscSet e ⊆ ({0}ᶜ : Set E) := fun _ hv h0 ↦ hv.1 h0

/-- The set of nonzero vectors in `E` with odd `supportOsc` with respect to `e`. -/
def oddSupportOscSet (e : Module.Basis ℕ F E) : Set E :=
  {v : E | v ≠ 0 ∧ Odd (supportOsc e v)}

lemma oddSupportOscSet_def (e : Module.Basis ℕ F E) :
    oddSupportOscSet e = {v : E | v ≠ 0 ∧ Odd (supportOsc e v)} := rfl

@[simp, grind =] lemma mem_oddSupportOscSet_iff {e : Module.Basis ℕ F E} {v : E} :
    v ∈ oddSupportOscSet e ↔ v ≠ 0 ∧ Odd (supportOsc e v) := Iff.rfl

@[grind .] lemma zero_notMem_oddSupportOscSet (e : Module.Basis ℕ F E) :
    (0 : E) ∉ oddSupportOscSet e := fun h ↦ h.1 rfl

lemma oddSupportOscSet_subset_compl_zero (e : Module.Basis ℕ F E) :
    oddSupportOscSet e ⊆ ({0}ᶜ : Set E) := fun _ hv h0 ↦ hv.1 h0

/-- `evenSupportOscSet e` and `oddSupportOscSet e` are disjoint. -/
theorem disjoint_evenSupportOscSet_oddSupportOscSet (e : Module.Basis ℕ F E) :
    Disjoint (evenSupportOscSet e) (oddSupportOscSet e) := by
  rw [Set.disjoint_left]
  intro v hv_even hv_odd
  exact (Nat.not_odd_iff_even.mpr hv_even.2) hv_odd.2

/-- Nonzero scalar multiplication preserves membership in `evenSupportOscSet e`. -/
@[grind =] lemma smul_mem_evenSupportOscSet_iff (e : Module.Basis ℕ F E) {c : F}
    (hc : c ≠ 0) {v : E} :
    c • v ∈ evenSupportOscSet e ↔ v ∈ evenSupportOscSet e := by
  rw [mem_evenSupportOscSet_iff, mem_evenSupportOscSet_iff, smul_ne_zero_iff,
    supportOsc_smul e hc]
  exact and_congr_left fun _ ↦ and_iff_right hc

/-- Nonzero scalar multiplication preserves membership in `oddSupportOscSet e`. -/
@[grind =] lemma smul_mem_oddSupportOscSet_iff (e : Module.Basis ℕ F E) {c : F}
    (hc : c ≠ 0) {v : E} :
    c • v ∈ oddSupportOscSet e ↔ v ∈ oddSupportOscSet e := by
  rw [mem_oddSupportOscSet_iff, mem_oddSupportOscSet_iff, smul_ne_zero_iff,
    supportOsc_smul e hc]
  exact and_congr_left fun _ ↦ and_iff_right hc

/-- Whenever `2 < Cardinal.mk F`, every non-finitely-generated submodule `V` meets
`evenSupportOscSet e` in `(V : Set E) \ {0}`. -/
theorem exists_mem_evenSupportOscSet_of_not_finite (e : Module.Basis ℕ F E)
    (hF : (2 : Cardinal) < Cardinal.mk F) {V : Submodule F E} (hV : ¬ Module.Finite F V) :
    ∃ v ∈ (V : Set E) \ {0}, v ∈ evenSupportOscSet e := by
  obtain ⟨⟨m, ⟨v, hv, rfl⟩, hm⟩, -⟩ :=
    Set.exists_even_odd_of_isThickNat (isThickNat_image_supportOsc e hF hV)
  exact ⟨v, hv, hv.2, hm⟩

/-- Whenever `2 < Cardinal.mk F`, every non-finitely-generated submodule `V` meets
`oddSupportOscSet e` in `(V : Set E) \ {0}`. -/
theorem exists_mem_oddSupportOscSet_of_not_finite (e : Module.Basis ℕ F E)
    (hF : (2 : Cardinal) < Cardinal.mk F) {V : Submodule F E} (hV : ¬ Module.Finite F V) :
    ∃ v ∈ (V : Set E) \ {0}, v ∈ oddSupportOscSet e := by
  obtain ⟨-, ⟨k, ⟨v, hv, rfl⟩, hk⟩⟩ :=
    Set.exists_even_odd_of_isThickNat (isThickNat_image_supportOsc e hF hV)
  exact ⟨v, hv, hv.2, hk⟩

end ThicknessAndAsymptoticPair

/-! ### 5. Erratum disproof and field-size sharpness witnesses -/

section ErratumAndWitnesses

private lemma isBlockSeq_fourGap (F : Type*) [Field F] :
    IsBlockSeq (Finsupp.basisSingleOne : Module.Basis ℕ F (ℕ →₀ F))
      (fun n : ℕ ↦ Finsupp.single (4 * n) (1 : F) + Finsupp.single (4 * n + 2) 1) := by
  let e : Module.Basis ℕ F (ℕ →₀ F) := Finsupp.basisSingleOne
  have hrepr : ∀ n,
      e.repr (Finsupp.single (4 * n) (1 : F) + Finsupp.single (4 * n + 2) 1) =
        Finsupp.single (4 * n) (1 : F) + Finsupp.single (4 * n + 2) 1 := fun n ↦ by
    simp [e, Finsupp.basisSingleOne_repr]
  refine ⟨fun n h0 ↦ ?_, fun n a ha b hb ↦ ?_⟩
  · have hev := DFunLike.congr_fun h0 (4 * n)
    simp only [Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_eq_same] at hev
    rw [Finsupp.single_eq_of_ne (by omega), add_zero] at hev
    exact one_ne_zero hev
  · rw [mem_supp_iff, hrepr] at ha hb
    simp only [Finsupp.add_apply, Finsupp.single_apply, ne_eq] at ha hb
    split_ifs at ha <;> split_ifs at hb <;> simp_all <;> omega

/-- Separation witness for index-adjacent oscillation `literalOsc`:
on `V = span {e (4 * n) + e (4 * n + 2) | n ∈ ℕ}` over any field `F`, `V` is infinite-dimensional
(`¬ Module.Finite F V`), yet `literalOsc Finsupp.basisSingleOne v` is always even on `V \ {0}`
(equal to `2 * I.card` for `v = ∑ i ∈ I, c i • (e (4 * i) + e (4 * i + 2))`). Consequently,
`literalOsc` never takes odd values on `V \ {0}` and its range on `V \ {0}` is not thick. -/
theorem not_even_odd_asymptotic_literalOsc (F : Type*) [Field F] :
    let e : Module.Basis ℕ F (ℕ →₀ F) := Finsupp.basisSingleOne
    let V : Submodule F (ℕ →₀ F) :=
      Submodule.span F
        (Set.range fun n : ℕ ↦ Finsupp.single (4 * n) (1 : F) + Finsupp.single (4 * n + 2) 1)
    ¬ Module.Finite F V ∧
      (∀ v ∈ V, v ≠ 0 → Even (literalOsc e v)) ∧
      (¬ ∃ v ∈ V, v ≠ 0 ∧ Odd (literalOsc e v)) ∧
      ¬ Set.IsThickNat (literalOsc e '' ((V : Set (ℕ →₀ F)) \ {0})) := by
  classical
  let e : Module.Basis ℕ F (ℕ →₀ F) := Finsupp.basisSingleOne
  let X : BlockSeq e :=
    ⟨fun n ↦ Finsupp.single (4 * n) (1 : F) + Finsupp.single (4 * n + 2) 1, isBlockSeq_fourGap F⟩
  let V : Submodule F (ℕ →₀ F) :=
    Submodule.span F
      (Set.range fun n : ℕ ↦ Finsupp.single (4 * n) (1 : F) + Finsupp.single (4 * n + 2) 1)
  have hVX : V = X.submodule := by rw [BlockSeq.submodule_def]; rfl
  have hnotfin : ¬ Module.Finite F V := hVX ▸ X.not_finite_submodule
  have hsupp_X : ∀ n : ℕ, supp e (X n) = {4 * n, 4 * n + 2} := fun n ↦ by
    ext i
    simp only [X, BlockSeq.coe_mk, mem_supp_iff, e, Finsupp.basisSingleOne_repr,
      LinearEquiv.refl_apply, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert,
      Finset.mem_singleton]
    rcases eq_or_ne i (4 * n) with rfl | hi0
    · simp
    · rcases eq_or_ne i (4 * n + 2) with rfl | hi2
      · simp
      · simp [hi0, hi2, hi0.symm, hi2.symm]
  have heven : ∀ v ∈ V, v ≠ 0 → Even (literalOsc e v) := by
    intro v hvV hv0
    obtain ⟨I, c, _, hc, rfl⟩ := X.mem_span_iff_exists.mp ⟨hVX ▸ hvV, hv0⟩
    have hsupp_sum : supp e (∑ i ∈ I, c i • X i) = I.biUnion fun i ↦ {4 * i, 4 * i + 2} := by
      rw [X.supp_sum_eq_biUnion hc]
      exact Finset.biUnion_congr rfl fun i _ ↦ hsupp_X i
    have hnot_add : ∀ a ∈ supp e (∑ i ∈ I, c i • X i),
        a + 1 ∉ supp e (∑ i ∈ I, c i • X i) := by
      intro a ha ha1
      rw [hsupp_sum, Finset.mem_biUnion] at ha ha1
      obtain ⟨i, _, hai⟩ := ha; obtain ⟨j, _, haj⟩ := ha1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hai haj; omega
    rw [literalOsc_eq_card_supp_of_forall_add_one_notMem hnot_add, hsupp_sum]
    have hdisj : Set.PairwiseDisjoint (I : Set ℕ) (fun i ↦ ({4 * i, 4 * i + 2} : Finset ℕ)) := by
      intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro a hai haj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hai haj; omega
    rw [Finset.card_biUnion hdisj]
    have htwo : ∑ i ∈ I, ({4 * i, 4 * i + 2} : Finset ℕ).card = ∑ _i ∈ I, 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.card_pair (by omega)
    rw [htwo, Finset.sum_const, smul_eq_mul]
    exact ⟨I.card, by ring⟩
  refine ⟨hnotfin, heven, fun ⟨v, hvV, hv0, hodd⟩ ↦
    (Nat.not_odd_iff_even.mpr (heven v hvV hv0)) hodd,
    Set.not_isThickNat_of_forall_even ?_⟩
  rintro k ⟨v, ⟨hvV, hv0⟩, rfl⟩
  exact heven v hvV hv0

/-- When every element of `F` is `0` or `1`, `supportOsc e v = 0` for all `v : E`. -/
theorem supportOsc_eq_zero_of_forall_eq_zero_or_one {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] (hF : ∀ c : F, c = 0 ∨ c = 1) (e : Module.Basis ℕ F E) (v : E) :
    supportOsc e v = 0 := by
  classical
  rw [supportOsc_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro k hk
  rw [Finset.mem_filter] at hk
  apply hk.2
  have h1 : ((supp e v).sort (· ≤ ·))[k.1]'(by omega) ∈ supp e v :=
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have h2 : ((supp e v).sort (· ≤ ·))[k.1 + 1]'(by omega) ∈ supp e v :=
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  rw [(hF _).resolve_left (mem_supp_iff.mp h1), (hF _).resolve_left (mem_supp_iff.mp h2)]

/-- Field-size sharpness: over any field `F` with `Cardinal.mk F ≤ 2` (in particular `ZMod 2`),
`supportOsc e v = 0` for every vector `v : E`. -/
theorem supportOsc_eq_zero_of_card_two {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    (hF : Cardinal.mk F ≤ 2) (e : Module.Basis ℕ F E) (v : E) : supportOsc e v = 0 :=
  supportOsc_eq_zero_of_forall_eq_zero_or_one
    (cardinal_le_two_iff_forall_eq_zero_or_one.mp hF) e v

/-- When `Cardinal.mk F ≤ 2`, `oddSupportOscSet e` is empty. -/
theorem oddSupportOscSet_eq_empty_of_card_two {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] (hF : Cardinal.mk F ≤ 2) (e : Module.Basis ℕ F E) :
    oddSupportOscSet e = ∅ := by
  ext v
  simp only [mem_oddSupportOscSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _; rw [supportOsc_eq_zero_of_card_two hF e v]; exact Nat.not_odd_zero

/-- Sharpness witness over `ZMod 2`: `supportOsc` vanishes identically on `ℕ →₀ ZMod 2` and
`oddSupportOscSet` is empty, while `(⊤ : Submodule (ZMod 2) (ℕ →₀ ZMod 2))` is infinite. -/
theorem supportOsc_zmod2_witness :
    let e : Module.Basis ℕ (ZMod 2) (ℕ →₀ ZMod 2) := Finsupp.basisSingleOne
    Cardinal.mk (ZMod 2) ≤ 2 ∧
      ¬ Module.Finite (ZMod 2) (⊤ : Submodule (ZMod 2) (ℕ →₀ ZMod 2)) ∧
      (∀ v : ℕ →₀ ZMod 2, supportOsc e v = 0) ∧
      oddSupportOscSet e = ∅ := by
  let e : Module.Basis ℕ (ZMod 2) (ℕ →₀ ZMod 2) := Finsupp.basisSingleOne
  have hcard : Cardinal.mk (ZMod 2) ≤ 2 := by rw [Cardinal.mk_fintype, ZMod.card]; norm_num
  have hnotfin : ¬ Module.Finite (ZMod 2) (⊤ : Submodule (ZMod 2) (ℕ →₀ ZMod 2)) := by
    intro htop
    have h1 : FiniteDimensional (ZMod 2) (ℕ →₀ ZMod 2) :=
      @LinearEquiv.finiteDimensional (ZMod 2) _ _ _ _ _ _ _
        (Submodule.topEquiv :
          (⊤ : Submodule (ZMod 2) (ℕ →₀ ZMod 2)) ≃ₗ[ZMod 2] (ℕ →₀ ZMod 2))
        htop
    exact (BlockSeq.basisSeq e).not_finite_submodule
      (@FiniteDimensional.finiteDimensional_submodule (ZMod 2) (ℕ →₀ ZMod 2) _ _ _ h1
        (BlockSeq.basisSeq e).submodule)
  exact ⟨hcard, hnotfin, fun v ↦ supportOsc_eq_zero_of_card_two hcard e v,
    oddSupportOscSet_eq_empty_of_card_two hcard e⟩

/-- Positive witness over `ZMod 3`: `2 < Cardinal.mk (ZMod 3)` and on `ℕ →₀ ZMod 3` with
`e = Finsupp.basisSingleOne`, there exist nonzero vectors `v` and `w` with `supportOsc e v = 0`
and `supportOsc e w = 1`, witnessing `evenSupportOscSet e` and `oddSupportOscSet e`. -/
theorem exists_supportOsc_zmod3_witness :
    let e : Module.Basis ℕ (ZMod 3) (ℕ →₀ ZMod 3) := Finsupp.basisSingleOne
    (2 : Cardinal) < Cardinal.mk (ZMod 3) ∧
      (∃ v : ℕ →₀ ZMod 3, v ≠ 0 ∧ supportOsc e v = 0 ∧ v ∈ evenSupportOscSet e) ∧
      (∃ w : ℕ →₀ ZMod 3, w ≠ 0 ∧ supportOsc e w = 1 ∧ w ∈ oddSupportOscSet e) := by
  let e : Module.Basis ℕ (ZMod 3) (ℕ →₀ ZMod 3) := Finsupp.basisSingleOne
  have hF : (2 : Cardinal) < Cardinal.mk (ZMod 3) :=
    two_lt_cardinal_iff_exists_ne_zero_ne_one.mpr ⟨2, by decide, by decide⟩
  have hlt : ∀ a ∈ supp e (e 0), ∀ b ∈ supp e (e 1), a < b := fun a ha b hb ↦ by
    rw [supp_basis] at ha hb; simp only [Finset.mem_singleton] at ha hb; omega
  let v : ℕ →₀ ZMod 3 := e 0 + e 1
  have hv0 : v ≠ 0 := add_ne_zero_of_supp_lt e (basis_ne_zero e 0) hlt
  have hv_osc : supportOsc e v = 0 := by
    rw [supportOsc_add_of_supp_lt_of_eq e (basis_ne_zero e 0) (basis_ne_zero e 1) hlt (by simp),
      supportOsc_basis, supportOsc_basis]
  let w : ℕ →₀ ZMod 3 := e 0 + (2 : ZMod 3) • e 1
  have h2ne0 : (2 : ZMod 3) ≠ 0 := by decide
  have hltw : ∀ a ∈ supp e (e 0), ∀ b ∈ supp e ((2 : ZMod 3) • e 1), a < b := fun a ha b hb ↦
    hlt a ha b (supp_smul e h2ne0 (e 1) ▸ hb)
  have hw0 : w ≠ 0 := add_ne_zero_of_supp_lt e (basis_ne_zero e 0) hltw
  have hw_osc : supportOsc e w = 1 := by
    rw [supportOsc_add_of_supp_lt_of_ne e (basis_ne_zero e 0)
      (smul_ne_zero h2ne0 (basis_ne_zero e 1)) hltw
      (by rw [lastCoeff_basis, firstCoeff_smul e h2ne0 (basis_ne_zero e 1), firstCoeff_basis]
          decide),
      supportOsc_basis, supportOsc_smul e h2ne0, supportOsc_basis]
  exact ⟨hF, ⟨v, hv0, hv_osc, hv0, hv_osc ▸ ⟨0, rfl⟩⟩,
    ⟨w, hw0, hw_osc, hw0, hw_osc ▸ ⟨0, rfl⟩⟩⟩

end ErratumAndWitnesses

end LinearAlgebra
