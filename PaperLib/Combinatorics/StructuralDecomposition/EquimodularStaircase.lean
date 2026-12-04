module

public import PaperLib.Combinatorics.StructuralDecomposition.EquimodularLattice
public import PaperLib.Combinatorics.StructuralDecomposition.ThickTeInterlace

/-!
# Staircase Triangulation of the Checkerboard Lattice

This module constructs the regular unimodular Hilbert triangulation of the checkerboard lattice
`D_{m+1} = {y ∈ ℤ^{m+1} | 2 ∣ ∑ y_i}` on the nonnegative orthant via the staircase
triangulation and its hyperplane-arrangement height function, yielding regular unimodular Hilbert
triangulations for all thin `{-1, 1}` matrices.
-/

@[expose] public section

namespace Matrix

open scoped BigOperators

/-! ### Checkerboard lattice and staircase triangulation -/

/-- The checkerboard sublattice `D_k = {y : Fin k → ℤ | 2 ∣ ∑ i, y i}`. -/
def checkerboardLattice (k : ℕ) : AddSubgroup (Fin k → ℤ) where
  carrier := {y | (2 : ℤ) ∣ ∑ i, y i}
  add_mem' {a b} ha hb := by
    change (2 : ℤ) ∣ ∑ i, (a i + b i)
    rw [Finset.sum_add_distrib]
    exact dvd_add ha hb
  zero_mem' := by simp
  neg_mem' {a} ha := by
    change (2 : ℤ) ∣ ∑ i, (-a i)
    rw [Finset.sum_neg_distrib]
    exact dvd_neg.mpr ha

@[simp]
lemma mem_checkerboardLattice_iff {k : ℕ} {y : Fin k → ℤ} :
    y ∈ checkerboardLattice k ↔ (2 : ℤ) ∣ ∑ i, y i := Iff.rfl

/-- The Hilbert basis vector `e_a + e_b : Fin k → ℤ` of the checkerboard cone. -/
def pairVec {k : ℕ} (a b : Fin k) : Fin k → ℤ :=
  Pi.single a (1 : ℤ) + Pi.single b (1 : ℤ)

/-- Coordinate evaluation of `pairVec`. -/
lemma pairVec_apply {k : ℕ} (a b i : Fin k) :
    pairVec a b i = (Pi.single a (1 : ℤ) : Fin k → ℤ) i + (Pi.single b (1 : ℤ) : Fin k → ℤ) i :=
  rfl

lemma pairVec_sum {k : ℕ} (a b : Fin k) : ∑ i : Fin k, pairVec a b i = 2 := by
  simp only [pairVec, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_num

lemma pairVec_mem_checkerboard {k : ℕ} (a b : Fin k) :
    pairVec a b ∈ checkerboardLattice k := by
  rw [mem_checkerboardLattice_iff, pairVec_sum]

lemma pairVec_nonneg {k : ℕ} (a b : Fin k) :
    (fun i ↦ (pairVec a b i : ℝ)) ∈ nonnegOrthant k := by
  rw [mem_nonnegOrthant_iff]
  intro i
  simp only [pairVec, Pi.add_apply, Pi.single_apply]
  split_ifs <;> norm_num

lemma pairVec_hilb {k : ℕ} (a b : Fin k) :
    pairVec a b ≠ 0 ∧ (fun i ↦ (pairVec a b i : ℝ)) ∈ nonnegOrthant k ∧
      ∀ u ∈ checkerboardLattice k, ∀ w ∈ checkerboardLattice k,
        (fun i ↦ (u i : ℝ)) ∈ nonnegOrthant k →
        (fun i ↦ (w i : ℝ)) ∈ nonnegOrthant k →
        pairVec a b = u + w → u = 0 ∨ w = 0 := by
  refine ⟨fun h0 ↦ by
    have hs := pairVec_sum a b
    rw [h0] at hs; simp at hs, pairVec_nonneg a b, ?_⟩
  intro u hu w hw hu0 hw0 heq
  rw [mem_nonnegOrthant_iff] at hu0 hw0
  have huZ : ∀ i, 0 ≤ u i := fun i ↦ by exact_mod_cast hu0 i
  have hwZ : ∀ i, 0 ≤ w i := fun i ↦ by exact_mod_cast hw0 i
  have hsum_u : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ ↦ huZ i
  have hsum_w : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ ↦ hwZ i
  have htot : ∑ i, u i + ∑ i, w i = 2 := by
    rw [← Finset.sum_add_distrib]
    simpa [heq] using pairVec_sum a b
  obtain ⟨qu, hqu⟩ := mem_checkerboardLattice_iff.mp hu
  obtain ⟨qw, hqw⟩ := mem_checkerboardLattice_iff.mp hw
  have hcases : ∑ i, u i = 0 ∨ ∑ i, w i = 0 := by omega
  rcases hcases with hu_sum | hw_sum
  · left; ext i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ huZ j)).mp hu_sum i (Finset.mem_univ i)
  · right; ext i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hwZ j)).mp hw_sum i (Finset.mem_univ i)

lemma pairVec_eq_iff {k : ℕ} {a₁ b₁ a₂ b₂ : Fin k}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    pairVec a₁ b₁ = pairVec a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro heq
    have hval := fun i ↦ congrFun heq i
    by_cases hab₁ : a₁ = b₁
    · subst hab₁
      have ha : (2 : ℤ) = (if a₁ = a₂ then 1 else 0) + (if a₁ = b₂ then 1 else 0) := by
        simpa [pairVec, Pi.single_apply, eq_comm] using hval a₁
      split_ifs at ha with h1 h2
      · exact ⟨h1, h2⟩
      · omega
      · omega
      · omega
    · have ha1 : (1 : ℤ) = (if a₁ = a₂ then 1 else 0) + (if a₁ = b₂ then 1 else 0) := by
        simpa [pairVec, Pi.single_apply, hab₁, eq_comm] using hval a₁
      have hb1 : (1 : ℤ) = (if b₁ = a₂ then 1 else 0) + (if b₁ = b₂ then 1 else 0) := by
        simpa [pairVec, Pi.single_apply, Ne.symm hab₁, eq_comm] using hval b₁
      have h1 : a₁ = a₂ ∨ a₁ = b₂ := by split_ifs at ha1 <;> omega
      have h2 : b₁ = a₂ ∨ b₁ = b₂ := by split_ifs at hb1 <;> omega
      have hlt₁ : a₁ < b₁ := lt_of_le_of_ne h₁ hab₁
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact (hab₁ h.symm).elim
      · exact ⟨rfl, h⟩
      · exact (not_lt_of_ge (h ▸ h₂) hlt₁).elim
      · exact (hab₁ h.symm).elim
  · rintro ⟨rfl, rfl⟩; rfl

/-- First coordinate `p_S(r)` of the `r`-th vertex of the staircase simplex indexed by `S`. -/
def stairP {m : ℕ} (S : Finset (Fin m)) (r : Fin (m + 1)) : Fin (m + 1) :=
  ⟨(S.filter (fun x : Fin m ↦ x.val < r.val)).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩

lemma stairP_val {m : ℕ} (S : Finset (Fin m)) (r : Fin (m + 1)) :
    (stairP S r).val = (S.filter (fun x : Fin m ↦ x.val < r.val)).card := rfl

/-- Second coordinate `q_S(r)` of the `r`-th vertex of the staircase simplex indexed by `S`. -/
def stairQ {m : ℕ} (S : Finset (Fin m)) (r : Fin (m + 1)) : Fin (m + 1) :=
  ⟨S.card + ((Finset.univ \ S).filter (fun x : Fin m ↦ x.val < r.val)).card, by
    have hdisj : Disjoint S ((Finset.univ \ S).filter (fun x : Fin m ↦ x.val < r.val)) :=
      Disjoint.mono_right (Finset.filter_subset _ _) Finset.disjoint_sdiff
    have hcard := Finset.card_union_of_disjoint hdisj
    have hle : (S ∪ (Finset.univ \ S).filter (fun x : Fin m ↦ x.val < r.val)).card ≤ m := by
      simpa using Finset.card_le_univ
        (S ∪ (Finset.univ \ S).filter (fun x : Fin m ↦ x.val < r.val))
    omega⟩

lemma stairP_add_stairQ_sub {m : ℕ} (S : Finset (Fin m)) (r : Fin (m + 1)) :
    (stairP S r).val + (stairQ S r).val = S.card + r.val := by
  simp only [stairP, stairQ]
  have hpart : (S.filter (fun x : Fin m ↦ x.val < r.val)).card +
      ((Finset.univ \ S).filter (fun x : Fin m ↦ x.val < r.val)).card =
      ((Finset.univ : Finset (Fin m)).filter (fun x : Fin m ↦ x.val < r.val)).card := by
    rw [← Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) Finset.disjoint_sdiff), ← Finset.filter_union]
    congr 1; ext x; simp
  have hlt_card : ((Finset.univ : Finset (Fin m)).filter (fun x : Fin m ↦ x.val < r.val)).card =
      r.val := by
    have hbij : ((Finset.univ : Finset (Fin m)).filter (fun x : Fin m ↦ x.val < r.val)) =
        (Finset.range r.val).attach.image (fun x ↦ ⟨x.1, lt_of_lt_of_le
          (Finset.mem_range.mp x.2) (Nat.le_of_lt_succ r.2)⟩) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hx; exact ⟨x.val, hx, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  omega

lemma stairP_le_card {m : ℕ} (S : Finset (Fin m)) (r : Fin (m + 1)) :
    (stairP S r).val ≤ S.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

lemma card_le_stairQ {m : ℕ} (S : Finset (Fin m)) (r : Fin (m + 1)) :
    S.card ≤ (stairQ S r).val :=
  Nat.le_add_right _ _

lemma stairP_le_stairQ {m : ℕ} (S : Finset (Fin m)) (r : Fin (m + 1)) :
    stairP S r ≤ stairQ S r :=
  Fin.le_def.mpr (le_trans (stairP_le_card S r) (card_le_stairQ S r))

lemma stairP_mono {m : ℕ} (S : Finset (Fin m)) {r₁ r₂ : Fin (m + 1)}
    (h : r₁ ≤ r₂) : stairP S r₁ ≤ stairP S r₂ :=
  Finset.card_le_card fun _ hx ↦ by
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 h⟩

lemma stairQ_mono {m : ℕ} (S : Finset (Fin m)) {r₁ r₂ : Fin (m + 1)}
    (h : r₁ ≤ r₂) : stairQ S r₁ ≤ stairQ S r₂ :=
  Nat.add_le_add_left (Finset.card_le_card fun _ hx ↦ by
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 h⟩) _

private lemma stairP_zero {m : ℕ} (S : Finset (Fin m)) : (stairP S 0).val = 0 := by
  simp [stairP]

private lemma stairQ_zero {m : ℕ} (S : Finset (Fin m)) : (stairQ S 0).val = S.card := by
  simp [stairQ]

private lemma stairP_last {m : ℕ} (S : Finset (Fin m)) :
    (stairP S (Fin.last m)).val = S.card := by
  simp only [stairP, Fin.val_last]
  have : S.filter (fun x : Fin m ↦ x.val < m) = S := Finset.filter_true_of_mem fun x _ ↦ x.2
  rw [this]

private lemma stairQ_last {m : ℕ} (S : Finset (Fin m)) : (stairQ S (Fin.last m)).val = m := by
  have hsum := stairP_add_stairQ_sub S (Fin.last m)
  rw [stairP_last, Fin.val_last] at hsum; omega

private lemma stairP_succ {m : ℕ} (S : Finset (Fin m)) (r : Fin m) :
    (stairP S r.succ).val = (stairP S r.castSucc).val + if r ∈ S then 1 else 0 := by
  simp only [stairP, Fin.val_succ, Fin.val_castSucc]
  have heq : S.filter (fun x : Fin m ↦ x.val < r.val + 1) =
      if r ∈ S then insert r (S.filter (fun x : Fin m ↦ x.val < r.val))
      else S.filter (fun x : Fin m ↦ x.val < r.val) := by
    by_cases hr : r ∈ S
    · simp only [hr, ↓reduceIte]
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro ⟨hxS, hlt⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
        · exact Or.inr ⟨hxS, h⟩
        · exact Or.inl (Fin.ext h)
      · rintro (rfl | ⟨hxS, hlt⟩)
        · exact ⟨hr, Nat.lt_succ_self _⟩
        · exact ⟨hxS, Nat.lt_succ_of_lt hlt⟩
    · simp only [hr, ↓reduceIte]
      ext x; simp only [Finset.mem_filter]
      constructor
      · intro ⟨hxS, hlt⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
        · exact ⟨hxS, h⟩
        · exact (hr (Fin.ext h ▸ hxS)).elim
      · intro ⟨hxS, hlt⟩; exact ⟨hxS, Nat.lt_succ_of_lt hlt⟩
  rw [heq]
  by_cases hr : r ∈ S
  · simp only [hr, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp)]
  · simp only [hr, ↓reduceIte, add_zero]

private lemma stairQ_succ {m : ℕ} (S : Finset (Fin m)) (r : Fin m) :
    (stairQ S r.succ).val = (stairQ S r.castSucc).val + if r ∈ S then 0 else 1 := by
  have h1 := stairP_add_stairQ_sub S r.succ
  have h2 := stairP_add_stairQ_sub S r.castSucc
  have hp := stairP_succ S r
  simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
  split_ifs at hp ⊢ <;> omega

/-- The staircase vertex `pairVec (stairP S r) (stairQ S r)`. -/
def stairVert {m : ℕ} (S : Finset (Fin m)) (r : Fin (m + 1)) : Fin (m + 1) → ℤ :=
  pairVec (stairP S r) (stairQ S r)

/-- Definitional unfolding of `stairVert`. -/
lemma stairVert_def {m : ℕ} (S : Finset (Fin m)) (r : Fin (m + 1)) :
    stairVert S r = pairVec (stairP S r) (stairQ S r) := rfl

private lemma stairVert_injective {m : ℕ} (S : Finset (Fin m)) :
    Function.Injective (stairVert S) := by
  intro r₁ r₂ heq
  have hpq := (pairVec_eq_iff (stairP_le_stairQ S r₁) (stairP_le_stairQ S r₂)).mp heq
  have h1 := stairP_add_stairQ_sub S r₁
  have h2 := stairP_add_stairQ_sub S r₂
  rw [hpq.1, hpq.2] at h1
  exact Fin.ext (by omega)

/-- The staircase simplex indexed by `S : Finset (Fin m)`. -/
def staircaseSimplex (m : ℕ) (S : Finset (Fin m)) : Finset (Fin (m + 1) → ℤ) :=
  Finset.univ.image (stairVert S)

/-- The staircase triangulation of `(nonnegOrthant (m + 1), checkerboardLattice (m + 1))`. -/
def staircaseTriangulation (m : ℕ) : Finset (Finset (Fin (m + 1) → ℤ)) :=
  Finset.univ.image (staircaseSimplex m)

/-- Definitional unfolding of `staircaseTriangulation`. -/
lemma staircaseTriangulation_def (m : ℕ) :
    staircaseTriangulation m = Finset.univ.image (staircaseSimplex m) := rfl

/-! ### Telescoping reconstruction for staircase simplices -/

/-- Prefix sum `∑_{i < idx} y i` used in staircase reconstruction and hyperplane functionals. -/
def partialSum {k : ℕ} (y : Fin k → ℝ) (idx : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < idx), y i

private lemma partialSum_zero {k : ℕ} (y : Fin k → ℝ) : partialSum y 0 = 0 := by
  simp [partialSum]

private lemma partialSum_succ {k : ℕ} (y : Fin k → ℝ) (a : Fin k) :
    partialSum y (a.val + 1) = partialSum y a.val + y a := by
  simp only [partialSum]
  have heq : (Finset.univ : Finset (Fin k)).filter (fun i : Fin k ↦ i.val < a.val + 1) =
      insert a ((Finset.univ : Finset (Fin k)).filter (fun i : Fin k ↦ i.val < a.val)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hlt
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | hlt)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt hlt
  rw [heq, Finset.sum_insert (by simp), add_comm]

private lemma partialSum_full {k : ℕ} (y : Fin k → ℝ) :
    partialSum y k = ∑ i : Fin k, y i := by
  simp only [partialSum]
  congr 1; exact Finset.filter_true_of_mem fun i _ ↦ i.2

private lemma partialSum_mono {k : ℕ} {y : Fin k → ℝ} (hy : ∀ i, 0 ≤ y i)
    {a b : ℕ} (hab : a ≤ b) :
    partialSum y a ≤ partialSum y b :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega)
    (fun i _ _ ↦ hy i)

private noncomputable def stairU {m : ℕ} (S : Finset (Fin m)) (y : Fin (m + 1) → ℝ) :
    Fin (m + 2) → ℝ :=
  Fin.cases 0 (Fin.snoc (fun r : Fin m ↦
    if r ∈ S then partialSum y ((stairP S r.castSucc).val + 1)
    else partialSum y ((stairQ S r.castSucc).val + 1) - (∑ i, y i) / 2) ((∑ i, y i) / 2))

private lemma stairU_zero {m : ℕ} (S : Finset (Fin m)) (y : Fin (m + 1) → ℝ) :
    stairU S y 0 = 0 := rfl

private lemma stairU_last {m : ℕ} (S : Finset (Fin m)) (y : Fin (m + 1) → ℝ) :
    stairU S y (Fin.last (m + 1)) = (∑ i, y i) / 2 := by
  have h : Fin.last (m + 1) = (Fin.last m).succ := rfl
  rw [h, stairU, Fin.cases_succ, Fin.snoc_last]

private lemma stairU_mid {m : ℕ} (S : Finset (Fin m)) (y : Fin (m + 1) → ℝ) (r : Fin m) :
    stairU S y r.castSucc.succ =
      if r ∈ S then partialSum y ((stairP S r.castSucc).val + 1)
      else partialSum y ((stairQ S r.castSucc).val + 1) - (∑ i, y i) / 2 := by
  simp only [stairU, Fin.cases_succ, Fin.snoc_castSucc]

private lemma sum_diff_filter_eq {m : ℕ} (f : Fin (m + 2) → ℝ) (lo hi : Fin (m + 1))
    (hle : lo ≤ hi) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ lo ≤ r ∧ r ≤ hi),
      (f r.succ - f r.castSucc) = f hi.succ - f lo.castSucc := by
  have hrange : ∀ n : ℕ, ∀ (hn : n ≤ m + 1), ∀ (a : ℕ) (ha : a ≤ n),
      ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ a ≤ r.val ∧ r.val < n),
        (f r.succ - f r.castSucc) = f ⟨n, by omega⟩ - f ⟨a, by omega⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn a ha
      have ha0 : a = 0 := by omega
      subst ha0
      have hemp : (Finset.univ : Finset (Fin (m + 1))).filter
          (fun r : Fin (m + 1) ↦ 0 ≤ r.val ∧ r.val < 0) = ∅ := by
        ext r; simp
      rw [hemp, Finset.sum_empty, sub_self]
    | succ n ih =>
      intro hn a ha
      rcases eq_or_lt_of_le ha with rfl | hlt
      · have hemp : (Finset.univ : Finset (Fin (m + 1))).filter
            (fun r : Fin (m + 1) ↦ n + 1 ≤ r.val ∧ r.val < n + 1) = ∅ := by
          ext r; simp
        rw [hemp, Finset.sum_empty, sub_self]
      · let rn : Fin (m + 1) := ⟨n, by omega⟩
        have hsplit : (Finset.univ : Finset (Fin (m + 1))).filter
            (fun r : Fin (m + 1) ↦ a ≤ r.val ∧ r.val < n + 1) =
            insert rn ((Finset.univ : Finset (Fin (m + 1))).filter
              (fun r : Fin (m + 1) ↦ a ≤ r.val ∧ r.val < n)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, rn]
          omega
        rw [hsplit, Finset.sum_insert (by simp [rn]), ih (by omega) a (by omega)]
        have h1 : rn.succ = ⟨n + 1, by omega⟩ := rfl
        have h2 : rn.castSucc = ⟨n, by omega⟩ := rfl
        rw [h1, h2]; ring
  have h1 := hrange (hi.val + 1) (Nat.succ_le_of_lt hi.2) lo.val (Nat.le_succ_of_le hle)
  have hfilt : (Finset.univ : Finset (Fin (m + 1))).filter
      (fun r : Fin (m + 1) ↦ lo ≤ r ∧ r ≤ hi) =
      (Finset.univ : Finset (Fin (m + 1))).filter
        (fun r : Fin (m + 1) ↦ lo.val ≤ r.val ∧ r.val < hi.val + 1) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  rw [hfilt, h1]; rfl

lemma stairP_eq_interval {m : ℕ} (S : Finset (Fin m)) (k : Fin (m + 1))
    (hk : k.val ≤ S.card) :
    ∃ lo hi : Fin (m + 1), lo ≤ hi ∧
      (∀ r : Fin (m + 1), stairP S r = k ↔ lo ≤ r ∧ r ≤ hi) ∧
      (lo.val = 0 → k.val = 0) ∧
      (∀ (r : Fin m), r.succ = lo → r ∈ S ∧ (stairP S r.castSucc).val + 1 = k.val) ∧
      (hi = Fin.last m → k.val = S.card) ∧
      (∀ (r : Fin m), r.castSucc = hi →
        r ∈ S ∧ (stairP S r.castSucc).val = k.val ∧ k.val < S.card) := by
  let F : Finset (Fin (m + 1)) := Finset.univ.filter (fun r : Fin (m + 1) ↦ stairP S r = k)
  have hF_ne : F.Nonempty := by
    have hex : ∀ n : ℕ, (hn : n ≤ m) → ∀ v ≤ (stairP S ⟨n, by omega⟩).val,
        ∃ r : Fin (m + 1), r.val ≤ n ∧ (stairP S r).val = v := by
      intro n
      induction n with
      | zero =>
        intro hn v hv
        have h0 := stairP_zero S
        have hv0 : v = 0 := by change v ≤ (stairP S 0).val at hv; omega
        exact ⟨0, le_refl _, by rw [h0, hv0]⟩
      | succ n ih =>
        intro hn v hv
        let rn : Fin m := ⟨n, by omega⟩
        have hstep := stairP_succ S rn
        have h1 : rn.succ = ⟨n + 1, by omega⟩ := rfl
        have h2 : rn.castSucc = ⟨n, by omega⟩ := rfl
        rw [h1, h2] at hstep
        by_cases hle : v ≤ (stairP S ⟨n, by omega⟩).val
        · obtain ⟨r, hr, hrv⟩ := ih (by omega) v hle
          exact ⟨r, by omega, hrv⟩
        · have hv_eq : v = (stairP S ⟨n + 1, by omega⟩).val := by split_ifs at hstep <;> omega
          exact ⟨⟨n + 1, by omega⟩, le_refl _, hv_eq.symm⟩
    obtain ⟨r, _, hrv⟩ := hex m (le_refl _) k.val (by
      have := stairP_last S; change k.val ≤ (stairP S (Fin.last m)).val; omega)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hrv⟩⟩
  let lo := F.min' hF_ne
  let hi := F.max' hF_ne
  have hlo_eq : stairP S lo = k := (Finset.mem_filter.mp (F.min'_mem hF_ne)).2
  have hhi_eq : stairP S hi = k := (Finset.mem_filter.mp (F.max'_mem hF_ne)).2
  refine ⟨lo, hi, F.min'_le hi (F.max'_mem hF_ne), ?_, ?_, ?_, ?_, ?_⟩
  · intro r; constructor
    · intro hr
      have hm : r ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      exact ⟨F.min'_le r hm, F.le_max' r hm⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm (hhi_eq ▸ stairP_mono S h2) (hlo_eq ▸ stairP_mono S h1)
  · intro h0
    have hlo0 : lo = 0 := Fin.ext h0
    rw [← hlo_eq, hlo0, stairP_zero]
  · intro r hr
    have hlt : r.castSucc < lo := by rw [← hr]; exact Fin.castSucc_lt_succ
    have hnot : r.castSucc ∉ F := fun hm ↦ not_lt_of_ge (F.min'_le _ hm) hlt
    have hne : stairP S r.castSucc ≠ k := by simpa [F] using hnot
    have hle : stairP S r.castSucc ≤ k := hlo_eq ▸ stairP_mono S hlt.le
    have hstep := stairP_succ S r
    rw [hr, hlo_eq] at hstep
    have hlt' : (stairP S r.castSucc).val < k.val := lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h))
    by_cases hmem : r ∈ S
    · simp only [hmem, ↓reduceIte] at hstep; exact ⟨hmem, hstep.symm⟩
    · simp only [hmem, ↓reduceIte, add_zero] at hstep; omega
  · intro hlast
    rw [← hhi_eq, hlast, stairP_last]
  · intro r hr
    have hlt : hi < r.succ := by rw [← hr]; exact Fin.castSucc_lt_succ
    have hnot : r.succ ∉ F := fun hm ↦ not_lt_of_ge (F.le_max' _ hm) hlt
    have hne : stairP S r.succ ≠ k := by simpa [F] using hnot
    have hge : k ≤ stairP S r.succ := hhi_eq ▸ stairP_mono S hlt.le
    have hstep := stairP_succ S r
    rw [hr, hhi_eq] at hstep
    have hgt : k.val < (stairP S r.succ).val := lt_of_le_of_ne hge (fun h ↦ hne (Fin.ext h.symm))
    have hle_card := stairP_le_card S r.succ
    by_cases hmem : r ∈ S
    · exact ⟨hmem, by rw [hr, hhi_eq], by omega⟩
    · simp only [hmem, ↓reduceIte, add_zero] at hstep; omega

lemma stairQ_eq_interval {m : ℕ} (S : Finset (Fin m)) (k : Fin (m + 1))
    (hk : S.card ≤ k.val) :
    ∃ lo hi : Fin (m + 1), lo ≤ hi ∧
      (∀ r : Fin (m + 1), stairQ S r = k ↔ lo ≤ r ∧ r ≤ hi) ∧
      (lo.val = 0 → k.val = S.card) ∧
      (∀ (r : Fin m), r.succ = lo →
        r ∉ S ∧ (stairQ S r.castSucc).val + 1 = k.val ∧ S.card < k.val) ∧
      (hi = Fin.last m → k.val = m) ∧
      (∀ (r : Fin m), r.castSucc = hi → r ∉ S ∧ (stairQ S r.castSucc).val = k.val) := by
  let F : Finset (Fin (m + 1)) := Finset.univ.filter (fun r : Fin (m + 1) ↦ stairQ S r = k)
  have hF_ne : F.Nonempty := by
    have hex : ∀ n : ℕ, (hn : n ≤ m) → ∀ v, S.card ≤ v →
        v ≤ (stairQ S ⟨n, by omega⟩).val →
        ∃ r : Fin (m + 1), r.val ≤ n ∧ (stairQ S r).val = v := by
      intro n
      induction n with
      | zero =>
        intro hn v hv1 hv2
        have h0 := stairQ_zero S
        have hv_eq : v = S.card := by change v ≤ (stairQ S 0).val at hv2; omega
        exact ⟨0, le_refl _, by rw [h0, hv_eq]⟩
      | succ n ih =>
        intro hn v hv1 hv2
        let rn : Fin m := ⟨n, by omega⟩
        have hstep := stairQ_succ S rn
        have h1 : rn.succ = ⟨n + 1, by omega⟩ := rfl
        have h2 : rn.castSucc = ⟨n, by omega⟩ := rfl
        rw [h1, h2] at hstep
        by_cases hle : v ≤ (stairQ S ⟨n, by omega⟩).val
        · obtain ⟨r, hr, hrv⟩ := ih (by omega) v hv1 hle
          exact ⟨r, by omega, hrv⟩
        · have hv_eq : v = (stairQ S ⟨n + 1, by omega⟩).val := by split_ifs at hstep <;> omega
          exact ⟨⟨n + 1, by omega⟩, le_refl _, hv_eq.symm⟩
    obtain ⟨r, _, hrv⟩ := hex m (le_refl _) k.val hk (by
      have := stairQ_last S; change k.val ≤ (stairQ S (Fin.last m)).val; omega)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hrv⟩⟩
  let lo := F.min' hF_ne
  let hi := F.max' hF_ne
  have hlo_eq : stairQ S lo = k := (Finset.mem_filter.mp (F.min'_mem hF_ne)).2
  have hhi_eq : stairQ S hi = k := (Finset.mem_filter.mp (F.max'_mem hF_ne)).2
  refine ⟨lo, hi, F.min'_le hi (F.max'_mem hF_ne), ?_, ?_, ?_, ?_, ?_⟩
  · intro r; constructor
    · intro hr
      have hm : r ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      exact ⟨F.min'_le r hm, F.le_max' r hm⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm (hhi_eq ▸ stairQ_mono S h2) (hlo_eq ▸ stairQ_mono S h1)
  · intro h0
    have hlo0 : lo = 0 := Fin.ext h0
    rw [← hlo_eq, hlo0, stairQ_zero]
  · intro r hr
    have hlt : r.castSucc < lo := by rw [← hr]; exact Fin.castSucc_lt_succ
    have hnot : r.castSucc ∉ F := fun hm ↦ not_lt_of_ge (F.min'_le _ hm) hlt
    have hne : stairQ S r.castSucc ≠ k := by simpa [F] using hnot
    have hle : stairQ S r.castSucc ≤ k := hlo_eq ▸ stairQ_mono S hlt.le
    have hstep := stairQ_succ S r
    rw [hr, hlo_eq] at hstep
    have hlt' : (stairQ S r.castSucc).val < k.val := lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h))
    have hge_card := card_le_stairQ S r.castSucc
    by_cases hmem : r ∈ S
    · simp only [hmem, ↓reduceIte, add_zero] at hstep; omega
    · simp only [hmem, ↓reduceIte] at hstep; exact ⟨hmem, hstep.symm, by omega⟩
  · intro hlast
    rw [← hhi_eq, hlast, stairQ_last]
  · intro r hr
    have hlt : hi < r.succ := by rw [← hr]; exact Fin.castSucc_lt_succ
    have hnot : r.succ ∉ F := fun hm ↦ not_lt_of_ge (F.le_max' _ hm) hlt
    have hne : stairQ S r.succ ≠ k := by simpa [F] using hnot
    have hge : k ≤ stairQ S r.succ := hhi_eq ▸ stairQ_mono S hlt.le
    have hstep := stairQ_succ S r
    rw [hr, hhi_eq] at hstep
    have hgt : k.val < (stairQ S r.succ).val := lt_of_le_of_ne hge (fun h ↦ hne (Fin.ext h.symm))
    by_cases hmem : r ∈ S
    · simp only [hmem, ↓reduceIte, add_zero] at hstep; omega
    · exact ⟨hmem, by rw [hr, hhi_eq]⟩

private lemma stair_reconstruct {m : ℕ} (S : Finset (Fin m)) (y : Fin (m + 1) → ℝ) :
    ∑ r : Fin (m + 1), (stairU S y r.succ - stairU S y r.castSucc) •
      (fun k ↦ (stairVert S r k : ℝ)) = y := by
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stairVert, pairVec, Pi.add_apply,
    Int.cast_add, mul_add, Finset.sum_add_distrib]
  have hsingle : ∀ (f : Fin (m + 1) → Fin (m + 1)),
      ∑ r : Fin (m + 1), (stairU S y r.succ - stairU S y r.castSucc) *
        (((Pi.single (f r) (1 : ℤ) : Fin (m + 1) → ℤ) k : ℤ) : ℝ) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ f r = k),
        (stairU S y r.succ - stairU S y r.castSucc) := fun f ↦ by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h : f r = k
    · simp [h]
    · simp only [h, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm h), Int.cast_zero, mul_zero]
  rw [hsingle (stairP S), hsingle (stairQ S)]
  have hP_eval : ∀ (hk : k.val ≤ S.card),
      ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ stairP S r = k),
        (stairU S y r.succ - stairU S y r.castSucc) =
      (if k.val = S.card then (∑ i, y i) / 2 else partialSum y (k.val + 1)) -
        partialSum y k.val := by
    intro hk
    obtain ⟨lo, hi, hle, hiff, hlo0, hlo_pred, hhi_last, hhi_next⟩ := stairP_eq_interval S k hk
    rw [show Finset.univ.filter (fun r ↦ stairP S r = k) =
        Finset.univ.filter (fun r ↦ lo ≤ r ∧ r ≤ hi) by ext r; simp [hiff],
      sum_diff_filter_eq (stairU S y) lo hi hle]
    have hlo_val : stairU S y lo.castSucc = partialSum y k.val := by
      cases lo using Fin.cases with
      | zero =>
        have hk0 : k.val = 0 := hlo0 rfl
        rw [Fin.castSucc_zero, stairU_zero, hk0, partialSum_zero]
      | succ r =>
        obtain ⟨hrS, hr_eq⟩ := hlo_pred r rfl
        have hcast : r.succ.castSucc = r.castSucc.succ := rfl
        rw [hcast, stairU_mid]
        simp only [hrS, ↓reduceIte, hr_eq]
    have hhi_val : stairU S y hi.succ =
        if k.val = S.card then (∑ i, y i) / 2 else partialSum y (k.val + 1) := by
      cases hi using Fin.lastCases with
      | last =>
        have hkc : k.val = S.card := hhi_last rfl
        have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
        rw [hlast, stairU_last, hkc]; simp
      | cast r =>
        obtain ⟨hrS, hr_eq, hlt_c⟩ := hhi_next r rfl
        rw [stairU_mid]
        simp only [hrS, ↓reduceIte, hr_eq, hlt_c.ne]
    rw [hhi_val, hlo_val]
  have hQ_eval : ∀ (hk : S.card ≤ k.val),
      ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ stairQ S r = k),
        (stairU S y r.succ - stairU S y r.castSucc) =
      (partialSum y (k.val + 1) - (∑ i, y i) / 2) -
        (if k.val = S.card then 0 else partialSum y k.val - (∑ i, y i) / 2) := by
    intro hk
    obtain ⟨lo, hi, hle, hiff, hlo0, hlo_pred, hhi_last, hhi_next⟩ := stairQ_eq_interval S k hk
    rw [show Finset.univ.filter (fun r ↦ stairQ S r = k) =
        Finset.univ.filter (fun r ↦ lo ≤ r ∧ r ≤ hi) by ext r; simp [hiff],
      sum_diff_filter_eq (stairU S y) lo hi hle]
    have hlo_val : stairU S y lo.castSucc =
        if k.val = S.card then 0 else partialSum y k.val - (∑ i, y i) / 2 := by
      cases lo using Fin.cases with
      | zero =>
        have hkc : k.val = S.card := hlo0 rfl
        rw [Fin.castSucc_zero, stairU_zero, hkc]; simp
      | succ r =>
        obtain ⟨hrnS, hr_eq, hgt_c⟩ := hlo_pred r rfl
        have hcast : r.succ.castSucc = r.castSucc.succ := rfl
        rw [hcast, stairU_mid]
        simp only [hrnS, ↓reduceIte, hr_eq, hgt_c.ne']
    have hhi_val : stairU S y hi.succ = partialSum y (k.val + 1) - (∑ i, y i) / 2 := by
      cases hi using Fin.lastCases with
      | last =>
        have hkm : k.val = m := hhi_last rfl
        have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
        rw [hlast, stairU_last, hkm, partialSum_full]; ring
      | cast r =>
        obtain ⟨hrnS, hr_eq⟩ := hhi_next r rfl
        rw [stairU_mid]
        simp only [hrnS, ↓reduceIte, hr_eq]
    rw [hhi_val, hlo_val]
  rcases lt_trichotomy k.val S.card with hlt | heq | hgt
  · have hQ_empty : Finset.univ.filter (fun r : Fin (m + 1) ↦ stairQ S r = k) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro h; have := card_le_stairQ S r; rw [h] at this; omega
    rw [hP_eval hlt.le, hQ_empty, Finset.sum_empty, add_zero, partialSum_succ]
    simp only [hlt.ne, ↓reduceIte]; ring
  · rw [hP_eval heq.le, hQ_eval heq.ge, partialSum_succ]
    simp only [heq, ↓reduceIte]; ring
  · have hP_empty : Finset.univ.filter (fun r : Fin (m + 1) ↦ stairP S r = k) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro h; have := stairP_le_card S r; rw [h] at this; omega
    rw [hP_empty, Finset.sum_empty, zero_add, hQ_eval hgt.le, partialSum_succ]
    simp only [hgt.ne', ↓reduceIte]; ring

lemma staircaseSimplex_li {m : ℕ} (S : Finset (Fin m)) :
    LinearIndependent ℝ (fun v : staircaseSimplex m S ↦ fun i ↦ (v.1 i : ℝ)) := by
  have hcard : (staircaseSimplex m S).card = m + 1 := by
    rw [staircaseSimplex, Finset.card_image_of_injective _ (stairVert_injective S),
      Finset.card_univ, Fintype.card_fin]
  have hspan : Submodule.span ℝ
      (Set.range (fun v : staircaseSimplex m S ↦ fun i ↦ (v.1 i : ℝ))) = ⊤ := by
    rw [eq_top_iff]; intro y _
    rw [← stair_reconstruct S y]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ?_
    exact ⟨⟨stairVert S r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩, rfl⟩
  exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by
    rw [Fintype.card_coe, hcard, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])

lemma staircaseSimplex_span_int {m : ℕ} (S : Finset (Fin m)) :
    (Submodule.span ℤ (staircaseSimplex m S : Set (Fin (m + 1) → ℤ)) :
      Set (Fin (m + 1) → ℤ)) = (checkerboardLattice (m + 1) : Set (Fin (m + 1) → ℤ)) := by
  ext y
  constructor
  · intro hy
    have hsub : (staircaseSimplex m S : Set (Fin (m + 1) → ℤ)) ⊆
        (checkerboardLattice (m + 1)).toIntSubmodule := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
      exact pairVec_mem_checkerboard _ _
    exact Submodule.span_le.mpr hsub hy
  · intro hy
    obtain ⟨half, hhalf⟩ := mem_checkerboardLattice_iff.mp hy
    let partialZ : ℕ → ℤ := fun idx ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.val < idx), y i
    let uZ : Fin (m + 2) → ℤ :=
      Fin.cases 0 (Fin.snoc (fun r : Fin m ↦
        if r ∈ S then partialZ ((stairP S r.castSucc).val + 1)
        else partialZ ((stairQ S r.castSucc).val + 1) - half) half)
    have hcast_half : (half : ℝ) = (∑ i : Fin (m + 1), (y i : ℝ)) / 2 := by
      have h1 : (∑ i : Fin (m + 1), (y i : ℝ)) = 2 * (half : ℝ) := by exact_mod_cast hhalf
      linarith
    have hcast_u : ∀ t : Fin (m + 2),
        (uZ t : ℝ) = stairU S (fun i ↦ (y i : ℝ)) t := by
      intro t
      cases t using Fin.cases with
      | zero => simp [uZ, stairU]
      | succ t' =>
        cases t' using Fin.lastCases with
        | last =>
          change (uZ (Fin.last m).succ : ℝ) = stairU S (fun i ↦ (y i : ℝ)) (Fin.last (m + 1))
          rw [stairU_last]
          simp only [uZ, Fin.cases_succ, Fin.snoc_last]
          exact hcast_half
        | cast r =>
          rw [stairU_mid]
          simp only [uZ, Fin.cases_succ, Fin.snoc_castSucc, partialZ, partialSum]
          split_ifs <;> simp [hcast_half]
    have hrecon : ∑ r : Fin (m + 1), (uZ r.succ - uZ r.castSucc) • stairVert S r = y := by
      ext k
      have hR := congrFun (stair_reconstruct S (fun i ↦ (y i : ℝ))) k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hR ⊢
      have hR' : ∑ r : Fin (m + 1),
          ((uZ r.succ - uZ r.castSucc : ℤ) : ℝ) * (stairVert S r k : ℝ) = (y k : ℝ) := by
        convert hR using 2 with r _
        rw [Int.cast_sub, hcast_u r.succ, hcast_u r.castSucc]
      exact_mod_cast hR'
    rw [← hrecon]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ r)

/-! ### Covering of the nonnegative orthant via sorted merge -/

private lemma exists_merge_sorted : ∀ (n a b : ℕ) (hab : a + b = n),
    ∀ (f : Fin a → ℝ) (g : Fin b → ℝ), Monotone f → Monotone g →
    ∃ S : Finset (Fin n), ∃ hS : S.card = a,
      ∀ (r₁ r₂ : Fin n), r₁ ≤ r₂ →
        (if h₁ : r₁ ∈ S then f ⟨(S.filter (fun x : Fin n ↦ x.val < r₁.val)).card,
            lt_of_lt_of_le (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ by
              have := hsub h₁; simp at this⟩) (by omega)⟩
          else g ⟨((Finset.univ \ S).filter (fun x : Fin n ↦ x.val < r₁.val)).card,
            lt_of_lt_of_le (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ by
              have := hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h₁⟩); simp at this⟩)
              (by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]
                  omega)⟩) ≤
        (if h₂ : r₂ ∈ S then f ⟨(S.filter (fun x : Fin n ↦ x.val < r₂.val)).card,
            lt_of_lt_of_le (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ by
              have := hsub h₂; simp at this⟩) (by omega)⟩
          else g ⟨((Finset.univ \ S).filter (fun x : Fin n ↦ x.val < r₂.val)).card,
            lt_of_lt_of_le (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ by
              have := hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h₂⟩); simp at this⟩)
              (by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]
                  omega)⟩) := by
  intro n
  induction n with
  | zero =>
    intro a b hab _ _ _ _
    exact ⟨∅, by simp; omega, fun r₁ ↦ Fin.elim0 r₁⟩
  | succ n ih =>
    intro a b hab f g hf hg
    rcases a with _ | a'
    · refine ⟨∅, rfl, fun r₁ r₂ hle ↦ ?_⟩
      simp only [Finset.notMem_empty, ↓reduceDIte]
      refine hg (Fin.mk_le_mk.mpr (Finset.card_le_card fun x hx ↦ ?_))
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_of_lt_of_le hx.2 hle⟩
    · rcases b with _ | b'
      · refine ⟨Finset.univ, by simp; omega, fun r₁ r₂ hle ↦ ?_⟩
        simp only [Finset.mem_univ, ↓reduceDIte]
        refine hf (Fin.mk_le_mk.mpr (Finset.card_le_card fun x hx ↦ ?_))
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_of_lt_of_le hx.2 hle⟩
      · by_cases hfg : f 0 ≤ g 0
        · obtain ⟨S', hS'_card, hS'_mono⟩ := ih a' (b' + 1) (by omega) (f ∘ Fin.succ) g
            (fun i j hij ↦ hf (Fin.succ_le_succ_iff.mpr hij)) hg
          let S : Finset (Fin (n + 1)) := insert 0 (S'.image Fin.succ)
          have h0_nmem : (0 : Fin (n + 1)) ∉ S'.image Fin.succ := by simp
          have hS_card : S.card = a' + 1 := by
            rw [Finset.card_insert_of_notMem h0_nmem,
              Finset.card_image_of_injective _ (Fin.succ_injective n), hS'_card]
          have hcard_S : ∀ r : Fin n,
              (S.filter (fun x : Fin (n + 1) ↦ x.val < r.succ.val)).card =
              (S'.filter (fun x : Fin n ↦ x.val < r.val)).card + 1 := fun r ↦ by
            have heq : S.filter (fun x : Fin (n + 1) ↦ x.val < r.succ.val) =
                insert 0 ((S'.filter (fun x : Fin n ↦ x.val < r.val)).image Fin.succ) := by
              ext x; cases x using Fin.cases with
              | zero => simp [S]
              | succ y =>
                simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
                  Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right, Fin.val_succ,
                  Nat.add_lt_add_iff_right]
            rw [heq, Finset.card_insert_of_notMem (by simp),
              Finset.card_image_of_injective _ (Fin.succ_injective n)]
          have hcard_Sc : ∀ r : Fin n,
              ((Finset.univ \ S).filter (fun x : Fin (n + 1) ↦ x.val < r.succ.val)).card =
              ((Finset.univ \ S').filter (fun x : Fin n ↦ x.val < r.val)).card := fun r ↦ by
            have heq : (Finset.univ \ S).filter (fun x : Fin (n + 1) ↦ x.val < r.succ.val) =
                ((Finset.univ \ S').filter (fun x : Fin n ↦ x.val < r.val)).image Fin.succ := by
              ext x; cases x using Fin.cases with
              | zero => simp [S]
              | succ y =>
                simp only [S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
                  Finset.mem_insert, Finset.mem_image, Fin.succ_ne_zero, false_or, Fin.succ_inj,
                  exists_eq_right, Fin.val_succ, Nat.add_lt_add_iff_right]
            rw [heq, Finset.card_image_of_injective _ (Fin.succ_injective n)]
          refine ⟨S, hS_card, fun r₁ r₂ hle ↦ ?_⟩
          cases r₁ using Fin.cases with
          | zero =>
            cases r₂ using Fin.cases with
            | zero => exact le_refl _
            | succ y₂ =>
              have h0_in : (0 : Fin (n + 1)) ∈ S := Finset.mem_insert_self _ _
              simp only [h0_in, ↓reduceDIte]
              have h0_zero : ∀ h, (⟨(S.filter
                  (fun x : Fin (n + 1) ↦ x.val < (0 : Fin (n + 1)).val)).card,
                  h⟩ : Fin (a' + 1)) = 0 := fun _ ↦ Fin.ext (by simp)
              rw [h0_zero]
              by_cases hy₂ : y₂.succ ∈ S
              · simp only [hy₂, ↓reduceDIte]
                exact hf (Fin.zero_le _)
              · simp only [hy₂, ↓reduceDIte]
                exact le_trans hfg (hg (Fin.zero_le _))
          | succ y₁ =>
            cases r₂ using Fin.cases with
            | zero => exact (not_lt_of_ge hle (Fin.succ_pos y₁)).elim
            | succ y₂ =>
              have hy_le : y₁ ≤ y₂ := Fin.succ_le_succ_iff.mp hle
              have hm := hS'_mono y₁ y₂ hy_le
              have hmem1 : y₁.succ ∈ S ↔ y₁ ∈ S' := by simp [S]
              have hmem2 : y₂.succ ∈ S ↔ y₂ ∈ S' := by simp [S]
              by_cases h1 : y₁ ∈ S' <;> by_cases h2 : y₂ ∈ S'
              · simp only [h1, h2, hmem1.mpr h1, hmem2.mpr h2, ↓reduceDIte,
                  Function.comp_apply] at hm ⊢
                convert hm using 1 <;> congr 1 <;> exact Fin.ext (hcard_S _)
              · simp only [h1, h2, hmem1.mpr h1, hmem2.not.mpr h2, ↓reduceDIte,
                  Function.comp_apply] at hm ⊢
                convert hm using 1
                · congr 1; exact Fin.ext (hcard_S y₁)
                · congr 1; exact Fin.ext (hcard_Sc y₂)
              · simp only [h1, h2, hmem1.not.mpr h1, hmem2.mpr h2, ↓reduceDIte,
                  Function.comp_apply] at hm ⊢
                convert hm using 1
                · congr 1; exact Fin.ext (hcard_Sc y₁)
                · congr 1; exact Fin.ext (hcard_S y₂)
              · simp only [h1, h2, hmem1.not.mpr h1, hmem2.not.mpr h2, ↓reduceDIte] at hm ⊢
                convert hm using 1 <;> congr 1 <;> exact Fin.ext (hcard_Sc _)
        · push Not at hfg
          obtain ⟨S', hS'_card, hS'_mono⟩ := ih (a' + 1) b' (by omega) f (g ∘ Fin.succ) hf
            (fun i j hij ↦ hg (Fin.succ_le_succ_iff.mpr hij))
          let S : Finset (Fin (n + 1)) := S'.image Fin.succ
          have hS_card : S.card = a' + 1 := by
            rw [Finset.card_image_of_injective _ (Fin.succ_injective n), hS'_card]
          have hcard_S : ∀ r : Fin n,
              (S.filter (fun x : Fin (n + 1) ↦ x.val < r.succ.val)).card =
              (S'.filter (fun x : Fin n ↦ x.val < r.val)).card := fun r ↦ by
            have heq : S.filter (fun x : Fin (n + 1) ↦ x.val < r.succ.val) =
                (S'.filter (fun x : Fin n ↦ x.val < r.val)).image Fin.succ := by
              ext x; cases x using Fin.cases with
              | zero => simp [S]
              | succ y =>
                simp only [S, Finset.mem_filter, Finset.mem_image, Fin.succ_inj, exists_eq_right,
                  Fin.val_succ, Nat.add_lt_add_iff_right]
            rw [heq, Finset.card_image_of_injective _ (Fin.succ_injective n)]
          have hcard_Sc : ∀ r : Fin n,
              ((Finset.univ \ S).filter (fun x : Fin (n + 1) ↦ x.val < r.succ.val)).card =
              ((Finset.univ \ S').filter (fun x : Fin n ↦ x.val < r.val)).card + 1 := fun r ↦ by
            have heq : (Finset.univ \ S).filter (fun x : Fin (n + 1) ↦ x.val < r.succ.val) =
                insert 0 (((Finset.univ \ S').filter (fun x : Fin n ↦ x.val < r.val)).image
                  Fin.succ) := by
              ext x; cases x using Fin.cases with
              | zero => simp [S]
              | succ y =>
                simp only [S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
                  Finset.mem_insert, Finset.mem_image, Fin.succ_ne_zero, false_or, Fin.succ_inj,
                  exists_eq_right, Fin.val_succ, Nat.add_lt_add_iff_right]
            rw [heq, Finset.card_insert_of_notMem (by simp),
              Finset.card_image_of_injective _ (Fin.succ_injective n)]
          refine ⟨S, hS_card, fun r₁ r₂ hle ↦ ?_⟩
          cases r₁ using Fin.cases with
          | zero =>
            cases r₂ using Fin.cases with
            | zero => exact le_refl _
            | succ y₂ =>
              have h0_out : (0 : Fin (n + 1)) ∉ S := by simp [S]
              simp only [h0_out, ↓reduceDIte]
              have h0_zero : ∀ h, (⟨((Finset.univ \ S).filter
                  (fun x : Fin (n + 1) ↦ x.val < (0 : Fin (n + 1)).val)).card,
                  h⟩ : Fin (b' + 1)) = 0 := fun _ ↦ Fin.ext (by simp)
              rw [h0_zero]
              by_cases hy₂ : y₂.succ ∈ S
              · simp only [hy₂, ↓reduceDIte]
                exact le_trans hfg.le (hf (Fin.zero_le _))
              · simp only [hy₂, ↓reduceDIte]
                exact hg (Fin.zero_le _)
          | succ y₁ =>
            cases r₂ using Fin.cases with
            | zero => exact (not_lt_of_ge hle (Fin.succ_pos y₁)).elim
            | succ y₂ =>
              have hy_le : y₁ ≤ y₂ := Fin.succ_le_succ_iff.mp hle
              have hm := hS'_mono y₁ y₂ hy_le
              have hmem1 : y₁.succ ∈ S ↔ y₁ ∈ S' := by simp [S]
              have hmem2 : y₂.succ ∈ S ↔ y₂ ∈ S' := by simp [S]
              by_cases h1 : y₁ ∈ S' <;> by_cases h2 : y₂ ∈ S'
              · simp only [h1, h2, hmem1.mpr h1, hmem2.mpr h2, ↓reduceDIte] at hm ⊢
                convert hm using 1 <;> congr 1 <;> exact Fin.ext (hcard_S _)
              · simp only [h1, h2, hmem1.mpr h1, hmem2.not.mpr h2, ↓reduceDIte,
                  Function.comp_apply] at hm ⊢
                convert hm using 1
                · congr 1; exact Fin.ext (hcard_S y₁)
                · congr 1; exact Fin.ext (hcard_Sc y₂)
              · simp only [h1, h2, hmem1.not.mpr h1, hmem2.mpr h2, ↓reduceDIte,
                  Function.comp_apply] at hm ⊢
                convert hm using 1
                · congr 1; exact Fin.ext (hcard_Sc y₁)
                · congr 1; exact Fin.ext (hcard_S y₂)
              · simp only [h1, h2, hmem1.not.mpr h1, hmem2.not.mpr h2, ↓reduceDIte,
                  Function.comp_apply] at hm ⊢
                convert hm using 1 <;> congr 1 <;> exact Fin.ext (hcard_Sc _)

lemma staircase_cover (m : ℕ) :
    (⋃ σ ∈ staircaseTriangulation m, finsetCone σ) = nonnegOrthant (m + 1) := by
  ext y
  simp only [Set.mem_iUnion, exists_prop, staircaseTriangulation, Finset.mem_image,
    Finset.mem_univ, true_and, exists_exists_eq_and]
  constructor
  · rintro ⟨S, hy⟩
    rw [mem_finsetCone_iff] at hy
    obtain ⟨c, hc0, rfl⟩ := hy
    rw [mem_nonnegOrthant_iff]
    intro k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun v hv ↦ mul_nonneg (hc0 v hv) ?_
    rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
    exact mem_nonnegOrthant_iff.mp (pairVec_nonneg _ _) k
  · intro hy
    rw [mem_nonnegOrthant_iff] at hy
    let s : ℝ := (∑ i : Fin (m + 1), y i) / 2
    have hs0 : 0 ≤ s := by
      have : 0 ≤ ∑ i : Fin (m + 1), y i := Finset.sum_nonneg fun i _ ↦ hy i
      dsimp [s]; linarith
    let I : Finset (Fin m) := Finset.univ.filter (fun k : Fin m ↦ partialSum y (k.val + 1) ≤ s)
    let c : ℕ := I.card
    have hc_le : c ≤ m := by simpa [c] using I.card_le_univ
    have hI_eq : I = Finset.univ.filter (fun k : Fin m ↦ k.val < c) := by
      have hdown : ∀ k₁ k₂ : Fin m, k₁ ≤ k₂ → k₂ ∈ I → k₁ ∈ I :=
        fun k₁ k₂ hle hk₂ ↦ by
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hk₂ ⊢
          exact le_trans (partialSum_mono hy (Nat.succ_le_succ hle)) hk₂
      by_contra hne
      have hne_sub : ¬ (Finset.univ.filter (fun k : Fin m ↦ k.val < c) ⊆ I) := fun hsub ↦ by
        apply hne
        refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
        have hlt_card : (Finset.univ.filter (fun k : Fin m ↦ k.val < c)).card = c := by
          have hbij : (Finset.univ.filter (fun k : Fin m ↦ k.val < c)) =
              (Finset.range c).attach.image (fun x ↦ ⟨x.1, lt_of_lt_of_le
                (Finset.mem_range.mp x.2) hc_le⟩) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            exact ⟨fun hx ↦ ⟨x.val, hx, rfl⟩, fun ⟨a, ha, he⟩ ↦ he ▸ ha⟩
          rw [hbij,
            Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
        rw [hlt_card]
      rw [Finset.not_subset] at hne_sub
      obtain ⟨k₀, hk₀_lt, hk₀_nI⟩ := hne_sub
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₀_lt
      have hI_sub : I ⊆ Finset.univ.filter (fun k : Fin m ↦ k.val < k₀.val) := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra! hge
        exact hk₀_nI (hdown k₀ k hge hk)
      have hcard_le := Finset.card_le_card hI_sub
      have hlt_k0 : (Finset.univ.filter (fun k : Fin m ↦ k.val < k₀.val)).card = k₀.val := by
        have hbij : (Finset.univ.filter (fun k : Fin m ↦ k.val < k₀.val)) =
            (Finset.range k₀.val).attach.image (fun x ↦ ⟨x.1, lt_of_lt_of_le
              (Finset.mem_range.mp x.2) k₀.2.le⟩) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hx ↦ ⟨x.val, hx, rfl⟩, fun ⟨a, ha, he⟩ ↦ he ▸ ha⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      rw [hlt_k0] at hcard_le; change c ≤ k₀.val at hcard_le; omega
    let f : Fin c → ℝ := fun i ↦ partialSum y (i.val + 1)
    let g : Fin (m - c) → ℝ := fun j ↦ partialSum y (c + j.val + 1) - s
    have hf_mono : Monotone f := fun i₁ i₂ hle ↦ partialSum_mono hy (Nat.succ_le_succ hle)
    have hg_mono : Monotone g := fun j₁ j₂ hle ↦
      sub_le_sub_right (partialSum_mono hy (by omega)) s
    obtain ⟨S, hS_card, hS_mono⟩ :=
      exists_merge_sorted m c (m - c) (by omega) f g hf_mono hg_mono
    refine ⟨S, ?_⟩
    have hmid_bounds : ∀ r : Fin m, 0 ≤ stairU S y r.castSucc.succ ∧
        stairU S y r.castSucc.succ ≤ s := fun r ↦ by
      rw [stairU_mid]
      by_cases hr : r ∈ S
      · simp only [hr, ↓reduceIte]
        have hlt : (stairP S r.castSucc).val < c := by
          rw [← hS_card]
          exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ by
            have := hsub hr; simp at this⟩
        have hmem : (⟨(stairP S r.castSucc).val, lt_of_lt_of_le hlt hc_le⟩ : Fin m) ∈ I := by
          rw [hI_eq]; simp [hlt]
        exact ⟨le_trans (by rw [partialSum_zero]) (partialSum_mono hy (Nat.zero_le _)),
          (Finset.mem_filter.mp hmem).2⟩
      · simp only [hr, ↓reduceIte]
        have hge : c ≤ (stairQ S r.castSucc).val := by
          rw [← hS_card]; exact card_le_stairQ S r.castSucc
        have hlt_m : (stairQ S r.castSucc).val < m := by
          have h1 := stairQ_succ S r
          simp only [hr, ↓reduceIte] at h1
          have h2 := (stairQ S r.succ).2; omega
        have hnmem : (⟨(stairQ S r.castSucc).val, hlt_m⟩ : Fin m) ∉ I := by
          rw [hI_eq]; simp; omega
        have hgt : s < partialSum y ((stairQ S r.castSucc).val + 1) := by
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnmem
          exact hnmem
        have hle_tot : partialSum y ((stairQ S r.castSucc).val + 1) ≤ 2 * s := by
          have h1 := partialSum_mono hy (show (stairQ S r.castSucc).val + 1 ≤ m + 1 by omega)
          rw [partialSum_full] at h1; dsimp [s]; linarith
        dsimp [s] at hgt hle_tot ⊢
        exact ⟨by linarith, by linarith⟩
    have hu_mono : ∀ r : Fin (m + 1), stairU S y r.castSucc ≤ stairU S y r.succ := by
      intro r
      cases r using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero, stairU_zero]
        cases m with
        | zero =>
          have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
          rw [h1, stairU_last]; exact hs0
        | succ m' =>
          have h1 : (0 : Fin (m' + 2)).succ = (0 : Fin (m' + 1)).castSucc.succ := rfl
          rw [h1]; exact (hmid_bounds 0).1
      | succ r' =>
        cases m with
        | zero => exact Fin.elim0 r'
        | succ m' =>
          cases r' using Fin.lastCases with
          | last =>
            have h1 : (Fin.last m').succ.succ = Fin.last (m' + 2) := rfl
            have h2 : (Fin.last m').succ.castSucc = (Fin.last m').castSucc.succ := rfl
            rw [h1, h2, stairU_last]; exact (hmid_bounds (Fin.last m')).2
          | cast r'' =>
            have h1 : r''.castSucc.succ.castSucc = r''.castSucc.castSucc.succ := rfl
            have h2 : r''.castSucc.succ.succ = r''.succ.castSucc.succ := rfl
            rw [h1, h2, stairU_mid, stairU_mid]
            have hstep := hS_mono r''.castSucc r''.succ (Fin.castSucc_le_succ r'')
            by_cases h1' : r''.castSucc ∈ S <;> by_cases h2' : r''.succ ∈ S
            · simp only [h1', h2', ↓reduceDIte, ↓reduceIte, f, stairP] at hstep ⊢; exact hstep
            · simp only [h1', h2', ↓reduceDIte, ↓reduceIte, f, g, stairP, stairQ, s, hS_card]
                at hstep ⊢
              exact hstep
            · simp only [h1', h2', ↓reduceDIte, ↓reduceIte, f, g, stairP, stairQ, s, hS_card]
                at hstep ⊢
              exact hstep
            · simp only [h1', h2', ↓reduceDIte, ↓reduceIte, g, stairQ, s, hS_card] at hstep ⊢
              exact hstep
    rw [mem_finsetCone_iff]
    let e : Fin (m + 1) ≃ staircaseSimplex m S := Equiv.ofBijective
      (fun r ↦ ⟨stairVert S r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
      ⟨fun a b h ↦ stairVert_injective S (congrArg Subtype.val h),
        fun ⟨v, hv⟩ ↦ by
          rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
          exact ⟨r, rfl⟩⟩
    refine ⟨fun v ↦ if hv : v ∈ staircaseSimplex m S then
        stairU S y (e.symm ⟨v, hv⟩).succ - stairU S y (e.symm ⟨v, hv⟩).castSucc else 0,
      fun v hv ↦ by
        simp only [hv, ↓reduceDIte]; linarith [hu_mono (e.symm ⟨v, hv⟩)], ?_⟩
    refine (stair_reconstruct S y).symm.trans ?_
    rw [← Finset.sum_attach (staircaseSimplex m S)]
    refine Fintype.sum_equiv e _ _ fun r ↦ ?_
    simp only [Finset.coe_mem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]; rfl

/-! ### Hyperplane-arrangement regularity for staircase triangulation -/

/-- Linear functional `∑_{i ≤ k < j} y_k - (1/2) ∑_k y_k` defining a staircase hyperplane. -/
noncomputable def stairH {m : ℕ} (i j : Fin (m + 1)) :
    (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun y := partialSum y j.val - partialSum y i.val - (∑ k, y k) / 2
  map_add' x y := by
    simp only [partialSum, Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c x := by
    simp only [partialSum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring

private lemma stairH_pairVec {m : ℕ} {i j : Fin (m + 1)} (hij : i ≤ j) (a b : Fin (m + 1)) :
    stairH i j (fun k ↦ (pairVec a b k : ℝ)) =
      (if i ≤ a ∧ a < j then (1 : ℝ) else 0) + (if i ≤ b ∧ b < j then 1 else 0) - 1 := by
  have hpart : ∀ (x : Fin (m + 1)) (idx : ℕ),
      partialSum (fun k : Fin (m + 1) ↦
          (((Pi.single x (1 : ℤ) : Fin (m + 1) → ℤ) k : ℤ) : ℝ)) idx =
        if x.val < idx then 1 else 0 := fun x idx ↦ by
    simp only [partialSum]
    by_cases hx : x.val < idx
    · simp only [hx, ↓reduceIte]
      rw [Finset.sum_eq_single x]
      · simp
      · intro k _ hkx; simp [Pi.single_eq_of_ne hkx]
      · intro hn; exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)).elim
    · simp only [hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : k ≠ x := fun h ↦ hx (h ▸ (Finset.mem_filter.mp hk).2)
      simp [Pi.single_eq_of_ne hne]
  have hps : ∀ idx : ℕ, partialSum (fun k ↦ (pairVec a b k : ℝ)) idx =
      (if a.val < idx then (1 : ℝ) else 0) + (if b.val < idx then 1 else 0) := fun idx ↦ by
    have hadd : (fun k ↦ (pairVec a b k : ℝ)) =
        (fun k ↦ (((Pi.single a (1 : ℤ) : Fin (m + 1) → ℤ) k : ℤ) : ℝ)) +
        (fun k ↦ (((Pi.single b (1 : ℤ) : Fin (m + 1) → ℤ) k : ℤ) : ℝ)) := by
      ext k; simp [pairVec]
    simp only [partialSum, hadd, Pi.add_apply, Finset.sum_add_distrib]
    rw [← partialSum, ← partialSum, hpart a idx, hpart b idx]
  have hsum : ∑ k : Fin (m + 1), (pairVec a b k : ℝ) = 2 := by
    exact_mod_cast pairVec_sum a b
  simp only [stairH, LinearMap.coe_mk, AddHom.coe_mk, hps, hsum]
  have hdiff : ∀ x : Fin (m + 1),
      (if x.val < j.val then (1 : ℝ) else 0) - (if x.val < i.val then 1 else 0) =
        if i ≤ x ∧ x < j then 1 else 0 := fun x ↦ by
    by_cases hltj : x.val < j.val <;> by_cases hlti : x.val < i.val
    · have h1 : ¬ (i ≤ x ∧ x < j) := fun h ↦ not_lt_of_ge h.1 hlti
      simp [hltj, hlti, h1]
    · have h1 : i ≤ x ∧ x < j := ⟨not_lt.mp hlti, hltj⟩
      simp [hltj, hlti, h1]
    · exfalso; have : i.val ≤ j.val := hij; omega
    · have h1 : ¬ (i ≤ x ∧ x < j) := fun h ↦ hltj h.2
      simp [hltj, hlti, h1]
  have h1 := hdiff a; have h2 := hdiff b
  linarith

/-- The hyperplane-arrangement height function for the staircase triangulation. -/
noncomputable def stairOmega {m : ℕ} (v : Fin (m + 1) → ℤ) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2),
    |stairH p.1 p.2 (fun k ↦ (v k : ℝ))|

lemma stairOmega_nonneg {m : ℕ} (v : Fin (m + 1) → ℤ) : 0 ≤ stairOmega v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Sign `±1` of staircase hyperplane `stairH i j` on the simplex indexed by `S`. -/
noncomputable def stairEps {m : ℕ} (S : Finset (Fin m)) (i j : Fin (m + 1)) : ℝ :=
  if ∃ r : Fin (m + 1), i ≤ stairP S r ∧ stairQ S r < j then 1 else -1

/-- The supporting linear functional of the staircase simplex `S`. -/
noncomputable def stairLin {m : ℕ} (S : Finset (Fin m)) : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2),
    stairEps S p.1 p.2 • stairH p.1 p.2

lemma stairLin_bound {m : ℕ} (S : Finset (Fin m)) {y : Fin (m + 1) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ i, |y i| ≤ C) :
    stairLin S y ≤ 3 * C * ((m + 1 : ℕ) : ℝ) ^ 3 := by
  simp only [stairLin, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hps_bd : ∀ idx : ℕ, |partialSum y idx| ≤ C * ((m + 1 : ℕ) : ℝ) := fun idx ↦ by
    calc |partialSum y idx|
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.val < idx), |y i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.val < idx), C :=
          Finset.sum_le_sum fun i _ ↦ hy i
      _ ≤ ∑ _i : Fin (m + 1), C :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ hC
      _ = C * ((m + 1 : ℕ) : ℝ) := by simp [mul_comm]
  have hsum_bd : |∑ i : Fin (m + 1), y i| ≤ C * ((m + 1 : ℕ) : ℝ) := by
    rw [← partialSum_full]; exact hps_bd (m + 1)
  have hterm : ∀ p : Fin (m + 1) × Fin (m + 1),
      stairEps S p.1 p.2 * stairH p.1 p.2 y ≤ 3 * C * ((m + 1 : ℕ) : ℝ) := fun p ↦ by
    have h1 := hps_bd p.2.val
    have h2 := hps_bd p.1.val
    have hH_bd : |stairH p.1 p.2 y| ≤ 3 * C * ((m + 1 : ℕ) : ℝ) := by
      simp only [stairH, LinearMap.coe_mk, AddHom.coe_mk]
      rw [abs_le] at h1 h2 hsum_bd ⊢
      have hmn : (0 : ℝ) ≤ C * ((m + 1 : ℕ) : ℝ) := by positivity
      constructor <;> linarith
    by_cases h : ∃ r : Fin (m + 1), p.1 ≤ stairP S r ∧ stairQ S r < p.2
    · simp only [stairEps, h, ↓reduceIte, one_mul]
      exact (le_abs_self _).trans hH_bd
    · simp only [stairEps, h, ↓reduceIte, neg_one_mul]
      exact (neg_le_abs _).trans hH_bd
  calc ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2),
        stairEps S p.1 p.2 * stairH p.1 p.2 y
      ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2),
          (3 * C * ((m + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun p _ ↦ hterm p
    _ ≤ ∑ _p : Fin (m + 1) × Fin (m + 1), (3 * C * ((m + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
    _ = 3 * C * ((m + 1 : ℕ) : ℝ) ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        ring

lemma stairLin_eq_omega_of_mem {m : ℕ} (S : Finset (Fin m)) (r : Fin (m + 1)) :
    stairLin S (fun k ↦ (stairVert S r k : ℝ)) = stairOmega (stairVert S r) := by
  simp only [stairLin, stairOmega, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hval := stairH_pairVec hlt.le (stairP S r) (stairQ S r)
  change stairEps S p.1 p.2 *
      stairH p.1 p.2 (fun k ↦ (pairVec (stairP S r) (stairQ S r) k : ℝ)) =
    |stairH p.1 p.2 (fun k ↦ (pairVec (stairP S r) (stairQ S r) k : ℝ))|
  rw [hval]
  by_cases h1 : p.1 ≤ stairP S r ∧ stairP S r < p.2 <;>
    by_cases h2 : p.1 ≤ stairQ S r ∧ stairQ S r < p.2
  · have hwit : ∃ r' : Fin (m + 1), p.1 ≤ stairP S r' ∧ stairQ S r' < p.2 :=
      ⟨r, h1.1, h2.2⟩
    simp [stairEps, h1, h2, hwit]
  · simp [h1, h2]
  · simp [h1, h2]
  · have hno : ¬ ∃ r' : Fin (m + 1), p.1 ≤ stairP S r' ∧ stairQ S r' < p.2 := by
      rintro ⟨r', hr'1, hr'2⟩
      have hpr_lt : stairP S r < p.1 := by
        by_contra hge; push Not at hge
        have hge2 : p.2 ≤ stairP S r := by
          by_contra hlt2; push Not at hlt2; exact h1 ⟨hge, hlt2⟩
        have hc1 := stairP_le_card S r
        have hc2 := card_le_stairQ S r'
        have : (stairQ S r').val < (stairP S r).val := lt_of_lt_of_le hr'2 hge2
        omega
      have hqr_ge : p.2 ≤ stairQ S r := by
        by_contra hlt2; push Not at hlt2
        have hlt1 : stairQ S r < p.1 := by
          by_contra hge1; push Not at hge1; exact h2 ⟨hge1, hlt2⟩
        have hc1 := stairP_le_card S r'
        have hc2 := card_le_stairQ S r
        have : (stairQ S r).val < (stairP S r').val := lt_of_lt_of_le hlt1 hr'1
        omega
      have hlt_r : r < r' := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (stairP_mono S hge) (lt_of_lt_of_le hpr_lt hr'1)
      have hgt_r : r' < r := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (stairQ_mono S hge) (lt_of_lt_of_le hr'2 hqr_ge)
      exact not_lt_of_ge hlt_r.le hgt_r
    simp [stairEps, h1, h2, hno]

lemma stairLin_lt_omega_of_not_mem {m : ℕ} (S : Finset (Fin m)) {a b : Fin (m + 1)}
    (hab : a ≤ b) (hnot : pairVec a b ∉ staircaseSimplex m S) :
    stairLin S (fun k ↦ (pairVec a b k : ℝ)) < stairOmega (pairVec a b) := by
  simp only [stairLin, stairOmega, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  suffices hex : ∃ p : Fin (m + 1) × Fin (m + 1), p.1 < p.2 ∧
      stairEps S p.1 p.2 * stairH p.1 p.2 (fun k ↦ (pairVec a b k : ℝ)) <
        |stairH p.1 p.2 (fun k ↦ (pairVec a b k : ℝ))| by
    obtain ⟨p₀, hp₀_lt, hp₀_strict⟩ := hex
    refine Finset.sum_lt_sum (fun p _ ↦ ?_)
      ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀_lt⟩, hp₀_strict⟩
    by_cases h : ∃ r : Fin (m + 1), p.1 ≤ stairP S r ∧ stairQ S r < p.2
    · simp only [stairEps, h, ↓reduceIte, one_mul]; exact le_abs_self _
    · simp only [stairEps, h, ↓reduceIte, neg_one_mul]; exact neg_le_abs _
  by_cases hbc : b.val < S.card
  · have hc_lt : S.card < m + 1 := Nat.lt_succ_of_le (by simpa using S.card_le_univ)
    let j : Fin (m + 1) := ⟨S.card, hc_lt⟩
    have h0j : (0 : Fin (m + 1)) < j := Fin.lt_def.mpr (by change 0 < S.card; omega)
    refine ⟨(0, j), h0j, ?_⟩
    have hno : ¬ ∃ r : Fin (m + 1), stairQ S r < j := by
      rintro ⟨r, hr⟩
      have := card_le_stairQ S r; change (stairQ S r).val < S.card at hr; omega
    have h1 : a < j := Fin.lt_def.mpr (lt_of_le_of_lt hab hbc)
    have h2 : b < j := Fin.lt_def.mpr hbc
    rw [stairH_pairVec h0j.le]; simp [stairEps, hno, h1, h2]
  · push Not at hbc
    by_cases hca : S.card < a.val
    · have h0a : (0 : Fin (m + 1)) < a := Fin.lt_def.mpr (by change 0 < a.val; omega)
      refine ⟨(0, a), h0a, ?_⟩
      have hwit : ∃ r : Fin (m + 1), stairQ S r < a :=
        ⟨0, Fin.lt_def.mpr (by rw [stairQ_zero]; exact hca)⟩
      have h2 : ¬ b < a := not_lt_of_ge hab
      rw [stairH_pairVec h0a.le]; simp [stairEps, hwit, h2]
    · push Not at hca
      obtain ⟨lo, hi, hle, hiff, _, _, _, hhi_next⟩ := stairP_eq_interval S a hca
      have hnot_in_range : b < stairQ S lo ∨ stairQ S hi < b := by
        by_contra hbetween
        push Not at hbetween
        have hlo_sum := stairP_add_stairQ_sub S lo
        have hhi_sum := stairP_add_stairQ_sub S hi
        have hp_lo : stairP S lo = a := (hiff lo).mpr ⟨le_refl _, hle⟩
        have hp_hi : stairP S hi = a := (hiff hi).mpr ⟨hle, le_refl _⟩
        rw [hp_lo] at hlo_sum; rw [hp_hi] at hhi_sum
        let r_val : ℕ := a.val + b.val - S.card
        have hr_lt : r_val < m + 1 := by
          have : hi.val < m + 1 := hi.2
          have : b.val ≤ (stairQ S hi).val := hbetween.2
          omega
        let r : Fin (m + 1) := ⟨r_val, hr_lt⟩
        have hr_lo : lo ≤ r := by
          change lo.val ≤ r_val
          have : (stairQ S lo).val ≤ b.val := hbetween.1
          omega
        have hr_hi : r ≤ hi := by
          change r_val ≤ hi.val
          have : b.val ≤ (stairQ S hi).val := hbetween.2
          omega
        have hp_r : stairP S r = a := (hiff r).mpr ⟨hr_lo, hr_hi⟩
        have hq_r : stairQ S r = b := by
          have hs := stairP_add_stairQ_sub S r
          rw [hp_r] at hs
          have hr_val : r.val = a.val + b.val - S.card := rfl
          exact Fin.ext (by omega)
        apply hnot
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, by simp [stairVert, hp_r, hq_r]⟩
      rcases hnot_in_range with hblt | hbhit
      · have hj_lt : b.val + 1 < m + 1 := lt_of_le_of_lt (Nat.succ_le_of_lt hblt) (stairQ S lo).2
        let j : Fin (m + 1) := ⟨b.val + 1, hj_lt⟩
        have haj : a < j := Fin.mk_lt_mk.mpr (by have : a.val ≤ b.val := hab; omega)
        refine ⟨(a, j), haj, ?_⟩
        have hno : ¬ ∃ r : Fin (m + 1), a ≤ stairP S r ∧ stairQ S r < j := by
          rintro ⟨r, hr1, hr2⟩
          have hlo_le : lo ≤ r := by
            by_contra hlt_lo; push Not at hlt_lo
            have hle_a : stairP S r ≤ a :=
              (hiff lo).mpr ⟨le_refl _, hle⟩ ▸ stairP_mono S hlt_lo.le
            have heq_a : stairP S r = a := le_antisymm hle_a hr1
            exact not_lt_of_ge ((hiff r).mp heq_a).1 hlt_lo
          have hq_le : stairQ S lo ≤ stairQ S r := stairQ_mono S hlo_le
          have : (stairQ S r).val < b.val + 1 := hr2
          have : b.val < (stairQ S lo).val := hblt
          omega
        have h1 : a ≤ a ∧ a < j := ⟨le_refl _, haj⟩
        have h2 : a ≤ b ∧ b < j := ⟨hab, Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)⟩
        rw [stairH_pairVec haj.le]; simp [stairEps, hno, h1, h2]
      · have hhi_ne_last : hi ≠ Fin.last m := fun heq ↦ by
          have := stairQ_last S; rw [heq] at hbhit
          have : b.val < m + 1 := b.2; omega
        obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin m, r₀.castSucc = hi :=
          ⟨⟨hi.val, lt_of_le_of_ne (Nat.le_of_lt_succ hi.2)
            (fun h ↦ hhi_ne_last (Fin.ext h))⟩, rfl⟩
        obtain ⟨hr₀S, hr₀_p, hlt_c⟩ := hhi_next r₀ hr₀
        have hi_lt : a.val + 1 < m + 1 := by
          have : a.val < b.val := lt_of_le_of_lt (le_trans hca (card_le_stairQ S hi)) hbhit
          have : b.val < m + 1 := b.2; omega
        let i : Fin (m + 1) := ⟨a.val + 1, hi_lt⟩
        have hib : i < b := Fin.mk_lt_mk.mpr (by
          have : S.card ≤ (stairQ S hi).val := card_le_stairQ S hi
          have : (stairQ S hi).val < b.val := hbhit
          omega)
        refine ⟨(i, b), hib, ?_⟩
        have hwit : ∃ r : Fin (m + 1), i ≤ stairP S r ∧ stairQ S r < b := by
          refine ⟨r₀.succ, ?_, ?_⟩
          · have hp := stairP_succ S r₀
            simp only [hr₀S, ↓reduceIte, hr₀_p] at hp
            exact Fin.le_def.mpr (by dsimp [i]; omega)
          · have hq := stairQ_succ S r₀
            simp only [hr₀S, ↓reduceIte, add_zero, hr₀] at hq
            exact Fin.lt_def.mpr (by omega)
        have h1 : ¬ (i ≤ a ∧ a < b) := fun h ↦ by
          have : a.val + 1 ≤ a.val := h.1; omega
        rw [stairH_pairVec hib.le]; simp [stairEps, hwit, h1]

/-! ### Regular unimodular Hilbert triangulation for thin `{-1, 1}` matrices -/

/-- Every thin nonsingular `{-1, 1}` matrix `A : Matrix (Fin k) (Fin k) ℤ` (`k ≥ 2`) with
`A * M = 2 • 1` and `M * A = 2 • 1` generates a cone admitting a regular unimodular Hilbert
triangulation. -/
theorem hasRegularUnimodularHilbertTriangulation_of_thin_pmOne {k : ℕ} (hk : 2 ≤ k)
    {A M : Matrix (Fin k) (Fin k) ℤ} (hpm : A.IsPMOneMatrix)
    (hAM : A * M = (2 : ℤ) • 1) (hMA : M * A = (2 : ℤ) • 1) :
    HasRegularUnimodularHilbertTriangulation A.rowCone := by
  rcases k with _ | m
  · omega
  let AR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A.map (Int.cast : ℤ → ℝ)
  let MR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := M.map (Int.cast : ℤ → ℝ)
  have hAM_R : AR * MR = (2 : ℝ) • 1 := by
    ext i j
    have h := congrFun (congrFun hAM i) j
    simp only [AR, MR, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h ⊢
    exact_mod_cast h
  have hMA_R : MR * AR = (2 : ℝ) • 1 := by
    ext i j
    have h := congrFun (congrFun hMA i) j
    simp only [AR, MR, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h ⊢
    exact_mod_cast h
  let Φ : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun x ↦ ((1 / 2 : ℝ) • x) ᵥ* AR
      map_add' := fun x y ↦ by rw [smul_add, add_vecMul]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]; rw [smul_comm, smul_vecMul] }
  let Ψ : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun z ↦ z ᵥ* MR
      map_add' := fun x y ↦ add_vecMul _ _ _
      map_smul' := fun c x ↦ by simp only [RingHom.id_apply]; rw [smul_vecMul] }
  have hΨΦ : ∀ x, Ψ (Φ x) = x := fun x ↦ by
    simp only [Φ, Ψ, LinearMap.coe_mk, AddHom.coe_mk, vecMul_vecMul, hAM_R, vecMul_smul,
      vecMul_one, smul_smul]
    norm_num
  have hΦΨ : ∀ z, Φ (Ψ z) = z := fun z ↦ by
    simp only [Φ, Ψ, LinearMap.coe_mk, AddHom.coe_mk, smul_vecMul, vecMul_vecMul, hMA_R,
      vecMul_smul, vecMul_one, smul_smul]
    norm_num
  let ΦZ : (Fin (m + 1) → ℤ) → (Fin (m + 1) → ℤ) := fun y j ↦ (y ᵥ* A) j / 2
  have h2dvd : ∀ y ∈ checkerboardLattice (m + 1), ∀ j, (2 : ℤ) ∣ (y ᵥ* A) j := by
    intro y hy j
    have hdiff : (y ᵥ* A) j - ∑ i, y i = ∑ i, y i * (A i j - 1) := by
      simp only [vecMul, dotProduct, mul_sub, mul_one, Finset.sum_sub_distrib]
    have hd_rhs : (2 : ℤ) ∣ ∑ i, y i * (A i j - 1) := Finset.dvd_sum fun i _ ↦ by
      rcases hpm i j with h | h
      · rw [h, sub_self, mul_zero]; exact dvd_zero _
      · rw [h]; exact ⟨-y i, by ring⟩
    have hsum_eq : (y ᵥ* A) j = (∑ i, y i) + ∑ i, y i * (A i j - 1) := by linarith
    rw [hsum_eq]
    exact dvd_add (mem_checkerboardLattice_iff.mp hy) hd_rhs
  have hΦ_cast : ∀ y ∈ checkerboardLattice (m + 1),
      (fun j ↦ (ΦZ y j : ℝ)) = Φ (fun i ↦ (y i : ℝ)) := by
    intro y hy; ext j
    simp only [Φ, ΦZ, LinearMap.coe_mk, AddHom.coe_mk, smul_vecMul, Pi.smul_apply, smul_eq_mul,
      vecMul, dotProduct, AR, Matrix.map_apply]
    have hdiv : (2 : ℤ) * ((y ᵥ* A) j / 2) = (y ᵥ* A) j := Int.mul_ediv_cancel' (h2dvd y hy j)
    have hdivR : (2 : ℝ) * (((y ᵥ* A) j / 2 : ℤ) : ℝ) =
        ∑ i, (y i : ℝ) * (A i j : ℝ) := by
      have : ((2 : ℤ) * ((y ᵥ* A) j / 2) : ℤ) = ∑ i, y i * A i j := hdiv
      exact_mod_cast this
    change (((y ᵥ* A) j / 2 : ℤ) : ℝ) = (1 / 2 : ℝ) * ∑ i, (y i : ℝ) * (A i j : ℝ)
    linarith
  have hΦ_cone : Φ '' nonnegOrthant (m + 1) = A.rowCone := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_nonnegOrthant_iff] at hy
      rw [mem_rowCone_iff]
      refine ⟨(1 / 2 : ℝ) • y, fun i ↦ mul_nonneg (by norm_num) (hy i), ?_⟩
      ext j; simp [Φ, AR, vecMul, dotProduct, mul_assoc]
    · intro hx
      rw [mem_rowCone_iff] at hx
      obtain ⟨c, hc0, rfl⟩ := hx
      refine ⟨(2 : ℝ) • c,
        mem_nonnegOrthant_iff.mpr fun i ↦ mul_nonneg (by norm_num) (hc0 i), ?_⟩
      ext j
      simp only [Φ, AR, LinearMap.coe_mk, AddHom.coe_mk, vecMul, dotProduct, Matrix.map_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hΦ_lat : ΦZ '' (checkerboardLattice (m + 1) : Set (Fin (m + 1) → ℤ)) =
      saturatedSublattice A.rowCone := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_saturatedSublattice_iff]
      have hspan_top : Submodule.span ℝ A.rowCone = ⊤ := by
        rw [eq_top_iff]; intro v _
        have hv : v = Φ (Ψ v) := (hΦΨ v).symm
        let u := Ψ v
        have hdecomp : u = (fun i ↦ max (u i) 0) - (fun i ↦ max (-u i) 0) := by
          ext i; simp only [Pi.sub_apply]
          rcases le_total 0 (u i) with h | h
          · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
          · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
        rw [hv]; change Φ u ∈ Submodule.span ℝ A.rowCone
        rw [hdecomp, map_sub]
        have hpos : ∀ f : Fin (m + 1) → ℝ, (∀ i, 0 ≤ f i) →
            Φ f ∈ Submodule.span ℝ A.rowCone := fun f hf ↦
          Submodule.subset_span (hΦ_cone ▸ ⟨f, mem_nonnegOrthant_iff.mpr hf, rfl⟩)
        exact Submodule.sub_mem _ (hpos _ fun i ↦ le_max_right _ _)
          (hpos _ fun i ↦ le_max_right _ _)
      rw [hspan_top]; exact Submodule.mem_top
    · intro _
      let y : Fin (m + 1) → ℤ := z ᵥ* M
      have hyA : y ᵥ* A = (2 : ℤ) • z := by
        simp only [y, vecMul_vecMul, hMA, vecMul_smul, vecMul_one]
      have hy_mem : y ∈ checkerboardLattice (m + 1) := by
        rw [mem_checkerboardLattice_iff]
        have h0 : (y ᵥ* A) 0 = 2 * z 0 := by simpa using congrFun hyA 0
        have hdiff : (y ᵥ* A) 0 - ∑ i, y i = ∑ i, y i * (A i 0 - 1) := by
          simp only [vecMul, dotProduct, mul_sub, mul_one, Finset.sum_sub_distrib]
        have hd_rhs : (2 : ℤ) ∣ ∑ i, y i * (A i 0 - 1) := Finset.dvd_sum fun i _ ↦ by
          rcases hpm i 0 with h | h
          · rw [h, sub_self, mul_zero]; exact dvd_zero _
          · rw [h]; exact ⟨-y i, by ring⟩
        have hsum_eq : ∑ i, y i = (y ᵥ* A) 0 - ∑ i, y i * (A i 0 - 1) := by linarith
        rw [hsum_eq, h0]
        exact dvd_sub ⟨z 0, rfl⟩ hd_rhs
      refine ⟨y, hy_mem, ?_⟩
      ext j
      simp only [ΦZ, hyA, Pi.smul_apply, smul_eq_mul]
      exact Int.mul_ediv_cancel_left (z j) (by decide)
  refine hasRegularUnimodularHilbertTriangulation_of_sublattice_transfer
    Φ Ψ hΨΦ ΦZ hΦ_cast hΦ_cone hΦ_lat (staircaseTriangulation m) ?_ ?_ ?_ ?_
    (staircase_cover m) ?_
  · intro σ hσ v hv
    rcases Finset.mem_image.mp hσ with ⟨S, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
    exact pairVec_mem_checkerboard _ _
  · intro σ hσ v hv
    rcases Finset.mem_image.mp hσ with ⟨S, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
    exact pairVec_hilb _ _
  · intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨S, _, rfl⟩
    exact staircaseSimplex_li S
  · intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨S, _, rfl⟩
    exact staircaseSimplex_span_int S
  · refine ⟨stairOmega, fun σ hσ ↦ ?_⟩
    rcases Finset.mem_image.mp hσ with ⟨S, _, rfl⟩
    refine ⟨stairLin S, fun v hv ↦ ?_, fun τ hτ v hv hv_not ↦ ?_⟩
    · rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
      exact stairLin_eq_omega_of_mem S r
    · rcases Finset.mem_image.mp hτ with ⟨S', _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨r', _, rfl⟩
      exact stairLin_lt_omega_of_not_mem S (stairP_le_stairQ S' r') hv_not

end Matrix

