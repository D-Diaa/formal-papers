/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polymatroid.Compression
public import PaperLib.Combinatorics.Polymatroid.Duality
public import PaperLib.Combinatorics.Polymatroid.Geometry
public import PaperLib.Combinatorics.Polymatroid.MatroidMinor

/-!
# McDiarmid's Natural Matroid and `k`-Natural Matroid for Polymatroids

Fiber-lift infrastructure (`kLift`, `kFiber`, `kFiberPrefix`, `natLift`), McDiarmid's induced
matroid construction yielding the `k`-natural matroid `Polymatroid.kNaturalMatroid` and
variable-multiplicity natural matroid `Polymatroid.naturalMatroid`, Bonin–Long uniqueness and
injectivity, deletion, contraction, minor, direct-sum, and isomorphism compatibility,
simplification cardinality and `1`- and `2`-polymatroid bridges, and compatibility with
`k`-duality and `l`-compression.

## Main declarations

- `Polymatroid.kLift`, `Polymatroid.kFiber`, `Polymatroid.kFiberPrefix`, `Polymatroid.natLift`:
  constant- and variable-multiplicity fiber lifts.
- `Polymatroid.kNaturalMatroid`, `Polymatroid.naturalMatroid`: McDiarmid's `k`-natural and
  variable-multiplicity natural matroids, with rank, independence, and clone-fiber APIs.
- `Polymatroid.eq_kNaturalMatroid_of_isCloneSet_of_rk_eq`,
  `Polymatroid.IsKPolymatroid.eq_kNaturalMatroid_iff`,
  `Polymatroid.IsKPolymatroid.eq_of_kNaturalMatroid_eq`: Bonin–Long uniqueness and injectivity.
- `Polymatroid.delete_kNaturalMatroid`, `Polymatroid.contract_singleton_kNaturalMatroid`,
  `Polymatroid.IsKPolymatroid.contract_kNaturalMatroid`,
  `Polymatroid.IsKPolymatroid.isMinor_kNaturalMatroid`, `Polymatroid.disjointSum_kNaturalMatroid`,
  `Polymatroid.naturalMatroid_delete`, `Polymatroid.naturalMatroid_contract`,
  `Polymatroid.Iso.kNaturalMatroid`, `Polymatroid.Iso.naturalMatroid`,
  `Polymatroid.kNaturalMatroid_one_ofMatroid_isIso`, `Polymatroid.naturalMatroid_ofMatroid_isIso`:
  minor, direct-sum, isomorphism, and `1`-polymatroid bridges.
- `Polymatroid.IsKPolymatroid.kNaturalMatroid_simplify_isIso_naturalMatroid_simplify`,
  `Polymatroid.Simple.kNaturalMatroid_simplify_ncard`,
  `Polymatroid.restrict_kNaturalMatroid_simplify_isIso`: simplification bridges and cardinality.
- `Polymatroid.IsKPolymatroid.kDual_kNaturalMatroid`,
  `Polymatroid.IsKPolymatroid.lCompress_kNaturalMatroid`,
  `Polymatroid.IsKPolymatroid.kDual_lCompress`: `k`-duality and `l`-compression compatibility.
-/

open Set Function
open scoped Matroid

namespace Polymatroid

/-! ### 1. Fiber Lift Infrastructure -/

@[expose] public section

section FiberLifts
variable {α : Type*} {A B : Set α} {e f : α} {k m : ℕ}

/-- Constant-multiplicity `k`-fold lift `A ×ˢ Set.univ` of `A : Set α` into `α × Fin k`. -/
def kLift (k : ℕ) (A : Set α) : Set (α × Fin k) := A ×ˢ (univ : Set (Fin k))

/-- Unfolded definition of `Polymatroid.kLift`. -/
lemma kLift_def (k : ℕ) (A : Set α) : kLift k A = A ×ˢ (univ : Set (Fin k)) := rfl

@[simp] lemma mem_kLift_iff {p : α × Fin k} : p ∈ kLift k A ↔ p.1 ∈ A := by simp [kLift_def]

@[simp] lemma kLift_empty (k : ℕ) : kLift k (∅ : Set α) = ∅ := by ext; simp

@[simp] lemma kLift_union (k : ℕ) (A B : Set α) :
    kLift k (A ∪ B) = kLift k A ∪ kLift k B := by ext; simp

@[simp] lemma kLift_inter (k : ℕ) (A B : Set α) :
    kLift k (A ∩ B) = kLift k A ∩ kLift k B := by ext; simp

@[simp] lemma kLift_sdiff (k : ℕ) (A B : Set α) :
    kLift k (A \ B) = kLift k A \ kLift k B := by ext; simp

lemma kLift_mono (hAB : A ⊆ B) : kLift k A ⊆ kLift k B :=
  fun _ h ↦ mem_kLift_iff.mpr (hAB (mem_kLift_iff.mp h))

lemma kLift_disjoint (h : Disjoint A B) : Disjoint (kLift k A) (kLift k B) :=
  disjoint_left.mpr fun _ hA hB ↦ h.le_bot ⟨mem_kLift_iff.mp hA, mem_kLift_iff.mp hB⟩

lemma kLift_finite (hA : A.Finite) (k : ℕ) : (kLift k A).Finite := hA.prod finite_univ

/-- Cardinality of the `k`-fold lift: `(kLift k A).ncard = k * A.ncard`. -/
lemma kLift_ncard (k : ℕ) (A : Set α) : (kLift k A).ncard = k * A.ncard := by
  rw [kLift_def, ncard_prod, ncard_univ, Nat.card_fin, mul_comm]

/-- The `k`-element clone fiber over a single element `e : α`, equal to `kLift k {e}`. -/
def kFiber (k : ℕ) (e : α) : Set (α × Fin k) := kLift k {e}

/-- Unfolded definition of `Polymatroid.kFiber`. -/
lemma kFiber_def (k : ℕ) (e : α) : kFiber k e = kLift k {e} := rfl

lemma kLift_singleton (k : ℕ) (e : α) : kLift k {e} = kFiber k e := rfl

@[simp] lemma mem_kFiber_iff {p : α × Fin k} : p ∈ kFiber k e ↔ p.1 = e := by simp [kFiber_def]

lemma kFiber_finite (k : ℕ) (e : α) : (kFiber k e).Finite := kLift_finite (finite_singleton e) k

/-- Every `k`-fiber has cardinality `k`. -/
lemma kFiber_ncard (k : ℕ) (e : α) : (kFiber k e).ncard = k := by
  rw [kFiber_def, kLift_ncard, ncard_singleton, mul_one]

lemma kFiber_disjoint (h : e ≠ f) : Disjoint (kFiber k e) (kFiber k f) :=
  kLift_disjoint (disjoint_singleton.mpr h)

lemma kFiber_subset_kLift (he : e ∈ A) : kFiber k e ⊆ kLift k A :=
  kLift_mono (singleton_subset_iff.mpr he)

/-- Initial prefix of length `m` inside the `k`-fiber over `e : α`. -/
def kFiberPrefix (k : ℕ) (e : α) (m : ℕ) : Set (α × Fin k) := {p | p.1 = e ∧ p.2.1 < m}

/-- Unfolded definition of `Polymatroid.kFiberPrefix`. -/
lemma kFiberPrefix_def (k : ℕ) (e : α) (m : ℕ) :
    kFiberPrefix k e m = {p | p.1 = e ∧ p.2.1 < m} := rfl

@[simp] lemma mem_kFiberPrefix_iff {p : α × Fin k} :
    p ∈ kFiberPrefix k e m ↔ p.1 = e ∧ p.2.1 < m := Iff.rfl

lemma kFiberPrefix_subset_kFiber (k : ℕ) (e : α) (m : ℕ) : kFiberPrefix k e m ⊆ kFiber k e :=
  fun _ h ↦ mem_kFiber_iff.mpr h.1

lemma kFiberPrefix_finite (k : ℕ) (e : α) (m : ℕ) : (kFiberPrefix k e m).Finite :=
  (kFiber_finite k e).subset (kFiberPrefix_subset_kFiber k e m)

/-- For `m ≤ k`, the prefix `kFiberPrefix k e m` has cardinality `m`. -/
lemma kFiberPrefix_ncard (e : α) (hm : m ≤ k) : (kFiberPrefix k e m).ncard = m := by
  let f : Fin m → α × Fin k := fun i ↦ (e, ⟨i.1, lt_of_lt_of_le i.2 hm⟩)
  have hfinj : Injective f := fun _ _ h ↦ Fin.ext (congr_arg (fun p : α × Fin k ↦ p.2.1) h)
  have hrange : range f = kFiberPrefix k e m := by
    ext ⟨a, j⟩
    exact ⟨fun ⟨i, hi⟩ ↦ by cases hi; exact ⟨rfl, i.2⟩,
      fun ⟨h1, hj⟩ ↦ by cases h1; exact ⟨⟨j.1, hj⟩, rfl⟩⟩
  rw [← hrange, ← image_univ, ncard_image_of_injective _ hfinj, ncard_univ, Nat.card_fin]

/-- For `m ≤ k`, the complement of `kFiberPrefix k e m` in `kFiber k e` has cardinality `k - m`. -/
lemma kFiber_sdiff_kFiberPrefix_ncard (e : α) (hm : m ≤ k) :
    (kFiber k e \ kFiberPrefix k e m).ncard = k - m := by
  have h := ncard_sdiff_add_ncard_of_subset (kFiberPrefix_subset_kFiber k e m) (kFiber_finite k e)
  rw [kFiberPrefix_ncard e hm, kFiber_ncard] at h; omega

/-- Variable-multiplicity lift of `A : Set α` into `Σ e : α, Fin (P.rk {e})`. -/
def natLift (P : Polymatroid α) (A : Set α) : Set (Σ e : α, Fin (P.rk {e})) := {p | p.1 ∈ A}

/-- Unfolded definition of `Polymatroid.natLift`. -/
lemma natLift_def (P : Polymatroid α) (A : Set α) : natLift P A = {p | p.1 ∈ A} := rfl

@[simp] lemma mem_natLift_iff {P : Polymatroid α} {p : Σ e : α, Fin (P.rk {e})} :
    p ∈ natLift P A ↔ p.1 ∈ A := Iff.rfl

@[simp] lemma natLift_empty (P : Polymatroid α) : natLift P ∅ = ∅ := by ext; simp

@[simp] lemma natLift_union (P : Polymatroid α) (A B : Set α) :
    natLift P (A ∪ B) = natLift P A ∪ natLift P B := by ext; simp

@[simp] lemma natLift_inter (P : Polymatroid α) (A B : Set α) :
    natLift P (A ∩ B) = natLift P A ∩ natLift P B := by ext; simp

@[simp] lemma natLift_sdiff (P : Polymatroid α) (A B : Set α) :
    natLift P (A \ B) = natLift P A \ natLift P B := by ext; simp

lemma natLift_mono (P : Polymatroid α) (hAB : A ⊆ B) : natLift P A ⊆ natLift P B :=
  fun _ h ↦ hAB h

private lemma natLift_singleton_eq_range (P : Polymatroid α) (e : α) :
    natLift P {e} = range (fun i : Fin (P.rk {e}) ↦ (⟨e, i⟩ : Σ x : α, Fin (P.rk {x}))) := by
  ext ⟨a, j⟩; exact ⟨fun ha ↦ by obtain rfl := mem_singleton_iff.mp ha; exact ⟨j, rfl⟩,
    fun ⟨_, hi⟩ ↦ by cases hi; exact mem_singleton e⟩

lemma natLift_singleton_ncard (P : Polymatroid α) (e : α) :
    (natLift P {e}).ncard = P.rk {e} := by
  rw [natLift_singleton_eq_range, ← image_univ,
    ncard_image_of_injective _ (fun _ _ h ↦ by cases h; rfl), ncard_univ, Nat.card_fin]

lemma natLift_singleton_finite (P : Polymatroid α) (e : α) : (natLift P {e}).Finite := by
  rw [natLift_singleton_eq_range]; exact finite_range _

lemma natLift_finite (P : Polymatroid α) (hA : A.Finite) : (natLift P A).Finite := by
  rw [show natLift P A = ⋃ e ∈ A, natLift P {e} by ext ⟨a, _⟩; simp]
  exact hA.biUnion fun e _ ↦ natLift_singleton_finite P e

/-- The lifted ground set `natLift P P.E` is finite. -/
lemma natLift_ground_finite (P : Polymatroid α) : (natLift P P.E).Finite :=
  natLift_finite P P.finite_ground

/-- Cardinality of `natLift P A` for finite `A`: `(natLift P A).ncard = ∑ e ∈ hA.toFinset,
P.rk {e}`. -/
lemma natLift_ncard (P : Polymatroid α) (hA : A.Finite) :
    (natLift P A).ncard = ∑ e ∈ hA.toFinset, P.rk {e} := by
  classical
  induction A, hA using Set.Finite.induction_on with
  | empty => simp
  | @insert a s has hs ih =>
    have hdisj : Disjoint (natLift P {a}) (natLift P s) :=
      disjoint_left.mpr fun p hpa hps ↦ has (mem_singleton_iff.mp hpa ▸ hps)
    rw [show (hs.insert a).toFinset = insert a hs.toFinset by ext; simp,
      Finset.sum_insert (by simpa using has), ← singleton_union, natLift_union,
      ncard_union_eq hdisj (natLift_singleton_finite P a) (natLift_finite P hs),
      natLift_singleton_ncard, ih]

end FiberLifts

end

/-! ### 2. McDiarmid's Induced Matroid Construction -/

public section

section McDiarmid
variable {α β : Type*}

private noncomputable def liftRank (P : Polymatroid α) (π : β → α) (X : Set β) : ℕ :=
  sInf {n | ∃ A ⊆ P.E, n = P.rk A + (X \ π ⁻¹' A).ncard}

private lemma liftRank_nonempty (P : Polymatroid α) (π : β → α) (X : Set β) :
    {n | ∃ A ⊆ P.E, n = P.rk A + (X \ π ⁻¹' A).ncard}.Nonempty :=
  ⟨X.ncard, ∅, empty_subset _, by simp⟩

private lemma liftRank_le (P : Polymatroid α) (π : β → α) (X : Set β) {A : Set α} (hA : A ⊆ P.E) :
    liftRank P π X ≤ P.rk A + (X \ π ⁻¹' A).ncard := Nat.sInf_le ⟨A, hA, rfl⟩

private lemma exists_subset_liftRank_eq (P : Polymatroid α) (π : β → α) (X : Set β) :
    ∃ A ⊆ P.E, liftRank P π X = P.rk A + (X \ π ⁻¹' A).ncard :=
  Nat.sInf_mem (liftRank_nonempty P π X)

private lemma isMatroidRankOn_liftRank (P : Polymatroid α) (π : β → α) {E' : Set β}
    (hE' : E'.Finite) : Matroid.IsMatroidRankOn E' (liftRank P π) := by
  refine ⟨Nat.eq_zero_of_le_zero <| by simpa using liftRank_le P π ∅ (empty_subset P.E),
    fun X hXE x _ ↦ ⟨?_, ?_⟩, fun X hXE Y hYE ↦ ?_⟩
  · obtain ⟨A, hAE, hEq⟩ := exists_subset_liftRank_eq P π (insert x X)
    rw [hEq]
    exact (liftRank_le P π X hAE).trans <| Nat.add_le_add_left
      (ncard_le_ncard (sdiff_subset_sdiff_left (subset_insert x X))
        ((hE'.subset hXE).insert x).sdiff) (P.rk A)
  · obtain ⟨A, hAE, hEq⟩ := exists_subset_liftRank_eq P π X
    rw [hEq, add_assoc]
    refine (liftRank_le P π (insert x X) hAE).trans (Nat.add_le_add_left ?_ (P.rk A))
    have hsub : insert x X \ π ⁻¹' A ⊆ insert x (X \ π ⁻¹' A) :=
      fun _ ⟨hp, hnp⟩ ↦ hp.elim Or.inl fun hpX ↦ Or.inr ⟨hpX, hnp⟩
    exact (ncard_le_ncard hsub ((hE'.subset hXE).sdiff.insert x)).trans (ncard_insert_le _ _)
  · obtain ⟨A, hAE, hAeq⟩ := exists_subset_liftRank_eq P π X
    obtain ⟨B, hBE, hBeq⟩ := exists_subset_liftRank_eq P π Y
    have h1 := liftRank_le P π (X ∩ Y) (inter_subset_left.trans hAE : A ∩ B ⊆ P.E)
    have h2 := liftRank_le P π (X ∪ Y) (union_subset hAE hBE)
    have hsub := P.rk_submod A B
    let S₁ := (X ∩ Y) \ π ⁻¹' (A ∩ B); let S₂ := (X ∪ Y) \ π ⁻¹' (A ∪ B)
    let U := X \ π ⁻¹' A; let V := Y \ π ⁻¹' B
    have hUfin : U.Finite := (hE'.subset hXE).sdiff
    have hVfin : V.Finite := (hE'.subset hYE).sdiff
    have hcap : S₁ ∩ S₂ ⊆ U ∩ V := fun p ⟨⟨⟨hpX, hpY⟩, _⟩, ⟨_, hnp⟩⟩ ↦
      ⟨⟨hpX, fun h ↦ hnp (Or.inl h)⟩, ⟨hpY, fun h ↦ hnp (Or.inr h)⟩⟩
    have hcup : S₁ ∪ S₂ ⊆ U ∪ V := fun p hp ↦ by
      rcases hp with ⟨⟨hpX, hpY⟩, hnp⟩ | ⟨hpXY, hnp⟩
      · exact (em (π p ∈ A)).elim (fun hA ↦ Or.inr ⟨hpY, fun hB ↦ hnp ⟨hA, hB⟩⟩)
          fun hA ↦ Or.inl ⟨hpX, hA⟩
      · exact hpXY.elim (fun hpX ↦ Or.inl ⟨hpX, fun hA ↦ hnp (Or.inl hA)⟩)
          fun hpY ↦ Or.inr ⟨hpY, fun hB ↦ hnp (Or.inr hB)⟩
    have hcardS := ncard_union_add_ncard_inter S₁ S₂ ((hE'.subset hXE).inter_of_left Y).sdiff
      ((hE'.subset hXE).union (hE'.subset hYE)).sdiff
    have hcardUV := ncard_union_add_ncard_inter U V hUfin hVfin
    have hle1 := ncard_le_ncard hcup (hUfin.union hVfin)
    have hle2 := ncard_le_ncard hcap (hUfin.inter_of_left V)
    dsimp only [S₁, S₂, U, V] at hcardS hcardUV hle1 hle2; omega

private noncomputable def liftMatroid (P : Polymatroid α) (π : β → α) {E' : Set β}
    (hE' : E'.Finite) : Matroid β :=
  Matroid.ofSubmodularRank hE' (liftRank P π) (isMatroidRankOn_liftRank P π hE')

private lemma liftMatroid_indep_iff (P : Polymatroid α) (π : β → α) {E' : Set β}
    (hE' : E'.Finite) {I : Set β} :
    (liftMatroid P π hE').Indep I ↔ I ⊆ E' ∧ ∀ A ⊆ P.E, (I ∩ π ⁻¹' A).ncard ≤ P.rk A := by
  rw [liftMatroid, Matroid.ofSubmodularRank_indep_iff]
  refine and_congr_right fun hIE ↦ ?_
  have hIfin : I.Finite := hE'.subset hIE
  refine ⟨fun hEq A hAE ↦ ?_, fun hall ↦ le_antisymm
      (by simpa using liftRank_le P π I (empty_subset P.E))
      (le_csInf (liftRank_nonempty P π I) ?_)⟩
  · have hle := liftRank_le P π I hAE
    have hsplit := ncard_inter_add_ncard_sdiff_eq_ncard I (π ⁻¹' A) hIfin
    omega
  · rintro _ ⟨A, hAE, rfl⟩
    have hsplit := ncard_inter_add_ncard_sdiff_eq_ncard I (π ⁻¹' A) hIfin
    have := hall A hAE; omega

private lemma ncard_biUnion_preimage_eq (π : β → α) {E' : Set β} (hE' : E'.Finite) :
    ∀ D : Set α, (hD : D.Finite) →
      ∑ e ∈ hD.toFinset, (E' ∩ π ⁻¹' {e}).ncard = (E' ∩ π ⁻¹' D).ncard := by
  classical
  intro D hD
  induction D, hD using Set.Finite.induction_on with
  | empty => simp
  | @insert a s has hs ih =>
    have hto : (hs.insert a).toFinset = insert a hs.toFinset := by ext x; simp
    have hdisj : Disjoint (E' ∩ π ⁻¹' {a}) (E' ∩ π ⁻¹' s) :=
      disjoint_left.mpr fun p hpa hps ↦ has (mem_singleton_iff.mp hpa.2 ▸ hps.2)
    have hunion : E' ∩ π ⁻¹' insert a s = (E' ∩ π ⁻¹' {a}) ∪ (E' ∩ π ⁻¹' s) := by
      ext p; simp only [mem_inter_iff, mem_preimage, mem_insert_iff, mem_union, mem_singleton_iff]
      tauto
    rw [hto, Finset.sum_insert (by simpa using has), hunion,
      ncard_union_eq hdisj (hE'.inter_of_left _) (hE'.inter_of_left _), ih]

private lemma liftMatroid_rk_preimage (P : Polymatroid α) (π : β → α) {E' : Set β}
    (hE' : E'.Finite) {A : Set α} (hAE : A ⊆ P.E)
    (hfib : ∀ e ∈ A, P.rk {e} ≤ (E' ∩ π ⁻¹' {e}).ncard) :
    (liftMatroid P π hE').rk (E' ∩ π ⁻¹' A) = P.rk A := by
  classical
  rw [liftMatroid, Matroid.ofSubmodularRank_rk_eq inter_subset_left]
  refine le_antisymm ?_ (le_csInf (liftRank_nonempty P π (E' ∩ π ⁻¹' A)) ?_)
  · have h := liftRank_le P π (E' ∩ π ⁻¹' A) hAE
    have hemp : (E' ∩ π ⁻¹' A) \ π ⁻¹' A = ∅ := by ext p; simp
    rwa [hemp, ncard_empty, add_zero] at h
  · rintro _ ⟨B, _, rfl⟩
    have hDfin : (A \ B).Finite := P.finite_ground.subset (sdiff_subset.trans hAE)
    have hsum : P.rk (A \ B) ≤ ∑ e ∈ hDfin.toFinset, P.rk {e} := P.rk_le_sum_singleton hDfin
    have hcard : ∑ e ∈ hDfin.toFinset, (E' ∩ π ⁻¹' {e}).ncard =
        ((E' ∩ π ⁻¹' A) \ π ⁻¹' B).ncard := by
      rw [ncard_biUnion_preimage_eq π hE' (A \ B) hDfin]
      congr 1; ext p; simp only [mem_inter_iff, mem_preimage, mem_sdiff]; tauto
    have hsum_le : ∑ e ∈ hDfin.toFinset, P.rk {e} ≤ ∑ e ∈ hDfin.toFinset, (E' ∩ π ⁻¹' {e}).ncard :=
      Finset.sum_le_sum fun e he ↦ hfib e ((hDfin.mem_toFinset.mp he).1)
    have hsub : A ⊆ B ∪ (A \ B) := fun x hx ↦ (em (x ∈ B)).elim Or.inl fun h ↦ Or.inr ⟨hx, h⟩
    have hrk : P.rk A ≤ P.rk B + P.rk (A \ B) :=
      (P.rk_mono hsub).trans (P.rk_union_le_add B (A \ B))
    omega

private lemma liftMatroid_contract_indep_iff (P : Polymatroid α) (π : β → α) {E' : Set β}
    (hE' : E'.Finite) (hE'P : ∀ p ∈ E', π p ∈ P.E) {C : Set α}
    (hfib : ∀ e ∈ C ∩ P.E, P.rk {e} ≤ (E' ∩ π ⁻¹' {e}).ncard)
    {J : Set β} (hJE : J ⊆ E' \ π ⁻¹' C) :
    ((liftMatroid P π hE') ／ (π ⁻¹' C)).Indep J ↔
      ∀ B ⊆ P.E \ C, (J ∩ π ⁻¹' B).ncard ≤ (P.contract C).rk B := by
  classical
  have : (liftMatroid P π hE').Finite := Matroid.instFiniteOfSubmodularRank _ _ _
  have hJfin : J.Finite := hE'.subset (hJE.trans sdiff_subset)
  have hJC : Disjoint J (π ⁻¹' C) := disjoint_sdiff_left.mono_left hJE
  have hCint : π ⁻¹' C ∩ (liftMatroid P π hE').E = E' ∩ π ⁻¹' (C ∩ P.E) := by
    ext p; simp only [liftMatroid, Matroid.ofSubmodularRank_ground, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨hC, hE⟩ ↦ ⟨hE, hC, hE'P p hE⟩, fun ⟨hE, hC, _⟩ ↦ ⟨hC, hE⟩⟩
  have hrkC : (liftMatroid P π hE').rk (π ⁻¹' C) = P.rk C := by
    rw [← Matroid.rk_inter_ground, hCint, ← P.rk_inter_ground C]
    exact liftMatroid_rk_preimage P π hE' inter_subset_right hfib
  have hJind : ((liftMatroid P π hE') ／ (π ⁻¹' C)).Indep J ↔
      (liftMatroid P π hE').rk (J ∪ π ⁻¹' C) = J.ncard + P.rk C := by
    have hsub : J ⊆ ((liftMatroid P π hE') ／ (π ⁻¹' C)).E := hJE
    rw [← Matroid.nullity_eq_zero_iff_indep hsub hJfin, Matroid.nullity_def,
      inter_eq_self_of_subset_left hsub]
    have hadd := (liftMatroid P π hE').contract_rk_add_rk_eq (π ⁻¹' C) J
    have hleJ := Matroid.rk_le_ncard (M := (liftMatroid P π hE') ／ (π ⁻¹' C)) hJfin
    rw [hrkC] at hadd; omega
  have hUI : (J ∪ π ⁻¹' C) ∩ E' = J ∪ (E' ∩ π ⁻¹' (C ∩ P.E)) := by
    ext p; simp only [mem_inter_iff, mem_union, mem_preimage]
    exact ⟨fun ⟨hp, hE⟩ ↦ hp.elim Or.inl fun hC ↦ Or.inr ⟨hE, hC, hE'P p hE⟩,
      fun hp ↦ hp.elim (fun hJ ↦ ⟨Or.inl hJ, (hJE hJ).1⟩) fun ⟨hE, hC, _⟩ ↦ ⟨Or.inr hC, hE⟩⟩
  rw [hJind]
  refine ⟨fun hEq B hBE ↦ ?_, fun hall ↦ le_antisymm ?_ ?_⟩
  · have hA : B ∪ (C ∩ P.E) ⊆ P.E := union_subset (hBE.trans sdiff_subset) inter_subset_right
    have hle' : (liftMatroid P π hE').rk (J ∪ π ⁻¹' C) ≤
        P.rk (B ∪ (C ∩ P.E)) + (((J ∪ π ⁻¹' C) ∩ E') \ π ⁻¹' (B ∪ (C ∩ P.E))).ncard := by
      rw [liftMatroid, Matroid.ofSubmodularRank_rk_eq']
      exact liftRank_le P π ((J ∪ π ⁻¹' C) ∩ E') hA
    rw [hEq, hUI] at hle'
    have hSdiff : (J ∪ (E' ∩ π ⁻¹' (C ∩ P.E))) \ π ⁻¹' (B ∪ (C ∩ P.E)) = J \ π ⁻¹' B := by
      ext p; simp only [mem_sdiff, mem_union, mem_inter_iff, mem_preimage]
      refine ⟨fun ⟨hp, hnp⟩ ↦ ⟨hp.resolve_right fun h ↦ hnp (Or.inr h.2), fun hB ↦ hnp (Or.inl hB)⟩,
        fun ⟨hJ, hnB⟩ ↦ ⟨Or.inl hJ, fun h ↦ h.elim hnB fun hC ↦ (hJE hJ).2 hC.1⟩⟩
    have hrkBC : P.rk (B ∪ (C ∩ P.E)) = (P.contract C).rk B + P.rk C := by
      rw [← P.rk_inter_ground (B ∪ (C ∩ P.E)),
        show (B ∪ (C ∩ P.E)) ∩ P.E = (B ∪ C) ∩ P.E by
          ext x; simp only [mem_inter_iff, mem_union]
          exact ⟨fun ⟨h, hE⟩ ↦ ⟨h.imp_right And.left, hE⟩,
            fun ⟨h, hE⟩ ↦ ⟨h.imp_right (fun hC ↦ ⟨hC, hE⟩), hE⟩⟩,
        P.rk_inter_ground, P.contract_rk_add_rk]
    have hsplit := ncard_inter_add_ncard_sdiff_eq_ncard J (π ⁻¹' B) hJfin
    rw [hSdiff, hrkBC] at hle'; omega
  · have hle' := (liftMatroid P π hE').rk_submod J (π ⁻¹' C)
    have hJcard : (liftMatroid P π hE').rk J ≤ J.ncard := Matroid.rk_le_ncard hJfin
    rw [hJC.inter_eq, Matroid.rk_empty, zero_add, hrkC] at hle'; omega
  · obtain ⟨A, hAE, hAeq⟩ := exists_subset_liftRank_eq P π ((J ∪ π ⁻¹' C) ∩ E')
    rw [liftMatroid, Matroid.ofSubmodularRank_rk_eq', hAeq, hUI]
    let B : Set α := A \ C
    have hBE : B ⊆ P.E \ C := sdiff_subset_sdiff_left hAE
    have hB := hall B hBE
    have hJB : J ∩ π ⁻¹' B = J ∩ π ⁻¹' A := by
      ext p; simp only [B, mem_inter_iff, mem_preimage, mem_sdiff]
      exact ⟨fun ⟨hJ, hA, _⟩ ↦ ⟨hJ, hA⟩, fun ⟨hJ, hA⟩ ↦ ⟨hJ, hA, (hJE hJ).2⟩⟩
    have hSdiff : (J ∪ (E' ∩ π ⁻¹' (C ∩ P.E))) \ π ⁻¹' A =
        (J \ π ⁻¹' A) ∪ (E' ∩ π ⁻¹' ((C ∩ P.E) \ A)) := by
      ext p; simp only [mem_sdiff, mem_union, mem_inter_iff, mem_preimage]; tauto
    have hDisjS : Disjoint (J \ π ⁻¹' A) (E' ∩ π ⁻¹' ((C ∩ P.E) \ A)) :=
      hJC.mono sdiff_subset
        (inter_subset_right.trans (preimage_mono (sdiff_subset.trans inter_subset_left)))
    have hDfin : ((C ∩ P.E) \ A).Finite :=
      P.finite_ground.subset (sdiff_subset.trans inter_subset_right)
    have hCardS : ((J ∪ (E' ∩ π ⁻¹' (C ∩ P.E))) \ π ⁻¹' A).ncard =
        (J \ π ⁻¹' A).ncard + (E' ∩ π ⁻¹' ((C ∩ P.E) \ A)).ncard := by
      rw [hSdiff, ncard_union_eq hDisjS hJfin.sdiff (hE'.inter_of_left _)]
    have hsum : P.rk ((C ∩ P.E) \ A) ≤ (E' ∩ π ⁻¹' ((C ∩ P.E) \ A)).ncard := by
      rw [← ncard_biUnion_preimage_eq π hE' ((C ∩ P.E) \ A) hDfin]
      exact (P.rk_le_sum_singleton hDfin).trans <|
        Finset.sum_le_sum fun e he ↦ hfib e (hDfin.mem_toFinset.mp he).1
    have hsplit := ncard_inter_add_ncard_sdiff_eq_ncard J (π ⁻¹' A) hJfin
    have hAC : B ∪ C = A ∪ C := by ext x; simp only [B, mem_union, mem_sdiff]; tauto
    have hBC : (P.contract C).rk B + P.rk C = P.rk (A ∪ C) := by
      rw [P.contract_rk_add_rk, hAC]
    have hACle : P.rk (A ∪ C) ≤ P.rk A + P.rk ((C ∩ P.E) \ A) := by
      rw [← P.rk_inter_ground (A ∪ C)]
      have hsub : (A ∪ C) ∩ P.E ⊆ A ∪ ((C ∩ P.E) \ A) := fun x ⟨hx, hxE⟩ ↦
        hx.elim Or.inl fun hxC ↦ (em (x ∈ A)).elim Or.inl fun hnx ↦ Or.inr ⟨⟨hxC, hxE⟩, hnx⟩
      exact (P.rk_mono hsub).trans (P.rk_union_le_add _ _)
    rw [hJB] at hB; rw [hCardS]; omega

private lemma ncard_image_inter_preimage {γ δ ε₁ ε₂ : Type*} {E₁ : Set γ} {E₂ : Set δ}
    (f : E₁ ≃ E₂) (π₁ : γ → ε₁) (π₂ : δ → ε₂) (I : Set E₁) (A : Set ε₁) (B : Set ε₂)
    (hmem : ∀ x : E₁, π₂ (f x).1 ∈ B ↔ π₁ x.1 ∈ A) :
    (((↑) '' (f '' I) : Set δ) ∩ π₂ ⁻¹' B).ncard = (((↑) '' I : Set γ) ∩ π₁ ⁻¹' A).ncard := by
  let g' : E₁ → δ := fun x ↦ (f x).1
  have hginj : Injective g' := Subtype.val_injective.comp f.injective
  have h1 : g' '' (I ∩ {x | π₁ x.1 ∈ A}) = ((↑) '' (f '' I) : Set δ) ∩ π₂ ⁻¹' B := by
    ext p; constructor
    · rintro ⟨x, ⟨hxI, hxA⟩, rfl⟩; exact ⟨⟨f x, ⟨x, hxI, rfl⟩, rfl⟩, (hmem x).mpr hxA⟩
    · rintro ⟨⟨_, ⟨x, hxI, rfl⟩, rfl⟩, hpB⟩; exact ⟨x, ⟨hxI, (hmem x).mp hpB⟩, rfl⟩
  have h2 : ((↑) : E₁ → γ) '' (I ∩ {x | π₁ x.1 ∈ A}) = ((↑) '' I : Set γ) ∩ π₁ ⁻¹' A := by
    ext p; constructor
    · rintro ⟨x, ⟨hxI, hxA⟩, rfl⟩; exact ⟨⟨x, hxI, rfl⟩, hxA⟩
    · rintro ⟨⟨x, hxI, rfl⟩, hpA⟩; exact ⟨x, ⟨hxI, hpA⟩, rfl⟩
  rw [← h1, ← h2, ncard_image_of_injective _ hginj,
    ncard_image_of_injective _ Subtype.val_injective]

/-- McDiarmid's `k`-natural matroid `P.kNaturalMatroid k` on `α × Fin k`, with ground set
`kLift k P.E` and rank `r(X) = min {P.rk A + ((X ∩ kLift k P.E) \ kLift k A).ncard | A ⊆ P.E}`.
Defined unconditionally for every polymatroid `P` and every `k : ℕ`. -/
noncomputable def kNaturalMatroid (P : Polymatroid α) (k : ℕ) : Matroid (α × Fin k) :=
  liftMatroid P Prod.fst (kLift_finite P.finite_ground k)

/-- Ground set of `P.kNaturalMatroid k`. -/
@[simp] lemma kNaturalMatroid_ground (P : Polymatroid α) (k : ℕ) :
    (P.kNaturalMatroid k).E = kLift k P.E := by
  rw [kNaturalMatroid, liftMatroid, Matroid.ofSubmodularRank_ground]

private lemma mem_kNaturalMatroid_ground {P : Polymatroid α} {k : ℕ} {p : α × Fin k} :
    p ∈ (P.kNaturalMatroid k).E ↔ p.1 ∈ P.E := by rw [kNaturalMatroid_ground, mem_kLift_iff]

/-- The `k`-natural matroid of any polymatroid is finite. -/
instance instFiniteKNaturalMatroid (P : Polymatroid α) (k : ℕ) : (P.kNaturalMatroid k).Finite :=
  ⟨by rw [kNaturalMatroid_ground]; exact kLift_finite P.finite_ground k⟩

/-- Cardinality of the ground set of `P.kNaturalMatroid k`. -/
lemma kNaturalMatroid_ground_ncard (P : Polymatroid α) (k : ℕ) :
    (P.kNaturalMatroid k).E.ncard = k * P.E.ncard := by rw [kNaturalMatroid_ground, kLift_ncard]

private lemma preimage_fst_eq_kLift (k : ℕ) (A : Set α) :
    (Prod.fst : α × Fin k → α) ⁻¹' A = kLift k A := by ext p; simp

private lemma kLift_inter_preimage_singleton {P : Polymatroid α} {k : ℕ} {e : α} (he : e ∈ P.E) :
    kLift k P.E ∩ Prod.fst ⁻¹' {e} = kFiber k e := by
  ext p; simp only [mem_inter_iff, mem_kLift_iff, mem_preimage, mem_singleton_iff, mem_kFiber_iff]
  exact ⟨And.right, fun h ↦ ⟨h ▸ he, h⟩⟩

/-- Upper bound for subset rank in `P.kNaturalMatroid k`. -/
lemma kNaturalMatroid_rk_le (P : Polymatroid α) (k : ℕ) (X : Set (α × Fin k)) {A : Set α}
    (hA : A ⊆ P.E) :
    (P.kNaturalMatroid k).rk X ≤ P.rk A + ((X ∩ kLift k P.E) \ kLift k A).ncard := by
  rw [kNaturalMatroid, liftMatroid, Matroid.ofSubmodularRank_rk_eq']
  simpa only [preimage_fst_eq_kLift] using liftRank_le P Prod.fst (X ∩ kLift k P.E) hA

/-- Existence of an attaining minimizer `A ⊆ P.E` for subset rank in `P.kNaturalMatroid k`. -/
lemma exists_subset_kNaturalMatroid_rk_eq (P : Polymatroid α) (k : ℕ) (X : Set (α × Fin k)) :
    ∃ A ⊆ P.E, (P.kNaturalMatroid k).rk X = P.rk A + ((X ∩ kLift k P.E) \ kLift k A).ncard := by
  rw [kNaturalMatroid, liftMatroid, Matroid.ofSubmodularRank_rk_eq']
  simpa only [preimage_fst_eq_kLift] using exists_subset_liftRank_eq P Prod.fst (X ∩ kLift k P.E)

/-- Independence characterization of `P.kNaturalMatroid k`: `I` is independent iff `I ⊆ kLift k P.E`
and `(I ∩ kLift k A).ncard ≤ P.rk A` for every `A ⊆ P.E`. -/
theorem kNaturalMatroid_indep_iff (P : Polymatroid α) (k : ℕ) {I : Set (α × Fin k)} :
    (P.kNaturalMatroid k).Indep I ↔
      I ⊆ kLift k P.E ∧ ∀ A ⊆ P.E, (I ∩ kLift k A).ncard ≤ P.rk A := by
  rw [kNaturalMatroid]
  simpa only [preimage_fst_eq_kLift] using
    liftMatroid_indep_iff P Prod.fst (kLift_finite P.finite_ground k) (I := I)

/-- Sharp single-fiber rank identity: whenever `e ∈ P.E` and `P.rk {e} ≤ k`, the fiber
`kFiber k e` has rank `P.rk {e}` in `P.kNaturalMatroid k`. -/
lemma kNaturalMatroid_rk_kFiber_of_le (P : Polymatroid α) {k : ℕ} {e : α} (he : e ∈ P.E)
    (hle : P.rk {e} ≤ k) : (P.kNaturalMatroid k).rk (kFiber k e) = P.rk {e} := by
  rw [kNaturalMatroid, ← kLift_inter_preimage_singleton he]
  exact liftMatroid_rk_preimage P Prod.fst (kLift_finite P.finite_ground k)
    (singleton_subset_iff.mpr he) fun x hx ↦ by
      obtain rfl := mem_singleton_iff.mp hx
      rwa [kLift_inter_preimage_singleton he, kFiber_ncard]

/-- In a `k`-polymatroid `P`, every lifted subset `kLift k A` (`A ⊆ P.E`) has rank `P.rk A` in
`P.kNaturalMatroid k`. -/
theorem IsKPolymatroid.kNaturalMatroid_rk_kLift {P : Polymatroid α} {k : ℕ}
    (hP : P.IsKPolymatroid k) {A : Set α} (hA : A ⊆ P.E) :
    (P.kNaturalMatroid k).rk (kLift k A) = P.rk A := by
  have hEq : kLift k P.E ∩ Prod.fst ⁻¹' A = kLift k A := by
    ext p; simp only [mem_inter_iff, mem_kLift_iff, mem_preimage]
    exact ⟨And.right, fun h ↦ ⟨hA h, h⟩⟩
  rw [kNaturalMatroid, ← hEq]
  exact liftMatroid_rk_preimage P Prod.fst (kLift_finite P.finite_ground k) hA fun e he ↦ by
    rw [kLift_inter_preimage_singleton (hA he), kFiber_ncard]; exact hP e (hA he)

/-- In a `k`-polymatroid `P`, the rank of `P.kNaturalMatroid k` equals `P.r`. -/
theorem IsKPolymatroid.kNaturalMatroid_r {P : Polymatroid α} {k : ℕ} (hP : P.IsKPolymatroid k) :
    (P.kNaturalMatroid k).rank = P.r := by
  rw [← Matroid.rk_ground, kNaturalMatroid_ground,
    hP.kNaturalMatroid_rk_kLift Subset.rfl, rk_ground]

/-- For every `e ∈ P.E`, the fiber `kFiber k e` is a clone set of `P.kNaturalMatroid k`. -/
theorem kNaturalMatroid_isCloneSet (P : Polymatroid α) (k : ℕ) {e : α} (he : e ∈ P.E) :
    (P.kNaturalMatroid k).IsCloneSet (kFiber k e) := by
  classical
  refine ⟨kNaturalMatroid_ground P k ▸ kFiber_subset_kLift he, fun x y hx hy ↦ ?_⟩
  rw [Matroid.isClone_def]
  have hfst : ∀ p : α × Fin k, (Equiv.swap x y p).1 = p.1 := fun p ↦ by
    rw [Equiv.swap_apply_def]; split_ifs with h1 h2
    · rw [h1, mem_kFiber_iff.mp hy, mem_kFiber_iff.mp hx]
    · rw [h2, mem_kFiber_iff.mp hx, mem_kFiber_iff.mp hy]
    · rfl
  have hpre : ∀ A : Set α, Equiv.swap x y '' kLift k A = kLift k A := fun A ↦ by
    ext p; exact ⟨fun ⟨q, hq, h⟩ ↦ h ▸ mem_kLift_iff.mpr ((hfst q).symm ▸ mem_kLift_iff.mp hq),
      fun hp ↦ ⟨Equiv.swap x y p, mem_kLift_iff.mpr ((hfst p).symm ▸ mem_kLift_iff.mp hp),
        Equiv.swap_apply_self x y p⟩⟩
  refine ⟨kNaturalMatroid_ground P k ▸ kFiber_subset_kLift he hx,
    kNaturalMatroid_ground P k ▸ kFiber_subset_kLift he hy,
    Matroid.ext_indep (by rw [Matroid.mapEquiv_ground_eq, kNaturalMatroid_ground, hpre])
      fun I hIE ↦ ?_⟩
  rw [Matroid.mapEquiv_ground_eq, kNaturalMatroid_ground, hpre] at hIE
  rw [Matroid.mapEquiv_indep_iff, Equiv.symm_swap, kNaturalMatroid_indep_iff,
    kNaturalMatroid_indep_iff, and_iff_right (hpre P.E ▸ image_mono hIE), and_iff_right hIE]
  refine forall₂_congr fun A _ ↦ ?_
  conv_lhs =>
    rw [← hpre A, ← Set.image_inter (Equiv.swap x y).injective,
      ncard_image_of_injective _ (Equiv.swap x y).injective]

/-- McDiarmid's variable-multiplicity natural matroid `P.naturalMatroid` on
`Σ e : α, Fin (P.rk {e})`, with ground set `natLift P P.E`. -/
noncomputable def naturalMatroid (P : Polymatroid α) : Matroid (Σ e : α, Fin (P.rk {e})) :=
  liftMatroid P Sigma.fst (natLift_ground_finite P)

/-- Ground set of `P.naturalMatroid`. -/
@[simp] lemma naturalMatroid_ground (P : Polymatroid α) : P.naturalMatroid.E = natLift P P.E := by
  rw [naturalMatroid, liftMatroid, Matroid.ofSubmodularRank_ground]

private lemma mem_naturalMatroid_ground {P : Polymatroid α} {p : Σ e : α, Fin (P.rk {e})} :
    p ∈ P.naturalMatroid.E ↔ p.1 ∈ P.E := by rw [naturalMatroid_ground, mem_natLift_iff]

/-- The variable-multiplicity natural matroid of any polymatroid is finite. -/
instance instFiniteNaturalMatroid (P : Polymatroid α) : P.naturalMatroid.Finite :=
  ⟨by rw [naturalMatroid_ground]; exact natLift_ground_finite P⟩

private lemma preimage_sigmaFst_eq_natLift (P : Polymatroid α) (A : Set α) :
    (Sigma.fst : (Σ e : α, Fin (P.rk {e})) → α) ⁻¹' A = natLift P A := rfl

private lemma natLift_inter_preimage_singleton {P : Polymatroid α} {e : α} (he : e ∈ P.E) :
    natLift P P.E ∩ Sigma.fst ⁻¹' {e} = natLift P {e} := by
  ext p; simp only [mem_inter_iff, mem_natLift_iff, mem_preimage, mem_singleton_iff]
  exact ⟨And.right, fun h ↦ ⟨h ▸ he, h⟩⟩

/-- Upper bound for subset rank in `P.naturalMatroid`. -/
lemma naturalMatroid_rk_le (P : Polymatroid α) (X : Set (Σ e : α, Fin (P.rk {e}))) {A : Set α}
    (hA : A ⊆ P.E) :
    P.naturalMatroid.rk X ≤ P.rk A + ((X ∩ natLift P P.E) \ natLift P A).ncard := by
  rw [naturalMatroid, liftMatroid, Matroid.ofSubmodularRank_rk_eq',
    ← preimage_sigmaFst_eq_natLift]
  exact liftRank_le P Sigma.fst (X ∩ natLift P P.E) hA

/-- Existence of an attaining minimizer `A ⊆ P.E` for subset rank in `P.naturalMatroid`. -/
lemma exists_subset_naturalMatroid_rk_eq (P : Polymatroid α) (X : Set (Σ e : α, Fin (P.rk {e}))) :
    ∃ A ⊆ P.E, P.naturalMatroid.rk X = P.rk A + ((X ∩ natLift P P.E) \ natLift P A).ncard := by
  rw [naturalMatroid, liftMatroid, Matroid.ofSubmodularRank_rk_eq']
  exact exists_subset_liftRank_eq P Sigma.fst (X ∩ natLift P P.E)

/-- Independence characterization of `P.naturalMatroid`. -/
theorem naturalMatroid_indep_iff (P : Polymatroid α) {I : Set (Σ e : α, Fin (P.rk {e}))} :
    P.naturalMatroid.Indep I ↔
      I ⊆ natLift P P.E ∧ ∀ A ⊆ P.E, (I ∩ natLift P A).ncard ≤ P.rk A := by
  rw [naturalMatroid]; exact liftMatroid_indep_iff P Sigma.fst (natLift_ground_finite P)

/-- For every subset `A ⊆ P.E`, the lifted set `natLift P A` has rank `P.rk A` in
`P.naturalMatroid`. -/
theorem naturalMatroid_rk_natLift (P : Polymatroid α) {A : Set α} (hA : A ⊆ P.E) :
    P.naturalMatroid.rk (natLift P A) = P.rk A := by
  have hEq : natLift P P.E ∩ Sigma.fst ⁻¹' A = natLift P A := by
    ext p; simp only [mem_inter_iff, mem_natLift_iff, mem_preimage]
    exact ⟨And.right, fun h ↦ ⟨hA h, h⟩⟩
  rw [naturalMatroid, ← hEq]
  exact liftMatroid_rk_preimage P Sigma.fst (natLift_ground_finite P) hA fun e he ↦ by
    rw [natLift_inter_preimage_singleton (hA he), natLift_singleton_ncard]

/-- The ambient rank of `P.naturalMatroid` equals `P.r`. -/
@[simp] theorem naturalMatroid_r (P : Polymatroid α) : P.naturalMatroid.rank = P.r := by
  rw [← Matroid.rk_ground, naturalMatroid_ground, naturalMatroid_rk_natLift P Subset.rfl, rk_ground]

end McDiarmid

/-! ### 3. Bonin–Long Uniqueness, Minors, and Direct Sums -/

section UniquenessAndMinors
variable {α : Type*} {P Q : Polymatroid α} {k : ℕ}

/-- If a matroid `M` on `α × Fin k` satisfies `M.rk (kLift k A) = P.rk A` for all `A ⊆ P.E`, then
`P` is automatically a `k`-polymatroid. -/
theorem isKPolymatroid_of_rk_kLift_eq {M : Matroid (α × Fin k)}
    (hrk : ∀ ⦃A : Set α⦄, A ⊆ P.E → M.rk (kLift k A) = P.rk A) : P.IsKPolymatroid k := by
  intro e he
  rw [← hrk (singleton_subset_iff.mpr he), kLift_singleton]
  exact (Matroid.rk_le_ncard (kFiber_finite k e)).trans_eq (kFiber_ncard k e)

/-- **Bonin–Long Uniqueness** (sharp form): if `M` has ground set `kLift k P.E`, every fiber
`kFiber k e` (`e ∈ P.E`) is a clone set of `M`, and `M.rk (kLift k A) = P.rk A` for all `A ⊆ P.E`,
then `P` is a `k`-polymatroid and `M = P.kNaturalMatroid k`. -/
theorem eq_kNaturalMatroid_of_isCloneSet_of_rk_eq {M : Matroid (α × Fin k)}
    (hME : M.E = kLift k P.E) (hClone : ∀ e ∈ P.E, M.IsCloneSet (kFiber k e))
    (hrk : ∀ ⦃A : Set α⦄, A ⊆ P.E → M.rk (kLift k A) = P.rk A) :
    P.IsKPolymatroid k ∧ M = P.kNaturalMatroid k := by
  classical
  have hPk : P.IsKPolymatroid k := isKPolymatroid_of_rk_kLift_eq hrk
  have : M.Finite := ⟨hME ▸ kLift_finite P.finite_ground k⟩
  refine ⟨hPk, Matroid.ext_indep (hME.trans (kNaturalMatroid_ground P k).symm) fun I hIE ↦ ?_⟩
  rw [hME] at hIE
  rw [kNaturalMatroid_indep_iff, and_iff_right hIE]
  refine ⟨fun hI A hAE ↦ ?_, fun hall ↦ by_contra fun hnot ↦ ?_⟩
  · rw [← hrk hAE, ← (hI.inter_right (kLift k A)).rk_eq_ncard]
    exact M.rk_mono inter_subset_right
  · obtain ⟨C, hCI, hC⟩ :=
      ((Matroid.not_indep_iff (hME.symm ▸ hIE)).mp hnot).exists_isCircuit_subset
    let A : Set α := Prod.fst '' C
    have hAE : A ⊆ P.E := by rintro _ ⟨x, hxC, rfl⟩; exact mem_kLift_iff.mp (hIE (hCI hxC))
    have hCsub : C ⊆ I ∩ kLift k A := fun x hxC ↦ ⟨hCI hxC, mem_kLift_iff.mpr ⟨x, hxC, rfl⟩⟩
    have hLiftCl : kLift k A ⊆ M.closure C := by
      intro z hz
      obtain ⟨x, hxC, hxz⟩ := mem_kLift_iff.mp hz
      by_cases hzC : z ∈ C
      · exact M.subset_closure C hC.subset_ground hzC
      · have hclx : x ∈ M.closure (C \ {x}) := hC.mem_closure_sdiff_singleton_of_mem hxC
        have hxE : x ∈ M.E := hC.subset_ground hxC
        have hzE : z ∈ M.E := hME.symm ▸
          kFiber_subset_kLift (hAE ⟨x, hxC, rfl⟩) (mem_kFiber_iff.mpr hxz.symm)
        have hcl_rk : M.rk (insert x (C \ {x})) = M.rk (C \ {x}) :=
          (Matroid.mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) hxE).mp hclx
        have hclxz : M.IsClone x z :=
          (hClone x.1 (hAE ⟨x, hxC, rfl⟩)).2 (mem_kFiber_iff.mpr rfl) (mem_kFiber_iff.mpr hxz.symm)
        have hswap_fix : Equiv.swap x z '' (C \ {x}) = C \ {x} := by
          ext p; constructor
          · rintro ⟨q, ⟨hqC, hqx⟩, rfl⟩
            have hqz : q ≠ z := fun h ↦ hzC (h ▸ hqC)
            rw [Equiv.swap_apply_of_ne_of_ne hqx hqz]; exact ⟨hqC, hqx⟩
          · intro ⟨hpC, hpx⟩
            have hpz : p ≠ z := fun h ↦ hzC (h ▸ hpC)
            exact ⟨p, ⟨hpC, hpx⟩, Equiv.swap_apply_of_ne_of_ne hpx hpz⟩
        have hswap_ins : Equiv.swap x z '' insert x (C \ {x}) = insert z (C \ {x}) := by
          rw [image_insert_eq, Equiv.swap_apply_left, hswap_fix]
        have hrkz : M.rk (insert z (C \ {x})) = M.rk (C \ {x}) := by
          rw [← hswap_ins, hclxz.rk_swap, hcl_rk]
        exact M.closure_mono sdiff_subset
          ((Matroid.mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) hzE).mpr hrkz)
    obtain ⟨x₀, hx₀⟩ := hC.nonempty
    have hCfin : C.Finite := (kLift_finite P.finite_ground k).subset (hCI.trans hIE)
    have hrkC : M.rk C = (C \ {x₀}).ncard := (hC.sdiff_singleton_isBasis hx₀).rk_eq_ncard
    have hcardC : (C \ {x₀}).ncard + 1 = C.ncard := by
      rw [← ncard_insert_of_notMem (notMem_sdiff_of_mem (mem_singleton x₀)) hCfin.sdiff,
        insert_sdiff_singleton, insert_eq_of_mem hx₀]
    have h1 : P.rk A ≤ M.rk C := by
      rw [← hrk hAE, ← M.rk_closure_eq C]; exact M.rk_mono hLiftCl
    have h2 : C.ncard ≤ P.rk A :=
      (ncard_le_ncard hCsub ((kLift_finite P.finite_ground k).subset
        (inter_subset_left.trans hIE))).trans (hall A hAE)
    omega

/-- **Bonin–Long Characterization** for `k`-polymatroids: a matroid `M` equals `P.kNaturalMatroid k`
iff `M.E = kLift k P.E`, every fiber `kFiber k e` (`e ∈ P.E`) is a clone set of `M`, and
`M.rk (kLift k A) = P.rk A` for all `A ⊆ P.E`. -/
theorem IsKPolymatroid.eq_kNaturalMatroid_iff (hP : P.IsKPolymatroid k)
    {M : Matroid (α × Fin k)} :
    M = P.kNaturalMatroid k ↔
      M.E = kLift k P.E ∧
        (∀ e ∈ P.E, M.IsCloneSet (kFiber k e)) ∧
        ∀ ⦃A : Set α⦄, A ⊆ P.E → M.rk (kLift k A) = P.rk A :=
  ⟨fun h ↦ h ▸ ⟨kNaturalMatroid_ground P k, fun _ he ↦ P.kNaturalMatroid_isCloneSet k he,
      fun _ hA ↦ hP.kNaturalMatroid_rk_kLift hA⟩,
    fun ⟨hE, hCl, hrk⟩ ↦ (eq_kNaturalMatroid_of_isCloneSet_of_rk_eq hE hCl hrk).2⟩

/-- Injectivity of `kNaturalMatroid` on `k`-polymatroids with equal ground sets. -/
theorem IsKPolymatroid.eq_of_kNaturalMatroid_eq_of_ground_eq (hP : P.IsKPolymatroid k)
    (hQ : Q.IsKPolymatroid k) (hE : P.E = Q.E) (hM : P.kNaturalMatroid k = Q.kNaturalMatroid k) :
    P = Q :=
  Polymatroid.ext hE fun A hA ↦ by
    rw [← hP.kNaturalMatroid_rk_kLift hA, hM, hQ.kNaturalMatroid_rk_kLift (hE ▸ hA)]

/-- Injectivity of `kNaturalMatroid` on `k`-polymatroids for `1 ≤ k`. -/
theorem IsKPolymatroid.eq_of_kNaturalMatroid_eq (hP : P.IsKPolymatroid k)
    (hQ : Q.IsKPolymatroid k) (hk : 1 ≤ k) (hM : P.kNaturalMatroid k = Q.kNaturalMatroid k) :
    P = Q := by
  have hE : P.E = Q.E := Set.ext fun e ↦ by
    have hG := congr_arg Matroid.E hM
    rw [kNaturalMatroid_ground, kNaturalMatroid_ground] at hG
    have hmem := Set.ext_iff.mp hG (e, ⟨0, hk⟩)
    simpa only [mem_kLift_iff] using hmem
  exact hP.eq_of_kNaturalMatroid_eq_of_ground_eq hQ hE hM

/-- Deletion compatibility of `kNaturalMatroid` (holds for every polymatroid `P`). -/
theorem delete_kNaturalMatroid (P : Polymatroid α) (k : ℕ) (D : Set α) :
    (P.delete D).kNaturalMatroid k = (P.kNaturalMatroid k) ＼ (kLift k D) := by
  have hE : ((P.delete D).kNaturalMatroid k).E = ((P.kNaturalMatroid k) ＼ (kLift k D)).E := by
    rw [kNaturalMatroid_ground, delete_ground, Matroid.delete_ground, kNaturalMatroid_ground,
      kLift_sdiff]
  refine Matroid.ext_indep hE fun I hIE ↦ ?_
  rw [kNaturalMatroid_ground, delete_ground] at hIE
  have hIP : I ⊆ kLift k P.E := hIE.trans (kLift_mono sdiff_subset)
  have hDisj : Disjoint I (kLift k D) :=
    disjoint_left.mpr fun p hpI hpD ↦ (mem_kLift_iff.mp (hIE hpI)).2 (mem_kLift_iff.mp hpD)
  rw [kNaturalMatroid_indep_iff, Matroid.delete_indep_iff, kNaturalMatroid_indep_iff,
    delete_ground, and_iff_right hIE, and_iff_left hDisj, and_iff_right hIP]
  refine ⟨fun h B hBE ↦ ?_, fun h A hAE ↦ ?_⟩
  · have hEq : I ∩ kLift k B = I ∩ kLift k (B \ D) := by
      ext p; simp only [mem_inter_iff, mem_kLift_iff, mem_sdiff]
      exact ⟨fun ⟨hpI, hpB⟩ ↦ ⟨hpI, hpB, (mem_kLift_iff.mp (hIE hpI)).2⟩,
        fun ⟨hpI, hpB, _⟩ ↦ ⟨hpI, hpB⟩⟩
    rw [hEq]
    exact (h (B \ D) (sdiff_subset_sdiff_left hBE)).trans <| by
      rw [delete_rk_of_subset P (sdiff_subset_sdiff_left hBE)]; exact P.rk_mono sdiff_subset
  · rw [delete_rk_of_subset P hAE]; exact h A (hAE.trans sdiff_subset)

/-- Single-element deletion compatibility of `kNaturalMatroid`. -/
lemma delete_singleton_kNaturalMatroid (P : Polymatroid α) (k : ℕ) (e : α) :
    (P.delete {e}).kNaturalMatroid k = (P.kNaturalMatroid k) ＼ (kFiber k e) := by
  rw [delete_kNaturalMatroid, kLift_singleton]

/-- General contraction compatibility of `kNaturalMatroid` whenever every element of `C ∩ P.E` has
rank at most `k`. -/
theorem contract_kNaturalMatroid_of_forall_rk_le (P : Polymatroid α) {k : ℕ} {C : Set α}
    (hle : ∀ e ∈ C ∩ P.E, P.rk {e} ≤ k) :
    (P.contract C).kNaturalMatroid k = (P.kNaturalMatroid k) ／ (kLift k C) := by
  have hE : ((P.contract C).kNaturalMatroid k).E = ((P.kNaturalMatroid k) ／ (kLift k C)).E := by
    rw [kNaturalMatroid_ground, contract_ground, Matroid.contract_ground, kNaturalMatroid_ground,
      kLift_sdiff]
  refine Matroid.ext_indep hE fun I hIE ↦ ?_
  rw [kNaturalMatroid_ground, contract_ground] at hIE
  have hIE' : I ⊆ kLift k P.E \ Prod.fst ⁻¹' C := by
    rwa [preimage_fst_eq_kLift, ← kLift_sdiff]
  have hfib : ∀ e ∈ C ∩ P.E, P.rk {e} ≤ (kLift k P.E ∩ Prod.fst ⁻¹' {e}).ncard := fun e he ↦ by
    rw [kLift_inter_preimage_singleton he.2, kFiber_ncard]; exact hle e he
  have hcon := liftMatroid_contract_indep_iff P Prod.fst (kLift_finite P.finite_ground k)
    (fun _ hp ↦ mem_kLift_iff.mp hp) hfib hIE'
  rw [kNaturalMatroid_indep_iff, contract_ground, and_iff_right hIE, kNaturalMatroid]
  simpa only [preimage_fst_eq_kLift] using hcon.symm

/-- Sharp single-element contraction compatibility of `kNaturalMatroid`: whenever `P.rk {e} ≤ k`,
`(P.contract {e}).kNaturalMatroid k = (P.kNaturalMatroid k) ／ (kFiber k e)`. -/
theorem contract_singleton_kNaturalMatroid (P : Polymatroid α) {k : ℕ} {e : α}
    (hle : P.rk {e} ≤ k) :
    (P.contract {e}).kNaturalMatroid k = (P.kNaturalMatroid k) ／ (kFiber k e) := by
  rw [← kLift_singleton]
  exact contract_kNaturalMatroid_of_forall_rk_le P fun x hx ↦ by
    obtain rfl : x = e := mem_singleton_iff.mp hx.1; exact hle

/-- Subset contraction compatibility of `kNaturalMatroid` for `k`-polymatroids. -/
theorem IsKPolymatroid.contract_kNaturalMatroid (hP : P.IsKPolymatroid k) (C : Set α) :
    (P.contract C).kNaturalMatroid k = (P.kNaturalMatroid k) ／ (kLift k C) :=
  contract_kNaturalMatroid_of_forall_rk_le P fun e he ↦ hP e he.2

/-- Single-element contraction compatibility of `kNaturalMatroid` for `k`-polymatroids. -/
lemma IsKPolymatroid.contract_singleton_kNaturalMatroid (hP : P.IsKPolymatroid k) (e : α) :
    (P.contract {e}).kNaturalMatroid k = (P.kNaturalMatroid k) ／ (kFiber k e) :=
  Polymatroid.contract_singleton_kNaturalMatroid P ((isKPolymatroid_iff k P).mp hP e)

/-- Taking the `k`-natural matroid of a `k`-polymatroid preserves the minor relation. -/
theorem IsKPolymatroid.isMinor_kNaturalMatroid (hP : P.IsKPolymatroid k) (hQP : Q.IsMinor P) :
    Q.kNaturalMatroid k ≤m P.kNaturalMatroid k := by
  obtain ⟨C, D, _, _, _, rfl⟩ := hQP
  rw [(hP.delete D).contract_kNaturalMatroid C, delete_kNaturalMatroid,
    Matroid.delete_contract_comm']
  exact Matroid.contract_delete_isMinor _ _ _

/-- `kNaturalMatroid` distributes over internal disjoint direct sums. -/
theorem disjointSum_kNaturalMatroid (P₁ P₂ : Polymatroid α) (h : Disjoint P₁.E P₂.E) (k : ℕ) :
    (P₁.disjointSum P₂ h).kNaturalMatroid k =
      (P₁.kNaturalMatroid k).disjointSum (P₂.kNaturalMatroid k)
        (by rw [kNaturalMatroid_ground, kNaturalMatroid_ground]; exact kLift_disjoint h) := by
  have hE : ((P₁.disjointSum P₂ h).kNaturalMatroid k).E =
      ((P₁.kNaturalMatroid k).disjointSum (P₂.kNaturalMatroid k)
        (by rw [kNaturalMatroid_ground, kNaturalMatroid_ground]; exact kLift_disjoint h)).E := by
    rw [kNaturalMatroid_ground, disjointSum_ground, kLift_union, Matroid.disjointSum_ground_eq,
      kNaturalMatroid_ground, kNaturalMatroid_ground]
  refine Matroid.ext_indep hE fun I hIE ↦ ?_
  rw [kNaturalMatroid_ground, disjointSum_ground] at hIE
  have hIfin : I.Finite := (kLift_finite (P₁.finite_ground.union P₂.finite_ground) k).subset hIE
  rw [kNaturalMatroid_indep_iff, Matroid.disjointSum_indep_iff, kNaturalMatroid_indep_iff,
    kNaturalMatroid_indep_iff, disjointSum_ground, kNaturalMatroid_ground, kNaturalMatroid_ground,
    ← kLift_union, and_iff_right hIE, and_iff_left hIE, and_iff_right inter_subset_right,
    and_iff_right inter_subset_right]
  refine ⟨fun hall ↦ ⟨fun A₁ hA₁ ↦ ?_, fun A₂ hA₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ A hA ↦ ?_⟩
  · have h' := hall A₁ (hA₁.trans subset_union_left)
    rw [disjointSum_rk, P₂.rk_eq_zero_of_disjoint (h.mono_left hA₁), add_zero] at h'
    rwa [inter_assoc, ← kLift_inter, inter_eq_right.mpr hA₁]
  · have h' := hall A₂ (hA₂.trans subset_union_right)
    rw [disjointSum_rk, P₁.rk_eq_zero_of_disjoint (h.symm.mono_left hA₂), zero_add] at h'
    rwa [inter_assoc, ← kLift_inter, inter_eq_right.mpr hA₂]
  · have hAeq : A = (A ∩ P₁.E) ∪ (A ∩ P₂.E) := by
      ext x; simp only [mem_union, mem_inter_iff]
      exact ⟨fun hx ↦ (hA hx).elim (fun h1 ↦ Or.inl ⟨hx, h1⟩) (fun h2 ↦ Or.inr ⟨hx, h2⟩),
        fun hx ↦ hx.elim And.left And.left⟩
    have hIeq : I ∩ kLift k A =
        ((I ∩ kLift k P₁.E) ∩ kLift k (A ∩ P₁.E)) ∪ ((I ∩ kLift k P₂.E) ∩ kLift k (A ∩ P₂.E)) := by
      conv_lhs => rw [hAeq, kLift_union, inter_union_distrib_left]
      congr 1 <;> (ext p; simp only [mem_inter_iff, mem_kLift_iff]; tauto)
    have hdisjI : Disjoint ((I ∩ kLift k P₁.E) ∩ kLift k (A ∩ P₁.E))
        ((I ∩ kLift k P₂.E) ∩ kLift k (A ∩ P₂.E)) :=
      (kLift_disjoint h).mono (inter_subset_left.trans inter_subset_right)
        (inter_subset_left.trans inter_subset_right)
    rw [hIeq, ncard_union_eq hdisjI (hIfin.subset (inter_subset_left.trans inter_subset_left))
      (hIfin.subset (inter_subset_left.trans inter_subset_left)), disjointSum_rk,
      ← P₁.rk_inter_ground A, ← P₂.rk_inter_ground A]
    exact Nat.add_le_add (h₁ (A ∩ P₁.E) inter_subset_right) (h₂ (A ∩ P₂.E) inter_subset_right)

/-- Deletion compatibility for the variable-multiplicity natural matroid:
`(P.delete D).naturalMatroid` is isomorphic to `P.naturalMatroid ＼ natLift P D`. -/
theorem naturalMatroid_delete (P : Polymatroid α) (D : Set α) :
    (P.delete D).naturalMatroid.IsIso (P.naturalMatroid ＼ natLift P D) := by
  have hrk : ∀ {e : α}, e ∈ P.E \ D → (P.delete D).rk {e} = P.rk {e} :=
    fun he ↦ delete_rk_of_subset P (singleton_subset_iff.mpr he)
  have hmemD : ∀ {p : Σ e : α, Fin ((P.delete D).rk {e})},
      p ∈ (P.delete D).naturalMatroid.E ↔ p.1 ∈ P.E \ D :=
    fun {p} ↦ by rw [mem_naturalMatroid_ground, delete_ground]
  have hmemDel : ∀ {p : Σ e : α, Fin (P.rk {e})},
      p ∈ (P.naturalMatroid ＼ natLift P D).E ↔ p.1 ∈ P.E \ D := fun {p} ↦ by
    rw [Matroid.delete_ground, naturalMatroid_ground, ← natLift_sdiff, mem_natLift_iff]
  let f : (P.delete D).naturalMatroid.E ≃ (P.naturalMatroid ＼ natLift P D).E :=
    { toFun := fun ⟨⟨e, i⟩, he⟩ ↦
        ⟨⟨e, i.cast (hrk (hmemD.mp he))⟩, hmemDel.mpr (hmemD.mp he)⟩
      invFun := fun ⟨⟨e, i⟩, he⟩ ↦
        ⟨⟨e, i.cast (hrk (hmemDel.mp he)).symm⟩, hmemD.mpr (hmemDel.mp he)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
  refine ⟨Matroid.Iso.ofForallIndep f fun I ↦ ?_⟩
  have hIsub : ((↑) '' I : Set _) ⊆ natLift (P.delete D) (P.E \ D) := by
    rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hmemD.mp hx
  have hfIsub : ((↑) '' (f '' I) : Set _) ⊆ natLift P (P.E \ D) := by
    rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hmemDel.mp hx
  have hfIP : ((↑) '' (f '' I) : Set _) ⊆ natLift P P.E :=
    hfIsub.trans (natLift_mono P sdiff_subset)
  have hfDisj : Disjoint ((↑) '' (f '' I) : Set _) (natLift P D) :=
    disjoint_left.mpr fun p hp hpD ↦ (hfIsub hp).2 hpD
  have hcard : ∀ B : Set α, (((↑) '' (f '' I) : Set _) ∩ natLift P B).ncard =
      (((↑) '' I : Set _) ∩ natLift (P.delete D) B).ncard := fun B ↦
    ncard_image_inter_preimage f Sigma.fst Sigma.fst I B B fun _ ↦ Iff.rfl
  rw [naturalMatroid_indep_iff, Matroid.delete_indep_iff, naturalMatroid_indep_iff,
    delete_ground, and_iff_right hIsub, and_iff_left hfDisj, and_iff_right hfIP]
  refine ⟨fun h B hBE ↦ ?_, fun h A hAE ↦ ?_⟩
  · have hEq : ((↑) '' (f '' I) : Set _) ∩ natLift P B =
        ((↑) '' (f '' I) : Set _) ∩ natLift P (B \ D) := by
      ext p; simp only [mem_inter_iff, mem_natLift_iff, mem_sdiff]
      exact ⟨fun ⟨hp, hpB⟩ ↦ ⟨hp, hpB, (hfIsub hp).2⟩, fun ⟨hp, hpB, _⟩ ↦ ⟨hp, hpB⟩⟩
    rw [hEq, hcard]
    exact (h (B \ D) (sdiff_subset_sdiff_left hBE)).trans <| by
      rw [delete_rk_of_subset P (sdiff_subset_sdiff_left hBE)]; exact P.rk_mono sdiff_subset
  · rw [← hcard, delete_rk_of_subset P hAE]; exact h A (hAE.trans sdiff_subset)

/-- Contraction compatibility for `naturalMatroid`: `(P.contract C).naturalMatroid` is an
isomorphic restriction (hence minor) of `P.naturalMatroid ／ natLift P C`. -/
theorem naturalMatroid_contract (P : Polymatroid α) (C : Set α) :
    (P.naturalMatroid ／ natLift P C).HasIsoMinor (P.contract C).naturalMatroid := by
  have hrk_le : ∀ e : α, (P.contract C).rk {e} ≤ P.rk {e} := fun e ↦ by
    have h1 := P.contract_rk_add_rk C {e}; have h2 := P.rk_union_le_add {e} C; omega
  have hmemC : ∀ {p : Σ e : α, Fin ((P.contract C).rk {e})},
      p ∈ (P.contract C).naturalMatroid.E ↔ p.1 ∈ P.E \ C :=
    fun {p} ↦ by rw [mem_naturalMatroid_ground, contract_ground]
  let R : Set (Σ e : α, Fin (P.rk {e})) := {p | p.1 ∈ P.E \ C ∧ p.2.1 < (P.contract C).rk {p.1}}
  have hRE : R ⊆ (P.naturalMatroid ／ natLift P C).E := by
    intro p hp; rw [Matroid.contract_ground, naturalMatroid_ground, ← natLift_sdiff]; exact hp.1
  let f : (P.contract C).naturalMatroid.E ≃ ((P.naturalMatroid ／ natLift P C) ↾ R).E :=
    { toFun := fun ⟨⟨e, i⟩, he⟩ ↦
        ⟨⟨e, ⟨i.1, lt_of_lt_of_le i.2 (hrk_le e)⟩⟩, ⟨hmemC.mp he, i.2⟩⟩
      invFun := fun ⟨⟨e, i⟩, hi⟩ ↦ ⟨⟨e, ⟨i.1, hi.2⟩⟩, hmemC.mpr hi.1⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hIso : (P.contract C).naturalMatroid.Iso ((P.naturalMatroid ／ natLift P C) ↾ R) := by
    refine Matroid.Iso.ofForallIndep f fun I ↦ ?_
    have hIsub : ((↑) '' I : Set _) ⊆ natLift (P.contract C) (P.E \ C) := by
      rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hmemC.mp hx
    let J : Set (Σ e : α, Fin (P.rk {e})) := ((↑) '' (f '' I) : Set _)
    have hfR : J ⊆ R := by rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hx
    have hJE : J ⊆ natLift P P.E \ Sigma.fst ⁻¹' C := fun p hp ↦
      ⟨(hfR hp).1.1, (hfR hp).1.2⟩
    have hfib : ∀ e ∈ C ∩ P.E, P.rk {e} ≤ (natLift P P.E ∩ Sigma.fst ⁻¹' {e}).ncard := fun e he ↦ by
      rw [natLift_inter_preimage_singleton he.2, natLift_singleton_ncard]
    have hcon : (P.naturalMatroid ／ natLift P C).Indep J ↔
        ∀ B ⊆ P.E \ C, (J ∩ Sigma.fst ⁻¹' B).ncard ≤ (P.contract C).rk B := by
      rw [naturalMatroid]
      exact liftMatroid_contract_indep_iff P Sigma.fst (natLift_ground_finite P)
        (fun _ h ↦ h) hfib hJE
    rw [naturalMatroid_indep_iff, Matroid.restrict_indep_iff, contract_ground,
      and_iff_right hIsub, and_iff_left hfR, hcon]
    refine forall₂_congr fun B _ ↦ ?_
    rw [← preimage_sigmaFst_eq_natLift,
      ncard_image_inter_preimage f Sigma.fst Sigma.fst I B B fun _ ↦ Iff.rfl]
  obtain ⟨D, -, hD⟩ := (Matroid.restrict_isRestriction _ R hRE).exists_eq_delete
  exact ⟨(P.naturalMatroid ／ natLift P C) ↾ R,
    hD ▸ (by simpa using Matroid.contract_delete_isMinor _ ∅ D), ⟨hIso.symm⟩⟩

/-- Taking the variable-multiplicity natural matroid preserves minors up to isomorphism. -/
theorem IsMinor.naturalMatroid (hQP : Q.IsMinor P) :
    P.naturalMatroid.HasIsoMinor Q.naturalMatroid := by
  obtain ⟨C, D, _, _, _, rfl⟩ := hQP
  have hcon : ((P.delete D).naturalMatroid ／ natLift (P.delete D) C) ≤m
      (P.delete D).naturalMatroid := by simpa using Matroid.contract_delete_isMinor _ _ ∅
  have hdel : (P.naturalMatroid ＼ natLift P D) ≤m P.naturalMatroid := by
    simpa using Matroid.contract_delete_isMinor P.naturalMatroid ∅ (natLift P D)
  exact (hdel.hasIsoMinor.trans (naturalMatroid_delete P D).symm.hasIsoMinor).trans
    (hcon.hasIsoMinor.trans (naturalMatroid_contract (P.delete D) C))

end UniquenessAndMinors

/-! ### 4. Isomorphisms, `1`- and `2`-Polymatroid Bridges, and Simplification -/

section IsoAndSimplify
variable {α β : Type*} {P : Polymatroid α} {Q : Polymatroid β} {k : ℕ}

/-- A polymatroid isomorphism `e : P.Iso Q` induces a matroid isomorphism between `k`-natural
matroids. -/
noncomputable def Iso.kNaturalMatroid (e : P.Iso Q) (k : ℕ) :
    (P.kNaturalMatroid k).Iso (Q.kNaturalMatroid k) := by
  let f : (P.kNaturalMatroid k).E ≃ (Q.kNaturalMatroid k).E :=
    { toFun := fun ⟨⟨x, i⟩, hx⟩ ↦
        ⟨((e.toEquiv ⟨x, mem_kNaturalMatroid_ground.mp hx⟩).1, i),
          mem_kNaturalMatroid_ground.mpr (e.toEquiv ⟨x, mem_kNaturalMatroid_ground.mp hx⟩).2⟩
      invFun := fun ⟨⟨y, i⟩, hy⟩ ↦
        ⟨((e.toEquiv.symm ⟨y, mem_kNaturalMatroid_ground.mp hy⟩).1, i),
          mem_kNaturalMatroid_ground.mpr (e.toEquiv.symm ⟨y, mem_kNaturalMatroid_ground.mp hy⟩).2⟩
      left_inv := fun ⟨⟨x, i⟩, hx⟩ ↦ Subtype.ext <| Prod.ext (by simp) rfl
      right_inv := fun ⟨⟨y, i⟩, hy⟩ ↦ Subtype.ext <| Prod.ext (by simp) rfl }
  refine Matroid.Iso.ofForallIndep f fun I ↦ ?_
  have hIsub : ((↑) '' I : Set _) ⊆ kLift k P.E := by
    rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact mem_kLift_iff.mpr (mem_kNaturalMatroid_ground.mp hx)
  have hfIsub : ((↑) '' (f '' I) : Set _) ⊆ kLift k Q.E := by
    rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact mem_kLift_iff.mpr (mem_kNaturalMatroid_ground.mp hx)
  have hcard : ∀ A : Set α,
      (((↑) '' (f '' I) : Set _) ∩ kLift k (e.image A)).ncard =
        (((↑) '' I : Set _) ∩ kLift k A).ncard := fun A ↦ by
    rw [← preimage_fst_eq_kLift, ← preimage_fst_eq_kLift]
    refine ncard_image_inter_preimage f Prod.fst Prod.fst I A (e.image A) fun x ↦ ?_
    simp only [f, Equiv.coe_fn_mk, Iso.image_def, mem_image, mem_preimage, Subtype.exists]
    refine ⟨fun ⟨_, _, ⟨a, haE, haA, hab⟩, hval⟩ ↦ ?_,
      fun hxA ↦ ⟨_, (e.toEquiv ⟨x.1.1, mem_kNaturalMatroid_ground.mp x.2⟩).2,
        ⟨x.1.1, mem_kNaturalMatroid_ground.mp x.2, hxA, rfl⟩, rfl⟩⟩
    have hsub : (⟨a, haE⟩ : P.E) = ⟨x.1.1, mem_kNaturalMatroid_ground.mp x.2⟩ :=
      e.toEquiv.injective (Subtype.ext ((congr_arg Subtype.val hab).trans hval))
    have ha : a = x.1.1 := congr_arg Subtype.val hsub
    exact ha ▸ haA
  rw [kNaturalMatroid_indep_iff, kNaturalMatroid_indep_iff, and_iff_right hIsub,
    and_iff_right hfIsub]
  refine ⟨fun h B hBQ ↦ ?_, fun h A _ ↦ ?_⟩
  · rw [← e.image_symm_image hBQ, hcard (e.symm.image B), e.rk_image]
    exact h (e.symm.image B) (e.symm.image_subset_ground B)
  · rw [← hcard A, ← e.rk_image A]; exact h (e.image A) (e.image_subset_ground A)

/-- Isomorphic polymatroids have isomorphic `k`-natural matroids. -/
lemma IsIso.kNaturalMatroid (h : P.IsIso Q) (k : ℕ) :
    (P.kNaturalMatroid k).IsIso (Q.kNaturalMatroid k) := h.map fun e ↦ e.kNaturalMatroid k

/-- A polymatroid isomorphism `e : P.Iso Q` induces a matroid isomorphism between
variable-multiplicity natural matroids. -/
noncomputable def Iso.naturalMatroid (e : P.Iso Q) : P.naturalMatroid.Iso Q.naturalMatroid := by
  let f : P.naturalMatroid.E ≃ Q.naturalMatroid.E :=
    { toFun := fun ⟨⟨x, i⟩, hx⟩ ↦
        ⟨⟨(e.toEquiv ⟨x, mem_naturalMatroid_ground.mp hx⟩).1,
          i.cast (e.rk_singleton (mem_naturalMatroid_ground.mp hx)).symm⟩,
          mem_naturalMatroid_ground.mpr (e.toEquiv ⟨x, mem_naturalMatroid_ground.mp hx⟩).2⟩
      invFun := fun ⟨⟨y, j⟩, hy⟩ ↦
        ⟨⟨(e.toEquiv.symm ⟨y, mem_naturalMatroid_ground.mp hy⟩).1,
          j.cast (e.symm.rk_singleton (mem_naturalMatroid_ground.mp hy)).symm⟩,
          mem_naturalMatroid_ground.mpr (e.toEquiv.symm ⟨y, mem_naturalMatroid_ground.mp hy⟩).2⟩
      left_inv := fun ⟨⟨x, i⟩, hx⟩ ↦
        Subtype.ext <| Sigma.ext (by simp) ((Fin.heq_ext_iff (by simp)).mpr rfl)
      right_inv := fun ⟨⟨y, j⟩, hy⟩ ↦
        Subtype.ext <| Sigma.ext (by simp) ((Fin.heq_ext_iff (by simp)).mpr rfl) }
  refine Matroid.Iso.ofForallIndep f fun I ↦ ?_
  have hIsub : ((↑) '' I : Set _) ⊆ natLift P P.E := by
    rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact mem_naturalMatroid_ground.mp hx
  have hfIsub : ((↑) '' (f '' I) : Set _) ⊆ natLift Q Q.E := by
    rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact mem_naturalMatroid_ground.mp hx
  have hcard : ∀ A : Set α,
      (((↑) '' (f '' I) : Set _) ∩ natLift Q (e.image A)).ncard =
        (((↑) '' I : Set _) ∩ natLift P A).ncard := fun A ↦ by
    refine ncard_image_inter_preimage f Sigma.fst Sigma.fst I A (e.image A) fun x ↦ ?_
    simp only [f, Equiv.coe_fn_mk, Iso.image_def, mem_image, mem_preimage, Subtype.exists]
    refine ⟨fun ⟨_, _, ⟨a, haE, haA, hab⟩, hval⟩ ↦ ?_,
      fun hxA ↦ ⟨_, (e.toEquiv ⟨x.1.1, mem_naturalMatroid_ground.mp x.2⟩).2,
        ⟨x.1.1, mem_naturalMatroid_ground.mp x.2, hxA, rfl⟩, rfl⟩⟩
    have hsub : (⟨a, haE⟩ : P.E) = ⟨x.1.1, mem_naturalMatroid_ground.mp x.2⟩ :=
      e.toEquiv.injective (Subtype.ext ((congr_arg Subtype.val hab).trans hval))
    have ha : a = x.1.1 := congr_arg Subtype.val hsub
    exact ha ▸ haA
  rw [naturalMatroid_indep_iff, naturalMatroid_indep_iff, and_iff_right hIsub,
    and_iff_right hfIsub]
  refine ⟨fun h B hBQ ↦ ?_, fun h A _ ↦ ?_⟩
  · rw [← e.image_symm_image hBQ, hcard (e.symm.image B), e.rk_image]
    exact h (e.symm.image B) (e.symm.image_subset_ground B)
  · rw [← hcard A, ← e.rk_image A]; exact h (e.image A) (e.image_subset_ground A)

/-- Isomorphic polymatroids have isomorphic variable-multiplicity natural matroids. -/
lemma IsIso.naturalMatroid (h : P.IsIso Q) : P.naturalMatroid.IsIso Q.naturalMatroid :=
  h.map Iso.naturalMatroid

/-- For any finite matroid `M`, the `1`-natural matroid of `ofMatroid M` is isomorphic to `M`. -/
theorem kNaturalMatroid_one_ofMatroid_isIso (M : Matroid α) [M.Finite] :
    ((ofMatroid M).kNaturalMatroid 1).IsIso M := by
  have hmem : ∀ {p : α × Fin 1}, p ∈ ((ofMatroid M).kNaturalMatroid 1).E ↔ p.1 ∈ M.E :=
    fun {p} ↦ by rw [mem_kNaturalMatroid_ground, ofMatroid_ground]
  let f : ((ofMatroid M).kNaturalMatroid 1).E ≃ M.E :=
    { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hmem.mp hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨(x, 0), hmem.mpr hx⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext <| Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨Matroid.Iso.ofForallIndep f fun I ↦ ?_⟩
  have hIsub : ((↑) '' I : Set _) ⊆ kLift 1 M.E := by
    rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact mem_kLift_iff.mpr (hmem.mp hx)
  have hfIsub : ((↑) '' (f '' I) : Set _) ⊆ M.E := by rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hx
  have hcard : ∀ A : Set α, (((↑) '' (f '' I) : Set _) ∩ A).ncard =
      (((↑) '' I : Set _) ∩ kLift 1 A).ncard := fun A ↦ by
    rw [← preimage_fst_eq_kLift]
    exact ncard_image_inter_preimage f Prod.fst id I A A fun _ ↦ Iff.rfl
  rw [kNaturalMatroid_indep_iff, ofMatroid_ground, and_iff_right hIsub]
  refine ⟨fun hall ↦ ?_, fun hInd A _ ↦ ?_⟩
  · have hle := hall ((↑) '' (f '' I)) hfIsub
    rw [← hcard, inter_self, ofMatroid_rk] at hle
    rw [← Matroid.nullity_eq_zero_iff_indep hfIsub (M.ground_finite.subset hfIsub),
      Matroid.nullity_def, inter_eq_self_of_subset_left hfIsub]; omega
  · rw [← hcard, ofMatroid_rk, ← (hInd.inter_right A).rk_eq_ncard]
    exact M.rk_mono inter_subset_right

/-- For any finite loopless matroid `M`, the variable-multiplicity natural matroid of `ofMatroid M`
is isomorphic to `M`. -/
theorem naturalMatroid_ofMatroid_isIso (M : Matroid α) [M.Finite] [M.Loopless] :
    (ofMatroid M).naturalMatroid.IsIso M := by
  have hrk1 : ∀ {x : α}, x ∈ M.E → (ofMatroid M).rk {x} = 1 := fun hx ↦ by
    rw [ofMatroid_rk, (M.isNonloop_of_loopless hx).indep.rk_eq_ncard, ncard_singleton]
  have hmem : ∀ {p : Σ x : α, Fin ((ofMatroid M).rk {x})},
      p ∈ (ofMatroid M).naturalMatroid.E ↔ p.1 ∈ M.E :=
    fun {p} ↦ by rw [mem_naturalMatroid_ground, ofMatroid_ground]
  let f : (ofMatroid M).naturalMatroid.E ≃ M.E :=
    { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hmem.mp hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, ⟨0, by rw [hrk1 hx]; exact Nat.zero_lt_one⟩⟩, hmem.mpr hx⟩
      left_inv := fun ⟨⟨x, i⟩, hx⟩ ↦ by
        apply Subtype.ext; refine Sigma.ext rfl (heq_of_eq <| Fin.ext ?_)
        have hi : i.1 < 1 := hrk1 (hmem.mp hx) ▸ i.2; dsimp only; omega
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨Matroid.Iso.ofForallIndep f fun I ↦ ?_⟩
  have hIsub : ((↑) '' I : Set _) ⊆ natLift (ofMatroid M) M.E := by
    rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hmem.mp hx
  have hfIsub : ((↑) '' (f '' I) : Set _) ⊆ M.E := by rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hx
  have hcard : ∀ A : Set α, (((↑) '' (f '' I) : Set _) ∩ A).ncard =
      (((↑) '' I : Set _) ∩ natLift (ofMatroid M) A).ncard := fun A ↦
    ncard_image_inter_preimage f Sigma.fst id I A A fun _ ↦ Iff.rfl
  rw [naturalMatroid_indep_iff, ofMatroid_ground, and_iff_right hIsub]
  refine ⟨fun hall ↦ ?_, fun hInd A _ ↦ ?_⟩
  · have hle := hall ((↑) '' (f '' I)) hfIsub
    rw [← hcard, inter_self, ofMatroid_rk] at hle
    rw [← Matroid.nullity_eq_zero_iff_indep hfIsub (M.ground_finite.subset hfIsub),
      Matroid.nullity_def, inter_eq_self_of_subset_left hfIsub]; omega
  · rw [← hcard, ofMatroid_rk, ← (hInd.inter_right A).rk_eq_ncard]
    exact M.rk_mono inter_subset_right

/-- Nonloop characterization in `P.kNaturalMatroid k`. -/
theorem kNaturalMatroid_isNonloop_iff (P : Polymatroid α) (k : ℕ) {p : α × Fin k} :
    (P.kNaturalMatroid k).IsNonloop p ↔ p.1 ∈ P.E ∧ 1 ≤ P.rk {p.1} := by
  rw [← Matroid.indep_singleton, kNaturalMatroid_indep_iff, singleton_subset_iff, mem_kLift_iff]
  refine and_congr_right fun hpE ↦ ⟨fun h ↦ ?_, fun h1 A _ ↦ ?_⟩
  · have h' := h {p.1} (singleton_subset_iff.mpr hpE)
    rwa [inter_eq_self_of_subset_left (singleton_subset_iff.mpr (mem_kLift_iff.mpr rfl)),
      ncard_singleton] at h'
  · by_cases hA : p.1 ∈ A
    · rw [inter_eq_self_of_subset_left (singleton_subset_iff.mpr (mem_kLift_iff.mpr hA)),
        ncard_singleton]
      exact h1.trans (P.rk_mono (singleton_subset_iff.mpr hA))
    · have : {p} ∩ kLift k A = ∅ := eq_empty_of_forall_notMem fun q ⟨hq1, hq2⟩ ↦
        hA (mem_singleton_iff.mp hq1 ▸ mem_kLift_iff.mp hq2)
      rw [this, ncard_empty]; exact Nat.zero_le _

/-- Parallel characterization in `P.kNaturalMatroid k`: ground elements `p, q ∈ kLift k P.E` are
parallel iff either `p = q` is a nonloop, or `p.1` and `q.1` are parallel points (`P.rk {p.1} = 1`,
`P.rk {q.1} = 1`, `P.rk {p.1, q.1} = 1`). -/
theorem kNaturalMatroid_parallel_iff (P : Polymatroid α) (k : ℕ) {p q : α × Fin k}
    (hp : p ∈ kLift k P.E) (hq : q ∈ kLift k P.E) :
    (P.kNaturalMatroid k).Parallel p q ↔
      (p = q ∧ 1 ≤ P.rk {p.1}) ∨
        (P.rk {p.1} = 1 ∧ P.rk {q.1} = 1 ∧ P.rk {p.1, q.1} = 1) := by
  have hp1 : p.1 ∈ P.E := mem_kLift_iff.mp hp
  have hq1 : q.1 ∈ P.E := mem_kLift_iff.mp hq
  have hpE : p ∈ (P.kNaturalMatroid k).E := kNaturalMatroid_ground P k ▸ hp
  have hqE : q ∈ (P.kNaturalMatroid k).E := kNaturalMatroid_ground P k ▸ hq
  by_cases hpq : p = q
  · subst hpq
    rw [Matroid.parallel_self_iff, kNaturalMatroid_isNonloop_iff, and_iff_right hp1,
      pair_eq_singleton]
    simp only [true_and]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨h1, _, _⟩ ↦ by omega⟩
  · have hpnl : (P.kNaturalMatroid k).IsNonloop p ↔ 1 ≤ P.rk {p.1} := by
      rw [kNaturalMatroid_isNonloop_iff, and_iff_right hp1]
    have hqnl : (P.kNaturalMatroid k).IsNonloop q ↔ 1 ≤ P.rk {q.1} := by
      rw [kNaturalMatroid_isNonloop_iff, and_iff_right hq1]
    have hpair_indep : (P.kNaturalMatroid k).Indep {p, q} ↔
        1 ≤ P.rk {p.1} ∧ 1 ≤ P.rk {q.1} ∧ 2 ≤ P.rk {p.1, q.1} := by
      rw [kNaturalMatroid_indep_iff, and_iff_right (pair_subset hp hq)]
      refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h12⟩ A _ ↦ ?_⟩
      · exact (ncard_pos (((finite_singleton q).insert p).subset inter_subset_left)).mpr
          ⟨p, mem_insert p {q}, mem_kLift_iff.mpr rfl⟩ |>.trans_le
            (h {p.1} (singleton_subset_iff.mpr hp1))
      · exact (ncard_pos (((finite_singleton q).insert p).subset inter_subset_left)).mpr
          ⟨q, mem_insert_of_mem p rfl, mem_kLift_iff.mpr rfl⟩ |>.trans_le
            (h {q.1} (singleton_subset_iff.mpr hq1))
      · have hsub : {p, q} ⊆ kLift k {p.1, q.1} :=
          pair_subset (mem_kLift_iff.mpr (mem_insert _ _))
            (mem_kLift_iff.mpr (mem_insert_of_mem _ rfl))
        have h' := h {p.1, q.1} (pair_subset hp1 hq1)
        rwa [inter_eq_self_of_subset_left hsub, ncard_pair hpq] at h'
      · by_cases hpA : p.1 ∈ A <;> by_cases hqA : q.1 ∈ A
        · rw [inter_eq_self_of_subset_left
              (pair_subset (mem_kLift_iff.mpr hpA) (mem_kLift_iff.mpr hqA)), ncard_pair hpq]
          exact h12.trans (P.rk_mono (pair_subset hpA hqA))
        · rw [show {p, q} ∩ kLift k A = {p} by
              ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_kLift_iff]
              exact ⟨fun ⟨hx, hxA⟩ ↦ hx.resolve_right (fun h ↦ hqA (h ▸ hxA)),
                fun h ↦ ⟨Or.inl h, h ▸ hpA⟩⟩,
            ncard_singleton]
          exact h1.trans (P.rk_mono (singleton_subset_iff.mpr hpA))
        · rw [show {p, q} ∩ kLift k A = {q} by
              ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_kLift_iff]
              exact ⟨fun ⟨hx, hxA⟩ ↦ hx.resolve_left (fun h ↦ hpA (h ▸ hxA)),
                fun h ↦ ⟨Or.inr h, h ▸ hqA⟩⟩,
            ncard_singleton]
          exact h2.trans (P.rk_mono (singleton_subset_iff.mpr hqA))
        · rw [show {p, q} ∩ kLift k A = ∅ from eq_empty_of_forall_notMem fun x ⟨hx, hxA⟩ ↦
              hx.elim (fun h ↦ hpA (h ▸ mem_kLift_iff.mp hxA))
                (fun h ↦ hqA (h ▸ mem_kLift_iff.mp hxA)),
            ncard_empty]
          exact Nat.zero_le _
    have hnl_of_rk : ∀ {x}, x ∈ (P.kNaturalMatroid k).E → (P.kNaturalMatroid k).rk {x} = 1 →
        (P.kNaturalMatroid k).IsNonloop x := fun {x} hxE hrk ↦ by
      rw [← Matroid.indep_singleton, ← Matroid.nullity_eq_zero_iff_indep
        (singleton_subset_iff.mpr hxE) (finite_singleton x), Matroid.nullity_def,
        inter_eq_self_of_subset_left (singleton_subset_iff.mpr hxE), ncard_singleton]; omega
    have hpar : (P.kNaturalMatroid k).Parallel p q ↔
        (P.kNaturalMatroid k).IsNonloop p ∧ (P.kNaturalMatroid k).IsNonloop q ∧
          ¬ (P.kNaturalMatroid k).Indep {p, q} := by
      rw [Matroid.parallel_iff_rk]
      refine ⟨fun ⟨h1, h2, h12⟩ ↦ ⟨hnl_of_rk hpE h1, hnl_of_rk hqE h2, fun hind ↦ ?_⟩,
        fun ⟨hp', hq', hnot⟩ ↦ ?_⟩
      · have := hind.rk_eq_ncard; rw [ncard_pair hpq] at this; omega
      · have h1 : (P.kNaturalMatroid k).rk {p} = 1 := by rw [hp'.indep.rk_eq_ncard, ncard_singleton]
        have h2 : (P.kNaturalMatroid k).rk {q} = 1 := by rw [hq'.indep.rk_eq_ncard, ncard_singleton]
        have hge : 1 ≤ (P.kNaturalMatroid k).rk {p, q} :=
          h1 ▸ (P.kNaturalMatroid k).rk_mono (singleton_subset_iff.mpr (mem_insert p {q}))
        have hle : (P.kNaturalMatroid k).rk {p, q} ≤ 2 :=
          (Matroid.rk_le_ncard ((finite_singleton q).insert p)).trans_eq (ncard_pair hpq)
        have hne2 : (P.kNaturalMatroid k).rk {p, q} ≠ 2 := fun h2' ↦ hnot <| by
          rw [← Matroid.nullity_eq_zero_iff_indep (pair_subset hpE hqE)
            ((finite_singleton q).insert p), Matroid.nullity_def,
            inter_eq_self_of_subset_left (pair_subset hpE hqE), ncard_pair hpq]; omega
        exact ⟨h1, h2, by omega⟩
    rw [hpar, hpnl, hqnl, hpair_indep]
    have hle1 : P.rk {p.1} ≤ P.rk {p.1, q.1} :=
      P.rk_mono (singleton_subset_iff.mpr (mem_insert p.1 {q.1}))
    have hle2 : P.rk {q.1} ≤ P.rk {p.1, q.1} :=
      P.rk_mono (singleton_subset_iff.mpr (mem_insert_of_mem p.1 rfl))
    simp only [hpq, false_and, false_or]; omega

private lemma matroid_restrict_simplify_isIso_simplify {γ : Type*} {M : Matroid γ} {R : Set γ}
    (hRE : R ⊆ M.E) (hcover : ∀ x, M.IsNonloop x → ∃ r ∈ R, M.Parallel x r) :
    (M ↾ R).simplify.IsIso M.simplify := by
  let T : Set γ := (M ↾ R).simplify.E
  have hTR : T ⊆ R := (M ↾ R).simplify_ground_subset
  have hEq : (M ↾ R).simplify = M ↾ T := by
    rw [Matroid.simplify_def, ← Matroid.simplify_ground, Matroid.restrict_restrict_eq _ hTR]
  rw [hEq]
  refine Matroid.simplify_isIso_of_simple_subset (hTR.trans hRE)
    (hEq ▸ (M ↾ R).simplify_simple) fun x hx ↦ ?_
  obtain ⟨r, hrR, hxr⟩ := hcover x hx
  have hrN : (M ↾ R).IsNonloop r := Matroid.restrict_isNonloop_iff.mpr ⟨hxr.isNonloop_right, hrR⟩
  let hEx : ∃ a, (M ↾ R).IsNonloop a ∧ (M ↾ R).closure {a} = (M ↾ R).closure {r} := ⟨r, hrN, rfl⟩
  let t : γ := Classical.choose hEx
  have htT : t ∈ T := by
    dsimp only [T]; rw [Matroid.simplify_ground, Matroid.simplifyGround_def]
    exact ⟨(M ↾ R).closure {r}, hEx, rfl⟩
  have hrt : (M ↾ R).Parallel r t := ⟨hrN, (Classical.choose_spec hEx).1,
    (Classical.choose_spec hEx).2.symm⟩
  exact ⟨t, htT, hxr.trans ((Matroid.restrict_parallel_iff hRE).mp hrt).2.2⟩

/-- For any `k`-polymatroid `P`, its variable-multiplicity natural matroid `P.naturalMatroid` is
isomorphic to the restriction of `P.kNaturalMatroid k` to the prefix `{p | p.1 ∈ P.E ∧ p.2.1 <
P.rk {p.1}}`. -/
theorem IsKPolymatroid.naturalMatroid_isIso_kNaturalMatroid_restrict (hP : P.IsKPolymatroid k) :
    P.naturalMatroid.IsIso
      ((P.kNaturalMatroid k) ↾ {p : α × Fin k | p.1 ∈ P.E ∧ p.2.1 < P.rk {p.1}}) := by
  let R : Set (α × Fin k) := {p | p.1 ∈ P.E ∧ p.2.1 < P.rk {p.1}}
  let f : P.naturalMatroid.E ≃ ((P.kNaturalMatroid k) ↾ R).E :=
    { toFun := fun ⟨⟨e, i⟩, he⟩ ↦
        ⟨(e, ⟨i.1, lt_of_lt_of_le i.2 (hP e (mem_naturalMatroid_ground.mp he))⟩),
          ⟨mem_naturalMatroid_ground.mp he, i.2⟩⟩
      invFun := fun ⟨⟨e, i⟩, hi⟩ ↦ ⟨⟨e, ⟨i.1, hi.2⟩⟩, mem_naturalMatroid_ground.mpr hi.1⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  refine ⟨Matroid.Iso.ofForallIndep f fun I ↦ ?_⟩
  have hIsub : ((↑) '' I : Set _) ⊆ natLift P P.E := by
    rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact mem_naturalMatroid_ground.mp hx
  have hfR : ((↑) '' (f '' I) : Set _) ⊆ R := by rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hx
  have hfP : ((↑) '' (f '' I) : Set _) ⊆ kLift k P.E := fun p hp ↦ mem_kLift_iff.mpr (hfR hp).1
  rw [naturalMatroid_indep_iff, Matroid.restrict_indep_iff, kNaturalMatroid_indep_iff,
    and_iff_right hIsub, and_iff_left hfR, and_iff_right hfP]
  refine forall₂_congr fun A _ ↦ ?_
  rw [← preimage_fst_eq_kLift, ← preimage_sigmaFst_eq_natLift,
    ncard_image_inter_preimage f Sigma.fst Prod.fst I A A fun _ ↦ Iff.rfl]

/-- If every ground element of a `k`-polymatroid `P` has rank `0`, `1`, or `k`, then the
simplifications of `P.kNaturalMatroid k` and `P.naturalMatroid` are isomorphic. -/
theorem IsKPolymatroid.kNaturalMatroid_simplify_isIso_naturalMatroid_simplify
    (hP : P.IsKPolymatroid k) (hRanks : ∀ e ∈ P.E, P.rk {e} ≤ 1 ∨ P.rk {e} = k) :
    (P.kNaturalMatroid k).simplify.IsIso P.naturalMatroid.simplify := by
  let R : Set (α × Fin k) := {p | p.1 ∈ P.E ∧ p.2.1 < P.rk {p.1}}
  have hRE : R ⊆ (P.kNaturalMatroid k).E := fun _ h ↦ mem_kNaturalMatroid_ground.mpr h.1
  have hRsimp : ((P.kNaturalMatroid k) ↾ R).simplify.IsIso (P.kNaturalMatroid k).simplify := by
    refine matroid_restrict_simplify_isIso_simplify hRE fun p hp ↦ ?_
    obtain ⟨hpE, hppos⟩ := (kNaturalMatroid_isNonloop_iff P k).mp hp
    rcases hRanks p.1 hpE with hle1 | heqk
    · have hrk1 : P.rk {p.1} = 1 := by omega
      let q : α × Fin k := (p.1, ⟨0, lt_of_lt_of_le Nat.zero_lt_one (hrk1 ▸ hP p.1 hpE)⟩)
      refine ⟨q, ⟨hpE, by rw [hrk1]; exact Nat.zero_lt_one⟩,
        (kNaturalMatroid_parallel_iff P k (q := q)
          (mem_kLift_iff.mpr hpE) (mem_kLift_iff.mpr hpE)).mpr
          (Or.inr ⟨hrk1, hrk1, by dsimp [q]; simpa using hrk1⟩)⟩
    · exact ⟨p, ⟨hpE, by rw [heqk]; exact p.2.2⟩, hp.parallel_refl⟩
  obtain ⟨e⟩ := hP.naturalMatroid_isIso_kNaturalMatroid_restrict
  exact hRsimp.symm.trans e.symm.simplify_isIso

/-- For any `2`-polymatroid `P`, the simplifications of `P.kNaturalMatroid 2` and `P.naturalMatroid`
are isomorphic. -/
theorem IsKPolymatroid.twoNaturalMatroid_simplify_isIso_naturalMatroid_simplify
    (hP : P.IsKPolymatroid 2) :
    (P.kNaturalMatroid 2).simplify.IsIso P.naturalMatroid.simplify :=
  hP.kNaturalMatroid_simplify_isIso_naturalMatroid_simplify fun e he ↦ by have := hP e he; omega

/-- Ground-set cardinality of the simplified `k`-natural matroid of a simple polymatroid `P`
(`1 ≤ k`): each point contributes `1` element and each element of rank `≥ 2` contributes `k`. -/
theorem Simple.kNaturalMatroid_simplify_ncard (hS : P.Simple) (hk : 1 ≤ k) :
    ((P.kNaturalMatroid k).simplify).E.ncard =
      {e ∈ P.E | P.rk {e} = 1}.ncard + k * {e ∈ P.E | 2 ≤ P.rk {e}}.ncard := by
  let P1 : Set α := {e ∈ P.E | P.rk {e} = 1}
  let P2 : Set α := {e ∈ P.E | 2 ≤ P.rk {e}}
  let z0 : Fin k := ⟨0, hk⟩
  let T : Set (α × Fin k) := (P1 ×ˢ {z0}) ∪ kLift k P2
  have hTE : T ⊆ (P.kNaturalMatroid k).E := by
    rw [kNaturalMatroid_ground]
    rintro p (⟨hp1, _⟩ | hp2)
    · exact mem_kLift_iff.mpr hp1.1
    · exact mem_kLift_iff.mpr (mem_kLift_iff.mp hp2).1
  have hTsimple : ((P.kNaturalMatroid k) ↾ T).Simple := by
    rw [Matroid.simple_iff_loopless_and_forall_parallel_eq]
    refine ⟨Matroid.loopless_iff_forall_isNonloop.mpr fun p hpT ↦
        Matroid.restrict_isNonloop_iff.mpr ⟨(kNaturalMatroid_isNonloop_iff P k).mpr ?_, hpT⟩,
      fun p q hpq ↦ ?_⟩
    · rcases hpT with ⟨hp1, _⟩ | hp2
      · exact ⟨hp1.1, by have := hp1.2; omega⟩
      · have h2 := mem_kLift_iff.mp hp2; exact ⟨h2.1, by have := h2.2; omega⟩
    · obtain ⟨hpT, hqT, hpar⟩ := (Matroid.restrict_parallel_iff hTE).mp hpq
      have hpL : p ∈ kLift k P.E := kNaturalMatroid_ground P k ▸ hTE hpT
      have hqL : q ∈ kLift k P.E := kNaturalMatroid_ground P k ▸ hTE hqT
      rcases (kNaturalMatroid_parallel_iff P k hpL hqL).mp hpar with
        ⟨heq, _⟩ | ⟨hrp, hrq, hrpq⟩
      · exact heq
      · have hp1 := mem_kLift_iff.mp hpL; have hq1 := mem_kLift_iff.mp hqL
        have heq1 : p.1 = q.1 := hS.eq_of_parallel_points ⟨hp1, hrp⟩ ⟨hq1, hrq⟩
          ⟨hp1, hq1, by omega, by omega, by omega⟩
        have hp2 : p.2 = z0 := hpT.elim And.right fun hp2 ↦ by
          have := (mem_kLift_iff.mp hp2).2; omega
        have hq2 : q.2 = z0 := hqT.elim And.right fun hq2 ↦ by
          have := (mem_kLift_iff.mp hq2).2; omega
        exact Prod.ext heq1 (hp2.trans hq2.symm)
  have hTcover : ∀ p, (P.kNaturalMatroid k).IsNonloop p →
      ∃ t ∈ T, (P.kNaturalMatroid k).Parallel p t := by
    intro p hp
    obtain ⟨hpE, hppos⟩ := (kNaturalMatroid_isNonloop_iff P k).mp hp
    by_cases h1 : P.rk {p.1} = 1
    · refine ⟨(p.1, z0), Or.inl ⟨⟨hpE, h1⟩, rfl⟩,
        (kNaturalMatroid_parallel_iff P k (q := (p.1, z0))
          (mem_kLift_iff.mpr hpE) (mem_kLift_iff.mpr hpE)).mpr
          (Or.inr ⟨h1, h1, by simpa using h1⟩)⟩
    · exact ⟨p, Or.inr (mem_kLift_iff.mpr ⟨hpE, by omega⟩), hp.parallel_refl⟩
  obtain ⟨iso⟩ := Matroid.simplify_isIso_of_simple_subset hTE hTsimple hTcover
  have hncard : ((P.kNaturalMatroid k).simplify).E.ncard = T.ncard := by
    have h := iso.ncard_image Subset.rfl
    rw [iso.image_ground, Matroid.restrict_ground_eq] at h; exact h
  have hP1fin : P1.Finite := P.finite_ground.subset fun _ h ↦ h.1
  have hP2fin : P2.Finite := P.finite_ground.subset fun _ h ↦ h.1
  have hdisj : Disjoint (P1 ×ˢ ({z0} : Set (Fin k))) (kLift k P2) :=
    disjoint_left.mpr fun _ h1 h2 ↦ by have := h1.1.2; have := (mem_kLift_iff.mp h2).2; omega
  rw [hncard, ncard_union_eq hdisj (hP1fin.prod (finite_singleton z0)) (kLift_finite hP2fin k),
    ncard_prod, ncard_singleton, mul_one, kLift_ncard]

/-- Simplification invariance for any restriction `P.restrict R` keeping all rank-`≥ 2` elements
and hitting every parallel class of points of `P`. -/
theorem restrict_kNaturalMatroid_simplify_isIso (P : Polymatroid α) (k : ℕ) {R : Set α}
    (hR : R ⊆ P.E) (h2 : ∀ e ∈ P.E, 2 ≤ P.rk {e} → e ∈ R)
    (hpt : ∀ e, P.IsPoint e → ∃ f ∈ R, P.Parallel e f) :
    ((P.restrict R).kNaturalMatroid k).simplify.IsIso (P.kNaturalMatroid k).simplify := by
  have hdel : P.restrict R = P.delete (P.E \ R) :=
    Polymatroid.ext (by ext x; simp only [restrict_ground, delete_ground, mem_inter_iff, mem_sdiff]
                        exact ⟨fun ⟨hxE, hxR⟩ ↦ ⟨hxE, fun h ↦ h.2 hxR⟩,
                          fun ⟨hxE, h⟩ ↦ ⟨hxE, by_contra fun hxR ↦ h ⟨hxE, hxR⟩⟩⟩)
      fun X hX ↦ by
        rw [restrict_rk_of_subset P hX, delete_rk_of_subset P (by
          intro x hx; have := hX hx; exact ⟨this.1, fun h ↦ h.2 this.2⟩)]
  have hres : (P.restrict R).kNaturalMatroid k = (P.kNaturalMatroid k) ↾ (kLift k R) := by
    rw [hdel, delete_kNaturalMatroid, Matroid.delete_eq_restrict, kNaturalMatroid_ground,
      ← kLift_sdiff, sdiff_sdiff_eq_self hR]
  rw [hres]
  refine matroid_restrict_simplify_isIso_simplify (kNaturalMatroid_ground P k ▸ kLift_mono hR)
    fun p hp ↦ ?_
  obtain ⟨hpE, hppos⟩ := (kNaturalMatroid_isNonloop_iff P k).mp hp
  by_cases h1 : P.rk {p.1} = 1
  · obtain ⟨f, hfR, hpf⟩ := hpt p.1 ⟨hpE, h1⟩
    refine ⟨(f, p.2), mem_kLift_iff.mpr hfR,
      (kNaturalMatroid_parallel_iff P k (q := (f, p.2))
        (mem_kLift_iff.mpr hpE) (mem_kLift_iff.mpr (hR hfR))).mpr
        (Or.inr ⟨h1, hpf.rk_eq.symm.trans h1, hpf.rk_pair_eq.symm.trans h1⟩)⟩
  · exact ⟨p, mem_kLift_iff.mpr (h2 p.1 hpE (by omega)), hp.parallel_refl⟩

end IsoAndSimplify

/-! ### 5. `k`-Duality and `l`-Compression Compatibility -/

section DualityAndCompression
variable {α : Type*} {P : Polymatroid α} {k l : ℕ} {e : α}

/-- The `k`-natural matroid of the `k`-dual equals the matroid dual of the `k`-natural matroid:
`(P.kDual hP).kNaturalMatroid k = (P.kNaturalMatroid k)✶`. -/
theorem IsKPolymatroid.kDual_kNaturalMatroid (hP : P.IsKPolymatroid k) :
    (P.kDual hP).kNaturalMatroid k = (P.kNaturalMatroid k)✶ := by
  symm
  refine (eq_kNaturalMatroid_of_isCloneSet_of_rk_eq (P := P.kDual hP)
    (by rw [Matroid.dual_ground, kNaturalMatroid_ground, kDual_ground])
    (fun _ he ↦ (P.kNaturalMatroid_isCloneSet k (kDual_ground P hP ▸ he)).dual) fun A hAE ↦ ?_).2
  rw [kDual_ground] at hAE
  have h1 := (P.kNaturalMatroid k).dual_rk_add_rank
    (kNaturalMatroid_ground P k ▸ kLift_mono hAE)
  have h2 := P.kDual_rk_add_r hP A
  rw [kNaturalMatroid_ground, ← kLift_sdiff, hP.kNaturalMatroid_rk_kLift sdiff_subset,
    hP.kNaturalMatroid_r, kLift_ncard] at h1
  rw [inter_eq_self_of_subset_left hAE] at h2; omega

/-- Deletion-duality identity: `(P.delete {e}).kNaturalMatroid k =
(((P.kDual hP).contract {e}).kNaturalMatroid k)✶`. -/
theorem IsKPolymatroid.delete_singleton_kNaturalMatroid_eq_kDual_contract_dual
    (hP : P.IsKPolymatroid k) (e : α) :
    (P.delete {e}).kNaturalMatroid k = (((P.kDual hP).contract {e}).kNaturalMatroid k)✶ := by
  rw [← kDual_delete P hP {e}, (hP.delete {e}).kDual_kNaturalMatroid, Matroid.dual_dual]

/-- Contraction-duality identity: `(P.contract {e}).kNaturalMatroid k =
(((P.kDual hP).delete {e}).kNaturalMatroid k)✶`. -/
theorem IsKPolymatroid.contract_singleton_kNaturalMatroid_eq_kDual_delete_dual
    (hP : P.IsKPolymatroid k) (e : α) :
    (P.contract {e}).kNaturalMatroid k = (((P.kDual hP).delete {e}).kNaturalMatroid k)✶ := by
  rw [← kDual_contract P hP {e}, (hP.contract {e}).kDual_kNaturalMatroid, Matroid.dual_dual]

private lemma kNaturalMatroid_rk_kLift_union_subset_kFiber (hP : P.IsKPolymatroid k)
    {e : α} (he : e ∈ P.E) {A : Set α} (hA : A ⊆ P.E \ {e}) {Y : Set (α × Fin k)}
    (hY : Y ⊆ kFiber k e) :
    (P.kNaturalMatroid k).rk (kLift k A ∪ Y) = min (P.rk A + Y.ncard) (P.rk (insert e A)) := by
  have hAE : A ⊆ P.E := hA.trans sdiff_subset
  have hSub : kLift k A ∪ Y ⊆ kLift k P.E :=
    union_subset (kLift_mono hAE) (hY.trans (kFiber_subset_kLift he))
  have hDisj : Disjoint (kLift k A) Y :=
    (kLift_disjoint (disjoint_singleton_right.mpr fun h ↦ (hA h).2 rfl)).mono_right hY
  have hle1 : (P.kNaturalMatroid k).rk (kLift k A ∪ Y) ≤ P.rk A + Y.ncard := by
    have h := kNaturalMatroid_rk_le P k (kLift k A ∪ Y) hAE
    rwa [inter_eq_self_of_subset_left hSub, union_sdiff_left, hDisj.symm.sdiff_eq_left] at h
  have hle2 : (P.kNaturalMatroid k).rk (kLift k A ∪ Y) ≤ P.rk (insert e A) := by
    have h := kNaturalMatroid_rk_le P k (kLift k A ∪ Y) (insert_subset he hAE)
    have hemp : (kLift k A ∪ Y) \ kLift k (insert e A) = ∅ :=
      sdiff_eq_empty.mpr (union_subset (kLift_mono (subset_insert e A))
        (hY.trans (kFiber_subset_kLift (mem_insert e A))))
    rwa [inter_eq_self_of_subset_left hSub, hemp, ncard_empty, add_zero] at h
  refine le_antisymm (le_min hle1 hle2) ?_
  obtain ⟨B, hBE, hBeq⟩ := exists_subset_kNaturalMatroid_rk_eq P k (kLift k A ∪ Y)
  rw [hBeq, inter_eq_self_of_subset_left hSub]
  have hABfin : (A \ B).Finite := P.finite_ground.subset (sdiff_subset.trans hAE)
  have hABsub : kLift k (A \ B) ⊆ (kLift k A ∪ Y) \ kLift k B := fun p hp ↦
    ⟨Or.inl (mem_kLift_iff.mpr (mem_kLift_iff.mp hp).1),
      fun hpB ↦ (mem_kLift_iff.mp hp).2 (mem_kLift_iff.mp hpB)⟩
  have hfinS : ((kLift k A ∪ Y) \ kLift k B).Finite :=
    ((kLift_finite P.finite_ground k).subset hSub).sdiff
  have hAsub : A ⊆ B ∪ (A \ B) := fun x hx ↦ (em (x ∈ B)).elim Or.inl fun h ↦ Or.inr ⟨hx, h⟩
  have hleB : P.rk (B ∪ (A \ B)) ≤ P.rk B + k * (A \ B).ncard := by
    have hdiff : (B ∪ (A \ B)) \ B = A \ B := by ext x; simp only [mem_sdiff, mem_union]; tauto
    simpa only [hdiff] using hP.rk_union_le_add_mul_ncard_sdiff (X := B) (Y := B ∪ (A \ B))
      subset_union_left (union_subset hBE (sdiff_subset.trans hAE))
  by_cases heB : e ∈ B
  · have h1 : P.rk (insert e A) ≤ P.rk B + k * (A \ B).ncard :=
      (P.rk_mono (insert_subset (Or.inl heB) hAsub)).trans hleB
    have h2 : k * (A \ B).ncard ≤ ((kLift k A ∪ Y) \ kLift k B).ncard := by
      rw [← kLift_ncard k (A \ B)]; exact ncard_le_ncard hABsub hfinS
    exact (min_le_right _ _).trans (by omega)
  · have h1 : P.rk A ≤ P.rk B + k * (A \ B).ncard := (P.rk_mono hAsub).trans hleB
    have hYsub : Y ⊆ (kLift k A ∪ Y) \ kLift k B := fun p hp ↦
      ⟨Or.inr hp, fun hpB ↦ heB ((mem_kFiber_iff.mp (hY hp)) ▸ mem_kLift_iff.mp hpB)⟩
    have hDisj2 : Disjoint (kLift k (A \ B)) Y := hDisj.mono_left (kLift_mono sdiff_subset)
    have h2 : k * (A \ B).ncard + Y.ncard ≤ ((kLift k A ∪ Y) \ kLift k B).ncard := by
      rw [← kLift_ncard k (A \ B), ← ncard_union_eq hDisj2 (kLift_finite hABfin k)
        ((kFiber_finite k e).subset hY)]
      exact ncard_le_ncard (union_subset hABsub hYsub) hfinS
    exact (min_le_left _ _).trans (by omega)

/-- Compatibility of `kNaturalMatroid` with `l`-compression: for `e ∈ P.E` and any `l`-element
subset `Y ⊆ kFiber k e`, `(P.lCompress e l).kNaturalMatroid k =
((P.kNaturalMatroid k) ／ Y) ＼ (kFiber k e \ Y)`. -/
theorem IsKPolymatroid.lCompress_kNaturalMatroid (hP : P.IsKPolymatroid k) (he : e ∈ P.E)
    {Y : Set (α × Fin k)} (hY : Y ⊆ kFiber k e) (hYcard : Y.ncard = l) :
    (P.lCompress e l).kNaturalMatroid k = ((P.kNaturalMatroid k) ／ Y) ＼ (kFiber k e \ Y) := by
  symm
  have hE : (((P.kNaturalMatroid k) ／ Y) ＼ (kFiber k e \ Y)).E =
      kLift k (P.lCompress e l).E := by
    rw [Matroid.delete_ground, Matroid.contract_ground, kNaturalMatroid_ground, lCompress_ground,
      kLift_sdiff, kLift_singleton]
    ext p; simp only [mem_sdiff]
    exact ⟨fun ⟨⟨hp, hnY⟩, hnd⟩ ↦ ⟨hp, fun hF ↦ hnd ⟨hF, hnY⟩⟩,
      fun ⟨hp, hnF⟩ ↦ ⟨⟨hp, fun hY' ↦ hnF (hY hY')⟩, fun h ↦ hnF h.1⟩⟩
  refine (eq_kNaturalMatroid_of_isCloneSet_of_rk_eq (P := P.lCompress e l) hE
    (fun f hf ↦ ?_) fun A hA ↦ ?_).2
  · rw [lCompress_ground] at hf
    have hdisj : Disjoint (kFiber k f) (kFiber k e) := kFiber_disjoint hf.2
    exact ((P.kNaturalMatroid_isCloneSet k hf.1).contract (hdisj.mono_right hY)).delete
      (hdisj.mono_right sdiff_subset)
  · rw [lCompress_ground] at hA
    have hdisjA : Disjoint (kLift k A) (kFiber k e \ Y) :=
      (kLift_disjoint (disjoint_singleton_right.mpr fun h ↦ (hA h).2 rfl)).mono_right sdiff_subset
    rw [Matroid.delete_rk_eq, hdisjA.sdiff_eq_left, lCompress_rk_of_subset P e l hA]
    have hadd := (P.kNaturalMatroid k).contract_rk_add_rk_eq Y (kLift k A)
    have hrk1 := kNaturalMatroid_rk_kLift_union_subset_kFiber hP he hA hY
    have hrkY : (P.kNaturalMatroid k).rk Y = min (P.rk {e}) l := by
      have h0 := kNaturalMatroid_rk_kLift_union_subset_kFiber hP he (empty_subset _) hY
      rw [kLift_empty, empty_union, rk_empty, zero_add, insert_empty_eq, hYcard, min_comm] at h0
      exact h0
    rw [hYcard] at hrk1; omega

/-- `k`-duality exchanges `l`-compression with `(k - l)`-compression for all `l ≤ k`. -/
theorem IsKPolymatroid.kDual_lCompress (hP : P.IsKPolymatroid k) (e : α) (hl : l ≤ k) :
    (P.lCompress e l).kDual (P.lCompress_isKPolymatroid e l hP) =
      (P.kDual hP).lCompress e (k - l) := by
  by_cases he : e ∈ P.E
  · refine (kDual_isKPolymatroid
        (P.lCompress_isKPolymatroid e l hP)).eq_of_kNaturalMatroid_eq_of_ground_eq
      ((P.kDual hP).lCompress_isKPolymatroid e (k - l) (kDual_isKPolymatroid hP)) rfl ?_
    let Y := kFiberPrefix k e l
    have hY : Y ⊆ kFiber k e := kFiberPrefix_subset_kFiber k e l
    have hYcard : Y.ncard = l := kFiberPrefix_ncard e hl
    have hCcard : (kFiber k e \ Y).ncard = k - l := kFiber_sdiff_kFiberPrefix_ncard e hl
    rw [(P.lCompress_isKPolymatroid e l hP).kDual_kNaturalMatroid,
      hP.lCompress_kNaturalMatroid he hY hYcard, Matroid.dual_delete, Matroid.dual_contract,
      ← Matroid.contract_delete_comm _ disjoint_sdiff_self_left, ← hP.kDual_kNaturalMatroid,
      (kDual_isKPolymatroid hP).lCompress_kNaturalMatroid (kDual_ground P hP ▸ he)
        sdiff_subset hCcard, sdiff_sdiff_eq_self hY]
  · have hcongr : ∀ {Q₁ Q₂ : Polymatroid α} (h₁ : Q₁.IsKPolymatroid k) (h₂ : Q₂.IsKPolymatroid k),
        Q₁ = Q₂ → Q₁.kDual h₁ = Q₂.kDual h₂ := by rintro Q₁ _ h₁ h₂ rfl; rfl
    rw [(P.kDual hP).lCompress_of_notMem (kDual_ground P hP ▸ he) (k - l)]
    exact hcongr (P.lCompress_isKPolymatroid e l hP) hP (P.lCompress_of_notMem he l)

end DualityAndCompression

/-! ### 6. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `kNaturalMatroid` on any nontrivial carrier `α` and parameter `k`:
`uniformOn {a, b} _ k k` has `k`-natural matroid of rank `k` and ground-set size `2 * k`. -/
theorem exists_kNaturalMatroid_rank_eq (α : Type*) [Nontrivial α] (k : ℕ) :
    ∃ P : Polymatroid α, P.E.Nonempty ∧ P.IsKPolymatroid k ∧
      (P.kNaturalMatroid k).rank = k ∧ (P.kNaturalMatroid k).E.ncard = 2 * k := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hfin : ({a, b} : Set α).Finite := (finite_singleton b).insert a
  let P : Polymatroid α := uniformOn {a, b} hfin k k
  have hP : P.IsKPolymatroid k := uniformOn_isKPolymatroid {a, b} hfin k k
  refine ⟨P, ⟨a, mem_insert a {b}⟩, hP, ?_, ?_⟩
  · rw [hP.kNaturalMatroid_r, uniformOn_r, ncard_pair hab]
    exact min_eq_right (Nat.le_mul_of_pos_right k (by omega))
  · rw [kNaturalMatroid_ground_ncard, uniformOn_ground, ncard_pair hab, mul_comm]

/-- Non-vacuity witness for `naturalMatroid` on any nontrivial carrier `α` and rank `m`. -/
theorem exists_naturalMatroid_rank_eq (α : Type*) [Nontrivial α] (m : ℕ) :
    ∃ P : Polymatroid α, P.E.Nonempty ∧ P.naturalMatroid.rank = m := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  exact ⟨singleton a m, ⟨a, mem_singleton a⟩, by rw [naturalMatroid_r, singleton_r]⟩

end Witnesses

end

end Polymatroid
