module

public import PaperLib.Combinatorics.Polymatroid.Basic

import Mathlib.Tactic.TautoSet

/-!
# Polymatroid `k`-Duality

The `k`-dual `P.kDual hP` of a `k`-polymatroid `P`, its involutivity, compatibility with
matroid duality (`k = 1`), deletion/contraction swap, minor and direct-sum compatibility,
isomorphism transfer, self-`k`-duality and identical self-`k`-duality, excluded-minor closure
under `k`-duality, and Whittle's uniqueness theorem characterizing `k`-duality as the unique
involution on `k`-polymatroids swapping single-element deletion and contraction.

## Main declarations

- `Polymatroid.kDual`: the `k`-dual polymatroid of a `k`-polymatroid `P`, with rank
  `X ↦ k * (X ∩ P.E).ncard + P.rk (P.E \ X) - P.r`.
- `Polymatroid.kDual_kDual`: involutivity of `k`-duality.
- `Polymatroid.kDual_ofMatroid`: agreement of `1`-duality with `Matroid.dual`.
- `Polymatroid.kDual_delete`, `Polymatroid.kDual_contract`, `Polymatroid.IsMinor.kDual`,
  `Polymatroid.kDual_isMinor_iff`, `Polymatroid.kDual_disjointSum`, `Polymatroid.kDual_sum`:
  deletion/contraction swap and compatibility with minors and direct sums.
- `Polymatroid.Iso.kDual`, `Polymatroid.IsIso.kDual`, `Polymatroid.isIso_kDual_iff`:
  isomorphism transfer for `k`-duality.
- `Polymatroid.IsSelfKDual`, `Polymatroid.IsIdenticallySelfKDual`: self-`k`-duality and
  identical self-`k`-duality predicates and their isomorphism invariance.
- `Polymatroid.IsExcludedMinor.kDual`: `k`-duality preserves excluded minors of `k`-dual-closed
  classes.
- `Polymatroid.kDual_unique`: Whittle's uniqueness theorem for `k`-duality.
-/

@[expose] public section

open Set Function

namespace Polymatroid

/-! ### 1. The `k`-Dual Polymatroid -/

section KDual
variable {α : Type*} {P Q : Polymatroid α} {k : ℕ} {X : Set α}

private lemma r_le_mul_ncard_add_rk_sdiff (hP : P.IsKPolymatroid k) (X : Set α) :
    P.r ≤ k * (X ∩ P.E).ncard + P.rk (P.E \ X) := by
  have h := hP.rk_union_le_add_mul_ncard_sdiff (X := P.E \ X) (Y := P.E) sdiff_subset Subset.rfl
  rw [rk_ground, show P.E \ (P.E \ X) = X ∩ P.E by tauto_set] at h; omega

/-- The `k`-dual polymatroid `P.kDual hP` of a `k`-polymatroid `P`, with ground set `P.E` and
rank function `X ↦ k * (X ∩ P.E).ncard + P.rk (P.E \ X) - P.r`. -/
noncomputable def kDual (P : Polymatroid α) (hP : P.IsKPolymatroid k) : Polymatroid α where
  E := P.E
  rk := fun X ↦ k * (X ∩ P.E).ncard + P.rk (P.E \ X) - P.r
  finite_ground := P.finite_ground
  rk_empty := by simp
  rk_inter_ground := fun X ↦ by
    rw [show (X ∩ P.E) ∩ P.E = X ∩ P.E by tauto_set, show P.E \ (X ∩ P.E) = P.E \ X by tauto_set]
  rk_mono' := fun X Y hXY hYE ↦ by
    have hXE : X ⊆ P.E := hXY.trans hYE
    rw [inter_eq_self_of_subset_left hXE, inter_eq_self_of_subset_left hYE]
    have h1 := hP.rk_union_le_add_mul_ncard_sdiff
      (X := P.E \ Y) (Y := P.E \ X) (sdiff_subset_sdiff_right hXY) sdiff_subset
    have hdiff : (P.E \ X) \ (P.E \ Y) = Y \ X := by
      ext e; simp only [mem_sdiff]
      exact ⟨fun ⟨⟨_, hx⟩, h⟩ ↦ ⟨by tauto, hx⟩, fun ⟨hy, hx⟩ ↦ ⟨⟨hYE hy, hx⟩, fun h ↦ h.2 hy⟩⟩
    have hcard := ncard_sdiff_add_ncard_of_subset hXY (P.finite_ground.subset hYE)
    have hmul : k * X.ncard + k * (Y \ X).ncard = k * Y.ncard := by
      rw [← Nat.mul_add, add_comm, hcard]
    rw [hdiff] at h1; omega
  rk_submod' := fun X Y hXE hYE ↦ by
    have h1 := r_le_mul_ncard_add_rk_sdiff hP (X ∩ Y)
    have h2 := r_le_mul_ncard_add_rk_sdiff hP (X ∪ Y)
    have h3 := r_le_mul_ncard_add_rk_sdiff hP X
    have h4 := r_le_mul_ncard_add_rk_sdiff hP Y
    have hsub := P.rk_submod (P.E \ X) (P.E \ Y)
    rw [show (P.E \ X) ∩ (P.E \ Y) = P.E \ (X ∪ Y) by tauto_set,
      show (P.E \ X) ∪ (P.E \ Y) = P.E \ (X ∩ Y) by tauto_set] at hsub
    have hcard := ncard_union_add_ncard_inter X Y (P.finite_ground.subset hXE)
      (P.finite_ground.subset hYE)
    have hmul : k * (X ∪ Y).ncard + k * (X ∩ Y).ncard = k * X.ncard + k * Y.ncard := by
      rw [← Nat.mul_add, hcard, Nat.mul_add]
    simp only [inter_eq_self_of_subset_left (inter_subset_left.trans hXE : X ∩ Y ⊆ P.E),
      inter_eq_self_of_subset_left (union_subset hXE hYE),
      inter_eq_self_of_subset_left hXE, inter_eq_self_of_subset_left hYE] at h1 h2 h3 h4 ⊢
    omega

/-- The `k`-dual has the same ground set as `P`. -/
@[simp] lemma kDual_ground (P : Polymatroid α) (hP : P.IsKPolymatroid k) :
    (P.kDual hP).E = P.E := rfl

/-- Rank formula for the `k`-dual `P.kDual hP`. -/
lemma kDual_rk (P : Polymatroid α) (hP : P.IsKPolymatroid k) (X : Set α) :
    (P.kDual hP).rk X = k * (X ∩ P.E).ncard + P.rk (P.E \ X) - P.r := rfl

/-- Rank formula for the `k`-dual on subsets of `P.E`. -/
lemma kDual_rk_of_subset (P : Polymatroid α) (hP : P.IsKPolymatroid k) (hX : X ⊆ P.E) :
    (P.kDual hP).rk X = k * X.ncard + P.rk (P.E \ X) - P.r := by
  rw [kDual_rk, inter_eq_self_of_subset_left hX]

/-- Subtraction-free rank identity for the `k`-dual. -/
lemma kDual_rk_add_r (P : Polymatroid α) (hP : P.IsKPolymatroid k) (X : Set α) :
    (P.kDual hP).rk X + P.r = k * (X ∩ P.E).ncard + P.rk (P.E \ X) := by
  have := r_le_mul_ncard_add_rk_sdiff hP X; rw [kDual_rk]; omega

/-- Total rank of the `k`-dual: `(P.kDual hP).r = k * P.E.ncard - P.r`. -/
lemma kDual_r (P : Polymatroid α) (hP : P.IsKPolymatroid k) :
    (P.kDual hP).r = k * P.E.ncard - P.r := by
  rw [r_def, kDual_ground, kDual_rk_of_subset P hP Subset.rfl, sdiff_self, rk_empty, add_zero]

/-- Subtraction-free total-rank identity for the `k`-dual:
`(P.kDual hP).r + P.r = k * P.E.ncard`. -/
lemma kDual_r_add_r (P : Polymatroid α) (hP : P.IsKPolymatroid k) :
    (P.kDual hP).r + P.r = k * P.E.ncard := by
  have := hP.r_le_mul_ncard; rw [kDual_r]; omega

/-- Singleton rank identity in the `k`-dual for `e ∈ P.E`. -/
lemma kDual_rk_singleton (P : Polymatroid α) (hP : P.IsKPolymatroid k) {e : α} (he : e ∈ P.E) :
    (P.kDual hP).rk {e} + P.r = k + P.rk (P.E \ {e}) := by
  rw [kDual_rk_add_r, inter_eq_self_of_subset_left (singleton_subset_iff.mpr he),
    ncard_singleton, mul_one]

/-- The `k`-dual of a `k`-polymatroid is again a `k`-polymatroid. -/
lemma kDual_isKPolymatroid (hP : P.IsKPolymatroid k) : (P.kDual hP).IsKPolymatroid k := by
  intro e he; have := P.kDual_rk_singleton hP he; have := P.rk_le_r (P.E \ {e}); omega

/-- Taking the `k`-dual twice recovers the original `k`-polymatroid. -/
@[simp] theorem kDual_kDual (P : Polymatroid α) (hP : P.IsKPolymatroid k) :
    (P.kDual hP).kDual (kDual_isKPolymatroid hP) = P := by
  refine ext rfl fun X hX ↦ ?_
  rw [kDual_ground, kDual_ground] at hX
  have h1 := (P.kDual hP).kDual_rk_add_r (kDual_isKPolymatroid hP) X
  have h2 := P.kDual_rk_add_r hP (P.E \ X)
  have h3 := P.kDual_r_add_r hP
  have hcard := ncard_sdiff_add_ncard_of_subset hX P.finite_ground
  have hmul : k * X.ncard + k * (P.E \ X).ncard = k * P.E.ncard := by
    rw [← Nat.mul_add, add_comm, hcard]
  have hsdiff : P.E \ (P.E \ X) = X := by
    ext e; simp only [mem_sdiff]; exact ⟨fun ⟨_, h⟩ ↦ by tauto, fun hx ↦ ⟨hX hx, fun h ↦ h.2 hx⟩⟩
  rw [kDual_ground, inter_eq_self_of_subset_left hX] at h1
  rw [inter_eq_self_of_subset_left (sdiff_subset : P.E \ X ⊆ P.E), hsdiff] at h2
  omega

/-- Two `k`-polymatroids have equal `k`-duals if and only if they are equal. -/
lemma kDual_eq_iff (hP : P.IsKPolymatroid k) (hQ : Q.IsKPolymatroid k) :
    P.kDual hP = Q.kDual hQ ↔ P = Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have h' : ∀ (A B : Polymatroid α) (hA : A.IsKPolymatroid k) (hB : B.IsKPolymatroid k),
      A = B → A.kDual hA = B.kDual hB := by rintro A _ hA hB rfl; rfl
  have := h' (P.kDual hP) (Q.kDual hQ) (kDual_isKPolymatroid hP) (kDual_isKPolymatroid hQ) h
  simpa only [kDual_kDual] using this

/-- `k`-duality is injective on `k`-polymatroids. -/
lemma kDual_injective (hP : P.IsKPolymatroid k) (hQ : Q.IsKPolymatroid k)
    (h : P.kDual hP = Q.kDual hQ) : P = Q := (kDual_eq_iff hP hQ).mp h

/-- The `k`-dual of the empty polymatroid is itself. -/
lemma kDual_emptyOn (α : Type*) (k : ℕ) :
    (emptyOn α).kDual (isKPolymatroid_emptyOn k) = emptyOn α :=
  ext rfl fun X hX ↦ by simp [subset_empty_iff.mp hX]

/-- The `k`-dual of `singleton e m` (for `m ≤ k`) is `singleton e (k - m)`. -/
lemma kDual_singleton (e : α) {m : ℕ} (hm : (singleton e m).IsKPolymatroid k) :
    (singleton e m).kDual hm = singleton e (k - m) := by
  refine ext rfl fun X hX ↦ ?_
  rw [kDual_ground, singleton_ground] at hX
  rcases subset_singleton_iff_eq.mp hX with rfl | rfl
  · simp
  · have hle : m ≤ k := (isKPolymatroid_singleton_iff k e m).mp hm
    have h1 := (singleton e m).kDual_rk_singleton hm (mem_singleton e)
    simp only [singleton_ground, singleton_r, sdiff_self, rk_empty, add_zero] at h1
    rw [singleton_rk_self]; omega

/-- For any finite matroid `M`, the `1`-dual of `ofMatroid M` equals `ofMatroid M✶`. -/
lemma kDual_ofMatroid (M : Matroid α) [M.Finite] :
    (ofMatroid M).kDual (ofMatroid_isKPolymatroid_one M) = ofMatroid M✶ := by
  refine ext M.dual_ground.symm fun X hX ↦ ?_
  rw [kDual_ground, ofMatroid_ground] at hX
  have h1 := (ofMatroid M).kDual_rk_add_r (ofMatroid_isKPolymatroid_one M) X
  have h2 := M.dual_rk_add_rank hX
  simp only [ofMatroid_ground, ofMatroid_rk, ofMatroid_r,
    inter_eq_self_of_subset_left hX, one_mul] at h1 ⊢
  omega

end KDual

/-! ### 2. Deletion-Contraction Swap, Minors, and Direct Sums -/

section MinorsDirectSum
variable {α β : Type*} {P Q : Polymatroid α} {k : ℕ}

/-- Deleting `D` and taking the `k`-dual equals taking the `k`-dual and contracting `D`. -/
theorem kDual_delete (P : Polymatroid α) (hP : P.IsKPolymatroid k) (D : Set α) :
    (P.delete D).kDual (hP.delete D) = (P.kDual hP).contract D := by
  refine ext (by simp) fun X hX ↦ ?_
  rw [kDual_ground, delete_ground] at hX
  have hXE : X ⊆ P.E := hX.trans sdiff_subset
  have hdisj : Disjoint X (D ∩ P.E) := disjoint_left.mpr fun _ hx hDP ↦ (hX hx).2 hDP.1
  have hu : (X ∪ D) ∩ P.E = X ∪ (D ∩ P.E) := by
    ext e; simp only [mem_inter_iff, mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun hd ↦ Or.inr ⟨hd, h2⟩),
      fun h ↦ h.elim (fun hx ↦ ⟨Or.inl hx, hXE hx⟩) (fun ⟨hd, hE⟩ ↦ ⟨Or.inr hd, hE⟩)⟩
  have hcard : ((X ∪ D) ∩ P.E).ncard = X.ncard + (D ∩ P.E).ncard := by
    rw [hu, ncard_union_eq hdisj (P.finite_ground.subset hXE)
      (P.finite_ground.subset inter_subset_right)]
  have h1 := (P.delete D).kDual_rk_add_r (hP.delete D) X
  have h2 := (P.kDual hP).contract_rk_add_rk D X
  have h3 := P.kDual_rk_add_r hP (X ∪ D)
  have h4 := P.kDual_rk_add_r hP D
  have hr : (P.delete D).r = P.rk (P.E \ D) := by
    rw [r_def, delete_ground, delete_rk_of_subset P Subset.rfl]
  have hrk1 : (P.delete D).rk ((P.E \ D) \ X) = P.rk (P.E \ (X ∪ D)) := by
    rw [delete_rk_of_subset P sdiff_subset, show (P.E \ D) \ X = P.E \ (X ∪ D) by tauto_set]
  simp only [delete_ground, inter_eq_self_of_subset_left hX, hr, hrk1] at h1
  rw [hcard, Nat.mul_add] at h3; omega

/-- Contracting `C` and taking the `k`-dual equals taking the `k`-dual and deleting `C`. -/
theorem kDual_contract (P : Polymatroid α) (hP : P.IsKPolymatroid k) (C : Set α) :
    (P.contract C).kDual (hP.contract C) = (P.kDual hP).delete C := by
  rw [← kDual_eq_iff (kDual_isKPolymatroid (hP.contract C)) ((kDual_isKPolymatroid hP).delete C),
    kDual_kDual, kDual_delete (P.kDual hP) (kDual_isKPolymatroid hP) C, kDual_kDual]

/-- Taking the `k`-dual preserves the minor relation. -/
theorem IsMinor.kDual (hQP : Q.IsMinor P) (hP : P.IsKPolymatroid k) :
    (Q.kDual (hQP.isKPolymatroid hP)).IsMinor (P.kDual hP) := by
  obtain ⟨C, D, hCE, hDE, hCD, rfl⟩ := hQP
  exact ⟨D, C, hDE, hCE, hCD.symm, by
    rw [kDual_contract (P.delete D) (hP.delete D) C, kDual_delete P hP D,
      (delete_contract_comm (P.kDual hP) hCD).symm]⟩

/-- `Q.kDual` is a minor of `P.kDual` if and only if `Q` is a minor of `P`. -/
theorem kDual_isMinor_iff (hP : P.IsKPolymatroid k) (hQ : Q.IsKPolymatroid k) :
    (Q.kDual hQ).IsMinor (P.kDual hP) ↔ Q.IsMinor P :=
  ⟨fun h ↦ by simpa only [kDual_kDual] using h.kDual (kDual_isKPolymatroid hP),
    fun h ↦ h.kDual hP⟩

/-- `k`-duality distributes over internal disjoint direct sums. -/
theorem kDual_disjointSum (P₁ P₂ : Polymatroid α) (h₁ : P₁.IsKPolymatroid k)
    (h₂ : P₂.IsKPolymatroid k) (h : Disjoint P₁.E P₂.E) :
    (P₁.disjointSum P₂ h).kDual (h₁.disjointSum h₂ h) =
      (P₁.kDual h₁).disjointSum (P₂.kDual h₂) h := by
  refine ext rfl fun X hX ↦ ?_
  rw [kDual_ground, disjointSum_ground] at hX
  have hXeq : X = (X ∩ P₁.E) ∪ (X ∩ P₂.E) := by
    ext e; simp only [mem_union, mem_inter_iff]
    exact ⟨fun he ↦ (hX he).elim (fun h1 ↦ Or.inl ⟨he, h1⟩) (fun h2 ↦ Or.inr ⟨he, h2⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hcard : X.ncard = (X ∩ P₁.E).ncard + (X ∩ P₂.E).ncard := by
    conv_lhs => rw [hXeq]
    exact ncard_union_eq (h.mono inter_subset_right inter_subset_right)
      (P₁.finite_ground.subset inter_subset_right) (P₂.finite_ground.subset inter_subset_right)
  have hs1 : ((P₁.E ∪ P₂.E) \ X) ∩ P₁.E = P₁.E \ X := by
    ext e; simp only [mem_inter_iff, mem_sdiff, mem_union]
    exact ⟨fun ⟨⟨_, hx⟩, h1⟩ ↦ ⟨h1, hx⟩, fun ⟨h1, hx⟩ ↦ ⟨⟨Or.inl h1, hx⟩, h1⟩⟩
  have hs2 : ((P₁.E ∪ P₂.E) \ X) ∩ P₂.E = P₂.E \ X := by
    ext e; simp only [mem_inter_iff, mem_sdiff, mem_union]
    exact ⟨fun ⟨⟨_, hx⟩, h2⟩ ↦ ⟨h2, hx⟩, fun ⟨h2, hx⟩ ↦ ⟨⟨Or.inr h2, hx⟩, h2⟩⟩
  have h0 := (P₁.disjointSum P₂ h).kDual_rk_add_r (h₁.disjointSum h₂ h) X
  have h1 := P₁.kDual_rk_add_r h₁ X
  have h2 := P₂.kDual_rk_add_r h₂ X
  rw [disjointSum_ground, inter_eq_self_of_subset_left hX, disjointSum_r, disjointSum_rk,
    ← P₁.rk_inter_ground ((P₁.E ∪ P₂.E) \ X), hs1,
    ← P₂.rk_inter_ground ((P₁.E ∪ P₂.E) \ X), hs2, hcard, Nat.mul_add] at h0
  change ((P₁.disjointSum P₂ h).kDual (h₁.disjointSum h₂ h)).rk X =
    (P₁.kDual h₁).rk X + (P₂.kDual h₂).rk X
  omega

/-- `k`-duality distributes over external direct sums. -/
theorem kDual_sum (P₁ : Polymatroid α) (P₂ : Polymatroid β) (h₁ : P₁.IsKPolymatroid k)
    (h₂ : P₂.IsKPolymatroid k) :
    (P₁.sum P₂).kDual (h₁.sum h₂) = (P₁.kDual h₁).sum (P₂.kDual h₂) := by
  refine ext rfl fun X hX ↦ ?_
  rw [kDual_ground, sum_ground] at hX
  let X₁ : Set α := Sum.inl ⁻¹' X; let X₂ : Set β := Sum.inr ⁻¹' X
  have hX₁ : X₁ ⊆ P₁.E := fun a ha ↦ by
    rcases hX ha with ⟨a', ha', h⟩ | ⟨_, _, h⟩
    · exact Sum.inl.inj h ▸ ha'
    · exact (Sum.inr_ne_inl h).elim
  have hX₂ : X₂ ⊆ P₂.E := fun b hb ↦ by
    rcases hX hb with ⟨_, _, h⟩ | ⟨b', hb', h⟩
    · exact (Sum.inl_ne_inr h).elim
    · exact Sum.inr.inj h ▸ hb'
  have hdisj : Disjoint (Sum.inl '' X₁) (Sum.inr '' X₂) := by
    rw [disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; exact Sum.inr_ne_inl h
  have hcard : X.ncard = X₁.ncard + X₂.ncard := by
    rw [show X = Sum.inl '' X₁ ∪ Sum.inr '' X₂ by ext (a | b) <;> simp [X₁, X₂],
      ncard_union_eq hdisj ((P₁.finite_ground.subset hX₁).image Sum.inl)
        ((P₂.finite_ground.subset hX₂).image Sum.inr),
      ncard_image_of_injective X₁ Sum.inl_injective,
      ncard_image_of_injective X₂ Sum.inr_injective]
  have hp1 : Sum.inl ⁻¹' ((Sum.inl '' P₁.E ∪ Sum.inr '' P₂.E) \ X) = P₁.E \ X₁ := by
    ext a; simp [X₁]
  have hp2 : Sum.inr ⁻¹' ((Sum.inl '' P₁.E ∪ Sum.inr '' P₂.E) \ X) = P₂.E \ X₂ := by
    ext b; simp [X₂]
  have h0 := (P₁.sum P₂).kDual_rk_add_r (h₁.sum h₂) X
  have h1' := P₁.kDual_rk_add_r h₁ X₁
  have h2' := P₂.kDual_rk_add_r h₂ X₂
  rw [sum_ground, inter_eq_self_of_subset_left hX, sum_r, sum_rk, hp1, hp2, hcard,
    Nat.mul_add] at h0
  rw [inter_eq_self_of_subset_left hX₁] at h1'
  rw [inter_eq_self_of_subset_left hX₂] at h2'
  change ((P₁.sum P₂).kDual (h₁.sum h₂)).rk X = (P₁.kDual h₁).rk X₁ + (P₂.kDual h₂).rk X₂
  omega

end MinorsDirectSum

/-! ### 3. Isomorphism Compatibility, Self-`k`-Duality, and Excluded Minors -/

section IsoSelfDual
variable {α β : Type*} {P : Polymatroid α} {Q : Polymatroid β} {k : ℕ}

/-- The isomorphism between `k`-duals induced by an isomorphism `e : P.Iso Q`. -/
def Iso.kDual (e : P.Iso Q) (hP : P.IsKPolymatroid k) :
    (P.kDual hP).Iso (Q.kDual ((e.isKPolymatroid_iff k).mp hP)) where
  toEquiv := e.toEquiv
  rk_image' := fun X hX ↦ by
    have hX' : X ⊆ P.E := hX
    have hQ : Q.IsKPolymatroid k := (e.isKPolymatroid_iff k).mp hP
    change (Q.kDual hQ).rk (e.image X) = (P.kDual hP).rk X
    have h1 := Q.kDual_rk_add_r hQ (e.image X)
    have h2 := P.kDual_rk_add_r hP X
    rw [inter_eq_self_of_subset_left (e.image_subset_ground X), e.ncard_image hX',
      ← e.image_ground, ← e.image_sdiff, e.rk_image, ← e.r_eq] at h1
    rw [inter_eq_self_of_subset_left hX'] at h2; omega

/-- The image map of `e.kDual hP` agrees with `e.image`. -/
@[simp] lemma Iso.kDual_image (e : P.Iso Q) (hP : P.IsKPolymatroid k) (X : Set α) :
    (e.kDual hP).image X = e.image X := rfl

/-- Isomorphic `k`-polymatroids have isomorphic `k`-duals. -/
lemma IsIso.kDual (h : P.IsIso Q) (hP : P.IsKPolymatroid k) :
    (P.kDual hP).IsIso (Q.kDual ((h.isKPolymatroid_iff k).mp hP)) :=
  h.map fun e ↦ e.kDual hP

/-- Two `k`-polymatroids have isomorphic `k`-duals if and only if they are isomorphic. -/
lemma isIso_kDual_iff (hP : P.IsKPolymatroid k) (hQ : Q.IsKPolymatroid k) :
    (P.kDual hP).IsIso (Q.kDual hQ) ↔ P.IsIso Q :=
  ⟨fun h ↦ by simpa only [kDual_kDual] using h.kDual (kDual_isKPolymatroid hP),
    fun h ↦ h.kDual hP⟩

/-- A polymatroid `P` is self-`k`-dual if it is a `k`-polymatroid isomorphic to its `k`-dual. -/
def IsSelfKDual (k : ℕ) (P : Polymatroid α) : Prop :=
  ∃ hP : P.IsKPolymatroid k, P.IsIso (P.kDual hP)

/-- Unfolded definition of `Polymatroid.IsSelfKDual`. -/
lemma isSelfKDual_def (k : ℕ) (P : Polymatroid α) :
    P.IsSelfKDual k ↔ ∃ hP : P.IsKPolymatroid k, P.IsIso (P.kDual hP) := Iff.rfl

/-- Characterization of `IsSelfKDual k` for a known `k`-polymatroid `P`. -/
lemma isSelfKDual_iff (hP : P.IsKPolymatroid k) : P.IsSelfKDual k ↔ P.IsIso (P.kDual hP) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hP, h⟩⟩

private lemma IsIso.isSelfKDual (h : P.IsIso Q) (hP : P.IsSelfKDual k) : Q.IsSelfKDual k := by
  obtain ⟨hPk, hself⟩ := hP
  exact ⟨(h.isKPolymatroid_iff k).mp hPk, (h.symm.trans hself).trans (h.kDual hPk)⟩

/-- Self-`k`-duality is invariant under polymatroid isomorphism. -/
lemma IsIso.isSelfKDual_iff (h : P.IsIso Q) (k : ℕ) : P.IsSelfKDual k ↔ Q.IsSelfKDual k :=
  ⟨h.isSelfKDual, h.symm.isSelfKDual⟩

/-- A polymatroid `P` is identically self-`k`-dual if it is a `k`-polymatroid equal to its
`k`-dual. -/
def IsIdenticallySelfKDual (k : ℕ) (P : Polymatroid α) : Prop :=
  ∃ hP : P.IsKPolymatroid k, P = P.kDual hP

/-- Unfolded definition of `Polymatroid.IsIdenticallySelfKDual`. -/
lemma isIdenticallySelfKDual_def (k : ℕ) (P : Polymatroid α) :
    P.IsIdenticallySelfKDual k ↔ ∃ hP : P.IsKPolymatroid k, P = P.kDual hP := Iff.rfl

/-- Characterization of `IsIdenticallySelfKDual k` for a known `k`-polymatroid `P`. -/
lemma isIdenticallySelfKDual_iff (hP : P.IsKPolymatroid k) :
    P.IsIdenticallySelfKDual k ↔ P = P.kDual hP :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hP, h⟩⟩

/-- Every identically self-`k`-dual polymatroid is self-`k`-dual. -/
lemma IsIdenticallySelfKDual.isSelfKDual (h : P.IsIdenticallySelfKDual k) : P.IsSelfKDual k := by
  obtain ⟨hP, heq⟩ := h; exact ⟨hP, heq ▸ isIso_refl P⟩

private lemma IsIso.isIdenticallySelfKDual (h : P.IsIso Q) (hP : P.IsIdenticallySelfKDual k) :
    Q.IsIdenticallySelfKDual k := by
  obtain ⟨e⟩ := h; obtain ⟨hPk, heq⟩ := hP
  have hQk : Q.IsKPolymatroid k := (e.isKPolymatroid_iff k).mp hPk
  refine ⟨hQk, ext rfl fun Y hY ↦ ?_⟩
  let X := e.symm.image Y; have himg : e.image X = Y := e.image_symm_image hY
  have h1 : Q.rk Y = P.rk X := by rw [← himg, e.rk_image]
  have h2 : (Q.kDual hQk).rk Y = (P.kDual hPk).rk X := by
    rw [← himg, ← e.kDual_image hPk X, (e.kDual hPk).rk_image]
  rw [h1, h2, ← heq]

/-- Identical self-`k`-duality is invariant under polymatroid isomorphism. -/
lemma IsIso.isIdenticallySelfKDual_iff (h : P.IsIso Q) (k : ℕ) :
    P.IsIdenticallySelfKDual k ↔ Q.IsIdenticallySelfKDual k :=
  ⟨h.isIdenticallySelfKDual, h.symm.isIdenticallySelfKDual⟩

/-- If a class `C` of polymatroids is closed under `k`-duality on `k`-polymatroids, then the
`k`-dual of any `k`-polymatroid excluded minor for `C` is also an excluded minor for `C`. -/
theorem IsExcludedMinor.kDual {C : Polymatroid α → Prop}
    (hDual : ∀ ⦃R : Polymatroid α⦄ (hR : R.IsKPolymatroid k), C R → C (R.kDual hR))
    (hP : P.IsKPolymatroid k) (hex : IsExcludedMinor C P) :
    IsExcludedMinor C (P.kDual hP) := by
  refine ⟨fun h ↦ hex.1 ?_, fun R hR hne ↦ ?_⟩
  · simpa only [kDual_kDual] using hDual (kDual_isKPolymatroid hP) h
  · have hRk : R.IsKPolymatroid k := hR.isKPolymatroid (kDual_isKPolymatroid hP)
    have hR' : (R.kDual hRk).IsMinor P := by
      simpa only [kDual_kDual] using hR.kDual (kDual_isKPolymatroid hP)
    have hne' : R.kDual hRk ≠ P := fun heq ↦ hne <| by
      rw [← R.kDual_kDual hRk]; exact (kDual_eq_iff (kDual_isKPolymatroid hRk) hP).mpr heq
    simpa only [kDual_kDual] using hDual (kDual_isKPolymatroid hRk) (hex.2 hR' hne')

end IsoSelfDual

/-! ### 4. Whittle's Uniqueness Theorem -/

section Uniqueness
variable {α : Type*}

private lemma eq_singleton_of_ground_eq {P : Polymatroid α} {e : α} (hE : P.E = {e}) :
    P = singleton e P.r :=
  ext hE fun X hX ↦ by
    rcases subset_singleton_iff_eq.mp (hE ▸ hX) with rfl | rfl
    · simp
    · rw [singleton_rk_self, ← hE, rk_ground]

private lemma pair_sdiff_left {x y : α} (hxy : x ≠ y) : ({x, y} : Set α) \ {x} = {y} := by
  ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hxy.symm⟩⟩

private lemma pair_sdiff_right {x y : α} (hxy : x ≠ y) : ({x, y} : Set α) \ {y} = {x} := by
  ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun h ↦ ⟨Or.inl h, h ▸ hxy⟩⟩

private noncomputable def twoElem (x y : α) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : Polymatroid α := by
  classical
  exact ofSetRank {x, y} ((finite_singleton y).insert x)
    (fun X ↦ if y ∈ X then m₂ else if x ∈ X then m₁ else 0) (by simp)
    (fun X Y hXY _ ↦ by
      by_cases hyX : y ∈ X <;> by_cases hxX : x ∈ X <;>
        by_cases hyY : y ∈ Y <;> by_cases hxY : x ∈ Y <;>
        simp only [hyX, hxX, hyY, hxY, ↓reduceIte]
      all_goals first | omega | exact (hyY (hXY hyX)).elim | exact (hxY (hXY hxX)).elim)
    (fun X Y _ _ ↦ by
      by_cases hyX : y ∈ X <;> by_cases hxX : x ∈ X <;>
        by_cases hyY : y ∈ Y <;> by_cases hxY : x ∈ Y <;>
        simp only [hyX, hxX, hyY, hxY, mem_inter_iff, mem_union, and_true, and_false,
          or_true, or_false, ↓reduceIte]
      all_goals omega)

private lemma twoElem_ground (x y : α) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    (twoElem x y hm).E = {x, y} := rfl

private lemma twoElem_rk_of_mem_right {x y : α} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {X : Set α}
    (hy : y ∈ X) : (twoElem x y hm).rk X = m₂ := by classical simp [twoElem, hy]

private lemma twoElem_rk_of_mem_left {x y : α} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {X : Set α}
    (hx : x ∈ X) (hy : y ∉ X) : (twoElem x y hm).rk X = m₁ := by classical simp [twoElem, hx, hy]

private lemma twoElem_isKPolymatroid (x y : α) {k m₁ m₂ : ℕ} (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ k) :
    (twoElem x y hm₁).IsKPolymatroid k := by
  classical intro e _; simp only [twoElem, ofSetRank_rk]; split_ifs <;> omega

private lemma twoElem_delete_right {x y : α} (hxy : x ≠ y) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    (twoElem x y hm).delete {y} = singleton x m₁ := by
  have hE : ((twoElem x y hm).delete {y}).E = {x} := by
    rw [delete_ground, twoElem_ground, pair_sdiff_right hxy]
  rw [eq_singleton_of_ground_eq hE, r_def, hE,
    delete_rk_of_subset _ (by rw [twoElem_ground, pair_sdiff_right hxy]),
    twoElem_rk_of_mem_left hm (mem_singleton x) (mt mem_singleton_iff.mp hxy.symm)]

private lemma twoElem_delete_left {x y : α} (hxy : x ≠ y) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    (twoElem x y hm).delete {x} = singleton y m₂ := by
  have hE : ((twoElem x y hm).delete {x}).E = {y} := by
    rw [delete_ground, twoElem_ground, pair_sdiff_left hxy]
  rw [eq_singleton_of_ground_eq hE, r_def, hE,
    delete_rk_of_subset _ (by rw [twoElem_ground, pair_sdiff_left hxy]),
    twoElem_rk_of_mem_right hm (mem_singleton y)]

private lemma twoElem_contract_right {x y : α} (hxy : x ≠ y) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    (twoElem x y hm).contract {y} = singleton x 0 := by
  have hE : ((twoElem x y hm).contract {y}).E = {x} := by
    rw [contract_ground, twoElem_ground, pair_sdiff_right hxy]
  rw [eq_singleton_of_ground_eq hE, r_def, hE, contract_rk,
    twoElem_rk_of_mem_right hm (Or.inr (mem_singleton y)),
    twoElem_rk_of_mem_right hm (mem_singleton y), Nat.sub_self]

private lemma twoElem_contract_left {x y : α} (hxy : x ≠ y) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    (twoElem x y hm).contract {x} = singleton y (m₂ - m₁) := by
  have hE : ((twoElem x y hm).contract {x}).E = {y} := by
    rw [contract_ground, twoElem_ground, pair_sdiff_left hxy]
  rw [eq_singleton_of_ground_eq hE, r_def, hE, contract_rk,
    twoElem_rk_of_mem_right hm (Or.inl (mem_singleton y)),
    twoElem_rk_of_mem_left hm (mem_singleton x) (mt mem_singleton_iff.mp hxy.symm)]

private lemma contract_singleton_r_add_rk (P : Polymatroid α) {e : α} (he : e ∈ P.E) :
    (P.contract {e}).r + P.rk {e} = P.r := by
  have h := P.contract_rk_add_rk {e} (P.E \ {e})
  have hunion : (P.E \ {e}) ∪ {e} = P.E := by
    ext x; simp only [mem_union, mem_sdiff, mem_singleton_iff]
    exact ⟨fun h ↦ h.elim And.left (fun hx ↦ hx ▸ he), fun hx ↦ by tauto⟩
  rwa [hunion, rk_ground, ← contract_ground P {e}, rk_ground] at h

private lemma kDual_unique_singleton [Nontrivial α] {k : ℕ}
    (D : ∀ (P : Polymatroid α), P.IsKPolymatroid k → Polymatroid α)
    (hE : ∀ (P : Polymatroid α) (hP : P.IsKPolymatroid k), (D P hP).E = P.E)
    (hK : ∀ (P : Polymatroid α) (hP : P.IsKPolymatroid k), (D P hP).IsKPolymatroid k)
    (hInv : ∀ (P : Polymatroid α) (hP : P.IsKPolymatroid k), D (D P hP) (hK P hP) = P)
    (hDel : ∀ (P : Polymatroid α) (hP : P.IsKPolymatroid k) (e : α), e ∈ P.E →
      D (P.delete {e}) (hP.delete {e}) = (D P hP).contract {e})
    (hCon : ∀ (P : Polymatroid α) (hP : P.IsKPolymatroid k) (e : α), e ∈ P.E →
      D (P.contract {e}) (hP.contract {e}) = (D P hP).delete {e})
    (y : α) (m : ℕ) (hm : m ≤ k) :
    D (singleton y m) ((isKPolymatroid_singleton_iff k y m).mpr hm) = singleton y (k - m) := by
  have hcongr : ∀ {P₁ P₂ : Polymatroid α} (h₁ : P₁.IsKPolymatroid k) (h₂ : P₂.IsKPolymatroid k),
      P₁ = P₂ → D P₁ h₁ = D P₂ h₂ := by rintro P₁ _ h₁ h₂ rfl; rfl
  let f : α → ℕ → ℕ := fun x n ↦
    if hn : n ≤ k then (D (singleton x n) ((isKPolymatroid_singleton_iff k x n).mpr hn)).r else 0
  have hf_def : ∀ (x : α) (n : ℕ) (hn : n ≤ k),
      f x n = (D (singleton x n) ((isKPolymatroid_singleton_iff k x n).mpr hn)).r :=
    fun x n hn ↦ by simp [f, hn]
  have hf_eq : ∀ (x : α) (n : ℕ) (hn : n ≤ k),
      D (singleton x n) ((isKPolymatroid_singleton_iff k x n).mpr hn) = singleton x (f x n) :=
    fun x n hn ↦ (hf_def x n hn).symm ▸ eq_singleton_of_ground_eq (hE (singleton x n) _)
  have hf_le : ∀ (x : α) (n : ℕ), n ≤ k → f x n ≤ k := fun x n hn ↦ by
    have := hK (singleton x n) ((isKPolymatroid_singleton_iff k x n).mpr hn)
    rwa [hf_eq x n hn, isKPolymatroid_singleton_iff] at this
  have hf_inv : ∀ (x : α) (n : ℕ), n ≤ k → f x (f x n) = n := fun x n hn ↦ by
    have h1 := hInv (singleton x n) ((isKPolymatroid_singleton_iff k x n).mpr hn)
    have h2 := hcongr (hK (singleton x n) ((isKPolymatroid_singleton_iff k x n).mpr hn))
      ((isKPolymatroid_singleton_iff k x (f x n)).mpr (hf_le x n hn)) (hf_eq x n hn)
    have h3 : singleton x (f x (f x n)) = singleton x n := by
      rw [← hf_eq x (f x n) (hf_le x n hn), ← h2, h1]
    simpa only [singleton_r] using congr_arg Polymatroid.r h3
  have htwo : ∀ (x z : α), x ≠ z → ∀ (m₁ m₂ : ℕ), m₁ ≤ m₂ → m₂ ≤ k →
      f x m₁ + f z (m₂ - m₁) = f x 0 + f z m₂ ∧ f x m₁ ≤ f x 0 := by
    intro x z hxz m₁ m₂ hm₁ hm₂
    let T := twoElem x z hm₁
    have hT : T.IsKPolymatroid k := twoElem_isKPolymatroid x z hm₁ hm₂
    let Q := D T hT; have hQE : Q.E = {x, z} := hE T hT
    have hxE : x ∈ T.E := mem_insert x {z}
    have hzE : z ∈ T.E := mem_insert_of_mem x (mem_singleton z)
    have hQcx : (Q.contract {x}).r = f z m₂ := by
      rw [← hDel T hT x hxE, hf_def z m₂ hm₂]
      exact congr_arg Polymatroid.r (hcongr (hT.delete {x}) _ (twoElem_delete_left hxz hm₁))
    have hQcz : (Q.contract {z}).r = f x m₁ := by
      rw [← hDel T hT z hzE, hf_def x m₁ (hm₁.trans hm₂)]
      exact congr_arg Polymatroid.r (hcongr (hT.delete {z}) _ (twoElem_delete_right hxz hm₁))
    have hQdx : Q.rk {z} = f z (m₂ - m₁) := by
      have hd : (Q.delete {x}).r = Q.rk {z} := by
        rw [r_def, delete_ground, hQE, pair_sdiff_left hxz,
          delete_rk_of_subset Q (by rw [hQE, pair_sdiff_left hxz])]
      rw [← hd, ← hCon T hT x hxE, hf_def z (m₂ - m₁) (by omega)]
      exact congr_arg Polymatroid.r (hcongr (hT.contract {x}) _ (twoElem_contract_left hxz hm₁))
    have hQdz : Q.rk {x} = f x 0 := by
      have hd : (Q.delete {z}).r = Q.rk {x} := by
        rw [r_def, delete_ground, hQE, pair_sdiff_right hxz,
          delete_rk_of_subset Q (by rw [hQE, pair_sdiff_right hxz])]
      rw [← hd, ← hCon T hT z hzE, hf_def x 0 (Nat.zero_le k)]
      exact congr_arg Polymatroid.r (hcongr (hT.contract {z}) _ (twoElem_contract_right hxz hm₁))
    have haddx := contract_singleton_r_add_rk Q (hQE.symm ▸ mem_insert x {z})
    have haddz := contract_singleton_r_add_rk Q (hQE.symm ▸ mem_insert_of_mem x (mem_singleton z))
    have hsubadd : Q.r ≤ Q.rk {x} + Q.rk {z} := by
      rw [r_def, hQE, show ({x, z} : Set α) = {x} ∪ {z} from rfl]; exact Q.rk_union_le_add {x} {z}
    omega
  rw [hf_eq y m hm]; congr 1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := hf_le y m hm; omega
  · have hf0 : ∀ x : α, f x 0 = k := fun x ↦ by
      obtain ⟨z, hzx⟩ := exists_ne x
      have hle := (htwo x z hzx.symm (f x k) k (hf_le x k le_rfl) le_rfl).2
      rw [hf_inv x k le_rfl] at hle; have := hf_le x 0 (Nat.zero_le k); omega
    have hfk : ∀ x : α, f x k = 0 := fun x ↦ by
      have := hf_inv x 0 (Nat.zero_le k); rwa [hf0 x] at this
    let g : α → ℕ → ℕ := fun x n ↦ k - f x n
    have hg_add : ∀ (x z : α), x ≠ z → ∀ (m₁ m₂ : ℕ), m₁ ≤ m₂ → m₂ ≤ k →
        g z m₂ = g x m₁ + g z (m₂ - m₁) := fun x z hxz m₁ m₂ hm₁ hm₂ ↦ by
      have := (htwo x z hxz m₁ m₂ hm₁ hm₂).1; have := hf0 x
      have := hf_le x m₁ (hm₁.trans hm₂); have := hf_le z (m₂ - m₁) (by omega)
      have := hf_le z m₂ hm₂; dsimp only [g]; omega
    have hg_indep : ∀ (x z : α), x ≠ z → ∀ n ≤ k, g z n = g x n := fun x z hxz n hn ↦ by
      have h1 := hg_add x z hxz n n le_rfl hn
      have h0 : g z 0 = 0 := by dsimp only [g]; rw [hf0 z]; omega
      simpa only [Nat.sub_self, h0, add_zero] using h1
    have hg_mul : ∀ n ≤ k, g y n = n * g y 1 := by
      intro n
      induction n with
      | zero => intro _; dsimp only [g]; rw [hf0 y]; simp
      | succ n ih =>
        intro hn; obtain ⟨x, hxy⟩ := exists_ne y
        have h1 := hg_add x y hxy 1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) hn
        rw [Nat.succ_sub_one, ← hg_indep x y hxy 1 hk, ih (Nat.le_of_succ_le hn)] at h1
        rw [h1, add_mul, one_mul, add_comm]
    have hgk : g y k = k := by dsimp only [g]; rw [hfk y]; omega
    have hg1 : g y 1 = 1 := Nat.eq_of_mul_eq_mul_left hk <| by
      simpa using (hg_mul k le_rfl).symm.trans hgk
    have hgm : g y m = m := by rw [hg_mul m hm, hg1, mul_one]
    have := hf_le y m hm; dsimp only [g] at hgm; omega

/-- **Whittle's uniqueness theorem**: on any nontrivial ground type `α`, `k`-duality is the unique
involution on `k`-polymatroids preserving the ground set and `IsKPolymatroid k` that swaps
single-element deletion and contraction (the dual identity `D (P.contract {e}) = (D P).delete {e}`
follows automatically from involutivity). -/
theorem kDual_unique [Nontrivial α] {k : ℕ}
    (D : ∀ (P : Polymatroid α), P.IsKPolymatroid k → Polymatroid α)
    (hE : ∀ (P : Polymatroid α) (hP : P.IsKPolymatroid k), (D P hP).E = P.E)
    (hK : ∀ (P : Polymatroid α) (hP : P.IsKPolymatroid k), (D P hP).IsKPolymatroid k)
    (hInv : ∀ (P : Polymatroid α) (hP : P.IsKPolymatroid k), D (D P hP) (hK P hP) = P)
    (hDel : ∀ (P : Polymatroid α) (hP : P.IsKPolymatroid k) (e : α), e ∈ P.E →
      D (P.delete {e}) (hP.delete {e}) = (D P hP).contract {e})
    (P : Polymatroid α) (hP : P.IsKPolymatroid k) :
    D P hP = P.kDual hP := by
  have hcongr : ∀ {P₁ P₂ : Polymatroid α} (h₁ : P₁.IsKPolymatroid k) (h₂ : P₂.IsKPolymatroid k),
      P₁ = P₂ → D P₁ h₁ = D P₂ h₂ := by rintro P₁ _ h₁ h₂ rfl; rfl
  have hcongrK : ∀ {P₁ P₂ : Polymatroid α} (h₁ : P₁.IsKPolymatroid k) (h₂ : P₂.IsKPolymatroid k),
      P₁ = P₂ → P₁.kDual h₁ = P₂.kDual h₂ := by rintro P₁ _ h₁ h₂ rfl; rfl
  have hCon : ∀ (R : Polymatroid α) (hR : R.IsKPolymatroid k) (e : α), e ∈ R.E →
      D (R.contract {e}) (hR.contract {e}) = (D R hR).delete {e} := fun R hR e he ↦ by
    have hQ := hK R hR
    have h1 : D ((D R hR).delete {e}) (hQ.delete {e}) = R.contract {e} := by
      rw [hDel (D R hR) hQ e ((hE R hR).symm ▸ he), hInv R hR]
    exact (hcongr (hR.contract {e}) (hK _ (hQ.delete {e})) h1.symm).trans
      (hInv ((D R hR).delete {e}) (hQ.delete {e}))
  suffices ∀ n : ℕ, ∀ (R : Polymatroid α) (hR : R.IsKPolymatroid k), R.E.ncard = n →
      D R hR = R.kDual hR from this P.E.ncard P hP rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hR hcard
    rcases n with _ | _ | n'
    · have hEmpty : R.E = ∅ := (ncard_eq_zero R.finite_ground).mp hcard
      refine ext (hE R hR) fun X hX ↦ ?_
      rw [hE R hR, hEmpty] at hX; rw [subset_empty_iff.mp hX, rk_empty, rk_empty]
    · obtain ⟨e, he⟩ := ncard_eq_one.mp hcard
      have hRs : R = singleton e R.r := eq_singleton_of_ground_eq he
      have hrle : R.r ≤ k := by
        have := hR e (he.symm ▸ mem_singleton e); rwa [← he, rk_ground] at this
      have hsing : (singleton e R.r).IsKPolymatroid k :=
        (isKPolymatroid_singleton_iff k e R.r).mpr hrle
      rw [hcongr hR hsing hRs, kDual_unique_singleton D hE hK hInv hDel hCon e R.r hrle,
        ← kDual_singleton e hsing, ← hcongrK hR hsing hRs]
    · have hproper : ∀ X ⊆ R.E, X ≠ R.E → (D R hR).rk X = (R.kDual hR).rk X := by
        intro X hXE hXne
        obtain ⟨e, heR, heX⟩ : ∃ e ∈ R.E, e ∉ X := by
          by_contra hall; push Not at hall; exact hXne (Subset.antisymm hXE hall)
        have hXsub : X ⊆ R.E \ {e} := fun x hx ↦ ⟨hXE hx, fun hxe ↦ heX (hxe ▸ hx)⟩
        have hcard' : (R.contract {e}).E.ncard < n' + 2 := by
          rw [contract_ground, ncard_sdiff_singleton_of_mem heR, hcard]; omega
        have hih := ih _ hcard' (R.contract {e}) (hR.contract {e}) rfl
        rw [hCon R hR e heR, kDual_contract R hR {e}] at hih
        have h1 := delete_rk_of_subset (D R hR) (hE R hR ▸ hXsub)
        have h2 := delete_rk_of_subset (R.kDual hR) hXsub
        rw [← h1, ← h2, hih]
      refine ext (hE R hR) fun X hX ↦ ?_
      rw [hE R hR] at hX
      by_cases hXeq : X = R.E
      · subst hXeq
        obtain ⟨e, heR⟩ : R.E.Nonempty := (ncard_pos R.finite_ground).mp (by omega)
        have hsing : (D R hR).rk {e} = (R.kDual hR).rk {e} :=
          hproper {e} (singleton_subset_iff.mpr heR) fun heq ↦ by
            rw [← heq, ncard_singleton] at hcard; omega
        have hcard' : (R.delete {e}).E.ncard < n' + 2 := by
          rw [delete_ground, ncard_sdiff_singleton_of_mem heR, hcard]; omega
        have hih := ih _ hcard' (R.delete {e}) (hR.delete {e}) rfl
        rw [hDel R hR e heR, kDual_delete R hR {e}] at hih
        have h1 := contract_singleton_r_add_rk (D R hR) ((hE R hR).symm ▸ heR)
        have h2 := contract_singleton_r_add_rk (R.kDual hR) heR
        have h3 : (D R hR).r = (R.kDual hR).r := by rw [← h1, ← h2, hih, hsing]
        simpa only [r_def, hE R hR, kDual_ground] using h3
      · exact hproper X hX hXeq

end Uniqueness

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-vacuity witness for `IsIdenticallySelfKDual` on any nontrivial carrier `α` and any `k`:
`uniformOn {a, b} _ k k` is identically self-`k`-dual. -/
theorem exists_isIdenticallySelfKDual (α : Type*) [Nontrivial α] (k : ℕ) :
    ∃ P : Polymatroid α, P.E.Nonempty ∧ P.IsIdenticallySelfKDual k := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hfin : ({a, b} : Set α).Finite := (finite_singleton b).insert a
  let P : Polymatroid α := uniformOn {a, b} hfin k k
  have hP : P.IsKPolymatroid k := uniformOn_isKPolymatroid {a, b} hfin k k
  refine ⟨P, ⟨a, mem_insert a {b}⟩, hP, ext rfl fun X hX ↦ ?_⟩
  have hX' : X ⊆ ({a, b} : Set α) := hX
  have hcard : ({a, b} : Set α).ncard = 2 := ncard_pair hab
  have hPr : P.r = k := by
    rw [uniformOn_r, hcard, min_eq_right (Nat.le_mul_of_pos_right k (by omega))]
  have h1 := P.kDual_rk_add_r hP X
  rw [uniformOn_ground, inter_eq_self_of_subset_left hX', hPr,
    uniformOn_rk_of_subset hfin k k sdiff_subset] at h1
  rw [uniformOn_rk_of_subset hfin k k hX']
  have hXcard : X.ncard ≤ 2 := hcard ▸ ncard_le_ncard hX' hfin
  have hSdiff : ({a, b} \ X).ncard + X.ncard = 2 :=
    hcard ▸ ncard_sdiff_add_ncard_of_subset hX' hfin
  rcases (by omega : X.ncard = 0 ∨ X.ncard = 1 ∨ X.ncard = 2) with hc | hc | hc
  · rw [hc, show ({a, b} \ X).ncard = 2 by omega, mul_zero,
      min_eq_right (Nat.le_mul_of_pos_right k (by omega))] at h1
    rw [hc, mul_zero, min_eq_left (Nat.zero_le k)]; omega
  · rw [hc, show ({a, b} \ X).ncard = 1 by omega, mul_one, min_self] at h1
    rw [hc, mul_one, min_self]; omega
  · rw [hc, show ({a, b} \ X).ncard = 0 by omega, mul_zero, min_eq_left (Nat.zero_le k)] at h1
    rw [hc, min_eq_right (Nat.le_mul_of_pos_right k (by omega))]; omega

/-- Non-vacuity witness for `IsSelfKDual` on any nontrivial carrier `α` and any `k`. -/
theorem exists_isSelfKDual (α : Type*) [Nontrivial α] (k : ℕ) :
    ∃ P : Polymatroid α, P.E.Nonempty ∧ P.IsSelfKDual k :=
  let ⟨P, hne, hident⟩ := exists_isIdenticallySelfKDual α k; ⟨P, hne, hident.isSelfKDual⟩

/-- Non-tautology witness for `IsSelfKDual` among `k`-polymatroids when `0 < k`. -/
theorem exists_isKPolymatroid_not_isSelfKDual (α : Type*) [Nontrivial α] {k : ℕ} (hk : 0 < k) :
    ∃ P : Polymatroid α, P.E.Nonempty ∧ P.IsKPolymatroid k ∧ ¬ P.IsSelfKDual k := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  have hP : (singleton a k).IsKPolymatroid k := (isKPolymatroid_singleton_iff k a k).mpr le_rfl
  refine ⟨singleton a k, ⟨a, mem_singleton a⟩, hP, fun hself ↦ ?_⟩
  have hr := ((isSelfKDual_iff hP).mp hself).r_eq
  rw [kDual_singleton, Nat.sub_self, singleton_r, singleton_r] at hr; omega

/-- Non-tautology witness for `IsSelfKDual` on any nontrivial carrier `α` and any `k`. -/
theorem exists_not_isSelfKDual (α : Type*) [Nontrivial α] (k : ℕ) :
    ∃ P : Polymatroid α, P.E.Nonempty ∧ ¬ P.IsSelfKDual k := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  exact ⟨singleton a (k + 1), ⟨a, mem_singleton a⟩,
    fun ⟨hP, _⟩ ↦ by rw [isKPolymatroid_singleton_iff] at hP; omega⟩

/-- Non-tautology witness for `IsIdenticallySelfKDual` on any nontrivial carrier `α` and any `k`. -/
theorem exists_not_isIdenticallySelfKDual (α : Type*) [Nontrivial α] (k : ℕ) :
    ∃ P : Polymatroid α, P.E.Nonempty ∧ ¬ P.IsIdenticallySelfKDual k :=
  let ⟨P, hne, hnot⟩ := exists_not_isSelfKDual α k; ⟨P, hne, fun h ↦ hnot h.isSelfKDual⟩

/-- Witness separating `IsSelfKDual k` from `IsIdenticallySelfKDual k` on any nontrivial carrier
`α` for `0 < k`. -/
theorem exists_isSelfKDual_not_isIdenticallySelfKDual (α : Type*) [Nontrivial α]
    {k : ℕ} (hk : 0 < k) :
    ∃ P : Polymatroid α, P.E.Nonempty ∧ P.IsSelfKDual k ∧ ¬ P.IsIdenticallySelfKDual k := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hdisj : Disjoint (singleton a 0).E (singleton b k).E := disjoint_singleton.mpr hab
  have hdisj' : Disjoint (singleton a k).E (singleton b 0).E := disjoint_singleton.mpr hab
  let P : Polymatroid α := (singleton a 0).disjointSum (singleton b k) hdisj
  let Q : Polymatroid α := (singleton a k).disjointSum (singleton b 0) hdisj'
  have h0 : (singleton a 0).IsKPolymatroid k :=
    (isKPolymatroid_singleton_iff k a 0).mpr (Nat.zero_le k)
  have hk' : (singleton b k).IsKPolymatroid k := (isKPolymatroid_singleton_iff k b k).mpr le_rfl
  have hP : P.IsKPolymatroid k := h0.disjointSum hk' hdisj
  have hdual : P.kDual hP = Q := by
    have hsum := kDual_disjointSum (singleton a 0) (singleton b k) h0 hk' hdisj
    refine ext rfl fun X _ ↦ ?_
    have h1 := congr_arg (fun R : Polymatroid α ↦ R.rk X) hsum
    change (P.kDual hP).rk X = ((singleton a 0).kDual h0).rk X + ((singleton b k).kDual hk').rk X
      at h1
    rwa [kDual_singleton a h0, kDual_singleton b hk', Nat.sub_zero, Nat.sub_self] at h1
  refine ⟨P, ⟨a, Or.inl (mem_singleton a)⟩, ⟨hP, ⟨?_⟩⟩, fun ⟨_, heq⟩ ↦ ?_⟩
  · rw [hdual]
    refine Iso.ofEquiv (Equiv.swap a b) ?_ fun X _ ↦ ?_
    · ext x; simp only [P, Q, disjointSum_ground, singleton_ground, mem_image, mem_union,
        mem_singleton_iff]
      exact ⟨fun ⟨y, hy, h⟩ ↦ hy.elim (fun h1 ↦ Or.inr (h ▸ h1 ▸ Equiv.swap_apply_left a b))
          (fun h2 ↦ Or.inl (h ▸ h2 ▸ Equiv.swap_apply_right a b)),
        fun h ↦ h.elim (fun h1 ↦ ⟨b, Or.inr rfl, h1 ▸ Equiv.swap_apply_right a b⟩)
          (fun h2 ↦ ⟨a, Or.inl rfl, h2 ▸ Equiv.swap_apply_left a b⟩)⟩
    · have ha : a ∈ Equiv.swap a b '' X ↔ b ∈ X :=
        ⟨fun ⟨_, hx, h⟩ ↦ (Equiv.swap a b).injective (h.trans (Equiv.swap_apply_right a b).symm) ▸
          hx, fun hb ↦ ⟨b, hb, Equiv.swap_apply_right a b⟩⟩
      have hb : b ∈ Equiv.swap a b '' X ↔ a ∈ X :=
        ⟨fun ⟨_, hx, h⟩ ↦ (Equiv.swap a b).injective (h.trans (Equiv.swap_apply_left a b).symm) ▸
          hx, fun ha' ↦ ⟨a, ha', Equiv.swap_apply_left a b⟩⟩
      change (singleton a k).rk (Equiv.swap a b '' X) + (singleton b 0).rk (Equiv.swap a b '' X) =
        (singleton a 0).rk X + (singleton b k).rk X
      by_cases hbX : b ∈ X <;> by_cases haX : a ∈ X
      · rw [singleton_rk_of_mem (ha.mpr hbX), singleton_rk_of_mem (hb.mpr haX),
          singleton_rk_of_mem haX, singleton_rk_of_mem hbX, add_comm]
      · rw [singleton_rk_of_mem (ha.mpr hbX), singleton_rk_of_notMem (mt hb.mp haX),
          singleton_rk_of_notMem haX, singleton_rk_of_mem hbX, add_comm]
      · rw [singleton_rk_of_notMem (mt ha.mp hbX), singleton_rk_of_mem (hb.mpr haX),
          singleton_rk_of_mem haX, singleton_rk_of_notMem hbX]
      · rw [singleton_rk_of_notMem (mt ha.mp hbX), singleton_rk_of_notMem (mt hb.mp haX),
          singleton_rk_of_notMem haX, singleton_rk_of_notMem hbX]
  · have h1 := congr_arg (fun R : Polymatroid α ↦ R.rk {a}) (heq.trans hdual)
    change (singleton a 0).rk {a} + (singleton b k).rk {a} =
      (singleton a k).rk {a} + (singleton b 0).rk {a} at h1
    rw [singleton_rk_self, singleton_rk_self,
      singleton_rk_of_notMem (mt mem_singleton_iff.mp hab.symm),
      singleton_rk_of_notMem (mt mem_singleton_iff.mp hab.symm)] at h1
    omega

end Witnesses

end Polymatroid
