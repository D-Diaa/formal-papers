module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic

import Mathlib.Tactic.FinCases

/-!
# Combinatorial Discrete Morse Matchings and Kozlov's Acyclicity Theorem

Combinatorial foundations of Forman–Kozlov discrete Morse theory on binary incidence relations and
graded families: boundary and coboundary sets, coboundary degrees, free/flat/internal elements,
left-unique versus full Kozlov partial matchings, the matched/critical partition and matching
equivalence `downSet M ≃ upSet M`, Morse cycles, the induced pair relation `pairRel`, Kozlov's
topological-ordering theorem, homogeneous graded matchings with lifting and consecutive-degree
unions, and explicit finite positive and sharpness witnesses on `Fin 4` and `Fin 3`.

## Main declarations

- `DiscreteMorse.boundarySetOf`, `DiscreteMorse.coboundarySetOf`, `DiscreteMorse.boundarySet`,
  `DiscreteMorse.coboundarySet`, `DiscreteMorse.degree`, `DiscreteMorse.IsFree`,
  `DiscreteMorse.IsFlat`, `DiscreteMorse.IsInternal`.
- `DiscreteMorse.IsLeftMatching`, `DiscreteMorse.IsMatching`, `DiscreteMorse.downSet`,
  `DiscreteMorse.upSet`, `DiscreteMorse.criticalSet`, `DiscreteMorse.matchingEquiv`,
  `DiscreteMorse.IsMatching.card_criticalSet_add_two_mul_card`.
- `DiscreteMorse.IsMorseCycle`, `DiscreteMorse.IsAcyclic`, `DiscreteMorse.pairRel`,
  `DiscreteMorse.isAcyclic_iff_not_transGen_pairRel`, `DiscreteMorse.isAcyclic_iff_exists_list`.
- `DiscreteMorse.IsHomogeneousMatching`, `DiscreteMorse.gradedRel`, `DiscreteMorse.liftMatching`,
  `DiscreteMorse.isMatching_liftMatching_iff`, `DiscreteMorse.isAcyclic_liftMatching_iff`,
  `DiscreteMorse.isMatching_and_isAcyclic_liftMatching_union_iff`.
- `DiscreteMorse.acyclicWitnessMatching`, `DiscreteMorse.cycleWitnessMatching`,
  `DiscreteMorse.leftOnlyCollisionMatching`, `DiscreteMorse.chainOverlapMatching`.
-/

public section

namespace DiscreteMorse

/-! ### 1. Incidence, boundary and coboundary sets, degrees, and free/flat/internal elements -/

section Incidence

variable {α γ : Type*}

/-- Set-valued boundary `{x ∈ S | r x y}` of `y` in `S`. -/
def boundarySetOf (r : α → γ → Prop) (S : Set α) (y : γ) : Set α := {x ∈ S | r x y}

theorem boundarySetOf_def (r : α → γ → Prop) (S : Set α) (y : γ) :
    boundarySetOf r S y = {x ∈ S | r x y} := by rfl

@[simp, grind =] theorem mem_boundarySetOf_iff {r : α → γ → Prop} {S : Set α} {y : γ} {x : α} :
    x ∈ boundarySetOf r S y ↔ x ∈ S ∧ r x y := by rfl

/-- Set-valued coboundary `{y ∈ T | r x y}` of `x` in `T`. -/
def coboundarySetOf (r : α → γ → Prop) (T : Set γ) (x : α) : Set γ := {y ∈ T | r x y}

theorem coboundarySetOf_def (r : α → γ → Prop) (T : Set γ) (x : α) :
    coboundarySetOf r T x = {y ∈ T | r x y} := by rfl

@[simp, grind =] theorem mem_coboundarySetOf_iff {r : α → γ → Prop} {T : Set γ} {x : α} {y : γ} :
    y ∈ coboundarySetOf r T x ↔ y ∈ T ∧ r x y := by rfl

/-- Finite boundary set of `y` in `S` with respect to `r`: elements `x ∈ S` with `r x y`. -/
noncomputable def boundarySet (r : α → γ → Prop) (S : Finset α) (y : γ) : Finset α :=
  @Finset.filter α (fun x ↦ r x y) (Classical.decPred _) S

theorem boundarySet_def (r : α → γ → Prop) (S : Finset α) (y : γ) :
    boundarySet r S y = @Finset.filter α (fun x ↦ r x y) (Classical.decPred _) S := by rfl

@[simp, grind =] theorem mem_boundarySet_iff {r : α → γ → Prop} {S : Finset α} {y : γ} {x : α} :
    x ∈ boundarySet r S y ↔ x ∈ S ∧ r x y := by
  rw [boundarySet_def, @Finset.mem_filter _ _ (Classical.decPred _)]

@[simp] theorem coe_boundarySet (r : α → γ → Prop) (S : Finset α) (y : γ) :
    (boundarySet r S y : Set α) = boundarySetOf r (S : Set α) y := by ext x; simp

theorem boundarySet_subset (r : α → γ → Prop) (S : Finset α) (y : γ) :
    boundarySet r S y ⊆ S := fun _ hx ↦ (mem_boundarySet_iff.mp hx).1

/-- Finite coboundary set of `x` in `T` with respect to `r`: elements `y ∈ T` with `r x y`. -/
noncomputable def coboundarySet (r : α → γ → Prop) (T : Finset γ) (x : α) : Finset γ :=
  @Finset.filter γ (fun y ↦ r x y) (Classical.decPred _) T

theorem coboundarySet_def (r : α → γ → Prop) (T : Finset γ) (x : α) :
    coboundarySet r T x = @Finset.filter γ (fun y ↦ r x y) (Classical.decPred _) T := by rfl

@[simp, grind =] theorem mem_coboundarySet_iff {r : α → γ → Prop} {T : Finset γ} {x : α} {y : γ} :
    y ∈ coboundarySet r T x ↔ y ∈ T ∧ r x y := by
  rw [coboundarySet_def, @Finset.mem_filter _ _ (Classical.decPred _)]

@[simp] theorem coe_coboundarySet (r : α → γ → Prop) (T : Finset γ) (x : α) :
    (coboundarySet r T x : Set γ) = coboundarySetOf r (T : Set γ) x := by ext y; simp

theorem coboundarySet_subset (r : α → γ → Prop) (T : Finset γ) (x : α) :
    coboundarySet r T x ⊆ T := fun _ hy ↦ (mem_coboundarySet_iff.mp hy).1

/-- Coboundary degree `#(coboundarySet r T x)` of `x` in `T`. -/
noncomputable def degree (r : α → γ → Prop) (T : Finset γ) (x : α) : ℕ :=
  (coboundarySet r T x).card

theorem degree_def (r : α → γ → Prop) (T : Finset γ) (x : α) :
    degree r T x = (coboundarySet r T x).card := by rfl

theorem degree_eq_zero_iff {r : α → γ → Prop} {T : Finset γ} {x : α} :
    degree r T x = 0 ↔ ∀ y ∈ T, ¬ r x y := by
  rw [degree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; simp

/-- `x` is free in `T` with respect to `r` if `degree r T x = 1`. -/
def IsFree (r : α → γ → Prop) (T : Finset γ) (x : α) : Prop := degree r T x = 1

theorem isFree_def (r : α → γ → Prop) (T : Finset γ) (x : α) :
    IsFree r T x ↔ degree r T x = 1 := by rfl

@[simp, grind =] theorem isFree_iff {r : α → γ → Prop} {T : Finset γ} {x : α} :
    IsFree r T x ↔ degree r T x = 1 := by rfl

/-- `x` is free in `T` iff there exists a unique `y ∈ T` with `r x y`. -/
theorem isFree_iff_existsUnique {r : α → γ → Prop} {T : Finset γ} {x : α} :
    IsFree r T x ↔ ∃! y, y ∈ T ∧ r x y := by
  rw [isFree_iff, degree_def, Finset.card_eq_one]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, mem_coboundarySet_iff.mp (by simp [hy]),
    fun z hz ↦ by simpa [hy] using mem_coboundarySet_iff.mpr hz⟩, fun ⟨y, hy, huniq⟩ ↦
    ⟨y, Finset.ext fun z ↦ by
      rw [mem_coboundarySet_iff, Finset.mem_singleton]; exact ⟨huniq z, fun h ↦ h ▸ hy⟩⟩⟩

/-- `x` is flat in `T` with respect to `r` if `degree r T x = 2`. -/
def IsFlat (r : α → γ → Prop) (T : Finset γ) (x : α) : Prop := degree r T x = 2

theorem isFlat_def (r : α → γ → Prop) (T : Finset γ) (x : α) :
    IsFlat r T x ↔ degree r T x = 2 := by rfl

@[simp, grind =] theorem isFlat_iff {r : α → γ → Prop} {T : Finset γ} {x : α} :
    IsFlat r T x ↔ degree r T x = 2 := by rfl

/-- `x` is flat in `T` iff `coboundarySet r T x` consists of two distinct elements of `T`. -/
theorem isFlat_iff_exists {r : α → γ → Prop} {T : Finset γ} {x : α} :
    IsFlat r T x ↔ ∃ y₁ y₂, y₁ ≠ y₂ ∧ ∀ y, (y ∈ T ∧ r x y) ↔ y = y₁ ∨ y = y₂ := by
  classical
  rw [isFlat_iff, degree_def, Finset.card_eq_two]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right' ?_
  rw [Finset.ext_iff]
  exact forall_congr' fun y ↦ by rw [mem_coboundarySet_iff, Finset.mem_insert, Finset.mem_singleton]

/-- `x` is internal in `T` with respect to `r` if `1 < degree r T x`. -/
def IsInternal (r : α → γ → Prop) (T : Finset γ) (x : α) : Prop := 1 < degree r T x

theorem isInternal_def (r : α → γ → Prop) (T : Finset γ) (x : α) :
    IsInternal r T x ↔ 1 < degree r T x := by rfl

@[simp, grind =] theorem isInternal_iff {r : α → γ → Prop} {T : Finset γ} {x : α} :
    IsInternal r T x ↔ 1 < degree r T x := by rfl

/-- Every flat element (`degree = 2`) is internal (`1 < degree`). -/
theorem IsFlat.isInternal {r : α → γ → Prop} {T : Finset γ} {x : α} (h : IsFlat r T x) :
    IsInternal r T x := by rw [isFlat_iff] at h; rw [isInternal_iff, h]; omega

/-- No free element (`degree = 1`) is internal (`1 < degree`). -/
theorem IsFree.not_isInternal {r : α → γ → Prop} {T : Finset γ} {x : α} (h : IsFree r T x) :
    ¬ IsInternal r T x := by rw [isFree_iff] at h; rw [isInternal_iff, h]; omega

/-- `x` is internal in `T` iff it is incident to at least two distinct elements of `T`. -/
theorem isInternal_iff_exists_ne {r : α → γ → Prop} {T : Finset γ} {x : α} :
    IsInternal r T x ↔ ∃ y₁ ∈ T, ∃ y₂ ∈ T, y₁ ≠ y₂ ∧ r x y₁ ∧ r x y₂ := by
  rw [isInternal_iff, degree_def, Finset.one_lt_card_iff]
  exact ⟨fun ⟨y₁, y₂, h₁, h₂, hne⟩ ↦ ⟨y₁, (mem_coboundarySet_iff.mp h₁).1, y₂,
      (mem_coboundarySet_iff.mp h₂).1, hne, (mem_coboundarySet_iff.mp h₁).2,
      (mem_coboundarySet_iff.mp h₂).2⟩,
    fun ⟨y₁, h₁T, y₂, h₂T, hne, hr₁, hr₂⟩ ↦ ⟨y₁, y₂, mem_coboundarySet_iff.mpr ⟨h₁T, hr₁⟩,
      mem_coboundarySet_iff.mpr ⟨h₂T, hr₂⟩, hne⟩⟩

end Incidence

/-! ### 2. Partial matchings, down/up/critical sets, and the matching equivalence -/

section LeftMatchings

variable {α γ : Type*}

/-- One-sided left-matching with respect to `r`: every `(x, y) ∈ M` satisfies `r x y` and
`Prod.fst` is injective on `M`. -/
def IsLeftMatching (r : α → γ → Prop) (M : Finset (α × γ)) : Prop :=
  (∀ p ∈ M, r p.1 p.2) ∧ ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q

theorem isLeftMatching_def (r : α → γ → Prop) (M : Finset (α × γ)) :
    IsLeftMatching r M ↔ (∀ p ∈ M, r p.1 p.2) ∧ ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q := by rfl

@[grind =] theorem isLeftMatching_iff {r : α → γ → Prop} {M : Finset (α × γ)} :
    IsLeftMatching r M ↔ (∀ p ∈ M, r p.1 p.2) ∧ ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q := by rfl

@[simp] theorem isLeftMatching_empty (r : α → γ → Prop) :
    IsLeftMatching r (∅ : Finset (α × γ)) := by simp [isLeftMatching_def]

theorem IsLeftMatching.rel {r : α → γ → Prop} {M : Finset (α × γ)} (hM : IsLeftMatching r M)
    {p : α × γ} (hp : p ∈ M) : r p.1 p.2 := hM.1 p hp

theorem IsLeftMatching.eq_of_fst_eq {r : α → γ → Prop} {M : Finset (α × γ)}
    (hM : IsLeftMatching r M) {p q : α × γ} (hp : p ∈ M) (hq : q ∈ M) (h : p.1 = q.1) : p = q :=
  hM.2 p hp q hq h

theorem IsLeftMatching.mono {r : α → γ → Prop} {M M' : Finset (α × γ)}
    (hM : IsLeftMatching r M) (hsub : M' ⊆ M) : IsLeftMatching r M' :=
  ⟨fun p hp ↦ hM.1 p (hsub hp), fun p hp q hq ↦ hM.2 p (hsub hp) q (hsub hq)⟩

/-- Down-matched set `\mathcal{D}(M)`: first coordinates of pairs in `M`. -/
noncomputable def downSet (M : Finset (α × γ)) : Finset α :=
  @Finset.image (α × γ) α (Classical.decEq α) Prod.fst M

theorem downSet_def (M : Finset (α × γ)) :
    downSet M = @Finset.image (α × γ) α (Classical.decEq α) Prod.fst M := by rfl

@[simp, grind =] theorem mem_downSet_iff {M : Finset (α × γ)} {x : α} :
    x ∈ downSet M ↔ ∃ y, (x, y) ∈ M := by
  rw [downSet_def, @Finset.mem_image _ _ (Classical.decEq α)]
  exact ⟨fun ⟨⟨a, b⟩, hp, hax⟩ ↦ ⟨b, hax ▸ hp⟩, fun ⟨b, hp⟩ ↦ ⟨(x, b), hp, rfl⟩⟩

@[simp] theorem downSet_empty (α γ : Type*) : downSet (∅ : Finset (α × γ)) = ∅ := by ext x; simp

theorem downSet_eq_image [DecidableEq α] (M : Finset (α × γ)) : downSet M = M.image Prod.fst := by
  ext x; simp

theorem fst_mem_downSet {M : Finset (α × γ)} {p : α × γ} (hp : p ∈ M) : p.1 ∈ downSet M :=
  mem_downSet_iff.mpr ⟨p.2, hp⟩

theorem downSet_subset {S : Finset α} {T : Finset γ} {M : Finset (α × γ)} (hM : M ⊆ S ×ˢ T) :
    downSet M ⊆ S := fun _ hx ↦
  let ⟨_, hxy⟩ := mem_downSet_iff.mp hx; (Finset.mem_product.mp (hM hxy)).1

/-- Up-matched set `\mathcal{U}(M)`: second coordinates of pairs in `M`. -/
noncomputable def upSet (M : Finset (α × γ)) : Finset γ :=
  @Finset.image (α × γ) γ (Classical.decEq γ) Prod.snd M

theorem upSet_def (M : Finset (α × γ)) :
    upSet M = @Finset.image (α × γ) γ (Classical.decEq γ) Prod.snd M := by rfl

@[simp, grind =] theorem mem_upSet_iff {M : Finset (α × γ)} {y : γ} :
    y ∈ upSet M ↔ ∃ x, (x, y) ∈ M := by
  rw [upSet_def, @Finset.mem_image _ _ (Classical.decEq γ)]
  exact ⟨fun ⟨⟨a, b⟩, hp, hby⟩ ↦ ⟨a, hby ▸ hp⟩, fun ⟨a, hp⟩ ↦ ⟨(a, y), hp, rfl⟩⟩

@[simp] theorem upSet_empty (α γ : Type*) : upSet (∅ : Finset (α × γ)) = ∅ := by ext y; simp

theorem upSet_eq_image [DecidableEq γ] (M : Finset (α × γ)) : upSet M = M.image Prod.snd := by
  ext y; simp

theorem snd_mem_upSet {M : Finset (α × γ)} {p : α × γ} (hp : p ∈ M) : p.2 ∈ upSet M :=
  mem_upSet_iff.mpr ⟨p.1, hp⟩

theorem upSet_subset {S : Finset α} {T : Finset γ} {M : Finset (α × γ)} (hM : M ⊆ S ×ˢ T) :
    upSet M ⊆ T := fun _ hy ↦
  let ⟨_, hxy⟩ := mem_upSet_iff.mp hy; (Finset.mem_product.mp (hM hxy)).2

/-- For any left-matching `M`, `(downSet M).card = M.card`. -/
theorem IsLeftMatching.card_downSet_eq {r : α → γ → Prop} {M : Finset (α × γ)}
    (hM : IsLeftMatching r M) : (downSet M).card = M.card := by
  classical rw [downSet_eq_image, Finset.card_image_of_injOn]; exact fun p hp q hq ↦ hM.2 p hp q hq

/-- Whenever `Prod.snd` is injective on `M`, `(upSet M).card = M.card`. -/
theorem card_upSet_eq_of_snd_inj {M : Finset (α × γ)}
    (hsnd : ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q) : (upSet M).card = M.card := by
  classical rw [upSet_eq_image, Finset.card_image_of_injOn]; exact fun p hp q hq ↦ hsnd p hp q hq

end LeftMatchings

section KozlovMatchings

variable {α : Type*}

/-- Kozlov partial matching on `α` with respect to `r`: every `(x, y) ∈ M` satisfies `r x y`,
both `Prod.fst` and `Prod.snd` are injective on `M`, and `p.1 ≠ q.2` for all `p, q ∈ M`. -/
def IsMatching (r : α → α → Prop) (M : Finset (α × α)) : Prop :=
  (∀ p ∈ M, r p.1 p.2) ∧ (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧
    (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q) ∧ ∀ p ∈ M, ∀ q ∈ M, p.1 ≠ q.2

theorem isMatching_def (r : α → α → Prop) (M : Finset (α × α)) :
    IsMatching r M ↔ (∀ p ∈ M, r p.1 p.2) ∧ (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧
      (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q) ∧ ∀ p ∈ M, ∀ q ∈ M, p.1 ≠ q.2 := by rfl

@[grind =] theorem isMatching_iff {r : α → α → Prop} {M : Finset (α × α)} :
    IsMatching r M ↔ (∀ p ∈ M, r p.1 p.2) ∧ (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧
      (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q) ∧ ∀ p ∈ M, ∀ q ∈ M, p.1 ≠ q.2 := by rfl

@[simp] theorem isMatching_empty (r : α → α → Prop) : IsMatching r (∅ : Finset (α × α)) := by
  simp [isMatching_def]

@[simp] theorem isMatching_singleton_iff {r : α → α → Prop} {p : α × α} :
    IsMatching r {p} ↔ r p.1 p.2 ∧ p.1 ≠ p.2 := by simp [isMatching_def]

/-- Every full Kozlov matching is a left-matching. -/
theorem IsMatching.isLeftMatching {r : α → α → Prop} {M : Finset (α × α)} (hM : IsMatching r M) :
    IsLeftMatching r M := ⟨hM.1, hM.2.1⟩

theorem IsMatching.rel {r : α → α → Prop} {M : Finset (α × α)} (hM : IsMatching r M)
    {p : α × α} (hp : p ∈ M) : r p.1 p.2 := hM.1 p hp

theorem IsMatching.eq_of_fst_eq {r : α → α → Prop} {M : Finset (α × α)} (hM : IsMatching r M)
    {p q : α × α} (hp : p ∈ M) (hq : q ∈ M) (h : p.1 = q.1) : p = q := hM.2.1 p hp q hq h

theorem IsMatching.eq_of_snd_eq {r : α → α → Prop} {M : Finset (α × α)} (hM : IsMatching r M)
    {p q : α × α} (hp : p ∈ M) (hq : q ∈ M) (h : p.2 = q.2) : p = q := hM.2.2.1 p hp q hq h

theorem IsMatching.fst_ne_snd {r : α → α → Prop} {M : Finset (α × α)} (hM : IsMatching r M)
    {p q : α × α} (hp : p ∈ M) (hq : q ∈ M) : p.1 ≠ q.2 := hM.2.2.2 p hp q hq

theorem IsMatching.mono {r : α → α → Prop} {M M' : Finset (α × α)} (hM : IsMatching r M)
    (hsub : M' ⊆ M) : IsMatching r M' :=
  ⟨fun p hp ↦ hM.1 p (hsub hp), fun p hp q hq ↦ hM.2.1 p (hsub hp) q (hsub hq),
    fun p hp q hq ↦ hM.2.2.1 p (hsub hp) q (hsub hq),
    fun p hp q hq ↦ hM.2.2.2 p (hsub hp) q (hsub hq)⟩

/-- Critical (unmatched) set `\mathcal{C}(S, M)` relative to `S`: elements of `S` outside both
`downSet M` and `upSet M`. -/
noncomputable def criticalSet (S : Finset α) (M : Finset (α × α)) : Finset α :=
  @Finset.filter α (fun x ↦ x ∉ downSet M ∧ x ∉ upSet M) (Classical.decPred _) S

theorem criticalSet_def (S : Finset α) (M : Finset (α × α)) :
    criticalSet S M =
      @Finset.filter α (fun x ↦ x ∉ downSet M ∧ x ∉ upSet M) (Classical.decPred _) S := by rfl

@[simp, grind =] theorem mem_criticalSet_iff {S : Finset α} {M : Finset (α × α)} {x : α} :
    x ∈ criticalSet S M ↔ x ∈ S ∧ x ∉ downSet M ∧ x ∉ upSet M := by
  rw [criticalSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]

@[simp] theorem criticalSet_empty_right (S : Finset α) : criticalSet S ∅ = S := by ext x; simp

theorem criticalSet_eq_sdiff [DecidableEq α] (S : Finset α) (M : Finset (α × α)) :
    criticalSet S M = S \ (downSet M ∪ upSet M) := by ext x; simp [not_or]

theorem criticalSet_subset (S : Finset α) (M : Finset (α × α)) : criticalSet S M ⊆ S :=
  fun _ hx ↦ (mem_criticalSet_iff.mp hx).1

theorem disjoint_downSet_criticalSet (S : Finset α) (M : Finset (α × α)) :
    Disjoint (downSet M) (criticalSet S M) :=
  Finset.disjoint_left.mpr fun _ hx hxc ↦ (mem_criticalSet_iff.mp hxc).2.1 hx

theorem disjoint_upSet_criticalSet (S : Finset α) (M : Finset (α × α)) :
    Disjoint (upSet M) (criticalSet S M) :=
  Finset.disjoint_left.mpr fun _ hy hyc ↦ (mem_criticalSet_iff.mp hyc).2.2 hy

/-- For a full Kozlov matching `M`, `downSet M` and `upSet M` are disjoint. -/
theorem IsMatching.disjoint_downSet_upSet {r : α → α → Prop} {M : Finset (α × α)}
    (hM : IsMatching r M) : Disjoint (downSet M) (upSet M) :=
  Finset.disjoint_left.mpr fun _ hxd hxu ↦
    let ⟨_, hxy⟩ := mem_downSet_iff.mp hxd
    let ⟨_, hzx⟩ := mem_upSet_iff.mp hxu; hM.fst_ne_snd hxy hzx rfl

/-- For a full Kozlov matching `M`, `[downSet M, upSet M, criticalSet S M]` are pairwise
disjoint. -/
theorem IsMatching.pairwise_disjoint_parts {r : α → α → Prop} {M : Finset (α × α)}
    (hM : IsMatching r M) (S : Finset α) :
    [downSet M, upSet M, criticalSet S M].Pairwise Disjoint := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
  exact ⟨⟨hM.disjoint_downSet_upSet, disjoint_downSet_criticalSet S M⟩,
    disjoint_upSet_criticalSet S M⟩

/-- When `M ⊆ S ×ˢ S`, `downSet M ∪ upSet M ∪ criticalSet S M = S`. -/
theorem downSet_union_upSet_union_criticalSet [DecidableEq α] {S : Finset α}
    {M : Finset (α × α)} (hMS : M ⊆ S ×ˢ S) :
    downSet M ∪ upSet M ∪ criticalSet S M = S := by
  ext x; simp only [Finset.mem_union, mem_criticalSet_iff]
  refine ⟨fun h ↦ h.elim (fun h' ↦ h'.elim (fun hx ↦ downSet_subset hMS hx)
    (fun hx ↦ upSet_subset hMS hx)) And.left, fun hxS ↦ ?_⟩
  exact Decidable.em (x ∈ downSet M) |>.elim (Or.inl ∘ Or.inl) fun hxd ↦
    Decidable.em (x ∈ upSet M) |>.elim (Or.inl ∘ Or.inr) fun hxu ↦ Or.inr ⟨hxS, hxd, hxu⟩

/-- Bijection `downSet M ≃ upSet M` sending each `x ∈ downSet M` to the unique `y ∈ upSet M`
with `(x, y) ∈ M`. -/
noncomputable def matchingEquiv {r : α → α → Prop} {M : Finset (α × α)} (hM : IsMatching r M) :
    downSet M ≃ upSet M where
  toFun x := ⟨Classical.choose (mem_downSet_iff.mp x.2),
    mem_upSet_iff.mpr ⟨x.1, Classical.choose_spec (mem_downSet_iff.mp x.2)⟩⟩
  invFun y := ⟨Classical.choose (mem_upSet_iff.mp y.2),
    mem_downSet_iff.mpr ⟨y.1, Classical.choose_spec (mem_upSet_iff.mp y.2)⟩⟩
  left_inv x := Subtype.ext <| congrArg Prod.fst <| hM.eq_of_snd_eq
    (Classical.choose_spec (mem_upSet_iff.mp (mem_upSet_iff.mpr
      ⟨x.1, Classical.choose_spec (mem_downSet_iff.mp x.2)⟩)))
    (Classical.choose_spec (mem_downSet_iff.mp x.2)) rfl
  right_inv y := Subtype.ext <| congrArg Prod.snd <| hM.eq_of_fst_eq
    (Classical.choose_spec (mem_downSet_iff.mp (mem_downSet_iff.mpr
      ⟨y.1, Classical.choose_spec (mem_upSet_iff.mp y.2)⟩)))
    (Classical.choose_spec (mem_upSet_iff.mp y.2)) rfl

/-- Every `x : downSet M` is paired in `M` with `matchingEquiv hM x`. -/
theorem matchingEquiv_mem {r : α → α → Prop} {M : Finset (α × α)} (hM : IsMatching r M)
    (x : downSet M) : (x.1, (matchingEquiv hM x).1) ∈ M := by
  exact Classical.choose_spec (mem_downSet_iff.mp x.2)

@[simp] theorem matchingEquiv_eq_iff {r : α → α → Prop} {M : Finset (α × α)} (hM : IsMatching r M)
    (x : downSet M) (y : upSet M) : matchingEquiv hM x = y ↔ (x.1, y.1) ∈ M :=
  ⟨fun h ↦ h ▸ matchingEquiv_mem hM x, fun hxy ↦ Subtype.ext <|
    congrArg Prod.snd (hM.eq_of_fst_eq (matchingEquiv_mem hM x) hxy rfl)⟩

@[simp] theorem matchingEquiv_symm_eq_iff {r : α → α → Prop} {M : Finset (α × α)}
    (hM : IsMatching r M) (y : upSet M) (x : downSet M) :
    (matchingEquiv hM).symm y = x ↔ (x.1, y.1) ∈ M := by
  rw [Equiv.symm_apply_eq, eq_comm, matchingEquiv_eq_iff]

/-- For a full Kozlov matching `M`, `(downSet M).card = M.card`. -/
theorem IsMatching.card_downSet_eq {r : α → α → Prop} {M : Finset (α × α)} (hM : IsMatching r M) :
    (downSet M).card = M.card := hM.isLeftMatching.card_downSet_eq

/-- For a full Kozlov matching `M`, `(upSet M).card = M.card`. -/
theorem IsMatching.card_upSet_eq {r : α → α → Prop} {M : Finset (α × α)} (hM : IsMatching r M) :
    (upSet M).card = M.card := card_upSet_eq_of_snd_inj hM.2.2.1

/-- For a full Kozlov matching `M`, `(downSet M).card = (upSet M).card`. -/
theorem IsMatching.card_downSet_eq_card_upSet {r : α → α → Prop} {M : Finset (α × α)}
    (hM : IsMatching r M) : (downSet M).card = (upSet M).card := by
  rw [hM.card_downSet_eq, hM.card_upSet_eq]

/-- Counting identity for a full Kozlov matching `M ⊆ S ×ˢ S`:
`(criticalSet S M).card + 2 * M.card = S.card`. -/
theorem IsMatching.card_criticalSet_add_two_mul_card {S : Finset α} {r : α → α → Prop}
    {M : Finset (α × α)} (hM : IsMatching r M) (hMS : M ⊆ S ×ˢ S) :
    (criticalSet S M).card + 2 * M.card = S.card := by
  classical
  have hdisj : Disjoint (downSet M ∪ upSet M) (criticalSet S M) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_downSet_criticalSet S M, disjoint_upSet_criticalSet S M⟩
  have hcard := (congrArg Finset.card (downSet_union_upSet_union_criticalSet hMS)).symm
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_union_of_disjoint hM.disjoint_downSet_upSet,
    hM.card_downSet_eq, hM.card_upSet_eq] at hcard; omega

end KozlovMatchings

/-! ### 3. Acyclicity, induced pair relation, and Kozlov's topological-ordering theorem -/

section Acyclicity

variable {α γ : Type*}

/-- Closed alternating Morse cycle of length `h ≥ 2` in `M`: `τ : Fin h → γ` is injective, every
`(σ i, τ i) ∈ M`, and `r (σ i) (τ ((i + 1) mod h))` holds for every `i : Fin h`. -/
def IsMorseCycle (r : α → γ → Prop) (M : Finset (α × γ)) {h : ℕ}
    (σ : Fin h → α) (τ : Fin h → γ) : Prop :=
  2 ≤ h ∧ Function.Injective τ ∧ (∀ i : Fin h, (σ i, τ i) ∈ M) ∧
    ∀ i : Fin h, r (σ i) (τ ⟨(i.1 + 1) % h, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

theorem isMorseCycle_def (r : α → γ → Prop) (M : Finset (α × γ)) {h : ℕ}
    (σ : Fin h → α) (τ : Fin h → γ) :
    IsMorseCycle r M σ τ ↔ 2 ≤ h ∧ Function.Injective τ ∧ (∀ i : Fin h, (σ i, τ i) ∈ M) ∧
      ∀ i : Fin h, r (σ i) (τ ⟨(i.1 + 1) % h, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by rfl

@[grind =] theorem isMorseCycle_iff {r : α → γ → Prop} {M : Finset (α × γ)} {h : ℕ}
    {σ : Fin h → α} {τ : Fin h → γ} :
    IsMorseCycle r M σ τ ↔ 2 ≤ h ∧ Function.Injective τ ∧ (∀ i : Fin h, (σ i, τ i) ∈ M) ∧
      ∀ i : Fin h, r (σ i) (τ ⟨(i.1 + 1) % h, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by rfl

/-- A set of pairs `M` is acyclic with respect to `r` if it admits no `IsMorseCycle`. -/
def IsAcyclic (r : α → γ → Prop) (M : Finset (α × γ)) : Prop :=
  ¬ ∃ (h : ℕ) (σ : Fin h → α) (τ : Fin h → γ), IsMorseCycle r M σ τ

theorem isAcyclic_def (r : α → γ → Prop) (M : Finset (α × γ)) :
    IsAcyclic r M ↔ ¬ ∃ (h : ℕ) (σ : Fin h → α) (τ : Fin h → γ), IsMorseCycle r M σ τ := by rfl

@[grind =] theorem isAcyclic_iff {r : α → γ → Prop} {M : Finset (α × γ)} :
    IsAcyclic r M ↔ ¬ ∃ (h : ℕ) (σ : Fin h → α) (τ : Fin h → γ), IsMorseCycle r M σ τ := by rfl

theorem IsAcyclic.mono {r : α → γ → Prop} {M₁ M₂ : Finset (α × γ)}
    (h : IsAcyclic r M₂) (hsub : M₁ ⊆ M₂) : IsAcyclic r M₁ := fun ⟨k, σ, τ, hk, hτ, hm, hr⟩ ↦
  h ⟨k, σ, τ, hk, hτ, fun i ↦ hsub (hm i), hr⟩

theorem isAcyclic_of_card_le_one {r : α → γ → Prop} {M : Finset (α × γ)} (hM : M.card ≤ 1) :
    IsAcyclic r M := fun ⟨h, _, τ, _, hτ, hmem, _⟩ ↦
  (by simp : (⟨0, by omega⟩ : Fin h) ≠ ⟨1, by omega⟩)
    (hτ (congrArg Prod.snd (Finset.card_le_one.mp hM _ (hmem _) _ (hmem _))))

@[simp] theorem isAcyclic_empty (r : α → γ → Prop) : IsAcyclic r (∅ : Finset (α × γ)) :=
  isAcyclic_of_card_le_one (by simp)

@[simp] theorem isAcyclic_singleton (r : α → γ → Prop) (p : α × γ) : IsAcyclic r {p} :=
  isAcyclic_of_card_le_one (by simp)

/-- Induced directed relation on distinct pairs in `M`: `pairRel r M p q` holds when `p, q ∈ M`,
`p ≠ q`, and `r p.1 q.2`. -/
def pairRel (r : α → γ → Prop) (M : Finset (α × γ)) (p q : α × γ) : Prop :=
  p ∈ M ∧ q ∈ M ∧ p ≠ q ∧ r p.1 q.2

theorem pairRel_def (r : α → γ → Prop) (M : Finset (α × γ)) (p q : α × γ) :
    pairRel r M p q ↔ p ∈ M ∧ q ∈ M ∧ p ≠ q ∧ r p.1 q.2 := by rfl

@[grind =] theorem pairRel_iff {r : α → γ → Prop} {M : Finset (α × γ)} {p q : α × γ} :
    pairRel r M p q ↔ p ∈ M ∧ q ∈ M ∧ p ≠ q ∧ r p.1 q.2 := by rfl

private lemma exists_walk_of_transGen {R : (α × γ) → (α × γ) → Prop} {a b : α × γ}
    (h : Relation.TransGen R a b) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ f : ℕ → α × γ, f 0 = a ∧ f n = b ∧ ∀ i < n, R (f i) (f (i + 1)) := by
  induction h with
  | @single c hab =>
    refine ⟨1, le_rfl, fun k ↦ if k = 0 then a else c, rfl, by simp, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simpa using hab
  | @tail b' c' _ hbc ih =>
    rcases ih with ⟨n, _, f, hf0, hfn, hstep⟩
    refine ⟨n + 1, by omega, fun k ↦ if k ≤ n then f k else c', by simp [hf0], by simp,
      fun i hi ↦ ?_⟩
    by_cases hin : i < n
    · have h1 : i ≤ n := by omega
      have h2 : i + 1 ≤ n := by omega
      simpa [h1, h2] using hstep i hin
    · obtain rfl : i = n := by omega
      have h2 : ¬ i + 1 ≤ i := by omega
      simpa [h2, hfn] using hbc

private lemma transGen_of_walk {R : (α × γ) → (α × γ) → Prop} (f : ℕ → α × γ)
    (hstep : ∀ k, R (f k) (f (k + 1))) : ∀ m : ℕ, 1 ≤ m → Relation.TransGen R (f 0) (f m)
  | 0, hm => by omega
  | 1, _ => Relation.TransGen.single (hstep 0)
  | m + 2, _ => Relation.TransGen.tail (transGen_of_walk f hstep (m + 1) (by omega)) (hstep (m + 1))

private lemma mod_succ_ne_self {h : ℕ} (hh : 2 ≤ h) (i : Fin h) : (i.1 + 1) % h ≠ i.1 := by
  have hi := i.isLt
  by_cases hlt : i.1 + 1 < h
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have heq : i.1 + 1 = h := by omega
    rw [heq, Nat.mod_self]; omega

/-- Any `IsMorseCycle` induces a nonempty closed walk in `pairRel r M`. -/
theorem exists_transGen_pairRel_of_isMorseCycle {r : α → γ → Prop} {M : Finset (α × γ)} {h : ℕ}
    {σ : Fin h → α} {τ : Fin h → γ} (hc : IsMorseCycle r M σ τ) :
    ∃ p, Relation.TransGen (pairRel r M) p p := by
  rcases hc with ⟨hh, hτ, hmem, hrel⟩
  have hpos : 0 < h := by omega
  let idx : ℕ → Fin h := fun k ↦ ⟨k % h, Nat.mod_lt k hpos⟩
  let f : ℕ → α × γ := fun k ↦ (σ (idx k), τ (idx k))
  have hstep : ∀ k, pairRel r M (f k) (f (k + 1)) := fun k ↦ by
    have hidx : idx (k + 1) = ⟨((idx k).1 + 1) % h, Nat.mod_lt _ hpos⟩ :=
      Fin.ext (by simp [idx, Nat.add_mod])
    refine ⟨hmem (idx k), hmem (idx (k + 1)), fun heq ↦ ?_, by dsimp [f]; rw [hidx]; exact hrel _⟩
    have hne : (idx (k + 1)).1 ≠ (idx k).1 := by rw [hidx]; exact mod_succ_ne_self hh (idx k)
    exact hne (congrArg Fin.val (hτ (congrArg Prod.snd heq).symm))
  have hwalk := transGen_of_walk f hstep h (by omega)
  have hfh : f h = f 0 := by simp [f, idx]
  exact ⟨f 0, hfh ▸ hwalk⟩

/-- Whenever `Prod.snd` is injective on `M`, `M` is acyclic iff `pairRel r M` has no nonempty
closed walks. -/
theorem isAcyclic_iff_not_transGen_pairRel_of_snd_inj {r : α → γ → Prop} {M : Finset (α × γ)}
    (hsnd : ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q) :
    IsAcyclic r M ↔ ∀ p, ¬ Relation.TransGen (pairRel r M) p p := by
  refine ⟨fun hacyc p hp ↦ ?_, fun hnot ⟨_, _, _, hc⟩ ↦
    let ⟨p, hp⟩ := exists_transGen_pairRel_of_isMorseCycle hc; hnot p hp⟩
  classical
  have hex : ∃ n : ℕ, 1 ≤ n ∧ ∃ f : ℕ → α × γ,
      f 0 = f n ∧ ∀ i < n, pairRel r M (f i) (f (i + 1)) :=
    let ⟨n, hn, f, hf0, hfn, hstep⟩ := exists_walk_of_transGen hp
    ⟨n, hn, f, hf0.trans hfn.symm, hstep⟩
  obtain ⟨h, hh_eq⟩ : ∃ h, h = Nat.find hex := ⟨_, rfl⟩
  rcases hh_eq ▸ Nat.find_spec hex with ⟨hh1, f, hf0, hstep⟩
  have hmin : ∀ m < h, ¬ (1 ≤ m ∧ ∃ g : ℕ → α × γ,
      g 0 = g m ∧ ∀ k < m, pairRel r M (g k) (g (k + 1))) := fun m hm ↦
    Nat.find_min hex (hh_eq ▸ hm)
  have hh2 : 2 ≤ h := by
    by_contra hlt; obtain rfl : h = 1 := by omega
    exact (hstep 0 (by omega)).2.2.1 hf0
  have hsub_ne : ∀ i j : ℕ, i < j → j < h → f i ≠ f j := fun i j hij hj heq ↦
    hmin (j - i) (by omega) ⟨by omega, fun k ↦ f (i + k), by
      have hij' : i + (j - i) = j := by omega
      simpa [hij'] using heq, fun k hk ↦ by simpa [Nat.add_assoc] using hstep (i + k) (by omega)⟩
  have hinj : Function.Injective (fun i : Fin h ↦ f i.1) := fun i j hij ↦ by
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact False.elim (hsub_ne i.1 j.1 hlt j.isLt hij)
    · exact Fin.ext heq
    · exact False.elim (hsub_ne j.1 i.1 hgt i.isLt hij.symm)
  refine hacyc ⟨h, fun i ↦ (f i.1).1, fun i ↦ (f i.1).2, hh2,
    fun i j hτ ↦ hinj (hsnd _ (hstep i.1 i.isLt).1 _ (hstep j.1 j.isLt).1 hτ),
    fun i ↦ (hstep i.1 i.isLt).1, fun i ↦ ?_⟩
  have hri : r (f i.1).1 (f (i.1 + 1)).2 := (hstep i.1 i.isLt).2.2.2
  by_cases hlt : i.1 + 1 < h
  · simpa [Nat.mod_eq_of_lt hlt] using hri
  · have heq : i.1 + 1 = h := by omega
    simpa [heq, hf0.symm] using hri

/-- For a full Kozlov matching `M`, `IsAcyclic r M` holds iff `pairRel r M` admits no directed
cycles. -/
theorem isAcyclic_iff_not_transGen_pairRel {r : α → α → Prop} {M : Finset (α × α)}
    (hM : IsMatching r M) : IsAcyclic r M ↔ ∀ p, ¬ Relation.TransGen (pairRel r M) p p :=
  isAcyclic_iff_not_transGen_pairRel_of_snd_inj hM.2.2.1

private lemma exists_sink_of_irrefl_transGen {r : α → γ → Prop} {M : Finset (α × γ)}
    (hne : M.Nonempty) (hirr : ∀ p, ¬ Relation.TransGen (pairRel r M) p p) :
    ∃ p ∈ M, ∀ q ∈ M, ¬ pairRel r M p q := by
  classical
  by_contra hno; push Not at hno; rcases hne with ⟨p₀, hp₀⟩
  let next : M → M := fun x ↦
    ⟨Classical.choose (hno x.1 x.2), (Classical.choose_spec (hno x.1 x.2)).1⟩
  let seq : ℕ → α × γ := fun n ↦ (next^[n] ⟨p₀, hp₀⟩).1
  obtain ⟨i, _, j, _, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (M.card + 1)) (by simp) (fun n _ ↦ (next^[n] ⟨p₀, hp₀⟩).2)
  have hstep : ∀ k, pairRel r M (seq k) (seq (k + 1)) := fun k ↦ by
    change pairRel r M (next^[k] ⟨p₀, hp₀⟩).1 (next^[k + 1] ⟨p₀, hp₀⟩).1
    rw [Function.iterate_succ_apply']
    exact (Classical.choose_spec (hno (next^[k] ⟨p₀, hp₀⟩).1 (next^[k] ⟨p₀, hp₀⟩).2)).2
  have hcyc : ∀ a b : ℕ, a < b → seq a = seq b → False := fun a b hab hab_eq ↦ by
    have hwalk := transGen_of_walk (fun k ↦ seq (a + k))
      (fun k ↦ by rw [← Nat.add_assoc]; exact hstep (a + k)) (b - a) (by omega)
    have hgb : seq (a + (b - a)) = seq (a + 0) := by
      rw [show a + (b - a) = b by omega, Nat.add_zero]; exact hab_eq.symm
    exact hirr (seq (a + 0)) (hgb ▸ hwalk)
  exact (Nat.lt_or_gt_of_ne hij).elim (fun h ↦ hcyc i j h heq) (fun h ↦ hcyc j i h heq.symm)

private lemma transGen_mono_sub {r : α → γ → Prop} {M₁ M₂ : Finset (α × γ)} (hsub : M₁ ⊆ M₂)
    {x y : α × γ} (h : Relation.TransGen (pairRel r M₁) x y) :
    Relation.TransGen (pairRel r M₂) x y := by
  induction h with
  | single hxy => exact Relation.TransGen.single ⟨hsub hxy.1, hsub hxy.2.1, hxy.2.2.1, hxy.2.2.2⟩
  | tail _ hyz ih =>
    exact Relation.TransGen.tail ih ⟨hsub hyz.1, hsub hyz.2.1, hyz.2.2.1, hyz.2.2.2⟩

private lemma exists_list_of_irrefl_transGen {r : α → γ → Prop} :
    ∀ (n : ℕ) (M : Finset (α × γ)), M.card = n →
      (∀ p, ¬ Relation.TransGen (pairRel r M) p p) →
      ∃ L : List (α × γ), L.Nodup ∧ (∀ p, p ∈ L ↔ p ∈ M) ∧ L.Pairwise (fun p q ↦ ¬ r p.1 q.2)
  | 0, M, hcard, _ => by
    rw [Finset.card_eq_zero] at hcard; subst hcard
    exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩
  | n + 1, M, hcard, hirr => by
    classical
    obtain ⟨p, hpM, hsink⟩ := exists_sink_of_irrefl_transGen (Finset.card_pos.mp (by omega)) hirr
    have hirr' : ∀ x, ¬ Relation.TransGen (pairRel r (M.erase p)) x x := fun x hx ↦
      hirr x (transGen_mono_sub (Finset.erase_subset p M) hx)
    have hcard' : (M.erase p).card = n := by rw [Finset.card_erase_of_mem hpM]; omega
    obtain ⟨L', hnd', hmem', hpw'⟩ := exists_list_of_irrefl_transGen n (M.erase p) hcard' hirr'
    refine ⟨p :: L', List.nodup_cons.mpr ⟨fun hpL' ↦ Finset.notMem_erase p M
        ((hmem' p).mp hpL'), hnd'⟩, fun q ↦ ?_, List.pairwise_cons.mpr ⟨fun q hqL' hrpq ↦ ?_, hpw'⟩⟩
    · rw [List.mem_cons, hmem', Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (fun hqp ↦ hqp ▸ hpM) And.right,
        fun hqM ↦ Decidable.em (q = p) |>.imp_right fun hqp ↦ ⟨hqp, hqM⟩⟩
    · obtain ⟨hqne, hqM⟩ := Finset.mem_erase.mp ((hmem' q).mp hqL')
      exact hsink q hqM ⟨hpM, hqM, Ne.symm hqne, hrpq⟩

/-- Any enumeration `L` of `M` satisfying `L.Pairwise (fun p q ↦ ¬ r p.1 q.2)` certifies
`IsAcyclic r M` unconditionally. -/
theorem isAcyclic_of_exists_list {r : α → γ → Prop} {M : Finset (α × γ)} {L : List (α × γ)}
    (hmem : ∀ p, p ∈ L ↔ p ∈ M) (hpw : L.Pairwise (fun p q ↦ ¬ r p.1 q.2)) : IsAcyclic r M := by
  rintro ⟨h, σ, τ, hh, hτ, hM, hrel⟩
  classical
  have hpos : 0 < h := by omega
  let posOf : Fin h → ℕ := fun i ↦ L.idxOf (σ i, τ i)
  have hlt_len : ∀ i : Fin h, posOf i < L.length := fun i ↦
    List.idxOf_lt_length_of_mem ((hmem _).mpr (hM i))
  have hget : ∀ i : Fin h, L[posOf i]'(hlt_len i) = (σ i, τ i) := fun i ↦
    List.getElem_idxOf (hlt_len i)
  have hinj : Function.Injective posOf := fun i j hij ↦ by
    have heq : (σ i, τ i) = (σ j, τ j) := by rw [← hget i, ← hget j]; simp only [hij]
    exact hτ (congrArg Prod.snd heq)
  have hex : ∃ m : ℕ, ∃ i : Fin h, posOf i = m := ⟨_, ⟨0, hpos⟩, rfl⟩
  obtain ⟨i₀, hi₀⟩ := Nat.find_spec hex
  let i₁ : Fin h := ⟨(i₀.1 + 1) % h, Nat.mod_lt _ hpos⟩
  have hi₁_ne : i₁ ≠ i₀ := fun heq ↦ mod_succ_ne_self hh i₀ (congrArg Fin.val heq)
  have hle : posOf i₀ ≤ posOf i₁ := hi₀ ▸ Nat.find_min' hex ⟨i₁, rfl⟩
  have hne_pos : posOf i₀ ≠ posOf i₁ := fun heq ↦ hi₁_ne (hinj heq).symm
  have hnot_r := List.pairwise_iff_getElem.mp hpw (posOf i₀) (posOf i₁)
    (hlt_len i₀) (hlt_len i₁) (Nat.lt_of_le_of_ne hle hne_pos)
  rw [hget i₀, hget i₁] at hnot_r; exact hnot_r (hrel i₀)

/-- Whenever `Prod.snd` is injective on `M`, `M` is acyclic iff `M` admits a duplicate-free list
ordering in which no earlier first coordinate is related to a later second coordinate. -/
theorem isAcyclic_iff_exists_list_of_snd_inj {r : α → γ → Prop} {M : Finset (α × γ)}
    (hsnd : ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q) :
    IsAcyclic r M ↔ ∃ L : List (α × γ), L.Nodup ∧ (∀ p, p ∈ L ↔ p ∈ M) ∧
      L.Pairwise (fun p q ↦ ¬ r p.1 q.2) :=
  ⟨fun hacyc ↦ exists_list_of_irrefl_transGen M.card M rfl
      ((isAcyclic_iff_not_transGen_pairRel_of_snd_inj hsnd).mp hacyc),
    fun ⟨_, _, hmem, hpw⟩ ↦ isAcyclic_of_exists_list hmem hpw⟩

/-- Kozlov's topological-ordering characterization of acyclic partial matchings: a full Kozlov
matching `M` is acyclic iff its elements can be ordered as a duplicate-free list `L` with
`L.Pairwise (fun p q ↦ ¬ r p.1 q.2)`. -/
theorem isAcyclic_iff_exists_list {r : α → α → Prop} {M : Finset (α × α)}
    (hM : IsMatching r M) :
    IsAcyclic r M ↔ ∃ L : List (α × α), L.Nodup ∧ (∀ p, p ∈ L ↔ p ∈ M) ∧
      L.Pairwise (fun p q ↦ ¬ r p.1 q.2) :=
  isAcyclic_iff_exists_list_of_snd_inj hM.2.2.1

end Acyclicity

/-! ### 4. Homogeneous graded matchings, lifting to `Σ k, β k`, and consecutive-degree unions -/

section Graded

variable {β : ℕ → Type*}

/-- Homogeneous partial matching at degree `k` on a `ℕ`-graded family `β`: every pair `(x, y) ∈ M`
satisfies `r k x y`, and both `Prod.fst` and `Prod.snd` are injective on `M`. -/
def IsHomogeneousMatching (r : ∀ k : ℕ, β k → β (k + 1) → Prop) (k : ℕ)
    (M : Finset (β k × β (k + 1))) : Prop :=
  (∀ p ∈ M, r k p.1 p.2) ∧ (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧
    ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q

theorem isHomogeneousMatching_def (r : ∀ k : ℕ, β k → β (k + 1) → Prop) (k : ℕ)
    (M : Finset (β k × β (k + 1))) :
    IsHomogeneousMatching r k M ↔ (∀ p ∈ M, r k p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧ ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q := by rfl

section HomogeneousProps

variable {r : ∀ k : ℕ, β k → β (k + 1) → Prop} {k : ℕ} {M : Finset (β k × β (k + 1))}

@[grind =] theorem isHomogeneousMatching_iff :
    IsHomogeneousMatching r k M ↔ (∀ p ∈ M, r k p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧ ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q := by rfl

@[simp] theorem isHomogeneousMatching_empty (r : ∀ k : ℕ, β k → β (k + 1) → Prop) (k : ℕ) :
    IsHomogeneousMatching r k ∅ := by simp [isHomogeneousMatching_def]

theorem IsHomogeneousMatching.isLeftMatching (hM : IsHomogeneousMatching r k M) :
    IsLeftMatching (r k) M := ⟨hM.1, hM.2.1⟩

theorem IsHomogeneousMatching.rel (hM : IsHomogeneousMatching r k M) {p : β k × β (k + 1)}
    (hp : p ∈ M) : r k p.1 p.2 := hM.1 p hp

theorem IsHomogeneousMatching.eq_of_fst_eq (hM : IsHomogeneousMatching r k M)
    {p q : β k × β (k + 1)} (hp : p ∈ M) (hq : q ∈ M) (h : p.1 = q.1) : p = q :=
  hM.2.1 p hp q hq h

theorem IsHomogeneousMatching.eq_of_snd_eq (hM : IsHomogeneousMatching r k M)
    {p q : β k × β (k + 1)} (hp : p ∈ M) (hq : q ∈ M) (h : p.2 = q.2) : p = q :=
  hM.2.2 p hp q hq h

theorem IsHomogeneousMatching.mono {M' : Finset (β k × β (k + 1))}
    (hM : IsHomogeneousMatching r k M) (hsub : M' ⊆ M) : IsHomogeneousMatching r k M' :=
  ⟨fun p hp ↦ hM.1 p (hsub hp), fun p hp q hq ↦ hM.2.1 p (hsub hp) q (hsub hq),
    fun p hp q hq ↦ hM.2.2 p (hsub hp) q (hsub hq)⟩

theorem IsHomogeneousMatching.card_downSet_eq (hM : IsHomogeneousMatching r k M) :
    (downSet M).card = M.card := hM.isLeftMatching.card_downSet_eq

theorem IsHomogeneousMatching.card_upSet_eq (hM : IsHomogeneousMatching r k M) :
    (upSet M).card = M.card := card_upSet_eq_of_snd_inj hM.2.2

theorem IsHomogeneousMatching.isAcyclic_iff_exists_list (hM : IsHomogeneousMatching r k M) :
    IsAcyclic (r k) M ↔ ∃ L : List (β k × β (k + 1)), L.Nodup ∧ (∀ p, p ∈ L ↔ p ∈ M) ∧
      L.Pairwise (fun p q ↦ ¬ r k p.1 q.2) :=
  isAcyclic_iff_exists_list_of_snd_inj hM.2.2

end HomogeneousProps

/-- Ungraded incidence relation on `Σ k, β k` assembled from `r : ∀ k, β k → β (k + 1) → Prop`. -/
def gradedRel (r : ∀ k : ℕ, β k → β (k + 1) → Prop) (a b : Σ k, β k) : Prop :=
  ∃ h : a.1 + 1 = b.1, r a.1 a.2 (h ▸ b.2)

theorem gradedRel_def (r : ∀ k : ℕ, β k → β (k + 1) → Prop) (a b : Σ k, β k) :
    gradedRel r a b ↔ ∃ h : a.1 + 1 = b.1, r a.1 a.2 (h ▸ b.2) := by rfl

@[simp, grind =] theorem gradedRel_mk_succ_iff {r : ∀ k : ℕ, β k → β (k + 1) → Prop} {k : ℕ}
    {x : β k} {y : β (k + 1)} : gradedRel r ⟨k, x⟩ ⟨k + 1, y⟩ ↔ r k x y :=
  ⟨fun ⟨_, hr⟩ ↦ hr, fun hr ↦ ⟨rfl, hr⟩⟩

@[simp] theorem not_gradedRel_self (r : ∀ k : ℕ, β k → β (k + 1) → Prop) (a : Σ k, β k) :
    ¬ gradedRel r a a := fun hab ↦ by have := hab.1; omega

theorem fst_add_one_eq_of_gradedRel {r : ∀ k : ℕ, β k → β (k + 1) → Prop} {a b : Σ k, β k}
    (hab : gradedRel r a b) : a.1 + 1 = b.1 := hab.1

/-- Canonical embedding `(β k × β (k + 1)) ↪ (Σ n, β n) × (Σ n, β n)`. -/
def liftPairEmb (k : ℕ) : (β k × β (k + 1)) ↪ (Σ n, β n) × (Σ n, β n) where
  toFun p := (⟨k, p.1⟩, ⟨k + 1, p.2⟩)
  inj' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    exact Prod.ext h.1 h.2

/-- Lift a degree-`k` homogeneous set of pairs `M` into `(Σ n, β n) × (Σ n, β n)`. -/
def liftMatching (k : ℕ) (M : Finset (β k × β (k + 1))) : Finset ((Σ n, β n) × (Σ n, β n)) :=
  M.map (liftPairEmb k)

theorem liftMatching_def (k : ℕ) (M : Finset (β k × β (k + 1))) :
    liftMatching k M = M.map (liftPairEmb k) := by rfl

theorem mem_liftMatching_iff {k : ℕ} {M : Finset (β k × β (k + 1))}
    {q : (Σ n, β n) × (Σ n, β n)} :
    q ∈ liftMatching k M ↔ ∃ p ∈ M, (⟨k, p.1⟩, ⟨k + 1, p.2⟩) = q := by
  rw [liftMatching_def, Finset.mem_map]; rfl

@[simp, grind =] theorem mk_mem_liftMatching_iff {k : ℕ} {M : Finset (β k × β (k + 1))}
    {x : β k} {y : β (k + 1)} :
    (⟨k, x⟩, ⟨k + 1, y⟩) ∈ liftMatching k M ↔ (x, y) ∈ M := by
  change liftPairEmb k (x, y) ∈ M.map (liftPairEmb k) ↔ (x, y) ∈ M
  exact Finset.mem_map' (liftPairEmb k)

@[simp] theorem card_liftMatching (k : ℕ) (M : Finset (β k × β (k + 1))) :
    (liftMatching k M).card = M.card := Finset.card_map _

@[simp] theorem liftMatching_empty (k : ℕ) : liftMatching (β := β) k ∅ = ∅ := by rfl

private lemma deg_of_mem_liftMatching {k : ℕ} {M : Finset (β k × β (k + 1))}
    {q : (Σ n, β n) × (Σ n, β n)} (hq : q ∈ liftMatching k M) :
    q.1.1 = k ∧ q.2.1 = k + 1 := by
  rcases mem_liftMatching_iff.mp hq with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩

/-- Lifted matchings from distinct degrees are disjoint. -/
theorem disjoint_liftMatching_of_ne {k l : ℕ} (hkl : k ≠ l)
    (M₁ : Finset (β k × β (k + 1))) (M₂ : Finset (β l × β (l + 1))) :
    Disjoint (liftMatching k M₁) (liftMatching l M₂) :=
  Finset.disjoint_left.mpr fun _ hq₁ hq₂ ↦
    hkl ((deg_of_mem_liftMatching hq₁).1.symm.trans (deg_of_mem_liftMatching hq₂).1)

@[simp] theorem isMatching_liftMatching_iff {r : ∀ k : ℕ, β k → β (k + 1) → Prop} {k : ℕ}
    {M : Finset (β k × β (k + 1))} :
    IsMatching (gradedRel r) (liftMatching k M) ↔ IsHomogeneousMatching r k M := by
  refine ⟨fun hM ↦ ⟨fun p hp ↦ gradedRel_mk_succ_iff.mp (hM.rel (mk_mem_liftMatching_iff.mpr hp)),
    fun p hp q hq hf ↦ (liftPairEmb k).injective (hM.eq_of_fst_eq (mk_mem_liftMatching_iff.mpr hp)
      (mk_mem_liftMatching_iff.mpr hq) (congrArg (Sigma.mk k) hf)),
    fun p hp q hq hs ↦ (liftPairEmb k).injective (hM.eq_of_snd_eq (mk_mem_liftMatching_iff.mpr hp)
      (mk_mem_liftMatching_iff.mpr hq) (congrArg (Sigma.mk (k + 1)) hs))⟩, fun hM ↦ ⟨fun _ hq ↦ by
      rcases mem_liftMatching_iff.mp hq with ⟨p, hp, rfl⟩; exact ⟨rfl, hM.1 p hp⟩,
    fun _ hq₁ _ hq₂ hf ↦ ?_, fun _ hq₁ _ hq₂ hs ↦ ?_, fun _ hq₁ _ hq₂ heq ↦ ?_⟩⟩
  · rcases mem_liftMatching_iff.mp hq₁ with ⟨p₁, hp₁, rfl⟩
    rcases mem_liftMatching_iff.mp hq₂ with ⟨p₂, hp₂, rfl⟩
    rw [hM.eq_of_fst_eq hp₁ hp₂ (eq_of_heq (Sigma.mk.inj_iff.mp hf).2)]
  · rcases mem_liftMatching_iff.mp hq₁ with ⟨p₁, hp₁, rfl⟩
    rcases mem_liftMatching_iff.mp hq₂ with ⟨p₂, hp₂, rfl⟩
    rw [hM.eq_of_snd_eq hp₁ hp₂ (eq_of_heq (Sigma.mk.inj_iff.mp hs).2)]
  · have h₁ := (deg_of_mem_liftMatching hq₁).1; have h₂ := (deg_of_mem_liftMatching hq₂).2
    have hdeg := congrArg Sigma.fst heq; omega

/-- Lifting a homogeneous matching produces a full Kozlov matching for `gradedRel r`. -/
theorem IsHomogeneousMatching.isMatching_liftMatching {r : ∀ k : ℕ, β k → β (k + 1) → Prop}
    {k : ℕ} {M : Finset (β k × β (k + 1))} (hM : IsHomogeneousMatching r k M) :
    IsMatching (gradedRel r) (liftMatching k M) := isMatching_liftMatching_iff.mpr hM

@[simp] theorem isAcyclic_liftMatching_iff {r : ∀ k : ℕ, β k → β (k + 1) → Prop} {k : ℕ}
    {M : Finset (β k × β (k + 1))} :
    IsAcyclic (gradedRel r) (liftMatching k M) ↔ IsAcyclic (r k) M := by
  refine ⟨fun hacyc ⟨h, σ, τ, hh, hτ, hmem, hrel⟩ ↦ hacyc ⟨h, fun i ↦ ⟨k, σ i⟩,
    fun i ↦ ⟨k + 1, τ i⟩, hh, fun _ _ hij ↦ hτ (eq_of_heq (Sigma.mk.inj_iff.mp hij).2),
    fun i ↦ mk_mem_liftMatching_iff.mpr (hmem i), fun i ↦ gradedRel_mk_succ_iff.mpr (hrel i)⟩,
    fun hacyc ⟨h, σ, τ, hh, hτ, hmem, hrel⟩ ↦ ?_⟩
  have hex : ∀ i : Fin h, ∃ p ∈ M, (⟨k, p.1⟩, ⟨k + 1, p.2⟩) = (σ i, τ i) :=
    fun i ↦ mem_liftMatching_iff.mp (hmem i)
  let p : Fin h → β k × β (k + 1) := fun i ↦ Classical.choose (hex i)
  have hp_mem : ∀ i, p i ∈ M := fun i ↦ (Classical.choose_spec (hex i)).1
  have hp_eq : ∀ i, (⟨k, (p i).1⟩, ⟨k + 1, (p i).2⟩) = (σ i, τ i) :=
    fun i ↦ (Classical.choose_spec (hex i)).2
  refine hacyc ⟨h, fun i ↦ (p i).1, fun i ↦ (p i).2, hh, fun i j hij ↦ hτ ?_, hp_mem, fun i ↦ ?_⟩
  · exact (Prod.mk.inj (hp_eq i)).2.symm.trans
      ((congrArg (Sigma.mk (k + 1)) hij).trans (Prod.mk.inj (hp_eq j)).2)
  · let i' : Fin h := ⟨(i.1 + 1) % h, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    have hgr : gradedRel r (σ i) (τ i') := hrel i
    rw [← (Prod.mk.inj (hp_eq i)).1, ← (Prod.mk.inj (hp_eq i')).2, gradedRel_mk_succ_iff] at hgr
    exact hgr

/-- Across consecutive degrees `k` and `k + 1`, `liftMatching (k + 1) M₂ ∪ liftMatching k M₁` is a
full Kozlov matching for `gradedRel r` iff `M₁` and `M₂` are homogeneous matchings and
`downSet M₂` is disjoint from `upSet M₁`. -/
theorem isMatching_liftMatching_union_iff [DecidableEq (Σ n, β n)]
    {r : ∀ k : ℕ, β k → β (k + 1) → Prop} {k : ℕ}
    {M₁ : Finset (β k × β (k + 1))} {M₂ : Finset (β (k + 1) × β (k + 2))} :
    IsMatching (gradedRel r) (liftMatching (k + 1) M₂ ∪ liftMatching k M₁) ↔
      IsHomogeneousMatching r k M₁ ∧ IsHomogeneousMatching r (k + 1) M₂ ∧
        Disjoint (downSet M₂) (upSet M₁) := by
  refine ⟨fun hU ↦ ⟨isMatching_liftMatching_iff.mp (hU.mono Finset.subset_union_right),
    isMatching_liftMatching_iff.mp (hU.mono Finset.subset_union_left),
    Finset.disjoint_left.mpr fun x hxd₂ hxu₁ ↦ ?_⟩, fun ⟨hM₁, hM₂, hdisj⟩ ↦ ?_⟩
  · rcases mem_downSet_iff.mp hxd₂ with ⟨z, hxz⟩
    rcases mem_upSet_iff.mp hxu₁ with ⟨w, hwx⟩
    exact hU.fst_ne_snd (Finset.mem_union_left _ (mk_mem_liftMatching_iff.mpr hxz))
      (Finset.mem_union_right _ (mk_mem_liftMatching_iff.mpr hwx)) rfl
  · have hL₁ := hM₁.isMatching_liftMatching; have hL₂ := hM₂.isMatching_liftMatching
    refine ⟨fun _ hq ↦ (Finset.mem_union.mp hq).elim hL₂.rel hL₁.rel, ?_, ?_, ?_⟩
    · intro q₁ hq₁ q₂ hq₂ hf; have hd := congrArg Sigma.fst hf
      rcases Finset.mem_union.mp hq₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp hq₂ with h₂ | h₂
        <;> first | exact hL₂.eq_of_fst_eq h₁ h₂ hf | exact hL₁.eq_of_fst_eq h₁ h₂ hf |
          (have := (deg_of_mem_liftMatching h₁).1; have := (deg_of_mem_liftMatching h₂).1; omega)
    · intro q₁ hq₁ q₂ hq₂ hs; have hd := congrArg Sigma.fst hs
      rcases Finset.mem_union.mp hq₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp hq₂ with h₂ | h₂
        <;> first | exact hL₂.eq_of_snd_eq h₁ h₂ hs | exact hL₁.eq_of_snd_eq h₁ h₂ hs |
          (have := (deg_of_mem_liftMatching h₁).2; have := (deg_of_mem_liftMatching h₂).2; omega)
    · intro q₁ hq₁ q₂ hq₂ heq; have hd := congrArg Sigma.fst heq
      rcases Finset.mem_union.mp hq₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp hq₂ with h₂ | h₂
      · exact hL₂.fst_ne_snd h₁ h₂ heq
      · rcases mem_liftMatching_iff.mp h₁ with ⟨p₂, hp₂, rfl⟩
        rcases mem_liftMatching_iff.mp h₂ with ⟨p₁, hp₁, rfl⟩
        exact Finset.disjoint_left.mp hdisj (fst_mem_downSet hp₂)
          ((eq_of_heq (Sigma.mk.inj_iff.mp heq).2) ▸ snd_mem_upSet hp₁)
      · have := (deg_of_mem_liftMatching h₁).1; have := (deg_of_mem_liftMatching h₂).2; omega
      · exact hL₁.fst_ne_snd h₁ h₂ heq

private lemma sigma_fst_const_of_cycle {r : ∀ k : ℕ, β k → β (k + 1) → Prop} {h : ℕ}
    {σ τ : Fin h → Σ n, β n} (hpair : ∀ i : Fin h, (τ i).1 = (σ i).1 + 1)
    (hstep : ∀ i : Fin h, gradedRel r (σ i)
      (τ ⟨(i.1 + 1) % h, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) :
    ∀ i : Fin h, (σ i).1 = (σ ⟨0, Nat.zero_lt_of_lt i.isLt⟩).1 := by
  intro i; have hpos : 0 < h := Nat.zero_lt_of_lt i.isLt
  suffices ∀ m : ℕ, (hm : m < h) → (σ ⟨m, hm⟩).1 = (σ ⟨0, hpos⟩).1 from this i.1 i.isLt
  intro m; induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm; have hm' : m < h := by omega
    have hgr := fst_add_one_eq_of_gradedRel (hstep ⟨m, hm'⟩)
    have hfin : (⟨(m + 1) % h, Nat.mod_lt _ hpos⟩ : Fin h) = ⟨m + 1, hm⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hm)
    rw [hfin, hpair ⟨m + 1, hm⟩] at hgr; have ih' := ih hm'; omega

/-- Across consecutive degrees `k` and `k + 1`, `liftMatching (k + 1) M₂ ∪ liftMatching k M₁` is
acyclic for `gradedRel r` iff both `M₁` and `M₂` are acyclic in their respective degrees. -/
theorem isAcyclic_liftMatching_union_iff [DecidableEq (Σ n, β n)]
    {r : ∀ k : ℕ, β k → β (k + 1) → Prop} {k : ℕ}
    {M₁ : Finset (β k × β (k + 1))} {M₂ : Finset (β (k + 1) × β (k + 2))} :
    IsAcyclic (gradedRel r) (liftMatching (k + 1) M₂ ∪ liftMatching k M₁) ↔
      IsAcyclic (r k) M₁ ∧ IsAcyclic (r (k + 1)) M₂ := by
  refine ⟨fun hU ↦ ⟨isAcyclic_liftMatching_iff.mp (hU.mono Finset.subset_union_right),
      isAcyclic_liftMatching_iff.mp (hU.mono Finset.subset_union_left)⟩, ?_⟩
  rintro ⟨hA₁, hA₂⟩ ⟨h, σ, τ, hh, hτ, hmem, hrel⟩
  have hpos : 0 < h := by omega
  have hpair : ∀ i : Fin h, (τ i).1 = (σ i).1 + 1 := fun i ↦ by
    rcases Finset.mem_union.mp (hmem i) with hi | hi <;>
      { have hd := deg_of_mem_liftMatching hi; dsimp at hd; omega }
  have hconst := sigma_fst_const_of_cycle hpair hrel
  rcases Finset.mem_union.mp (hmem ⟨0, hpos⟩) with h0 | h0
  · have hd0 : (σ ⟨0, hpos⟩).1 = k + 1 := (deg_of_mem_liftMatching h0).1
    refine isAcyclic_liftMatching_iff.mpr hA₂ ⟨h, σ, τ, hh, hτ, fun i ↦ ?_, hrel⟩
    rcases Finset.mem_union.mp (hmem i) with hi | hi
    · exact hi
    · have hdi : (σ i).1 = k := (deg_of_mem_liftMatching hi).1; have hc := hconst i; omega
  · have hd0 : (σ ⟨0, hpos⟩).1 = k := (deg_of_mem_liftMatching h0).1
    refine isAcyclic_liftMatching_iff.mpr hA₁ ⟨h, σ, τ, hh, hτ, fun i ↦ ?_, hrel⟩
    rcases Finset.mem_union.mp (hmem i) with hi | hi
    · have hdi : (σ i).1 = k + 1 := (deg_of_mem_liftMatching hi).1; have hc := hconst i; omega
    · exact hi

/-- Combined matching and acyclicity criterion for the union of homogeneous matchings `M₁` (degree
`k`) and `M₂` (degree `k + 1`): `liftMatching (k + 1) M₂ ∪ liftMatching k M₁` is an acyclic full
Kozlov matching for `gradedRel r` iff `M₁` is acyclic, `M₂` is acyclic, and `downSet M₂` is
disjoint from `upSet M₁`. -/
theorem isMatching_and_isAcyclic_liftMatching_union_iff [DecidableEq (Σ n, β n)]
    {r : ∀ k : ℕ, β k → β (k + 1) → Prop} {k : ℕ}
    {M₁ : Finset (β k × β (k + 1))} {M₂ : Finset (β (k + 1) × β (k + 2))}
    (hM₁ : IsHomogeneousMatching r k M₁) (hM₂ : IsHomogeneousMatching r (k + 1) M₂) :
    IsMatching (gradedRel r) (liftMatching (k + 1) M₂ ∪ liftMatching k M₁) ∧
        IsAcyclic (gradedRel r) (liftMatching (k + 1) M₂ ∪ liftMatching k M₁) ↔
      IsAcyclic (r k) M₁ ∧ IsAcyclic (r (k + 1)) M₂ ∧ Disjoint (downSet M₂) (upSet M₁) := by
  rw [isMatching_liftMatching_union_iff, isAcyclic_liftMatching_union_iff]
  exact ⟨fun ⟨⟨_, _, hd⟩, ha₁, ha₂⟩ ↦ ⟨ha₁, ha₂, hd⟩,
    fun ⟨ha₁, ha₂, hd⟩ ↦ ⟨⟨hM₁, hM₂, hd⟩, ha₁, ha₂⟩⟩

end Graded

/-! ### 5. Finite positive and negative witnesses on `Fin 4` and `Fin 3` -/

section Witnesses

/-- Incidence relation on `Fin 4` where `0` is flat/internal (`{2, 3}`) and `1` is free (`{3}`). -/
def acyclicWitnessRel (x y : Fin 4) : Prop := (x = 0 ∧ (y = 2 ∨ y = 3)) ∨ (x = 1 ∧ y = 3)

private instance : DecidableRel acyclicWitnessRel := fun _ _ ↦ by
  unfold acyclicWitnessRel; infer_instance

/-- 2-pair partial matching `{(0, 2), (1, 3)}` on `Fin 4`. -/
def acyclicWitnessMatching : Finset (Fin 4 × Fin 4) := {(0, 2), (1, 3)}

/-- Explicit Kozlov topological ordering `[(1, 3), (0, 2)]` of `acyclicWitnessMatching`. -/
def acyclicWitnessList : List (Fin 4 × Fin 4) := [(1, 3), (0, 2)]

/-- On `Finset.univ : Finset (Fin 4)`, `1` is free and `0` is flat and internal. -/
theorem isFree_and_isFlat_acyclicWitnessRel :
    IsFree acyclicWitnessRel Finset.univ 1 ∧ IsFlat acyclicWitnessRel Finset.univ 0 ∧
      IsInternal acyclicWitnessRel Finset.univ 0 := by
  have h1 : coboundarySet acyclicWitnessRel Finset.univ 1 = {3} := by
    ext y; fin_cases y <;> simp [acyclicWitnessRel]
  have h0 : coboundarySet acyclicWitnessRel Finset.univ 0 = {2, 3} := by
    ext y; fin_cases y <;> simp [acyclicWitnessRel]
  have hflat : IsFlat acyclicWitnessRel Finset.univ 0 := by rw [isFlat_iff, degree_def, h0]; decide
  exact ⟨by rw [isFree_iff, degree_def, h1]; decide, hflat, hflat.isInternal⟩

/-- `acyclicWitnessMatching` is a 2-pair acyclic full Kozlov matching certified by the unique
topological list `[(1, 3), (0, 2)]` (while the reversed list `[(0, 2), (1, 3)]` fails). -/
theorem isAcyclic_acyclicWitness :
    IsMatching acyclicWitnessRel acyclicWitnessMatching ∧
      IsAcyclic acyclicWitnessRel acyclicWitnessMatching ∧ acyclicWitnessList.Nodup ∧
      (∀ p, p ∈ acyclicWitnessList ↔ p ∈ acyclicWitnessMatching) ∧
      acyclicWitnessList.Pairwise (fun p q ↦ ¬ acyclicWitnessRel p.1 q.2) ∧
      ¬ [(0, 2), (1, 3)].Pairwise (fun p q : Fin 4 × Fin 4 ↦ ¬ acyclicWitnessRel p.1 q.2) := by
  have hmem : ∀ p, p ∈ acyclicWitnessList ↔ p ∈ acyclicWitnessMatching := by
    rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [acyclicWitnessList, acyclicWitnessMatching]
  have hpw : acyclicWitnessList.Pairwise (fun p q ↦ ¬ acyclicWitnessRel p.1 q.2) := by
    unfold acyclicWitnessList; decide
  exact ⟨by rw [isMatching_def]; unfold acyclicWitnessMatching; decide,
    isAcyclic_of_exists_list hmem hpw, by unfold acyclicWitnessList; decide, hmem, hpw, by decide⟩

/-- Complete bipartite incidence between `{0, 1}` and `{2, 3}` on `Fin 4`. -/
def cycleWitnessRel (x y : Fin 4) : Prop := (x = 0 ∨ x = 1) ∧ (y = 2 ∨ y = 3)

private instance : DecidableRel cycleWitnessRel := fun _ _ ↦ by
  unfold cycleWitnessRel; infer_instance

/-- Matching `{(0, 2), (1, 3)}` on `Fin 4` admitting a length-2 Morse cycle. -/
def cycleWitnessMatching : Finset (Fin 4 × Fin 4) := {(0, 2), (1, 3)}

/-- `cycleWitnessMatching` is a full Kozlov matching that fails `IsAcyclic` via a 2-cycle. -/
theorem not_isAcyclic_cycleWitness :
    IsMatching cycleWitnessRel cycleWitnessMatching ∧
      ¬ IsAcyclic cycleWitnessRel cycleWitnessMatching := by
  refine ⟨by rw [isMatching_def]; unfold cycleWitnessMatching; decide, fun hacyc ↦ ?_⟩
  let σ : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 0 else 1
  let τ : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 2 else 3
  refine hacyc ⟨2, σ, τ, le_rfl, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [τ],
    fun i ↦ by fin_cases i <;> simp [σ, τ, cycleWitnessMatching],
    fun i ↦ by fin_cases i <;> simp [σ, τ, cycleWitnessRel]⟩

/-- Incidence relation on `Fin 3` in which both `0` and `1` are related to `2`. -/
def leftOnlyCollisionRel (x y : Fin 3) : Prop := (x = 0 ∨ x = 1) ∧ y = 2

private instance : DecidableRel leftOnlyCollisionRel := fun _ _ ↦ by
  unfold leftOnlyCollisionRel; infer_instance

/-- Right-colliding left-matching `{(0, 2), (1, 2)}` on `Fin 3`. -/
def leftOnlyCollisionMatching : Finset (Fin 3 × Fin 3) := {(0, 2), (1, 2)}

/-- `leftOnlyCollisionMatching` separates `IsLeftMatching` from `IsMatching`, and shows that
without right-injectivity an acyclic left-matching need not admit a Kozlov topological list. -/
theorem not_exists_topological_list_leftOnlyCollision :
    IsLeftMatching leftOnlyCollisionRel leftOnlyCollisionMatching ∧
      ¬ IsMatching leftOnlyCollisionRel leftOnlyCollisionMatching ∧
      IsAcyclic leftOnlyCollisionRel leftOnlyCollisionMatching ∧
      ¬ ∃ L : List (Fin 3 × Fin 3), L.Nodup ∧
        (∀ p, p ∈ L ↔ p ∈ leftOnlyCollisionMatching) ∧
        L.Pairwise (fun p q ↦ ¬ leftOnlyCollisionRel p.1 q.2) := by
  refine ⟨by rw [isLeftMatching_def]; unfold leftOnlyCollisionMatching; decide,
    by rw [isMatching_def]; unfold leftOnlyCollisionMatching; decide, ?_, ?_⟩
  · rintro ⟨h, σ, τ, hh, hτ, hmem, _⟩
    have hτ2 : ∀ i : Fin h, τ i = 2 := fun i ↦ by
      have hm := hmem i
      simp only [leftOnlyCollisionMatching, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hm
      exact hm.elim And.right And.right
    exact (by simp : (⟨0, by omega⟩ : Fin h) ≠ ⟨1, by omega⟩) (hτ ((hτ2 _).trans (hτ2 _).symm))
  · rintro ⟨_ | ⟨p, L'⟩, _, hmem, hpw⟩
    · exact List.not_mem_nil ((hmem (0, 2)).mpr (by unfold leftOnlyCollisionMatching; decide))
    · have hpM := (hmem p).mp List.mem_cons_self
      have hp0 := (hmem (0, 2)).mpr (by unfold leftOnlyCollisionMatching; decide)
      have hp1 := (hmem (1, 2)).mpr (by unfold leftOnlyCollisionMatching; decide)
      simp only [leftOnlyCollisionMatching, Finset.mem_insert, Finset.mem_singleton] at hpM
      rcases hpM with rfl | rfl
      · exact (List.mem_cons.mp hp1).elim (fun h ↦ absurd h (by decide)) fun h1 ↦
          (List.pairwise_cons.mp hpw).1 _ h1 (by simp [leftOnlyCollisionRel])
      · exact (List.mem_cons.mp hp0).elim (fun h ↦ absurd h (by decide)) fun h0 ↦
          (List.pairwise_cons.mp hpw).1 _ h0 (by simp [leftOnlyCollisionRel])

/-- Two-step chain incidence `0 ≺ 1 ≺ 2` on `Fin 3`. -/
def chainOverlapRel (x y : Fin 3) : Prop := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)

private instance : DecidableRel chainOverlapRel := fun _ _ ↦ by
  unfold chainOverlapRel; infer_instance

/-- Two-pair set `{(0, 1), (1, 2)}` on `Fin 3` with overlapping `downSet` and `upSet` at `1`. -/
def chainOverlapMatching : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2)}

/-- `chainOverlapMatching` satisfies `IsLeftMatching` and right-injectivity, yet fails `IsMatching`
(`p.1 ≠ q.2`), `Disjoint (downSet _) (upSet _)`, and the `2 * M.card` cardinality identity. -/
theorem not_isMatching_chainOverlap :
    IsLeftMatching chainOverlapRel chainOverlapMatching ∧
      (∀ p ∈ chainOverlapMatching, ∀ q ∈ chainOverlapMatching, p.2 = q.2 → p = q) ∧
      ¬ IsMatching chainOverlapRel chainOverlapMatching ∧
      ¬ Disjoint (downSet chainOverlapMatching) (upSet chainOverlapMatching) ∧
      (criticalSet Finset.univ chainOverlapMatching).card + 2 * chainOverlapMatching.card ≠
        (Finset.univ : Finset (Fin 3)).card := by
  refine ⟨by rw [isLeftMatching_def]; unfold chainOverlapMatching; decide,
    by unfold chainOverlapMatching; decide,
    by rw [isMatching_def]; unfold chainOverlapMatching; decide, ?_, ?_⟩
  · intro hdisj
    have h1d : (1 : Fin 3) ∈ downSet chainOverlapMatching :=
      mem_downSet_iff.mpr ⟨2, by unfold chainOverlapMatching; decide⟩
    have h1u : (1 : Fin 3) ∈ upSet chainOverlapMatching :=
      mem_upSet_iff.mpr ⟨0, by unfold chainOverlapMatching; decide⟩
    exact Finset.disjoint_left.mp hdisj h1d h1u
  · have hcrit : criticalSet (Finset.univ : Finset (Fin 3)) chainOverlapMatching = ∅ := by
      ext x; fin_cases x <;> simp [chainOverlapMatching]
    rw [hcrit]; unfold chainOverlapMatching; decide

end Witnesses

end DiscreteMorse
