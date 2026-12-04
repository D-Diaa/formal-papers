module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.List.TFAE

import Mathlib.Algebra.Group.Submonoid.Membership

/-!
# Codes in Free Monoids, Free Submonoid Bases, and the Berstel–Perrin Theorem

Variable-length codes in `FreeMonoid α`, free submonoid bases, minimal generating sets, atomic
elements, and the Berstel–Perrin theorem (Berstel & Perrin, *Theory of Codes*, Ch. 2).

## Main declarations

- `FreeMonoid.IsCode`, `isCode_def`, `isCode_iff_list_prod_inj`, `isCode_iff_lift_injective`,
  `one_notMem_of_isCode`, `isCode_subset`, `isCode_singleton`
- `FreeMonoid.IsFreeSubmonoidBasis`, `isFreeSubmonoidBasis_def`, `mulEquivOfIsCode`,
  `IsFreeSubmonoidBasis.mulEquiv`, `isFreeSubmonoidBasis_iff_exists_mulEquiv`
- `FreeMonoid.IsMinimalGeneratingSet`, `isMinimalGeneratingSet_def`, `FreeMonoid.IsAtomic`,
  `isAtomic_def`, `atomic_subset_of_closure_eq`, `closure_atomic_eq`,
  `minimalGeneratingSet_iff_eq_atomic`
- `FreeMonoid.isCode_tfae`, `IsFreeSubmonoidBasis.eq_atomic`, `IsFreeSubmonoidBasis.unique`,
  and concrete `Bool` witnesses.
-/

public section

namespace FreeMonoid

variable {α : Type*}

/-- A subset `X : Set (FreeMonoid α)` is a code if every nonempty word admits at most one
factorization as a product of elements of `X`. -/
def IsCode (X : Set (FreeMonoid α)) : Prop :=
  ∀ l₁ l₂ : List (FreeMonoid α),
    l₁ ≠ [] → l₂ ≠ [] → (∀ x ∈ l₁, x ∈ X) → (∀ x ∈ l₂, x ∈ X) → l₁.prod = l₂.prod → l₁ = l₂

theorem isCode_def (X : Set (FreeMonoid α)) :
    IsCode X = (∀ l₁ l₂ : List (FreeMonoid α), l₁ ≠ [] → l₂ ≠ [] →
      (∀ x ∈ l₁, x ∈ X) → (∀ x ∈ l₂, x ∈ X) → l₁.prod = l₂.prod → l₁ = l₂) := (rfl)

theorem isCode_iff {X : Set (FreeMonoid α)} :
    IsCode X ↔ ∀ l₁ l₂ : List (FreeMonoid α), l₁ ≠ [] → l₂ ≠ [] →
      (∀ x ∈ l₁, x ∈ X) → (∀ x ∈ l₂, x ∈ X) → l₁.prod = l₂.prod → l₁ = l₂ := Iff.rfl

private theorem eq_one_of_len_zero {x : FreeMonoid α} (hx : x.toList.length = 0) : x = 1 :=
  FreeMonoid.ext_iff.mpr (by simpa using List.length_eq_zero_iff.mp hx)

private theorem prod_eq_one_iff {l : List (FreeMonoid α)} : l.prod = 1 ↔ ∀ x ∈ l, x = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨fun h ↦ ?_, fun ⟨ha, ht⟩ ↦ by rw [ha, one_mul, ih.mpr ht]⟩
    have hlen := congrArg (fun w : FreeMonoid α ↦ w.toList.length) h
    simp only [toList_mul, List.length_append, toList_one, List.length_nil,
      Nat.add_eq_zero_iff] at hlen
    exact ⟨eq_one_of_len_zero hlen.1, ih.mp (eq_one_of_len_zero hlen.2)⟩

/-- No code contains the empty word `1`. -/
theorem one_notMem_of_isCode {X : Set (FreeMonoid α)} (hX : IsCode X) :
    (1 : FreeMonoid α) ∉ X := fun h1 ↦ by
  have h := congrArg List.length
    (hX [1] [1, 1] (by simp) (by simp) (by simp [h1]) (by simp [h1]) (by simp))
  simp at h

/-- `X` is a code iff `List.prod` is injective on all (possibly empty) lists over `X`. -/
theorem isCode_iff_list_prod_inj {X : Set (FreeMonoid α)} :
    IsCode X ↔ ∀ l₁ l₂ : List (FreeMonoid α),
      (∀ x ∈ l₁, x ∈ X) → (∀ x ∈ l₂, x ∈ X) → l₁.prod = l₂.prod → l₁ = l₂ := by
  refine ⟨fun hX l₁ l₂ hl₁ hl₂ hprod ↦ ?_, fun h l₁ l₂ _ _ ↦ h l₁ l₂⟩
  have h1 := one_notMem_of_isCode hX
  rcases l₁ with _ | ⟨a₁, t₁⟩ <;> rcases l₂ with _ | ⟨a₂, t₂⟩
  · rfl
  · exact absurd (prod_eq_one_iff.mp hprod.symm a₂ (by simp) ▸ hl₂ a₂ (by simp)) h1
  · exact absurd (prod_eq_one_iff.mp hprod a₁ (by simp) ▸ hl₁ a₁ (by simp)) h1
  · exact hX _ _ (by simp) (by simp) hl₁ hl₂ hprod

private theorem exists_list_subtype {X : Set (FreeMonoid α)} {l : List (FreeMonoid α)}
    (hl : ∀ x ∈ l, x ∈ X) : ∃ l' : List X, l'.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a t ih =>
    obtain ⟨t', ht'⟩ := ih fun _ hx ↦ hl _ (by simp [hx])
    exact ⟨⟨a, hl a (by simp)⟩ :: t', by simp [ht']⟩

/-- `X` is a code iff `FreeMonoid.lift (Subtype.val : X → FreeMonoid α)` is injective. -/
theorem isCode_iff_lift_injective {X : Set (FreeMonoid α)} :
    IsCode X ↔ Function.Injective (FreeMonoid.lift (Subtype.val : X → FreeMonoid α)) := by
  rw [isCode_iff_list_prod_inj]
  refine ⟨fun h w₁ w₂ hw ↦ ?_, fun hinj l₁ l₂ hl₁ hl₂ hprod ↦ ?_⟩
  · simp only [lift_apply] at hw
    have hmem : ∀ l : List X, ∀ x ∈ l.map Subtype.val, x ∈ X := fun _ _ hx ↦
      let ⟨y, _, hy⟩ := List.mem_map.mp hx; hy ▸ y.2
    exact FreeMonoid.ext_iff.mpr (List.map_injective_iff.mpr Subtype.val_injective
      (h _ _ (hmem w₁.toList) (hmem w₂.toList) hw))
  · obtain ⟨l₁', rfl⟩ := exists_list_subtype hl₁; obtain ⟨l₂', rfl⟩ := exists_list_subtype hl₂
    have hw : FreeMonoid.lift (Subtype.val : X → FreeMonoid α) (ofList l₁') =
        FreeMonoid.lift (Subtype.val : X → FreeMonoid α) (ofList l₂') := by
      simpa [lift_ofList] using hprod
    exact congrArg (fun w : FreeMonoid X ↦ w.toList.map Subtype.val) (hinj hw)

/-- Every subset of a code is a code. -/
theorem isCode_subset {X Y : Set (FreeMonoid α)} (hYX : Y ⊆ X) (hX : IsCode X) : IsCode Y :=
  fun l₁ l₂ h₁ h₂ hl₁ hl₂ ↦ hX l₁ l₂ h₁ h₂ (fun _ h ↦ hYX (hl₁ _ h)) (fun _ h ↦ hYX (hl₂ _ h))

@[simp] theorem isCode_empty : IsCode (∅ : Set (FreeMonoid α)) := fun l₁ _ h₁ _ hl₁ _ _ ↦ by
  cases l₁ with | nil => exact absurd rfl h₁ | cons a _ => exact absurd (hl₁ a (by simp)) id

/-- Every singleton `{x}` with `x ≠ 1` is a code. -/
theorem isCode_singleton {x : FreeMonoid α} (hx : x ≠ 1) : IsCode ({x} : Set (FreeMonoid α)) := by
  rw [isCode_iff_list_prod_inj]; intro l₁ l₂ hl₁ hl₂ hprod
  have hr₁ := List.eq_replicate_iff.mpr ⟨rfl, hl₁⟩
  have hr₂ := List.eq_replicate_iff.mpr ⟨rfl, hl₂⟩
  have hpow : x ^ l₁.length = x ^ l₂.length := by
    simpa [List.prod_replicate] using
      (congrArg List.prod hr₁).symm.trans (hprod.trans (congrArg List.prod hr₂))
  have hplen : ∀ n : ℕ, (x ^ n).toList.length = n * x.toList.length := fun n ↦ by
    induction n with
    | zero => simp | succ n ih => rw [pow_succ, toList_mul, List.length_append, ih, Nat.succ_mul]
  have hlen := congrArg (fun w : FreeMonoid α ↦ w.toList.length) hpow
  rw [hplen, hplen] at hlen
  rw [hr₁, hr₂, Nat.eq_of_mul_eq_mul_right (Nat.pos_iff_ne_zero.mpr fun h0 ↦
    hx (eq_one_of_len_zero h0)) hlen]

/-- A subset `X : Set (FreeMonoid α)` is a free submonoid basis of `M : Submonoid (FreeMonoid α)`
if `Submonoid.closure X = M` and `FreeMonoid.lift (Subtype.val : X → FreeMonoid α)` is
injective. -/
def IsFreeSubmonoidBasis (M : Submonoid (FreeMonoid α)) (X : Set (FreeMonoid α)) : Prop :=
  Submonoid.closure X = M ∧
    Function.Injective (FreeMonoid.lift (Subtype.val : X → FreeMonoid α))

theorem isFreeSubmonoidBasis_def (M : Submonoid (FreeMonoid α)) (X : Set (FreeMonoid α)) :
    IsFreeSubmonoidBasis M X = (Submonoid.closure X = M ∧
      Function.Injective (FreeMonoid.lift (Subtype.val : X → FreeMonoid α))) := (rfl)

theorem isFreeSubmonoidBasis_iff {M : Submonoid (FreeMonoid α)} {X : Set (FreeMonoid α)} :
    IsFreeSubmonoidBasis M X ↔ Submonoid.closure X = M ∧
      Function.Injective (FreeMonoid.lift (Subtype.val : X → FreeMonoid α)) := Iff.rfl

theorem IsFreeSubmonoidBasis.closure_eq {M : Submonoid (FreeMonoid α)} {X : Set (FreeMonoid α)}
    (h : IsFreeSubmonoidBasis M X) : Submonoid.closure X = M := h.1

theorem IsFreeSubmonoidBasis.subset {M : Submonoid (FreeMonoid α)} {X : Set (FreeMonoid α)}
    (h : IsFreeSubmonoidBasis M X) : X ⊆ M := h.1 ▸ Submonoid.subset_closure

theorem IsFreeSubmonoidBasis.isCode {M : Submonoid (FreeMonoid α)} {X : Set (FreeMonoid α)}
    (h : IsFreeSubmonoidBasis M X) : IsCode X := isCode_iff_lift_injective.mpr h.2

theorem isFreeSubmonoidBasis_iff_closure_eq_and_isCode {M : Submonoid (FreeMonoid α)}
    {X : Set (FreeMonoid α)} : IsFreeSubmonoidBasis M X ↔ Submonoid.closure X = M ∧ IsCode X := by
  rw [isFreeSubmonoidBasis_iff, isCode_iff_lift_injective]

@[simp] theorem isFreeSubmonoidBasis_closure_iff {X : Set (FreeMonoid α)} :
    IsFreeSubmonoidBasis (Submonoid.closure X) X ↔ IsCode X := by
  simp [isFreeSubmonoidBasis_iff_closure_eq_and_isCode]

private noncomputable def mulEquivOfSubmonoid {M : Submonoid (FreeMonoid α)}
    {X : Set (FreeMonoid α)} (hcl : Submonoid.closure X = M)
    (hinj : Function.Injective (FreeMonoid.lift (Subtype.val : X → FreeMonoid α))) :
    FreeMonoid X ≃* M :=
  let f : FreeMonoid X →* M :=
    FreeMonoid.lift fun x : X ↦ (⟨x.1, hcl ▸ Submonoid.subset_closure x.2⟩ : M)
  have hcomp : M.subtype.comp f = FreeMonoid.lift (Subtype.val : X → FreeMonoid α) :=
    FreeMonoid.hom_eq fun x ↦ by simp [f]
  MulEquiv.ofBijective f ⟨fun _ _ hw ↦ hinj (by simpa [← hcomp] using congrArg M.subtype hw),
    fun ⟨m, hm⟩ ↦ by
      obtain ⟨w, hw⟩ := Submonoid.closure_eq_mrange X ▸ (hcl ▸ hm)
      refine ⟨w, Subtype.ext ?_⟩
      change M.subtype (f w) = m; rw [← MonoidHom.comp_apply, hcomp]; exact hw⟩

/-- Canonical monoid isomorphism `FreeMonoid X ≃* Submonoid.closure X` induced by a code `X`. -/
noncomputable def mulEquivOfIsCode {X : Set (FreeMonoid α)} (hX : IsCode X) :
    FreeMonoid X ≃* Submonoid.closure X :=
  mulEquivOfSubmonoid rfl (isCode_iff_lift_injective.mp hX)

theorem mulEquivOfIsCode_def {X : Set (FreeMonoid α)} (hX : IsCode X) :
    (mulEquivOfIsCode hX : FreeMonoid X →* Submonoid.closure X) = FreeMonoid.lift
      fun x : X ↦ (⟨x.1, Submonoid.subset_closure x.2⟩ : Submonoid.closure X) :=
  FreeMonoid.hom_eq fun _ ↦ rfl

@[simp] theorem mulEquivOfIsCode_of {X : Set (FreeMonoid α)} (hX : IsCode X) (x : X) :
    mulEquivOfIsCode hX (FreeMonoid.of x) = ⟨x.1, Submonoid.subset_closure x.2⟩ := by rfl

@[simp] theorem coe_mulEquivOfIsCode_apply {X : Set (FreeMonoid α)} (hX : IsCode X)
    (w : FreeMonoid X) :
    (mulEquivOfIsCode hX w : FreeMonoid α) = FreeMonoid.lift Subtype.val w := by
  have hcomp : (Submonoid.closure X).subtype.comp (mulEquivOfIsCode hX).toMonoidHom =
      FreeMonoid.lift (Subtype.val : X → FreeMonoid α) := FreeMonoid.hom_eq fun _ ↦ by simp
  simpa using congrArg (fun φ : FreeMonoid X →* FreeMonoid α ↦ φ w) hcomp

/-- Canonical isomorphism `FreeMonoid X ≃* M` induced by a free submonoid basis `X` of `M`. -/
noncomputable def IsFreeSubmonoidBasis.mulEquiv {M : Submonoid (FreeMonoid α)}
    {X : Set (FreeMonoid α)} (h : IsFreeSubmonoidBasis M X) : FreeMonoid X ≃* M :=
  mulEquivOfSubmonoid h.1 h.2

@[simp] theorem IsFreeSubmonoidBasis.mulEquiv_of {M : Submonoid (FreeMonoid α)}
    {X : Set (FreeMonoid α)} (h : IsFreeSubmonoidBasis M X) (x : X) :
    h.mulEquiv (FreeMonoid.of x) = ⟨x.1, h.subset x.2⟩ := by rfl

@[simp] theorem IsFreeSubmonoidBasis.coe_mulEquiv_apply {M : Submonoid (FreeMonoid α)}
    {X : Set (FreeMonoid α)} (h : IsFreeSubmonoidBasis M X) (w : FreeMonoid X) :
    (h.mulEquiv w : FreeMonoid α) = FreeMonoid.lift Subtype.val w := by
  have hcomp : M.subtype.comp h.mulEquiv.toMonoidHom =
      FreeMonoid.lift (Subtype.val : X → FreeMonoid α) := FreeMonoid.hom_eq fun _ ↦ by simp
  simpa using congrArg (fun φ : FreeMonoid X →* FreeMonoid α ↦ φ w) hcomp

/-- `X` is a free submonoid basis of `M` iff an isomorphism `FreeMonoid X ≃* M` sends
`of x ↦ x`. -/
theorem isFreeSubmonoidBasis_iff_exists_mulEquiv {M : Submonoid (FreeMonoid α)}
    {X : Set (FreeMonoid α)} : IsFreeSubmonoidBasis M X ↔
      ∃ e : FreeMonoid X ≃* M, ∀ x : X, (e (FreeMonoid.of x) : FreeMonoid α) = x.1 := by
  refine ⟨fun h ↦ ⟨h.mulEquiv, fun _ ↦ by simp⟩, fun ⟨e, he⟩ ↦ ?_⟩
  have hsub : X ⊆ M := fun x hx ↦ by simpa [he ⟨x, hx⟩] using (e (FreeMonoid.of ⟨x, hx⟩)).2
  have hcomp : M.subtype.comp e.toMonoidHom = FreeMonoid.lift (Subtype.val : X → FreeMonoid α) :=
    FreeMonoid.hom_eq fun x ↦ by simp [he x]
  refine ⟨le_antisymm (Submonoid.closure_le.mpr hsub) fun m hm ↦ ?_, fun w₁ w₂ hw ↦ ?_⟩
  · rw [Submonoid.closure_eq_mrange]; refine ⟨e.symm ⟨m, hm⟩, ?_⟩
    rw [← hcomp, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.apply_symm_apply]; rfl
  · apply e.injective; apply M.subtype_injective
    change (M.subtype.comp e.toMonoidHom) w₁ = (M.subtype.comp e.toMonoidHom) w₂; rwa [hcomp]

/-- A subset `X : Set (FreeMonoid α)` is a minimal generating set of `M` if
`Submonoid.closure X = M` and no proper subset of `X` generates `M`. -/
def IsMinimalGeneratingSet (M : Submonoid (FreeMonoid α)) (X : Set (FreeMonoid α)) : Prop :=
  Submonoid.closure X = M ∧ ∀ Y ⊂ X, Submonoid.closure Y ≠ M

theorem isMinimalGeneratingSet_def (M : Submonoid (FreeMonoid α)) (X : Set (FreeMonoid α)) :
    IsMinimalGeneratingSet M X =
      (Submonoid.closure X = M ∧ ∀ Y ⊂ X, Submonoid.closure Y ≠ M) := (rfl)

@[simp] theorem isMinimalGeneratingSet_iff {M : Submonoid (FreeMonoid α)}
    {X : Set (FreeMonoid α)} : IsMinimalGeneratingSet M X ↔
      Submonoid.closure X = M ∧ ∀ Y ⊂ X, Submonoid.closure Y ≠ M := Iff.rfl

/-- An element `x` of `M : Submonoid (FreeMonoid α)` is atomic if `x ∈ M`, `x ≠ 1`, and `x` is
not a product of two non-identity elements of `M`. -/
def IsAtomic (M : Submonoid (FreeMonoid α)) (x : FreeMonoid α) : Prop :=
  x ∈ M ∧ x ≠ 1 ∧ ∀ y ∈ M, ∀ z ∈ M, y ≠ 1 → z ≠ 1 → y * z ≠ x

theorem isAtomic_def (M : Submonoid (FreeMonoid α)) (x : FreeMonoid α) :
    IsAtomic M x = (x ∈ M ∧ x ≠ 1 ∧ ∀ y ∈ M, ∀ z ∈ M, y ≠ 1 → z ≠ 1 → y * z ≠ x) := (rfl)

@[simp] theorem isAtomic_iff {M : Submonoid (FreeMonoid α)} {x : FreeMonoid α} :
    IsAtomic M x ↔ x ∈ M ∧ x ≠ 1 ∧ ∀ y ∈ M, ∀ z ∈ M, y ≠ 1 → z ≠ 1 → y * z ≠ x := Iff.rfl

/-- Every generating set of `M` contains all atomic elements of `M`. -/
theorem atomic_subset_of_closure_eq {M : Submonoid (FreeMonoid α)} {X : Set (FreeMonoid α)}
    (hX : Submonoid.closure X = M) : {x | IsAtomic M x} ⊆ X := fun x hx ↦ by
  refine Submonoid.closure_induction (motive := fun w _ ↦ IsAtomic M w → w ∈ X)
    (fun _ h _ ↦ h) (fun h1 ↦ absurd rfl h1.2.1) ?_ (hX ▸ hx.1) hx
  intro y z hy hz ihy ihz hyz
  by_cases hy1 : y = 1; · subst hy1; rw [one_mul] at hyz ⊢; exact ihz hyz
  by_cases hz1 : z = 1; · subst hz1; rw [mul_one] at hyz ⊢; exact ihy hyz
  exact absurd rfl (hyz.2.2 y (hX ▸ hy) z (hX ▸ hz) hy1 hz1)

/-- Every submonoid `M` of `FreeMonoid α` is generated by its set of atomic elements. -/
theorem closure_atomic_eq (M : Submonoid (FreeMonoid α)) :
    Submonoid.closure {x | IsAtomic M x} = M := by
  refine le_antisymm (Submonoid.closure_le.mpr fun _ hx ↦ hx.1) fun x hxM ↦ ?_
  have hlen : ∀ n : ℕ, ∀ w : FreeMonoid α, w.toList.length = n → w ∈ M →
      w ∈ Submonoid.closure {u | IsAtomic M u} := fun n ↦ by
    refine Nat.strong_induction_on n fun m ih w hwm hwM ↦ ?_
    by_cases hw1 : w = 1; · subst hw1; exact Submonoid.one_mem _
    by_cases hwat : IsAtomic M w; · exact Submonoid.subset_closure hwat
    simp only [isAtomic_iff, not_and, not_forall, not_not] at hwat
    obtain ⟨y, hyM, z, hzM, hy1, hz1, hyz⟩ := hwat hwM hw1
    have hpos : ∀ {u : FreeMonoid α}, u ≠ 1 → 0 < u.toList.length := fun hu ↦
      Nat.pos_iff_ne_zero.mpr fun h0 ↦ hu (eq_one_of_len_zero h0)
    have hsum : y.toList.length + z.toList.length = m := by
      rw [← hwm, ← hyz, toList_mul, List.length_append]
    have hy0 := hpos hy1; have hz0 := hpos hz1
    exact hyz ▸ (Submonoid.closure _).mul_mem
      (ih y.toList.length (by omega) y rfl hyM) (ih z.toList.length (by omega) z rfl hzM)
  exact hlen x.toList.length x rfl hxM

/-- A subset `X` is a minimal generating set of `M` iff `X` equals `{x | IsAtomic M x}`. -/
theorem minimalGeneratingSet_iff_eq_atomic {M : Submonoid (FreeMonoid α)}
    {X : Set (FreeMonoid α)} : IsMinimalGeneratingSet M X ↔ X = {x | IsAtomic M x} := by
  refine ⟨fun ⟨hX, hmin⟩ ↦ ?_, fun h ↦ h ▸ ⟨closure_atomic_eq M,
    fun Y hY hcl ↦ hY.not_subset (atomic_subset_of_closure_eq hcl)⟩⟩
  by_contra hne
  exact hmin _ (Set.ssubset_iff_subset_ne.mpr
    ⟨atomic_subset_of_closure_eq hX, fun h ↦ hne h.symm⟩) (closure_atomic_eq M)

/-- Every free submonoid basis of `M` consists precisely of the atomic elements of `M`. -/
theorem IsFreeSubmonoidBasis.eq_atomic {M : Submonoid (FreeMonoid α)} {B : Set (FreeMonoid α)}
    (hB : IsFreeSubmonoidBasis M B) : B = {x | IsAtomic M x} := by
  refine le_antisymm ?_ (atomic_subset_of_closure_eq hB.1)
  intro b hbB
  refine ⟨hB.subset hbB, fun hb1 ↦ one_notMem_of_isCode hB.isCode (hb1 ▸ hbB),
    fun y hyM z hzM hy1 hz1 hyz ↦ ?_⟩
  obtain ⟨ly, hlyB, hlyp⟩ := Submonoid.exists_list_of_mem_closure (hB.1 ▸ hyM)
  obtain ⟨lz, hlzB, hlzp⟩ := Submonoid.exists_list_of_mem_closure (hB.1 ▸ hzM)
  have hlyne : ly ≠ [] := fun h ↦ hy1 (by simpa [h] using hlyp.symm)
  have hlzne : lz ≠ [] := fun h ↦ hz1 (by simpa [h] using hlzp.symm)
  have hlen := congrArg List.length (hB.isCode (ly ++ lz) [b] (by simp [hlyne]) (by simp)
    (fun x hx ↦ (List.mem_append.mp hx).elim (hlyB x) (hlzB x)) (by simp [hbB])
    (by simp [hlyp, hlzp, hyz]))
  simp only [List.length_append, List.length_singleton] at hlen
  have := List.length_pos_iff.mpr hlyne; have := List.length_pos_iff.mpr hlzne; omega

/-- Every free submonoid basis of `M` is a minimal generating set of `M`. -/
theorem IsFreeSubmonoidBasis.isMinimalGeneratingSet {M : Submonoid (FreeMonoid α)}
    {B : Set (FreeMonoid α)} (hB : IsFreeSubmonoidBasis M B) : IsMinimalGeneratingSet M B :=
  minimalGeneratingSet_iff_eq_atomic.mpr hB.eq_atomic

/-- A free submonoid of `FreeMonoid α` admits at most one free submonoid basis. -/
theorem IsFreeSubmonoidBasis.unique {M : Submonoid (FreeMonoid α)}
    {B₁ B₂ : Set (FreeMonoid α)} (h₁ : IsFreeSubmonoidBasis M B₁)
    (h₂ : IsFreeSubmonoidBasis M B₂) : B₁ = B₂ :=
  h₁.eq_atomic.trans h₂.eq_atomic.symm

/-- **Berstel–Perrin theorem**: `X` is a code iff `X` is a free submonoid basis of
`Submonoid.closure X`, iff `Submonoid.closure X` admits a free submonoid basis and `X` is a
minimal generating set of `Submonoid.closure X`. -/
theorem isCode_tfae (X : Set (FreeMonoid α)) :
    List.TFAE [ IsCode X, IsFreeSubmonoidBasis (Submonoid.closure X) X,
      (∃ B, IsFreeSubmonoidBasis (Submonoid.closure X) B) ∧
        IsMinimalGeneratingSet (Submonoid.closure X) X ] := by
  apply List.tfae_of_forall (b := IsCode X)
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact isFreeSubmonoidBasis_closure_iff
  · refine ⟨fun ⟨⟨B, hB⟩, hmin⟩ ↦ ((minimalGeneratingSet_iff_eq_atomic.mp hmin).trans
      hB.eq_atomic.symm) ▸ hB.isCode, fun hX ↦ ?_⟩
    have hbasis := isFreeSubmonoidBasis_closure_iff.mpr hX
    exact ⟨⟨X, hbasis⟩, hbasis.isMinimalGeneratingSet⟩

/-- The binary prefix set `{of true, of false * of true}` is a code. -/
theorem isCode_pair_true_false_true :
    IsCode ({of true, of false * of true} : Set (FreeMonoid Bool)) := by
  rw [isCode_iff_list_prod_inj]; intro l₁
  induction l₁ with
  | nil =>
    rintro (_ | ⟨b, t₂⟩) _ hl₂ hprod; · rfl
    · have hlen := congrArg (fun w : FreeMonoid Bool ↦ w.toList.length) hprod
      rcases hl₂ b (by simp) with rfl | rfl <;> simp [toList_mul] at hlen
  | cons a t₁ ih =>
    rintro (_ | ⟨b, t₂⟩) hl₁ hl₂ hprod
    · have hlen := congrArg (fun w : FreeMonoid Bool ↦ w.toList.length) hprod
      rcases hl₁ a (by simp) with rfl | rfl <;> simp [toList_mul] at hlen
    · have hhead := congrArg (fun w : FreeMonoid Bool ↦ w.toList.head?) hprod
      have htail : ∀ c : FreeMonoid Bool, c * t₁.prod = c * t₂.prod → t₁ = t₂ := fun _ h ↦
        ih t₂ (fun _ hx ↦ hl₁ _ (by simp [hx])) (fun _ hx ↦ hl₂ _ (by simp [hx]))
          (mul_left_cancel h)
      rcases hl₁ a (by simp) with rfl | rfl <;> rcases hl₂ b (by simp) with rfl | rfl
      · rw [htail (of true) (by simpa [List.prod_cons] using hprod)]
      · exfalso; simp [List.prod_cons, toList_mul, toList_of] at hhead
      · exfalso; simp [List.prod_cons, toList_mul, toList_of] at hhead
      · rw [htail (of false * of true) (by simpa [List.prod_cons] using hprod)]

/-- The binary set `{of true, of true * of true}` is not a code. -/
theorem not_isCode_pair_true_true_true :
    ¬ IsCode ({of true, of true * of true} : Set (FreeMonoid Bool)) := fun h ↦ by
  have hlen := congrArg List.length
    (h [of true, of true] [of true * of true] (by simp) (by simp) (by simp) (by simp) (by simp))
  simp at hlen

/-- The submonoid generated by `{of true, of true * of true}` admits `{of true}` as a basis. -/
theorem exists_isFreeSubmonoidBasis_pair_true_true_true :
    ∃ B, IsFreeSubmonoidBasis
      (Submonoid.closure ({of true, of true * of true} : Set (FreeMonoid Bool))) B := by
  refine ⟨{of true}, le_antisymm (Submonoid.closure_mono (by simp))
    (Submonoid.closure_le.mpr ?_), isCode_iff_lift_injective.mp (isCode_singleton (of_ne_one _))⟩
  rintro x (rfl | rfl); · exact Submonoid.subset_closure (by simp)
  · exact (Submonoid.closure _).mul_mem (Submonoid.subset_closure (by simp))
      (Submonoid.subset_closure (by simp))

/-- `{of true, of true * of true}` fails to be a minimal generating set of its closure. -/
theorem not_isMinimalGeneratingSet_pair_true_true_true :
    ¬ IsMinimalGeneratingSet
      (Submonoid.closure ({of true, of true * of true} : Set (FreeMonoid Bool)))
      {of true, of true * of true} := fun hmin ↦ by
  have hiff : (_ ∧ _) ↔ IsCode ({of true, of true * of true} : Set (FreeMonoid Bool)) :=
    (isCode_tfae _).out 3 1
  exact not_isCode_pair_true_true_true (hiff.mp
    ⟨exists_isFreeSubmonoidBasis_pair_true_true_true, hmin⟩)

/-- `{of true ^ 2, of true ^ 3}` is a minimal generating set of the submonoid it generates. -/
theorem isMinimalGeneratingSet_pair_sq_cube :
    IsMinimalGeneratingSet
      (Submonoid.closure ({of true ^ 2, of true ^ 3} : Set (FreeMonoid Bool)))
      {of true ^ 2, of true ^ 3} := by
  have h2 : ∀ {w : FreeMonoid Bool}, w ∈ Submonoid.closure
      ({of true ^ 2, of true ^ 3} : Set (FreeMonoid Bool)) → w = 1 ∨ 2 ≤ w.toList.length :=
    fun hw ↦ Submonoid.closure_induction (motive := fun x _ ↦ x = 1 ∨ 2 ≤ x.toList.length)
      (fun x hx ↦ Or.inr (by rcases hx with rfl | rfl <;> simp [pow_succ, pow_zero, toList_mul]))
      (Or.inl rfl) (fun a b _ _ ha hb ↦ by
        rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> simp [toList_mul] <;> omega) hw
  rw [minimalGeneratingSet_iff_eq_atomic]; refine le_antisymm ?_ (atomic_subset_of_closure_eq rfl)
  rintro x hxM
  refine ⟨Submonoid.subset_closure hxM, fun h1 ↦ by rcases hxM with rfl | rfl <;>
    simp [pow_succ, pow_zero] at h1, fun y hy z hz hy1 hz1 hyz ↦ ?_⟩
  rcases h2 hy with rfl | hy2; · exact hy1 rfl
  rcases h2 hz with rfl | hz2; · exact hz1 rfl
  have hlen := congrArg (fun w : FreeMonoid Bool ↦ w.toList.length) hyz
  rcases hxM with rfl | rfl <;> simp [pow_succ, pow_zero, toList_mul] at hlen <;> omega

/-- `{of true ^ 2, of true ^ 3}` is not a code. -/
theorem not_isCode_pair_sq_cube :
    ¬ IsCode ({of true ^ 2, of true ^ 3} : Set (FreeMonoid Bool)) := fun h ↦ by
  have hprod : ([of true ^ 2, of true ^ 2, of true ^ 2] : List (FreeMonoid Bool)).prod =
      ([of true ^ 3, of true ^ 3] : List (FreeMonoid Bool)).prod := by
    simp only [List.prod_cons, List.prod_nil, mul_one]; rw [← pow_add, ← pow_add, ← pow_add]
  have hlen := congrArg List.length (h [of true ^ 2, of true ^ 2, of true ^ 2]
    [of true ^ 3, of true ^ 3] (by simp) (by simp) (by simp) (by simp) hprod)
  simp at hlen

/-- The submonoid generated by `{of true ^ 2, of true ^ 3}` admits no free submonoid basis. -/
theorem not_exists_isFreeSubmonoidBasis_pair_sq_cube :
    ¬ ∃ B, IsFreeSubmonoidBasis
      (Submonoid.closure ({of true ^ 2, of true ^ 3} : Set (FreeMonoid Bool))) B := fun hB ↦ by
  have hiff : (_ ∧ _) ↔ IsCode ({of true ^ 2, of true ^ 3} : Set (FreeMonoid Bool)) :=
    (isCode_tfae _).out 3 1
  exact not_isCode_pair_sq_cube (hiff.mp ⟨hB, isMinimalGeneratingSet_pair_sq_cube⟩)

end FreeMonoid
