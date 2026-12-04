module

public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Parameter Words, Rigid Surjections, and the Graham–Rothschild Theorem

Reusable combinatorial and order-theoretic Ramsey infrastructure for Graham–Rothschild parameter
words (`Combinatorics.ParamWord`) and rigid surjections (`Order.IsRigidSurjection`,
`Order.RigidSurjection`), proved under standard Lean axioms on top of the Hales–Jewett theorem
(`Combinatorics.Line.exists_mono_in_high_dimension`).

## Main declarations

- `Combinatorics.ParamWord`: `m`-parameter words of length `n` over an alphabet `α`, with parameter
  surjectivity and strictly increasing first-occurrence order, equipped with `DecidableEq`,
  `Finite`, and `Fintype` instances.
- `Combinatorics.ParamWord.id`, `Combinatorics.ParamWord.comp`, `Combinatorics.ParamWord.map`,
  `Combinatorics.ParamWord.mapEquiv`: identity parameter word, substitution composition, category
  laws (`id_comp`, `comp_id`, `comp_assoc`), and alphabet functoriality.
- `Combinatorics.ParamWord.firstOcc`, `Combinatorics.ParamWord.strictMono_firstOcc`,
  `Combinatorics.ParamWord.isEmpty_of_lt`, `Combinatorics.ParamWord.eq_id`,
  `Combinatorics.ParamWord.equivFun`, `Combinatorics.ParamWord.equivLine`: first-occurrence API,
  below-diagonal emptiness, diagonal uniqueness, and canonical equivalences at `m = 0` and `m = 1`.
- `Combinatorics.ParamWord.IsMono`, `Combinatorics.ParamWord.exists_mono_in_high_dimension_fin`,
  `Combinatorics.ParamWord.exists_mono_in_high_dimension`: monochromatic parameter words and the
  Graham–Rothschild theorem via Shelah's cube-collapsing induction, together with the exact binary
  threshold evaluation (`not_forall_exists_mono_fin2_dim1`, `exists_mono_fin2_dim2`).
- `Order.IsRigidSurjection`, `Order.isRigidSurjection_iff_forall_le`,
  `Order.isRigidSurjection_iff_min_preimage_le`, `Order.RigidSurjection`,
  `Order.RigidSurjection.equivParamWordPEmpty`: rigid surjections between preordered sets,
  downward-lifting and minimum-preimage characterizations, category structure, and contravariant
  duality with empty-alphabet parameter words.
- `Order.RigidSurjection.exists_ramsey_fin`, `Order.RigidSurjection.exists_ramsey`: the Dual Ramsey
  theorem for rigid surjections between finite linear orders, together with concrete separation and
  small-dimension sharpness witnesses (`Order.isRigidSurjection_nonMonotone_fin3_fin2`,
  `Order.surjective_not_isRigidSurjection_fin3_fin2`,
  `Order.RigidSurjection.not_ramsey_fin3_fin2_fin3`).
-/

public section

namespace Combinatorics

/-! ### 1. Parameter Words, First Occurrences, and Category Structure -/

/-- An `m`-parameter word of length `n` over an alphabet `α` is a coordinate word
`Fin n → α ⊕ Fin m` in which every parameter `j : Fin m` occurs at least once and first occurrences
of parameters appear in strictly increasing coordinate order. -/
@[ext]
structure ParamWord (α : Type*) (m n : ℕ) where
  /-- Underlying coordinate word taking values in alphabet `α` or parameters `Fin m`. -/
  idxFun : Fin n → α ⊕ Fin m
  /-- Every parameter in `Fin m` occurs at least once. -/
  surj : ∀ j : Fin m, ∃ i : Fin n, idxFun i = Sum.inr j
  /-- First occurrences of parameters are strictly increasing: whenever `j₁ < j₂` and
  `idxFun i = Sum.inr j₂`, some `i' < i` satisfies `idxFun i' = Sum.inr j₁`. -/
  asc : ∀ {i : Fin n} {j₁ j₂ : Fin m}, j₁ < j₂ → idxFun i = Sum.inr j₂ →
    ∃ i' : Fin n, i' < i ∧ idxFun i' = Sum.inr j₁

namespace ParamWord

@[simp] lemma idxFun_inj {α : Type*} {m n : ℕ} {w₁ w₂ : ParamWord α m n} :
    w₁.idxFun = w₂.idxFun ↔ w₁ = w₂ := ⟨ParamWord.ext, congrArg idxFun⟩

/-- Decidable equality on `ParamWord α m n` when `α` has decidable equality. -/
instance instDecidableEq {α : Type*} [DecidableEq α] {m n : ℕ} :
    DecidableEq (ParamWord α m n) :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.idxFun = w₂.idxFun) idxFun_inj

/-- Computable `Fintype` structure on `ParamWord α m n` for a finite decidable alphabet `α`. -/
instance instFintype {α : Type*} [Fintype α] [DecidableEq α] {m n : ℕ} :
    Fintype (ParamWord α m n) :=
  Fintype.ofEquiv
    { f : Fin n → α ⊕ Fin m //
      (∀ j : Fin m, ∃ i : Fin n, f i = Sum.inr j) ∧
      (∀ (i : Fin n) (j₁ j₂ : Fin m), j₁ < j₂ → f i = Sum.inr j₂ →
        ∃ i' : Fin n, i' < i ∧ f i' = Sum.inr j₁) }
    { toFun := fun x ↦ ⟨x.1, x.2.1, fun hj hi ↦ x.2.2 _ _ _ hj hi⟩
      invFun := fun w ↦ ⟨w.idxFun, w.surj, fun _ _ _ hj hi ↦ w.asc hj hi⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Finiteness of `ParamWord α m n` for a finite alphabet `α`. -/
instance instFinite {α : Type*} [Finite α] {m n : ℕ} : Finite (ParamWord α m n) := by
  classical cases nonempty_fintype α; exact Finite.of_fintype (ParamWord α m n)

/-- The identity `n`-parameter word of length `n` over `α`, sending coordinate `i` to parameter `i`.
-/
def id (α : Type*) (n : ℕ) : ParamWord α n n :=
  ⟨Sum.inr, fun j ↦ ⟨j, rfl⟩, fun {_ j₁ _} hj hi ↦ ⟨j₁, by cases hi; exact hj, rfl⟩⟩

/-- Definitional characterization of `ParamWord.id`. -/
lemma id_def (α : Type*) (n : ℕ) :
    (ParamWord.id α n).idxFun = (Sum.inr : Fin n → α ⊕ Fin n) := by rfl

@[simp, grind =] lemma id_idxFun (α : Type*) (n : ℕ) (i : Fin n) :
    (ParamWord.id α n).idxFun i = Sum.inr i := by rfl

/-- `ParamWord α n n` is inhabited by `ParamWord.id α n`. -/
instance instInhabitedSelf (α : Type*) (n : ℕ) : Inhabited (ParamWord α n n) :=
  ⟨ParamWord.id α n⟩

section Category

variable {α β γ : Type*}

private lemma elim_inl_eq_inr_iff {k m : ℕ} {x : α ⊕ Fin m} {u : Fin m → α ⊕ Fin k} {r : Fin k} :
    x.elim Sum.inl u = Sum.inr r ↔ ∃ j : Fin m, x = Sum.inr j ∧ u j = Sum.inr r := by
  cases x <;> simp

/-- Substitution composition of parameter words: `v.comp u` substitutes the `m` coordinates of `u`
into the `m` parameter positions of `v`. -/
def comp {k m n : ℕ} (v : ParamWord α m n) (u : ParamWord α k m) : ParamWord α k n where
  idxFun i := (v.idxFun i).elim Sum.inl u.idxFun
  surj r := let ⟨j, hj⟩ := u.surj r; let ⟨i, hi⟩ := v.surj j; ⟨i, by simp [hi, hj]⟩
  asc {_ _ _} hr hi := by
    obtain ⟨j₂, hv₂, hu₂⟩ := elim_inl_eq_inr_iff.mp hi
    obtain ⟨j₁, hj, hu₁⟩ := u.asc hr hu₂
    obtain ⟨i', hi', hv₁⟩ := v.asc hj hv₂
    exact ⟨i', hi', by simp [hv₁, hu₁]⟩

/-- Definitional characterization of `ParamWord.comp`. -/
lemma comp_def {k m n : ℕ} (v : ParamWord α m n) (u : ParamWord α k m) :
    (v.comp u).idxFun = fun i ↦ (v.idxFun i).elim Sum.inl u.idxFun := by rfl

@[simp, grind =] lemma comp_idxFun {k m n : ℕ} (v : ParamWord α m n) (u : ParamWord α k m)
    (i : Fin n) : (v.comp u).idxFun i = (v.idxFun i).elim Sum.inl u.idxFun := by rfl

@[simp, grind =] lemma id_comp {k m : ℕ} (u : ParamWord α k m) :
    (ParamWord.id α m).comp u = u := by ext i; rfl

@[simp, grind =] lemma comp_id {m n : ℕ} (v : ParamWord α m n) :
    v.comp (ParamWord.id α m) = v := by ext i; rcases h : v.idxFun i with a | j <;> simp [h]

@[simp, grind =] lemma comp_assoc {k l m n : ℕ} (w : ParamWord α m n) (v : ParamWord α l m)
    (u : ParamWord α k l) : (w.comp v).comp u = w.comp (v.comp u) := by
  ext i; rcases h : w.idxFun i with a | j <;> simp [h]

/-- Pushforward of a parameter word along a map `f : α → β` on the constant alphabet. -/
def map {m n : ℕ} (f : α → β) (w : ParamWord α m n) : ParamWord β m n where
  idxFun i := (w.idxFun i).map f _root_.id
  surj j := let ⟨i, hi⟩ := w.surj j; ⟨i, by simp [hi]⟩
  asc {i _ j₂} hj hi := by
    have hw : w.idxFun i = Sum.inr j₂ := by rcases h : w.idxFun i with a | j <;> simp_all
    obtain ⟨i', hi', hw'⟩ := w.asc hj hw
    exact ⟨i', hi', by simp [hw']⟩

/-- Definitional characterization of `ParamWord.map`. -/
lemma map_def {m n : ℕ} (f : α → β) (w : ParamWord α m n) :
    (w.map f).idxFun = fun i ↦ (w.idxFun i).map f _root_.id := by rfl

@[simp, grind =] lemma map_idxFun {m n : ℕ} (f : α → β) (w : ParamWord α m n) (i : Fin n) :
    (w.map f).idxFun i = (w.idxFun i).map f _root_.id := by rfl

@[simp] lemma map_id {m n : ℕ} (w : ParamWord α m n) : w.map _root_.id = w := by
  ext i; rcases h : w.idxFun i with a | j <;> simp [h]

@[simp] lemma map_map {m n : ℕ} (g : β → γ) (f : α → β) (w : ParamWord α m n) :
    (w.map f).map g = w.map (g ∘ f) := by
  ext i; rcases h : w.idxFun i with a | j <;> simp [h]

@[simp] lemma map_paramWord_id {n : ℕ} (f : α → β) :
    (ParamWord.id α n).map f = ParamWord.id β n := by ext i; rfl

@[simp] lemma map_comp {k m n : ℕ} (f : α → β) (v : ParamWord α m n) (u : ParamWord α k m) :
    (v.comp u).map f = (v.map f).comp (u.map f) := by
  ext i; rcases h : v.idxFun i with a | j <;> simp [h]

/-- Alphabet equivalence induces an equivalence on parameter words. -/
def mapEquiv (e : α ≃ β) (m n : ℕ) : ParamWord α m n ≃ ParamWord β m n :=
  ⟨map e, map e.symm, fun w ↦ by simp [map_map], fun w ↦ by simp [map_map]⟩

@[simp] lemma mapEquiv_apply (e : α ≃ β) {m n : ℕ} (w : ParamWord α m n) :
    mapEquiv e m n w = w.map e := by rfl

@[simp] lemma mapEquiv_symm_apply (e : α ≃ β) {m n : ℕ} (w : ParamWord β m n) :
    (mapEquiv e m n).symm w = w.map e.symm := by rfl

end Category

/-! ### 2. First-Occurrence Map and Boundary Identifications -/

section FirstOccAndBoundaries

variable {α : Type*}

private lemma sum_elim_beq_iff {m : ℕ} {x : α ⊕ Fin m} {j : Fin m} :
    Sum.elim (fun _ ↦ false) (· == j) x = true ↔ x = Sum.inr j := by cases x <;> simp

private lemma filter_inr_nonempty {m n : ℕ} (w : ParamWord α m n) (j : Fin m) :
    (Finset.univ.filter fun i : Fin n ↦
      Sum.elim (fun _ ↦ false) (· == j) (w.idxFun i) = true).Nonempty :=
  let ⟨i, hi⟩ := w.surj j; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, sum_elim_beq_iff.mpr hi⟩⟩

/-- The minimum coordinate `i : Fin n` at which parameter `j : Fin m` occurs in `w`. -/
def firstOcc {m n : ℕ} (w : ParamWord α m n) (j : Fin m) : Fin n :=
  (Finset.univ.filter fun i : Fin n ↦
    Sum.elim (fun _ ↦ false) (· == j) (w.idxFun i) = true).min' (filter_inr_nonempty w j)

/-- Definitional characterization of `ParamWord.firstOcc`. -/
lemma firstOcc_def {m n : ℕ} (w : ParamWord α m n) (j : Fin m) :
    w.firstOcc j =
      (Finset.univ.filter fun i : Fin n ↦
        Sum.elim (fun _ ↦ false) (· == j) (w.idxFun i) = true).min'
        (by obtain ⟨i, hi⟩ := w.surj j
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi]⟩⟩) := by rfl

/-- Coordinate `w.firstOcc j` carries parameter `j`. -/
@[simp] theorem idxFun_firstOcc {m n : ℕ} (w : ParamWord α m n) (j : Fin m) :
    w.idxFun (w.firstOcc j) = Sum.inr j := by
  let s := Finset.univ.filter fun i : Fin n ↦
    Sum.elim (fun _ ↦ false) (· == j) (w.idxFun i) = true
  exact sum_elim_beq_iff.mp (Finset.mem_filter.mp (s.min'_mem (filter_inr_nonempty w j))).2

/-- `w.firstOcc j` is less than or equal to every coordinate carrying parameter `j`. -/
theorem firstOcc_le_of_idxFun_eq {m n : ℕ} {w : ParamWord α m n} {i : Fin n} {j : Fin m}
    (h : w.idxFun i = Sum.inr j) : w.firstOcc j ≤ i :=
  Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, sum_elim_beq_iff.mpr h⟩)

/-- No coordinate strictly preceding `w.firstOcc j` carries parameter `j`. -/
theorem idxFun_ne_inr_of_lt_firstOcc {m n : ℕ} {w : ParamWord α m n} {i : Fin n} {j : Fin m}
    (h : i < w.firstOcc j) : w.idxFun i ≠ Sum.inr j :=
  fun hi ↦ not_le_of_gt h (firstOcc_le_of_idxFun_eq hi)

/-- Exact characterization of `w.firstOcc j = i`. -/
theorem firstOcc_eq_iff {m n : ℕ} {w : ParamWord α m n} {i : Fin n} {j : Fin m} :
    w.firstOcc j = i ↔ w.idxFun i = Sum.inr j ∧ ∀ i' < i, w.idxFun i' ≠ Sum.inr j := by
  refine ⟨fun h ↦
    ⟨h ▸ w.idxFun_firstOcc j, fun i' hi' ↦ w.idxFun_ne_inr_of_lt_firstOcc (h ▸ hi')⟩, ?_⟩
  rintro ⟨hi, hlt⟩
  apply le_antisymm (firstOcc_le_of_idxFun_eq hi)
  by_contra! hgt; exact hlt (w.firstOcc j) hgt (w.idxFun_firstOcc j)

/-- The first-occurrence map `w.firstOcc : Fin m → Fin n` is strictly monotone. -/
theorem strictMono_firstOcc {m n : ℕ} (w : ParamWord α m n) : StrictMono w.firstOcc :=
  fun _ _ hj ↦ let ⟨_, hi', hfun⟩ := w.asc hj (w.idxFun_firstOcc _)
    lt_of_le_of_lt (firstOcc_le_of_idxFun_eq hfun) hi'

private lemma strictMono_fin_val_le {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f) :
    ∀ j : Fin m, j.1 ≤ (f j).1 := by
  intro ⟨j, hj⟩
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hval : (f ⟨j, Nat.lt_of_succ_lt hj⟩).1 < (f ⟨j + 1, hj⟩).1 := hf (Nat.lt_succ_self j)
    have hprev := ih (Nat.lt_of_succ_lt hj)
    dsimp only at hprev ⊢; omega

/-- Every parameter `j : Fin m` has first occurrence at coordinate index at least `j.1`. -/
theorem val_le_firstOcc {m n : ℕ} (w : ParamWord α m n) (j : Fin m) :
    j.1 ≤ (w.firstOcc j).1 := strictMono_fin_val_le w.strictMono_firstOcc j

@[simp] lemma firstOcc_id (α : Type*) (n : ℕ) (j : Fin n) :
    (ParamWord.id α n).firstOcc j = j :=
  firstOcc_eq_iff.mpr ⟨by simp, fun _ hi h ↦ ne_of_lt hi (Sum.inr.inj h)⟩

/-- Existence of an `m`-parameter word of length `n` forces `m ≤ n`. -/
theorem le_of_nonempty {m n : ℕ} (w : ParamWord α m n) : m ≤ n := by
  simpa using Fintype.card_le_of_injective w.firstOcc w.strictMono_firstOcc.injective

/-- When `n < m`, `ParamWord α m n` is empty. -/
theorem isEmpty_of_lt {m n : ℕ} (h : n < m) : IsEmpty (ParamWord α m n) :=
  ⟨fun w ↦ (not_le_of_gt h w.le_of_nonempty).elim⟩

/-- The only `n`-parameter word of length `n` over `α` is `ParamWord.id α n`. -/
theorem eq_id {n : ℕ} (w : ParamWord α n n) : w = ParamWord.id α n := by
  have hrev : StrictMono fun j : Fin n ↦ (w.firstOcc j.rev).rev :=
    fun _ _ h ↦ Fin.rev_lt_rev.mpr (w.strictMono_firstOcc (Fin.rev_lt_rev.mpr h))
  have hfirst : ∀ i : Fin n, w.firstOcc i = i := fun i ↦ by
    apply Fin.ext
    have h₁ := w.val_le_firstOcc i
    have h₂ := strictMono_fin_val_le hrev i.rev
    simp only [Fin.rev_rev, Fin.val_rev] at h₂
    have hi := i.2; have hfi := (w.firstOcc i).2; omega
  ext i; rw [← hfirst i, w.idxFun_firstOcc, hfirst i, id_idxFun]

/-- `ParamWord α n n` is a subsingleton for every alphabet `α` and dimension `n`. -/
instance instSubsingletonSelf (α : Type*) (n : ℕ) : Subsingleton (ParamWord α n n) :=
  ⟨fun w₁ w₂ ↦ w₁.eq_id.trans w₂.eq_id.symm⟩

/-- Zero-parameter words of length `n` over `α` correspond bijectively to `Fin n → α`. -/
def equivFun (α : Type*) (n : ℕ) : ParamWord α 0 n ≃ (Fin n → α) where
  toFun u i := (u.idxFun i).elim _root_.id Fin.elim0
  invFun f := ⟨fun i ↦ Sum.inl (f i), fun j ↦ j.elim0, fun {_ j₁ _} _ _ ↦ j₁.elim0⟩
  left_inv u := by
    ext i; dsimp only; rcases h : u.idxFun i with a | j <;> [rfl; exact j.elim0]
  right_inv _ := rfl

@[simp] lemma equivFun_apply {n : ℕ} (u : ParamWord α 0 n) (i : Fin n) :
    equivFun α n u i = (u.idxFun i).elim _root_.id Fin.elim0 := by rfl

@[simp] lemma equivFun_symm_apply_idxFun {n : ℕ} (f : Fin n → α) (i : Fin n) :
    ((equivFun α n).symm f).idxFun i = Sum.inl (f i) := by rfl

/-- One-parameter words of length `n` over `α` correspond bijectively to combinatorial lines
`Combinatorics.Line α (Fin n)`. -/
def equivLine (α : Type*) (n : ℕ) : ParamWord α 1 n ≃ Line α (Fin n) where
  toFun w := ⟨fun i ↦ (w.idxFun i).elim some (fun _ ↦ none),
    let ⟨i, hi⟩ := w.surj 0; ⟨i, by simp [hi]⟩⟩
  invFun l := ⟨fun i ↦ (l.idxFun i).elim (Sum.inr 0) Sum.inl,
    fun j ↦ let ⟨i, hi⟩ := l.proper; ⟨i, by rw [Subsingleton.elim j 0]; simp [hi]⟩,
    fun {_ _ _} hj _ ↦ absurd hj (by omega)⟩
  left_inv w := by
    ext i; dsimp only
    rcases h : w.idxFun i with a | j
    · rfl
    · rw [Subsingleton.elim j 0]; rfl
  right_inv l := by ext i; dsimp only; rcases h : l.idxFun i with _ | a <;> rfl

@[simp] lemma equivLine_apply_idxFun {n : ℕ} (w : ParamWord α 1 n) (i : Fin n) :
    (equivLine α n w).idxFun i = (w.idxFun i).elim some (fun _ ↦ none) := by rfl

@[simp] lemma equivLine_symm_apply_idxFun {n : ℕ} (l : Line α (Fin n)) (i : Fin n) :
    ((equivLine α n).symm l).idxFun i = (l.idxFun i).elim (Sum.inr 0) Sum.inl := by rfl

end FirstOccAndBoundaries

/-! ### 3. Monochromatic Parameter Words and the Graham–Rothschild Theorem -/

/-- Given a coloring `C : ParamWord α k n → κ`, an `m`-parameter word `v : ParamWord α m n` is
monochromatic under `C` if `C (v.comp u)` takes a single color across all `u : ParamWord α k m`. -/
def IsMono {α κ : Type*} {k m n : ℕ} (C : ParamWord α k n → κ) (v : ParamWord α m n) : Prop :=
  ∃ c : κ, ∀ u : ParamWord α k m, C (v.comp u) = c

/-- Definitional equality for `ParamWord.IsMono`. -/
lemma isMono_def {α κ : Type*} {k m n : ℕ} (C : ParamWord α k n → κ) (v : ParamWord α m n) :
    v.IsMono C = (∃ c : κ, ∀ u : ParamWord α k m, C (v.comp u) = c) := by rfl

@[simp, grind =] lemma isMono_iff {α κ : Type*} {k m n : ℕ} {C : ParamWord α k n → κ}
    {v : ParamWord α m n} : v.IsMono C ↔ ∃ c : κ, ∀ u : ParamWord α k m, C (v.comp u) = c := by rfl

section GrahamRothschildProof

private lemma exists_mono_line_fin (α : Type*) [Finite α] (κ : Type*) [Finite κ] :
    ∃ L : ℕ, ∀ C : (Fin L → α) → κ, ∃ l : Line α (Fin L), l.IsMono C := by
  obtain ⟨ι, _, hι⟩ := Line.exists_mono_in_high_dimension α κ
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun C ↦ ?_⟩
  obtain ⟨l, c, hc⟩ := hι fun v ↦ C (v ∘ e.symm)
  exact ⟨⟨l.idxFun ∘ e.symm, let ⟨i, hi⟩ := l.proper; ⟨e i, by simp [hi]⟩⟩, c, fun x ↦ hc x⟩

private def snocParam {α : Type*} {k D : ℕ} (u₀ : ParamWord α k D) :
    ParamWord α (k + 1) (D + 1) where
  idxFun := Fin.snoc (fun i : Fin D ↦ (u₀.idxFun i).map _root_.id Fin.castSucc)
    (Sum.inr (Fin.last k))
  surj := Fin.lastCases ⟨Fin.last D, by simp⟩
    fun r ↦ let ⟨i, hi⟩ := u₀.surj r; ⟨i.castSucc, by simp [hi]⟩
  asc {i j₁ j₂} hj hi := by
    have hj₁_ne : j₁ ≠ Fin.last k := ne_of_lt (lt_of_lt_of_le hj (Fin.le_last j₂))
    let r₁ : Fin k := j₁.castPred hj₁_ne
    have hr₁ : r₁.castSucc = j₁ := Fin.castSucc_castPred j₁ hj₁_ne
    refine Fin.lastCases (fun _ ↦ ?_) (fun i₀ hi₀ ↦ ?_) i hi
    · obtain ⟨i', hi'⟩ := u₀.surj r₁
      exact ⟨i'.castSucc, Fin.castSucc_lt_last i', by simp [hi', hr₁]⟩
    · simp only [Fin.snoc_castSucc] at hi₀
      rcases h₀ : u₀.idxFun i₀ with a | r₂
      · simp [h₀] at hi₀
      · simp only [h₀, Sum.map_inr, Sum.inr.injEq] at hi₀; subst hi₀
        obtain ⟨i', hi', hfun⟩ := u₀.asc (by rwa [← Fin.castSucc_lt_castSucc_iff, hr₁]) h₀
        exact ⟨i'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hi', by simp [hfun, hr₁]⟩

private lemma snocParam_comp_snocParam {α : Type*} {k D P : ℕ}
    (f : ParamWord α D P) (u₀ : ParamWord α k D) :
    (snocParam f).comp (snocParam u₀) = snocParam (f.comp u₀) := by
  ext i; refine Fin.lastCases (by simp [snocParam]) (fun p ↦ ?_) i
  rcases h : f.idxFun p with a | δ <;> simp [snocParam, h]

private lemma firstOcc_snocParam_last {α : Type*} {k D : ℕ} (u₀ : ParamWord α k D) :
    (snocParam u₀).firstOcc (Fin.last k) = Fin.last D := by
  rw [firstOcc_eq_iff]; refine ⟨by simp [snocParam], fun i hi ↦ ?_⟩
  let i₀ : Fin D := i.castPred (ne_of_lt hi)
  rw [← Fin.castSucc_castPred i (ne_of_lt hi)]; dsimp only [snocParam]; rw [Fin.snoc_castSucc]
  cases u₀.idxFun i₀ <;> [simp; simp [Fin.castSucc_ne_last]]

private def snocCopy {α : Type*} {k D : ℕ} (u₁ : ParamWord α (k + 1) D) (b : α ⊕ Fin D) :
    ParamWord α (k + 1) (D + 1) where
  idxFun := Fin.snoc u₁.idxFun (b.elim Sum.inl u₁.idxFun)
  surj j := let ⟨i, hi⟩ := u₁.surj j; ⟨i.castSucc, by simp [hi]⟩
  asc {i j₁ _} hj hi := by
    refine Fin.lastCases (fun _ ↦ ?_) (fun i₀ hi₀ ↦ ?_) i hi
    · obtain ⟨i', hi'⟩ := u₁.surj j₁
      exact ⟨i'.castSucc, Fin.castSucc_lt_last i', by simp [hi']⟩
    · simp only [Fin.snoc_castSucc] at hi₀
      obtain ⟨i', hi', hfun⟩ := u₁.asc hj hi₀
      exact ⟨i'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hi', by simp [hfun]⟩

private lemma snocParam_comp_snocCopy {α : Type*} {k D P : ℕ}
    (f : ParamWord α D P) (u₁ : ParamWord α (k + 1) D) (b : α ⊕ Fin D) :
    (snocParam f).comp (snocCopy u₁ b) =
      snocCopy (f.comp u₁) (b.elim Sum.inl fun δ ↦ Sum.inr (f.firstOcc δ)) := by
  ext i; refine Fin.lastCases (by cases b <;> simp [snocParam, snocCopy]) (fun p ↦ ?_) i
  rcases h : f.idxFun p with a | δ <;> simp [snocParam, snocCopy, h]

private lemma firstOcc_snocCopy_last {α : Type*} {k D : ℕ}
    (u₁ : ParamWord α (k + 1) D) (b : α ⊕ Fin D) :
    (snocCopy u₁ b).firstOcc (Fin.last k) = (u₁.firstOcc (Fin.last k)).castSucc := by
  rw [firstOcc_eq_iff]; refine ⟨by simp [snocCopy], fun i hi ↦ ?_⟩
  have hi_ne : i ≠ Fin.last D :=
    ne_of_lt (lt_trans hi (Fin.castSucc_lt_last (u₁.firstOcc (Fin.last k))))
  rw [← Fin.castSucc_castPred i hi_ne] at hi ⊢; dsimp only [snocCopy]; rw [Fin.snoc_castSucc]
  exact u₁.idxFun_ne_inr_of_lt_firstOcc (Fin.castSucc_lt_castSucc_iff.mp hi)

private def uncastSuccSum {α : Type*} {k : ℕ} :
    ∀ (x : α ⊕ Fin (k + 1)), x ≠ Sum.inr (Fin.last k) → α ⊕ Fin k
  | Sum.inl a, _ => Sum.inl a
  | Sum.inr j, hx => Sum.inr (j.castPred fun hj ↦ hx (congrArg Sum.inr hj))

private lemma map_castSucc_uncastSuccSum {α : Type*} {k : ℕ}
    (x : α ⊕ Fin (k + 1)) (hx : x ≠ Sum.inr (Fin.last k)) :
    (uncastSuccSum x hx).map _root_.id Fin.castSucc = x := by
  cases x <;> simp [uncastSuccSum, Fin.castSucc_castPred]

private lemma eq_snocParam_or_snocCopy {α : Type*} {k D : ℕ}
    (u : ParamWord α (k + 1) (D + 1)) :
    (∃ u₀ : ParamWord α k D, u = snocParam u₀) ∨
      (∃ (u₁ : ParamWord α (k + 1) D) (b : α ⊕ Fin D), u = snocCopy u₁ b) := by
  rcases eq_or_lt_of_le (Fin.le_last (u.firstOcc (Fin.last k))) with hlast | hlt
  · left
    have hne : ∀ i₀ : Fin D, u.idxFun i₀.castSucc ≠ Sum.inr (Fin.last k) := fun i₀ ↦
      u.idxFun_ne_inr_of_lt_firstOcc (hlast ▸ Fin.castSucc_lt_last i₀)
    have hlast_val : u.idxFun (Fin.last D) = Sum.inr (Fin.last k) :=
      hlast ▸ u.idxFun_firstOcc (Fin.last k)
    let f₀ : Fin D → α ⊕ Fin k := fun i₀ ↦ uncastSuccSum (u.idxFun i₀.castSucc) (hne i₀)
    have hf₀ : ∀ i₀ : Fin D, (f₀ i₀).map _root_.id Fin.castSucc = u.idxFun i₀.castSucc :=
      fun i₀ ↦ map_castSucc_uncastSuccSum _ (hne i₀)
    have hf₀_inr : ∀ (i₀ : Fin D) (r : Fin k),
        f₀ i₀ = Sum.inr r ↔ u.idxFun i₀.castSucc = Sum.inr r.castSucc := fun i₀ r ↦ by
      rw [← hf₀ i₀]; cases f₀ i₀ <;> simp
    refine ⟨{ idxFun := f₀
              surj := fun r ↦ by
                obtain ⟨i', hi', hfun⟩ := u.asc (Fin.castSucc_lt_last r) hlast_val
                exact ⟨i'.castPred (ne_of_lt hi'),
                  (hf₀_inr _ _).mpr (by simpa [Fin.castSucc_castPred] using hfun)⟩
              asc := fun {i₀ r₁ r₂} hr hi₀ ↦ by
                obtain ⟨i', hi', hfun⟩ :=
                  u.asc (Fin.castSucc_lt_castSucc_iff.mpr hr) ((hf₀_inr i₀ r₂).mp hi₀)
                have hi'_ne : i' ≠ Fin.last D := ne_of_lt (lt_trans hi' (Fin.castSucc_lt_last i₀))
                refine ⟨i'.castPred hi'_ne, ?_,
                  (hf₀_inr _ _).mpr (by simpa [Fin.castSucc_castPred] using hfun)⟩
                rwa [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred] }, ?_⟩
    ext i
    exact Fin.lastCases (by simp [snocParam, hlast_val])
      (fun i₀ ↦ by simp [snocParam, hf₀]) i
  · right
    let u₁ : ParamWord α (k + 1) D :=
      { idxFun := fun i₀ ↦ u.idxFun i₀.castSucc
        surj := fun j ↦ by
          have hj_lt : u.firstOcc j < Fin.last D :=
            lt_of_le_of_lt (u.strictMono_firstOcc.monotone (Fin.le_last j)) hlt
          exact ⟨(u.firstOcc j).castPred (ne_of_lt hj_lt), by simp [Fin.castSucc_castPred]⟩
        asc := fun {i₀ _ _} hj hi₀ ↦ by
          obtain ⟨i', hi', hfun⟩ := u.asc hj hi₀
          have hi'_ne : i' ≠ Fin.last D := ne_of_lt (lt_trans hi' (Fin.castSucc_lt_last i₀))
          refine ⟨i'.castPred hi'_ne, ?_, by simpa [Fin.castSucc_castPred] using hfun⟩
          rwa [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred] }
    let b : α ⊕ Fin D := (u.idxFun (Fin.last D)).elim Sum.inl fun j ↦ Sum.inr (u₁.firstOcc j)
    refine ⟨u₁, b, ?_⟩
    ext i; refine Fin.lastCases ?_ (fun i₀ ↦ by simp [snocCopy, u₁]) i
    rcases h : u.idxFun (Fin.last D) with a | j <;> simp [snocCopy, b, h, u₁.idxFun_firstOcc]

private def appendConst {α : Type*} {P Q : ℕ} (β : Fin Q → α ⊕ Fin P) :
    ParamWord α P (P + Q) where
  idxFun := Fin.addCases Sum.inr β
  surj p := ⟨Fin.castAdd Q p, by simp⟩
  asc {i p₁ _} hp hi := by
    refine ⟨Fin.castAdd Q p₁, ?_, by simp⟩
    refine Fin.addCases (fun p hp_eq ↦ ?_) (fun _ _ ↦ ?_) i hi
    · simp only [Fin.addCases_left, Sum.inr.injEq] at hp_eq; subst hp_eq; rwa [Fin.lt_def]
    · rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; have := p₁.2; omega

private def appendLine {α : Type*} {P Q : ℕ} (l : Line (α ⊕ Fin P) (Fin Q)) :
    ParamWord α (P + 1) (P + Q) where
  idxFun := Fin.addCases (fun p ↦ Sum.inr p.castSucc) fun q ↦
    match l.idxFun q with | some b => b.map _root_.id Fin.castSucc | none => Sum.inr (Fin.last P)
  surj := Fin.lastCases (let ⟨q, hq⟩ := l.proper; ⟨Fin.natAdd P q, by simp [hq]⟩)
    fun p ↦ ⟨Fin.castAdd Q p, by simp⟩
  asc {i j₁ j₂} hj hi := by
    have hj₁_ne : j₁ ≠ Fin.last P := ne_of_lt (lt_of_lt_of_le hj (Fin.le_last j₂))
    let p₁ : Fin P := j₁.castPred hj₁_ne
    have hp₁ : p₁.castSucc = j₁ := Fin.castSucc_castPred j₁ hj₁_ne
    refine ⟨Fin.castAdd Q p₁, ?_, by simp [hp₁]⟩
    refine Fin.addCases (fun p hp_eq ↦ ?_) (fun _ _ ↦ ?_) i hi
    · simp only [Fin.addCases_left, Sum.inr.injEq] at hp_eq; subst hp_eq
      have hp_lt : p₁ < p := by rwa [← Fin.castSucc_lt_castSucc_iff, hp₁]
      rwa [Fin.lt_def]
    · rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; have := p₁.2; omega

private lemma appendLine_comp_snocCopy {α : Type*} {k P Q : ℕ}
    (l : Line (α ⊕ Fin P) (Fin Q)) (w : ParamWord α (k + 1) P) (b : α ⊕ Fin P) :
    (appendLine l).comp (snocCopy w b) = (appendConst (l b)).comp w := by
  ext i
  refine Fin.addCases (fun _ ↦ by simp [appendLine, appendConst, snocCopy]) (fun q ↦ ?_) i
  simp only [comp_idxFun, appendLine, appendConst, Fin.addCases_right, Line.coe_apply]
  rcases h : l.idxFun q with _ | ⟨a | p⟩ <;> simp [snocCopy]

private def lastIdx {α : Type*} (k s : ℕ) (u : ParamWord α (k + 1) (k + s)) : Fin s :=
  ⟨(u.firstOcc (Fin.last k)).1 - k, by
    have h₁ := u.val_le_firstOcc (Fin.last k); have h₂ := (u.firstOcc (Fin.last k)).2
    simp only [Fin.val_last] at h₁; omega⟩

private lemma lastIdx_snocParam {α : Type*} {k s : ℕ} (u₀ : ParamWord α k (k + s)) :
    lastIdx k (s + 1) (snocParam u₀) = Fin.last s := by ext; simp [lastIdx, firstOcc_snocParam_last]

private lemma lastIdx_snocCopy {α : Type*} {k s : ℕ}
    (u₁ : ParamWord α (k + 1) (k + s)) (b : α ⊕ Fin (k + s)) :
    lastIdx k (s + 1) (snocCopy u₁ b) = (lastIdx k s u₁).castSucc := by
  ext; simp [lastIdx, firstOcc_snocCopy_last]

private lemma exists_embedSorted {k d m t R : ℕ} (hmk : k + 1 ≤ m) (hkt : k + t = m)
    (hkd : 0 < k ∨ 0 < d) (p : Fin t ↪o Fin R) :
    ∃ v₀ : ParamWord (Fin d) m (k + R),
      ∀ u : ParamWord (Fin d) (k + 1) m,
        lastIdx k R (v₀.comp u) =
          p ⟨(u.firstOcc (Fin.last k)).1 - k, by
            have := u.val_le_firstOcc (Fin.last k); have := (u.firstOcc (Fin.last k)).2
            simp only [Fin.val_last] at *; omega⟩ := by
  let filler : Fin d ⊕ Fin m := if hd : 0 < d then Sum.inl ⟨0, hd⟩ else Sum.inr ⟨0, by omega⟩
  have hfiller_ne : ∀ j : Fin m, 0 < j.1 → filler ≠ Sum.inr j := fun j hj ↦ by
    dsimp only [filler]; split_ifs with hd; · simp
    · intro h; have : 0 = j.1 := congrArg Fin.val (Sum.inr.inj h); omega
  let v₀Fun : Fin (k + R) → Fin d ⊕ Fin m :=
    Fin.addCases (fun i : Fin k ↦ Sum.inr ⟨i.1, by omega⟩) fun q : Fin R ↦
      if h : ∃ j : Fin t, p j = q then
        Sum.inr ⟨k + (Classical.choose h).1, by have := (Classical.choose h).2; omega⟩
      else filler
  have hv₀_left : ∀ r' : Fin k,
      v₀Fun (Fin.castAdd R r') = Sum.inr ⟨r'.1, by have := r'.2; omega⟩ := Fin.addCases_left
  have hv₀_right_p : ∀ j : Fin t,
      v₀Fun (Fin.natAdd k (p j)) = Sum.inr ⟨k + j.1, by have := j.2; omega⟩ := fun j ↦ by
    dsimp only [v₀Fun]; rw [Fin.addCases_right]; split_ifs with hex
    · congr 1; ext; dsimp only; rw [p.injective (Classical.choose_spec hex)]
    · exact (hex ⟨j, rfl⟩).elim
  let v₀ : ParamWord (Fin d) m (k + R) :=
    { idxFun := v₀Fun
      surj := fun μ ↦ by
        by_cases hμ : μ.1 < k
        · exact ⟨Fin.castAdd R ⟨μ.1, hμ⟩, by rw [hv₀_left]⟩
        · let j : Fin t := ⟨μ.1 - k, by omega⟩
          refine ⟨Fin.natAdd k (p j), ?_⟩; rw [hv₀_right_p j]; congr 1; ext; dsimp [j]; omega
      asc := fun {i j₁ j₂} hj hi ↦ by
        have hj₂_pos : 0 < j₂.1 := lt_of_le_of_lt (Nat.zero_le j₁.1) hj
        refine Fin.addCases (fun r' hr_eq ↦ ?_) (fun q hq_eq ↦ ?_) i hi
        · rw [hv₀_left] at hr_eq
          have hj₂_val : r'.1 = j₂.1 := congrArg Fin.val (Sum.inr.inj hr_eq)
          have hj₁_lt_k : j₁.1 < k := by have := r'.2; omega
          refine ⟨Fin.castAdd R ⟨j₁.1, hj₁_lt_k⟩, ?_, by rw [hv₀_left]⟩
          rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd]
          change j₁.1 < r'.1; have : j₁.1 < j₂.1 := hj; omega
        · dsimp only [v₀Fun] at hq_eq; rw [Fin.addCases_right] at hq_eq
          split_ifs at hq_eq with hex
          · let j₂' : Fin t := Classical.choose hex
            have hp₂ : p j₂' = q := Classical.choose_spec hex
            have hj₂_val : k + j₂'.1 = j₂.1 := congrArg Fin.val (Sum.inr.inj hq_eq)
            by_cases hj₁_lt_k : j₁.1 < k
            · refine ⟨Fin.castAdd R ⟨j₁.1, hj₁_lt_k⟩, ?_, by rw [hv₀_left]⟩
              rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; change j₁.1 < k + q.1; omega
            · let j₁' : Fin t := ⟨j₁.1 - k, by omega⟩
              have hj'_lt : j₁' < j₂' := by
                change j₁.1 - k < j₂'.1; have : j₁.1 < j₂.1 := hj; omega
              refine ⟨Fin.natAdd k (p j₁'), ?_, ?_⟩
              · rw [← hp₂, Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]
                have : (p j₁').1 < (p j₂').1 := p.strictMono hj'_lt; omega
              · rw [hv₀_right_p j₁']; congr 1; ext; dsimp [j₁']; omega
          · exact (hfiller_ne j₂ hj₂_pos hq_eq).elim }
  refine ⟨v₀, fun u ↦ ?_⟩
  let μ : Fin m := u.firstOcc (Fin.last k)
  have hμ_ge : k ≤ μ.1 := by simpa using u.val_le_firstOcc (Fin.last k)
  let j_star : Fin t := ⟨μ.1 - k, by have := μ.2; omega⟩
  have hfiller_u : filler.elim Sum.inl u.idxFun ≠ Sum.inr (Fin.last k) := by
    dsimp only [filler]; split_ifs with hd; · simp
    · have hk_pos : 0 < k := hkd.resolve_right hd
      exact u.idxFun_ne_inr_of_lt_firstOcc (show (⟨0, _⟩ : Fin m) < μ by change 0 < μ.1; omega)
  have hfirst_comp : (v₀.comp u).firstOcc (Fin.last k) = Fin.natAdd k (p j_star) := by
    rw [firstOcc_eq_iff]
    have hμ_eq : (⟨k + j_star.1, by have := j_star.2; omega⟩ : Fin m) = μ := by
      ext; dsimp [j_star]; omega
    refine ⟨?_, fun i hi ↦ ?_⟩
    · change (v₀Fun (Fin.natAdd k (p j_star))).elim Sum.inl u.idxFun = Sum.inr (Fin.last k)
      rw [hv₀_right_p j_star, hμ_eq]; exact u.idxFun_firstOcc (Fin.last k)
    · refine Fin.addCases (fun r' _ ↦ ?_) (fun q hq_lt ↦ ?_) i hi
      · change (v₀Fun (Fin.castAdd R r')).elim Sum.inl u.idxFun ≠ Sum.inr (Fin.last k)
        rw [hv₀_left]
        exact u.idxFun_ne_inr_of_lt_firstOcc (show (⟨r'.1, _⟩ : Fin m) < μ by
          change r'.1 < μ.1; have := r'.2; omega)
      · have hq_lt' : q < p j_star := by
          rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hq_lt; rw [Fin.lt_def]; omega
        change (v₀Fun (Fin.natAdd k q)).elim Sum.inl u.idxFun ≠ Sum.inr (Fin.last k)
        dsimp only [v₀Fun]; rw [Fin.addCases_right]; split_ifs with hex
        · let j' : Fin t := Classical.choose hex
          have hj'_lt : j' < j_star := p.lt_iff_lt.mp (Classical.choose_spec hex ▸ hq_lt')
          exact u.idxFun_ne_inr_of_lt_firstOcc (show (⟨k + j'.1, _⟩ : Fin m) < μ by
            change k + j'.1 < μ.1; have : j'.1 < μ.1 - k := hj'_lt; omega)
        · exact hfiller_u
  ext; simp [lastIdx, hfirst_comp, j_star, μ]

private lemma exists_mono_zero_fin (d r : ℕ) (hr : 0 < r) (m : ℕ) :
    ∃ N : ℕ, ∀ C : ParamWord (Fin d) 0 N → Fin r, ∃ v : ParamWord (Fin d) m N, v.IsMono C := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun C ↦ ⟨ParamWord.id (Fin d) 0, C (ParamWord.id (Fin d) 0), fun u ↦ ?_⟩⟩
    rw [id_comp, Subsingleton.elim u (ParamWord.id (Fin d) 0)]
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨m, fun _ ↦ ⟨ParamWord.id (Fin 0) m, ⟨0, hr⟩, fun u ↦ ?_⟩⟩
      rcases u.idxFun ⟨0, hm⟩ with a | j <;> [exact a.elim0; exact j.elim0]
    · obtain ⟨L, hL⟩ := exists_mono_line_fin (Fin m → Fin d) (Fin r)
      refine ⟨L * m, fun C ↦ ?_⟩
      let pack : (Fin L → Fin m → Fin d) → ParamWord (Fin d) 0 (L * m) := fun F ↦
        (equivFun (Fin d) (L * m)).symm fun i ↦ let p := finProdFinEquiv.symm i; F p.1 p.2
      obtain ⟨l, c, hc⟩ := hL fun F ↦ C (pack F)
      let v : ParamWord (Fin d) m (L * m) :=
        { idxFun := fun i ↦
            let p := finProdFinEquiv.symm i
            match l.idxFun p.1 with | some f => Sum.inl (f p.2) | none => Sum.inr p.2
          surj := fun j ↦ let ⟨q, hq⟩ := l.proper
            ⟨finProdFinEquiv (q, j), by simp only [Equiv.symm_apply_apply, hq]⟩
          asc := fun {i j₁ j₂} hj hi ↦ by
            let p := finProdFinEquiv.symm i
            have hip : finProdFinEquiv p = i := finProdFinEquiv.apply_symm_apply i
            change (match l.idxFun p.1 with
              | some f => Sum.inl (f p.2) | none => Sum.inr p.2) = Sum.inr j₂ at hi
            rcases hq : l.idxFun p.1 with _ | f
            · rw [hq] at hi; have hp₂ : p.2 = j₂ := Sum.inr.inj hi
              refine ⟨finProdFinEquiv (p.1, j₁), ?_, by simp only [Equiv.symm_apply_apply, hq]⟩
              rw [← hip, Fin.lt_def]; change j₁.1 + m * p.1.1 < p.2.1 + m * p.1.1
              rw [hp₂]; have : j₁.1 < j₂.1 := hj; omega
            · rw [hq] at hi; cases hi }
      refine ⟨v, c, fun u ↦ ?_⟩
      have hcomp : v.comp u = pack (l (equivFun (Fin d) m u)) := by
        ext i; let p := finProdFinEquiv.symm i
        simp only [comp_idxFun, pack, equivFun_symm_apply_idxFun, v]
        change (match l.idxFun p.1 with
          | some f => Sum.inl (f p.2) | none => Sum.inr p.2).elim Sum.inl u.idxFun =
            Sum.inl (l (equivFun (Fin d) m u) p.1 p.2)
        rcases hq : l.idxFun p.1 with _ | f
        · simp only [Line.coe_apply, hq, Option.getD_none, Sum.elim_inr, equivFun_apply]
          rcases hu : u.idxFun p.2 with a | j <;> [simp; exact j.elim0]
        · simp [Line.coe_apply, hq]
      rw [hcomp]; exact hc (equivFun (Fin d) m u)

private theorem exists_mono_fin :
    ∀ (k d r : ℕ), 0 < r → ∀ m : ℕ,
      ∃ N : ℕ, ∀ C : ParamWord (Fin d) k N → Fin r, ∃ v : ParamWord (Fin d) m N, v.IsMono C
  | 0 => exists_mono_zero_fin
  | k + 1 => fun d r hr m ↦ by
    by_cases hmk : m < k + 1
    · exact ⟨m, fun _ ↦ ⟨ParamWord.id (Fin d) m, ⟨0, hr⟩,
        fun u ↦ ((isEmpty_of_lt (α := Fin d) hmk).false u).elim⟩⟩
    push Not at hmk
    by_cases hkd : k = 0 ∧ d = 0
    · rcases hkd with ⟨rfl, rfl⟩
      let w₀ : ParamWord (Fin 0) 1 m := ⟨fun _ ↦ Sum.inr 0,
        fun j ↦ ⟨⟨0, hmk⟩, by rw [Fin.eq_zero j]⟩, fun {_ _ _} hj _ ↦ absurd hj (by omega)⟩
      refine ⟨m, fun C ↦ ⟨ParamWord.id (Fin 0) m, C w₀, fun u ↦ ?_⟩⟩
      have hu : u = w₀ := by
        ext i; rcases h : u.idxFun i with a | j <;> [exact a.elim0; simp [w₀, Fin.eq_zero j]]
      rw [id_comp, hu]
    have hkd_pos : 0 < k ∨ 0 < d := by omega
    have hprofile :
        ∀ s : ℕ, ∃ D : ℕ, ∀ C : ParamWord (Fin d) (k + 1) D → Fin r,
          ∃ (h : ParamWord (Fin d) (k + s) D) (ψ : Fin s → Fin r),
            ∀ u : ParamWord (Fin d) (k + 1) (k + s), C (h.comp u) = ψ (lastIdx k s u) := by
      intro s; induction s with
      | zero =>
        exact ⟨k, fun _ ↦ ⟨ParamWord.id (Fin d) k, Fin.elim0, fun u ↦ (lastIdx k 0 u).elim0⟩⟩
      | succ s ih_s =>
        obtain ⟨D_s, hD_s⟩ := ih_s
        obtain ⟨P_s, hP_s⟩ := exists_mono_fin k d r hr D_s
        obtain ⟨Q_s, hQ_s⟩ :=
          exists_mono_line_fin (Fin d ⊕ Fin P_s) (ParamWord (Fin d) (k + 1) P_s → Fin r)
        refine ⟨P_s + Q_s, fun C ↦ ?_⟩
        obtain ⟨l_s, C', hC'⟩ := hQ_s fun β w ↦ C ((appendConst β).comp w)
        obtain ⟨g_s, c_last, hg_s⟩ := hP_s fun w₀ ↦ C ((appendLine l_s).comp (snocParam w₀))
        obtain ⟨h_s, ψ_s, hh_s⟩ := hD_s fun u' ↦ C' (g_s.comp u')
        refine ⟨(appendLine l_s).comp (snocParam (g_s.comp h_s)), Fin.snoc ψ_s c_last, fun u ↦ ?_⟩
        rcases eq_snocParam_or_snocCopy u with ⟨u₀, rfl⟩ | ⟨u₁, b, rfl⟩
        · have hstepA :
              ((appendLine l_s).comp (snocParam (g_s.comp h_s))).comp (snocParam u₀) =
                (appendLine l_s).comp (snocParam (g_s.comp (h_s.comp u₀))) := by
            rw [comp_assoc, snocParam_comp_snocParam, comp_assoc g_s h_s u₀]
          rw [hstepA, show C _ = c_last from hg_s (h_s.comp u₀), lastIdx_snocParam, Fin.snoc_last]
        · let f : ParamWord (Fin d) (k + s) P_s := g_s.comp h_s
          let b' : Fin d ⊕ Fin P_s := b.elim Sum.inl fun δ ↦ Sum.inr (f.firstOcc δ)
          have hstepB :
              ((appendLine l_s).comp (snocParam f)).comp (snocCopy u₁ b) =
                (appendConst (l_s b')).comp (g_s.comp (h_s.comp u₁)) := by
            rw [comp_assoc, snocParam_comp_snocCopy, appendLine_comp_snocCopy,
              ← comp_assoc g_s h_s u₁]
          have hCB : C ((appendConst (l_s b')).comp (g_s.comp (h_s.comp u₁))) =
              C' (g_s.comp (h_s.comp u₁)) := congrFun (hC' b') (g_s.comp (h_s.comp u₁))
          rw [hstepB, hCB, hh_s u₁, lastIdx_snocCopy, Fin.snoc_castSucc]
    let t : ℕ := m - k
    let R : ℕ := r * t + 1
    obtain ⟨N, hN⟩ := hprofile R
    refine ⟨N, fun C ↦ ?_⟩
    obtain ⟨h_R, ψ_R, hh_R⟩ := hN C
    obtain ⟨c_star, hc_star⟩ :=
      Fintype.exists_lt_card_fiber_of_mul_lt_card ψ_R (by simp [R] : Fintype.card (Fin r) * t < _)
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hc_star)
    let p : Fin t ↪o Fin R := S.orderEmbOfFin hS_card
    obtain ⟨v₀, hv₀⟩ := exists_embedSorted hmk (by omega) hkd_pos p
    refine ⟨h_R.comp v₀, c_star, fun u ↦ ?_⟩
    rw [comp_assoc, hh_R (v₀.comp u), hv₀ u]
    exact (Finset.mem_filter.mp (hS_sub (S.orderEmbOfFin_mem hS_card _))).2

/-- **Graham–Rothschild Parameter-Word Theorem** (`Fin r` palette specialization): for every finite
alphabet `α`, positive color count `0 < r`, and parameter counts `k, m : ℕ`, there exists `N : ℕ`
such that every `r`-coloring of `ParamWord α k N` admits a monochromatic `m`-parameter word. -/
theorem exists_mono_in_high_dimension_fin (α : Type*) [Finite α] {r : ℕ} (hr : 0 < r)
    (k m : ℕ) :
    ∃ N : ℕ, ∀ C : ParamWord α k N → Fin r, ∃ v : ParamWord α m N, v.IsMono C := by
  obtain ⟨d, ⟨eα⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨N, hN⟩ := exists_mono_fin k d r hr m
  refine ⟨N, fun C ↦ ?_⟩
  obtain ⟨v', c, hv'⟩ := hN fun w ↦ C (w.map eα.symm)
  refine ⟨v'.map eα.symm, c, fun u ↦ ?_⟩
  have hu : (u.map eα).map eα.symm = u := by simp [map_map]
  rw [← hu, ← map_comp]; exact hv' (u.map eα)

/-- **Graham–Rothschild Parameter-Word Theorem**: for every finite alphabet `α`, nonempty finite
palette `κ`, and parameter counts `k, m : ℕ`, there exists `N : ℕ` such that every coloring
`C : ParamWord α k N → κ` admits a monochromatic `m`-parameter word `v : ParamWord α m N`. -/
theorem exists_mono_in_high_dimension (α : Type*) [Finite α] (κ : Type*) [Finite κ] [Nonempty κ]
    (k m : ℕ) :
    ∃ N : ℕ, ∀ C : ParamWord α k N → κ, ∃ v : ParamWord α m N, v.IsMono C := by
  obtain ⟨r, ⟨eκ⟩⟩ := Finite.exists_equiv_fin κ
  have hr : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; exact IsEmpty.false (eκ (Classical.arbitrary κ))
  obtain ⟨N, hN⟩ := exists_mono_in_high_dimension_fin α hr k m
  refine ⟨N, fun C ↦ ?_⟩
  obtain ⟨v, c, hv⟩ := hN fun w ↦ eκ (C w)
  exact ⟨v, eκ.symm c, fun u ↦ eκ.injective (by simp [hv u])⟩

/-- Small-dimension negative benchmark: at dimension `N = 1`, `2`-coloring `ParamWord (Fin 2) 0 1`
by its unique coordinate avoids monochromatic `1`-parameter words. -/
theorem not_forall_exists_mono_fin2_dim1 :
    ¬ ∀ C : ParamWord (Fin 2) 0 1 → Fin 2, ∃ v : ParamWord (Fin 2) 1 1, v.IsMono C := by
  push Not
  refine ⟨fun w ↦ equivFun (Fin 2) 1 w 0, fun v ⟨c, hc⟩ ↦ ?_⟩
  rw [v.eq_id] at hc
  have h0 := hc ((equivFun (Fin 2) 1).symm (fun _ ↦ 0))
  have h1 := hc ((equivFun (Fin 2) 1).symm (fun _ ↦ 1))
  simp only [id_comp, Equiv.apply_symm_apply] at h0 h1
  exact absurd (h0.trans h1.symm) (by decide)

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Small-dimension positive benchmark: at dimension `N = 2`, every `2`-coloring of
`ParamWord (Fin 2) 0 2` admits a monochromatic `1`-parameter word. -/
theorem exists_mono_fin2_dim2 (C : ParamWord (Fin 2) 0 2 → Fin 2) :
    ∃ v : ParamWord (Fin 2) 1 2, v.IsMono C := by
  let p00 : ParamWord (Fin 2) 0 2 := (equivFun (Fin 2) 2).symm ![0, 0]
  let p01 : ParamWord (Fin 2) 0 2 := (equivFun (Fin 2) 2).symm ![0, 1]
  let p11 : ParamWord (Fin 2) 0 2 := (equivFun (Fin 2) 2).symm ![1, 1]
  let mkLine (f : Fin 2 → Fin 2 ⊕ Fin 1) (i₀ : Fin 2) (hi₀ : f i₀ = Sum.inr 0) :
      ParamWord (Fin 2) 1 2 :=
    ⟨f, fun j ↦ ⟨i₀, by rw [Subsingleton.elim j 0]; exact hi₀⟩,
      fun {_ _ _} hj _ ↦ absurd hj (by omega)⟩
  have hu_cases : ∀ u : ParamWord (Fin 2) 0 1,
      u = (equivFun (Fin 2) 1).symm ![0] ∨ u = (equivFun (Fin 2) 1).symm ![1] := fun u ↦ by
    rcases fin2_eq_zero_or_one (equivFun (Fin 2) 1 u 0) with h0 | h1
    · left; apply (equivFun (Fin 2) 1).injective; ext i; rw [Subsingleton.elim i 0, h0]; simp
    · right; apply (equivFun (Fin 2) 1).injective; ext i; rw [Subsingleton.elim i 0, h1]; simp
  by_cases h01 : C p00 = C p01
  · refine ⟨mkLine ![Sum.inl 0, Sum.inr 0] 1 rfl, C p00, fun u ↦ ?_⟩
    rcases hu_cases u with rfl | rfl
    · rw [show (mkLine ![Sum.inl 0, Sum.inr 0] 1 rfl).comp _ = p00 by
        ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl]
    · rw [show (mkLine ![Sum.inl 0, Sum.inr 0] 1 rfl).comp _ = p01 by
        ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl, h01]
  · by_cases h12 : C p01 = C p11
    · refine ⟨mkLine ![Sum.inr 0, Sum.inl 1] 0 rfl, C p01, fun u ↦ ?_⟩
      rcases hu_cases u with rfl | rfl
      · rw [show (mkLine ![Sum.inr 0, Sum.inl 1] 0 rfl).comp _ = p01 by
          ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl]
      · rw [show (mkLine ![Sum.inr 0, Sum.inl 1] 0 rfl).comp _ = p11 by
          ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl, h12]
    · have h02 : C p00 = C p11 := by
        rcases fin2_eq_zero_or_one (C p00) with h0 | h0 <;>
          rcases fin2_eq_zero_or_one (C p01) with h1 | h1 <;>
          rcases fin2_eq_zero_or_one (C p11) with h2 | h2 <;> simp_all
      refine ⟨mkLine ![Sum.inr 0, Sum.inr 0] 0 rfl, C p00, fun u ↦ ?_⟩
      rcases hu_cases u with rfl | rfl
      · rw [show (mkLine ![Sum.inr 0, Sum.inr 0] 0 rfl).comp _ = p00 by
          ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl]
      · rw [show (mkLine ![Sum.inr 0, Sum.inr 0] 0 rfl).comp _ = p11 by
          ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl, h02]

end GrahamRothschildProof

end ParamWord

end Combinatorics

/-! ### 4. Rigid Surjections and the Dual Ramsey Theorem -/

namespace Order

section Preorder

variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]

/-- A map `f : α → β` between preordered sets is a *rigid surjection* if `f` is surjective and maps
every lower set in `α` to a lower set in `β`. -/
def IsRigidSurjection (f : α → β) : Prop :=
  Function.Surjective f ∧ ∀ s : Set α, IsLowerSet s → IsLowerSet (f '' s)

/-- Definitional equality for `Order.IsRigidSurjection`. -/
lemma isRigidSurjection_def (f : α → β) :
    IsRigidSurjection f =
      (Function.Surjective f ∧ ∀ s : Set α, IsLowerSet s → IsLowerSet (f '' s)) := by rfl

@[simp, grind =] lemma isRigidSurjection_iff {f : α → β} :
    IsRigidSurjection f ↔
      Function.Surjective f ∧ ∀ s : Set α, IsLowerSet s → IsLowerSet (f '' s) := by rfl

/-- Every rigid surjection is surjective. -/
theorem IsRigidSurjection.surjective {f : α → β} (hf : IsRigidSurjection f) :
    Function.Surjective f := hf.1

/-- Direct images under a rigid surjection preserve lower sets. -/
theorem IsRigidSurjection.isLowerSet_image {f : α → β} (hf : IsRigidSurjection f) {s : Set α}
    (hs : IsLowerSet s) : IsLowerSet (f '' s) := hf.2 s hs

/-- Order-fibration characterization: `f : α → β` is a rigid surjection iff `f` is surjective and
whenever `b ≤ f x`, some `y ≤ x` satisfies `f y = b`. -/
theorem isRigidSurjection_iff_forall_le {f : α → β} :
    IsRigidSurjection f ↔
      Function.Surjective f ∧ ∀ (x : α) (b : β), b ≤ f x → ∃ y ≤ x, f y = b := by
  refine ⟨fun ⟨hsurj, hlow⟩ ↦ ⟨hsurj, fun x b hb ↦ ?_⟩,
    fun ⟨hsurj, hlift⟩ ↦ ⟨hsurj, fun s hs ↦ ?_⟩⟩
  · obtain ⟨y, hy, rfl⟩ := hlow (Set.Iic x) (IsLowerSet.Iic x) hb ⟨x, le_rfl, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro _ b hb ⟨x, hx, rfl⟩
    obtain ⟨y, hyx, rfl⟩ := hlift x b hb
    exact ⟨y, hs hyx hx, rfl⟩

/-- The identity map on any preordered set is a rigid surjection. -/
theorem IsRigidSurjection.id : IsRigidSurjection (_root_.id : α → α) :=
  ⟨Function.surjective_id, fun s hs ↦ by simpa using hs⟩

/-- Rigid surjections are closed under function composition. -/
theorem IsRigidSurjection.comp {g : β → γ} {f : α → β}
    (hg : IsRigidSurjection g) (hf : IsRigidSurjection f) : IsRigidSurjection (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun s hs ↦ by rw [Set.image_comp]; exact hg.2 _ (hf.2 s hs)⟩

/-- Every order isomorphism `e : α ≃o β` is a rigid surjection. -/
theorem _root_.OrderIso.isRigidSurjection (e : α ≃o β) : IsRigidSurjection e := by
  rw [isRigidSurjection_iff_forall_le]; refine ⟨e.surjective, ?_⟩; intro x b hb
  exact ⟨e.symm b, e.symm_apply_le.mpr hb, e.apply_symm_apply b⟩

end Preorder

section LinearOrderMinPreimage

variable {α β : Type*} [LinearOrder α] [Fintype α] [LinearOrder β]

/-- On a finite linear order `α` and linear order `β`, `f : α → β` is a rigid surjection iff `f` is
surjective and the minimum-preimage map `b ↦ min {x | f x = b}` is monotone. -/
theorem isRigidSurjection_iff_min_preimage_le {f : α → β} :
    IsRigidSurjection f ↔ ∃ h : Function.Surjective f,
      ∀ ⦃b₁ b₂ : β⦄, b₁ ≤ b₂ →
        (Finset.univ.filter fun x : α ↦ f x = b₁).min'
          (let ⟨x, hx⟩ := h b₁; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩) ≤
        (Finset.univ.filter fun x : α ↦ f x = b₂).min'
          (let ⟨x, hx⟩ := h b₂; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩) := by
  rw [isRigidSurjection_iff_forall_le]
  refine ⟨fun ⟨hsurj, hlift⟩ ↦ ⟨hsurj, fun b₁ b₂ hb ↦ ?_⟩,
    fun ⟨hsurj, hmono⟩ ↦ ⟨hsurj, fun x b hb ↦ ?_⟩⟩
  · let s₁ := Finset.univ.filter fun x : α ↦ f x = b₁
    let s₂ := Finset.univ.filter fun x : α ↦ f x = b₂
    let hne₂ : s₂.Nonempty :=
      let ⟨x, hx⟩ := hsurj b₂; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    have hm₂ : f (s₂.min' hne₂) = b₂ := (Finset.mem_filter.mp (s₂.min'_mem hne₂)).2
    obtain ⟨y, hy, hfy⟩ := hlift (s₂.min' hne₂) b₁ (hm₂ ▸ hb)
    exact le_trans (s₁.min'_le y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hfy⟩)) hy
  · let s_b := Finset.univ.filter fun y : α ↦ f y = b
    let s_fx := Finset.univ.filter fun y : α ↦ f y = f x
    let hne_b : s_b.Nonempty :=
      let ⟨y, hy⟩ := hsurj b; ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
    have hm_b : f (s_b.min' hne_b) = b := (Finset.mem_filter.mp (s_b.min'_mem hne_b)).2
    have hle_fx : s_fx.min'
        (let ⟨y, hy⟩ := hsurj (f x); ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩) ≤ x :=
      s_fx.min'_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
    exact ⟨s_b.min' hne_b, le_trans (hmono hb) hle_fx, hm_b⟩

/-- Strict-monotonicity form of `isRigidSurjection_iff_min_preimage_le`: since fibers of distinct
elements are disjoint, monotonicity of minimum preimages is equivalent to `StrictMono`. -/
theorem isRigidSurjection_iff_strictMono_min_preimage {f : α → β} :
    IsRigidSurjection f ↔ ∃ h : Function.Surjective f,
      StrictMono fun b : β ↦
        (Finset.univ.filter fun x : α ↦ f x = b).min'
          (let ⟨x, hx⟩ := h b; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩) := by
  rw [isRigidSurjection_iff_min_preimage_le]
  refine exists_congr fun hsurj ↦
    ⟨fun hmono b₁ b₂ hb ↦ ?_, fun hstrict _ _ hb ↦ hstrict.monotone hb⟩
  apply lt_of_le_of_ne (hmono (le_of_lt hb)); intro heq
  let s₁ := Finset.univ.filter fun x : α ↦ f x = b₁
  let s₂ := Finset.univ.filter fun x : α ↦ f x = b₂
  let hne₁ : s₁.Nonempty :=
    let ⟨x, hx⟩ := hsurj b₁; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  let hne₂ : s₂.Nonempty :=
    let ⟨x, hx⟩ := hsurj b₂; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have hf₁ : f (s₁.min' hne₁) = b₁ := (Finset.mem_filter.mp (s₁.min'_mem hne₁)).2
  have hf₂ : f (s₂.min' hne₂) = b₂ := (Finset.mem_filter.mp (s₂.min'_mem hne₂)).2
  exact ne_of_lt hb (hf₁.symm.trans ((congrArg f heq).trans hf₂))

end LinearOrderMinPreimage

/-! ### 5. Bundled Rigid Surjections and Parameter-Word Duality -/

/-- Bundled morphism of rigid surjections between preordered sets `α` and `β`. -/
@[ext]
structure RigidSurjection (α β : Type*) [Preorder α] [Preorder β] where
  /-- Underlying function of a rigid surjection. -/
  toFun : α → β
  /-- Proof that `toFun` is a rigid surjection. -/
  isRigidSurjection' : IsRigidSurjection toFun

namespace RigidSurjection

/-- The identity rigid surjection on `α`. -/
def id (α : Type*) [Preorder α] : RigidSurjection α α := ⟨_root_.id, IsRigidSurjection.id⟩

/-- `RigidSurjection α α` is inhabited by `RigidSurjection.id α`. -/
instance instInhabitedSelf (α : Type*) [Preorder α] : Inhabited (RigidSurjection α α) :=
  ⟨RigidSurjection.id α⟩

section Basic

variable {α β γ δ : Type*} [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]

/-- `FunLike` coercion from `RigidSurjection α β` to functions `α → β`. -/
instance instFunLike : FunLike (RigidSurjection α β) α β where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] lemma coe_mk (f : α → β) (hf : IsRigidSurjection f) : ⇑(mk f hf) = f := by rfl

@[simp] lemma toFun_eq_coe (f : RigidSurjection α β) : f.toFun = ⇑f := by rfl

/-- Definitional characterization of `RigidSurjection.id`. -/
lemma id_def : ⇑(RigidSurjection.id α) = (_root_.id : α → α) := by rfl

@[simp, grind =] lemma id_apply (x : α) : RigidSurjection.id α x = x := by rfl

/-- Every `f : RigidSurjection α β` satisfies `IsRigidSurjection f`. -/
theorem isRigidSurjection (f : RigidSurjection α β) : IsRigidSurjection f := f.isRigidSurjection'

/-- Every `f : RigidSurjection α β` is surjective. -/
theorem surjective (f : RigidSurjection α β) : Function.Surjective f := f.isRigidSurjection.1

/-- Direct images under `f : RigidSurjection α β` preserve lower sets. -/
theorem isLowerSet_image (f : RigidSurjection α β) {s : Set α} (hs : IsLowerSet s) :
    IsLowerSet (f '' s) := f.isRigidSurjection.2 s hs

/-- Composition of bundled rigid surjections: `(f.comp g) x = f (g x)`. -/
def comp (f : RigidSurjection β γ) (g : RigidSurjection α β) : RigidSurjection α γ :=
  ⟨f ∘ g, f.isRigidSurjection.comp g.isRigidSurjection⟩

/-- Definitional characterization of `RigidSurjection.comp`. -/
lemma comp_def (f : RigidSurjection β γ) (g : RigidSurjection α β) :
    ⇑(f.comp g) = ⇑f ∘ ⇑g := by rfl

@[simp, grind =] lemma comp_apply (f : RigidSurjection β γ) (g : RigidSurjection α β) (x : α) :
    (f.comp g) x = f (g x) := by rfl

@[simp, grind =] lemma id_comp (f : RigidSurjection α β) : (RigidSurjection.id β).comp f = f := by
  ext; rfl

@[simp, grind =] lemma comp_id (f : RigidSurjection α β) : f.comp (RigidSurjection.id α) = f := by
  ext; rfl

@[simp, grind =] lemma comp_assoc (f : RigidSurjection γ δ) (g : RigidSurjection β γ)
    (h : RigidSurjection α β) : (f.comp g).comp h = f.comp (g.comp h) := by ext; rfl

/-- Views an order isomorphism `e : α ≃o β` as a bundled rigid surjection. -/
def ofOrderIso (e : α ≃o β) : RigidSurjection α β := ⟨e, e.isRigidSurjection⟩

/-- Definitional characterization of `RigidSurjection.ofOrderIso`. -/
lemma ofOrderIso_def (e : α ≃o β) : ⇑(ofOrderIso e) = ⇑e := by rfl

@[simp, grind =] lemma ofOrderIso_apply (e : α ≃o β) (x : α) : ofOrderIso e x = e x := by rfl

/-- Order isomorphisms on domain and codomain induce an equivalence of rigid surjections. -/
def congr (e₁ : α ≃o β) (e₂ : γ ≃o δ) : RigidSurjection α γ ≃ RigidSurjection β δ where
  toFun f := ((ofOrderIso e₂).comp f).comp (ofOrderIso e₁.symm)
  invFun g := ((ofOrderIso e₂.symm).comp g).comp (ofOrderIso e₁)
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp

@[simp] lemma congr_apply (e₁ : α ≃o β) (e₂ : γ ≃o δ) (f : RigidSurjection α γ) (x : β) :
    congr e₁ e₂ f x = e₂ (f (e₁.symm x)) := by rfl

end Basic

/-- Decidable equality on `RigidSurjection α β` when `α` is finite and `β` has decidable equality.
-/
instance instDecidableEq {α β : Type*} [Preorder α] [Preorder β] [Fintype α] [DecidableEq β] :
    DecidableEq (RigidSurjection α β) :=
  fun f g ↦ decidable_of_iff (⇑f = ⇑g) DFunLike.coe_fn_eq

/-- Computable `Fintype` instance on `RigidSurjection α β` for finite decidable preorders. -/
instance instFintype {α β : Type*} [Preorder α] [DecidableLE α] [DecidableEq α] [Fintype α]
    [Preorder β] [DecidableLE β] [DecidableEq β] [Fintype β] :
    Fintype (RigidSurjection α β) :=
  Fintype.ofEquiv
    { f : α → β // (∀ b : β, ∃ x : α, f x = b) ∧
      ∀ (x : α) (b : β), b ≤ f x → ∃ y : α, y ≤ x ∧ f y = b }
    { toFun := fun x ↦ ⟨x.1, isRigidSurjection_iff_forall_le.mpr ⟨x.2.1, x.2.2⟩⟩
      invFun := fun f ↦ ⟨f, isRigidSurjection_iff_forall_le.mp f.isRigidSurjection⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Finiteness of `RigidSurjection α β` between finite preordered types. -/
instance instFinite {α β : Type*} [Preorder α] [Preorder β] [Finite α] [Finite β] :
    Finite (RigidSurjection α β) := by
  classical cases nonempty_fintype α; cases nonempty_fintype β; exact Finite.of_fintype _

section ParamWordDuality

/-- Canonical bijection between rigid surjections `Fin n → Fin m` and empty-alphabet parameter
words `Combinatorics.ParamWord PEmpty m n`. -/
def equivParamWordPEmpty (n m : ℕ) :
    RigidSurjection (Fin n) (Fin m) ≃ Combinatorics.ParamWord PEmpty m n where
  toFun f :=
    { idxFun := fun i ↦ Sum.inr (f i)
      surj := fun j ↦ let ⟨i, hi⟩ := f.surjective j; ⟨i, by simp [hi]⟩
      asc := fun {i j₁ j₂} hj hi ↦ by
        have hfi : f i = j₂ := Sum.inr.inj hi
        obtain ⟨i', hi'_le, hfi'⟩ :=
          (isRigidSurjection_iff_forall_le.mp f.isRigidSurjection).2 i j₁ (hfi ▸ le_of_lt hj)
        have hi'_ne : i' ≠ i := fun h ↦ ne_of_lt hj (hfi'.symm.trans ((congrArg f h).trans hfi))
        exact ⟨i', lt_of_le_of_ne hi'_le hi'_ne, by simp [hfi']⟩ }
  invFun w :=
    { toFun := fun i ↦ (w.idxFun i).elim PEmpty.elim _root_.id
      isRigidSurjection' := by
        have hw : ∀ i : Fin n,
            w.idxFun i = Sum.inr ((w.idxFun i).elim PEmpty.elim _root_.id) := fun i ↦ by
          rcases w.idxFun i with e | _ <;> [exact e.elim; rfl]
        rw [isRigidSurjection_iff_forall_le]
        refine ⟨fun j ↦ let ⟨i, hi⟩ := w.surj j; ⟨i, by simp [hi]⟩, fun i b hb ↦ ?_⟩
        rcases eq_or_lt_of_le hb with rfl | hlt
        · exact ⟨i, le_rfl, rfl⟩
        · obtain ⟨i', hi', hfun⟩ := w.asc hlt (hw i)
          exact ⟨i', le_of_lt hi', by simp [hfun]⟩ }
  left_inv f := by ext i; rfl
  right_inv w := by
    ext i; change Sum.inr ((w.idxFun i).elim PEmpty.elim _root_.id) = w.idxFun i
    rcases w.idxFun i with e | _ <;> [exact e.elim; rfl]

@[simp] lemma equivParamWordPEmpty_apply_idxFun {n m : ℕ}
    (f : RigidSurjection (Fin n) (Fin m)) (i : Fin n) :
    (equivParamWordPEmpty n m f).idxFun i = Sum.inr (f i) := by rfl

@[simp] lemma equivParamWordPEmpty_symm_apply {n m : ℕ}
    (w : Combinatorics.ParamWord PEmpty m n) (i : Fin n) :
    (equivParamWordPEmpty n m).symm w i = (w.idxFun i).elim PEmpty.elim _root_.id := by rfl

@[simp] lemma equivParamWordPEmpty_id (n : ℕ) :
    equivParamWordPEmpty n n (RigidSurjection.id (Fin n)) =
      Combinatorics.ParamWord.id PEmpty n := by ext i; rfl

/-- `equivParamWordPEmpty` is contravariant with respect to composition, sending `f.comp g` to
`(equivParamWordPEmpty n m g).comp (equivParamWordPEmpty m k f)`. -/
@[simp] theorem equivParamWordPEmpty_comp {k m n : ℕ}
    (f : RigidSurjection (Fin m) (Fin k)) (g : RigidSurjection (Fin n) (Fin m)) :
    equivParamWordPEmpty n k (f.comp g) =
      (equivParamWordPEmpty n m g).comp (equivParamWordPEmpty m k f) := by ext i; rfl

/-- When `n < m`, `RigidSurjection (Fin n) (Fin m)` is empty. -/
theorem isEmpty_of_lt {m n : ℕ} (h : n < m) : IsEmpty (RigidSurjection (Fin n) (Fin m)) :=
  (equivParamWordPEmpty.{0} n m).isEmpty_congr.mpr
    (Combinatorics.ParamWord.isEmpty_of_lt (α := PEmpty.{1}) h)

/-- The only rigid surjection `Fin n → Fin n` is `RigidSurjection.id (Fin n)`. -/
theorem eq_id_fin {n : ℕ} (f : RigidSurjection (Fin n) (Fin n)) :
    f = RigidSurjection.id (Fin n) :=
  (equivParamWordPEmpty.{0} n n).injective <|
    (Combinatorics.ParamWord.eq_id (equivParamWordPEmpty.{0} n n f)).trans
      (equivParamWordPEmpty_id.{0} n).symm

/-- `RigidSurjection (Fin n) (Fin n)` is a subsingleton. -/
instance instSubsingletonSelfFin (n : ℕ) : Subsingleton (RigidSurjection (Fin n) (Fin n)) :=
  ⟨fun f g ↦ f.eq_id_fin.trans g.eq_id_fin.symm⟩

end ParamWordDuality

/-! ### 6. Dual Ramsey Theorem for Rigid Surjections and Concrete Benchmarks -/

/-- **Dual Ramsey Theorem on Finite Ordinals**: for any nonempty finite palette `κ` and sizes
`k, m : ℕ`, there exists `N : ℕ` such that every `κ`-coloring of `RigidSurjection (Fin N) (Fin k)`
admits a rigid surjection `g : RigidSurjection (Fin N) (Fin m)` monochromatic on all compositions
`f.comp g` (`f : RigidSurjection (Fin m) (Fin k)`). -/
theorem exists_ramsey_fin (κ : Type*) [Finite κ] [Nonempty κ] (k m : ℕ) :
    ∃ N : ℕ, ∀ C : RigidSurjection (Fin N) (Fin k) → κ,
      ∃ (g : RigidSurjection (Fin N) (Fin m)) (c : κ),
        ∀ f : RigidSurjection (Fin m) (Fin k), C (f.comp g) = c := by
  obtain ⟨N, hN⟩ := Combinatorics.ParamWord.exists_mono_in_high_dimension PEmpty.{1} κ k m
  refine ⟨N, fun C ↦ ?_⟩
  obtain ⟨v, c, hv⟩ := hN fun w ↦ C ((equivParamWordPEmpty.{0} N k).symm w)
  refine ⟨(equivParamWordPEmpty.{0} N m).symm v, c, fun f ↦ ?_⟩
  have hcomp :
      f.comp ((equivParamWordPEmpty.{0} N m).symm v) =
        (equivParamWordPEmpty.{0} N k).symm (v.comp (equivParamWordPEmpty.{0} m k f)) := by
    apply (equivParamWordPEmpty.{0} N k).injective
    rw [equivParamWordPEmpty_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hcomp]; exact hv (equivParamWordPEmpty.{0} m k f)

/-- **Dual Ramsey Theorem for Finite Linear Orders**: for any finite linear orders `K` and `L` and
any nonempty finite palette `κ`, there exists `N : ℕ` such that every `κ`-coloring of
`RigidSurjection (Fin N) K` admits a rigid surjection `g : RigidSurjection (Fin N) L` monochromatic
across all `f.comp g` (`f : RigidSurjection L K`). -/
theorem exists_ramsey (K : Type*) [LinearOrder K] [Finite K]
    (L : Type*) [LinearOrder L] [Finite L] (κ : Type*) [Finite κ] [Nonempty κ] :
    ∃ N : ℕ, ∀ C : RigidSurjection (Fin N) K → κ,
      ∃ (g : RigidSurjection (Fin N) L) (c : κ),
        ∀ f : RigidSurjection L K, C (f.comp g) = c := by
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype L := Fintype.ofFinite L
  let eK : Fin (Fintype.card K) ≃o K := Fintype.orderIsoFinOfCardEq K rfl
  let eL : Fin (Fintype.card L) ≃o L := Fintype.orderIsoFinOfCardEq L rfl
  obtain ⟨N, hN⟩ := exists_ramsey_fin κ (Fintype.card K) (Fintype.card L)
  refine ⟨N, fun C ↦ ?_⟩
  obtain ⟨g₀, c, hg₀⟩ := hN fun h ↦ C ((ofOrderIso eK).comp h)
  refine ⟨(ofOrderIso eL).comp g₀, c, fun f ↦ ?_⟩
  let f₀ : RigidSurjection (Fin (Fintype.card L)) (Fin (Fintype.card K)) :=
    ((ofOrderIso eK.symm).comp f).comp (ofOrderIso eL)
  have hfg : f.comp ((ofOrderIso eL).comp g₀) = (ofOrderIso eK).comp (f₀.comp g₀) := by
    ext x; simp [f₀]
  rw [hfg]; exact hg₀ f₀

/-- Small-dimension negative witness for Dual Ramsey: at `N = 3`, `K = Fin 2`, `L = Fin 3`, and `2`
colors, coloring `f : RigidSurjection (Fin 3) (Fin 2)` by `f 1` admits no monochromatic
`g : RigidSurjection (Fin 3) (Fin 3)`. -/
theorem not_ramsey_fin3_fin2_fin3 :
    ∃ C : RigidSurjection (Fin 3) (Fin 2) → Fin 2,
      ∀ (g : RigidSurjection (Fin 3) (Fin 3)) (c : Fin 2),
        ∃ f : RigidSurjection (Fin 3) (Fin 2), C (f.comp g) ≠ c := by
  let f₀ : RigidSurjection (Fin 3) (Fin 2) :=
    ⟨![0, 0, 1], isRigidSurjection_iff_forall_le.mpr ⟨by decide, by decide⟩⟩
  let f₁ : RigidSurjection (Fin 3) (Fin 2) :=
    ⟨![0, 1, 1], isRigidSurjection_iff_forall_le.mpr ⟨by decide, by decide⟩⟩
  refine ⟨fun f ↦ f 1, fun g c ↦ ?_⟩
  rw [g.eq_id_fin]
  have hc : c = 0 ∨ c = 1 := by
    rcases c with ⟨_ | _ | n, hn⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  rcases hc with rfl | rfl
  · exact ⟨f₁, by decide⟩
  · exact ⟨f₀, by decide⟩

end RigidSurjection

/-- Concrete positive/negative separation witness on `Fin 3 → Fin 2`: the tuple `![0, 1, 0]` is a
rigid surjection (`min f⁻¹(0) = 0 < 1 = min f⁻¹(1)`) that is not monotone (`f 1 = 1 > 0 = f 2`). -/
theorem isRigidSurjection_nonMonotone_fin3_fin2 :
    IsRigidSurjection (![0, 1, 0] : Fin 3 → Fin 2) ∧
      ¬ Monotone (![0, 1, 0] : Fin 3 → Fin 2) := by
  refine ⟨isRigidSurjection_iff_forall_le.mpr ⟨by decide, by decide⟩, fun hmono ↦ ?_⟩
  have h12 : (1 : Fin 3) ≤ 2 := by decide
  exact absurd (hmono h12) (by decide)

/-- Concrete negative separation witness on `Fin 3 → Fin 2`: the tuple `![1, 0, 1]` is surjective
but not a rigid surjection (the lower set `{0}` maps to `{1}`, which is not a lower set in `Fin 2`).
-/
theorem surjective_not_isRigidSurjection_fin3_fin2 :
    Function.Surjective (![1, 0, 1] : Fin 3 → Fin 2) ∧
      ¬ IsRigidSurjection (![1, 0, 1] : Fin 3 → Fin 2) := by
  refine ⟨by decide, fun hrig ↦ ?_⟩
  obtain ⟨_, hlift⟩ := isRigidSurjection_iff_forall_le.mp hrig
  obtain ⟨y, _, _⟩ := hlift 0 0 (by decide)
  revert y; decide

/-- Non-degeneracy witness: `RigidSurjection (Fin 3) (Fin 2)` has at least two distinct elements. -/
theorem RigidSurjection.nontrivial_fin3_fin2 : Nontrivial (RigidSurjection (Fin 3) (Fin 2)) := by
  let f₀ : RigidSurjection (Fin 3) (Fin 2) :=
    ⟨![0, 0, 1], isRigidSurjection_iff_forall_le.mpr ⟨by decide, by decide⟩⟩
  let f₁ : RigidSurjection (Fin 3) (Fin 2) :=
    ⟨![0, 1, 1], isRigidSurjection_iff_forall_le.mpr ⟨by decide, by decide⟩⟩
  exact ⟨⟨f₀, f₁, fun h ↦ absurd (congrArg (fun f ↦ f 1) h) (by decide)⟩⟩

end Order
