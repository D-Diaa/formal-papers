module

public import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
public import PaperLib.Algebra.Lie.LieHyperalgebra.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Setoid.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat

/-!
# Strongly Regular Quotients and the Fundamental Commutative Quotient of Hyperstructures
Strongly regular equivalence relations and fundamental quotient structures for general hyperrings,
general hyperfields, hypervector spaces, and Lie hyperalgebras (`SetRelBarBar`,
`nonemptyHaddFin*`, `nonemptyHmulFin*`, `GeneralHyperring.IsStronglyRegular`, `relGamma`,
`relAlpha`, `AlphaQuotient`, `GeneralHyperfield.relGammaStar_eq_relAlphaStar`,
`DiscreteHyper.alphaQuotientRingEquiv`, `HyperVectorSpace.quotientAddCommGroup`,
`LieHyperalgebra.IsStronglyRegular*`, `LieHyperQuotient`, and converse characterization).
-/

public section

namespace PaperLib

/-! ### Section 1: Double-Bar Setwise Relation (`SetRelBarBar`) -/
/-- Double-bar setwise lifting `A \bar{\bar{r}} B`: every `a ∈ A` and `b ∈ B` satisfy `r a b`. -/
@[expose] def SetRelBarBar {α : Type*} (r : α → α → Prop) (A B : Set α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, r a b
lemma setRelBarBar_def {α : Type*} (r : α → α → Prop) (A B : Set α) :
    SetRelBarBar r A B = ∀ a ∈ A, ∀ b ∈ B, r a b := rfl
@[grind =] lemma setRelBarBar_iff {α : Type*} {r : α → α → Prop} {A B : Set α} :
    SetRelBarBar r A B ↔ ∀ a ∈ A, ∀ b ∈ B, r a b := Iff.rfl
lemma setRelBarBar_singleton {α : Type*} {r : α → α → Prop} {a b : α} :
    SetRelBarBar r {a} {b} ↔ r a b := by simp [setRelBarBar_iff]
namespace SetRelBarBar
theorem rel_of_mem {α : Type*} {r : α → α → Prop} {A B : Set α}
    (h : SetRelBarBar r A B) {a b : α} (ha : a ∈ A) (hb : b ∈ B) : r a b := h a ha b hb
theorem symm {α : Type*} {r : α → α → Prop} {A B : Set α}
    (h : SetRelBarBar r A B) (hr : ∀ ⦃a b : α⦄, r a b → r b a) : SetRelBarBar r B A :=
  fun b hb a ha ↦ hr (h a ha b hb)
theorem mono {α : Type*} {r₁ r₂ : α → α → Prop} {A B : Set α}
    (h : SetRelBarBar r₁ A B) (hr : r₁ ≤ r₂) : SetRelBarBar r₂ A B :=
  fun a ha b hb ↦ hr a b (h a ha b hb)
theorem subset {α : Type*} {r : α → α → Prop} {A₁ A₂ B₁ B₂ : Set α}
    (h : SetRelBarBar r A₂ B₂) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : SetRelBarBar r A₁ B₁ :=
  fun a ha b hb ↦ h a (hA ha) b (hB hb)
/-- Transitivity of `SetRelBarBar` across a nonempty middle set `B`. -/
theorem trans {α : Type*} {r : α → α → Prop} {A B C : Set α}
    (hAB : SetRelBarBar r A B) (hBC : SetRelBarBar r B C) (hB : B.Nonempty)
    (hr : ∀ ⦃a b c : α⦄, r a b → r b c → r a c) : SetRelBarBar r A C := fun a ha c hc ↦ by
  rcases hB with ⟨b, hb⟩; exact hr (hAB a ha b hb) (hBC b hb c hc)
/-- General lifting of one-step `SetRelBarBar s (op x) (op y)` along `Relation.TransGen r`. -/
theorem transGen_lift {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (hs : ∀ ⦃a b c : β⦄, s a b → s b c → s a c) (op : α → Set β)
    (hne : ∀ z : α, (op z).Nonempty) (hop : ∀ {x y : α}, r x y → SetRelBarBar s (op x) (op y))
    {x y : α} (hxy : Relation.TransGen r x y) : SetRelBarBar s (op x) (op y) := by
  induction hxy with
  | single h => exact hop h | tail _ hyz ih => exact ih.trans (hop hyz) (hne _) hs
/-- Self-lifting of one-step `SetRelBarBar (Relation.TransGen r) (op x) (op y)`. -/
theorem transGen_lift_self {α : Type*} {r : α → α → Prop} (op : α → Set α)
    (hne : ∀ z : α, (op z).Nonempty)
    (hop : ∀ {x y : α}, r x y → SetRelBarBar (Relation.TransGen r) (op x) (op y))
    {x y : α} (hxy : Relation.TransGen r x y) : SetRelBarBar (Relation.TransGen r) (op x) (op y) :=
  transGen_lift (fun _ _ _ ↦ Relation.TransGen.trans) op hne hop hxy
end SetRelBarBar

/-! ### Section 2: Nonempty Tuple Hypersums, Hyperproducts, and Unital Hypermultiplication -/
section NonemptyFinOps
private lemma fin_snoc_comp_succ {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (a : α) :
    (fun i : Fin (n + 1) ↦ @Fin.snoc (n + 1) (fun _ ↦ α) f a i.succ) =
      @Fin.snoc n (fun _ ↦ α) (fun j ↦ f j.succ) a := by
  ext i; refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ ?_) i
  change @Fin.snoc (n + 1) (fun _ ↦ α) f a j.succ.castSucc =
    @Fin.snoc n (fun _ ↦ α) (fun j ↦ f j.succ) a j.castSucc
  rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
section HaddFin
variable {H : Type*} [HyperAdd H]
/-- Right-associated nonempty finite tuple hypersum `A₀ + (A₁ + ⋯ + Aₘ)` without `0 : H`. -/
@[expose] def nonemptyHaddFinSet : ∀ {m : ℕ}, (Fin (m + 1) → Set H) → Set H
  | 0, A => A 0 | _ + 1, A => haddSet (A 0) (nonemptyHaddFinSet fun i ↦ A i.succ)
@[simp, grind =] lemma nonemptyHaddFinSet_zero (A : Fin 1 → Set H) :
    nonemptyHaddFinSet A = A 0 := rfl
@[simp, grind =] lemma nonemptyHaddFinSet_succ {m : ℕ} (A : Fin (m + 2) → Set H) :
    nonemptyHaddFinSet A = haddSet (A 0) (nonemptyHaddFinSet fun i ↦ A i.succ) := rfl
/-- Right-associated nonempty finite tuple hypersum `x₀ + (x₁ + ⋯ + xₘ)` without `0 : H`. -/
@[expose] def nonemptyHaddFin : ∀ {m : ℕ}, (Fin (m + 1) → H) → Set H
  | 0, x => {x 0} | _ + 1, x => haddLeft (x 0) (nonemptyHaddFin fun i ↦ x i.succ)
@[simp, grind =] lemma nonemptyHaddFin_zero (x : Fin 1 → H) : nonemptyHaddFin x = {x 0} := rfl
@[simp, grind =] lemma nonemptyHaddFin_succ {m : ℕ} (x : Fin (m + 2) → H) :
    nonemptyHaddFin x = haddLeft (x 0) (nonemptyHaddFin fun i ↦ x i.succ) := rfl
theorem nonemptyHaddFin_eq_nonemptyHaddFinSet {m : ℕ} (x : Fin (m + 1) → H) :
    nonemptyHaddFin x = nonemptyHaddFinSet fun i ↦ {x i} := by
  induction m with | zero => rfl | succ _ ih =>
    rw [nonemptyHaddFin_succ, nonemptyHaddFinSet_succ, haddSet_singleton_left, ih]
theorem nonemptyHaddFinSet_mono {m : ℕ} {A B : Fin (m + 1) → Set H} (h : ∀ i, A i ⊆ B i) :
    nonemptyHaddFinSet A ⊆ nonemptyHaddFinSet B := by
  induction m with | zero => exact h 0 | succ _ ih => exact haddSet_mono (h 0) (ih fun i ↦ h i.succ)
theorem nonemptyHaddFinSet_eq_haddListSet [Zero H] {m : ℕ} (A : Fin (m + 1) → Set H) :
    nonemptyHaddFinSet A = haddListSet (List.ofFn A) := by
  induction m with | zero => simp | succ m ih =>
    rw [nonemptyHaddFinSet_succ, ih (fun i ↦ A i.succ)]
    cases m with | zero => simp [List.ofFn_succ] | succ m =>
      have h1 := List.ofFn_succ (f := A)
      have h2 := List.ofFn_succ (f := fun i : Fin (m + 2) ↦ A i.succ)
      rw [h1, h2, haddListSet_cons_cons, ← h2]
theorem nonemptyHaddFin_eq_haddList [Zero H] {m : ℕ} (x : Fin (m + 1) → H) :
    nonemptyHaddFin x = haddList (List.ofFn x) := by
  rw [haddList_eq_haddListSet_map_singleton, List.map_ofFn, ← nonemptyHaddFinSet_eq_haddListSet]
  exact nonemptyHaddFin_eq_nonemptyHaddFinSet x
end HaddFin
section HaddFinMarty
variable {H : Type*} [AddMartyHypergroup H]
theorem nonemptyHaddFinSet_nonempty {m : ℕ} {A : Fin (m + 1) → Set H}
    (hA : ∀ i, (A i).Nonempty) : (nonemptyHaddFinSet A).Nonempty := by
  induction m with
  | zero => exact hA 0 | succ _ ih => exact haddSet_nonempty (hA 0) (ih fun i ↦ hA i.succ)
theorem nonemptyHaddFin_nonempty {m : ℕ} (x : Fin (m + 1) → H) : (nonemptyHaddFin x).Nonempty :=
  nonemptyHaddFin_eq_nonemptyHaddFinSet x ▸
    nonemptyHaddFinSet_nonempty fun i ↦ Set.singleton_nonempty (x i)
theorem nonemptyHaddFinSet_snoc {m : ℕ} (A : Fin (m + 1) → Set H) (B : Set H) :
    nonemptyHaddFinSet (@Fin.snoc (m + 1) (fun _ ↦ Set H) A B) =
      haddSet (nonemptyHaddFinSet A) B := by
  induction m with
  | zero =>
    change haddSet (@Fin.snoc 1 (fun _ ↦ Set H) A B 0)
        (@Fin.snoc 1 (fun _ ↦ Set H) A B (Fin.last 1)) = haddSet (A 0) B
    rw [Fin.snoc_apply_zero, Fin.snoc_last]
  | succ _ ih =>
    rw [nonemptyHaddFinSet_succ, fin_snoc_comp_succ, ih, ← AddMartyHypergroup.haddSet_assoc]
    simp [Fin.snoc_apply_zero]
theorem nonemptyHaddFinSet_cons {m : ℕ} (B : Set H) (A : Fin (m + 1) → Set H) :
    nonemptyHaddFinSet (Fin.cons B A) = haddSet B (nonemptyHaddFinSet A) := by
  simp [nonemptyHaddFinSet_succ, Fin.cons_zero, Fin.cons_succ]
end HaddFinMarty
section HmulFin
variable {R : Type*} [HyperMul R]
/-- Right-associated nonempty finite tuple hyperproduct `A₀ · (A₁ · ⋯ · Aₘ)` without `1 : R`. -/
@[expose] def nonemptyHmulFinSet : ∀ {m : ℕ}, (Fin (m + 1) → Set R) → Set R
  | 0, A => A 0 | _ + 1, A => hmulSet (A 0) (nonemptyHmulFinSet fun i ↦ A i.succ)
@[simp, grind =] lemma nonemptyHmulFinSet_zero (A : Fin 1 → Set R) :
    nonemptyHmulFinSet A = A 0 := rfl
@[simp, grind =] lemma nonemptyHmulFinSet_succ {m : ℕ} (A : Fin (m + 2) → Set R) :
    nonemptyHmulFinSet A = hmulSet (A 0) (nonemptyHmulFinSet fun i ↦ A i.succ) := rfl
/-- Right-associated nonempty finite tuple hyperproduct `x₀ · (x₁ · ⋯ · xₘ)` without `1 : R`. -/
@[expose] def nonemptyHmulFin : ∀ {m : ℕ}, (Fin (m + 1) → R) → Set R
  | 0, x => {x 0} | _ + 1, x => hmulLeft (x 0) (nonemptyHmulFin fun i ↦ x i.succ)
@[simp, grind =] lemma nonemptyHmulFin_zero (x : Fin 1 → R) : nonemptyHmulFin x = {x 0} := rfl
@[simp, grind =] lemma nonemptyHmulFin_succ {m : ℕ} (x : Fin (m + 2) → R) :
    nonemptyHmulFin x = hmulLeft (x 0) (nonemptyHmulFin fun i ↦ x i.succ) := rfl
theorem nonemptyHmulFin_eq_nonemptyHmulFinSet {m : ℕ} (x : Fin (m + 1) → R) :
    nonemptyHmulFin x = nonemptyHmulFinSet fun i ↦ {x i} := by
  induction m with | zero => rfl | succ _ ih =>
    rw [nonemptyHmulFin_succ, nonemptyHmulFinSet_succ, hmulSet_singleton_left, ih]
theorem nonemptyHmulFinSet_mono {m : ℕ} {A B : Fin (m + 1) → Set R} (h : ∀ i, A i ⊆ B i) :
    nonemptyHmulFinSet A ⊆ nonemptyHmulFinSet B := by
  induction m with | zero => exact h 0 | succ _ ih => exact hmulSet_mono (h 0) (ih fun i ↦ h i.succ)
theorem nonemptyHmulFinSet_eq_hmulListSet [One R] {m : ℕ} (A : Fin (m + 1) → Set R) :
    nonemptyHmulFinSet A = hmulListSet (List.ofFn A) := by
  induction m with | zero => simp | succ m ih =>
    rw [nonemptyHmulFinSet_succ, ih (fun i ↦ A i.succ)]
    cases m with | zero => simp [List.ofFn_succ] | succ m =>
      have h1 := List.ofFn_succ (f := A)
      have h2 := List.ofFn_succ (f := fun i : Fin (m + 2) ↦ A i.succ)
      rw [h1, h2, hmulListSet_cons_cons, ← h2]
theorem nonemptyHmulFin_eq_hmulList [One R] {m : ℕ} (x : Fin (m + 1) → R) :
    nonemptyHmulFin x = hmulList (List.ofFn x) := by
  rw [hmulList_eq_hmulListSet_map_singleton, List.map_ofFn, ← nonemptyHmulFinSet_eq_hmulListSet]
  exact nonemptyHmulFin_eq_nonemptyHmulFinSet x
end HmulFin
section HmulFinRing
variable {R : Type*} [GeneralHyperring R]
theorem nonemptyHmulFinSet_nonempty {m : ℕ} {A : Fin (m + 1) → Set R}
    (hA : ∀ i, (A i).Nonempty) : (nonemptyHmulFinSet A).Nonempty := by
  induction m with
  | zero => exact hA 0
  | succ _ ih => exact GeneralHyperring.hmulSet_nonempty (hA 0) (ih fun i ↦ hA i.succ)
theorem nonemptyHmulFin_nonempty {m : ℕ} (x : Fin (m + 1) → R) : (nonemptyHmulFin x).Nonempty :=
  nonemptyHmulFin_eq_nonemptyHmulFinSet x ▸
    nonemptyHmulFinSet_nonempty fun i ↦ Set.singleton_nonempty (x i)
theorem nonemptyHmulFin_cons {m : ℕ} (a : R) (x : Fin (m + 1) → R) :
    nonemptyHmulFin (Fin.cons a x) = hmulLeft a (nonemptyHmulFin x) := by
  simp [nonemptyHmulFin_succ, Fin.cons_zero, Fin.cons_succ]
theorem nonemptyHmulFin_snoc {m : ℕ} (x : Fin (m + 1) → R) (c : R) :
    nonemptyHmulFin (@Fin.snoc (m + 1) (fun _ ↦ R) x c) = hmulRight (nonemptyHmulFin x) c := by
  induction m with
  | zero =>
    change hmulLeft (@Fin.snoc 1 (fun _ ↦ R) x c 0)
        {@Fin.snoc 1 (fun _ ↦ R) x c (Fin.last 1)} = hmulRight {x 0} c
    rw [Fin.snoc_apply_zero, Fin.snoc_last, hmulLeft_singleton, hmulRight_singleton]
  | succ _ ih =>
    rw [nonemptyHmulFin_succ, fin_snoc_comp_succ, ih, Fin.snoc_apply_zero,
      nonemptyHmulFin_succ, ← hmulSet_singleton_right, ← hmulSet_singleton_left,
      ← hmulSet_singleton_left, ← hmulSet_singleton_right, GeneralHyperring.hmulSet_assoc]
theorem hmulLeft_nonemptyHaddFinSet (c : R) {m : ℕ} (A : Fin (m + 1) → Set R) :
    hmulLeft c (nonemptyHaddFinSet A) = nonemptyHaddFinSet (fun i ↦ hmulLeft c (A i)) := by
  induction m with | zero => rfl | succ _ ih =>
    rw [nonemptyHaddFinSet_succ, GeneralHyperring.hmulLeft_haddSet, ih, nonemptyHaddFinSet_succ]
theorem hmulRight_nonemptyHaddFinSet {m : ℕ} (A : Fin (m + 1) → Set R) (c : R) :
    hmulRight (nonemptyHaddFinSet A) c = nonemptyHaddFinSet (fun i ↦ hmulRight (A i) c) := by
  induction m with | zero => rfl | succ _ ih =>
    rw [nonemptyHaddFinSet_succ, GeneralHyperring.hmulRight_haddSet, ih, nonemptyHaddFinSet_succ]
end HmulFinRing
/-- Typeclass asserting that `1 : R` is a two-sided scalar multiplicative identity. -/
class IsUnitalHyperMul (R : Type*) [HyperMul R] [One R] : Prop where
  one_hmul : ∀ a : R, HyperMul.hmul (1 : R) a = {a}
  hmul_one : ∀ a : R, HyperMul.hmul a (1 : R) = {a}
attribute [simp, grind =] IsUnitalHyperMul.one_hmul IsUnitalHyperMul.hmul_one
instance (priority := 100) GeneralHyperfield.toIsUnitalHyperMul {F : Type*} [Zero F] [One F]
    [GeneralHyperfield F] :
    IsUnitalHyperMul F := ⟨GeneralHyperfield.one_hmul, GeneralHyperfield.hmul_one⟩
instance DiscreteHyper.instIsUnitalHyperMul {R : Type*} [MulOneClass R] :
    IsUnitalHyperMul (DiscreteHyper R) where
  one_hmul a := by rcases a with ⟨a⟩; rw [← _root_.DiscreteHyper.mk_one, hmul_mk, one_mul]
  hmul_one a := by rcases a with ⟨a⟩; rw [← _root_.DiscreteHyper.mk_one, hmul_mk, mul_one]
instance OfKrasner.instIsUnitalHyperMul {R : Type*} [KrasnerHyperring R] :
    IsUnitalHyperMul (OfKrasner R) where
  one_hmul a := by rcases a with ⟨a⟩; rw [← mk_one, hmul_mk, one_mul]
  hmul_one a := by rcases a with ⟨a⟩; rw [← mk_one, hmul_mk, mul_one]
end NonemptyFinOps

/-! ### Section 3: Strongly Regular Relations and Quotient Rings -/
namespace GeneralHyperring
section StronglyRegularDef
variable {R : Type*} [HyperAdd R] [HyperMul R]
/-- Strong regularity on a general hyperring `R`. -/
@[expose] def IsStronglyRegular (r : R → R → Prop) : Prop :=
  Equivalence r ∧
    (∀ {x y : R} (c : R), r x y → SetRelBarBar r (HyperAdd.hadd x c) (HyperAdd.hadd y c)) ∧
    (∀ {x y : R} (c : R), r x y → SetRelBarBar r (HyperAdd.hadd c x) (HyperAdd.hadd c y)) ∧
    (∀ {x y : R} (c : R), r x y → SetRelBarBar r (HyperMul.hmul x c) (HyperMul.hmul y c)) ∧
    (∀ {x y : R} (c : R), r x y → SetRelBarBar r (HyperMul.hmul c x) (HyperMul.hmul c y))
lemma isStronglyRegular_def (r : R → R → Prop) : IsStronglyRegular r = (Equivalence r ∧
    (∀ {x y : R} (c : R), r x y → SetRelBarBar r (HyperAdd.hadd x c) (HyperAdd.hadd y c)) ∧
    (∀ {x y : R} (c : R), r x y → SetRelBarBar r (HyperAdd.hadd c x) (HyperAdd.hadd c y)) ∧
    (∀ {x y : R} (c : R), r x y → SetRelBarBar r (HyperMul.hmul x c) (HyperMul.hmul y c)) ∧
    (∀ {x y : R} (c : R), r x y → SetRelBarBar r (HyperMul.hmul c x) (HyperMul.hmul c y))) := rfl
@[grind =] lemma isStronglyRegular_iff {r : R → R → Prop} : IsStronglyRegular r ↔ Equivalence r ∧
    (∀ {x y : R} (c : R), r x y → SetRelBarBar r (HyperAdd.hadd x c) (HyperAdd.hadd y c)) ∧
    (∀ {x y : R} (c : R), r x y → SetRelBarBar r (HyperAdd.hadd c x) (HyperAdd.hadd c y)) ∧
    (∀ {x y : R} (c : R), r x y → SetRelBarBar r (HyperMul.hmul x c) (HyperMul.hmul y c)) ∧
    (∀ {x y : R} (c : R), r x y → SetRelBarBar r (HyperMul.hmul c x) (HyperMul.hmul c y)) := Iff.rfl
/-- Converse characterization: single-valued quotient operations imply strong regularity. -/
theorem isStronglyRegular_of_quotient_ops (s : Setoid R) {Q : Type*}
    (π : R → Q) (hπ : ∀ x y : R, s.r x y ↔ π x = π y) (qadd qmul : Q → Q → Q)
    (hadd_compat : ∀ {x y z : R}, z ∈ HyperAdd.hadd x y → π z = qadd (π x) (π y))
    (hmul_compat : ∀ {x y z : R}, z ∈ HyperMul.hmul x y → π z = qmul (π x) (π y)) :
    IsStronglyRegular s.r := by
  refine ⟨s.iseqv, ?_, ?_, ?_, ?_⟩
  · intro x y c hxy a ha b hb; rw [hπ, hadd_compat ha, hadd_compat hb, (hπ x y).mp hxy]
  · intro x y c hxy a ha b hb; rw [hπ, hadd_compat ha, hadd_compat hb, (hπ x y).mp hxy]
  · intro x y c hxy a ha b hb; rw [hπ, hmul_compat ha, hmul_compat hb, (hπ x y).mp hxy]
  · intro x y c hxy a ha b hb; rw [hπ, hmul_compat ha, hmul_compat hb, (hπ x y).mp hxy]
end StronglyRegularDef
section QuotientRingConstruction
private lemma binOp_sound {R : Type*} {s : Setoid R} (hop : R → R → Set R)
    (hne : ∀ x y, (hop x y).Nonempty)
    (hr : ∀ {x y : R} (c : R), s.r x y → SetRelBarBar s.r (hop x c) (hop y c))
    (hl : ∀ {x y : R} (c : R), s.r x y → SetRelBarBar s.r (hop c x) (hop c y))
    {x₁ x₂ y₁ y₂ : R} (hx : s.r x₁ x₂) (hy : s.r y₁ y₂) :
    s.r (hne x₁ y₁).some (hne x₂ y₂).some :=
  ((hr y₁ hx).trans (hl x₂ hy) (hne x₂ y₁) (fun _ _ _ ↦ s.trans))
    _ (hne x₁ y₁).some_mem _ (hne x₂ y₂).some_mem
private lemma binOp_mk {R : Type*} {s : Setoid R} (hop : R → R → Set R)
    (hne : ∀ x y, (hop x y).Nonempty)
    (hr : ∀ {x y : R} (c : R), s.r x y → SetRelBarBar s.r (hop x c) (hop y c))
    (hl : ∀ {x y : R} (c : R), s.r x y → SetRelBarBar s.r (hop c x) (hop c y))
    {x y z : R} (hz : z ∈ hop x y) :
    Quotient.mk s z = Quotient.map₂' (fun a b ↦ (hne a b).some)
      (fun _ _ hx _ _ hy ↦ binOp_sound hop hne hr hl hx hy) (Quotient.mk s x) (Quotient.mk s y) :=
  Quotient.sound ((hr y (s.refl x)) z hz _ (hne x y).some_mem)
lemma add_comm_of_double_eq {G : Type*} [AddGroup G] {a b : G}
    (heq : (a + b) + (a + b) = (a + a) + (b + b)) : a + b = b + a := by
  have h1 : a + (b + a) + b = a + (a + b) + b := by
    calc a + (b + a) + b = (a + b) + (a + b) := by
          rw [add_assoc a (b + a) b, add_assoc b a b, ← add_assoc a b (a + b)]
      _ = (a + a) + (b + b) := heq
      _ = a + (a + b) + b := by rw [add_assoc a a (b + b), ← add_assoc a b b, ← add_assoc]
  have h2 := congrArg (· + -b) h1
  rw [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at h2
  have h3 := congrArg (-a + ·) h2
  rw [← add_assoc, neg_add_cancel, zero_add, ← add_assoc, neg_add_cancel, zero_add] at h3
  exact h3.symm
/-- Shared `AddGroup (Quotient s)` construction on any nonempty `AddMartyHypergroup H`. -/
@[instance_reducible] noncomputable def martyAddGroup {H : Type*} [Nonempty H]
    [AddMartyHypergroup H] (s : Setoid H)
    (hr : ∀ {x y : H} (c : H), s.r x y → SetRelBarBar s.r (HyperAdd.hadd x c) (HyperAdd.hadd y c))
    (hl : ∀ {x y : H} (c : H), s.r x y → SetRelBarBar s.r (HyperAdd.hadd c x) (HyperAdd.hadd c y)) :
    AddGroup (Quotient s) :=
  let qadd : Quotient s → Quotient s → Quotient s :=
    Quotient.map₂' (fun x y ↦ (AddMartyHypergroup.hadd_nonempty x y).some)
      fun _ _ hx _ _ hy ↦ by exact binOp_sound HyperAdd.hadd _ hr hl hx hy
  let hmk : ∀ {x y z : H}, z ∈ HyperAdd.hadd x y →
      Quotient.mk s z = qadd (Quotient.mk s x) (Quotient.mk s y) := fun hz ↦ by
    exact binOp_mk HyperAdd.hadd _ hr hl hz
  let hassoc : ∀ a b c : Quotient s, qadd (qadd a b) c = qadd a (qadd b c) := fun a b c ↦ by
    refine Quotient.inductionOn₃ a b c fun x y z ↦ ?_
    obtain ⟨u, hu⟩ := AddMartyHypergroup.hadd_nonempty x y
    obtain ⟨w, hw⟩ := AddMartyHypergroup.hadd_nonempty u z
    obtain ⟨v, hv, hwv⟩ := mem_haddLeft_iff.mp
      (AddMartyHypergroup.hadd_assoc x y z ▸ mem_haddRight_iff.mpr ⟨u, hu, hw⟩)
    rw [← hmk hu, ← hmk hw, ← hmk hv, ← hmk hwv]
  let hrl : ∀ a b : Quotient s, ∃ u : Quotient s, qadd a u = b := Quotient.ind₂ fun x y ↦ by
    obtain ⟨u, -, hyu⟩ := mem_haddLeft_iff.mp (AddMartyHypergroup.reprod_left x ▸ Set.mem_univ y)
    exact ⟨Quotient.mk s u, (hmk hyu).symm⟩
  let hrr : ∀ a b : Quotient s, ∃ v : Quotient s, qadd v a = b := Quotient.ind₂ fun x y ↦ by
    obtain ⟨v, -, hyv⟩ := mem_haddRight_iff.mp (AddMartyHypergroup.reprod_right x ▸ Set.mem_univ y)
    exact ⟨Quotient.mk s v, (hmk hyv).symm⟩
  let a₀ : Quotient s := Quotient.mk s (Classical.arbitrary H)
  let qz : Quotient s := (hrl a₀ a₀).choose
  let _ : Zero (Quotient s) := ⟨qz⟩; let _ : Add (Quotient s) := ⟨qadd⟩
  let _ : Neg (Quotient s) := ⟨fun g ↦ (hrr g qz).choose⟩
  { add_assoc := hassoc
    zero_add := fun g ↦ by
      change qadd qz g = g; obtain ⟨e₁, he₁⟩ := hrr a₀ a₀
      have hl : ∀ x, qadd e₁ x = x := fun x ↦ by
        obtain ⟨u, hu⟩ := hrl a₀ x; rw [← hu, ← hassoc, he₁]
      have hqz : ∀ x, qadd x qz = x := fun x ↦ by
        obtain ⟨v, hv⟩ := hrr a₀ x; rw [← hv, hassoc, (hrl a₀ a₀).choose_spec]
      rw [← (hqz e₁).symm.trans (hl qz)]; exact hl g
    add_zero := fun g ↦ by
      change qadd g qz = g
      obtain ⟨v, hv⟩ := hrr a₀ g; rw [← hv, hassoc, (hrl a₀ a₀).choose_spec]
    neg_add_cancel := fun g ↦ (hrr g qz).choose_spec
    sub := fun a b ↦ qadd a (hrr b qz).choose, sub_eq_add_neg := fun _ _ ↦ rfl
    nsmul := nsmulRec, nsmul_zero := fun _ ↦ rfl, nsmul_succ := fun _ _ ↦ rfl
    zsmul := zsmulRec, zsmul_zero' := fun _ ↦ rfl, zsmul_succ' := fun _ _ ↦ rfl
    zsmul_neg' := fun _ _ ↦ rfl }
lemma martyAddGroup_mk_add {H : Type*} [Nonempty H] [AddMartyHypergroup H] (s : Setoid H)
    (hr : ∀ {x y : H} (c : H), s.r x y → SetRelBarBar s.r (HyperAdd.hadd x c) (HyperAdd.hadd y c))
    (hl : ∀ {x y : H} (c : H), s.r x y → SetRelBarBar s.r (HyperAdd.hadd c x) (HyperAdd.hadd c y))
    {x y z : H} (hz : z ∈ HyperAdd.hadd x y) :
    let _ := martyAddGroup s hr hl; Quotient.mk s z = Quotient.mk s x + Quotient.mk s y := by
  exact binOp_mk HyperAdd.hadd _ hr hl hz
variable {R : Type*} [GeneralHyperring R]
/-- Induced additive group structure on the quotient of a hyperring by a strongly regular setoid. -/
@[instance_reducible] noncomputable def quotientAddGroup [Nonempty R] (s : Setoid R)
    (hs : IsStronglyRegular s.r) : AddGroup (Quotient s) := martyAddGroup s hs.2.1 hs.2.2.1
theorem quotientAddGroup_mk_add [Nonempty R] (s : Setoid R) (hs : IsStronglyRegular s.r)
    {x y z : R} (hz : z ∈ HyperAdd.hadd x y) :
    let _ := quotientAddGroup s hs; Quotient.mk s z = Quotient.mk s x + Quotient.mk s y :=
  martyAddGroup_mk_add s hs.2.1 hs.2.2.1 hz
/-- Induced multiplicative semigroup on the quotient of a hyperring by a strongly regular setoid. -/
@[instance_reducible] noncomputable def quotientSemigroup (s : Setoid R)
    (hs : IsStronglyRegular s.r) : Semigroup (Quotient s) :=
  let qmul : Quotient s → Quotient s → Quotient s :=
    Quotient.map₂' (fun x y ↦ (GeneralHyperring.hmul_nonempty x y).some)
      fun _ _ hx _ _ hy ↦ by exact binOp_sound HyperMul.hmul _ hs.2.2.2.1 hs.2.2.2.2 hx hy
  { mul := qmul
    mul_assoc := fun a b c ↦ by
      change qmul (qmul a b) c = qmul a (qmul b c)
      refine Quotient.inductionOn₃ a b c fun x y z ↦ ?_
      have hmk : ∀ {a b w : R}, w ∈ HyperMul.hmul a b →
          Quotient.mk s w = qmul (Quotient.mk s a) (Quotient.mk s b) := fun hw ↦ by
        exact binOp_mk HyperMul.hmul _ hs.2.2.2.1 hs.2.2.2.2 hw
      obtain ⟨u, hu⟩ := GeneralHyperring.hmul_nonempty x y
      obtain ⟨w, hw⟩ := GeneralHyperring.hmul_nonempty u z
      obtain ⟨v, hv, hwv⟩ := mem_hmulLeft_iff.mp
        (GeneralHyperring.hmul_assoc x y z ▸ mem_hmulRight_iff.mpr ⟨u, hu, hw⟩)
      rw [← hmk hu, ← hmk hw, ← hmk hv, ← hmk hwv] }
theorem quotientSemigroup_mk_mul (s : Setoid R) (hs : IsStronglyRegular s.r)
    {x y z : R} (hz : z ∈ HyperMul.hmul x y) :
    let _ := quotientSemigroup s hs; Quotient.mk s z = Quotient.mk s x * Quotient.mk s y := by
  exact binOp_mk HyperMul.hmul _ hs.2.2.2.1 hs.2.2.2.2 hz
private lemma qmul_ldistrib [Nonempty R] (s : Setoid R) (hs : IsStronglyRegular s.r) :
    let _ := quotientAddGroup s hs; let _ := quotientSemigroup s hs
    ∀ a b c : Quotient s, a * (b + c) = a * b + a * c := fun a b c ↦ by
  refine Quotient.inductionOn₃ a b c fun x y z ↦ ?_
  obtain ⟨u, hu⟩ := AddMartyHypergroup.hadd_nonempty y z
  obtain ⟨w, hw⟩ := GeneralHyperring.hmul_nonempty x u
  obtain ⟨p, hp, q, hq, hwpq⟩ := mem_haddSet_iff.mp
    (GeneralHyperring.hmul_hadd x y z ▸ mem_hmulLeft_iff.mpr ⟨u, hu, hw⟩)
  rw [← quotientAddGroup_mk_add s hs hu, ← quotientSemigroup_mk_mul s hs hw,
    ← quotientSemigroup_mk_mul s hs hp, ← quotientSemigroup_mk_mul s hs hq,
    ← quotientAddGroup_mk_add s hs hwpq]
private lemma qmul_rdistrib [Nonempty R] (s : Setoid R) (hs : IsStronglyRegular s.r) :
    let _ := quotientAddGroup s hs; let _ := quotientSemigroup s hs
    ∀ a b c : Quotient s, (a + b) * c = a * c + b * c := fun a b c ↦ by
  refine Quotient.inductionOn₃ a b c fun x y z ↦ ?_
  obtain ⟨u, hu⟩ := AddMartyHypergroup.hadd_nonempty x y
  obtain ⟨w, hw⟩ := GeneralHyperring.hmul_nonempty u z
  obtain ⟨p, hp, q, hq, hwpq⟩ := mem_haddSet_iff.mp
    (GeneralHyperring.hadd_hmul x y z ▸ mem_hmulRight_iff.mpr ⟨u, hu, hw⟩)
  rw [← quotientAddGroup_mk_add s hs hu, ← quotientSemigroup_mk_mul s hs hw,
    ← quotientSemigroup_mk_mul s hs hp, ← quotientSemigroup_mk_mul s hs hq,
    ← quotientAddGroup_mk_add s hs hwpq]
/-- When quotient addition is commutative, `Quotient s` carries a `NonUnitalRing`. -/
@[instance_reducible] noncomputable def quotientNonUnitalRing [Nonempty R] (s : Setoid R)
    (hs : IsStronglyRegular s.r)
    (hcomm : ∀ a b : Quotient s,
      (quotientAddGroup s hs).add a b = (quotientAddGroup s hs).add b a) :
    NonUnitalRing (Quotient s) :=
  let ag := quotientAddGroup s hs; let sg := quotientSemigroup s hs
  let _ : AddGroup (Quotient s) := ag; let _ : Semigroup (Quotient s) := sg
  { ag, sg with
    add_comm := hcomm
    left_distrib := fun a b c ↦ by exact qmul_ldistrib s hs a b c
    right_distrib := fun a b c ↦ by exact qmul_rdistrib s hs a b c
    zero_mul := fun a ↦ by
      have hz : (0 : Quotient s) * a = 0 * a + 0 * a := by rw [← qmul_rdistrib s hs 0 0 a, zero_add]
      simpa only [add_assoc, add_neg_cancel, add_zero] using congrArg (· + -(0 * a)) hz.symm
    mul_zero := fun a ↦ by
      have hz : a * (0 : Quotient s) = a * 0 + a * 0 := by rw [← qmul_ldistrib s hs a 0 0, zero_add]
      simpa only [add_assoc, add_neg_cancel, add_zero] using congrArg (· + -(a * 0)) hz.symm }
/-- When `R` has a bilateral scalar `1`, every strongly regular `Quotient s` forms a `Ring`. -/
@[instance_reducible] noncomputable def quotientRing [Nonempty R] (s : Setoid R)
    (hs : IsStronglyRegular s.r) [One R] [IsUnitalHyperMul R] : Ring (Quotient s) :=
  let ag := quotientAddGroup s hs; let sg := quotientSemigroup s hs
  let _ : AddGroup (Quotient s) := ag; let _ : Semigroup (Quotient s) := sg
  let h1l : ∀ a : Quotient s, Quotient.mk s (1 : R) * a = a :=
    Quotient.ind fun x ↦ (quotientSemigroup_mk_mul s hs (by simp : x ∈ HyperMul.hmul 1 x)).symm
  let h1r : ∀ a : Quotient s, a * Quotient.mk s (1 : R) = a :=
    Quotient.ind fun x ↦ (quotientSemigroup_mk_mul s hs (by simp : x ∈ HyperMul.hmul x 1)).symm
  let hcomm : ∀ a b : Quotient s, a + b = b + a := fun a b ↦ by
    apply add_comm_of_double_eq
    calc (a + b) + (a + b) = (Quotient.mk s (1 : R) + Quotient.mk s 1) * (a + b) := by
          rw [qmul_rdistrib s hs, h1l]
      _ = (a + a) + (b + b) := by
          rw [qmul_ldistrib s hs, qmul_rdistrib s hs, qmul_rdistrib s hs, h1l, h1l]
  let _ : One (Quotient s) := ⟨Quotient.mk s 1⟩; let _ : NatCast (Quotient s) := ⟨Nat.unaryCast⟩
  { quotientNonUnitalRing s hs hcomm with
    one := Quotient.mk s 1
    one_mul := fun a ↦ by change sg.mul (Quotient.mk s 1) a = a; exact h1l a
    mul_one := fun a ↦ by change sg.mul a (Quotient.mk s 1) = a; exact h1r a
    npow := npowRec, npow_zero := fun _ ↦ rfl, npow_succ := fun _ _ ↦ rfl
    natCast := Nat.unaryCast, natCast_zero := rfl, natCast_succ := fun _ ↦ rfl
    intCast := Int.castDef, intCast_ofNat := fun _ ↦ rfl, intCast_negSucc := fun _ ↦ rfl }
end QuotientRingConstruction
end GeneralHyperring

/-! ### Section 4: `relGamma`, `relAlpha`, and Strong Regularity -/
namespace GeneralHyperring
section Relations
variable {R : Type*} [HyperAdd R] [HyperMul R]
/-- Vougiouklis's fundamental relation `γ` on a general hyperring `R`. -/
@[expose] def relGamma (x y : R) : Prop :=
  ∃ (t : ℕ) (k : Fin (t + 1) → ℕ) (c : ∀ i, Fin (k i + 1) → R),
    x ∈ nonemptyHaddFinSet (fun i ↦ nonemptyHmulFin (c i)) ∧
      y ∈ nonemptyHaddFinSet (fun i ↦ nonemptyHmulFin (c i))
lemma relGamma_def (x y : R) : relGamma x y = (∃ (t : ℕ) (k : Fin (t + 1) → ℕ)
    (c : ∀ i, Fin (k i + 1) → R), x ∈ nonemptyHaddFinSet (fun i ↦ nonemptyHmulFin (c i)) ∧
      y ∈ nonemptyHaddFinSet (fun i ↦ nonemptyHmulFin (c i))) := rfl
@[grind =] lemma relGamma_iff {x y : R} : relGamma x y ↔ (∃ (t : ℕ) (k : Fin (t + 1) → ℕ)
    (c : ∀ i, Fin (k i + 1) → R), x ∈ nonemptyHaddFinSet (fun i ↦ nonemptyHmulFin (c i)) ∧
      y ∈ nonemptyHaddFinSet (fun i ↦ nonemptyHmulFin (c i))) := Iff.rfl
/-- Transitive closure `γ*` of Vougiouklis's relation `γ`. -/
@[expose] def relGammaStar : R → R → Prop := Relation.TransGen relGamma
lemma relGammaStar_def (x y : R) : relGammaStar x y = Relation.TransGen relGamma x y := rfl
@[grind =] lemma relGammaStar_iff {x y : R} :
    relGammaStar x y ↔ Relation.TransGen relGamma x y := Iff.rfl
/-- Davvaz–Vougiouklis's commutative relation `α` on a general hyperring `R`. -/
@[expose] def relAlpha (x y : R) : Prop :=
  ∃ (t : ℕ) (σ : Equiv.Perm (Fin (t + 1))) (k : Fin (t + 1) → ℕ)
      (σ_prod : ∀ i, Equiv.Perm (Fin (k i + 1))) (c : ∀ i, Fin (k i + 1) → R),
    x ∈ nonemptyHaddFinSet (fun i ↦ nonemptyHmulFin (c i)) ∧
      y ∈ nonemptyHaddFinSet (fun i ↦ nonemptyHmulFin (fun j ↦ c (σ i) (σ_prod (σ i) j)))
lemma relAlpha_def (x y : R) : relAlpha x y =
    (∃ (t : ℕ) (σ : Equiv.Perm (Fin (t + 1))) (k : Fin (t + 1) → ℕ)
        (σ_prod : ∀ i, Equiv.Perm (Fin (k i + 1))) (c : ∀ i, Fin (k i + 1) → R),
      x ∈ nonemptyHaddFinSet (fun i ↦ nonemptyHmulFin (c i)) ∧
        y ∈ nonemptyHaddFinSet
          (fun i ↦ nonemptyHmulFin (fun j ↦ c (σ i) (σ_prod (σ i) j)))) := rfl
@[grind =] lemma relAlpha_iff {x y : R} : relAlpha x y ↔
    (∃ (t : ℕ) (σ : Equiv.Perm (Fin (t + 1))) (k : Fin (t + 1) → ℕ)
        (σ_prod : ∀ i, Equiv.Perm (Fin (k i + 1))) (c : ∀ i, Fin (k i + 1) → R),
      x ∈ nonemptyHaddFinSet (fun i ↦ nonemptyHmulFin (c i)) ∧
        y ∈ nonemptyHaddFinSet
          (fun i ↦ nonemptyHmulFin (fun j ↦ c (σ i) (σ_prod (σ i) j)))) := Iff.rfl
/-- Transitive closure `α*` of Davvaz–Vougiouklis's relation `α`. -/
@[expose] def relAlphaStar : R → R → Prop := Relation.TransGen relAlpha
lemma relAlphaStar_def (x y : R) : relAlphaStar x y = Relation.TransGen relAlpha x y := rfl
@[grind =] lemma relAlphaStar_iff {x y : R} :
    relAlphaStar x y ↔ Relation.TransGen relAlpha x y := Iff.rfl
theorem relGamma_refl (x : R) : relGamma x x := ⟨0, fun _ ↦ 0, fun _ _ ↦ x, rfl, rfl⟩
theorem relGamma_symm {x y : R} (h : relGamma x y) : relGamma y x := by
  rcases h with ⟨t, k, c, hx, hy⟩; exact ⟨t, k, c, hy, hx⟩
theorem relGamma_le_relAlpha : (relGamma (R := R)) ≤ relAlpha := fun _ _ ⟨t, k, c, hx, hy⟩ ↦
  ⟨t, Equiv.refl _, k, fun _ ↦ Equiv.refl _, c, hx, by simp only [Equiv.refl_apply]; exact hy⟩
theorem relAlpha_refl (x : R) : relAlpha x x := relGamma_le_relAlpha x x (relGamma_refl x)
omit [HyperAdd R] in
private lemma nonemptyHmulFin_perm_inv_eq {t : ℕ} {a b : Fin (t + 1)} (h : a = b)
    (k : Fin (t + 1) → ℕ) (σ_prod : ∀ i, Equiv.Perm (Fin (k i + 1)))
    (c : ∀ i, Fin (k i + 1) → R) :
    nonemptyHmulFin (fun j ↦ c a (σ_prod a ((σ_prod a).symm j))) = nonemptyHmulFin (c b) := by
  subst h; simp
theorem relAlpha_symm {x y : R} (h : relAlpha x y) : relAlpha y x := by
  rcases h with ⟨t, σ, k, σ_prod, c, hx, hy⟩
  refine ⟨t, σ.symm, fun i ↦ k (σ i), fun i ↦ (σ_prod (σ i)).symm,
    fun i j ↦ c (σ i) (σ_prod (σ i) j), hy, ?_⟩
  rwa [show (fun i ↦ nonemptyHmulFin (fun j ↦ c (σ (σ.symm i))
        (σ_prod (σ (σ.symm i)) ((σ_prod (σ (σ.symm i))).symm j)))) =
      (fun i ↦ nonemptyHmulFin (c i)) from
    funext fun i ↦ nonemptyHmulFin_perm_inv_eq (σ.apply_symm_apply i) k σ_prod c]
theorem relGammaStar_le_relAlphaStar : (relGammaStar (R := R)) ≤ relAlphaStar :=
  Relation.TransGen.mono relGamma_le_relAlpha
theorem equivalence_relGammaStar : Equivalence (relGammaStar (R := R)) where
  refl x := Relation.TransGen.single (relGamma_refl x)
  symm h := by
    induction h with
    | single hxy => exact Relation.TransGen.single (relGamma_symm hxy)
    | tail _ hyz ih => exact Relation.TransGen.head (relGamma_symm hyz) ih
  trans := Relation.TransGen.trans
theorem equivalence_relAlphaStar : Equivalence (relAlphaStar (R := R)) where
  refl x := Relation.TransGen.single (relAlpha_refl x)
  symm h := by
    induction h with
    | single hxy => exact Relation.TransGen.single (relAlpha_symm hxy)
    | tail _ hyz ih => exact Relation.TransGen.head (relAlpha_symm hyz) ih
  trans := Relation.TransGen.trans
end Relations
/-- Setoid on `R` associated with Vougiouklis's fundamental relation `relGammaStar`. -/
@[expose] def gammaSetoid (R : Type*) [HyperAdd R] [HyperMul R] : Setoid R :=
  ⟨relGammaStar, equivalence_relGammaStar⟩
/-- Setoid on `R` associated with the commutative fundamental relation `relAlphaStar`. -/
@[expose] def alphaSetoid (R : Type*) [HyperAdd R] [HyperMul R] : Setoid R :=
  ⟨relAlphaStar, equivalence_relAlphaStar⟩
section StrongRegularityOfRelations
variable {R : Type*} [GeneralHyperring R]
private def permSnoc {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i ↦ (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i ↦ (σ.symm i).castSucc)
  left_inv := Fin.lastCases (by simp) fun _ ↦ by simp
  right_inv := Fin.lastCases (by simp) fun _ ↦ by simp
private def permCons {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ)
  left_inv := Fin.cases (by simp) fun _ ↦ by simp
  right_inv := Fin.cases (by simp) fun _ ↦ by simp
private lemma sigma_alpha_single (d : R)
    {p : Σ k : ℕ, Equiv.Perm (Fin (k + 1)) × (Fin (k + 1) → R)}
    (h : p = ⟨0, Equiv.refl _, fun _ ↦ d⟩) :
    nonemptyHmulFin p.2.2 = {d} ∧ nonemptyHmulFin (fun j ↦ p.2.2 (p.2.1 j)) = {d} := by
  subst h; exact ⟨rfl, rfl⟩
private lemma sigma_alpha_val {m : ℕ} {sp : Equiv.Perm (Fin (m + 1))} {f : Fin (m + 1) → R}
    {p : Σ k : ℕ, Equiv.Perm (Fin (k + 1)) × (Fin (k + 1) → R)} (h : p = ⟨m, sp, f⟩) :
    nonemptyHmulFin p.2.2 = nonemptyHmulFin f ∧
      nonemptyHmulFin (fun j ↦ p.2.2 (p.2.1 j)) = nonemptyHmulFin (fun j ↦ f (sp j)) := by
  subst h; exact ⟨rfl, rfl⟩
private lemma sigma_gamma_single (d : R) {p : Σ k : ℕ, Fin (k + 1) → R} (h : p = ⟨0, fun _ ↦ d⟩) :
    nonemptyHmulFin p.2 = {d} := by subst h; rfl
private lemma sigma_gamma_val {m : ℕ} {f : Fin (m + 1) → R} {p : Σ k : ℕ, Fin (k + 1) → R}
    (h : p = ⟨m, f⟩) : nonemptyHmulFin p.2 = nonemptyHmulFin f := by subst h; rfl
private lemma relAlpha_hadd_right_step {x y : R} (d : R) (hxy : relAlpha x y) :
    SetRelBarBar relAlpha (HyperAdd.hadd x d) (HyperAdd.hadd y d) := by
  rcases hxy with ⟨t, σ, k, σ_prod, c, hx, hy⟩; intro u hu v hv
  let P : Fin (t + 2) → Σ m : ℕ, Equiv.Perm (Fin (m + 1)) × (Fin (m + 1) → R) :=
    Fin.lastCases ⟨0, Equiv.refl _, fun _ ↦ d⟩ (fun i ↦ ⟨k i, σ_prod i, c i⟩)
  refine ⟨t + 1, permSnoc σ, fun i ↦ (P i).1, fun i ↦ (P i).2.1, fun i ↦ (P i).2.2, ?_, ?_⟩
  · rw [show (fun i ↦ nonemptyHmulFin (P i).2.2) =
        @Fin.snoc (t + 1) (fun _ ↦ Set R) (fun i ↦ nonemptyHmulFin (c i)) {d} from funext fun i ↦
          Fin.lastCases (Fin.snoc_last _ _ ▸ (sigma_alpha_single d Fin.lastCases_last).1)
            (fun j ↦ Fin.snoc_castSucc _ _ _ ▸ (sigma_alpha_val (Fin.lastCases_castSucc j)).1) i,
      nonemptyHaddFinSet_snoc]; exact mem_haddSet_iff.mpr ⟨x, hx, d, rfl, hu⟩
  · have h2 : (fun i ↦ nonemptyHmulFin fun j ↦ (P (permSnoc σ i)).2.2
          ((P (permSnoc σ i)).2.1 j)) = @Fin.snoc (t + 1) (fun _ ↦ Set R)
          (fun i ↦ nonemptyHmulFin fun j ↦ c (σ i) (σ_prod (σ i) j)) {d} := by
      refine funext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hp : permSnoc σ (Fin.last (t + 1)) = Fin.last (t + 1) := by simp [permSnoc]
        rw [Fin.snoc_last, hp]; exact (sigma_alpha_single d Fin.lastCases_last).2
      · have hp : permSnoc σ j.castSucc = (σ j).castSucc := by simp [permSnoc]
        rw [Fin.snoc_castSucc, hp]; exact (sigma_alpha_val (Fin.lastCases_castSucc (σ j))).2
    rw [h2, nonemptyHaddFinSet_snoc]; exact mem_haddSet_iff.mpr ⟨y, hy, d, rfl, hv⟩
private lemma relAlpha_hadd_left_step {x y : R} (d : R) (hxy : relAlpha x y) :
    SetRelBarBar relAlpha (HyperAdd.hadd d x) (HyperAdd.hadd d y) := by
  rcases hxy with ⟨t, σ, k, σ_prod, c, hx, hy⟩; intro u hu v hv
  let P : Fin (t + 2) → Σ m : ℕ, Equiv.Perm (Fin (m + 1)) × (Fin (m + 1) → R) :=
    Fin.cases ⟨0, Equiv.refl _, fun _ ↦ d⟩ (fun i ↦ ⟨k i, σ_prod i, c i⟩)
  refine ⟨t + 1, permCons σ, fun i ↦ (P i).1, fun i ↦ (P i).2.1, fun i ↦ (P i).2.2, ?_, ?_⟩
  · rw [show (fun i ↦ nonemptyHmulFin (P i).2.2) =
        Fin.cons {d} (fun i ↦ nonemptyHmulFin (c i)) from funext fun i ↦
          Fin.cases (Fin.cons_zero _ _ ▸ (sigma_alpha_single d Fin.cases_zero).1)
            (fun j ↦ Fin.cons_succ _ _ _ ▸ (sigma_alpha_val (Fin.cases_succ j)).1) i,
      nonemptyHaddFinSet_cons]; exact mem_haddSet_iff.mpr ⟨d, rfl, x, hx, hu⟩
  · have h2 : (fun i ↦ nonemptyHmulFin fun j ↦ (P (permCons σ i)).2.2
          ((P (permCons σ i)).2.1 j)) =
        Fin.cons {d} (fun i ↦ nonemptyHmulFin fun j ↦ c (σ i) (σ_prod (σ i) j)) := by
      refine funext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
      · have hp : permCons σ 0 = 0 := by simp [permCons]
        rw [Fin.cons_zero, hp]; exact (sigma_alpha_single d Fin.cases_zero).2
      · have hp : permCons σ j.succ = (σ j).succ := by simp [permCons]
        rw [Fin.cons_succ, hp]; exact (sigma_alpha_val (Fin.cases_succ (σ j))).2
    rw [h2, nonemptyHaddFinSet_cons]; exact mem_haddSet_iff.mpr ⟨d, rfl, y, hy, hv⟩
private lemma relAlpha_hmul_right_step {x y : R} (d : R) (hxy : relAlpha x y) :
    SetRelBarBar relAlpha (HyperMul.hmul x d) (HyperMul.hmul y d) := by
  rcases hxy with ⟨t, σ, k, σ_prod, c, hx, hy⟩; intro u hu v hv
  refine ⟨t, σ, fun i ↦ k i + 1, fun i ↦ permSnoc (σ_prod i),
    fun i ↦ @Fin.snoc (k i + 1) (fun _ ↦ R) (c i) d, ?_, ?_⟩
  · have hu' := hmulRight_nonemptyHaddFinSet (fun i ↦ nonemptyHmulFin (c i)) d ▸
      mem_hmulRight_iff.mpr ⟨x, hx, hu⟩
    rwa [show (fun i ↦ hmulRight (nonemptyHmulFin (c i)) d) =
        (fun i ↦ nonemptyHmulFin (@Fin.snoc (k i + 1) (fun _ ↦ R) (c i) d)) from
          funext fun i ↦ (nonemptyHmulFin_snoc (c i) d).symm] at hu'
  · have hv' := hmulRight_nonemptyHaddFinSet
        (fun i ↦ nonemptyHmulFin (fun j ↦ c (σ i) (σ_prod (σ i) j))) d ▸
      mem_hmulRight_iff.mpr ⟨y, hy, hv⟩
    rwa [show (fun i ↦ hmulRight (nonemptyHmulFin fun j ↦ c (σ i) (σ_prod (σ i) j)) d) =
        (fun i ↦ nonemptyHmulFin fun j ↦ @Fin.snoc (k (σ i) + 1) (fun _ ↦ R) (c (σ i)) d
          (permSnoc (σ_prod (σ i)) j)) from funext fun i ↦ by
            rw [← nonemptyHmulFin_snoc]; exact congrArg (nonemptyHmulFin (R := R)) (funext fun j ↦
              Fin.lastCases (by simp [permSnoc, Fin.snoc_last])
                (fun r ↦ by simp [permSnoc, Fin.snoc_castSucc]) j)] at hv'
private lemma relAlpha_hmul_left_step {x y : R} (d : R) (hxy : relAlpha x y) :
    SetRelBarBar relAlpha (HyperMul.hmul d x) (HyperMul.hmul d y) := by
  rcases hxy with ⟨t, σ, k, σ_prod, c, hx, hy⟩; intro u hu v hv
  refine ⟨t, σ, fun i ↦ k i + 1, fun i ↦ permCons (σ_prod i),
    fun i ↦ @Fin.cons (k i + 1) (fun _ ↦ R) d (c i), ?_, ?_⟩
  · have hu' := hmulLeft_nonemptyHaddFinSet d (fun i ↦ nonemptyHmulFin (c i)) ▸
      mem_hmulLeft_iff.mpr ⟨x, hx, hu⟩
    rwa [show (fun i ↦ hmulLeft d (nonemptyHmulFin (c i))) =
        (fun i ↦ nonemptyHmulFin (@Fin.cons (k i + 1) (fun _ ↦ R) d (c i))) from
          funext fun i ↦ (nonemptyHmulFin_cons d (c i)).symm] at hu'
  · have hv' := hmulLeft_nonemptyHaddFinSet d
        (fun i ↦ nonemptyHmulFin (fun j ↦ c (σ i) (σ_prod (σ i) j))) ▸
      mem_hmulLeft_iff.mpr ⟨y, hy, hv⟩
    rwa [show (fun i ↦ hmulLeft d (nonemptyHmulFin fun j ↦ c (σ i) (σ_prod (σ i) j))) =
        (fun i ↦ nonemptyHmulFin fun j ↦ @Fin.cons (k (σ i) + 1) (fun _ ↦ R) d (c (σ i))
          (permCons (σ_prod (σ i)) j)) from funext fun i ↦ by
            rw [← nonemptyHmulFin_cons]; exact congrArg (nonemptyHmulFin (R := R)) (funext fun j ↦
              Fin.cases (by simp [permCons]) (fun r ↦ by simp [permCons]) j)] at hv'
private lemma relGamma_hadd_right_step {x y : R} (d : R) (hxy : relGamma x y) :
    SetRelBarBar relGamma (HyperAdd.hadd x d) (HyperAdd.hadd y d) := by
  rcases hxy with ⟨t, k, c, hx, hy⟩; intro u hu v hv
  let P : Fin (t + 2) → Σ m : ℕ, Fin (m + 1) → R :=
    Fin.lastCases ⟨0, fun _ ↦ d⟩ (fun i ↦ ⟨k i, c i⟩)
  refine ⟨t + 1, fun i ↦ (P i).1, fun i ↦ (P i).2, ?_, ?_⟩ <;>
    (rw [show (fun i ↦ nonemptyHmulFin (P i).2) =
        @Fin.snoc (t + 1) (fun _ ↦ Set R) (fun i ↦ nonemptyHmulFin (c i)) {d} from funext fun i ↦
          Fin.lastCases (Fin.snoc_last _ _ ▸ sigma_gamma_single d Fin.lastCases_last)
            (fun j ↦ Fin.snoc_castSucc _ _ _ ▸ sigma_gamma_val (Fin.lastCases_castSucc j)) i,
      nonemptyHaddFinSet_snoc])
  exacts [mem_haddSet_iff.mpr ⟨x, hx, d, rfl, hu⟩, mem_haddSet_iff.mpr ⟨y, hy, d, rfl, hv⟩]
private lemma relGamma_hadd_left_step {x y : R} (d : R) (hxy : relGamma x y) :
    SetRelBarBar relGamma (HyperAdd.hadd d x) (HyperAdd.hadd d y) := by
  rcases hxy with ⟨t, k, c, hx, hy⟩; intro u hu v hv
  let P : Fin (t + 2) → Σ m : ℕ, Fin (m + 1) → R :=
    Fin.cases ⟨0, fun _ ↦ d⟩ (fun i ↦ ⟨k i, c i⟩)
  refine ⟨t + 1, fun i ↦ (P i).1, fun i ↦ (P i).2, ?_, ?_⟩ <;>
    (rw [show (fun i ↦ nonemptyHmulFin (P i).2) = Fin.cons {d} (fun i ↦ nonemptyHmulFin (c i))
        from funext fun i ↦ Fin.cases (Fin.cons_zero _ _ ▸ sigma_gamma_single d Fin.cases_zero)
          (fun j ↦ Fin.cons_succ _ _ _ ▸ sigma_gamma_val (Fin.cases_succ j)) i,
      nonemptyHaddFinSet_cons])
  exacts [mem_haddSet_iff.mpr ⟨d, rfl, x, hx, hu⟩, mem_haddSet_iff.mpr ⟨d, rfl, y, hy, hv⟩]
private lemma relGamma_hmul_right_step {x y : R} (d : R) (hxy : relGamma x y) :
    SetRelBarBar relGamma (HyperMul.hmul x d) (HyperMul.hmul y d) := by
  rcases hxy with ⟨t, k, c, hx, hy⟩; intro u hu v hv
  refine ⟨t, fun i ↦ k i + 1, fun i ↦ @Fin.snoc (k i + 1) (fun _ ↦ R) (c i) d, ?_, ?_⟩ <;>
    (rw [show (fun i ↦ nonemptyHmulFin (@Fin.snoc (k i + 1) (fun _ ↦ R) (c i) d)) =
        (fun i ↦ hmulRight (nonemptyHmulFin (c i)) d) from
          funext fun i ↦ nonemptyHmulFin_snoc (c i) d, ← hmulRight_nonemptyHaddFinSet])
  exacts [mem_hmulRight_iff.mpr ⟨x, hx, hu⟩, mem_hmulRight_iff.mpr ⟨y, hy, hv⟩]
private lemma relGamma_hmul_left_step {x y : R} (d : R) (hxy : relGamma x y) :
    SetRelBarBar relGamma (HyperMul.hmul d x) (HyperMul.hmul d y) := by
  rcases hxy with ⟨t, k, c, hx, hy⟩; intro u hu v hv
  refine ⟨t, fun i ↦ k i + 1, fun i ↦ Fin.cons d (c i), ?_, ?_⟩ <;>
    (rw [show (fun i ↦ nonemptyHmulFin (Fin.cons d (c i))) =
        (fun i ↦ hmulLeft d (nonemptyHmulFin (c i))) from
          funext fun i ↦ nonemptyHmulFin_cons d (c i), ← hmulLeft_nonemptyHaddFinSet])
  exacts [mem_hmulLeft_iff.mpr ⟨x, hx, hu⟩, mem_hmulLeft_iff.mpr ⟨y, hy, hv⟩]
private lemma isStronglyRegular_transGen {r : R → R → Prop}
    (heqv : Equivalence (Relation.TransGen r))
    (har : ∀ {x y} c, r x y → SetRelBarBar r (HyperAdd.hadd x c) (HyperAdd.hadd y c))
    (hal : ∀ {x y} c, r x y → SetRelBarBar r (HyperAdd.hadd c x) (HyperAdd.hadd c y))
    (hmr : ∀ {x y} c, r x y → SetRelBarBar r (HyperMul.hmul x c) (HyperMul.hmul y c))
    (hml : ∀ {x y} c, r x y → SetRelBarBar r (HyperMul.hmul c x) (HyperMul.hmul c y)) :
    IsStronglyRegular (Relation.TransGen r) :=
  ⟨heqv,
    fun c ↦ SetRelBarBar.transGen_lift_self _ (fun z ↦ AddMartyHypergroup.hadd_nonempty z c)
      (fun h ↦ (har c h).mono fun _ _ ↦ Relation.TransGen.single),
    fun c ↦ SetRelBarBar.transGen_lift_self _ (AddMartyHypergroup.hadd_nonempty c)
      (fun h ↦ (hal c h).mono fun _ _ ↦ Relation.TransGen.single),
    fun c ↦ SetRelBarBar.transGen_lift_self _ (fun z ↦ GeneralHyperring.hmul_nonempty z c)
      (fun h ↦ (hmr c h).mono fun _ _ ↦ Relation.TransGen.single),
    fun c ↦ SetRelBarBar.transGen_lift_self _ (GeneralHyperring.hmul_nonempty c)
      (fun h ↦ (hml c h).mono fun _ _ ↦ Relation.TransGen.single)⟩
/-- Vougiouklis's relation `relGammaStar` is strongly regular on any `GeneralHyperring R`. -/
theorem isStronglyRegular_relGammaStar : IsStronglyRegular (relGammaStar (R := R)) :=
  isStronglyRegular_transGen equivalence_relGammaStar relGamma_hadd_right_step
    relGamma_hadd_left_step relGamma_hmul_right_step relGamma_hmul_left_step
/-- Davvaz–Vougiouklis's relation `relAlphaStar` is strongly regular on any `GeneralHyperring R`. -/
theorem isStronglyRegular_relAlphaStar : IsStronglyRegular (relAlphaStar (R := R)) :=
  isStronglyRegular_transGen equivalence_relAlphaStar relAlpha_hadd_right_step
    relAlpha_hadd_left_step relAlpha_hmul_right_step relAlpha_hmul_left_step
end StrongRegularityOfRelations
end GeneralHyperring

/-! ### Section 5: `AlphaQuotient`, Minimality, Hyperfield Quotients, and Collapse -/
/-- Davvaz–Vougiouklis's fundamental commutative quotient `R / α*` of a `GeneralHyperring R`. -/
@[expose] def AlphaQuotient (R : Type*) [GeneralHyperring R] : Type _ :=
  Quotient (GeneralHyperring.alphaSetoid R)
namespace AlphaQuotient
section BasicQuotient
variable {R : Type*} [GeneralHyperring R]
/-- Canonical quotient projection `R → AlphaQuotient R`. -/
@[expose] def mk (x : R) : AlphaQuotient R := Quotient.mk (GeneralHyperring.alphaSetoid R) x
lemma mk_def (x : R) : mk x = Quotient.mk (GeneralHyperring.alphaSetoid R) x := rfl
@[elab_as_elim] protected theorem ind {P : AlphaQuotient R → Prop}
    (h : ∀ x : R, P (mk x)) (q : AlphaQuotient R) : P q := Quotient.ind h q
@[elab_as_elim] protected theorem ind₂ {P : AlphaQuotient R → AlphaQuotient R → Prop}
    (h : ∀ x y : R, P (mk x) (mk y)) (q₁ q₂ : AlphaQuotient R) : P q₁ q₂ := Quotient.ind₂ h q₁ q₂
@[elab_as_elim] protected theorem ind₃
    {P : AlphaQuotient R → AlphaQuotient R → AlphaQuotient R → Prop}
    (h : ∀ x y z : R, P (mk x) (mk y) (mk z)) (q₁ q₂ q₃ : AlphaQuotient R) : P q₁ q₂ q₃ :=
  Quotient.inductionOn₃ q₁ q₂ q₃ h
theorem mk_surjective : Function.Surjective (mk (R := R)) := Quotient.mk_surjective
theorem sound {x y : R} (h : GeneralHyperring.relAlphaStar x y) : mk x = mk y := Quotient.sound h
theorem exact {x y : R} (h : mk x = mk y) : GeneralHyperring.relAlphaStar x y := Quotient.exact h
@[grind =] theorem mk_eq_mk_iff {x y : R} :
    mk x = mk y ↔ GeneralHyperring.relAlphaStar x y := Quotient.eq
end BasicQuotient
section RingInstances
variable {R : Type*} [GeneralHyperring R]
private lemma relAlpha_hadd_comm (a b : R) :
    SetRelBarBar GeneralHyperring.relAlpha (HyperAdd.hadd a b) (HyperAdd.hadd b a) := by
  intro x hx y hy
  refine ⟨1, Equiv.swap 0 1, fun _ ↦ 0, fun _ ↦ Equiv.refl _, fun i _ ↦ if i = 0 then a else b,
    ?_, ?_⟩
  · change x ∈ nonemptyHaddFinSet (fun i : Fin 2 ↦ {if i = 0 then a else b})
    rw [nonemptyHaddFinSet_succ, nonemptyHaddFinSet_zero]
    simpa [haddSet_singleton_singleton] using hx
  · rw [show (fun i : Fin 2 ↦ nonemptyHmulFin (fun _ : Fin 1 ↦
          if Equiv.swap 0 1 i = 0 then a else b)) = fun i : Fin 2 ↦ if i = 0 then {b} else {a} from
        funext fun i ↦ by rcases i with ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega],
      nonemptyHaddFinSet_succ, nonemptyHaddFinSet_zero]
    simpa [haddSet_singleton_singleton] using hy
private lemma relAlpha_hmul_comm (a b : R) :
    SetRelBarBar GeneralHyperring.relAlpha (HyperMul.hmul a b) (HyperMul.hmul b a) := by
  intro x hx y hy
  refine ⟨0, Equiv.refl _, fun _ ↦ 1, fun _ ↦ Equiv.swap 0 1, fun _ j ↦ if j = 0 then a else b,
    ?_, ?_⟩
  · simpa [nonemptyHaddFinSet_zero, nonemptyHmulFin_succ, nonemptyHmulFin_zero] using hx
  · rw [nonemptyHaddFinSet_zero, show (fun j : Fin 2 ↦ if Equiv.swap 0 1 j = 0 then a else b) =
        fun j : Fin 2 ↦ if j = 0 then b else a from
      funext fun j ↦ by rcases j with ⟨_ | _ | _, hj⟩ <;> [rfl; rfl; omega]]
    simpa [nonemptyHmulFin_succ, nonemptyHmulFin_zero] using hy
/-- On any nonempty `GeneralHyperring R`, `AlphaQuotient R` forms a `NonUnitalCommRing`. -/
noncomputable instance instNonUnitalCommRing [Nonempty R] : NonUnitalCommRing (AlphaQuotient R) :=
  let s := GeneralHyperring.alphaSetoid R
  let hs := GeneralHyperring.isStronglyRegular_relAlphaStar (R := R)
  let ag := GeneralHyperring.quotientAddGroup s hs
  let sg := GeneralHyperring.quotientSemigroup s hs
  let hadd_comm : ∀ a b : AlphaQuotient R, ag.add a b = ag.add b a :=
    AlphaQuotient.ind₂ fun x y ↦ by
      obtain ⟨u, hu⟩ := AddMartyHypergroup.hadd_nonempty x y
      obtain ⟨v, hv⟩ := AddMartyHypergroup.hadd_nonempty y x
      have h1 := GeneralHyperring.quotientAddGroup_mk_add s hs hu
      have h2 := GeneralHyperring.quotientAddGroup_mk_add s hs hv
      change mk u = ag.add (mk x) (mk y) at h1; change mk v = ag.add (mk y) (mk x) at h2
      rw [← h1, ← h2]
      exact AlphaQuotient.sound (Relation.TransGen.single (relAlpha_hadd_comm x y u hu v hv))
  { GeneralHyperring.quotientNonUnitalRing s hs hadd_comm with
    mul_comm := AlphaQuotient.ind₂ fun x y ↦ by
      obtain ⟨u, hu⟩ := GeneralHyperring.hmul_nonempty x y
      obtain ⟨v, hv⟩ := GeneralHyperring.hmul_nonempty y x
      have h1 := GeneralHyperring.quotientSemigroup_mk_mul s hs hu
      have h2 := GeneralHyperring.quotientSemigroup_mk_mul s hs hv
      change mk u = sg.mul (mk x) (mk y) at h1; change mk v = sg.mul (mk y) (mk x) at h2
      change sg.mul (mk x) (mk y) = sg.mul (mk y) (mk x); rw [← h1, ← h2]
      exact AlphaQuotient.sound (Relation.TransGen.single (relAlpha_hmul_comm x y u hu v hv)) }
theorem mk_eq_add_of_mem_hadd [Nonempty R] {x y z : R} (hz : z ∈ HyperAdd.hadd x y) :
    mk z = mk x + mk y :=
  GeneralHyperring.quotientAddGroup_mk_add (GeneralHyperring.alphaSetoid R)
    GeneralHyperring.isStronglyRegular_relAlphaStar hz
theorem mk_eq_mul_of_mem_hmul [Nonempty R] {x y z : R} (hz : z ∈ HyperMul.hmul x y) :
    mk z = mk x * mk y :=
  GeneralHyperring.quotientSemigroup_mk_mul (GeneralHyperring.alphaSetoid R)
    GeneralHyperring.isStronglyRegular_relAlphaStar hz
/-- When `R` has a two-sided scalar `1`, `AlphaQuotient R` forms a `CommRing`. -/
noncomputable instance instCommRing [Nonempty R] [One R] [IsUnitalHyperMul R] :
    CommRing (AlphaQuotient R) :=
  let nr : NonUnitalCommRing (AlphaQuotient R) := inferInstance
  let _ : Zero (AlphaQuotient R) := nr.toZero; let _ : Add (AlphaQuotient R) := nr.toAdd
  let _ : Mul (AlphaQuotient R) := nr.toMul; let _ : One (AlphaQuotient R) := ⟨mk 1⟩
  let _ : NatCast (AlphaQuotient R) := ⟨Nat.unaryCast⟩
  { nr with
    one := mk 1
    one_mul := AlphaQuotient.ind fun x ↦
      (mk_eq_mul_of_mem_hmul (by simp : x ∈ HyperMul.hmul (1 : R) x)).symm
    mul_one := AlphaQuotient.ind fun x ↦
      (mk_eq_mul_of_mem_hmul (by simp : x ∈ HyperMul.hmul x (1 : R))).symm
    npow := npowRec, npow_zero := fun _ ↦ rfl, npow_succ := fun _ _ ↦ rfl
    natCast := Nat.unaryCast, natCast_zero := rfl, natCast_succ := fun _ ↦ rfl
    intCast := Int.castDef, intCast_ofNat := fun _ ↦ rfl, intCast_negSucc := fun _ ↦ rfl }
@[simp, grind =] theorem mk_one [Nonempty R] [One R] [IsUnitalHyperMul R] : mk (1 : R) = 1 := rfl
end RingInstances
section FieldBasics
variable {F : Type*} [Zero F] [One F] [GeneralHyperfield F]
@[simp, grind =] theorem mk_zero : mk (0 : F) = 0 := by
  have hadd := mk_eq_add_of_mem_hadd (by simp : (0 : F) ∈ HyperAdd.hadd 0 0)
  exact (add_left_cancel (by rw [← hadd, add_zero])).symm
/-- When `AlphaQuotient F` is nontrivial, only `0 : F` maps to `0 : AlphaQuotient F`. -/
@[simp, grind =] theorem mk_eq_zero_iff [Nontrivial (AlphaQuotient F)] {a : F} :
    mk a = 0 ↔ a = 0 := by
  refine ⟨fun ha ↦ by_contra fun ha0 ↦ ?_, fun ha ↦ ha ▸ mk_zero⟩
  have h10 : (1 : F) ≠ 0 := fun h ↦
    zero_ne_one (α := AlphaQuotient F) (by rw [← mk_zero, ← mk_one, h])
  obtain ⟨u, _, hu⟩ := GeneralHyperfield.reprod_hmul_left ha0 (1 : F) h10
  exact one_ne_zero (α := AlphaQuotient F) (by
    calc (1 : AlphaQuotient F) = mk 1 := rfl
      _ = mk a * mk u := mk_eq_mul_of_mem_hmul hu
      _ = 0 * mk u := by rw [ha]
      _ = 0 := zero_mul _)
/-- Constructive `Field` instance on `AlphaQuotient F` when nontrivial. -/
noncomputable instance instField [Nontrivial (AlphaQuotient F)] : Field (AlphaQuotient F) :=
  let h10 : (1 : F) ≠ 0 := fun h ↦
    zero_ne_one (α := AlphaQuotient F) (by rw [← mk_zero, ← mk_one, h])
  let qinv : AlphaQuotient F → AlphaQuotient F := fun q ↦ by
    classical
    exact if hq : q = 0 then 0 else
      let a : F := Quotient.out (s := GeneralHyperring.alphaSetoid F) q
      have ha0 : a ≠ 0 := fun ha ↦ hq (by
        have hout : mk a = q := Quotient.out_eq (s := GeneralHyperring.alphaSetoid F) q
        rw [← hout, ha, mk_zero])
      mk (GeneralHyperfield.reprod_hmul_left ha0 (1 : F) h10).choose
  let cr : CommRing (AlphaQuotient F) := inferInstance
  let _ : Inv (AlphaQuotient F) := ⟨qinv⟩; let _ : Div (AlphaQuotient F) := ⟨fun a b ↦ a * qinv b⟩
  { cr with
    inv := qinv, div := fun a b ↦ a * qinv b, div_eq_mul_inv := fun _ _ ↦ rfl
    zpow := zpowRec, zpow_zero' := fun _ ↦ rfl, zpow_succ' := fun _ _ ↦ rfl
    zpow_neg' := fun _ _ ↦ rfl, exists_pair_ne := exists_pair_ne (AlphaQuotient F)
    inv_zero := by classical change dite (0 = (0 : AlphaQuotient F)) _ _ = 0; simp
    mul_inv_cancel := fun q hq ↦ by
      classical
      let a : F := Quotient.out (s := GeneralHyperring.alphaSetoid F) q
      have ha0 : a ≠ 0 := fun ha ↦ hq (by
        have hout : mk a = q := Quotient.out_eq (s := GeneralHyperring.alphaSetoid F) q
        rw [← hout, ha, mk_zero])
      have hdef : qinv q = mk (GeneralHyperfield.reprod_hmul_left ha0 (1 : F) h10).choose := by
        simp [qinv, hq, a]
      have hout : mk a = q := Quotient.out_eq (s := GeneralHyperring.alphaSetoid F) q
      rw [hdef, ← hout, ← mk_one]
      exact (mk_eq_mul_of_mem_hmul
        (GeneralHyperfield.reprod_hmul_left ha0 (1 : F) h10).choose_spec.2).symm
    nnratCast := NNRat.castRec, nnratCast_def _ := rfl, ratCast := Rat.castRec, ratCast_def _ := rfl
    nnqsmul := _, nnqsmul_def _ _ := rfl, qsmul := _, qsmul_def _ _ := rfl }
/-- `AlphaQuotient F` is nontrivial whenever `2 ≠ 0` in `AlphaQuotient F`. -/
theorem nontrivial_of_two_ne_zero (h2 : (2 : AlphaQuotient F) ≠ 0) :
    Nontrivial (AlphaQuotient F) := ⟨⟨2, 0, h2⟩⟩
end FieldBasics
end AlphaQuotient
namespace GeneralHyperring
section UniversalMinimality
variable {R : Type*} [HyperAdd R] [HyperMul R]
private def prodTuple {Q : Type*} [Mul Q] : ∀ {m : ℕ}, (Fin (m + 1) → Q) → Q
  | 0, f => f 0 | _ + 1, f => f 0 * prodTuple (fun i ↦ f i.succ)
private lemma prodTuple_eq_withOne {Q : Type*} [CommSemigroup Q] {m : ℕ} (f : Fin (m + 1) → Q) :
    ((prodTuple f : Q) : WithOne Q) = ∏ i : Fin (m + 1), (f i : WithOne Q) := by
  induction m with | zero => simp [prodTuple] | succ _ ih =>
    change ((f 0 * prodTuple fun i ↦ f i.succ : Q) : WithOne Q) = _
    rw [WithOne.coe_mul, ih, ← Fin.prod_univ_succ (f := fun i ↦ (f i : WithOne Q))]
omit [HyperAdd R] in
private lemma mk_mem_nonemptyHmulFin {Q : Type*} [Semigroup Q] (π : R → Q)
    (hmul : ∀ {x y z : R}, z ∈ HyperMul.hmul x y → π z = π x * π y)
    {m : ℕ} {x : Fin (m + 1) → R} {z : R} (hz : z ∈ nonemptyHmulFin x) :
    π z = prodTuple (fun i ↦ π (x i)) := by
  induction m generalizing z with
  | zero => rw [nonemptyHmulFin_zero, Set.mem_singleton_iff] at hz; subst hz; rfl
  | succ _ ih =>
    rw [nonemptyHmulFin_succ, mem_hmulLeft_iff] at hz
    rcases hz with ⟨b, hb, hzb⟩; rw [hmul hzb, ih hb]; rfl
omit [HyperMul R] in
private lemma mk_mem_nonemptyHaddFinSet {Q : Type*} [AddCommMonoid Q] (π : R → Q)
    (hadd : ∀ {x y z : R}, z ∈ HyperAdd.hadd x y → π z = π x + π y)
    {m : ℕ} {A : Fin (m + 1) → Set R} {q : Fin (m + 1) → Q}
    (hA : ∀ i, ∀ a ∈ A i, π a = q i) {z : R} (hz : z ∈ nonemptyHaddFinSet A) :
    π z = ∑ i : Fin (m + 1), q i := by
  induction m generalizing z with
  | zero => rw [nonemptyHaddFinSet_zero] at hz; rw [Fin.sum_univ_one]; exact hA 0 z hz
  | succ _ ih =>
    rw [nonemptyHaddFinSet_succ, mem_haddSet_iff] at hz; rcases hz with ⟨a, ha, b, hb, hzab⟩
    rw [hadd hzab, hA 0 a ha, ih (fun i ↦ hA i.succ) hb, ← Fin.sum_univ_succ (f := q)]
/-- Universal minimality of `relAlphaStar` for `NonUnitalCommRing` quotients `Quotient s`. -/
theorem relAlphaStar_le_of_nonUnitalCommRing (s : Setoid R) [NonUnitalCommRing (Quotient s)]
    (hadd : ∀ {x y z : R}, z ∈ HyperAdd.hadd x y →
      Quotient.mk s z = Quotient.mk s x + Quotient.mk s y)
    (hmul : ∀ {x y z : R}, z ∈ HyperMul.hmul x y →
      Quotient.mk s z = Quotient.mk s x * Quotient.mk s y) : (relAlphaStar (R := R)) ≤ s.r := by
  refine Relation.transGen_minimal (r' := s.r) ?_
  intro x y ⟨t, σ, k, σ_prod, c, hx, hy⟩; apply Quotient.exact
  have hx' := mk_mem_nonemptyHaddFinSet (Quotient.mk s) hadd
    (q := fun i ↦ prodTuple (fun j ↦ Quotient.mk s (c i j)))
    (fun i _ ha ↦ mk_mem_nonemptyHmulFin (Quotient.mk s) hmul ha) hx
  have hy' := mk_mem_nonemptyHaddFinSet (Quotient.mk s) hadd
    (q := fun i ↦ prodTuple (fun j ↦ Quotient.mk s (c (σ i) (σ_prod (σ i) j))))
    (fun i _ ha ↦ mk_mem_nonemptyHmulFin (Quotient.mk s) hmul ha) hy
  rw [hx', hy']
  refine (Equiv.sum_comp σ fun i ↦ prodTuple (fun j ↦ Quotient.mk s (c i j))).symm.trans ?_
  congr 1; ext i; apply WithOne.coe_injective; rw [prodTuple_eq_withOne, prodTuple_eq_withOne]
  exact (Equiv.prod_comp (σ_prod (σ i))
    fun j ↦ (Quotient.mk s (c (σ i) j) : WithOne (Quotient s))).symm
/-- Universal minimality of `relAlphaStar` for `CommRing` quotients `Quotient s`. -/
theorem relAlphaStar_le_of_commRing (s : Setoid R) [CommRing (Quotient s)]
    (hadd : ∀ {x y z : R}, z ∈ HyperAdd.hadd x y →
      Quotient.mk s z = Quotient.mk s x + Quotient.mk s y)
    (hmul : ∀ {x y z : R}, z ∈ HyperMul.hmul x y →
      Quotient.mk s z = Quotient.mk s x * Quotient.mk s y) : (relAlphaStar (R := R)) ≤ s.r :=
  relAlphaStar_le_of_nonUnitalCommRing s hadd hmul
end UniversalMinimality
end GeneralHyperring
namespace GeneralHyperfield
section GammaEqAlpha
variable {F : Type*} [Zero F] [One F] [GeneralHyperfield F]
private lemma ringHom_injective_of_field {K R : Type*} [Field K] [Ring R] [Nontrivial R]
    (π : K →+* R) : Function.Injective π := fun a b hab ↦ by_contra fun hne ↦
  one_ne_zero (α := R) (by
    have hsub : π (a - b) = 0 := by rw [map_sub, hab, sub_self]
    calc (1 : R) = π 1 := π.map_one.symm
      _ = π ((a - b) * (a - b)⁻¹) := by rw [mul_inv_cancel₀ (sub_ne_zero.mpr hne)]
      _ = 0 := by rw [map_mul, hsub, zero_mul])
/-- In any `GeneralHyperfield F` whose fundamental quotient `AlphaQuotient F` is nontrivial,
Vougiouklis's relation `γ*` coincides with Davvaz–Vougiouklis's commutative relation `α*`. -/
theorem relGammaStar_eq_relAlphaStar [Nontrivial (AlphaQuotient F)] :
    (GeneralHyperring.relGammaStar (R := F)) = GeneralHyperring.relAlphaStar := by
  refine le_antisymm GeneralHyperring.relGammaStar_le_relAlphaStar fun x y hxy ↦ ?_
  let sG := GeneralHyperring.gammaSetoid F
  let hsG := GeneralHyperring.isStronglyRegular_relGammaStar (R := F)
  let _ : Ring (Quotient sG) := GeneralHyperring.quotientRing sG hsG
  have h0G : Quotient.mk sG (0 : F) = 0 := by
    have h := GeneralHyperring.quotientAddGroup_mk_add sG hsG
      (by simp : (0 : F) ∈ HyperAdd.hadd 0 0)
    change Quotient.mk sG 0 = Quotient.mk sG 0 + Quotient.mk sG 0 at h
    exact (add_left_cancel (by rw [← h, add_zero])).symm
  let π : Quotient sG →+* AlphaQuotient F :=
    { toFun := Quotient.lift AlphaQuotient.mk fun _ _ h ↦
        AlphaQuotient.sound (GeneralHyperring.relGammaStar_le_relAlphaStar _ _ h)
      map_one' := by change Quotient.lift AlphaQuotient.mk _ (Quotient.mk sG 1) = 1; rfl
      map_mul' := Quotient.ind₂ fun a b ↦ by
        obtain ⟨u, hu⟩ := GeneralHyperring.hmul_nonempty a b
        have huG := GeneralHyperring.quotientSemigroup_mk_mul sG hsG hu
        change Quotient.mk sG u = Quotient.mk sG a * Quotient.mk sG b at huG
        change Quotient.lift AlphaQuotient.mk _ (Quotient.mk sG a * Quotient.mk sG b) = _
        rw [← huG]; exact AlphaQuotient.mk_eq_mul_of_mem_hmul hu
      map_zero' := by
        change Quotient.lift AlphaQuotient.mk _ (0 : Quotient sG) = 0
        rw [← h0G]; exact AlphaQuotient.mk_zero
      map_add' := Quotient.ind₂ fun a b ↦ by
        obtain ⟨u, hu⟩ := AddMartyHypergroup.hadd_nonempty a b
        have huG := GeneralHyperring.quotientAddGroup_mk_add sG hsG hu
        change Quotient.mk sG u = Quotient.mk sG a + Quotient.mk sG b at huG
        change Quotient.lift AlphaQuotient.mk _ (Quotient.mk sG a + Quotient.mk sG b) = _
        rw [← huG]; exact AlphaQuotient.mk_eq_add_of_mem_hadd hu }
  have h10 : (1 : F) ≠ 0 := fun h ↦
    zero_ne_one (α := AlphaQuotient F) (by rw [← AlphaQuotient.mk_zero, ← AlphaQuotient.mk_one, h])
  have hsub : Quotient.mk sG x - Quotient.mk sG y = 0 := by
    by_contra hne; obtain ⟨d, hd⟩ := Quotient.exists_rep (Quotient.mk sG x - Quotient.mk sG y)
    have hd0 : d ≠ 0 := fun h ↦ hne (by rw [← hd, h, h0G])
    obtain ⟨u, _, hu⟩ := GeneralHyperfield.reprod_hmul_left hd0 1 h10
    have hm := GeneralHyperring.quotientSemigroup_mk_mul sG hsG hu
    change Quotient.mk sG 1 = Quotient.mk sG d * Quotient.mk sG u at hm
    have hmul1 : (Quotient.mk sG x - Quotient.mk sG y) * Quotient.mk sG u = 1 := by
      rw [← hd]; exact hm.symm
    have hker : π (Quotient.mk sG x - Quotient.mk sG y) = 0 := by
      rw [map_sub]; change AlphaQuotient.mk x - AlphaQuotient.mk y = 0
      rw [AlphaQuotient.sound hxy, sub_self]
    exact one_ne_zero (α := AlphaQuotient F) (by
      calc (1 : AlphaQuotient F) = π 1 := π.map_one.symm
        _ = π ((Quotient.mk sG x - Quotient.mk sG y) * Quotient.mk sG u) := by rw [hmul1]
        _ = 0 := by rw [map_mul, hker, zero_mul])
  exact Quotient.exact (sub_eq_zero.mp hsub)
/-- Uniqueness of nontrivial commutative ring quotients on a `GeneralHyperfield F`. -/
theorem setoid_eq_alphaSetoid_of_nontrivial (s : Setoid F) [CommRing (Quotient s)]
    [Nontrivial (Quotient s)]
    (hadd : ∀ {x y z : F}, z ∈ HyperAdd.hadd x y →
      Quotient.mk s z = Quotient.mk s x + Quotient.mk s y)
    (hmul : ∀ {x y z : F}, z ∈ HyperMul.hmul x y →
      Quotient.mk s z = Quotient.mk s x * Quotient.mk s y) :
    s = GeneralHyperring.alphaSetoid F := by
  have hle := GeneralHyperring.relAlphaStar_le_of_commRing s hadd hmul
  have hs0 : Quotient.mk s (0 : F) = 0 := by
    have h := hadd (by simp : (0 : F) ∈ HyperAdd.hadd (0 : F) 0)
    exact (add_left_cancel (by rw [← h, add_zero])).symm
  have hs1 : Quotient.mk s (1 : F) = 1 := by
    have hm : ∀ q : Quotient s, Quotient.mk s 1 * q = q := Quotient.ind fun a ↦
      (hmul (by simp : a ∈ HyperMul.hmul (1 : F) a)).symm; simpa only [mul_one] using hm 1
  have hnontrivA : Nontrivial (AlphaQuotient F) := by
    refine ⟨⟨1, 0, fun h ↦ zero_ne_one (α := Quotient s) ?_⟩⟩
    have h10 : AlphaQuotient.mk (1 : F) = AlphaQuotient.mk (0 : F) := by simpa using h
    rw [← hs1, ← hs0]; exact (Quotient.sound (hle 1 0 (AlphaQuotient.exact h10))).symm
  let π : AlphaQuotient F →+* Quotient s :=
    { toFun := Quotient.lift (Quotient.mk s) fun _ _ h ↦ Quotient.sound (hle _ _ h)
      map_one' := by change Quotient.lift (Quotient.mk s) _ (AlphaQuotient.mk 1) = 1; exact hs1
      map_mul' := AlphaQuotient.ind₂ fun a b ↦ by
        obtain ⟨u, hu⟩ := GeneralHyperring.hmul_nonempty a b
        change Quotient.lift (Quotient.mk s) _ (AlphaQuotient.mk a * AlphaQuotient.mk b) = _
        rw [← AlphaQuotient.mk_eq_mul_of_mem_hmul hu]; exact hmul hu
      map_zero' := by
        change Quotient.lift (Quotient.mk s) _ (0 : AlphaQuotient F) = 0
        rw [← AlphaQuotient.mk_zero]; exact hs0
      map_add' := AlphaQuotient.ind₂ fun a b ↦ by
        obtain ⟨u, hu⟩ := AddMartyHypergroup.hadd_nonempty a b
        change Quotient.lift (Quotient.mk s) _ (AlphaQuotient.mk a + AlphaQuotient.mk b) = _
        rw [← AlphaQuotient.mk_eq_add_of_mem_hadd hu]; exact hadd hu }
  ext x y; exact ⟨fun hxy ↦ AlphaQuotient.exact (ringHom_injective_of_field π
    (Quotient.sound hxy)), fun hxy ↦ hle x y hxy⟩
end GammaEqAlpha
end GeneralHyperfield
namespace DiscreteHyper
open _root_.DiscreteHyper
section AlphaDiscrete
variable {R : Type*} [CommRing R]
private lemma nonemptyHmulFin_discrete {m : ℕ} (x : Fin (m + 1) → DiscreteHyper R) :
    nonemptyHmulFin x = {⟨∏ i : Fin (m + 1), (x i).val⟩} := by
  induction m with | zero => simp | succ _ ih =>
    rw [nonemptyHmulFin_succ, ih, hmulLeft_singleton, hmul_def]
    congr 1; apply DiscreteHyper.ext; simp [Fin.prod_univ_succ]
private lemma nonemptyHaddFinSet_discrete {m : ℕ} (x : Fin (m + 1) → DiscreteHyper R) :
    nonemptyHaddFinSet (fun i ↦ {x i}) = {⟨∑ i : Fin (m + 1), (x i).val⟩} := by
  induction m with | zero => simp | succ _ ih =>
    rw [nonemptyHaddFinSet_succ, ih, haddSet_singleton_left, haddLeft_singleton, hadd_def]
    congr 1; apply DiscreteHyper.ext; simp [Fin.sum_univ_succ]
private lemma relAlpha_discrete_eq {x y : DiscreteHyper R} (h : GeneralHyperring.relAlpha x y) :
    x = y := by
  rcases h with ⟨t, σ, k, σ_prod, c, hx, hy⟩
  simp only [nonemptyHmulFin_discrete, nonemptyHaddFinSet_discrete, Set.mem_singleton_iff] at hx hy
  rw [hx, hy]; congr 1
  refine (Equiv.sum_comp σ fun i ↦ ∏ j : Fin (k i + 1), (c i j).val).symm.trans ?_
  congr 1; ext i; exact (Equiv.prod_comp (σ_prod (σ i)) fun j ↦ (c (σ i) j).val).symm
theorem relAlphaStar_eq : (GeneralHyperring.relAlphaStar (R := DiscreteHyper R)) = Eq := by
  ext x y; refine ⟨fun hxy ↦ ?_, fun hxy ↦ hxy ▸ (GeneralHyperring.alphaSetoid _).refl x⟩
  induction hxy with | single h => exact relAlpha_discrete_eq h | tail _ h ih =>
    exact ih.trans (relAlpha_discrete_eq h)
theorem relGammaStar_eq : (GeneralHyperring.relGammaStar (R := DiscreteHyper R)) = Eq := by
  ext x y; refine ⟨fun hxy ↦ ?_, fun hxy ↦ hxy ▸ (GeneralHyperring.gammaSetoid _).refl x⟩
  rw [← relAlphaStar_eq (R := R)]; exact GeneralHyperring.relGammaStar_le_relAlphaStar x y hxy
variable (R) in
/-- Canonical ring isomorphism `AlphaQuotient (DiscreteHyper R) ≃+* R` for any `CommRing R`. -/
@[expose] noncomputable def alphaQuotientRingEquiv : AlphaQuotient (DiscreteHyper R) ≃+* R where
  toFun := Quotient.lift DiscreteHyper.val fun _ _ h ↦
    congrArg DiscreteHyper.val ((relAlphaStar_eq (R := R)) ▸ h)
  invFun a := AlphaQuotient.mk ⟨a⟩
  left_inv := AlphaQuotient.ind fun _ ↦ rfl
  right_inv _ := rfl
  map_mul' := AlphaQuotient.ind₂ fun x y ↦ by
    have h : (⟨x.val * y.val⟩ : DiscreteHyper R) ∈ HyperMul.hmul x y := by rw [hmul_def]; rfl
    change Quotient.lift DiscreteHyper.val _ (AlphaQuotient.mk x * AlphaQuotient.mk y) = _
    rw [← AlphaQuotient.mk_eq_mul_of_mem_hmul h]; rfl
  map_add' := AlphaQuotient.ind₂ fun x y ↦ by
    have h : (⟨x.val + y.val⟩ : DiscreteHyper R) ∈ HyperAdd.hadd x y := by rw [hadd_def]; rfl
    change Quotient.lift DiscreteHyper.val _ (AlphaQuotient.mk x + AlphaQuotient.mk y) = _
    rw [← AlphaQuotient.mk_eq_add_of_mem_hadd h]; rfl
@[simp, grind =] theorem alphaQuotientRingEquiv_mk (x : DiscreteHyper R) :
    alphaQuotientRingEquiv R (AlphaQuotient.mk x) = x.val := rfl
@[simp, grind =] theorem alphaQuotientRingEquiv_symm_apply (a : R) :
    (alphaQuotientRingEquiv R).symm a = AlphaQuotient.mk ⟨a⟩ := rfl
end AlphaDiscrete
end DiscreteHyper
namespace AlphaQuotient
/-- Sharpness of the nontriviality assumption (`\label{rem:lha-krasner-alpha-collapse}`):
in Krasner's rational quotient hyperfield `ℚ / ℚˣ`, `0 γ 1` collapses `AlphaQuotient` to zero. -/
theorem subsingleton_ofKrasner_ratTop :
    Subsingleton (AlphaQuotient (OfKrasner (KrasnerQuotient (⊤ : Subgroup ℚˣ)))) := by
  let K := OfKrasner (KrasnerQuotient (⊤ : Subgroup ℚˣ))
  have hmem : ∀ z : KrasnerQuotient (⊤ : Subgroup ℚˣ),
      z ∈ ({0, 1} : Set (KrasnerQuotient (⊤ : Subgroup ℚˣ))) →
        (⟨z⟩ : K) ∈ nonemptyHaddFinSet
          (fun _ : Fin 2 ↦ nonemptyHmulFin (fun _ : Fin 1 ↦ (1 : K))) := fun z hz ↦ by
    rw [nonemptyHaddFinSet_succ, nonemptyHaddFinSet_zero, nonemptyHmulFin_zero,
      haddSet_singleton_singleton, OfKrasner.mem_hadd_iff, OfKrasner.val_one,
      krasnerQuotientRatTop_hadd_one_one]; exact hz
  have hgamma : GeneralHyperring.relGamma (0 : K) 1 :=
    ⟨1, fun _ ↦ 0, fun _ _ ↦ (1 : K), hmem 0 (Or.inl rfl), hmem 1 (Or.inr rfl)⟩
  have hmk : mk (0 : K) = mk (1 : K) := AlphaQuotient.sound
    (GeneralHyperring.relGammaStar_le_relAlphaStar _ _ (Relation.TransGen.single hgamma))
  exact subsingleton_of_zero_eq_one (by simpa only [mk_zero, mk_one] using hmk)
end AlphaQuotient

/-! ### Section 6: Strong Regularity on Hypervector Spaces and Lie Hyperalgebras -/
namespace HyperVectorSpace
/-- Additive strong regularity of a relation `r` on a carrier `M` with `HyperAdd`. -/
@[expose] def IsAddStronglyRegular {M : Type*} [HyperAdd M] (r : M → M → Prop) : Prop :=
  Equivalence r ∧
    (∀ {x y : M} (a : M), r x y → SetRelBarBar r (HyperAdd.hadd a x) (HyperAdd.hadd a y)) ∧
    (∀ {x y : M} (a : M), r x y → SetRelBarBar r (HyperAdd.hadd x a) (HyperAdd.hadd y a))
lemma isAddStronglyRegular_def {M : Type*} [HyperAdd M] (r : M → M → Prop) :
    IsAddStronglyRegular r = (Equivalence r ∧
      (∀ {x y : M} (a : M), r x y → SetRelBarBar r (HyperAdd.hadd a x) (HyperAdd.hadd a y)) ∧
      (∀ {x y : M} (a : M), r x y → SetRelBarBar r (HyperAdd.hadd x a) (HyperAdd.hadd y a))) := rfl
@[grind =] lemma isAddStronglyRegular_iff {M : Type*} [HyperAdd M] {r : M → M → Prop} :
    IsAddStronglyRegular r ↔ Equivalence r ∧
      (∀ {x y : M} (a : M), r x y → SetRelBarBar r (HyperAdd.hadd a x) (HyperAdd.hadd a y)) ∧
      (∀ {x y : M} (a : M), r x y →
        SetRelBarBar r (HyperAdd.hadd x a) (HyperAdd.hadd y a)) := Iff.rfl
/-- Strong regularity of a relation `r` on a hypervector space `M` over `F`. -/
@[expose] def IsStronglyRegular (F : Type*) {M : Type*} [HyperAdd M] [HyperSMul F M]
    (r : M → M → Prop) : Prop :=
  IsAddStronglyRegular r ∧
    ∀ {x y : M} (c : F), r x y → SetRelBarBar r (HyperSMul.hsmul c x) (HyperSMul.hsmul c y)
@[grind =] lemma isStronglyRegular_iff (F : Type*) {M : Type*} [HyperAdd M] [HyperSMul F M]
    {r : M → M → Prop} : IsStronglyRegular F r ↔ IsAddStronglyRegular r ∧
      ∀ {x y : M} (c : F), r x y → SetRelBarBar r (HyperSMul.hsmul c x) (HyperSMul.hsmul c y) :=
  Iff.rfl
section QuotientAbelianGroup
variable (F : Type*) {M : Type*} [Zero F] [One F] [GeneralHyperfield F] [Zero M]
  [HyperVectorSpace F M]
/-- Automatic abelianness of hypervector space quotients: `Quotient sM` forms an `AddCommGroup`. -/
@[instance_reducible] noncomputable def quotientAddCommGroup (sM : Setoid M)
    (hs : IsAddStronglyRegular sM.r) : AddCommGroup (Quotient sM) :=
  let _ : Nonempty M := ⟨0⟩
  let g := GeneralHyperring.martyAddGroup sM hs.2.2 hs.2.1; let _ : AddGroup (Quotient sM) := g
  let hmk : ∀ {x y z : M}, z ∈ HyperAdd.hadd x y →
      Quotient.mk sM z = Quotient.mk sM x + Quotient.mk sM y := fun hz ↦ by
    exact GeneralHyperring.martyAddGroup_mk_add sM hs.2.2 hs.2.1 hz
  { g with
    add_comm := Quotient.ind₂ fun x y ↦ by
      obtain ⟨z, hz⟩ := AddMartyHypergroup.hadd_nonempty x y
      obtain ⟨lam, hlam⟩ := AddMartyHypergroup.hadd_nonempty (1 : F) 1
      obtain ⟨w, hw⟩ := HyperModule.hsmul_nonempty lam z
      have hdup : ∀ a u : M, u ∈ HyperSMul.hsmul lam a → u ∈ HyperAdd.hadd a a := fun a u hu ↦ by
        have h1 := mem_hsmulLeft_iff.mpr ⟨lam, hlam, hu⟩
        rwa [HyperModule.hadd_hsmul, HyperVectorSpace.one_hsmul,
          haddSet_singleton_singleton] at h1
      obtain ⟨u, hu, v, hv, hwuv⟩ := mem_haddSet_iff.mp
        (HyperModule.hsmul_hadd lam x y ▸ mem_hsmulRight_iff.mpr ⟨z, hz, hw⟩)
      apply GeneralHyperring.add_comm_of_double_eq
      rw [← hmk hz, ← hmk (hdup z w hw), hmk hwuv, ← hmk (hdup x u hu), ← hmk (hdup y v hv)] }
theorem quotientAddCommGroup_mk_zero (sM : Setoid M) (hs : IsAddStronglyRegular sM.r) :
    let _ := quotientAddCommGroup F sM hs; Quotient.mk sM (0 : M) = 0 := by
  have h : (0 : M) ∈ HyperAdd.hadd (0 : M) 0 := by
    rw [HyperVectorSpace.zero_hadd (F := F)]; exact Set.mem_singleton 0
  let _ := quotientAddCommGroup F sM hs
  have hadd := GeneralHyperring.martyAddGroup_mk_add sM hs.2.2 hs.2.1 h
  exact (add_left_cancel (by rw [← hadd, add_zero])).symm
theorem quotientAddCommGroup_mk_add (sM : Setoid M) (hs : IsAddStronglyRegular sM.r)
    {x y z : M} (hz : z ∈ HyperAdd.hadd x y) :
    let _ := quotientAddCommGroup F sM hs; Quotient.mk sM z = Quotient.mk sM x + Quotient.mk sM y :=
  GeneralHyperring.martyAddGroup_mk_add sM hs.2.2 hs.2.1 hz
end QuotientAbelianGroup
end HyperVectorSpace
namespace LieHyperalgebra
section StrongRegularityPredicates
variable (F : Type*) {L : Type*} [HyperAdd L] [HyperSMul F L] [HyperBracket L]
/-- Left strong regularity of a binary relation `r` on `L` with respect to `+`, `•`, and `[-,-]`. -/
@[expose] def IsStronglyRegularLeft (r : L → L → Prop) : Prop :=
  ∀ {x y : L}, r x y →
    (∀ a : L, SetRelBarBar r (HyperAdd.hadd a x) (HyperAdd.hadd a y)) ∧
    (∀ c : F, SetRelBarBar r (HyperSMul.hsmul c x) (HyperSMul.hsmul c y)) ∧
    (∀ a : L, SetRelBarBar r (HyperBracket.hbracket a x) (HyperBracket.hbracket a y))
/-- Right strong regularity of a relation `r` on `L` with respect to `+`, `•`, and `[-,-]`. -/
@[expose] def IsStronglyRegularRight (r : L → L → Prop) : Prop :=
  ∀ {x y : L}, r x y →
    (∀ a : L, SetRelBarBar r (HyperAdd.hadd x a) (HyperAdd.hadd y a)) ∧
    (∀ c : F, SetRelBarBar r (HyperSMul.hsmul c x) (HyperSMul.hsmul c y)) ∧
    (∀ a : L, SetRelBarBar r (HyperBracket.hbracket x a) (HyperBracket.hbracket y a))
/-- Strong regularity of an equivalence relation `r` on a Lie hyperalgebra `L` over `F`. -/
@[expose] def IsStronglyRegular (r : L → L → Prop) : Prop :=
  Equivalence r ∧ IsStronglyRegularLeft F r ∧ IsStronglyRegularRight F r
lemma isStronglyRegular_def (r : L → L → Prop) : IsStronglyRegular F r =
    (Equivalence r ∧ IsStronglyRegularLeft F r ∧ IsStronglyRegularRight F r) := rfl
@[grind =] lemma isStronglyRegular_iff {r : L → L → Prop} : IsStronglyRegular F r ↔
    Equivalence r ∧ IsStronglyRegularLeft F r ∧ IsStronglyRegularRight F r := Iff.rfl
end StrongRegularityPredicates
lemma IsStronglyRegular.toAddStronglyRegular {F : Type*} {L : Type*} [HyperAdd L] [HyperSMul F L]
    [HyperBracket L] {r : L → L → Prop} (h : IsStronglyRegular F r) :
    HyperVectorSpace.IsAddStronglyRegular r :=
  ⟨h.1, fun a hxy ↦ (h.2.1 hxy).1 a, fun a hxy ↦ (h.2.2 hxy).1 a⟩
section CompatibilityPredicates
/-- Compatibility of a pair `(δ, ρ)` on `(F, L)` for scalar hypermultiplication. -/
@[expose]
def IsCompatible {F L : Type*} [HyperSMul F L] (δ : F → F → Prop) (r : L → L → Prop) : Prop :=
  ∀ {a b : F} (x : L), δ a b → SetRelBarBar r (HyperSMul.hsmul a x) (HyperSMul.hsmul b x)
lemma isCompatible_def {F L : Type*} [HyperSMul F L] (δ : F → F → Prop) (r : L → L → Prop) :
    IsCompatible δ r =
      (∀ {a b : F} (x : L), δ a b → SetRelBarBar r (HyperSMul.hsmul a x) (HyperSMul.hsmul b x)) :=
  rfl
@[grind =] lemma isCompatible_iff {F L : Type*} [HyperSMul F L]
    {δ : F → F → Prop} {r : L → L → Prop} : IsCompatible δ r ↔
      ∀ {a b : F} (x : L), δ a b → SetRelBarBar r (HyperSMul.hsmul a x) (HyperSMul.hsmul b x) :=
  Iff.rfl
/-- Strongly regular compatible pair `(δ, r)` on `(F, L)`. -/
@[expose]
def IsStronglyRegularPair {F L : Type*} [HyperAdd F] [HyperMul F] [HyperAdd L] [HyperSMul F L]
    [HyperBracket L] (δ : F → F → Prop) (r : L → L → Prop) : Prop :=
  GeneralHyperring.IsStronglyRegular δ ∧ IsStronglyRegular F r ∧ IsCompatible δ r
@[grind =] lemma isStronglyRegularPair_iff {F L : Type*} [HyperAdd F] [HyperMul F] [HyperAdd L]
    [HyperSMul F L] [HyperBracket L] {δ : F → F → Prop} {r : L → L → Prop} :
    IsStronglyRegularPair δ r ↔
      GeneralHyperring.IsStronglyRegular δ ∧ IsStronglyRegular F r ∧ IsCompatible δ r := Iff.rfl
/-- Strong regularity of `r` on `L` paired with compatibility against `relAlphaStar` on `F`. -/
@[expose] def IsStronglyRegularAlpha (F : Type*) {L : Type*} [HyperAdd F] [HyperMul F] [HyperAdd L]
    [HyperSMul F L] [HyperBracket L] (r : L → L → Prop) : Prop :=
  IsStronglyRegular F r ∧ IsCompatible (GeneralHyperring.relAlphaStar (R := F)) r
theorem IsStronglyRegularAlpha.toPair {F : Type*} {L : Type*} [GeneralHyperring F] [HyperAdd L]
    [HyperSMul F L] [HyperBracket L] {r : L → L → Prop} (h : IsStronglyRegularAlpha F r) :
    IsStronglyRegularPair (GeneralHyperring.relAlphaStar (R := F)) r :=
  ⟨GeneralHyperring.isStronglyRegular_relAlphaStar, h.1, h.2⟩
end CompatibilityPredicates
end LieHyperalgebra

/-! ### Section 7: `LieHyperQuotient`, Quotient Lie Algebras, and Converse Characterization -/
/-- Quotient type carrier `L / sL` of a Lie hyperalgebra `L` modulo a setoid `sL`. -/
@[expose] def LieHyperQuotient {L : Type*} (sL : Setoid L) : Type _ := Quotient sL
namespace LieHyperQuotient
section Basic
variable {L : Type*}
/-- Canonical quotient projection `L → LieHyperQuotient sL`. -/
@[expose] def mk (sL : Setoid L) (x : L) : LieHyperQuotient sL := Quotient.mk sL x
lemma mk_def (sL : Setoid L) (x : L) : mk sL x = Quotient.mk sL x := rfl
@[elab_as_elim] protected theorem ind {sL : Setoid L} {P : LieHyperQuotient sL → Prop}
    (h : ∀ x : L, P (mk sL x)) (q : LieHyperQuotient sL) : P q := Quotient.ind h q
@[elab_as_elim] protected theorem ind₂ {sL : Setoid L}
    {P : LieHyperQuotient sL → LieHyperQuotient sL → Prop}
    (h : ∀ x y : L, P (mk sL x) (mk sL y)) (q₁ q₂ : LieHyperQuotient sL) : P q₁ q₂ :=
  Quotient.ind₂ h q₁ q₂
@[elab_as_elim] protected theorem ind₃ {sL : Setoid L}
    {P : LieHyperQuotient sL → LieHyperQuotient sL → LieHyperQuotient sL → Prop}
    (h : ∀ x y z : L, P (mk sL x) (mk sL y) (mk sL z)) (q₁ q₂ q₃ : LieHyperQuotient sL) :
    P q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ h
theorem mk_surjective (sL : Setoid L) : Function.Surjective (mk sL) := Quotient.mk_surjective
theorem sound {sL : Setoid L} {x y : L} (h : sL.r x y) : mk sL x = mk sL y := Quotient.sound h
theorem exact {sL : Setoid L} {x y : L} (h : mk sL x = mk sL y) : sL.r x y := Quotient.exact h
@[grind =] theorem mk_eq_mk_iff {sL : Setoid L} {x y : L} : mk sL x = mk sL y ↔ sL.r x y :=
  Quotient.eq
end Basic
section LieRingConstruction
variable (F : Type*) {L : Type*} [Zero F] [One F] [GeneralHyperfield F] [Zero L]
  [LieHyperalgebra F L]
/-- Induced `AddCommGroup` structure on `LieHyperQuotient sL`. -/
@[instance_reducible] noncomputable def addCommGroup (sL : Setoid L)
    (hL : HyperVectorSpace.IsAddStronglyRegular sL.r) : AddCommGroup (LieHyperQuotient sL) :=
  HyperVectorSpace.quotientAddCommGroup F sL hL
private lemma lbracket_sound (sL : Setoid L) (hL : LieHyperalgebra.IsStronglyRegular F sL.r)
    {x₁ x₂ y₁ y₂ : L} (hx : sL.r x₁ x₂) (hy : sL.r y₁ y₂) :
    sL.r (LieHyperalgebra.hbracket_nonempty (F := F) x₁ y₁).some
      (LieHyperalgebra.hbracket_nonempty (F := F) x₂ y₂).some :=
  (((hL.2.2 hx).2.2 y₁).trans ((hL.2.1 hy).2.2 x₂)
    (LieHyperalgebra.hbracket_nonempty (F := F) x₂ y₁) (fun _ _ _ ↦ sL.trans))
    _ (LieHyperalgebra.hbracket_nonempty (F := F) x₁ y₁).some_mem
    _ (LieHyperalgebra.hbracket_nonempty (F := F) x₂ y₂).some_mem
private lemma lbracket_mk_of_mem (sL : Setoid L) (hL : LieHyperalgebra.IsStronglyRegular F sL.r)
    {x y z : L} (hz : z ∈ HyperBracket.hbracket x y) :
    mk sL z = Quotient.map₂' (fun a b ↦ (LieHyperalgebra.hbracket_nonempty (F := F) a b).some)
      (fun _ _ hx _ _ hy ↦ lbracket_sound F sL hL hx hy) (mk sL x) (mk sL y) :=
  Quotient.sound (((hL.2.1 (sL.refl y)).2.2 x) z hz _
    (LieHyperalgebra.hbracket_nonempty (F := F) x y).some_mem)
/-- Induced `LieRing` structure on `LieHyperQuotient sL` under strong regularity `hL`. -/
@[instance_reducible] noncomputable def lieRing (sL : Setoid L)
    (hL : LieHyperalgebra.IsStronglyRegular F sL.r) : LieRing (LieHyperQuotient sL) :=
  let ag := addCommGroup F sL hL.toAddStronglyRegular
  let _ : AddCommGroup (LieHyperQuotient sL) := ag
  let qbr : LieHyperQuotient sL → LieHyperQuotient sL → LieHyperQuotient sL :=
    Quotient.map₂' (fun a b ↦ (LieHyperalgebra.hbracket_nonempty (F := F) a b).some)
      fun _ _ hx _ _ hy ↦ by exact lbracket_sound F sL hL hx hy
  let h0 : mk sL (0 : L) = 0 := HyperVectorSpace.quotientAddCommGroup_mk_zero F sL _
  let hadd_mk : ∀ {x y z : L}, z ∈ HyperAdd.hadd x y → mk sL z = mk sL x + mk sL y :=
    fun hz ↦ HyperVectorSpace.quotientAddCommGroup_mk_add F sL hL.toAddStronglyRegular hz
  let hbr_mk : ∀ {x y z : L}, z ∈ HyperBracket.hbracket x y → mk sL z = qbr (mk sL x) (mk sL y) :=
    fun hz ↦ by exact lbracket_mk_of_mem F sL hL hz
  let hadd_lie : ∀ a b c : LieHyperQuotient sL, qbr (a + b) c = qbr a c + qbr b c :=
    fun a b c ↦ LieHyperQuotient.ind₃ (fun x₁ x₂ y ↦ by
      obtain ⟨u, hu⟩ := AddMartyHypergroup.hadd_nonempty x₁ x₂
      obtain ⟨w, hw⟩ := LieHyperalgebra.hbracket_nonempty (F := F) u y
      obtain ⟨p, hp, q, hq, hwpq⟩ := mem_haddSet_iff.mp
        (LieHyperalgebra.hbracket_hadd_left F x₁ x₂ y ▸ mem_hbracketLeft_iff.mpr ⟨u, hu, hw⟩)
      rw [← hadd_mk hu, ← hbr_mk hw, hadd_mk hwpq, hbr_mk hp, hbr_mk hq]) a b c
  let hlie_add : ∀ a b c : LieHyperQuotient sL, qbr a (b + c) = qbr a b + qbr a c :=
    fun a b c ↦ LieHyperQuotient.ind₃ (fun x y₁ y₂ ↦ by
      obtain ⟨u, hu⟩ := AddMartyHypergroup.hadd_nonempty y₁ y₂
      obtain ⟨w, hw⟩ := LieHyperalgebra.hbracket_nonempty (F := F) x u
      obtain ⟨p, hp, q, hq, hwpq⟩ := mem_haddSet_iff.mp
        (LieHyperalgebra.hbracket_hadd_right F x y₁ y₂ ▸ mem_hbracketRight_iff.mpr ⟨u, hu, hw⟩)
      rw [← hadd_mk hu, ← hbr_mk hw, hadd_mk hwpq, hbr_mk hp, hbr_mk hq]) a b c
  let hlie_self : ∀ a : LieHyperQuotient sL, qbr a a = 0 := fun q ↦
    LieHyperQuotient.ind (fun x ↦ by
      rw [← h0]; exact (hbr_mk (LieHyperalgebra.zero_mem_hbracket_self (F := F) x)).symm) q
  let hskew : ∀ a b : LieHyperQuotient sL, qbr b a = -qbr a b := fun a b ↦ by
    have h1 : qbr (a + b) (a + b) = 0 := hlie_self _
    rw [hadd_lie, hlie_add, hlie_add, hlie_self, hlie_self, zero_add, add_zero] at h1
    exact eq_neg_of_add_eq_zero_right h1
  let hneg_lie : ∀ a b : LieHyperQuotient sL, qbr (-a) b = -qbr a b := fun a b ↦ by
    have hz : qbr 0 b = 0 := LieHyperQuotient.ind (fun v ↦ by
      rw [← h0]; exact (hbr_mk (by rw [LieHyperalgebra.hbracket_zero_left F]; rfl)).symm) b
    have h1 : qbr (a + -a) b = 0 := by rwa [add_neg_cancel]
    rw [hadd_lie] at h1; exact eq_neg_of_add_eq_zero_right h1
  let hlie_neg : ∀ a b : LieHyperQuotient sL, qbr a (-b) = -qbr a b := fun a b ↦ by
    rw [hskew, hneg_lie, hskew, neg_neg]
  { ag with
    bracket := qbr, add_lie := hadd_lie, lie_add := hlie_add, lie_self := hlie_self
    leibniz_lie := LieHyperQuotient.ind₃ fun x y z ↦ by
      obtain ⟨u, hu, c, hc, h0uc⟩ :=
        mem_haddSet_iff.mp (LieHyperalgebra.zero_mem_jacobi (F := F) x y z)
      obtain ⟨a, ha, b, hb, huab⟩ := mem_haddSet_iff.mp hu
      obtain ⟨yz, hyz, xayz⟩ := mem_hbracketRight_iff.mp ha
      obtain ⟨zx, hzx, ybzx⟩ := mem_hbracketRight_iff.mp hb
      obtain ⟨xy, hxy, zcxy⟩ := mem_hbracketRight_iff.mp hc
      have hjac : (qbr (mk sL x) (qbr (mk sL y) (mk sL z)) +
          qbr (mk sL y) (qbr (mk sL z) (mk sL x))) +
          qbr (mk sL z) (qbr (mk sL x) (mk sL y)) = 0 := by
        rw [← (show mk sL a = qbr (mk sL x) (qbr (mk sL y) (mk sL z)) from by
              rw [← hbr_mk hyz, ← hbr_mk xayz]),
          ← (show mk sL b = qbr (mk sL y) (qbr (mk sL z) (mk sL x)) from by
              rw [← hbr_mk hzx, ← hbr_mk ybzx]),
          ← (show mk sL c = qbr (mk sL z) (qbr (mk sL x) (mk sL y)) from by
              rw [← hbr_mk hxy, ← hbr_mk zcxy]),
          ← hadd_mk huab, ← hadd_mk h0uc, h0]
      rw [hskew (mk sL x) (mk sL z), hlie_neg, hskew (qbr (mk sL x) (mk sL y)) (mk sL z)] at hjac
      rw [← sub_eq_zero]
      calc qbr (mk sL x) (qbr (mk sL y) (mk sL z)) -
            (qbr (qbr (mk sL x) (mk sL y)) (mk sL z) + qbr (mk sL y) (qbr (mk sL x) (mk sL z)))
          = qbr (mk sL x) (qbr (mk sL y) (mk sL z)) + -qbr (mk sL y) (qbr (mk sL x) (mk sL z)) +
              -qbr (qbr (mk sL x) (mk sL y)) (mk sL z) := by abel
        _ = 0 := hjac }
theorem mk_zero (sL : Setoid L) (hL : LieHyperalgebra.IsStronglyRegular F sL.r) :
    let _ := lieRing F sL hL; mk sL (0 : L) = 0 :=
  HyperVectorSpace.quotientAddCommGroup_mk_zero F sL hL.toAddStronglyRegular
theorem mk_eq_add_of_mem_hadd (sL : Setoid L) (hL : LieHyperalgebra.IsStronglyRegular F sL.r)
    {x y z : L} (hz : z ∈ HyperAdd.hadd x y) :
    let _ := lieRing F sL hL; mk sL z = mk sL x + mk sL y :=
  HyperVectorSpace.quotientAddCommGroup_mk_add F sL hL.toAddStronglyRegular hz
theorem mk_eq_lie_of_mem_hbracket (sL : Setoid L) (hL : LieHyperalgebra.IsStronglyRegular F sL.r)
    {x y z : L} (hz : z ∈ HyperBracket.hbracket x y) :
    let _ := lieRing F sL hL; mk sL z = ⁅mk sL x, mk sL y⁆ := by
  exact lbracket_mk_of_mem F sL hL hz
end LieRingConstruction
section ModuleAndLieAlgebra
variable {F L : Type*} [Zero F] [One F] [GeneralHyperfield F] [Zero L] [LieHyperalgebra F L]
private lemma lsmulOf_mk_of_mem {R : Type*} (πF : F → R) (hsurj : Function.Surjective πF)
    (sL : Setoid L) (hL : LieHyperalgebra.IsStronglyRegular F sL.r)
    (hComp : ∀ {a b : F} (x : L), πF a = πF b →
      SetRelBarBar sL.r (HyperSMul.hsmul a x) (HyperSMul.hsmul b x))
    {c : F} {x z : L} (hz : z ∈ HyperSMul.hsmul c x) :
    mk sL z = mk sL (HyperModule.hsmul_nonempty (hsurj (πF c)).choose
      (Quotient.out (mk sL x))).some := by
  let c' := (hsurj (πF c)).choose; let x' := Quotient.out (mk sL x)
  exact Quotient.sound (((hComp x (hsurj (πF c)).choose_spec.symm).trans
    ((hL.2.1 (Quotient.exact (Quotient.out_eq (mk sL x)).symm)).2.1 c')
    (HyperModule.hsmul_nonempty c' x) (fun _ _ _ ↦ sL.trans)) _ hz _
    (HyperModule.hsmul_nonempty c' x').some_mem)
/-- General `LieAlgebra R (LieHyperQuotient sL)` induced along `πF : F → R`. -/
@[instance_reducible] noncomputable def lieAlgebraOf {R : Type*} [CommRing R]
    (πF : F → R) (hsurj : Function.Surjective πF)
    (hF_add : ∀ {a b c : F}, c ∈ HyperAdd.hadd a b → πF c = πF a + πF b)
    (hF_mul : ∀ {a b c : F}, c ∈ HyperMul.hmul a b → πF c = πF a * πF b)
    (sL : Setoid L) (hL : LieHyperalgebra.IsStronglyRegular F sL.r)
    (hComp : ∀ {a b : F} (x : L), πF a = πF b →
      SetRelBarBar sL.r (HyperSMul.hsmul a x) (HyperSMul.hsmul b x)) :
    @LieAlgebra R (LieHyperQuotient sL) _ (lieRing F sL hL) :=
  let lr := lieRing F sL hL; let _ : LieRing (LieHyperQuotient sL) := lr
  let smul : R → LieHyperQuotient sL → LieHyperQuotient sL := fun r q ↦
    mk sL (HyperModule.hsmul_nonempty (hsurj r).choose (Quotient.out q)).some
  let _ : SMul R (LieHyperQuotient sL) := ⟨smul⟩
  let hadd_mk : ∀ {x y z : L}, z ∈ HyperAdd.hadd x y → mk sL z = mk sL x + mk sL y :=
    fun hz ↦ mk_eq_add_of_mem_hadd F sL hL hz
  let hsmul_mk : ∀ {c : F} {x z : L}, z ∈ HyperSMul.hsmul c x → mk sL z = smul (πF c) (mk sL x) :=
    fun hz ↦ by exact lsmulOf_mk_of_mem πF hsurj sL hL hComp hz
  let h1F : πF 1 = 1 := by
    obtain ⟨a, ha⟩ := hsurj 1; have h := hF_mul (by simp : a ∈ HyperMul.hmul (1 : F) a)
    rw [ha, mul_one] at h; exact h.symm
  let hsmul_add : ∀ (r : R) (p q : LieHyperQuotient sL), smul r (p + q) = smul r p + smul r q :=
    fun r p q ↦ by
      obtain ⟨c, rfl⟩ := hsurj r; refine LieHyperQuotient.ind₂ (fun x y ↦ ?_) p q
      obtain ⟨u, hu⟩ := AddMartyHypergroup.hadd_nonempty x y
      obtain ⟨w, hw⟩ := HyperModule.hsmul_nonempty c u
      obtain ⟨p', hp', q', hq', hwpq⟩ := mem_haddSet_iff.mp
        (HyperModule.hsmul_hadd c x y ▸ mem_hsmulRight_iff.mpr ⟨u, hu, hw⟩)
      rw [← hadd_mk hu, ← hsmul_mk hw, hadd_mk hwpq, hsmul_mk hp', hsmul_mk hq']
  let hadd_smul : ∀ (r₁ r₂ : R) (p : LieHyperQuotient sL),
      smul (r₁ + r₂) p = smul r₁ p + smul r₂ p := fun r₁ r₂ p ↦ by
    obtain ⟨a, rfl⟩ := hsurj r₁; obtain ⟨b, rfl⟩ := hsurj r₂
    refine LieHyperQuotient.ind (fun x ↦ ?_) p
    obtain ⟨u, hu⟩ := AddMartyHypergroup.hadd_nonempty a b
    obtain ⟨w, hw⟩ := HyperModule.hsmul_nonempty u x
    obtain ⟨p', hp', q', hq', hwpq⟩ := mem_haddSet_iff.mp
      (HyperModule.hadd_hsmul a b x ▸ mem_hsmulLeft_iff.mpr ⟨u, hu, hw⟩)
    rw [← hF_add hu, ← hsmul_mk hw, hadd_mk hwpq, hsmul_mk hp', hsmul_mk hq']
  { one_smul := LieHyperQuotient.ind fun x ↦ by
      change smul 1 (mk sL x) = mk sL x; rw [← h1F]
      exact (hsmul_mk (by simp : x ∈ HyperSMul.hsmul (1 : F) x)).symm
    mul_smul := fun r₁ r₂ p ↦ by
      change smul (r₁ * r₂) p = smul r₁ (smul r₂ p)
      obtain ⟨a, rfl⟩ := hsurj r₁; obtain ⟨b, rfl⟩ := hsurj r₂
      refine LieHyperQuotient.ind (fun x ↦ ?_) p
      obtain ⟨u, hu⟩ := GeneralHyperring.hmul_nonempty a b
      obtain ⟨w, hw⟩ := HyperModule.hsmul_nonempty u x
      obtain ⟨v, hv, hwv⟩ := mem_hsmulRight_iff.mp
        (HyperModule.hmul_hsmul a b x ▸ mem_hsmulLeft_iff.mpr ⟨u, hu, hw⟩)
      rw [← hF_mul hu, ← hsmul_mk hw, hsmul_mk hwv, hsmul_mk hv]
    smul_zero := fun r ↦ by
      change smul r 0 = 0; have hz := hsmul_add r 0 0; rw [add_zero] at hz
      simpa only [add_assoc, add_neg_cancel, add_zero] using congrArg (· + -(smul r 0)) hz.symm
    smul_add := hsmul_add, add_smul := hadd_smul
    zero_smul := fun p ↦ by
      change smul 0 p = 0; have hz := hadd_smul 0 0 p; rw [zero_add] at hz
      simpa only [add_assoc, add_neg_cancel, add_zero] using congrArg (· + -(smul 0 p)) hz.symm
    lie_smul := fun t p q ↦ by
      change ⁅p, smul t q⁆ = smul t ⁅p, q⁆
      obtain ⟨c, rfl⟩ := hsurj t; refine LieHyperQuotient.ind₂ (fun x y ↦ ?_) p q
      obtain ⟨u, hu⟩ := HyperModule.hsmul_nonempty c y
      obtain ⟨w, hw⟩ := LieHyperalgebra.hbracket_nonempty (F := F) x u
      obtain ⟨v, hv, hwv⟩ := mem_hsmulRight_iff.mp
        (LieHyperalgebra.hbracket_hsmul_right c x y ▸ mem_hbracketRight_iff.mpr ⟨u, hu, hw⟩)
      rw [← hsmul_mk hu, ← mk_eq_lie_of_mem_hbracket F sL hL hw, hsmul_mk hwv,
        mk_eq_lie_of_mem_hbracket F sL hL hv] }
/-- Induced `LieAlgebra (Quotient sF) (LieHyperQuotient sL)` for compatible pairs `(sF, sL)`. -/
@[instance_reducible] noncomputable def lieAlgebra (sF : Setoid F) (sL : Setoid L)
    [CommRing (Quotient sF)]
    (hF_add : ∀ {a b c : F}, c ∈ HyperAdd.hadd a b →
      Quotient.mk sF c = Quotient.mk sF a + Quotient.mk sF b)
    (hF_mul : ∀ {a b c : F}, c ∈ HyperMul.hmul a b →
      Quotient.mk sF c = Quotient.mk sF a * Quotient.mk sF b)
    (hL : LieHyperalgebra.IsStronglyRegular F sL.r)
    (hComp : LieHyperalgebra.IsCompatible sF.r sL.r) :
    @LieAlgebra (Quotient sF) (LieHyperQuotient sL) _ (lieRing F sL hL) :=
  lieAlgebraOf (Quotient.mk sF) Quotient.mk_surjective hF_add hF_mul sL hL
    fun x h ↦ hComp x (Quotient.exact h)
/-- Induced `Module (Quotient sF) (LieHyperQuotient sL)` for compatible pairs `(sF, sL)`. -/
@[instance_reducible] noncomputable def module (sF : Setoid F) (sL : Setoid L)
    [CommRing (Quotient sF)]
    (hF_add : ∀ {a b c : F}, c ∈ HyperAdd.hadd a b →
      Quotient.mk sF c = Quotient.mk sF a + Quotient.mk sF b)
    (hF_mul : ∀ {a b c : F}, c ∈ HyperMul.hmul a b →
      Quotient.mk sF c = Quotient.mk sF a * Quotient.mk sF b)
    (hL : LieHyperalgebra.IsStronglyRegular F sL.r)
    (hComp : LieHyperalgebra.IsCompatible sF.r sL.r) :
    @Module (Quotient sF) (LieHyperQuotient sL) _ (lieRing F sL hL).toAddCommMonoid :=
  (lieAlgebra sF sL hF_add hF_mul hL hComp).toModule
/-- Specialized `LieAlgebra (AlphaQuotient F) (LieHyperQuotient sL)`. -/
@[instance_reducible] noncomputable def alphaLieAlgebra (sL : Setoid L)
    (hL : LieHyperalgebra.IsStronglyRegularAlpha F sL.r) :
    @LieAlgebra (AlphaQuotient F) (LieHyperQuotient sL) _ (lieRing F sL hL.1) :=
  lieAlgebraOf AlphaQuotient.mk AlphaQuotient.mk_surjective
    AlphaQuotient.mk_eq_add_of_mem_hadd AlphaQuotient.mk_eq_mul_of_mem_hmul sL hL.1
    fun x h ↦ hL.2 x (AlphaQuotient.exact h)
/-- Specialized `Module (AlphaQuotient F) (LieHyperQuotient sL)`. -/
@[instance_reducible] noncomputable def alphaModule (sL : Setoid L)
    (hL : LieHyperalgebra.IsStronglyRegularAlpha F sL.r) :
    @Module (AlphaQuotient F) (LieHyperQuotient sL) _ (lieRing F sL hL.1).toAddCommMonoid :=
  (alphaLieAlgebra sL hL).toModule
theorem alpha_mk_eq_smul_of_mem_hsmul (sL : Setoid L)
    (hL : LieHyperalgebra.IsStronglyRegularAlpha F sL.r)
    {c : F} {x z : L} (hz : z ∈ HyperSMul.hsmul c x) :
    let _ := lieRing F sL hL.1; let _ := alphaLieAlgebra sL hL
    mk sL z = AlphaQuotient.mk c • mk sL x := by
  exact lsmulOf_mk_of_mem AlphaQuotient.mk AlphaQuotient.mk_surjective sL hL.1
    (fun y h ↦ hL.2 y (AlphaQuotient.exact h)) hz
end ModuleAndLieAlgebra
end LieHyperQuotient
namespace LieHyperalgebra
/-- Converse characterization (`\label{thm:lha-strongly-regular-quotient}`): if `Quotient sL`
carries a `LieRing` and `LieAlgebra (Quotient sF) (Quotient sL)` compatible with `hadd`,
`hsmul`, and `hbracket`, then `sL.r` is strongly regular and `(sF.r, sL.r)` is compatible. -/
theorem isStronglyRegular_of_quotient_lieAlgebra {F L : Type*} [Zero F] [One F]
    [GeneralHyperfield F]
    [Zero L] [LieHyperalgebra F L] (sF : Setoid F) (sL : Setoid L)
    [CommRing (Quotient sF)] [LieRing (Quotient sL)] [LieAlgebra (Quotient sF) (Quotient sL)]
    (hadd : ∀ {x y z : L}, z ∈ HyperAdd.hadd x y →
      Quotient.mk sL z = Quotient.mk sL x + Quotient.mk sL y)
    (hsmul : ∀ {c : F} {x z : L}, z ∈ HyperSMul.hsmul c x →
      Quotient.mk sL z = Quotient.mk sF c • Quotient.mk sL x)
    (hbracket : ∀ {x y z : L}, z ∈ HyperBracket.hbracket x y →
      Quotient.mk sL z = ⁅Quotient.mk sL x, Quotient.mk sL y⁆) :
    IsStronglyRegular F sL.r ∧ IsCompatible sF.r sL.r := by
  refine ⟨⟨sL.iseqv, ?_, ?_⟩, ?_⟩ <;>
    first
    | (intro x y hxy; have hmk : Quotient.mk sL x = Quotient.mk sL y := Quotient.sound hxy
       exact ⟨fun a u hu v hv ↦ Quotient.exact (by rw [hadd hu, hadd hv, hmk]),
         fun c u hu v hv ↦ Quotient.exact (by rw [hsmul hu, hsmul hv, hmk]),
         fun a u hu v hv ↦ Quotient.exact (by rw [hbracket hu, hbracket hv, hmk])⟩)
    | (intro a b x hab u hu v hv
       exact Quotient.exact (by rw [hsmul hu, hsmul hv, Quotient.sound hab]))
end LieHyperalgebra
namespace DiscreteHyper
open _root_.DiscreteHyper
/-- Non-degenerate witness: on any discrete Lie hyperalgebra `DiscreteHyper 𝔤` over
`DiscreteHyper K`, equality `Eq` satisfies `LieHyperalgebra.IsStronglyRegularAlpha`. -/
theorem isStronglyRegularAlpha_eq (K 𝔤 : Type*) [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤] :
    LieHyperalgebra.IsStronglyRegularAlpha (DiscreteHyper K) (L := DiscreteHyper 𝔤) Eq := by
  refine ⟨⟨⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩, ?_, ?_⟩, ?_⟩ <;>
    first
    | (intro x y hxy; subst hxy
       exact ⟨fun a u hu v hv ↦ by
           simp only [hadd_def, Set.mem_singleton_iff] at hu hv; rw [hu, hv],
         fun c u hu v hv ↦ by
           simp only [hsmul_def, Set.mem_singleton_iff] at hu hv; rw [hu, hv],
         fun a u hu v hv ↦ by
           simp only [hbracket_def, Set.mem_singleton_iff] at hu hv; rw [hu, hv]⟩)
    | (intro a b x hab u hu v hv
       have hab' : a = b := (relAlphaStar_eq (R := K)) ▸ hab; subst hab'
       simp only [hsmul_def, Set.mem_singleton_iff] at hu hv; rw [hu, hv])
end DiscreteHyper

end PaperLib

end
