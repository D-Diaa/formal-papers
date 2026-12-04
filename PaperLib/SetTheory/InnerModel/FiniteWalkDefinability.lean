module

public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.Basic
public import PaperLib.SetTheory.FineStructureDeterminacy.RelDefinableCode

/-!
# Finite-Walk Iteration and Arithmetic Definability over ZF Models

Order and lattice identities for finite von Neumann ordinals `ZFSet.zfNat`, a compositional API
for first-order definable terms (`ZFClass.IsDefTerm`) and bounded-quantifier combinators over any
class `M : ZFClass.{u}`, and a general finite-walk iteration schema (`isClassDefinable_natIterate`)
yielding first-order class-definability of multiplication by $2$, multiplication by $4$, and
Szudzik pairing `Nat.pair` over every transitive $\mathrm{ZF}$-model `M`, proved under standard Lean
axioms (following T. Jech, *Set Theory*, 3rd Millennium ed., Springer, 2003, Chapters 13 and 25).

## Main declarations
* `ZFSet.zfNat_subset_zfNat_iff`, `ZFSet.zfNat_union`, `ZFSet.zfNat_inter`.
* `ZFClass.IsDefTerm`, `ZFClass.isDefTerm_def`, `ZFClass.isDefTerm_iff`,
  `ZFClass.isDefTerm_var`, `ZFClass.isDefTerm_const`, `ZFClass.isDefTerm_empty`,
  `ZFClass.isDefTerm_zfNat`, `ZFClass.IsDefTerm.wk`, `ZFClass.isDefTerm_binop`,
  `ZFClass.IsDefTerm.pair`, `ZFClass.IsDefTerm.insertTerm`, `ZFClass.IsDefTerm.succ`,
  `ZFClass.IsDefTerm.quad`, `ZFClass.isClassDefinable_isUnion`, `ZFClass.IsDefTerm.union`.
* `ZFClass.IsClassDefinable.substHead`, `ZFClass.IsClassDefinable.comp₂`,
  `ZFClass.IsClassDefinable.comp₃`, `ZFClass.IsClassDefinable.comp₄`,
  `ZFClass.IsDefTerm.eq`, `ZFClass.IsDefTerm.mem`, `ZFClass.IsDefTerm.sub`,
  `ZFClass.IsClassDefinable.ex_mem`, `ZFClass.IsClassDefinable.all_mem`,
  `ZFClass.IsClassDefinable.ex_omega`, `ZFClass.IsClassDefinable.ex_zfNat`.
* `ZFClass.isClassDefinable_natIterate`, `ZFClass.isClassDefinable_two_mul`,
  `ZFClass.isClassDefinable_four_mul`, `ZFClass.isClassDefinable_natPair`.

## Formalization notes
None.
-/

public section

universe u

/-! ### 1. Order and Lattice Laws on `ZFSet.zfNat` -/

namespace ZFSet

/-- Inclusion between finite von Neumann ordinals coincides with `≤` on `ℕ`. -/
@[simp, grind =] theorem zfNat_subset_zfNat_iff {a b : ℕ} :
    zfNat.{u} a ⊆ zfNat.{u} b ↔ a ≤ b := by
  constructor
  · intro hab; by_contra hlt; rw [not_le] at hlt
    exact mem_irrefl _ (hab (zfNat_mem_zfNat_iff.mpr hlt))
  · intro hab z hz
    obtain ⟨i, hi, rfl⟩ := mem_zfNat_iff.mp hz
    exact zfNat_mem_zfNat_iff.mpr (lt_of_lt_of_le hi hab)

/-- Binary union of finite von Neumann ordinals is the finite ordinal of `max a b`. -/
@[simp, grind =] theorem zfNat_union (a b : ℕ) :
    zfNat.{u} a ∪ zfNat.{u} b = zfNat.{u} (max a b) := by
  ext z; simp only [mem_union, mem_zfNat_iff, lt_max_iff]; constructor
  · rintro (⟨i, hi, hz⟩ | ⟨i, hi, hz⟩)
    · exact ⟨i, Or.inl hi, hz⟩
    · exact ⟨i, Or.inr hi, hz⟩
  · rintro ⟨i, hi | hi, hz⟩
    · exact Or.inl ⟨i, hi, hz⟩
    · exact Or.inr ⟨i, hi, hz⟩

/-- Binary intersection of finite von Neumann ordinals is the finite ordinal of `min a b`. -/
@[simp, grind =] theorem zfNat_inter (a b : ℕ) :
    zfNat.{u} a ∩ zfNat.{u} b = zfNat.{u} (min a b) := by
  ext z; simp only [mem_inter, mem_zfNat_iff, lt_min_iff]; constructor
  · rintro ⟨⟨i, hia, rfl⟩, ⟨j, hjb, hij⟩⟩
    exact ⟨i, ⟨hia, zfNat_injective hij ▸ hjb⟩, rfl⟩
  · rintro ⟨i, ⟨hia, hib⟩, hz⟩
    exact ⟨⟨i, hia, hz⟩, ⟨i, hib, hz⟩⟩

end ZFSet

/-! ### 2. Definable Terms and Bounded-Quantifier Combinators -/

namespace ZFClass

private lemma vecCons_comp_succ {α : Type*} {n : ℕ} (a : α) (xs : Fin n → α) :
    Matrix.vecCons a xs ∘ Fin.succ = xs :=
  funext fun i ↦ Matrix.cons_val_succ a xs i

/-- An `n`-ary function `t : (Fin n → M) → ZFSet.{u}` is a definable term over `M` if it lands in
`M` and its graph `(ys 0).1 = t (ys ∘ Fin.succ)` is first-order class-definable over `M`. -/
structure IsDefTerm (M : ZFClass.{u}) (n : ℕ) (t : (Fin n → M) → ZFSet.{u}) : Prop where
  /-- Every value of the term lies in `M`. -/
  mem_model : ∀ xs, t xs ∈ M
  /-- The graph `(ys 0).1 = t (ys ∘ Fin.succ)` is class-definable over `M`. -/
  definable : M.IsClassDefinable (n + 1) (fun ys ↦ (ys 0).1 = t (ys ∘ Fin.succ))

/-- Characterization of `ZFClass.IsDefTerm`. -/
@[simp, grind =] theorem isDefTerm_iff {M : ZFClass.{u}} {n : ℕ}
    {t : (Fin n → M) → ZFSet.{u}} :
    IsDefTerm M n t ↔
      (∀ xs, t xs ∈ M) ∧ M.IsClassDefinable (n + 1) (fun ys ↦ (ys 0).1 = t (ys ∘ Fin.succ)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Definitional unfolding of `ZFClass.IsDefTerm`. -/
theorem isDefTerm_def (M : ZFClass.{u}) (n : ℕ) (t : (Fin n → M) → ZFSet.{u}) :
    IsDefTerm M n t =
      ((∀ xs, t xs ∈ M) ∧ M.IsClassDefinable (n + 1) (fun ys ↦ (ys 0).1 = t (ys ∘ Fin.succ))) :=
  propext isDefTerm_iff

/-- Coordinate projection `xs ↦ (xs i).1` is a definable term over any class `M`. -/
theorem isDefTerm_var {M : ZFClass.{u}} {n : ℕ} (i : Fin n) :
    IsDefTerm M n (fun xs ↦ (xs i).1) :=
  ⟨fun xs ↦ (xs i).2, IsClassDefinable.congr (fun ys ↦ by simp [Subtype.ext_iff])
    (IsClassDefinable.of_eq 0 i.succ)⟩

/-- Any constant `c : M` gives a definable term over `M`. -/
theorem isDefTerm_const {M : ZFClass.{u}} {n : ℕ} (c : M) :
    IsDefTerm M n (fun _ ↦ c.1) :=
  ⟨fun _ ↦ c.2, IsClassDefinable.congr (fun ys ↦ by simp [Subtype.ext_iff])
    (IsClassDefinable.of_const_eq 0 c)⟩

/-- The empty set `∅` is a definable constant term over any transitive $\mathrm{ZF}$-model. -/
theorem isDefTerm_empty {M : ZFClass.{u}} (hM : M.IsZFModel) (n : ℕ) :
    IsDefTerm M n (fun _ ↦ ∅) :=
  isDefTerm_const ⟨∅, hM.isRudimentaryClosed.empty_mem⟩

/-- Every finite von Neumann ordinal `ZFSet.zfNat k` is a definable constant term over any
transitive $\mathrm{ZF}$-model. -/
theorem isDefTerm_zfNat {M : ZFClass.{u}} (hM : M.IsZFModel) (n : ℕ) (k : ℕ) :
    IsDefTerm M n (fun _ ↦ ZFSet.zfNat.{u} k) :=
  isDefTerm_const
    ⟨ZFSet.zfNat k, hM.isRudimentaryClosed.mem_of_mem_omega (ZFSet.zfNat_mem_omega k)⟩

/-- Precomposition along `f : Fin n → Fin m` preserves definable terms. -/
theorem IsDefTerm.wk {M : ZFClass.{u}} {n m : ℕ} {t : (Fin n → M) → ZFSet.{u}}
    (ht : IsDefTerm M n t) (f : Fin n → Fin m) :
    IsDefTerm M m (fun xs ↦ t (xs ∘ f)) :=
  ⟨fun xs ↦ ht.mem_model (xs ∘ f), IsClassDefinable.congr (fun _ ↦ Iff.rfl)
    (ht.definable.relabel (Fin.cases 0 (fun i ↦ (f i).succ)))⟩

/-- Any binary operation `op` closed on `M` with definable graph preserves definable terms. -/
theorem isDefTerm_binop {M : ZFClass.{u}} {n : ℕ}
    {op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hop_mem : ∀ {x y : ZFSet.{u}}, x ∈ M → y ∈ M → op x y ∈ M)
    (hop_def : M.IsClassDefinable 3 (fun zs ↦ (zs 2).1 = op (zs 0).1 (zs 1).1))
    {t₁ t₂ : (Fin n → M) → ZFSet.{u}} (ht₁ : IsDefTerm M n t₁) (ht₂ : IsDefTerm M n t₂) :
    IsDefTerm M n (fun xs ↦ op (t₁ xs) (t₂ xs)) := by
  refine ⟨fun xs ↦ hop_mem (ht₁.mem_model xs) (ht₂.mem_model xs), IsClassDefinable.congr ?_
    (IsClassDefinable.ex (IsClassDefinable.ex
      (((ht₁.definable.relabel (Fin.cases 1 (fun i ↦ i.succ.succ.succ))).and
        (ht₂.definable.relabel (Fin.cases 0 (fun i ↦ i.succ.succ.succ)))).and
        (hop_def.relabel (![1, 0, 2] : Fin 3 → Fin (n + 3))))))⟩
  intro ys; constructor
  · intro h
    exact ⟨⟨t₁ (ys ∘ Fin.succ), ht₁.mem_model _⟩,
      ⟨t₂ (ys ∘ Fin.succ), ht₂.mem_model _⟩, ⟨rfl, rfl⟩, h⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, hab⟩
    have ha' : a.1 = t₁ (ys ∘ Fin.succ) := by simpa [Function.comp_def] using ha
    have hb' : b.1 = t₂ (ys ∘ Fin.succ) := by simpa [Function.comp_def] using hb
    have hab' : (ys 0).1 = op a.1 b.1 := by simpa using hab
    rw [hab', ha', hb']

/-- Binary union equality `(xs 2).1 = (xs 0).1 ∪ (xs 1).1` is class-definable over any
transitive class `M`. -/
theorem isClassDefinable_isUnion {M : ZFClass.{u}} (hM : M.IsTransitiveClass) :
    M.IsClassDefinable 3 (fun xs ↦ (xs 2).1 = (xs 0).1 ∪ (xs 1).1) := by
  refine IsClassDefinable.congr ?_
    (IsClassDefinable.all ((IsClassDefinable.of_mem 0 3).iff
      ((IsClassDefinable.of_mem 0 1).or (IsClassDefinable.of_mem 0 2))))
  intro xs; rw [ZFSet.ext_iff]; constructor
  · intro h a; simp [h]
  · intro h z; rw [ZFSet.mem_union]; constructor
    · intro hz; exact (h ⟨z, hM.mem_of_mem (xs 2).2 hz⟩).mp hz
    · rintro (hz0 | hz1)
      · exact (h ⟨z, hM.mem_of_mem (xs 0).2 hz0⟩).mpr (Or.inl hz0)
      · exact (h ⟨z, hM.mem_of_mem (xs 1).2 hz1⟩).mpr (Or.inr hz1)

/-- Kuratowski pairing preserves definable terms over any transitive $\mathrm{ZF}$-model. -/
theorem IsDefTerm.pair {M : ZFClass.{u}} {n : ℕ} {t₁ t₂ : (Fin n → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M n t₁) (hM : M.IsZFModel) (ht₂ : IsDefTerm M n t₂) :
    IsDefTerm M n (fun xs ↦ ZFSet.pair (t₁ xs) (t₂ xs)) :=
  isDefTerm_binop (fun hx hy ↦ hM.isRudimentaryClosed.pair_mem hx hy)
    (isClassDefinable_isPair hM.isTransitiveClass) ht₁ ht₂

/-- Set insertion preserves definable terms over any transitive $\mathrm{ZF}$-model. -/
theorem IsDefTerm.insertTerm {M : ZFClass.{u}} {n : ℕ} {t₁ t₂ : (Fin n → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M n t₁) (hM : M.IsZFModel) (ht₂ : IsDefTerm M n t₂) :
    IsDefTerm M n (fun xs ↦ insert (t₁ xs) (t₂ xs)) :=
  isDefTerm_binop (fun hx hy ↦ hM.isRudimentaryClosed.insert_mem hx hy)
    (isClassDefinable_isInsert hM.isTransitiveClass) ht₁ ht₂

/-- Ordinal successor `z ↦ insert z z` preserves definable terms over any transitive
$\mathrm{ZF}$-model. -/
theorem IsDefTerm.succ {M : ZFClass.{u}} {n : ℕ} {t : (Fin n → M) → ZFSet.{u}}
    (ht : IsDefTerm M n t) (hM : M.IsZFModel) :
    IsDefTerm M n (fun xs ↦ insert (t xs) (t xs)) :=
  ht.insertTerm hM ht

/-- Nested $4$-tupling `ZFSet.quad` preserves definable terms over any transitive
$\mathrm{ZF}$-model. -/
theorem IsDefTerm.quad {M : ZFClass.{u}} {n : ℕ} {t₁ t₂ t₃ t₄ : (Fin n → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M n t₁) (hM : M.IsZFModel) (ht₂ : IsDefTerm M n t₂)
    (ht₃ : IsDefTerm M n t₃) (ht₄ : IsDefTerm M n t₄) :
    IsDefTerm M n (fun xs ↦ ZFSet.quad (t₁ xs) (t₂ xs) (t₃ xs) (t₄ xs)) :=
  ht₁.pair hM (ht₂.pair hM (ht₃.pair hM ht₄))

/-- Binary union preserves definable terms over any transitive $\mathrm{ZF}$-model. -/
theorem IsDefTerm.union {M : ZFClass.{u}} {n : ℕ} {t₁ t₂ : (Fin n → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M n t₁) (hM : M.IsZFModel) (ht₂ : IsDefTerm M n t₂) :
    IsDefTerm M n (fun xs ↦ t₁ xs ∪ t₂ xs) :=
  isDefTerm_binop (fun hx hy ↦ hM.isRudimentaryClosed.union_mem hx hy)
    (isClassDefinable_isUnion hM.isTransitiveClass) ht₁ ht₂

/-- Substituting a definable term into slot `0` of an `(n + 1)`-ary definable relation preserves
class-definability. -/
theorem IsClassDefinable.substHead {M : ZFClass.{u}} {n : ℕ}
    {R : (Fin (n + 1) → M) → Prop} (hR : M.IsClassDefinable (n + 1) R)
    {t : (Fin n → M) → ZFSet.{u}} (ht : IsDefTerm M n t) :
    M.IsClassDefinable n (fun xs ↦ R (Matrix.vecCons ⟨t xs, ht.mem_model xs⟩ xs)) := by
  refine IsClassDefinable.congr (fun xs ↦ ?_) (IsClassDefinable.ex (ht.definable.and hR))
  refine ⟨fun h ↦ ⟨⟨t xs, ht.mem_model xs⟩, by simp [vecCons_comp_succ], h⟩, ?_⟩
  rintro ⟨a, ha, h⟩
  have ha' : a = ⟨t xs, ht.mem_model xs⟩ :=
    Subtype.ext (by simpa [vecCons_comp_succ] using ha)
  exact ha' ▸ h

/-- Substituting two definable terms into a binary definable relation preserves
class-definability. -/
theorem IsClassDefinable.comp₂ {M : ZFClass.{u}} {n : ℕ}
    {R : (Fin 2 → M) → Prop} (hR : M.IsClassDefinable 2 R)
    {t₁ t₂ : (Fin n → M) → ZFSet.{u}} (ht₁ : IsDefTerm M n t₁) (ht₂ : IsDefTerm M n t₂) :
    M.IsClassDefinable n
      (fun xs ↦ R ![⟨t₁ xs, ht₁.mem_model xs⟩, ⟨t₂ xs, ht₂.mem_model xs⟩]) := by
  have h1 : M.IsClassDefinable (n + 2) (fun zs ↦ R ![zs 1, zs 0]) := by
    have hr := hR.relabel (![1, 0] : Fin 2 → Fin (n + 2))
    exact IsClassDefinable.congr
      (fun zs ↦ iff_of_eq (congrArg R (funext fun i ↦ by fin_cases i <;> rfl))) hr
  have h2 := h1.substHead (ht₂.wk Fin.succ)
  exact IsClassDefinable.congr (fun _ ↦ Iff.rfl) (h2.substHead ht₁)

/-- Substituting three definable terms into a ternary definable relation preserves
class-definability. -/
theorem IsClassDefinable.comp₃ {M : ZFClass.{u}} {n : ℕ}
    {R : (Fin 3 → M) → Prop} (hR : M.IsClassDefinable 3 R)
    {t₁ t₂ t₃ : (Fin n → M) → ZFSet.{u}} (ht₁ : IsDefTerm M n t₁) (ht₂ : IsDefTerm M n t₂)
    (ht₃ : IsDefTerm M n t₃) :
    M.IsClassDefinable n
      (fun xs ↦ R ![⟨t₁ xs, ht₁.mem_model xs⟩, ⟨t₂ xs, ht₂.mem_model xs⟩,
        ⟨t₃ xs, ht₃.mem_model xs⟩]) := by
  have h1 : M.IsClassDefinable (n + 3) (fun zs ↦ R ![zs 2, zs 1, zs 0]) :=
    IsClassDefinable.congr
      (fun zs ↦ iff_of_eq (congrArg R (funext fun i ↦ by fin_cases i <;> rfl)))
      (hR.relabel (![2, 1, 0] : Fin 3 → Fin (n + 3)))
  have h2 := h1.substHead (ht₃.wk (Fin.succ ∘ Fin.succ))
  have h3 := h2.substHead (ht₂.wk Fin.succ)
  exact IsClassDefinable.congr (fun _ ↦ Iff.rfl) (h3.substHead ht₁)

/-- Substituting four definable terms into a $4$-ary definable relation preserves
class-definability. -/
theorem IsClassDefinable.comp₄ {M : ZFClass.{u}} {n : ℕ}
    {R : (Fin 4 → M) → Prop} (hR : M.IsClassDefinable 4 R)
    {t₁ t₂ t₃ t₄ : (Fin n → M) → ZFSet.{u}} (ht₁ : IsDefTerm M n t₁) (ht₂ : IsDefTerm M n t₂)
    (ht₃ : IsDefTerm M n t₃) (ht₄ : IsDefTerm M n t₄) :
    M.IsClassDefinable n
      (fun xs ↦ R ![⟨t₁ xs, ht₁.mem_model xs⟩, ⟨t₂ xs, ht₂.mem_model xs⟩,
        ⟨t₃ xs, ht₃.mem_model xs⟩, ⟨t₄ xs, ht₄.mem_model xs⟩]) := by
  have h1 : M.IsClassDefinable (n + 4) (fun zs ↦ R ![zs 3, zs 2, zs 1, zs 0]) :=
    IsClassDefinable.congr
      (fun zs ↦ iff_of_eq (congrArg R (funext fun i ↦ by fin_cases i <;> rfl)))
      (hR.relabel (![3, 2, 1, 0] : Fin 4 → Fin (n + 4)))
  have h2 := h1.substHead (ht₄.wk (Fin.succ ∘ Fin.succ ∘ Fin.succ))
  have h3 := h2.substHead (ht₃.wk (Fin.succ ∘ Fin.succ))
  have h4 := h3.substHead (ht₂.wk Fin.succ)
  exact IsClassDefinable.congr (fun _ ↦ Iff.rfl) (h4.substHead ht₁)

/-- Equality between two definable terms is class-definable over `M`. -/
theorem IsDefTerm.eq {M : ZFClass.{u}} {n : ℕ} {t₁ t₂ : (Fin n → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M n t₁) (ht₂ : IsDefTerm M n t₂) :
    M.IsClassDefinable n (fun xs ↦ t₁ xs = t₂ xs) :=
  IsClassDefinable.congr (fun _ ↦ by simp [Subtype.ext_iff])
    ((IsClassDefinable.of_eq 0 1).comp₂ ht₁ ht₂)

/-- Membership between two definable terms is class-definable over `M`. -/
theorem IsDefTerm.mem {M : ZFClass.{u}} {n : ℕ} {t₁ t₂ : (Fin n → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M n t₁) (ht₂ : IsDefTerm M n t₂) :
    M.IsClassDefinable n (fun xs ↦ t₁ xs ∈ t₂ xs) :=
  (IsClassDefinable.of_mem 0 1).comp₂ ht₁ ht₂

/-- Subset inclusion between two definable terms is class-definable over any transitive
$\mathrm{ZF}$-model. -/
theorem IsDefTerm.sub {M : ZFClass.{u}} {n : ℕ} {t₁ t₂ : (Fin n → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M n t₁) (hM : M.IsZFModel) (ht₂ : IsDefTerm M n t₂) :
    M.IsClassDefinable n (fun xs ↦ t₁ xs ⊆ t₂ xs) :=
  (isClassDefinable_sub hM.isTransitiveClass).comp₂ ht₁ ht₂

/-- Bounded existential quantification over a definable term preserves class-definability. -/
theorem IsClassDefinable.ex_mem {M : ZFClass.{u}} {n : ℕ}
    {P : (Fin (n + 1) → M) → Prop} (hP : M.IsClassDefinable (n + 1) P)
    {s : (Fin n → M) → ZFSet.{u}} (hs : IsDefTerm M n s) :
    M.IsClassDefinable n (fun xs ↦ ∃ a : M, a.1 ∈ s xs ∧ P (Matrix.vecCons a xs)) :=
  IsClassDefinable.congr
    (fun _ ↦ exists_congr fun _ ↦ and_congr_left' (by simp [vecCons_comp_succ]))
    (IsClassDefinable.ex (((isDefTerm_var 0).mem (hs.wk Fin.succ)).and hP))

/-- Bounded universal quantification over a definable term preserves class-definability. -/
theorem IsClassDefinable.all_mem {M : ZFClass.{u}} {n : ℕ}
    {P : (Fin (n + 1) → M) → Prop} (hP : M.IsClassDefinable (n + 1) P)
    {s : (Fin n → M) → ZFSet.{u}} (hs : IsDefTerm M n s) :
    M.IsClassDefinable n (fun xs ↦ ∀ a : M, a.1 ∈ s xs → P (Matrix.vecCons a xs)) :=
  IsClassDefinable.congr
    (fun _ ↦ forall_congr' fun _ ↦ imp_congr_left (by simp [vecCons_comp_succ]))
    (IsClassDefinable.all (((isDefTerm_var 0).mem (hs.wk Fin.succ)).imp hP))

/-- Bounded existential quantification over `ZFSet.omega` preserves class-definability. -/
theorem IsClassDefinable.ex_omega {M : ZFClass.{u}} {n : ℕ}
    {P : (Fin (n + 1) → M) → Prop} (hP : M.IsClassDefinable (n + 1) P) (hM : M.IsZFModel) :
    M.IsClassDefinable n (fun xs ↦ ∃ a : M, a.1 ∈ ZFSet.omega ∧ P (Matrix.vecCons a xs)) :=
  hP.ex_mem (isDefTerm_const ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩)

/-- Existential quantification over `k : ℕ` via `ZFSet.zfNat k` preserves class-definability. -/
theorem IsClassDefinable.ex_zfNat {M : ZFClass.{u}} {n : ℕ}
    {P : (Fin (n + 1) → M) → Prop} (hP : M.IsClassDefinable (n + 1) P) (hM : M.IsZFModel) :
    M.IsClassDefinable n (fun xs ↦ ∃ k : ℕ,
      P (Matrix.vecCons ⟨ZFSet.zfNat.{u} k,
        hM.isRudimentaryClosed.mem_of_mem_omega (ZFSet.zfNat_mem_omega k)⟩ xs)) := by
  refine IsClassDefinable.congr (fun xs ↦ ?_) (hP.ex_omega hM)
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨⟨ZFSet.zfNat k,
      hM.isRudimentaryClosed.mem_of_mem_omega (ZFSet.zfNat_mem_omega k)⟩,
      ZFSet.zfNat_mem_omega k, hk⟩
  · rintro ⟨a, ha, haP⟩
    obtain ⟨k, hka⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp ha
    refine ⟨k, ?_⟩
    have heq : a = ⟨ZFSet.zfNat k,
        hM.isRudimentaryClosed.mem_of_mem_omega (ZFSet.zfNat_mem_omega k)⟩ := Subtype.ext hka
    exact heq ▸ haP

/-! ### 3. Finite-Walk Iteration Schema and `ℕ`-Arithmetic Definability -/

/-- **Finite-walk iteration schema**: for any set `D ∈ M`, base point `y₀ ∈ D`, and definable step
function `F : D → D`, the iterated relation `∃ k : ℕ, x = zfNat k ∧ y = F^[k] y₀` is
first-order class-definable over any transitive $\mathrm{ZF}$-model `M`. -/
theorem isClassDefinable_natIterate {M : ZFClass.{u}} (hM : M.IsZFModel)
    {D : ZFSet.{u}} (hD : D ∈ M) {y₀ : ZFSet.{u}} (hy₀ : y₀ ∈ D)
    {F : ZFSet.{u} → ZFSet.{u}} (hFD : ∀ z ∈ D, F z ∈ D)
    (hFdef : M.IsClassDefinable 2 (fun xs ↦ (xs 0).1 ∈ D ∧ (xs 1).1 = F (xs 0).1)) :
    M.IsClassDefinable 2 (fun xs ↦ ∃ k : ℕ,
      (xs 0).1 = ZFSet.zfNat.{u} k ∧ (xs 1).1 = F^[k] y₀) := by
  have hiter_mem : ∀ m : ℕ, F^[m] y₀ ∈ D := fun m ↦ by
    induction m with
    | zero => exact hy₀
    | succ m ih => rw [Function.iterate_succ_apply']; exact hFD _ ih
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  have hc1 : M.IsClassDefinable 3 (fun zs ↦
      ∀ p : M, p.1 ∈ (zs 0).1 → ∃ i : M, i.1 ∈ insert (zs 1).1 (zs 1).1 ∧
        ∃ v' : M, v'.1 ∈ D ∧ p.1 = ZFSet.pair i.1 v'.1) :=
    (((v 6 2).eq ((v 6 1).pair hM (v 6 0))).ex_mem (isDefTerm_const ⟨D, hD⟩)
      |>.ex_mem ((v 4 2).succ hM)).all_mem (v 3 0)
  have hc2 : M.IsClassDefinable 3 (fun zs ↦
      ∀ i : M, i.1 ∈ insert (zs 1).1 (zs 1).1 → ∀ v₁ : M, v₁.1 ∈ D → ∀ v₂ : M, v₂.1 ∈ D →
        ZFSet.pair i.1 v₁.1 ∈ (zs 0).1 → ZFSet.pair i.1 v₂.1 ∈ (zs 0).1 → v₁.1 = v₂.1) :=
    (((((v 6 2).pair hM (v 6 1)).mem (v 6 3)).imp <|
        (((v 6 2).pair hM (v 6 0)).mem (v 6 3)).imp ((v 6 1).eq (v 6 0)))
      |>.all_mem (isDefTerm_const ⟨D, hD⟩)
      |>.all_mem (isDefTerm_const ⟨D, hD⟩)
      |>.all_mem ((v 3 1).succ hM))
  have hc3 : M.IsClassDefinable 3 (fun zs ↦ ZFSet.pair ∅ y₀ ∈ (zs 0).1) :=
    ((isDefTerm_empty hM 3).pair hM
      (isDefTerm_const ⟨y₀, hM.isTransitiveClass.mem_of_mem hD hy₀⟩)).mem (v 3 0)
  have hc4 : M.IsClassDefinable 3 (fun zs ↦
      ∀ i : M, i.1 ∈ (zs 1).1 → ∀ w : M, w.1 ∈ D → ZFSet.pair i.1 w.1 ∈ (zs 0).1 →
        ∃ v' : M, v'.1 ∈ D ∧ (w.1 ∈ D ∧ v'.1 = F w.1) ∧
          ZFSet.pair (insert i.1 i.1) v'.1 ∈ (zs 0).1) :=
    ((((v 5 1).pair hM (v 5 0) |>.mem (v 5 2)).imp
      (((hFdef.comp₂ (v 6 1) (v 6 0)).and
        ((((v 6 2).succ hM).pair hM (v 6 0)).mem (v 6 3))).ex_mem (isDefTerm_const ⟨D, hD⟩)))
    |>.all_mem (isDefTerm_const ⟨D, hD⟩) |>.all_mem (v 3 1))
  have hc5 : M.IsClassDefinable 3 (fun zs ↦ ZFSet.pair (zs 1).1 (zs 2).1 ∈ (zs 0).1) :=
    ((v 3 1).pair hM (v 3 2)).mem (v 3 0)
  have hgoal := ((v 2 0).mem (isDefTerm_const ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩)).and
    (((v 2 1).mem (isDefTerm_const ⟨D, hD⟩)).and
      (IsClassDefinable.ex (hc1.and (hc2.and (hc3.and (hc4.and hc5))))))
  refine IsClassDefinable.congr (fun xs ↦ ?_) hgoal
  constructor
  · rintro ⟨k, hk, hy⟩
    refine ⟨hk ▸ ZFSet.zfNat_mem_omega k, hy ▸ hiter_mem k, ?_⟩
    let w := ZFSet.mkFnPrefix (k + 1) (fun m ↦ F^[m] y₀)
    have hwM : w ∈ M := hM.isRudimentaryClosed.range_fin_mem fun i ↦
      hM.isRudimentaryClosed.pair_mem
        (hM.isRudimentaryClosed.mem_of_mem_omega (ZFSet.zfNat_mem_omega i.1))
        (hM.isTransitiveClass.mem_of_mem hD (hiter_mem i.1))
    refine ⟨⟨w, hwM⟩, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hk, hy]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; obtain ⟨i, hi, hp_eq⟩ := ZFSet.mem_mkFnPrefix_iff.mp hp
      exact ⟨⟨ZFSet.zfNat i, hM.isRudimentaryClosed.mem_of_mem_omega (ZFSet.zfNat_mem_omega i)⟩,
        ZFSet.zfNat_succ k ▸ ZFSet.zfNat_mem_zfNat_iff.mpr hi,
        ⟨F^[i] y₀, hM.isTransitiveClass.mem_of_mem hD (hiter_mem i)⟩, hiter_mem i, hp_eq⟩
    · intro i _ v₁ _ v₂ _ h₁ h₂
      obtain ⟨j, _, hEq⟩ := ZFSet.mem_mkFnPrefix_iff.mp h₁
      obtain ⟨j', _, hEq'⟩ := ZFSet.mem_mkFnPrefix_iff.mp h₂
      obtain ⟨hji, hv₁⟩ := ZFSet.pair_inj.mp hEq
      obtain ⟨hj'i, hv₂⟩ := ZFSet.pair_inj.mp hEq'
      rw [hv₁, hv₂, ZFSet.zfNat_injective (hji.symm.trans hj'i)]
    · rw [← ZFSet.zfNat_zero]
      exact ZFSet.pair_mem_mkFnPrefix_iff.mpr ⟨Nat.zero_lt_succ k, rfl⟩
    · intro i hi v hvD hiv
      obtain ⟨m, hm, him⟩ := ZFSet.mem_zfNat_iff.mp hi
      rw [him] at hiv ⊢
      have hv : v.1 = F^[m] y₀ := (ZFSet.pair_mem_mkFnPrefix_iff.mp hiv).2
      refine ⟨⟨F^[m + 1] y₀, hM.isTransitiveClass.mem_of_mem hD (hiter_mem (m + 1))⟩,
        hiter_mem (m + 1), ⟨hvD, ?_⟩, ?_⟩
      · dsimp only; rw [hv, Function.iterate_succ_apply']
      · rw [← ZFSet.zfNat_succ]
        exact ZFSet.pair_mem_mkFnPrefix_iff.mpr ⟨Nat.succ_lt_succ hm, rfl⟩
    · exact ZFSet.pair_mem_mkFnPrefix_iff.mpr ⟨Nat.lt_succ_self k, rfl⟩
  · rintro ⟨hkω, hyD, ⟨w, _⟩, hdom, huniq, hw0, hstep, hwk⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hdom huniq hw0 hstep hwk
    obtain ⟨k, hk⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hkω
    have hwalk : ∀ m ≤ k, ZFSet.pair (ZFSet.zfNat.{u} m) (F^[m] y₀) ∈ w := fun m hm ↦ by
      induction m with
      | zero => exact ZFSet.zfNat_zero ▸ hw0
      | succ m ih =>
        have hmk : m < k := Nat.lt_of_succ_le hm
        have hm_mem := ih hmk.le
        have hmi : ZFSet.zfNat.{u} m ∈ (xs 0).1 := hk ▸ ZFSet.zfNat_mem_zfNat_iff.mpr hmk
        obtain ⟨v', _, ⟨_, hv'⟩, hpair⟩ := hstep
          ⟨ZFSet.zfNat m, hM.isRudimentaryClosed.mem_of_mem_omega (ZFSet.zfNat_mem_omega m)⟩ hmi
          ⟨F^[m] y₀, hM.isTransitiveClass.mem_of_mem hD (hiter_mem m)⟩ (hiter_mem m) hm_mem
        rw [ZFSet.zfNat_succ, Function.iterate_succ_apply', ← hv']
        exact hpair
    have hk_in : ZFSet.zfNat.{u} k ∈ insert (xs 0).1 (xs 0).1 := by
      rw [hk, ← ZFSet.zfNat_succ]
      exact ZFSet.zfNat_mem_zfNat_iff.mpr (Nat.lt_succ_self k)
    have hwk' : ZFSet.pair (ZFSet.zfNat.{u} k) (xs 1).1 ∈ w := by rwa [← hk]
    exact ⟨k, hk, huniq
      ⟨ZFSet.zfNat k, hM.isRudimentaryClosed.mem_of_mem_omega (ZFSet.zfNat_mem_omega k)⟩ hk_in
      (xs 1) hyD ⟨F^[k] y₀, hM.isTransitiveClass.mem_of_mem hD (hiter_mem k)⟩ (hiter_mem k)
      hwk' (hwalk k le_rfl)⟩

/-- The binary relation `∃ k : ℕ, x = zfNat k ∧ y = zfNat (2 * k)` is class-definable over every
transitive $\mathrm{ZF}$-model `M`. -/
theorem isClassDefinable_two_mul {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 2 fun xs ↦
      ∃ k : ℕ, (xs 0).1 = ZFSet.zfNat.{u} k ∧ (xs 1).1 = ZFSet.zfNat.{u} (2 * k) := by
  let F : ZFSet.{u} → ZFSet.{u} := fun z ↦ insert (insert z z) (insert z z)
  have hF_iter : ∀ k : ℕ, F^[k] ∅ = ZFSet.zfNat.{u} (2 * k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [F, Nat.mul_succ, ← ZFSet.zfNat_succ]
  have hFdef : M.IsClassDefinable 2 (fun xs ↦ (xs 0).1 ∈ ZFSet.omega ∧ (xs 1).1 = F (xs 0).1) :=
    ((isDefTerm_var 0).mem (isDefTerm_const ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩)).and
      ((isDefTerm_var 1).eq (((isDefTerm_var 0).succ hM).succ hM))
  have hit := isClassDefinable_natIterate hM hM.isRudimentaryClosed.omega_mem
    (ZFSet.zfNat_zero ▸ ZFSet.zfNat_mem_omega 0)
    (fun z hz ↦ by
      obtain ⟨m, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hz
      simpa [F, ← ZFSet.zfNat_succ] using ZFSet.zfNat_mem_omega (m + 2)) hFdef
  exact IsClassDefinable.congr (fun xs ↦ by simp [hF_iter]) hit

/-- The binary relation `∃ k : ℕ, x = zfNat k ∧ y = zfNat (4 * k)` is class-definable over every
transitive $\mathrm{ZF}$-model `M`. -/
theorem isClassDefinable_four_mul {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 2 fun xs ↦
      ∃ k : ℕ, (xs 0).1 = ZFSet.zfNat.{u} k ∧ (xs 1).1 = ZFSet.zfNat.{u} (4 * k) := by
  let F : ZFSet.{u} → ZFSet.{u} := fun z ↦
    insert (insert (insert (insert z z) (insert z z))
      (insert (insert z z) (insert z z)))
      (insert (insert (insert z z) (insert z z))
        (insert (insert z z) (insert z z)))
  have hF_iter : ∀ k : ℕ, F^[k] ∅ = ZFSet.zfNat.{u} (4 * k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [F, Nat.mul_succ, ← ZFSet.zfNat_succ]
  have hFdef : M.IsClassDefinable 2 (fun xs ↦ (xs 0).1 ∈ ZFSet.omega ∧ (xs 1).1 = F (xs 0).1) :=
    ((isDefTerm_var 0).mem (isDefTerm_const ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩)).and
      ((isDefTerm_var 1).eq (((((isDefTerm_var 0).succ hM).succ hM).succ hM).succ hM))
  have hit := isClassDefinable_natIterate hM hM.isRudimentaryClosed.omega_mem
    (ZFSet.zfNat_zero ▸ ZFSet.zfNat_mem_omega 0)
    (fun z hz ↦ by
      obtain ⟨m, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hz
      simpa [F, ← ZFSet.zfNat_succ] using ZFSet.zfNat_mem_omega (m + 4)) hFdef
  exact IsClassDefinable.congr (fun xs ↦ by simp [hF_iter]) hit

private def nextPair (a b : ℕ) : ℕ × ℕ :=
  if a + 1 < b then (a + 1, b)
  else if a + 1 = b then (b, 0)
  else if b < a then (a, b + 1)
  else (0, a + 1)

private lemma natPair_nextPair (a b : ℕ) :
    Nat.pair (nextPair a b).1 (nextPair a b).2 = Nat.pair a b + 1 := by
  dsimp only [nextPair]
  split_ifs with h1 h2 h3
  · have hlt : a < b := Nat.lt_of_succ_lt h1
    simp only [Nat.pair, h1, hlt, ↓reduceIte]; omega
  · subst h2
    have hlt : a < a + 1 := Nat.lt_succ_self a
    have hge : ¬ a + 1 < 0 := Nat.not_lt_zero _
    simp only [Nat.pair, hge, hlt, ↓reduceIte]; ring
  · have hge1 : ¬ a < b + 1 := by omega
    have hge2 : ¬ a < b := by omega
    simp only [Nat.pair, hge1, hge2, ↓reduceIte]; omega
  · have heq : a = b := by omega
    subst heq
    have hlt : 0 < a + 1 := Nat.succ_pos a
    have hge : ¬ a < a := Nat.lt_irrefl a
    simp only [Nat.pair, hlt, hge, ↓reduceIte]; ring

private lemma iterate_nextPair_eq_unpair (k : ℕ) :
    (fun p : ℕ × ℕ ↦ nextPair p.1 p.2)^[k] (0, 0) = k.unpair := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hp := natPair_nextPair k.unpair.1 k.unpair.2
    rw [Nat.pair_unpair] at hp
    have hup := congrArg Nat.unpair hp
    rwa [Nat.unpair_pair] at hup

private lemma isClassDefinable_natPair_aux {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 2 fun xs ↦ ∃ k : ℕ,
      (xs 0).1 = ZFSet.zfNat.{u} k ∧
      (xs 1).1 = ZFSet.pair (ZFSet.zfNat.{u} k.unpair.1) (ZFSet.zfNat.{u} k.unpair.2) := by
  let D := ZFSet.omega.prod ZFSet.omega
  have hD : D ∈ M := hM.isRudimentaryClosed.prod_mem hM.isRudimentaryClosed.omega_mem
    hM.isRudimentaryClosed.omega_mem
  let stepRel : ZFSet.{u} → ZFSet.{u} → Prop := fun z z' ↦
    ∃ a ∈ ZFSet.omega, ∃ b ∈ ZFSet.omega, z = ZFSet.pair a b ∧
      ((insert a a ∈ b ∧ z' = ZFSet.pair (insert a a) b) ∨
       (insert a a = b ∧ z' = ZFSet.pair b ∅) ∨
       (b ∈ insert a a ∧ b ∈ a ∧ z' = ZFSet.pair a (insert b b)) ∨
       (b = a ∧ z' = ZFSet.pair ∅ (insert a a)))
  classical
  let F : ZFSet.{u} → ZFSet.{u} := fun z ↦
    if h : ∃ p : ℕ × ℕ, z = ZFSet.pair (ZFSet.zfNat.{u} p.1) (ZFSet.zfNat.{u} p.2) then
      let q := nextPair h.choose.1 h.choose.2
      ZFSet.pair (ZFSet.zfNat.{u} q.1) (ZFSet.zfNat.{u} q.2)
    else z
  have hFD : ∀ z ∈ D, F z ∈ D := by
    intro z hz
    obtain ⟨a_z, haω, b_z, hbω, rfl⟩ := ZFSet.mem_prod.mp hz
    obtain ⟨a, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp haω
    obtain ⟨b, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hbω
    have hex : ∃ p : ℕ × ℕ,
        ZFSet.pair (ZFSet.zfNat.{u} a) (ZFSet.zfNat.{u} b) =
          ZFSet.pair (ZFSet.zfNat.{u} p.1) (ZFSet.zfNat.{u} p.2) := ⟨(a, b), rfl⟩
    simp only [F, hex, ↓reduceDIte]
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.zfNat_mem_omega _, ZFSet.zfNat_mem_omega _⟩
  have hF_step : ∀ {z z' : ZFSet.{u}}, z ∈ D → (z' = F z ↔ stepRel z z') := by
    intro z z' hz
    obtain ⟨a_z, haω, b_z, hbω, rfl⟩ := ZFSet.mem_prod.mp hz
    obtain ⟨a, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp haω
    obtain ⟨b, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hbω
    have hex : ∃ p : ℕ × ℕ,
        ZFSet.pair (ZFSet.zfNat.{u} a) (ZFSet.zfNat.{u} b) =
          ZFSet.pair (ZFSet.zfNat.{u} p.1) (ZFSet.zfNat.{u} p.2) := ⟨(a, b), rfl⟩
    have hp_eq : hex.choose = (a, b) := by
      obtain ⟨ha', hb'⟩ := ZFSet.pair_inj.mp hex.choose_spec
      exact Prod.ext (ZFSet.zfNat_injective ha'.symm) (ZFSet.zfNat_injective hb'.symm)
    have hFz : F (ZFSet.pair (ZFSet.zfNat.{u} a) (ZFSet.zfNat.{u} b)) =
        ZFSet.pair (ZFSet.zfNat.{u} (nextPair a b).1) (ZFSet.zfNat.{u} (nextPair a b).2) := by
      simp only [F, hex, ↓reduceDIte, hp_eq]
    rw [hFz]; constructor
    · rintro rfl
      refine ⟨ZFSet.zfNat a, ZFSet.zfNat_mem_omega a, ZFSet.zfNat b, ZFSet.zfNat_mem_omega b,
        rfl, ?_⟩
      dsimp only [nextPair]; split_ifs with h1 h2 h3
      · exact Or.inl ⟨by simpa [← ZFSet.zfNat_succ] using ZFSet.zfNat_mem_zfNat_iff.mpr h1,
          by simp [← ZFSet.zfNat_succ]⟩
      · exact Or.inr (Or.inl ⟨by simp [← ZFSet.zfNat_succ, h2], by simp⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by
            simpa [← ZFSet.zfNat_succ] using ZFSet.zfNat_mem_zfNat_iff.mpr (by omega),
          ZFSet.zfNat_mem_zfNat_iff.mpr h3, by simp [← ZFSet.zfNat_succ]⟩))
      · have heq : b = a := by omega
        rw [heq]; exact Or.inr (Or.inr (Or.inr ⟨rfl, by simp [← ZFSet.zfNat_succ]⟩))
    · rintro ⟨a_z, haω', b_z, hbω', hp, hbr⟩
      obtain ⟨a', rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp haω'
      obtain ⟨b', rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hbω'
      obtain ⟨ha', hb'⟩ := ZFSet.pair_inj.mp hp
      obtain rfl := ZFSet.zfNat_injective ha'
      obtain rfl := ZFSet.zfNat_injective hb'
      dsimp only [nextPair]
      rcases hbr with ⟨hlt, rfl⟩ | ⟨heq, rfl⟩ | ⟨_, hlt, rfl⟩ | ⟨heq, rfl⟩
      · rw [← ZFSet.zfNat_succ, ZFSet.zfNat_mem_zfNat_iff] at hlt
        simp [hlt, ← ZFSet.zfNat_succ]
      · rw [← ZFSet.zfNat_succ, ZFSet.zfNat_inj] at heq; simp [heq]
      · rw [ZFSet.zfNat_mem_zfNat_iff] at hlt
        have h1 : ¬ a + 1 < b := by omega
        have h2 : ¬ a + 1 = b := by omega
        simp [h1, h2, hlt, ← ZFSet.zfNat_succ]
      · rw [ZFSet.zfNat_inj] at heq; subst heq; simp [← ZFSet.zfNat_succ]
  have hstep_def : M.IsClassDefinable 2 (fun xs ↦ stepRel (xs 0).1 (xs 1).1) := by
    let v (i : Fin 4) := isDefTerm_var (M := M) i
    have hbody : M.IsClassDefinable 4 (fun ys ↦
        (ys 2).1 = ZFSet.pair (ys 1).1 (ys 0).1 ∧
          ((insert (ys 1).1 (ys 1).1 ∈ (ys 0).1 ∧
              (ys 3).1 = ZFSet.pair (insert (ys 1).1 (ys 1).1) (ys 0).1) ∨
           (insert (ys 1).1 (ys 1).1 = (ys 0).1 ∧
              (ys 3).1 = ZFSet.pair (ys 0).1 ∅) ∨
           (((ys 0).1 ∈ insert (ys 1).1 (ys 1).1 ∧ (ys 0).1 ∈ (ys 1).1) ∧
              (ys 3).1 = ZFSet.pair (ys 1).1 (insert (ys 0).1 (ys 0).1)) ∨
           ((ys 0).1 = (ys 1).1 ∧
              (ys 3).1 = ZFSet.pair ∅ (insert (ys 1).1 (ys 1).1)))) :=
      ((v 2).eq ((v 1).pair hM (v 0))).and <|
        ((((v 1).succ hM).mem (v 0)).and ((v 3).eq (((v 1).succ hM).pair hM (v 0)))).or <|
        ((((v 1).succ hM).eq (v 0)).and ((v 3).eq ((v 0).pair hM (isDefTerm_empty hM 4)))).or <|
        ((((v 0).mem ((v 1).succ hM)).and ((v 0).mem (v 1))).and
          ((v 3).eq ((v 1).pair hM ((v 0).succ hM)))).or <|
        (((v 0).eq (v 1)).and ((v 3).eq ((isDefTerm_empty hM 4).pair hM ((v 1).succ hM))))
    refine IsClassDefinable.congr (fun xs ↦ ?_) ((hbody.ex_omega hM).ex_omega hM)
    constructor
    · rintro ⟨a, ha, b, hb, hp, hbr⟩
      refine ⟨⟨a, hM.isRudimentaryClosed.mem_of_mem_omega ha⟩, ha,
        ⟨b, hM.isRudimentaryClosed.mem_of_mem_omega hb⟩, hb, hp, ?_⟩
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, and_assoc] using hbr
    · rintro ⟨a, ha, b, hb, hp, hbr⟩
      refine ⟨a.1, ha, b.1, hb, hp, ?_⟩
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, and_assoc] using hbr
  have hFdef : M.IsClassDefinable 2 (fun xs ↦ (xs 0).1 ∈ D ∧ (xs 1).1 = F (xs 0).1) :=
    IsClassDefinable.congr (fun xs ↦ and_congr_right fun h ↦ hF_step h)
      (((isDefTerm_var 0).mem (isDefTerm_const ⟨D, hD⟩)).and hstep_def)
  have hF_iter : ∀ k : ℕ, F^[k] (ZFSet.pair ∅ ∅) =
      ZFSet.pair (ZFSet.zfNat.{u} k.unpair.1) (ZFSet.zfNat.{u} k.unpair.2) := fun k ↦ by
    rw [← ZFSet.zfNat_zero]
    suffices h : ∀ m : ℕ, F^[m] (ZFSet.pair (ZFSet.zfNat.{u} 0) (ZFSet.zfNat.{u} 0)) =
        ZFSet.pair (ZFSet.zfNat.{u} ((fun p : ℕ × ℕ ↦ nextPair p.1 p.2)^[m] (0, 0)).1)
          (ZFSet.zfNat.{u} ((fun p : ℕ × ℕ ↦ nextPair p.1 p.2)^[m] (0, 0)).2) by
      rw [h k, iterate_nextPair_eq_unpair]
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      set a := ((fun p : ℕ × ℕ ↦ nextPair p.1 p.2)^[m] (0, 0)).1
      set b := ((fun p : ℕ × ℕ ↦ nextPair p.1 p.2)^[m] (0, 0)).2
      exact ((hF_step (ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.zfNat_mem_omega a, ZFSet.zfNat_mem_omega b⟩)).mpr (by
          refine ⟨ZFSet.zfNat a, ZFSet.zfNat_mem_omega a, ZFSet.zfNat b,
            ZFSet.zfNat_mem_omega b, rfl, ?_⟩
          dsimp only [nextPair]; split_ifs with h1 h2 h3
          · exact Or.inl ⟨by simpa [← ZFSet.zfNat_succ] using ZFSet.zfNat_mem_zfNat_iff.mpr h1,
              by simp [← ZFSet.zfNat_succ]⟩
          · exact Or.inr (Or.inl ⟨by simp [← ZFSet.zfNat_succ, h2], by simp⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨by
                simpa [← ZFSet.zfNat_succ] using ZFSet.zfNat_mem_zfNat_iff.mpr (by omega),
              ZFSet.zfNat_mem_zfNat_iff.mpr h3, by simp [← ZFSet.zfNat_succ]⟩))
          · have heq : b = a := by omega
            rw [heq]; exact Or.inr (Or.inr (Or.inr ⟨rfl, by simp [← ZFSet.zfNat_succ]⟩)))).symm
  have hy₀ : ZFSet.pair (∅ : ZFSet.{u}) ∅ ∈ D :=
    ZFSet.zfNat_zero ▸ ZFSet.pair_mem_prod.mpr ⟨ZFSet.zfNat_mem_omega 0, ZFSet.zfNat_mem_omega 0⟩
  exact IsClassDefinable.congr (fun xs ↦ by simp [hF_iter])
    (isClassDefinable_natIterate hM hD hy₀ hFD hFdef)

/-- The ternary relation `∃ a b : ℕ, x = zfNat a ∧ y = zfNat b ∧ z = zfNat (Nat.pair a b)` is
class-definable over every transitive $\mathrm{ZF}$-model `M`. -/
theorem isClassDefinable_natPair {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 3 fun xs ↦ ∃ a b : ℕ,
      (xs 0).1 = ZFSet.zfNat.{u} a ∧ (xs 1).1 = ZFSet.zfNat.{u} b ∧
      (xs 2).1 = ZFSet.zfNat.{u} (Nat.pair a b) := by
  refine IsClassDefinable.congr (fun xs ↦ ?_)
    ((isClassDefinable_natPair_aux hM).comp₂ (isDefTerm_var 2)
      ((isDefTerm_var 0).pair hM (isDefTerm_var 1)))
  constructor
  · rintro ⟨a, b, ha, hb, hc⟩
    exact ⟨Nat.pair a b, hc, by simp [ha, hb]⟩
  · rintro ⟨k, hk, hpair⟩
    obtain ⟨ha, hb⟩ := ZFSet.pair_inj.mp hpair
    exact ⟨k.unpair.1, k.unpair.2, ha, hb, by rwa [Nat.pair_unpair]⟩

end ZFClass
