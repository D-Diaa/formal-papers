module

public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Subgroup.Actions
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm

import Mathlib.Data.Set.Card

/-!
# Nominal Sets, Finite Support, Swap Characterization, and Equivariant Quotients

This module develops the foundational theory of nominal sets over an atom type `A` acted upon by
the finitary symmetric group `Equiv.Perm.finitary A` (Andrew M. Pitts, *Nominal Sets: Names and
Symmetry in Computer Science*, Cambridge University Press, 2013, Chapter 2):

1. **Moved sets and finitary atom transpositions**: finite moved set `Nominal.movedSet`, computable
   transposition `Nominal.finitarySwap`, decidability-free transposition `Nominal.swap`,
   conjugation, involutivity, and `Nominal.swap_mul_swap_mul_swap`.
2. **Pointwise stabilizers, finite support, and least support**: pointwise stabilizer subgroup
   `Nominal.pfix`, support predicate `Nominal.Supports`, binary intersection of finite supports
   over infinite `A` (`Nominal.Supports.inter_of_finite`), `Nominal.NominalSet`, and least finite
   support `Nominal.supp` (`Nominal.suppFinset`), with `Nominal.supp_finite`,
   `Nominal.supp_supports`, `Nominal.supports_iff_supp_subset`, and `Nominal.supp_smul`.
3. **Swap characterization of support**: `Nominal.mem_supp_iff_finite_fix_swap` and
   `Nominal.notMem_supp_iff_finite_not_fix_swap` (plus `finitarySwap` variants).
4. **Equivariant maps, canonical nominal sets, and equivariant quotients**: `Nominal.IsEquivariant`
   and `Nominal.IsEquivariant.supp_subset`; instances and exact `supp` formulas on `A`, `PUnit`,
   `X × Y`, `Finset A`, and `Nominal.AtomWord A`; and `Nominal.EquivariantSetoid` with quotient
   support formula `Nominal.EquivariantSetoid.supp_mk`.

## Main declarations

- **Moved sets & swaps**: `Nominal.movedSet`, `Nominal.movedSet_finite`, `Nominal.movedSet_conj`,
  `Nominal.finitarySwap`, `Nominal.swap`, `Nominal.finitarySwap_eq_swap`,
  `Nominal.conj_finitarySwap`, `Nominal.conj_swap`, `Nominal.swap_mul_swap_mul_swap`.
- **Stabilizers, finite support & least support**: `Nominal.pfix`, `Nominal.Supports`,
  `Nominal.Supports.mono`, `Nominal.Supports.smul`, `Nominal.Supports.inter_of_finite`,
  `Nominal.NominalSet`, `Nominal.supp`, `Nominal.suppFinset`, `Nominal.supp_finite`,
  `Nominal.supp_supports`, `Nominal.supports_iff_supp_subset`, `Nominal.supp_smul`,
  `Nominal.smul_eq_of_disjoint_supp`, `Nominal.exists_notMem_supp`.
- **Swap characterization**: `Nominal.mem_supp_iff_finite_fix_swap`,
  `Nominal.notMem_supp_iff_finite_not_fix_swap`, `Nominal.mem_supp_iff_finite_fix_finitarySwap`,
  `Nominal.notMem_supp_iff_finite_not_fix_finitarySwap`.
- **Equivariant maps, canonical carriers & quotients**: `Nominal.IsEquivariant`,
  `Nominal.IsEquivariant.supp_subset`, `Nominal.instNominalSetAtom`, `Nominal.supp_atom`,
  `Nominal.instNominalSetPUnit`, `Nominal.supp_punit`, `Nominal.instNominalSetProd`,
  `Nominal.supp_prod`, `Nominal.instNominalSetFinset`, `Nominal.supp_finset`, `Nominal.AtomWord`,
  `Nominal.instNominalSetAtomWord`, `Nominal.supp_atomWord`, `Nominal.EquivariantSetoid`,
  `Nominal.EquivariantSetoid.Quotient`, `Nominal.EquivariantSetoid.instNominalSetQuotient`,
  `Nominal.EquivariantSetoid.supp_mk`.

##(`\label{sec:nominal-set}`; Andrew M. Pitts,
*Nominal Sets: Names and Symmetry in Computer Science*, Cambridge University Press, 2013, Ch. 2):
- `\label{def:nominal-set-finitary-swap}`, `\label{prop:nominal-set-moved-swap}`:
  `Nominal.movedSet`, `Nominal.finitarySwap`, `Nominal.swap`, and their moved-set/swap algebra.
- `\label{def:nominal-set-support}`, `\label{thm:nominal-set-least-support}`:
  `Nominal.pfix`, `Nominal.Supports`, `Nominal.Supports.inter_of_finite`, `Nominal.NominalSet`,
  `Nominal.supp`, `Nominal.suppFinset`, `Nominal.supp_finite`, `Nominal.supp_supports`,
  `Nominal.supports_iff_supp_subset`, `Nominal.supp_smul`, `Nominal.smul_eq_of_disjoint_supp`.
- `\label{thm:nominal-set-swap-characterization}`:
  `Nominal.mem_supp_iff_finite_fix_swap`, `Nominal.notMem_supp_iff_finite_not_fix_swap`,
  `Nominal.mem_supp_iff_finite_fix_finitarySwap`,
  `Nominal.notMem_supp_iff_finite_not_fix_finitarySwap`.
- `\label{def:nominal-set-equivariant}`, `\label{prop:nominal-set-canonical-supports}`:
  `Nominal.IsEquivariant`, `Nominal.IsEquivariant.supp_subset`, `Nominal.AtomWord`,
  `Nominal.EquivariantSetoid`, and the `NominalSet` instances and `supp_*` formulas on `A`,
  `PUnit`, `X × Y`, `Finset A`, and `AtomWord A`.
- `\label{thm:nominal-set-quotient-support}`:
  `Nominal.EquivariantSetoid.instNominalSetQuotient`, `Nominal.EquivariantSetoid.supp_mk`.
-/

public section

universe u v w

namespace PaperLib

namespace Nominal

/-! ### Moved sets and finitary atom transpositions -/

section MovedSetAndSwaps

variable {A : Type u}

/-- The set of atoms moved by a finitely supported permutation `π : ↥(Equiv.Perm.finitary A)`. -/
@[expose]
def movedSet (π : ↥(Equiv.Perm.finitary A)) : Set A := {a : A | (π : Equiv.Perm A) a ≠ a}

lemma movedSet_def (π : ↥(Equiv.Perm.finitary A)) :
    movedSet π = {a : A | (π : Equiv.Perm A) a ≠ a} := rfl

@[simp, grind =]
lemma mem_movedSet {π : ↥(Equiv.Perm.finitary A)} {a : A} :
    a ∈ movedSet π ↔ (π : Equiv.Perm A) a ≠ a := Iff.rfl

/-- Every element of `Equiv.Perm.finitary A` moves only finitely many atoms. -/
theorem movedSet_finite (π : ↥(Equiv.Perm.finitary A)) : (movedSet π).Finite := by
  simpa [movedSet, MulAction.fixedBy, Equiv.Perm.smul_def, Set.compl_ofPred] using
    Equiv.Perm.mem_finitary.mp π.2

@[simp]
theorem movedSet_one : movedSet (1 : ↥(Equiv.Perm.finitary A)) = ∅ := by ext a; simp

@[simp]
theorem movedSet_eq_empty_iff {π : ↥(Equiv.Perm.finitary A)} : movedSet π = ∅ ↔ π = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ movedSet_one⟩
  ext a
  by_contra hne
  exact (h ▸ mem_movedSet.mpr hne : a ∈ (∅ : Set A)).elim

@[simp]
theorem movedSet_inv (π : ↥(Equiv.Perm.finitary A)) : movedSet π⁻¹ = movedSet π := by
  ext a
  simp only [mem_movedSet, Subgroup.coe_inv, Equiv.Perm.inv_def]
  exact ⟨fun h heq ↦ h (by simpa using congrArg (π : Equiv.Perm A).symm heq.symm),
    fun h heq ↦ h (by simpa using congrArg (π : Equiv.Perm A) heq.symm)⟩

/-- The moved set of a composite permutation is contained in the union of the moved sets. -/
theorem movedSet_mul_subset (π σ : ↥(Equiv.Perm.finitary A)) :
    movedSet (π * σ) ⊆ movedSet π ∪ movedSet σ := by
  intro a ha
  by_contra hnot
  simp only [Set.mem_union, mem_movedSet, not_or, not_not] at hnot
  exact ha (by simp [hnot.1, hnot.2])

/-- Conjugating `σ` by `π` translates `movedSet σ` by `π`. -/
theorem movedSet_conj (π σ : ↥(Equiv.Perm.finitary A)) :
    movedSet (π * σ * π⁻¹) = (π : Equiv.Perm A) '' movedSet σ := by
  ext a
  simp only [mem_movedSet, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def, Set.mem_image]
  constructor
  · intro h
    refine ⟨(π : Equiv.Perm A).symm a, fun hσ ↦ h ?_, (π : Equiv.Perm A).apply_symm_apply a⟩
    rw [hσ, (π : Equiv.Perm A).apply_symm_apply]
  · rintro ⟨b, hb, rfl⟩ heq
    rw [(π : Equiv.Perm A).symm_apply_apply] at heq
    exact hb ((π : Equiv.Perm A).injective heq)

/-- Computable finitary transposition exchanging `a` and `b` when equality on `A` is decidable. -/
@[expose]
def finitarySwap [DecidableEq A] (a b : A) : ↥(Equiv.Perm.finitary A) :=
  ⟨Equiv.swap a b, Equiv.Perm.mem_finitary.mpr <|
    (({a, b} : Set A).toFinite).subset fun x hx ↦ by
      simp only [Set.mem_compl_iff, MulAction.mem_fixedBy, Equiv.Perm.smul_def] at hx
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      exact hx (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)⟩

@[simp]
lemma coe_finitarySwap [DecidableEq A] (a b : A) :
    ((finitarySwap a b : ↥(Equiv.Perm.finitary A)) : Equiv.Perm A) = Equiv.swap a b := rfl

lemma finitarySwap_apply_left [DecidableEq A] (a b : A) :
    (finitarySwap a b : Equiv.Perm A) a = b := Equiv.swap_apply_left a b

lemma finitarySwap_apply_right [DecidableEq A] (a b : A) :
    (finitarySwap a b : Equiv.Perm A) b = a := Equiv.swap_apply_right a b

lemma finitarySwap_apply_of_ne_of_ne [DecidableEq A] {a b c : A} (ha : c ≠ a) (hb : c ≠ b) :
    (finitarySwap a b : Equiv.Perm A) c = c := Equiv.swap_apply_of_ne_of_ne ha hb

@[simp]
lemma finitarySwap_self [DecidableEq A] (a : A) : finitarySwap a a = 1 := by ext x; simp

lemma finitarySwap_comm [DecidableEq A] (a b : A) : finitarySwap a b = finitarySwap b a := by
  ext x; simp [Equiv.swap_comm]

@[simp]
lemma finitarySwap_mul_self [DecidableEq A] (a b : A) :
    finitarySwap a b * finitarySwap a b = 1 := by ext x; simp

@[simp]
lemma finitarySwap_inv [DecidableEq A] (a b : A) : (finitarySwap a b)⁻¹ = finitarySwap a b := by
  ext x; simp

/-- Conjugating `finitarySwap a b` by `π` yields `finitarySwap (π a) (π b)`. -/
@[simp]
theorem conj_finitarySwap [DecidableEq A] (π : ↥(Equiv.Perm.finitary A)) (a b : A) :
    π * finitarySwap a b * π⁻¹ =
      finitarySwap ((π : Equiv.Perm A) a) ((π : Equiv.Perm A) b) := by
  ext x
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_finitarySwap, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def]
  rcases eq_or_ne ((π : Equiv.Perm A).symm x) a with hxa | hxa
  · rw [hxa, Equiv.swap_apply_left, ← hxa, (π : Equiv.Perm A).apply_symm_apply,
      Equiv.swap_apply_left]
  · rcases eq_or_ne ((π : Equiv.Perm A).symm x) b with hxb | hxb
    · rw [hxb, Equiv.swap_apply_right, ← hxb, (π : Equiv.Perm A).apply_symm_apply,
        Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, (π : Equiv.Perm A).apply_symm_apply,
        Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hxa (by simpa using congrArg (π : Equiv.Perm A).symm h))
          (fun h ↦ hxb (by simpa using congrArg (π : Equiv.Perm A).symm h))]

/-- The moved set of `finitarySwap a b` is contained in `{a, b}`. -/
theorem movedSet_finitarySwap_subset [DecidableEq A] (a b : A) :
    movedSet (finitarySwap a b) ⊆ {a, b} := by
  intro c hc
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  exact hc (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)

/-- Decidability-free finitary transposition `(a b) : ↥(Equiv.Perm.finitary A)` exchanging `a` and
`b` and fixing every atom outside `{a, b}`. -/
@[expose]
noncomputable def swap (a b : A) : ↥(Equiv.Perm.finitary A) := by
  classical exact finitarySwap a b

private lemma finitarySwap_congr (d₁ d₂ : DecidableEq A) (a b : A) :
    @finitarySwap A d₁ a b = @finitarySwap A d₂ a b := by
  ext x
  rcases eq_or_ne x a with rfl | hxa
  · exact (@Equiv.swap_apply_left A d₁ x b).trans (@Equiv.swap_apply_left A d₂ x b).symm
  · rcases eq_or_ne x b with rfl | hxb
    · exact (@Equiv.swap_apply_right A d₁ a x).trans (@Equiv.swap_apply_right A d₂ a x).symm
    · exact (@Equiv.swap_apply_of_ne_of_ne A d₁ a b x hxa hxb).trans
        (@Equiv.swap_apply_of_ne_of_ne A d₂ a b x hxa hxb).symm

/-- Whenever `[DecidableEq A]` is available, `finitarySwap a b` coincides with `swap a b`. -/
theorem finitarySwap_eq_swap [DecidableEq A] (a b : A) : finitarySwap a b = swap a b :=
  finitarySwap_congr _ _ a b

@[simp]
lemma swap_apply_left (a b : A) : (swap a b : Equiv.Perm A) a = b := by
  classical rw [← finitarySwap_eq_swap, finitarySwap_apply_left]

@[simp]
lemma swap_apply_right (a b : A) : (swap a b : Equiv.Perm A) b = a := by
  classical rw [← finitarySwap_eq_swap, finitarySwap_apply_right]

lemma swap_apply_of_ne_of_ne {a b c : A} (ha : c ≠ a) (hb : c ≠ b) :
    (swap a b : Equiv.Perm A) c = c := by
  classical rw [← finitarySwap_eq_swap, finitarySwap_apply_of_ne_of_ne ha hb]

@[simp]
lemma swap_self (a : A) : swap a a = 1 := by
  classical rw [← finitarySwap_eq_swap, finitarySwap_self]

lemma swap_comm (a b : A) : swap a b = swap b a := by
  classical rw [← finitarySwap_eq_swap, ← finitarySwap_eq_swap, finitarySwap_comm]

@[simp]
lemma swap_mul_self (a b : A) : swap a b * swap a b = 1 := by
  classical rw [← finitarySwap_eq_swap, finitarySwap_mul_self]

@[simp]
lemma swap_inv (a b : A) : (swap a b)⁻¹ = swap a b := by
  classical rw [← finitarySwap_eq_swap, finitarySwap_inv]

/-- Conjugating the transposition `swap a b` by `π` yields `swap (π a) (π b)`. -/
@[simp]
theorem conj_swap (π : ↥(Equiv.Perm.finitary A)) (a b : A) :
    π * swap a b * π⁻¹ = swap ((π : Equiv.Perm A) a) ((π : Equiv.Perm A) b) := by
  classical simpa [finitarySwap_eq_swap] using conj_finitarySwap π a b

/-- The moved set of `swap a b` is contained in `{a, b}`. -/
theorem movedSet_swap_subset (a b : A) : movedSet (swap a b) ⊆ {a, b} := by
  classical simpa [finitarySwap_eq_swap] using movedSet_finitarySwap_subset a b

/-- Three-transposition identity: whenever `a ≠ b` and `b ≠ c`, conjugating `swap b c` by `swap a c`
produces `swap a b`. -/
theorem swap_mul_swap_mul_swap {a b c : A} (hab : a ≠ b) (hbc : b ≠ c) :
    swap a c * swap b c * swap a c = swap a b := by
  have h := conj_swap (swap a c) b c
  rw [swap_inv, swap_apply_right, swap_apply_of_ne_of_ne hab.symm hbc] at h
  exact h.trans (swap_comm b a)

end MovedSetAndSwaps

/-! ### Pointwise stabilizers, finite support, nominal sets, and least support -/

section SupportAndNominalSet

variable {A : Type u} {X : Type v} [MulAction ↥(Equiv.Perm.finitary A) X]

/-- Pointwise stabilizer subgroup in `Equiv.Perm.finitary A` fixing every atom of `B : Set A`. -/
@[expose]
def pfix (B : Set A) : Subgroup ↥(Equiv.Perm.finitary A) where
  carrier := {π | ∀ a ∈ B, (π : Equiv.Perm A) a = a}
  one_mem' _ _ := rfl
  mul_mem' {π σ} hπ hσ a ha := by simp [hσ a ha, hπ a ha]
  inv_mem' {π} hπ a ha := by
    simpa [Equiv.Perm.inv_def] using congrArg (π : Equiv.Perm A).symm (hπ a ha).symm

@[grind =]
lemma mem_pfix_iff {B : Set A} {π : ↥(Equiv.Perm.finitary A)} :
    π ∈ pfix B ↔ ∀ a ∈ B, (π : Equiv.Perm A) a = a := Iff.rfl

@[simp]
lemma pfix_empty : pfix (∅ : Set A) = ⊤ := by ext π; simp [mem_pfix_iff]

/-- Larger atom sets have smaller pointwise stabilizer subgroups. -/
theorem pfix_anti : Antitone (pfix (A := A)) := fun _ _ hsub _ hπ a ha ↦ hπ a (hsub ha)

/-- A finitary permutation fixes `B` pointwise if and only if its moved set is disjoint from `B`. -/
theorem disjoint_movedSet_iff_mem_pfix {B : Set A} {π : ↥(Equiv.Perm.finitary A)} :
    Disjoint (movedSet π) B ↔ π ∈ pfix B := by
  rw [Set.disjoint_left]
  simp only [mem_movedSet, mem_pfix_iff]
  exact ⟨fun h a ha ↦ by_contra fun hne ↦ h hne ha, fun h a hne ha ↦ hne (h a ha)⟩

lemma swap_mem_pfix {B : Set A} {a b : A} (ha : a ∉ B) (hb : b ∉ B) : swap a b ∈ pfix B :=
  fun _ hc ↦ swap_apply_of_ne_of_ne (fun h ↦ ha (h ▸ hc)) (fun h ↦ hb (h ▸ hc))

lemma finitarySwap_mem_pfix [DecidableEq A] {B : Set A} {a b : A} (ha : a ∉ B) (hb : b ∉ B) :
    finitarySwap a b ∈ pfix B := finitarySwap_eq_swap a b ▸ swap_mem_pfix ha hb

/-- A subset `B : Set A` supports `x : X` if every finitary permutation fixing `B` pointwise
leaves `x` invariant. -/
@[expose]
def Supports (B : Set A) (x : X) : Prop := ∀ π ∈ pfix B, π • x = x

lemma supports_def (B : Set A) (x : X) : Supports B x ↔ ∀ π ∈ pfix B, π • x = x := Iff.rfl

/-- Monotonicity of supporting sets under inclusion. -/
theorem Supports.mono {B₁ B₂ : Set A} {x : X} (hB : Supports B₁ x) (hsub : B₁ ⊆ B₂) :
    Supports B₂ x := fun π hπ ↦ hB π (pfix_anti hsub hπ)

/-- If `B` supports `x` and `π, σ` agree pointwise on `B`, then `π • x = σ • x`. -/
theorem Supports.smul_eq_of_eqOn {B : Set A} {x : X} (hB : Supports B x)
    {π σ : ↥(Equiv.Perm.finitary A)}
    (heq : ∀ a ∈ B, (π : Equiv.Perm A) a = (σ : Equiv.Perm A) a) : π • x = σ • x := by
  have hmem : π⁻¹ * σ ∈ pfix B := fun a ha ↦ by
    simpa [Equiv.Perm.inv_def] using congrArg (π : Equiv.Perm A).symm (heq a ha).symm
  calc
    π • x = π • ((π⁻¹ * σ) • x) := by rw [hB (π⁻¹ * σ) hmem]
    _ = σ • x := by rw [← mul_smul, mul_inv_cancel_left]

lemma Supports.swap_smul_eq {B : Set A} {x : X} (hB : Supports B x) {a b : A}
    (ha : a ∉ B) (hb : b ∉ B) : swap a b • x = x := hB (swap a b) (swap_mem_pfix ha hb)

/-- Equivariance of support: if `B` supports `x`, then `π '' B` supports `π • x`. -/
theorem Supports.smul {B : Set A} {x : X} (hB : Supports B x) (π : ↥(Equiv.Perm.finitary A)) :
    Supports ((π : Equiv.Perm A) '' B) (π • x) := by
  intro σ hσ
  have hconj : π⁻¹ * σ * π ∈ pfix B := fun a ha ↦ by
    have hfix := hσ ((π : Equiv.Perm A) a) ⟨a, ha, rfl⟩
    simpa [Equiv.Perm.inv_def] using congrArg (π : Equiv.Perm A).symm hfix
  have hmul : σ * π = π * (π⁻¹ * σ * π) := by simp [← mul_assoc]
  rw [← mul_smul, hmul, mul_smul, hB _ hconj]

private lemma swap_smul_eq_of_notMem_inter [Infinite A] {B₁ B₂ : Set A} {x : X}
    (h₁ : B₁.Finite) (h₂ : B₂.Finite) (hs₁ : Supports B₁ x) (hs₂ : Supports B₂ x)
    {u v : A} (hu : u ∉ B₁ ∩ B₂) (hv : v ∉ B₁ ∩ B₂) : swap u v • x = x := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  have hfin : (B₁ ∪ B₂ ∪ {u, v}).Finite := (h₁.union h₂).union (({u, v} : Set A).toFinite)
  obtain ⟨w, -, hw⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ hfin
  have hw₁ : w ∉ B₁ := fun h ↦ hw (Or.inl (Or.inl h))
  have hw₂ : w ∉ B₂ := fun h ↦ hw (Or.inl (Or.inr h))
  have hvw : v ≠ w := fun h ↦ hw (Or.inr (Or.inr h.symm))
  have huw : u ≠ w := fun h ↦ hw (Or.inr (Or.inl h.symm))
  by_cases hu₁ : u ∈ B₁
  · have hu₂ : u ∉ B₂ := fun h ↦ hu ⟨hu₁, h⟩
    by_cases hv₁ : v ∈ B₁
    · exact hs₂.swap_smul_eq hu₂ (fun h ↦ hv ⟨hv₁, h⟩)
    · rw [← swap_mul_swap_mul_swap huv hvw, mul_smul, mul_smul,
        hs₂.swap_smul_eq hu₂ hw₂, hs₁.swap_smul_eq hv₁ hw₁, hs₂.swap_smul_eq hu₂ hw₂]
  · by_cases hv₁ : v ∈ B₁
    · have hv₂ : v ∉ B₂ := fun h ↦ hv ⟨hv₁, h⟩
      rw [swap_comm, ← swap_mul_swap_mul_swap huv.symm huw, mul_smul, mul_smul,
        hs₂.swap_smul_eq hv₂ hw₂, hs₁.swap_smul_eq hu₁ hw₁, hs₂.swap_smul_eq hv₂ hw₂]
    · exact hs₁.swap_smul_eq hu₁ hv₁

/-- Over an infinite atom type `A`, the intersection of two finite supporting sets of `x` again
supports `x`. -/
theorem Supports.inter_of_finite [Infinite A] {B₁ B₂ : Set A} {x : X}
    (h₁ : B₁.Finite) (h₂ : B₂.Finite) (hs₁ : Supports B₁ x) (hs₂ : Supports B₂ x) :
    Supports (B₁ ∩ B₂) x := by
  suffices ∀ n (π : ↥(Equiv.Perm.finitary A)),
      (movedSet π).ncard = n → π ∈ pfix (B₁ ∩ B₂) → π • x = x from
    fun π hπ ↦ this (movedSet π).ncard π rfl hπ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro π hn hπ
    rcases (movedSet π).eq_empty_or_nonempty with hemp | ⟨u, hu⟩
    · rw [movedSet_eq_empty_iff.mp hemp, one_smul]
    · set v : A := (π : Equiv.Perm A) u
      have huv : v ≠ u := hu
      have hu_not : u ∉ B₁ ∩ B₂ := fun h ↦ huv (hπ u h)
      have hv_not : v ∉ B₁ ∩ B₂ := fun h ↦ huv ((π : Equiv.Perm A).injective (hπ v h))
      have hswap : swap u v • x = x := swap_smul_eq_of_notMem_inter h₁ h₂ hs₁ hs₂ hu_not hv_not
      let π' : ↥(Equiv.Perm.finitary A) := swap u v * π
      have hπ'_pfix : π' ∈ pfix (B₁ ∩ B₂) := fun a ha ↦ by
        change (swap u v : Equiv.Perm A) ((π : Equiv.Perm A) a) = a
        rw [hπ a ha, swap_apply_of_ne_of_ne
          (by rintro rfl; exact hu_not ha) (by rintro rfl; exact hv_not ha)]
      have hssub : movedSet π' ⊂ movedSet π := by
        refine (Set.ssubset_iff_of_subset ?_).mpr ⟨u, hu, by simp [π', v]⟩
        intro c hc
        by_contra hc_fix
        rw [mem_movedSet, not_not] at hc_fix
        have hsc : (swap u v : Equiv.Perm A) c ≠ c := by
          simpa [π', Subgroup.coe_mul, hc_fix] using hc
        rcases movedSet_swap_subset u v hsc with rfl | rfl
        · exact huv hc_fix
        · exact huv ((π : Equiv.Perm A).injective hc_fix)
      have hlt : (movedSet π').ncard < n := hn ▸ Set.ncard_lt_ncard hssub (movedSet_finite π)
      have hdecomp : π = swap u v * π' := by simp [π', ← mul_assoc]
      rw [hdecomp, mul_smul, ih _ hlt π' rfl hπ'_pfix, hswap]

end SupportAndNominalSet

/-- A nominal set over an atom type `A` is a type `X` with a left action of the finitary symmetric
group `Equiv.Perm.finitary A` such that every element admits a finite supporting set of atoms. -/
class NominalSet (A : Type u) (X : Type v) [MulAction ↥(Equiv.Perm.finitary A) X] : Prop where
  /-- Every element of a nominal set has at least one finite supporting subset of atoms. -/
  exists_finite_supports (x : X) : ∃ B : Set A, B.Finite ∧ Supports B x

/-- The support `supp A x` of `x : X`, defined as the intersection of all finite subsets of `A`
supporting `x`. -/
@[expose]
def supp (A : Type u) {X : Type v} [MulAction ↥(Equiv.Perm.finitary A) X] (x : X) : Set A :=
  ⋂₀ {B : Set A | B.Finite ∧ Supports B x}

section LeastSupport

variable {A : Type u} {X : Type v} [MulAction ↥(Equiv.Perm.finitary A) X]

lemma supp_def (x : X) : supp A x = ⋂₀ {B : Set A | B.Finite ∧ Supports B x} := rfl

/-- Every finite supporting set of `x` contains `supp A x`. -/
theorem supp_subset_of_supports {B : Set A} {x : X} (hB : B.Finite) (hs : Supports B x) :
    supp A x ⊆ B := Set.sInter_subset_of_mem ⟨hB, hs⟩

/-- In any nominal set, `supp A x` is a finite subset of `A`. -/
theorem supp_finite [NominalSet A X] (x : X) : (supp A x).Finite := by
  obtain ⟨B, hB, hs⟩ := NominalSet.exists_finite_supports (A := A) x
  exact hB.subset (supp_subset_of_supports hB hs)

/-- Over an infinite atom type `A`, `supp A x` itself supports `x` (making `supp A x` the unique
least finite support of `x`). -/
theorem supp_supports [Infinite A] [NominalSet A X] (x : X) : Supports (supp A x) x := by
  obtain ⟨B₀, hB₀, hs₀⟩ := NominalSet.exists_finite_supports (A := A) x
  suffices ∀ n (B : Set A), B.Finite → Supports B x → B.ncard = n → Supports (supp A x) x from
    this B₀.ncard B₀ hB₀ hs₀ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hB hsB hn
    by_cases hmin : ∀ C : Set A, C.Finite → Supports C x → B ⊆ C
    · exact hsB.mono (Set.subset_sInter fun C ⟨hC, hsC⟩ ↦ hmin C hC hsC)
    · push Not at hmin
      obtain ⟨C, hC, hsC, hnot⟩ := hmin
      have hssub : B ∩ C ⊂ B :=
        ⟨Set.inter_subset_left, fun h ↦ hnot (h.trans Set.inter_subset_right)⟩
      exact ih _ (hn ▸ Set.ncard_lt_ncard hssub hB) (B ∩ C)
        (hB.inter_of_left C) (hsB.inter_of_finite hB hC hsC) rfl

/-- Characterization of finite supporting sets: a finite subset `B ⊆ A` supports `x` if and only if
`supp A x ⊆ B`. -/
theorem supports_iff_supp_subset [Infinite A] [NominalSet A X] {B : Set A} {x : X}
    (hB : B.Finite) : Supports B x ↔ supp A x ⊆ B :=
  ⟨supp_subset_of_supports hB, (supp_supports x).mono⟩

end LeastSupport

/-- `Finset` packaging of `supp A x` in any nominal set. -/
@[expose]
noncomputable def suppFinset (A : Type u) {X : Type v}
    [MulAction ↥(Equiv.Perm.finitary A) X] [NominalSet A X] (x : X) : Finset A :=
  (supp_finite (A := A) x).toFinset

section SuppAndSwapCharacterization

variable {A : Type u} {X : Type v} [MulAction ↥(Equiv.Perm.finitary A) X]

@[simp]
lemma coe_suppFinset [NominalSet A X] (x : X) :
    ((suppFinset A x : Finset A) : Set A) = supp A x := (supp_finite (A := A) x).coe_toFinset

@[simp]
lemma mem_suppFinset [NominalSet A X] {a : A} {x : X} :
    a ∈ suppFinset A x ↔ a ∈ supp A x := (supp_finite (A := A) x).mem_toFinset

/-- Two finitary permutations agreeing pointwise on `supp A x` act identically on `x`. -/
theorem smul_eq_of_eqOn_supp [Infinite A] [NominalSet A X]
    {π σ : ↥(Equiv.Perm.finitary A)} {x : X}
    (h : ∀ a ∈ supp A x, (π : Equiv.Perm A) a = (σ : Equiv.Perm A) a) : π • x = σ • x :=
  (supp_supports x).smul_eq_of_eqOn h

/-- Any finitary permutation whose moved set is disjoint from `supp A x` fixes `x`. -/
theorem smul_eq_of_disjoint_supp [Infinite A] [NominalSet A X]
    {π : ↥(Equiv.Perm.finitary A)} {x : X} (h : Disjoint (movedSet π) (supp A x)) : π • x = x :=
  supp_supports x π (disjoint_movedSet_iff_mem_pfix.mp h)

/-- Swapping two atoms outside `supp A x` leaves `x` fixed. -/
theorem swap_smul_eq_of_notMem_supp [Infinite A] [NominalSet A X] {a b : A} {x : X}
    (ha : a ∉ supp A x) (hb : b ∉ supp A x) : swap a b • x = x :=
  (supp_supports x).swap_smul_eq ha hb

/-- Equivariance of least finite support: `supp A (π • x) = π '' supp A x`. -/
@[simp]
theorem supp_smul [Infinite A] [NominalSet A X] (π : ↥(Equiv.Perm.finitary A)) (x : X) :
    supp A (π • x) = (π : Equiv.Perm A) '' supp A x := by
  have hsub : ∀ (σ : ↥(Equiv.Perm.finitary A)) (y : X),
      supp A (σ • y) ⊆ (σ : Equiv.Perm A) '' supp A y :=
    fun σ y ↦ supp_subset_of_supports ((supp_finite y).image _) ((supp_supports y).smul σ)
  refine Set.Subset.antisymm (hsub π x) ?_
  calc
    (π : Equiv.Perm A) '' supp A x = (π : Equiv.Perm A) '' supp A (π⁻¹ • (π • x)) := by
      rw [inv_smul_smul]
    _ ⊆ (π : Equiv.Perm A) '' ((π⁻¹ : Equiv.Perm A) '' supp A (π • x)) :=
      Set.image_mono (hsub π⁻¹ (π • x))
    _ = supp A (π • x) := by ext a; simp [Equiv.Perm.inv_def]

lemma mem_supp_smul_iff [Infinite A] [NominalSet A X] (π : ↥(Equiv.Perm.finitary A)) (x : X)
    (a : A) : (π : Equiv.Perm A) a ∈ supp A (π • x) ↔ a ∈ supp A x := by
  rw [supp_smul]
  exact (π : Equiv.Perm A).injective.mem_set_image

/-- Every element of a nominal set over an infinite atom type possesses a fresh atom outside its
support. -/
theorem exists_notMem_supp [Infinite A] [NominalSet A X] (x : X) : ∃ a : A, a ∉ supp A x := by
  obtain ⟨a, -, ha⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ (supp_finite (A := A) x)
  exact ⟨a, ha⟩

/-! ### Swap characterization of support -/

/-- Intrinsic transposition characterization of support membership: `a ∈ supp A x` if and only if
only finitely many atoms `c` satisfy `swap a c • x = x`. -/
theorem mem_supp_iff_finite_fix_swap [Infinite A] [NominalSet A X] (a : A) (x : X) :
    a ∈ supp A x ↔ {c : A | swap a c • x = x}.Finite := by
  set S : Set A := {c : A | swap a c • x = x}
  constructor
  · intro ha
    by_contra hinf
    have hSinf : S.Infinite := hinf
    have hsupp_diff : Supports (supp A x \ {a}) x := by
      intro π hπ
      set b : A := (π : Equiv.Perm A) a
      rcases eq_or_ne b a with hba | hba
      · exact supp_supports x π fun d hd ↦ by
          rcases eq_or_ne d a with rfl | hda
          · exact hba
          · exact hπ d ⟨hd, hda⟩
      · have hb_not : b ∉ supp A x := fun hb ↦
          hba ((π : Equiv.Perm A).injective (hπ b ⟨hb, hba⟩))
        have heq_on : ∀ d ∈ supp A x, (π : Equiv.Perm A) d = (swap a b : Equiv.Perm A) d := by
          intro d hd
          rcases eq_or_ne d a with rfl | hda
          · simp [b]
          · rw [hπ d ⟨hd, hda⟩, swap_apply_of_ne_of_ne hda (by rintro rfl; exact hb_not hd)]
        rw [smul_eq_of_eqOn_supp heq_on]
        have hfin : (supp A x ∪ {a, b}).Finite :=
          (supp_finite x).union (({a, b} : Set A).toFinite)
        obtain ⟨c, hcS, hc_not⟩ := (hSinf.sdiff hfin).nonempty
        have hc_supp : c ∉ supp A x := fun h ↦ hc_not (Or.inl h)
        have hbc : b ≠ c := fun h ↦ hc_not (Or.inr (Or.inr h.symm))
        rw [← swap_mul_swap_mul_swap hba.symm hbc, mul_smul, mul_smul, hcS,
          swap_smul_eq_of_notMem_supp hb_not hc_supp, hcS]
    exact (supp_subset_of_supports ((supp_finite x).sdiff) hsupp_diff ha).2 rfl
  · intro hfin
    by_contra ha
    have hcompl_sub : Sᶜ ⊆ supp A x := fun c hc ↦ by
      by_contra hc_supp
      exact hc (swap_smul_eq_of_notMem_supp ha hc_supp)
    have huniv : (Set.univ : Set A).Finite :=
      S.union_compl_self ▸ hfin.union ((supp_finite x).subset hcompl_sub)
    exact Set.infinite_univ huniv

/-- Dual transposition characterization of freshness: `a ∉ supp A x` if and only if only finitely
many atoms `c` satisfy `swap a c • x ≠ x`. -/
theorem notMem_supp_iff_finite_not_fix_swap [Infinite A] [NominalSet A X] (a : A) (x : X) :
    a ∉ supp A x ↔ {c : A | swap a c • x ≠ x}.Finite := by
  refine ⟨fun ha ↦ (supp_finite x).subset fun c hc ↦ ?_, fun hfin ha ↦ ?_⟩
  · by_contra hc_supp
    exact hc (swap_smul_eq_of_notMem_supp ha hc_supp)
  · have hfix := (mem_supp_iff_finite_fix_swap a x).mp ha
    refine Set.infinite_univ ((hfix.union hfin).subset fun c _ ↦ ?_)
    by_cases h : swap a c • x = x
    · exact Or.inl h
    · exact Or.inr h

/-- Computable-swap form of `mem_supp_iff_finite_fix_swap` under `[DecidableEq A]`. -/
theorem mem_supp_iff_finite_fix_finitarySwap [DecidableEq A] [Infinite A] [NominalSet A X]
    (a : A) (x : X) : a ∈ supp A x ↔ {c : A | finitarySwap a c • x = x}.Finite := by
  simpa [finitarySwap_eq_swap] using mem_supp_iff_finite_fix_swap a x

/-- Computable-swap form of `notMem_supp_iff_finite_not_fix_swap` under `[DecidableEq A]`. -/
theorem notMem_supp_iff_finite_not_fix_finitarySwap [DecidableEq A] [Infinite A] [NominalSet A X]
    (a : A) (x : X) : a ∉ supp A x ↔ {c : A | finitarySwap a c • x ≠ x}.Finite := by
  simpa [finitarySwap_eq_swap] using notMem_supp_iff_finite_not_fix_swap a x

end SuppAndSwapCharacterization

/-! ### Equivariant maps and canonical nominal set constructions -/

/-- A function `f : X → Y` between `Equiv.Perm.finitary A`-sets is equivariant if it commutes with
the action of every finitary atom permutation. -/
@[expose]
def IsEquivariant (A : Type u) {X : Type v} {Y : Type w}
    [MulAction ↥(Equiv.Perm.finitary A) X] [MulAction ↥(Equiv.Perm.finitary A) Y]
    (f : X → Y) : Prop :=
  ∀ (π : ↥(Equiv.Perm.finitary A)) (x : X), f (π • x) = π • f x

section EquivariantAndProd

variable {A : Type u} {X : Type v} {Y : Type w}
  [MulAction ↥(Equiv.Perm.finitary A) X] [MulAction ↥(Equiv.Perm.finitary A) Y]

lemma isEquivariant_def (f : X → Y) :
    IsEquivariant A f ↔ ∀ (π : ↥(Equiv.Perm.finitary A)) (x : X), f (π • x) = π • f x := Iff.rfl

lemma IsEquivariant.id : IsEquivariant A (id : X → X) := fun _ _ ↦ rfl

lemma IsEquivariant.comp {Z : Type*} [MulAction ↥(Equiv.Perm.finitary A) Z]
    {g : Y → Z} {f : X → Y} (hg : IsEquivariant A g) (hf : IsEquivariant A f) :
    IsEquivariant A (g ∘ f) :=
  fun π x ↦ (congrArg g (hf π x)).trans (hg π (f x))

/-- Equivariant maps preserve supporting sets of atoms. -/
theorem IsEquivariant.supports {f : X → Y} (hf : IsEquivariant A f) {B : Set A} {x : X}
    (hB : Supports B x) : Supports B (f x) :=
  fun π hπ ↦ (hf π x).symm.trans (congrArg f (hB π hπ))

/-- Equivariant maps cannot introduce new atoms into the least finite support:
`supp A (f x) ⊆ supp A x`. -/
theorem IsEquivariant.supp_subset [Infinite A] [NominalSet A X]
    {f : X → Y} (hf : IsEquivariant A f) (x : X) : supp A (f x) ⊆ supp A x :=
  supp_subset_of_supports (supp_finite x) (hf.supports (supp_supports x))

/-- The Cartesian product of two nominal sets is a nominal set under coordinatewise action. -/
instance instNominalSetProd [NominalSet A X] [NominalSet A Y] : NominalSet A (X × Y) where
  exists_finite_supports p := by
    obtain ⟨B₁, hB₁, hs₁⟩ := NominalSet.exists_finite_supports (A := A) p.1
    obtain ⟨B₂, hB₂, hs₂⟩ := NominalSet.exists_finite_supports (A := A) p.2
    exact ⟨B₁ ∪ B₂, hB₁.union hB₂, fun π hπ ↦ Prod.ext
      (hs₁.mono Set.subset_union_left π hπ) (hs₂.mono Set.subset_union_right π hπ)⟩

/-- Over an infinite atom type `A`, the support of a pair `(x, y)` is `supp A x ∪ supp A y`. -/
@[simp]
theorem supp_prod [Infinite A] [NominalSet A X] [NominalSet A Y] (p : X × Y) :
    supp A p = supp A p.1 ∪ supp A p.2 := by
  have hfst : IsEquivariant A (Prod.fst : X × Y → X) := fun _ _ ↦ rfl
  have hsnd : IsEquivariant A (Prod.snd : X × Y → Y) := fun _ _ ↦ rfl
  refine Set.Subset.antisymm ?_ (Set.union_subset (hfst.supp_subset p) (hsnd.supp_subset p))
  refine supp_subset_of_supports ((supp_finite p.1).union (supp_finite p.2)) (fun π hπ ↦ ?_)
  exact Prod.ext ((supp_supports p.1).mono Set.subset_union_left π hπ)
    ((supp_supports p.2).mono Set.subset_union_right π hπ)

end EquivariantAndProd

section AtomCarrierInstances

variable {A : Type u}

/-- The atom type `A` itself is a nominal set under evaluation of finitary permutations. -/
instance instNominalSetAtom : NominalSet A A where
  exists_finite_supports a := ⟨{a}, Set.finite_singleton a, fun _ hπ ↦ hπ a rfl⟩

/-- Over an infinite atom type `A`, the support of an atom `a : A` is the singleton `{a}`. -/
@[simp]
theorem supp_atom [Infinite A] (a : A) : supp A a = {a} := by
  have hsub : supp A a ⊆ {a} :=
    supp_subset_of_supports (Set.finite_singleton a) (fun _ hπ ↦ hπ a rfl)
  refine Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr ?_)
  by_contra ha
  obtain ⟨b, hba⟩ := exists_ne a
  have hfix : swap a b • a = a := swap_smul_eq_of_notMem_supp ha (fun hb ↦ hba (hsub hb))
  exact hba (by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix)

/-- Trivial action of `Equiv.Perm.finitary A` on `PUnit`. -/
scoped instance instMulActionFinitaryPUnit :
    MulAction ↥(Equiv.Perm.finitary A) PUnit.{v + 1} where
  smul _ u := u
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- `PUnit` equipped with the trivial finitary permutation action is a discrete nominal set. -/
instance instNominalSetPUnit : NominalSet A PUnit.{v + 1} where
  exists_finite_supports _ := ⟨∅, Set.finite_empty, fun _ _ ↦ rfl⟩

@[simp]
theorem supp_punit (u : PUnit.{v + 1}) : supp A u = ∅ :=
  Set.Subset.antisymm
    (supp_subset_of_supports Set.finite_empty (fun _ _ ↦ rfl)) (Set.empty_subset _)

/-- Pointwise image scalar action of `Equiv.Perm.finitary A` on finite subsets `Finset A`. -/
scoped instance instSMulFinitaryFinset : SMul ↥(Equiv.Perm.finitary A) (Finset A) where
  smul π s := s.map (π : Equiv.Perm A).toEmbedding

/-- Pointwise image group action of `Equiv.Perm.finitary A` on finite subsets `Finset A`. -/
scoped instance instMulActionFinitaryFinset : MulAction ↥(Equiv.Perm.finitary A) (Finset A) where
  one_smul s := by
    ext a
    change a ∈ s.map ((1 : ↥(Equiv.Perm.finitary A)) : Equiv.Perm A).toEmbedding ↔ a ∈ s
    simp [← Equiv.Perm.inv_def]
  mul_smul π σ s := by
    ext a
    change a ∈ s.map ((π * σ : ↥(Equiv.Perm.finitary A)) : Equiv.Perm A).toEmbedding ↔
      a ∈ (s.map (σ : Equiv.Perm A).toEmbedding).map (π : Equiv.Perm A).toEmbedding
    simp [← Equiv.Perm.inv_def]

@[simp]
lemma mem_smul_finset_iff (π : ↥(Equiv.Perm.finitary A)) (s : Finset A) (a : A) :
    (π : Equiv.Perm A) a ∈ π • s ↔ a ∈ s := by
  change (π : Equiv.Perm A) a ∈ s.map (π : Equiv.Perm A).toEmbedding ↔ a ∈ s
  simp

private lemma supports_finset_coe (s : Finset A) : Supports (s : Set A) s := fun π hπ ↦ by
  ext a
  change a ∈ s.map (π : Equiv.Perm A).toEmbedding ↔ a ∈ s
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨?_, fun ha ↦ ⟨a, ha, hπ a ha⟩⟩
  rintro ⟨b, hb, rfl⟩
  rwa [hπ b hb]

/-- Finite subsets of atoms `Finset A` form a nominal set under direct image. -/
instance instNominalSetFinset : NominalSet A (Finset A) where
  exists_finite_supports s := ⟨(s : Set A), s.finite_toSet, supports_finset_coe s⟩

/-- Over an infinite atom type `A`, the support of `s : Finset A` is `(s : Set A)`. -/
@[simp]
theorem supp_finset [Infinite A] (s : Finset A) : supp A s = (s : Set A) := by
  refine Set.Subset.antisymm
    (supp_subset_of_supports s.finite_toSet (supports_finset_coe s)) (fun a ha ↦ ?_)
  by_contra ha_supp
  obtain ⟨b, -, hb⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ
    (s.finite_toSet.union (supp_finite s))
  have hb_s : b ∉ s := fun h ↦ hb (Or.inl h)
  have hb_supp : b ∉ supp A s := fun h ↦ hb (Or.inr h)
  have hmem : (swap a b : Equiv.Perm A) a ∈ swap a b • s :=
    (mem_smul_finset_iff (swap a b) s a).mpr ha
  rw [swap_apply_left, swap_smul_eq_of_notMem_supp ha_supp hb_supp] at hmem
  exact hb_s hmem

/-- A duplicate-free finite word of pairwise distinct atoms (`A^{*#}`). -/
@[ext]
structure AtomWord (A : Type u) where
  /-- Underlying list of pairwise distinct atoms. -/
  toList : List A
  /-- Proof that `toList` contains no duplicate atoms. -/
  nodup : toList.Nodup

/-- The empty word inhabits `AtomWord A`. -/
instance AtomWord.instInhabited : Inhabited (AtomWord A) :=
  ⟨⟨[], List.nodup_nil⟩⟩

/-- Pointwise permutation scalar action on duplicate-free atom words `AtomWord A`. -/
instance instSMulAtomWord : SMul ↥(Equiv.Perm.finitary A) (AtomWord A) where
  smul π w := ⟨w.toList.map (π : Equiv.Perm A), w.nodup.map (π : Equiv.Perm A).injective⟩

@[simp]
lemma AtomWord.toList_smul (π : ↥(Equiv.Perm.finitary A)) (w : AtomWord A) :
    (π • w).toList = w.toList.map (π : Equiv.Perm A) := rfl

/-- Pointwise permutation group action on duplicate-free atom words `AtomWord A`. -/
instance instMulActionAtomWord : MulAction ↥(Equiv.Perm.finitary A) (AtomWord A) where
  one_smul w := AtomWord.ext (by simp)
  mul_smul π σ w := AtomWord.ext (by simp [List.map_map, Function.comp_def])

private lemma supports_atomWord_setOf (w : AtomWord A) :
    Supports {a : A | a ∈ w.toList} w := fun π hπ ↦
  AtomWord.ext (by simpa using List.map_congr_left (g := id) fun a ha ↦ hπ a ha)

/-- Duplicate-free finite words of atoms `AtomWord A` form a nominal set. -/
instance instNominalSetAtomWord : NominalSet A (AtomWord A) where
  exists_finite_supports w :=
    ⟨{a : A | a ∈ w.toList}, w.toList.finite_toSet, supports_atomWord_setOf w⟩

/-- Over an infinite atom type `A`, the support of `w : AtomWord A` is `{a | a ∈ w.toList}`. -/
@[simp]
theorem supp_atomWord [Infinite A] (w : AtomWord A) : supp A w = {a : A | a ∈ w.toList} := by
  refine Set.Subset.antisymm
    (supp_subset_of_supports w.toList.finite_toSet (supports_atomWord_setOf w)) (fun a ha ↦ ?_)
  by_contra ha_supp
  obtain ⟨b, -, hb⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ
    (w.toList.finite_toSet.union (supp_finite w))
  have hb_w : b ∉ w.toList := fun h ↦ hb (Or.inl h)
  have hb_supp : b ∉ supp A w := fun h ↦ hb (Or.inr h)
  have hfix : (swap a b • w).toList = w.toList :=
    congrArg AtomWord.toList (swap_smul_eq_of_notMem_supp ha_supp hb_supp)
  have hmem : (swap a b : Equiv.Perm A) a ∈ (swap a b • w).toList := List.mem_map_of_mem ha
  rw [swap_apply_left, hfix] at hmem
  exact hb_w hmem

end AtomCarrierInstances

/-! ### Equivariant equivalence relations and quotient nominal sets -/

/-- An equivariant equivalence relation on a `Equiv.Perm.finitary A`-set `X`: a `Setoid X` whose
relation is preserved by every finitary atom permutation. -/
structure EquivariantSetoid (A : Type u) (X : Type v)
    [MulAction ↥(Equiv.Perm.finitary A) X] extends Setoid X where
  /-- Construct an `EquivariantSetoid` from an underlying `Setoid` and equivariance proof. -/
  ofSetoid ::
  /-- Equivariance of the equivalence relation under finitary atom permutations. -/
  smul_rel : ∀ (π : ↥(Equiv.Perm.finitary A)) {x y : X}, r x y → r (π • x) (π • y)

section EquivariantQuotient

variable {A : Type u} {X : Type v} [MulAction ↥(Equiv.Perm.finitary A) X]

namespace EquivariantSetoid

/-- Equality on `X` is an equivariant equivalence relation, inhabiting `EquivariantSetoid A X`. -/
instance instInhabited : Inhabited (EquivariantSetoid A X) :=
  ⟨{ r := Eq, iseqv := eq_equivalence, smul_rel := fun π _ _ h ↦ congrArg (π • ·) h }⟩

/-- Quotient carrier associated with an equivariant equivalence relation `s`. -/
@[expose]
def Quotient (s : EquivariantSetoid A X) : Type v := _root_.Quotient s.toSetoid

/-- Canonical projection onto `s.Quotient`. -/
@[expose]
def mk (s : EquivariantSetoid A X) (x : X) : s.Quotient := _root_.Quotient.mk s.toSetoid x

/-- `s.Quotient` is inhabited whenever `X` is inhabited. -/
instance instInhabitedQuotient [Inhabited X] (s : EquivariantSetoid A X) :
    Inhabited s.Quotient := ⟨s.mk default⟩

@[simp]
theorem mk_eq_mk_iff (s : EquivariantSetoid A X) {x y : X} : s.mk x = s.mk y ↔ s.r x y :=
  _root_.Quotient.eq

theorem mk_surjective (s : EquivariantSetoid A X) : Function.Surjective s.mk :=
  _root_.Quotient.mk_surjective

@[elab_as_elim]
theorem ind (s : EquivariantSetoid A X) {motive : s.Quotient → Prop}
    (h : ∀ x, motive (s.mk x)) (q : s.Quotient) : motive q :=
  _root_.Quotient.ind h q

/-- Universal descent of maps constant on `s`-equivalence classes to `s.Quotient`. -/
@[expose]
def lift (s : EquivariantSetoid A X) {Z : Type w} (f : X → Z)
    (hf : ∀ a b, s.r a b → f a = f b) : s.Quotient → Z :=
  _root_.Quotient.lift f hf

@[simp]
lemma lift_mk (s : EquivariantSetoid A X) {Z : Type w} (f : X → Z)
    (hf : ∀ a b, s.r a b → f a = f b) (x : X) : s.lift f hf (s.mk x) = f x := rfl

/-- Induced action of `Equiv.Perm.finitary A` on `s.Quotient` via `π • s.mk x = s.mk (π • x)`. -/
instance instMulActionQuotient (s : EquivariantSetoid A X) :
    MulAction ↥(Equiv.Perm.finitary A) s.Quotient where
  smul π q := _root_.Quotient.map' (π • ·) (fun _ _ h ↦ s.smul_rel π h) q
  one_smul q := s.ind (fun x ↦ congrArg s.mk (one_smul _ x)) q
  mul_smul π σ q := s.ind (fun x ↦ congrArg s.mk (mul_smul π σ x)) q

@[simp]
lemma smul_mk (s : EquivariantSetoid A X) (π : ↥(Equiv.Perm.finitary A)) (x : X) :
    π • s.mk x = s.mk (π • x) := rfl

/-- The quotient projection `s.mk : X → s.Quotient` is equivariant. -/
theorem isEquivariant_mk (s : EquivariantSetoid A X) : IsEquivariant A s.mk :=
  fun π x ↦ (s.smul_mk π x).symm

/-- The quotient of a nominal set by an equivariant equivalence relation is a nominal set. -/
instance instNominalSetQuotient [NominalSet A X] (s : EquivariantSetoid A X) :
    NominalSet A s.Quotient where
  exists_finite_supports := s.ind fun x ↦ by
    obtain ⟨B, hB, hs⟩ := NominalSet.exists_finite_supports (A := A) x
    exact ⟨B, hB, s.isEquivariant_mk.supports hs⟩

/-- Support of an equivalence class in a quotient nominal set: for any equivariant equivalence
relation `s` on a nominal set `X` over an infinite atom type `A`, the support of `s.mk x` equals
the intersection of `supp A y` over all `y` equivalent to `x`. -/
theorem supp_mk [Infinite A] [NominalSet A X] (s : EquivariantSetoid A X) (x : X) :
    supp A (s.mk x) = ⋂ y ∈ {y : X | s.r y x}, supp A y := by
  refine Set.Subset.antisymm (Set.subset_iInter₂ fun y hyx ↦ ?_) (fun a ha ↦ ?_)
  · rw [← s.mk_eq_mk_iff.mpr hyx]
    exact s.isEquivariant_mk.supp_subset y
  · by_contra ha_mk
    obtain ⟨b, -, hb⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ
      ((supp_finite (A := A) x).union (supp_finite (A := A) (s.mk x)))
    have hb_x : b ∉ supp A x := fun h ↦ hb (Or.inl h)
    have hb_mk : b ∉ supp A (s.mk x) := fun h ↦ hb (Or.inr h)
    have hfix : swap a b • s.mk x = s.mk x := swap_smul_eq_of_notMem_supp ha_mk hb_mk
    rw [s.smul_mk] at hfix
    have ha_swapped : a ∈ supp A (swap a b • x) :=
      Set.mem_iInter₂.mp ha (swap a b • x) (s.mk_eq_mk_iff.mp hfix)
    have hiff := mem_supp_smul_iff (swap a b) x b
    rw [swap_apply_right] at hiff
    exact hb_x (hiff.mp ha_swapped)

end EquivariantSetoid

end EquivariantQuotient

end Nominal

end PaperLib
