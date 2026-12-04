module

public import PaperLib.Algebra.MonoidAction.Equation
public import Mathlib.GroupTheory.Finiteness

/-!
# Purity Hierarchy, Local Fixed Points, Injective Acts, and Gould's Diagram Criteria

This module develops the purity and injectivity hierarchy for monoid actions over a general scalar
monoid `S` (specializing directly to right `S`-acts `[MulAction Sᵐᵒᵖ A]` via `Sᵐᵒᵖ`):
`n`-absolutely pure acts (`MulAction.IsNAbsolutelyPure`), almost pure acts
(`MulAction.IsAlmostPure`), absolutely pure acts (`MulAction.IsAbsolutelyPure`), local fixed points
and local left zeros (`MulAction.HasLocalFixedPoints`, `MulAction.HasLocalLeftZeros`), injective
monoid acts (`MulAction.IsInjective`) with Skornjakov's monogenic/ideal-congruence Baer criteria
and the Skornjakov–Baer equational criterion, retract stability and relative finite-presentation
characterizations, Gould's weak-injectivity diagram criteria (`MulAction.FinitePresentationLE` and
the `n`-absolutely pure, almost pure, and absolutely pure diagram equivalences), and
domain-authentic witnesses separating injectivity, absolute purity, almost purity, and local left
zeros.

## Main declarations

- **Purity hierarchy**: `MulAction.IsNAbsolutelyPure`, `MulAction.IsAlmostPure`,
  `MulAction.IsAbsolutelyPure`, `MulAction.isNAbsolutelyPure_iff_fin`,
  `MulAction.IsNAbsolutelyPure.hasSolution_of_varCount_le`,
  `MulAction.IsNAbsolutelyPure.hasSolution_of_natCard_le`,
  `MulAction.isNAbsolutelyPure_iff_forall_varCount_le`, `MulAction.isAlmostPure_iff_fin_one`,
  `MulAction.isAlmostPure_iff_punit`, `MulAction.IsAbsolutelyPure.hasSolution_of_finite`,
  `MulAction.isAbsolutelyPure_iff_forall_finite`.
- **Local fixed points & left zeros**: `MulAction.HasLocalFixedPoints`,
  `MulAction.HasLocalLeftZeros`, `MulAction.HasLocalFixedPoints.hasSolution_of_constantFree`,
  `MulAction.IsAlmostPure.hasLocalFixedPoints`, `MulAction.IsAlmostPure.hasLocalLeftZeros`,
  `MulAction.HasLocalFixedPoints.exists_fixed_of_fg`,
  `MulAction.HasLocalLeftZeros.exists_fixed_of_fg`, `MulAction.exists_fixed_of_rightZero`,
  `MulAction.exists_rightFixed_of_leftZero`.
- **Injective monoid acts & Skornjakov–Baer criteria**: `MulAction.IsInjective`,
  `MulAction.isInjective_iff_monogenic_extension`, `MulAction.isInjective_iff_baer`,
  `MulAction.IsInjective.extension`, `MulAction.IsInjective.isRetractOf`,
  `MulAction.IsInjective.hasSolution_of_isConsistent`,
  `MulAction.isInjective_iff_forall_isConsistent_hasSolution`,
  `MulAction.IsInjective.isAbsolutelyPure`, `MulAction.IsInjective.pi`.
- **Retract stability & relative finite presentation**:
  `MulAction.HasLocalFixedPoints.of_isRetract`, `MulAction.IsNAbsolutelyPure.of_isRetract`,
  `MulAction.IsAlmostPure.of_isRetract`, `MulAction.IsAbsolutelyPure.of_isRetract`,
  `MulAction.IsInjective.of_isRetract`, `MulAction.IsAbsolutelyPure.isRetractOf_relativeFP`,
  `MulAction.isAbsolutelyPure_iff_retract_relativeFP`,
  `MulAction.isAbsolutelyPure_iff_retract_relativeFP_finite`.
- **Gould's weak-injectivity diagram criteria**: `MulAction.FinitePresentationLE`,
  `MulAction.finitePresentationLE_zero_iff`, `MulAction.finitePresentationLE_one_iff`,
  `MulAction.IsNAbsolutelyPure.exists_extension_of_fg`,
  `MulAction.isNAbsolutelyPure_iff_subact_extension`,
  `MulAction.isNAbsolutelyPure_iff_injective_extension`,
  `MulAction.IsAlmostPure.exists_extension_of_isMonogenic`,
  `MulAction.isAlmostPure_iff_subact_extension_monogenic`,
  `MulAction.isAlmostPure_iff_injective_extension_monogenic`,
  `MulAction.IsAbsolutelyPure.exists_extension_of_fg`,
  `MulAction.isAbsolutelyPure_iff_subact_extension`,
  `MulAction.isAbsolutelyPure_iff_injective_extension`.
- **Separating witnesses**:
  `MulAction.exists_isAbsolutelyPure_and_infinite_consistent_no_solution`,
  `MulAction.exists_nontrivial_isInjective`,
  `MulAction.hasLocalFixedPoints_and_not_isAlmostPure_nat_sum_punit`,
  `MulAction.hasLocalLeftZeros_and_not_isAlmostPure_right_nat_sum_punit`,
  `MulAction.not_hasLocalFixedPoints_nat`.
-/

@[expose] public section

open PaperLib
open scoped PaperLib.MulActionEquiv

universe u v w w₁ w₂

namespace MulAction

/-! ### 1. Graded Purity Hierarchy (`IsNAbsolutelyPure`, `IsAlmostPure`, `IsAbsolutelyPure`) -/

section PurityHierarchy

/-- An `S`-act `A` is **`n`-absolutely pure** (or `n`-algebraically closed) if for every `k ≤ n`,
every finite consistent system of equations over `A` in `Fin k` variables has a solution in `A`.
Formulating over `Fin k` keeps `IsNAbsolutelyPure` free of auxiliary universe parameters. -/
def IsNAbsolutelyPure (S : Type*) [Monoid S] (n : ℕ) (A : Type*) [MulAction S A] : Prop :=
  ∀ ⦃k : ℕ⦄, k ≤ n → ∀ ⦃E : Set (Equation S A (Fin k))⦄,
    E.Finite → Equation.IsConsistent E → Equation.HasSolution E
/-- Definitional unfolding of `MulAction.IsNAbsolutelyPure`. -/
theorem isNAbsolutelyPure_def (S : Type*) [Monoid S] (n : ℕ) (A : Type*) [MulAction S A] :
    IsNAbsolutelyPure S n A ↔
      ∀ ⦃k : ℕ⦄, k ≤ n → ∀ ⦃E : Set (Equation S A (Fin k))⦄,
        E.Finite → Equation.IsConsistent E → Equation.HasSolution E := Iff.rfl
/-- Every `S`-act (including the empty act) is `0`-absolutely pure: there are no equations in
`Fin 0` variables, and `Fin.elim0` solves the empty system. -/
@[simp] theorem isNAbsolutelyPure_zero (S A : Type*) [Monoid S] [MulAction S A] :
    IsNAbsolutelyPure S 0 A := by
  intro k hk E _ _
  obtain rfl : k = 0 := Nat.le_zero.mp hk
  refine ⟨Fin.elim0, fun e _ ↦ ?_⟩
  obtain ⟨x, _⟩ := e.vars_nonempty
  exact x.elim0
/-- Antitonicity of `MulAction.IsNAbsolutelyPure` in the variable bound `n`. -/
theorem IsNAbsolutelyPure.anti {S A : Type*} [Monoid S] [MulAction S A] {m n : ℕ}
    (hmn : m ≤ n) (h : IsNAbsolutelyPure S n A) : IsNAbsolutelyPure S m A :=
  fun _ hk ↦ h (hk.trans hmn)
private theorem isConsistent_empty_var (S A X : Type*) [Monoid S] [MulAction S A] :
    Equation.IsConsistent (∅ : Set (Equation S A X)) :=
  Equation.IsConsistent.of_extension (MulActionHom.inl S A Unit) Sum.inl_injective
    (b := fun _ ↦ Sum.inr ()) (Equation.isSolutionIn_empty _ _)
/-- For `1 ≤ n`, every `n`-absolutely pure `S`-act `A` is nonempty (witnessed by solving the empty
system in `1` variable). -/
theorem IsNAbsolutelyPure.nonempty {S A : Type*} [Monoid S] [MulAction S A] {n : ℕ}
    (hn : 1 ≤ n) (h : IsNAbsolutelyPure S n A) : Nonempty A := by
  obtain ⟨sol, _⟩ := h hn Set.finite_empty (isConsistent_empty_var S A (Fin 1))
  exact ⟨sol 0⟩
/-- Characterization of `IsNAbsolutelyPure S n A` at the single variable index `Fin n` (valid for
all `n : ℕ`, including `n = 0`). -/
theorem isNAbsolutelyPure_iff_fin {S A : Type*} [Monoid S] [MulAction S A] {n : ℕ} :
    IsNAbsolutelyPure S n A ↔
      ∀ ⦃E : Set (Equation S A (Fin n))⦄,
        E.Finite → Equation.IsConsistent E → Equation.HasSolution E := by
  refine ⟨fun h ↦ h (le_refl n), fun hfin ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isNAbsolutelyPure_zero S A
  · obtain ⟨sol₀, _⟩ := hfin Set.finite_empty (isConsistent_empty_var S A (Fin n))
    have _ : Nonempty A := ⟨sol₀ ⟨0, hn⟩⟩
    intro k hk E hE hcons
    have hinj : Function.Injective (Fin.castLE hk) := Fin.castLE_injective hk
    have hsol' : Equation.HasSolution (Equation.mapVar (Fin.castLE hk) '' E) :=
      hfin (hE.image _) ((Equation.isConsistent_image_mapVar_iff hinj).mpr hcons)
    exact (Equation.hasSolution_image_mapVar_iff_of_nonempty hinj).mp hsol'
/-- **Universe-Polymorphic Active-Variable Elimination**: if `1 ≤ n` and `IsNAbsolutelyPure S n A`,
every finite consistent system `E : Set (Equation S A X)` (with `X` in any universe) satisfying
`Equation.varCount E ≤ n` has a solution in `A`. -/
theorem IsNAbsolutelyPure.hasSolution_of_varCount_le {S : Type u} {A : Type v} {X : Type w}
    [Monoid S] [MulAction S A] {n : ℕ} (hn : 1 ≤ n) (hA : IsNAbsolutelyPure S n A)
    {E : Set (Equation S A X)} (hfin : E.Finite) (hcons : Equation.IsConsistent E)
    (hvars : Equation.varCount E ≤ n) : Equation.HasSolution E := by
  have _ : Nonempty A := hA.nonempty hn
  have hsupp_fin : (Equation.supportVars E).Finite := Equation.supportVars_finite_of_finite hfin
  let _ : Fintype (Equation.supportVars E) := hsupp_fin.fintype
  let e : Equation.supportVars E ≃ Fin (Fintype.card (Equation.supportVars E)) :=
    Fintype.equivFin (Equation.supportVars E)
  have hk : Fintype.card (Equation.supportVars E) ≤ n := by
    rwa [← Nat.card_eq_fintype_card, ← Equation.varCount_def]
  let E₀ := Equation.restrictSupport E
  have hE₀_fin : E₀.Finite := Equation.restrictSupport_finite_of_finite hfin
  have hE₀_cons : Equation.IsConsistent E₀ :=
    (Equation.isConsistent_restrictSupport_iff E).mpr hcons
  have hsol_fin : Equation.HasSolution (Equation.mapVar e '' E₀) :=
    hA hk (hE₀_fin.image _) ((Equation.isConsistent_image_mapVar_equiv e E₀).mpr hE₀_cons)
  exact (Equation.hasSolution_restrictSupport_iff E).mp
    ((Equation.hasSolution_image_mapVar_equiv e E₀).mp hsol_fin)
/-- For any finite variable type `X` with `Nat.card X ≤ n` (including `n = 0`), an `n`-absolutely
pure act `A` solves every finite consistent system `E : Set (Equation S A X)`. -/
theorem IsNAbsolutelyPure.hasSolution_of_natCard_le {S : Type u} {A : Type v} {X : Type w}
    [Monoid S] [MulAction S A] [Finite X] {n : ℕ} (hA : IsNAbsolutelyPure S n A)
    (hX : Nat.card X ≤ n) {E : Set (Equation S A X)} (hfin : E.Finite)
    (hcons : Equation.IsConsistent E) : Equation.HasSolution E := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : Nat.card X = 0 := Nat.le_zero.mp hX
    have _ : IsEmpty X := Nat.card_eq_zero.mp h0 |>.resolve_right (not_infinite_iff_finite.mpr ‹_›)
    refine ⟨isEmptyElim, fun e _ ↦ ?_⟩
    obtain ⟨x, _⟩ := e.vars_nonempty
    exact isEmptyElim x
  · have hvars : Equation.varCount E ≤ n := by
      rw [Equation.varCount_def]
      exact (Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective).trans hX
    exact hA.hasSolution_of_varCount_le hn hfin hcons hvars
/-- Universe-polymorphic characterization of `IsNAbsolutelyPure S n A` (`1 ≤ n`) via solvability of
all finite consistent systems `E` over `X : Type w` with `Equation.varCount E ≤ n`. -/
theorem isNAbsolutelyPure_iff_forall_varCount_le {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] {n : ℕ} (hn : 1 ≤ n) :
    IsNAbsolutelyPure S n A ↔
      ∀ (X : Type w) ⦃E : Set (Equation S A X)⦄,
        E.Finite → Equation.IsConsistent E → Equation.varCount E ≤ n →
          Equation.HasSolution E := by
  refine ⟨fun hA _ _ hfin hcons hvars ↦ hA.hasSolution_of_varCount_le hn hfin hcons hvars,
    fun h ↦ isNAbsolutelyPure_iff_fin.mpr fun E hfin hcons ↦ ?_⟩
  let e : Fin n ≃ ULift.{w} (Fin n) := Equiv.ulift.symm
  have hvars : Equation.varCount (Equation.mapVar e '' E) ≤ n := by
    rw [Equation.varCount_def]
    calc Nat.card (Equation.supportVars (Equation.mapVar e '' E))
      _ ≤ Nat.card (ULift.{w} (Fin n)) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
      _ = n := by rw [Nat.card_congr Equiv.ulift, Nat.card_fin]
  exact (Equation.hasSolution_image_mapVar_equiv e E).mp <|
    h (ULift.{w} (Fin n)) (hfin.image _) ((Equation.isConsistent_image_mapVar_equiv e E).mpr hcons)
      hvars
/-- An `S`-act `A` is **almost pure** if it is `1`-absolutely pure, i.e., every finite consistent
system of equations over `A` in one variable has a solution in `A`. -/
abbrev IsAlmostPure (S A : Type*) [Monoid S] [MulAction S A] : Prop :=
  IsNAbsolutelyPure S 1 A
/-- Definitional unfolding of `MulAction.IsAlmostPure`. -/
theorem isAlmostPure_def (S A : Type*) [Monoid S] [MulAction S A] :
    IsAlmostPure S A ↔ IsNAbsolutelyPure S 1 A := Iff.rfl
/-- Characterization of `IsAlmostPure S A` via single-variable systems in `Fin 1`. -/
theorem isAlmostPure_iff_fin_one {S A : Type*} [Monoid S] [MulAction S A] :
    IsAlmostPure S A ↔
      ∀ ⦃E : Set (Equation S A (Fin 1))⦄,
        E.Finite → Equation.IsConsistent E → Equation.HasSolution E :=
  isNAbsolutelyPure_iff_fin
/-- Characterization of `IsAlmostPure S A` via single-variable systems in `PUnit` (in any universe,
including `Unit = PUnit.{1}`). -/
theorem isAlmostPure_iff_punit {S : Type u} {A : Type v} [Monoid S] [MulAction S A] :
    IsAlmostPure S A ↔
      ∀ ⦃E : Set (Equation S A PUnit.{w + 1})⦄,
        E.Finite → Equation.IsConsistent E → Equation.HasSolution E := by
  rw [isAlmostPure_iff_fin_one]
  let e : Fin 1 ≃ PUnit.{w + 1} :=
    { toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ 0,
      left_inv := fun i ↦ Subsingleton.elim _ i, right_inv := fun u ↦ Subsingleton.elim _ u }
  exact ⟨fun h E hfin hcons ↦ (Equation.hasSolution_image_mapVar_equiv e.symm E).mp
      (h (hfin.image _) ((Equation.isConsistent_image_mapVar_equiv e.symm E).mpr hcons)),
    fun h E hfin hcons ↦ (Equation.hasSolution_image_mapVar_equiv e E).mp
      (h (hfin.image _) ((Equation.isConsistent_image_mapVar_equiv e E).mpr hcons))⟩
/-- Every almost pure `S`-act is nonempty. -/
theorem IsAlmostPure.nonempty {S A : Type*} [Monoid S] [MulAction S A] (h : IsAlmostPure S A) :
    Nonempty A := IsNAbsolutelyPure.nonempty (le_refl 1) h
/-- Over an almost pure `S`-act `A`, every finite consistent system over a `[Subsingleton]`
variable type `X` (e.g. `Unit`, `PUnit`, `Fin 1`, `Empty`) has a solution in `A`. -/
theorem IsAlmostPure.hasSolution_of_subsingleton {S : Type u} {A : Type v} {X : Type w}
    [Monoid S] [MulAction S A] [Subsingleton X] (hA : IsAlmostPure S A)
    {E : Set (Equation S A X)} (hfin : E.Finite) (hcons : Equation.IsConsistent E) :
    Equation.HasSolution E := by
  have hcard : Nat.card X ≤ 1 := by
    by_cases hne : Nonempty X
    · rw [Nat.card_unique]
    · rw [not_nonempty_iff] at hne; simp
  exact IsNAbsolutelyPure.hasSolution_of_natCard_le hA hcard hfin hcons
/-- An `S`-act `A` is **absolutely pure** (or algebraically closed) if it is `n`-absolutely pure
for every `n : ℕ`. -/
def IsAbsolutelyPure (S A : Type*) [Monoid S] [MulAction S A] : Prop :=
  ∀ n : ℕ, IsNAbsolutelyPure S n A
/-- Definitional unfolding of `MulAction.IsAbsolutelyPure`. -/
theorem isAbsolutelyPure_def (S A : Type*) [Monoid S] [MulAction S A] :
    IsAbsolutelyPure S A ↔ ∀ n : ℕ, IsNAbsolutelyPure S n A := Iff.rfl
/-- Every absolutely pure `S`-act is `n`-absolutely pure for each `n : ℕ`. -/
theorem IsAbsolutelyPure.isNAbsolutelyPure {S A : Type*} [Monoid S] [MulAction S A]
    (h : IsAbsolutelyPure S A) (n : ℕ) : IsNAbsolutelyPure S n A := h n
/-- Every absolutely pure `S`-act is almost pure. -/
theorem IsAbsolutelyPure.isAlmostPure {S A : Type*} [Monoid S] [MulAction S A]
    (h : IsAbsolutelyPure S A) : IsAlmostPure S A := h 1
/-- Every absolutely pure `S`-act is nonempty. -/
theorem IsAbsolutelyPure.nonempty {S A : Type*} [Monoid S] [MulAction S A]
    (h : IsAbsolutelyPure S A) : Nonempty A := h.isAlmostPure.nonempty
/-- **Universe-Polymorphic Finite-System Elimination**: over an absolutely pure `S`-act `A`, every
finite consistent system `E : Set (Equation S A X)` (over **any** variable type `X : Type w`,
finite or infinite) has a solution in `A`. -/
theorem IsAbsolutelyPure.hasSolution_of_finite {S : Type u} {A : Type v} {X : Type w}
    [Monoid S] [MulAction S A] (hA : IsAbsolutelyPure S A) {E : Set (Equation S A X)}
    (hfin : E.Finite) (hcons : Equation.IsConsistent E) : Equation.HasSolution E :=
  (hA (max 1 (Equation.varCount E))).hasSolution_of_varCount_le (le_max_left 1 _) hfin hcons
    (le_max_right 1 _)
/-- Universe-polymorphic characterization of `IsAbsolutelyPure S A` via solvability of all finite
consistent systems over finite variable types `X : Type w`. -/
theorem isAbsolutelyPure_iff_forall_finite {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] :
    IsAbsolutelyPure S A ↔
      ∀ (X : Type w) [Finite X] ⦃E : Set (Equation S A X)⦄,
        E.Finite → Equation.IsConsistent E → Equation.HasSolution E := by
  refine ⟨fun hA _ _ _ hfin hcons ↦ hA.hasSolution_of_finite hfin hcons, fun h n ↦ ?_⟩
  rw [isNAbsolutelyPure_iff_fin]
  intro E hfin hcons
  let e : Fin n ≃ ULift.{w} (Fin n) := Equiv.ulift.symm
  exact (Equation.hasSolution_image_mapVar_equiv e E).mp <|
    h (ULift.{w} (Fin n)) (hfin.image _) ((Equation.isConsistent_image_mapVar_equiv e E).mpr hcons)

end PurityHierarchy

/-! ### 2. Local Fixed Points, Local Left Zeros, and Fixed Elements -/

section LocalFixedPoints

/-- A scalar act `A` over `S` **has local fixed points** if every finite subset `T ⊆ S` admits an
element `a : A` fixed by all `t ∈ T` (`t • a = a`). -/
def HasLocalFixedPoints (S A : Type*) [SMul S A] : Prop :=
  ∀ ⦃T : Set S⦄, T.Finite → ∃ a : A, ∀ t ∈ T, t • a = a
/-- Right-act specialization: a right `S`-act `A` (`[SMul Sᵐᵒᵖ A]`) **has local left zeros** if
every finite subset `T ⊆ S` fixes a common element `a_T : A` (`MulOpposite.op t • a_T = a_T`). -/
abbrev HasLocalLeftZeros (S A : Type*) [SMul Sᵐᵒᵖ A] : Prop :=
  HasLocalFixedPoints Sᵐᵒᵖ A
/-- Definitional unfolding of `MulAction.HasLocalFixedPoints`. -/
theorem hasLocalFixedPoints_def (S A : Type*) [SMul S A] :
    HasLocalFixedPoints S A ↔ ∀ ⦃T : Set S⦄, T.Finite → ∃ a : A, ∀ t ∈ T, t • a = a := Iff.rfl
/-- Definitional unfolding of `MulAction.HasLocalLeftZeros`. -/
theorem hasLocalLeftZeros_def (S A : Type*) [SMul Sᵐᵒᵖ A] :
    HasLocalLeftZeros S A ↔ ∀ ⦃T : Set Sᵐᵒᵖ⦄, T.Finite → ∃ a : A, ∀ t ∈ T, t • a = a := Iff.rfl
/-- Pointwise `Set S` characterization of `MulAction.HasLocalLeftZeros` unwrapping `MulOpposite`. -/
theorem hasLocalLeftZeros_iff {S A : Type*} [SMul Sᵐᵒᵖ A] :
    HasLocalLeftZeros S A ↔
      ∀ ⦃T : Set S⦄, T.Finite → ∃ a : A, ∀ t ∈ T, MulOpposite.op t • a = a := by
  refine ⟨fun h T hT ↦ ?_, fun h T hT ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h (hT.image MulOpposite.op)
    exact ⟨a, fun t ht ↦ ha (MulOpposite.op t) ⟨t, ht, rfl⟩⟩
  · obtain ⟨a, ha⟩ := h (hT.image MulOpposite.unop)
    refine ⟨a, fun t ht ↦ ?_⟩
    simpa using ha t.unop ⟨t, ht, rfl⟩
/-- `Finset S` characterization of `MulAction.HasLocalFixedPoints`. -/
theorem hasLocalFixedPoints_iff_finset {S A : Type*} [SMul S A] :
    HasLocalFixedPoints S A ↔ ∀ T : Finset S, ∃ a : A, ∀ t ∈ T, t • a = a :=
  ⟨fun h T ↦ h T.finite_toSet,
   fun h _ hT ↦ let ⟨a, ha⟩ := h hT.toFinset; ⟨a, fun t ht ↦ ha t (hT.mem_toFinset.mpr ht)⟩⟩
/-- Every scalar act with local fixed points is nonempty (via `T = ∅`). -/
theorem HasLocalFixedPoints.nonempty {S A : Type*} [SMul S A]
    (h : HasLocalFixedPoints S A) : Nonempty A :=
  let ⟨a, _⟩ := h Set.finite_empty; ⟨a⟩
/-- If `A` has local fixed points over `S`, then every finite constant-free system of equations
`E : Set (Equation S A X)` (over any variable type `X`) has a solution in `A`. -/
theorem HasLocalFixedPoints.hasSolution_of_constantFree {S A X : Type*} [SMul S A]
    (hA : HasLocalFixedPoints S A) {E : Set (Equation S A X)} (hfin : E.Finite)
    (hcf : ∀ e ∈ E, e.IsConstantFree) : Equation.HasSolution E := by
  obtain ⟨a₀, ha₀⟩ := hA (Equation.supportScalars_finite_of_finite hfin)
  refine ⟨fun _ ↦ a₀, fun e he ↦ ?_⟩
  obtain ⟨x, s, y, t, rfl⟩ := hcf e he
  have hsub := Equation.scalars_subset_supportScalars he
  have hs : s • a₀ = a₀ := ha₀ s (hsub (Set.mem_insert s {t}))
  have ht : t • a₀ = a₀ := ha₀ t (hsub (Set.mem_insert_of_mem s (Set.mem_singleton t)))
  change s • a₀ = t • a₀
  rw [hs, ht]
/-- `supportConstants E = ∅` form of `HasLocalFixedPoints.hasSolution_of_constantFree`. -/
theorem HasLocalFixedPoints.hasSolution_of_supportConstants_eq_empty {S A X : Type*} [SMul S A]
    (hA : HasLocalFixedPoints S A) {E : Set (Equation S A X)} (hfin : E.Finite)
    (hsupp : Equation.supportConstants E = ∅) : Equation.HasSolution E :=
  hA.hasSolution_of_constantFree hfin (Equation.supportConstants_eq_empty_iff.mp hsupp)
/-- **Local Fixed Points in Almost Pure Acts**: every almost pure `S`-act has local fixed points
(and in particular is nonempty). -/
theorem IsAlmostPure.hasLocalFixedPoints {S A : Type*} [Monoid S] [MulAction S A]
    (hA : IsAlmostPure S A) : HasLocalFixedPoints S A := by
  intro T hT
  let E : Set (Equation S A (Fin 1)) := (fun t : S ↦ Equation.varEq 0 1 0 t) '' T
  have hfin : E.Finite := hT.image _
  have hcons : Equation.IsConsistent E := by
    refine Equation.IsConsistent.of_extension (MulActionHom.inl S A Unit) Sum.inl_injective
      (b := fun _ ↦ Sum.inr ()) ?_
    rintro _ ⟨t, _, rfl⟩
    change (1 : S) • (Sum.inr () : A ⊕ Unit) = t • Sum.inr ()
    rfl
  obtain ⟨sol, hsol⟩ := isAlmostPure_iff_fin_one.mp hA hfin hcons
  refine ⟨sol 0, fun t ht ↦ ?_⟩
  have heq : (1 : S) • sol 0 = t • sol 0 := hsol _ ⟨t, ht, rfl⟩
  rw [one_smul] at heq
  exact heq.symm
/-- **Local Left Zeros in Almost Pure Right Acts**: every almost pure right `S`-act has local left
zeros. -/
theorem IsAlmostPure.hasLocalLeftZeros {S A : Type*} [Monoid S] [MulAction Sᵐᵒᵖ A]
    (hA : IsAlmostPure Sᵐᵒᵖ A) : HasLocalLeftZeros S A := hA.hasLocalFixedPoints
/-- Over a finitely generated monoid `S`, any `S`-act `A` with local fixed points possesses a
global fixed element `a : A` (`∀ s : S, s • a = a`). -/
theorem HasLocalFixedPoints.exists_fixed_of_fg {S A : Type*} [Monoid S] [MulAction S A]
    [hfg : Monoid.FG S] (hA : HasLocalFixedPoints S A) : ∃ a : A, ∀ s : S, s • a = a := by
  obtain ⟨T, hT_cl, hT_fin⟩ := Monoid.fg_iff.mp hfg
  obtain ⟨a, ha⟩ := hA hT_fin
  refine ⟨a, fun s ↦ ?_⟩
  let stab : Submonoid S :=
    { carrier := {x : S | x • a = a}, one_mem' := one_smul S a,
      mul_mem' := fun {x y} hx hy ↦ by change (x * y) • a = a; rw [mul_smul, hy, hx] }
  exact (hT_cl ▸ Submonoid.closure_le.mpr ha : (⊤ : Submonoid S) ≤ stab) (Submonoid.mem_top s)
private theorem monoid_fg_mulOpposite {S : Type*} [Monoid S] [hfg : Monoid.FG S] :
    Monoid.FG Sᵐᵒᵖ := by
  obtain ⟨T, hT_cl, hT_fin⟩ := Monoid.fg_iff.mp hfg
  refine Monoid.fg_iff.mpr ⟨MulOpposite.op '' T, top_unique fun x _ ↦ ?_, hT_fin.image _⟩
  let P : Submonoid S :=
    { carrier := {s : S | MulOpposite.op s ∈ Submonoid.closure (MulOpposite.op '' T)}
      one_mem' := Submonoid.one_mem (Submonoid.closure (MulOpposite.op '' T))
      mul_mem' := fun {s₁ s₂} hs₁ hs₂ ↦ by
        change MulOpposite.op (s₁ * s₂) ∈ Submonoid.closure (MulOpposite.op '' T)
        rw [MulOpposite.op_mul]; exact Submonoid.mul_mem _ hs₂ hs₁ }
  have hle : (⊤ : Submonoid S) ≤ P :=
    hT_cl ▸ Submonoid.closure_le.mpr fun t ht ↦ Submonoid.subset_closure ⟨t, ht, rfl⟩
  have hmem : x.unop ∈ P := hle (Submonoid.mem_top x.unop)
  simpa [P] using hmem
/-- Over a finitely generated monoid `S`, any right `S`-act `A` with local left zeros possesses a
global fixed element `a : A` (`∀ s : S, MulOpposite.op s • a = a`). -/
theorem HasLocalLeftZeros.exists_fixed_of_fg {S A : Type*} [Monoid S] [MulAction Sᵐᵒᵖ A]
    [Monoid.FG S] (hA : HasLocalLeftZeros S A) :
    ∃ a : A, ∀ s : S, MulOpposite.op s • a = a := by
  have _ : Monoid.FG Sᵐᵒᵖ := monoid_fg_mulOpposite
  obtain ⟨a, ha⟩ := HasLocalFixedPoints.exists_fixed_of_fg hA
  exact ⟨a, fun s ↦ ha (MulOpposite.op s)⟩
/-- Over a finitely generated monoid `S`, every almost pure `S`-act contains a global fixed
element. -/
theorem IsAlmostPure.exists_fixed_of_fg {S A : Type*} [Monoid S] [MulAction S A] [Monoid.FG S]
    (hA : IsAlmostPure S A) : ∃ a : A, ∀ s : S, s • a = a :=
  hA.hasLocalFixedPoints.exists_fixed_of_fg
/-- Over a finitely generated monoid `S`, every almost pure right `S`-act contains a global fixed
element. -/
theorem IsAlmostPure.exists_rightFixed_of_fg {S A : Type*} [Monoid S] [MulAction Sᵐᵒᵖ A]
    [Monoid.FG S] (hA : IsAlmostPure Sᵐᵒᵖ A) :
    ∃ a : A, ∀ s : S, MulOpposite.op s • a = a := hA.hasLocalLeftZeros.exists_fixed_of_fg
/-- If `S` possesses a right zero `z` (`∀ s : S, s * z = z`), then every nonempty left `S`-act `A`
contains a global fixed element `z • a₀`. -/
theorem exists_fixed_of_rightZero {S A : Type*} [Monoid S] [MulAction S A] [hA : Nonempty A]
    {z : S} (hz : ∀ s : S, s * z = z) : ∃ a : A, ∀ s : S, s • a = a :=
  let ⟨a₀⟩ := hA; ⟨z • a₀, fun s ↦ by rw [← mul_smul, hz s]⟩
/-- If `S` possesses a left zero `z` (`∀ s : S, z * s = z`), then every nonempty right `S`-act `A`
contains a global fixed element `MulOpposite.op z • a₀`. -/
theorem exists_rightFixed_of_leftZero {S A : Type*} [Monoid S] [MulAction Sᵐᵒᵖ A]
    [Nonempty A] {z : S} (hz : ∀ s : S, z * s = z) :
    ∃ a : A, ∀ s : S, MulOpposite.op s • a = a := by
  have hz' : ∀ t : Sᵐᵒᵖ, t * MulOpposite.op z = MulOpposite.op z := fun t ↦ by
    induction t using MulOpposite.rec'; rw [← MulOpposite.op_mul, hz]
  obtain ⟨a, ha⟩ := exists_fixed_of_rightZero (A := A) hz'
  exact ⟨a, fun s ↦ ha (MulOpposite.op s)⟩
/-- If `S` possesses a right zero `z`, every almost pure left `S`-act contains a global fixed
element. -/
theorem IsAlmostPure.exists_fixed_of_rightZero {S A : Type*} [Monoid S] [MulAction S A]
    (hA : IsAlmostPure S A) {z : S} (hz : ∀ s : S, s * z = z) :
    ∃ a : A, ∀ s : S, s • a = a :=
  have _ : Nonempty A := hA.nonempty; MulAction.exists_fixed_of_rightZero hz
/-- If `S` possesses a left zero `z` (`∀ s : S, z * s = z`), every almost pure right `S`-act
contains a global fixed element. -/
theorem IsAlmostPure.exists_rightFixed_of_leftZero {S A : Type*} [Monoid S] [MulAction Sᵐᵒᵖ A]
    (hA : IsAlmostPure Sᵐᵒᵖ A) {z : S} (hz : ∀ s : S, z * s = z) :
    ∃ a : A, ∀ s : S, MulOpposite.op s • a = a :=
  have _ : Nonempty A := hA.nonempty; MulAction.exists_rightFixed_of_leftZero hz

end LocalFixedPoints

/-! ### 3. Injective Monoid Acts, Skornjakov's Criterion, and Skornjakov–Baer Solvability -/

section InjectiveActs

/-- An `S`-act `A` is **injective** if every `S`-morphism `f : U →[S] A` extends along any
injective `S`-morphism `ι : U →[S] V` for `S`-acts `U, V : Type (max u v)`. By Skornjakov's
criterion (`MulAction.isInjective_iff_monogenic_extension` / `MulAction.isInjective_iff_baer`),
this `Type (max u v)` condition implies extension across injective `S`-morphisms in **arbitrary**
universes (`MulAction.IsInjective.extension`) while keeping `IsInjective` free of auxiliary
universe parameters. -/
class IsInjective (S : Type u) [Monoid S] (A : Type v) [MulAction S A] : Prop where
  /-- Extension property across injective `S`-morphisms in `Type (max u v)`. -/
  exists_extension :
    ∀ ⦃U V : Type (max u v)⦄ [MulAction S U] [MulAction S V] (ι : U →[S] V),
      Function.Injective ι → ∀ (f : U →[S] A), ∃ g : V →[S] A, g.comp ι = f

private instance instMulActionULift {S : Type u} {M : Type w₁} [Monoid S] [MulAction S M] :
    MulAction S (ULift.{w₂} M) where
  one_smul x := ULift.ext (one_smul S x.down)
  mul_smul s t x := ULift.ext (mul_smul s t x.down)
private def uliftMulActionEquiv (S : Type u) {M : Type w₁} [SMul S M] :
    ULift.{w₂} M ≃[S] M :=
  { toFun := ULift.down, invFun := ULift.up, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Every injective `S`-act is nonempty (witnessed by extending `PEmpty →[S] A` along
`PEmpty →[S] ULift S`). -/
theorem IsInjective.nonempty {S : Type u} {A : Type v} [Monoid S] [MulAction S A]
    [hA : IsInjective S A] : Nonempty A := by
  let _ : MulAction S PEmpty.{max u v + 1} :=
    { smul := fun _ x ↦ x.elim, one_smul := fun x ↦ x.elim, mul_smul := fun _ _ x ↦ x.elim }
  let ι : PEmpty.{max u v + 1} →[S] ULift.{v} S := ⟨PEmpty.elim, fun _ x ↦ x.elim⟩
  obtain ⟨g, _⟩ := hA.exists_extension ι (fun x ↦ x.elim) ⟨PEmpty.elim, fun _ x ↦ x.elim⟩
  exact ⟨g (ULift.up 1)⟩

private structure PartialExt (S : Type u) [Monoid S] {V : Type w₂} [MulAction S V]
    {A : Type v} [MulAction S A] (U₀ : SubMulAction S V) (f₀ : U₀ →[S] A) where
  dom : SubMulAction S V
  le_dom : U₀ ≤ dom
  hom : dom →[S] A
  extends_f₀ : ∀ (x : V) (hx : x ∈ U₀), hom ⟨x, le_dom hx⟩ = f₀ ⟨x, hx⟩
private instance instPartialOrderPartialExt {S : Type u} [Monoid S] {V : Type w₂} [MulAction S V]
    {A : Type v} [MulAction S A] (U₀ : SubMulAction S V) (f₀ : U₀ →[S] A) :
    PartialOrder (PartialExt S U₀ f₀) where
  le p q := ∃ h : p.dom ≤ q.dom, ∀ (x : V) (hx : x ∈ p.dom), q.hom ⟨x, h hx⟩ = p.hom ⟨x, hx⟩
  le_refl _ := ⟨le_rfl, fun _ _ ↦ rfl⟩
  le_trans _ _ _ := fun ⟨h₁, heq₁⟩ ⟨h₂, heq₂⟩ ↦
    ⟨h₁.trans h₂, fun x hx ↦ (heq₂ x (h₁ hx)).trans (heq₁ x hx)⟩
  le_antisymm p q := fun ⟨h₁, heq₁⟩ ⟨h₂, _⟩ ↦ by
    have hdom : p.dom = q.dom := le_antisymm h₁ h₂
    cases p; cases q; dsimp at hdom heq₁; subst hdom
    congr 1; exact MulActionHom.ext fun ⟨x, hx⟩ ↦ (heq₁ x hx).symm
private theorem exists_extension_of_monogenic_extension {S : Type u} {A : Type v}
    {U : Type w₁} {V : Type w₂} [Monoid S] [MulAction S A] [MulAction S U] [MulAction S V]
    (hmono : ∀ (ρ : SMulCon S S) (I : SubMulAction S ρ.Quotient) (f : I →[S] A),
      ∃ g : ρ.Quotient →[S] A, g.comp I.subtype = f)
    (ι : U →[S] V) (hι : Function.Injective ι) (f : U →[S] A) :
    ∃ g : V →[S] A, g.comp ι = f := by
  classical
  let U₀ : SubMulAction S V := SubMulAction.range ι
  have hbij : Function.Bijective (SubMulAction.rangeRestrict ι) :=
    ⟨fun _ _ h ↦ hι (congrArg Subtype.val h), SubMulAction.rangeRestrict_surjective ι⟩
  let eU : U ≃[S] U₀ := MulActionEquiv.ofBijective (SubMulAction.rangeRestrict ι) hbij
  let f₀ : U₀ →[S] A := f.comp eU.symm.toMulActionHom
  let base : PartialExt S U₀ f₀ := ⟨U₀, le_rfl, f₀, fun _ _ ↦ rfl⟩
  have hchain : ∀ c : Set (PartialExt S U₀ f₀), IsChain (· ≤ ·) c → BddAbove c := by
    intro c hc
    by_cases hc_ne : c.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hc_ne
      let D : SubMulAction S V :=
        { carrier := ⋃ p ∈ c, (p.dom : Set V)
          smul_mem' := fun s x hx ↦ by
            obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
            exact Set.mem_iUnion₂.mpr ⟨p, hp, p.dom.smul_mem s hxp⟩ }
      have hU₀_le : U₀ ≤ D := fun x hx ↦ Set.mem_iUnion₂.mpr ⟨p₀, hp₀, p₀.le_dom hx⟩
      let pickVal : D → A := fun x ↦
        let hx := Set.mem_iUnion₂.mp x.2
        hx.choose.hom ⟨x.1, hx.choose_spec.2⟩
      have hpick_eq : ∀ (p : PartialExt S U₀ f₀) (hp : p ∈ c) (x : V) (hx : x ∈ p.dom),
          pickVal ⟨x, Set.mem_iUnion₂.mpr ⟨p, hp, hx⟩⟩ = p.hom ⟨x, hx⟩ := by
        intro p hp x hx
        let hd := Set.mem_iUnion₂.mp (Set.mem_iUnion₂.mpr ⟨p, hp, hx⟩ : x ∈ (D : Set V))
        rcases hc.total hp hd.choose_spec.1 with ⟨_, heq⟩ | ⟨_, heq⟩
        · exact heq x hx
        · exact (heq x hd.choose_spec.2).symm
      let homD : D →[S] A :=
        { toFun := pickVal
          map_smul' := fun s x ↦ by
            obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp x.2
            have hsx : s • x.1 ∈ p.dom := p.dom.smul_mem s hxp
            change pickVal ⟨s • x.1, Set.mem_iUnion₂.mpr ⟨p, hp, hsx⟩⟩ =
              s • pickVal ⟨x.1, Set.mem_iUnion₂.mpr ⟨p, hp, hxp⟩⟩
            rw [hpick_eq p hp (s • x.1) hsx, hpick_eq p hp x.1 hxp]
            exact p.hom.map_smul s ⟨x.1, hxp⟩ }
      refine ⟨⟨D, hU₀_le, homD, fun x hx ↦ ?_⟩, fun p hp ↦ ⟨fun y hy ↦
        Set.mem_iUnion₂.mpr ⟨p, hp, hy⟩, fun y hy ↦ hpick_eq p hp y hy⟩⟩
      change pickVal ⟨x, Set.mem_iUnion₂.mpr ⟨p₀, hp₀, p₀.le_dom hx⟩⟩ = f₀ ⟨x, hx⟩
      rw [hpick_eq p₀ hp₀ x (p₀.le_dom hx), p₀.extends_f₀ x hx]
    · exact ⟨base, fun _ hp ↦ (hc_ne ⟨_, hp⟩).elim⟩
  obtain ⟨m, hm_max⟩ := zorn_le hchain
  have hm_top : ∀ v : V, v ∈ m.dom := by
    intro v
    by_contra hv
    let orb : S →[S] V := orbitHom S v
    let ρ : SMulCon S S := SMulCon.ker orb
    let j : ρ.Quotient →[S] V := SMulCon.kerLift orb
    have hj_inj : Function.Injective j := SMulCon.kerLift_injective orb
    let I : SubMulAction S ρ.Quotient := m.dom.comap j
    let φ : I →[S] A :=
      { toFun := fun q ↦ m.hom ⟨j q.1, q.2⟩
        map_smul' := fun s q ↦ by
          change m.hom ⟨j (s • q.1), _⟩ = s • m.hom ⟨j q.1, q.2⟩
          have hsmul : (⟨j (s • q.1), I.smul_mem s q.2⟩ : m.dom) = s • ⟨j q.1, q.2⟩ :=
            Subtype.ext (j.map_smul s q.1)
          rw [hsmul, m.hom.map_smul] }
    obtain ⟨gQ, hgQ⟩ := hmono ρ I φ
    let D' : SubMulAction S V :=
      { carrier := {x : V | x ∈ m.dom ∨ x ∈ Set.range j}
        smul_mem' := fun s x hx ↦ hx.elim (fun hxm ↦ Or.inl (m.dom.smul_mem s hxm))
          fun ⟨q, hq⟩ ↦ Or.inr ⟨s • q, by rw [j.map_smul, hq]⟩ }
    let val' : D' → A := fun x ↦
      if hx : x.1 ∈ m.dom then m.hom ⟨x.1, hx⟩
      else gQ (Classical.choose (x.2.resolve_left hx))
    have hval'_dom : ∀ (x : V) (hx : x ∈ m.dom), val' ⟨x, Or.inl hx⟩ = m.hom ⟨x, hx⟩ :=
      fun x hx ↦ by simp [val', hx]
    have hval'_j : ∀ q : ρ.Quotient, val' ⟨j q, Or.inr ⟨q, rfl⟩⟩ = gQ q := by
      intro q; simp only [val']; split_ifs with hq
      · exact (MulActionHom.congr_fun hgQ ⟨q, hq⟩).symm
      · let hrange : j q ∈ Set.range j :=
          (Or.inr ⟨q, rfl⟩ : j q ∈ m.dom ∨ j q ∈ Set.range j).resolve_left hq
        exact congrArg gQ (hj_inj hrange.choose_spec)
    let hom' : D' →[S] A :=
      { toFun := val'
        map_smul' := fun s x ↦ by
          rcases x with ⟨x, hxm | ⟨q, rfl⟩⟩
          · change val' ⟨s • x, Or.inl (m.dom.smul_mem s hxm)⟩ = s • val' ⟨x, Or.inl hxm⟩
            rw [hval'_dom, hval'_dom]; exact m.hom.map_smul s ⟨x, hxm⟩
          · have hjs : s • (⟨j q, Or.inr ⟨q, rfl⟩⟩ : D') = ⟨j (s • q), Or.inr ⟨s • q, rfl⟩⟩ :=
              Subtype.ext (j.map_smul s q).symm
            rw [hjs, hval'_j, hval'_j]; exact gQ.map_smul s q }
    let m' : PartialExt S U₀ f₀ :=
      { dom := D', le_dom := fun _ hx ↦ Or.inl (m.le_dom hx), hom := hom',
        extends_f₀ := fun x hx ↦ (hval'_dom x (m.le_dom hx)).trans (m.extends_f₀ x hx) }
    have hm'_le_m : m' ≤ m := hm_max ⟨fun _ hx ↦ Or.inl hx, fun x hx ↦ hval'_dom x hx⟩
    have hv_in_D' : v ∈ D' := Or.inr ⟨ρ.mk' 1, by
      change SMulCon.kerLift orb (ρ.mk' 1) = v; rw [SMulCon.kerLift_mk', orbitHom_apply, one_smul]⟩
    exact hv (hm'_le_m.1 hv_in_D')
  let g : V →[S] A :=
    { toFun := fun v ↦ m.hom ⟨v, hm_top v⟩
      map_smul' := fun s v ↦ m.hom.map_smul s ⟨v, hm_top v⟩ }
  refine ⟨g, MulActionHom.ext fun u ↦ ?_⟩
  change m.hom ⟨ι u, hm_top (ι u)⟩ = f u
  have heq : (⟨ι u, hm_top (ι u)⟩ : m.dom) = ⟨ι u, m.le_dom ⟨u, rfl⟩⟩ := rfl
  rw [heq, m.extends_f₀ (ι u) ⟨u, rfl⟩]
  change f (eU.symm (eU u)) = f u
  rw [MulActionEquiv.symm_apply_apply]

/-- **Skornjakov's Monogenic Extension Criterion for Injectivity**: an `S`-act `A` is injective if
and only if for every congruence `ρ : SMulCon S S` on the regular `S`-act and every sub-act
`I : SubMulAction S ρ.Quotient` of the monogenic quotient `ρ.Quotient`, every `S`-morphism
`f : I →[S] A` extends to `ρ.Quotient →[S] A`. -/
theorem isInjective_iff_monogenic_extension {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] :
    IsInjective S A ↔
      ∀ (ρ : SMulCon S S) (I : SubMulAction S ρ.Quotient) (f : I →[S] A),
        ∃ g : ρ.Quotient →[S] A, g.comp I.subtype = f := by
  refine ⟨fun hA ρ I f ↦ ?_, fun hmono ↦ ⟨fun _ _ _ _ ι hι f ↦
    exists_extension_of_monogenic_extension hmono ι hι f⟩⟩
  let eI : ULift.{v} I ≃[S] I := uliftMulActionEquiv S
  let eQ : ULift.{v} ρ.Quotient ≃[S] ρ.Quotient := uliftMulActionEquiv S
  let ι' : ULift.{v} I →[S] ULift.{v} ρ.Quotient :=
    eQ.symm.toMulActionHom.comp (I.subtype.comp eI.toMulActionHom)
  have hι' : Function.Injective ι' :=
    eQ.symm.injective.comp (Subtype.coe_injective.comp eI.injective)
  obtain ⟨g', hg'⟩ := hA.exists_extension ι' hι' (f.comp eI.toMulActionHom)
  refine ⟨g'.comp eQ.symm.toMulActionHom, MulActionHom.ext fun x ↦ ?_⟩
  exact MulActionHom.congr_fun hg' (ULift.up x)
/-- **Skornjakov–Baer Ideal-Congruence Criterion for Injectivity**: an `S`-act `A` is injective if
and only if for every congruence `ρ : SMulCon S S`, left ideal `I : SubMulAction S S`, and
`f : I →[S] A` compatible with `ρ` on `I`, `f` extends to `g : S →[S] A` compatible with `ρ` on all
of `S`. -/
theorem isInjective_iff_baer {S : Type u} {A : Type v} [Monoid S] [MulAction S A] :
    IsInjective S A ↔
      ∀ (ρ : SMulCon S S) (I : SubMulAction S S) (f : I →[S] A),
        (∀ x y : I, ρ x.1 y.1 → f x = f y) →
        ∃ g : S →[S] A, (∀ s t : S, ρ s t → g s = g t) ∧ g.comp I.subtype = f := by
  rw [isInjective_iff_monogenic_extension]
  refine ⟨fun hmono ρ I f hcompat ↦ ?_, fun hbaer ρ J f' ↦ ?_⟩
  · classical
    let J : SubMulAction S ρ.Quotient := I.map ρ.mk'
    let valJ : J → A := fun q ↦ f ⟨q.2.choose, q.2.choose_spec.1⟩
    have hvalJ : ∀ (x : I) (hmem : ρ.mk' x.1 ∈ J), valJ ⟨ρ.mk' x.1, hmem⟩ = f x :=
      fun x hmem ↦ hcompat ⟨hmem.choose, hmem.choose_spec.1⟩ x (ρ.eq_iff.mp hmem.choose_spec.2)
    let fJ : J →[S] A :=
      { toFun := valJ
        map_smul' := fun s q ↦ by
          obtain ⟨x, hx, hqx⟩ := q.2
          have hmem₁ : ρ.mk' x ∈ J := ⟨x, hx, rfl⟩
          have hmem₂ : ρ.mk' (s • x) ∈ J := ⟨s • x, I.smul_mem s hx, rfl⟩
          have hq₁ : q = ⟨ρ.mk' x, hmem₁⟩ := Subtype.ext hqx.symm
          have hq₂ : s • q = ⟨ρ.mk' (s • x), hmem₂⟩ := by
            refine Subtype.ext ?_
            change s • q.1 = ρ.mk' (s • x)
            rw [← hqx, ρ.mk'.map_smul]
          exact (congrArg valJ hq₂).trans <| (hvalJ ⟨s • x, I.smul_mem s hx⟩ hmem₂).trans <|
            (f.map_smul s ⟨x, hx⟩).trans (congrArg (s • ·) ((congrArg valJ hq₁).trans
              (hvalJ ⟨x, hx⟩ hmem₁)).symm) }
    obtain ⟨gQ, hgQ⟩ := hmono ρ J fJ
    refine ⟨gQ.comp ρ.mk', fun s t hst ↦ congrArg gQ (ρ.eq_iff.mpr hst),
      MulActionHom.ext fun x ↦ ?_⟩
    have hmem : ρ.mk' x.1 ∈ J := ⟨x.1, x.2, rfl⟩
    exact (MulActionHom.congr_fun hgQ ⟨ρ.mk' x.1, hmem⟩).trans (hvalJ x hmem)
  · let I : SubMulAction S S := J.comap ρ.mk'
    let f : I →[S] A :=
      { toFun := fun x ↦ f' ⟨ρ.mk' x.1, x.2⟩
        map_smul' := fun s x ↦ by
          have heq : (⟨ρ.mk' (s • x.1), I.smul_mem s x.2⟩ : J) = s • ⟨ρ.mk' x.1, x.2⟩ :=
            Subtype.ext (ρ.mk'.map_smul s x.1)
          exact (congrArg f' heq).trans (f'.map_smul s ⟨ρ.mk' x.1, x.2⟩) }
    have hcompat : ∀ x y : I, ρ x.1 y.1 → f x = f y := fun x y hxy ↦
      congrArg f' (Subtype.ext (ρ.eq_iff.mpr hxy))
    obtain ⟨g, hg_ker, hg_ext⟩ := hbaer ρ I f hcompat
    refine ⟨ρ.lift g hg_ker, MulActionHom.ext fun q ↦ ?_⟩
    obtain ⟨s, hs⟩ := ρ.mk'_surjective q.1
    have hsI : s ∈ I := by change ρ.mk' s ∈ J; rw [hs]; exact q.2
    have hq : q = ⟨ρ.mk' s, hsI⟩ := Subtype.ext hs.symm
    rw [hq]; exact MulActionHom.congr_fun hg_ext ⟨s, hsI⟩
/-- **Universe-Polymorphic Injectivity Extension**: if `IsInjective S A`, every `S`-morphism
`f : U →[S] A` extends along any injective `S`-morphism `ι : U →[S] V` for `U : Type w₁` and
`V : Type w₂` in **arbitrary** universes. -/
theorem IsInjective.extension {S : Type u} {A : Type v} {U : Type w₁} {V : Type w₂}
    [Monoid S] [MulAction S A] [MulAction S U] [MulAction S V] [hA : IsInjective S A]
    (ι : U →[S] V) (hι : Function.Injective ι) (f : U →[S] A) :
    ∃ g : V →[S] A, g.comp ι = f :=
  exists_extension_of_monogenic_extension (isInjective_iff_monogenic_extension.mp hA) ι hι f
/-- Every injective `S`-act `A` is a retract of every `S`-act extension `ι : A →[S] B` (`ι`
injective, `B` in any universe). -/
theorem IsInjective.isRetractOf {S : Type u} {A : Type v} {B : Type w}
    [Monoid S] [MulAction S A] [MulAction S B] [IsInjective S A]
    {ι : A →[S] B} (hι : Function.Injective ι) : IsRetractOf S ι := by
  obtain ⟨r, hr⟩ := IsInjective.extension ι hι (MulActionHom.id S)
  exact isRetractOf_iff_comp_eq_id.mpr ⟨r, hr⟩
/-- **Skornjakov–Baer Solvability**: over an injective `S`-act `A`, **every** consistent system of
equations `E : Set (Equation S A X)` (over any variable type `X : Type w`, finite or infinite!) has
a solution in `A`. -/
theorem IsInjective.hasSolution_of_isConsistent {S : Type u} {A : Type v} {X : Type w}
    [Monoid S] [MulAction S A] [IsInjective S A] {E : Set (Equation S A X)}
    (hE : Equation.IsConsistent E) : Equation.HasSolution E :=
  Equation.hasSolution_iff_isRetractOf_nuHom.mpr <|
    IsInjective.isRetractOf (S := S) (A := A) (Equation.nuHom_injective_iff_isConsistent.mpr hE)
/-- **Skornjakov–Baer Equational Criterion for Injectivity**: an `S`-act `A` is injective if and
only if every consistent system of equations over `A` (in variables `X : Type (max u v)`) has a
solution in `A`. -/
theorem isInjective_iff_forall_isConsistent_hasSolution {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] :
    IsInjective S A ↔
      ∀ (X : Type (max u v)) ⦃E : Set (Equation S A X)⦄,
        Equation.IsConsistent E → Equation.HasSolution E := by
  refine ⟨fun _ _ _ hE ↦ IsInjective.hasSolution_of_isConsistent hE, fun hsol ↦ ⟨?_⟩⟩
  intro U V _ _ ι hι f
  let E₁ : Set (Equation S A V) := {e | ∃ (v : V) (s : S), e = Equation.varEq v s (s • v) 1}
  let E₂ : Set (Equation S A V) := {e | ∃ u : U, e = Equation.varConst (ι u) 1 (f u)}
  have hcons : Equation.IsConsistent (E₁ ∪ E₂) := by
    let η₁ := Amalgam.inl f ι
    let η₂ := Amalgam.inr f ι
    have hη₁ : Function.Injective η₁ := Amalgam.inl_injective_of_right_injective hι
    refine Equation.IsConsistent.of_extension η₁ hη₁ (b := η₂) ?_
    rintro e (⟨v, s, rfl⟩ | ⟨u, rfl⟩)
    · change s • η₂ v = (1 : S) • η₂ (s • v); rw [one_smul, η₂.map_smul]
    · change (1 : S) • η₂ (ι u) = η₁ (f u); rw [one_smul, Amalgam.inl_apply_eq_inr_apply]
  obtain ⟨b, hb⟩ := hsol V hcons
  let g : V →[S] A :=
    { toFun := b
      map_smul' := fun s v ↦ by
        have heq : s • b v = (1 : S) • b (s • v) := hb _ (Or.inl ⟨v, s, rfl⟩)
        rw [one_smul] at heq; exact heq.symm }
  refine ⟨g, MulActionHom.ext fun u ↦ ?_⟩
  have heq : (1 : S) • b (ι u) = f u := hb _ (Or.inr ⟨u, rfl⟩)
  rwa [one_smul] at heq
/-- Every injective `S`-act is absolutely pure. -/
theorem IsInjective.isAbsolutelyPure {S : Type u} {A : Type v} [Monoid S] [MulAction S A]
    [IsInjective S A] : IsAbsolutelyPure S A :=
  fun _ _ _ _ _ hcons ↦ IsInjective.hasSolution_of_isConsistent (S := S) (A := A) hcons
/-- Arbitrary dependent products of injective `S`-acts are injective. -/
instance IsInjective.instPi {S : Type u} {ι : Type w} {A : ι → Type v}
    [Monoid S] [∀ i, MulAction S (A i)] [∀ i, IsInjective S (A i)] :
    IsInjective S (∀ i, A i) where
  exists_extension {_ _} _ _ j hj f := by
    let proj (i : ι) : (∀ k, A k) →[S] A i :=
      { toFun := fun p ↦ p i, map_smul' := fun _ _ ↦ rfl }
    choose g hg using fun i : ι ↦ IsInjective.extension j hj ((proj i).comp f)
    refine ⟨{ toFun := fun v i ↦ g i v
              map_smul' := fun s v ↦ funext fun i ↦ (g i).map_smul s v },
      MulActionHom.ext fun u ↦ funext fun i ↦ MulActionHom.congr_fun (hg i) u⟩
/-- Explicit theorem form of product closure for `MulAction.IsInjective`. -/
theorem IsInjective.pi {S : Type u} {ι : Type w} {A : ι → Type v}
    [Monoid S] [∀ i, MulAction S (A i)] (h : ∀ i, IsInjective S (A i)) :
    IsInjective S (∀ i, A i) :=
  IsInjective.instPi
/-- The one-element trivial `S`-act `PUnit` is injective over every monoid `S`. -/
instance IsInjective.instPUnit (S : Type u) [Monoid S] : IsInjective S PUnit.{v + 1} where
  exists_extension _ _ _ _ _ _ f :=
    ⟨{ toFun := fun _ ↦ PUnit.unit, map_smul' := fun _ _ ↦ rfl },
     MulActionHom.ext fun u ↦ Subsingleton.elim _ (f u)⟩
/-- The one-element trivial `S`-act `PUnit` is absolutely pure over every monoid `S`. -/
@[simp] theorem isAbsolutelyPure_punit (S : Type u) [Monoid S] :
    IsAbsolutelyPure S PUnit.{v + 1} := IsInjective.isAbsolutelyPure
/-- The one-element trivial `S`-act `PUnit` is `n`-absolutely pure for every `n : ℕ`. -/
@[simp] theorem isNAbsolutelyPure_punit (S : Type u) [Monoid S] (n : ℕ) :
    IsNAbsolutelyPure S n PUnit.{v + 1} := isAbsolutelyPure_punit S n
/-- The one-element trivial `S`-act `PUnit` has local fixed points over every `S`. -/
@[simp] theorem hasLocalFixedPoints_punit (S : Type u) : HasLocalFixedPoints S PUnit.{v + 1} :=
  fun _ _ ↦ ⟨PUnit.unit, fun _ _ ↦ rfl⟩

end InjectiveActs

/-! ### 4. Retract Stability and Relative Finite-Presentation Criterion -/

section RetractAndRelativeFP

/-- Retracts preserve `MulAction.HasLocalFixedPoints`. -/
theorem HasLocalFixedPoints.of_isRetract {S A B : Type*} [SMul S A] [SMul S B]
    (hB : HasLocalFixedPoints S B) (hret : IsRetract S A B) : HasLocalFixedPoints S A := by
  rcases hret with ⟨_, r, _⟩
  intro T hT; obtain ⟨b, hb⟩ := hB hT
  exact ⟨r b, fun t ht ↦ by rw [← r.map_smul, hb t ht]⟩
/-- Equivariant bijections preserve `MulAction.HasLocalFixedPoints`. -/
theorem HasLocalFixedPoints.of_equiv {S A B : Type*} [SMul S A] [SMul S B]
    (hA : HasLocalFixedPoints S A) (e : A ≃[S] B) : HasLocalFixedPoints S B :=
  hA.of_isRetract (IsRetract.of_equiv e.symm)
/-- Equivariant bijections preserve and reflect `MulAction.HasLocalFixedPoints`. -/
theorem hasLocalFixedPoints_congr {S A B : Type*} [SMul S A] [SMul S B] (e : A ≃[S] B) :
    HasLocalFixedPoints S A ↔ HasLocalFixedPoints S B :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩
/-- **Retract Stability of `n`-Absolute Purity**: if `A` is a retract of `B` and `B` is
`n`-absolutely pure, then `A` is `n`-absolutely pure. -/
theorem IsNAbsolutelyPure.of_isRetract {S A B : Type*} [Monoid S] [MulAction S A] [MulAction S B]
    {n : ℕ} (hB : IsNAbsolutelyPure S n B) (hret : IsRetract S A B) :
    IsNAbsolutelyPure S n A :=
  let ⟨j, _, hr⟩ := hret
  fun _ hk _ hfin hcons ↦
    Equation.HasSolution.of_retract_mapConst hr (hB hk (hfin.image _) (hcons.mapConst j))
/-- Equivariant bijections preserve `MulAction.IsNAbsolutelyPure`. -/
theorem IsNAbsolutelyPure.of_equiv {S A B : Type*} [Monoid S] [MulAction S A] [MulAction S B]
    {n : ℕ} (hA : IsNAbsolutelyPure S n A) (e : A ≃[S] B) : IsNAbsolutelyPure S n B :=
  hA.of_isRetract (IsRetract.of_equiv e.symm)
/-- Equivariant bijections preserve and reflect `MulAction.IsNAbsolutelyPure`. -/
theorem isNAbsolutelyPure_congr {S A B : Type*} [Monoid S] [MulAction S A] [MulAction S B]
    {n : ℕ} (e : A ≃[S] B) : IsNAbsolutelyPure S n A ↔ IsNAbsolutelyPure S n B :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩
/-- **Retract Stability of Almost Purity**: if `A` is a retract of `B` and `B` is almost pure,
then `A` is almost pure. -/
theorem IsAlmostPure.of_isRetract {S A B : Type*} [Monoid S] [MulAction S A] [MulAction S B]
    (hB : IsAlmostPure S B) (hret : IsRetract S A B) : IsAlmostPure S A :=
  IsNAbsolutelyPure.of_isRetract hB hret
/-- Equivariant bijections preserve `MulAction.IsAlmostPure`. -/
theorem IsAlmostPure.of_equiv {S A B : Type*} [Monoid S] [MulAction S A] [MulAction S B]
    (hA : IsAlmostPure S A) (e : A ≃[S] B) : IsAlmostPure S B := IsNAbsolutelyPure.of_equiv hA e
/-- Equivariant bijections preserve and reflect `MulAction.IsAlmostPure`. -/
theorem isAlmostPure_congr {S A B : Type*} [Monoid S] [MulAction S A] [MulAction S B]
    (e : A ≃[S] B) : IsAlmostPure S A ↔ IsAlmostPure S B := isNAbsolutelyPure_congr e
/-- **Retract Stability of Absolute Purity**: if `A` is a retract of `B` and `B` is absolutely
pure, then `A` is absolutely pure. -/
theorem IsAbsolutelyPure.of_isRetract {S A B : Type*} [Monoid S] [MulAction S A] [MulAction S B]
    (hB : IsAbsolutelyPure S B) (hret : IsRetract S A B) : IsAbsolutelyPure S A :=
  fun n ↦ (hB n).of_isRetract hret
/-- Equivariant bijections preserve `MulAction.IsAbsolutelyPure`. -/
theorem IsAbsolutelyPure.of_equiv {S A B : Type*} [Monoid S] [MulAction S A] [MulAction S B]
    (hA : IsAbsolutelyPure S A) (e : A ≃[S] B) : IsAbsolutelyPure S B :=
  hA.of_isRetract (IsRetract.of_equiv e.symm)
/-- Equivariant bijections preserve and reflect `MulAction.IsAbsolutelyPure`. -/
theorem isAbsolutelyPure_congr {S A B : Type*} [Monoid S] [MulAction S A] [MulAction S B]
    (e : A ≃[S] B) : IsAbsolutelyPure S A ↔ IsAbsolutelyPure S B :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩
/-- Retracts of injective `S`-acts are injective. -/
theorem IsInjective.of_isRetract {S : Type u} {A : Type v} {B : Type w}
    [Monoid S] [MulAction S A] [MulAction S B] [IsInjective S B]
    (hret : IsRetract S A B) : IsInjective S A := by
  rcases hret with ⟨j, r, hr⟩
  refine ⟨fun _ _ _ _ ι hι f ↦ ?_⟩
  obtain ⟨gB, hgB⟩ := IsInjective.extension ι hι (j.comp f)
  exact ⟨r.comp gB, MulActionHom.ext fun u ↦ by
    simpa [hr] using congrArg r (MulActionHom.congr_fun hgB u)⟩
/-- Equivariant bijections preserve `MulAction.IsInjective`. -/
theorem IsInjective.of_equiv {S : Type u} {A : Type v} {B : Type w}
    [Monoid S] [MulAction S A] [MulAction S B] [IsInjective S A] (e : A ≃[S] B) :
    IsInjective S B := IsInjective.of_isRetract (B := A) (IsRetract.of_equiv e.symm)
/-- Equivariant bijections preserve and reflect `MulAction.IsInjective`. -/
theorem isInjective_congr {S : Type u} {A : Type v} {B : Type w}
    [Monoid S] [MulAction S A] [MulAction S B] (e : A ≃[S] B) :
    IsInjective S A ↔ IsInjective S B :=
  ⟨fun _ ↦ IsInjective.of_equiv e, fun _ ↦ IsInjective.of_equiv e.symm⟩
/-- Over an absolutely pure `S`-act `A`, every injective extension `A →[S] ρ.Quotient` defined by a
finitely generated congruence `ρ : SMulCon S (A ⊕ FreeAct S X)` (with `X` in any universe) admits
an `S`-equivariant retraction. -/
theorem IsAbsolutelyPure.isRetractOf_relativeFP {S : Type u} {A : Type v} {X : Type w}
    [Monoid S] [MulAction S A] (hA : IsAbsolutelyPure S A)
    {ρ : SMulCon S (A ⊕ FreeAct S X)} (hρ : ρ.FG)
    (hinj : Function.Injective (ρ.mk'.comp (MulActionHom.inl S A (FreeAct S X)))) :
    IsRetractOf S (ρ.mk'.comp (MulActionHom.inl S A (FreeAct S X))) := by
  rcases hρ with ⟨R, hR_fin, hρ_eq⟩
  let nonConst := {p : (A ⊕ FreeAct S X) × (A ⊕ FreeAct S X) //
    ¬ ∃ a₁ a₂ : A, p = (.inl a₁, .inl a₂)}
  let R' : Set nonConst := Subtype.val ⁻¹' R
  have hR'_fin : R'.Finite := hR_fin.preimage Subtype.coe_injective.injOn
  let E : Set (Equation S A X) := (Equation.equivTermPair S A X).symm '' R'
  have hE_fin : E.Finite := hR'_fin.image _
  have hκ_eq : Equation.kappaCon E = ρ := by
    rw [hρ_eq]
    refine le_antisymm (SMulCon.smulConGen_le.mpr ?_) (SMulCon.smulConGen_le.mpr ?_)
    · rintro _ _ ⟨_, ⟨q, hq, rfl⟩, rfl, rfl⟩
      have hpair : ((Equation.equivTermPair S A X)
          ((Equation.equivTermPair S A X).symm q)).1 = q.1 := by simp
      have hqR : q.1 ∈ R := hq
      rw [← hpair] at hqR
      exact SMulCon.rel_smulConGen_of hqR
    · intro p₁ p₂ hp
      by_cases hconst : ∃ a₁ a₂ : A, (p₁, p₂) = (.inl a₁, .inl a₂)
      · rcases hconst with ⟨a₁, a₂, hpair⟩
        injection hpair with hp₁ hp₂; subst hp₁ hp₂
        have hrel : ρ (.inl a₁) (.inl a₂) := hρ_eq ▸ SMulCon.rel_smulConGen_of hp
        have ha : a₁ = a₂ := hinj (ρ.eq_iff.mpr hrel)
        subst ha; exact (Equation.kappaCon E).refl _
      · let q : nonConst := ⟨(p₁, p₂), hconst⟩
        let e := (Equation.equivTermPair S A X).symm q
        have he : e ∈ E := ⟨q, hp, rfl⟩
        have hpair : (e.lhsTerm, e.rhsTerm) = (p₁, p₂) := by
          change ((Equation.equivTermPair S A X) e).1 = (p₁, p₂); simp [e, q]
        injection hpair with hl hr; rw [← hl, ← hr]
        exact Equation.rel_kappaCon_of_mem he
  subst hκ_eq
  have hcons : Equation.IsConsistent E := Equation.nuHom_injective_iff_isConsistent.mp hinj
  exact Equation.hasSolution_iff_isRetractOf_nuHom.mp (hA.hasSolution_of_finite hE_fin hcons)
/-- **Relative Finite-Presentation Retract Criterion for Absolute Purity**: an `S`-act `A` is
absolutely pure if and only if for every `n : ℕ` and every finitely generated congruence
`ρ : SMulCon S (A ⊕ FreeAct S (Fin n))` for which `ρ.mk'.comp MulActionHom.inl` is injective, `A`
is a retract of `ρ.Quotient` along `ρ.mk'.comp MulActionHom.inl`. -/
theorem isAbsolutelyPure_iff_retract_relativeFP {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] :
    IsAbsolutelyPure S A ↔
      ∀ (n : ℕ) (ρ : SMulCon S (A ⊕ FreeAct S (Fin n))),
        ρ.FG → Function.Injective (ρ.mk'.comp (MulActionHom.inl S A (FreeAct S (Fin n)))) →
          IsRetractOf S (ρ.mk'.comp (MulActionHom.inl S A (FreeAct S (Fin n)))) := by
  refine ⟨fun hA _ _ hρ hinj ↦ hA.isRetractOf_relativeFP hρ hinj, fun hret n ↦ ?_⟩
  rw [isNAbsolutelyPure_iff_fin]
  intro E hfin hcons
  exact Equation.hasSolution_iff_isRetractOf_nuHom.mpr <|
    hret n (Equation.kappaCon E) (Equation.kappaCon_fg_of_finite hfin)
      (Equation.nuHom_injective_iff_isConsistent.mpr hcons)
/-- Universe-polymorphic `[Finite X]` form of `MulAction.isAbsolutelyPure_iff_retract_relativeFP`.
-/
theorem isAbsolutelyPure_iff_retract_relativeFP_finite {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] :
    IsAbsolutelyPure S A ↔
      ∀ (X : Type w) [Finite X] (ρ : SMulCon S (A ⊕ FreeAct S X)),
        ρ.FG → Function.Injective (ρ.mk'.comp (MulActionHom.inl S A (FreeAct S X))) →
          IsRetractOf S (ρ.mk'.comp (MulActionHom.inl S A (FreeAct S X))) := by
  refine ⟨fun hA _ _ _ hρ hinj ↦ hA.isRetractOf_relativeFP hρ hinj, fun hret ↦ ?_⟩
  rw [isAbsolutelyPure_iff_forall_finite.{u, v, w}]
  intro X _ E hfin hcons
  exact Equation.hasSolution_iff_isRetractOf_nuHom.mpr <|
    hret X (Equation.kappaCon E) (Equation.kappaCon_fg_of_finite hfin)
      (Equation.nuHom_injective_iff_isConsistent.mpr hcons)

end RetractAndRelativeFP

/-! ### 5. Gould's Weak-Injectivity Diagram Criteria for Purity -/

section GouldDiagramCriteria

/-- A monoid act `M` over `S` is **finitely presented on at most `n` generators** if there exist
`k ≤ n` and a finitely generated congruence `ρ : SMulCon S (FreeAct S (Fin k))` with
`ρ.Quotient ≃[S] M`. -/
def FinitePresentationLE (S : Type*) [Monoid S] (n : ℕ) (M : Type*) [MulAction S M] : Prop :=
  ∃ (k : ℕ), k ≤ n ∧ ∃ (ρ : SMulCon S (FreeAct S (Fin k))),
    ρ.FG ∧ Nonempty (ρ.Quotient ≃[S] M)
/-- Definitional unfolding of `MulAction.FinitePresentationLE`. -/
theorem finitePresentationLE_def (S : Type*) [Monoid S] (n : ℕ) (M : Type*) [MulAction S M] :
    FinitePresentationLE S n M ↔
      ∃ (k : ℕ), k ≤ n ∧ ∃ (ρ : SMulCon S (FreeAct S (Fin k))),
        ρ.FG ∧ Nonempty (ρ.Quotient ≃[S] M) := Iff.rfl
/-- Monotonicity of `MulAction.FinitePresentationLE` in the generator bound `n`. -/
theorem FinitePresentationLE.mono {S M : Type*} [Monoid S] [MulAction S M] {m n : ℕ}
    (hmn : m ≤ n) (h : FinitePresentationLE S m M) : FinitePresentationLE S n M :=
  let ⟨k, hk, hrest⟩ := h; ⟨k, hk.trans hmn, hrest⟩
/-- Every `M` satisfying `FinitePresentationLE S n M` is finitely presented. -/
theorem FinitePresentationLE.finitePresentation {S M : Type*} [Monoid S] [MulAction S M] {n : ℕ}
    (h : FinitePresentationLE S n M) : FinitePresentation S M :=
  let ⟨k, _, ρ, hfg, he⟩ := h; ⟨k, ρ, hfg, he⟩
/-- `FinitePresentation S M` holds iff `FinitePresentationLE S n M` holds for some `n : ℕ`. -/
theorem finitePresentation_iff_exists_finitePresentationLE {S M : Type*}
    [Monoid S] [MulAction S M] :
    FinitePresentation S M ↔ ∃ n : ℕ, FinitePresentationLE S n M :=
  ⟨fun ⟨n, ρ, hfg, he⟩ ↦ ⟨n, n, le_refl n, ρ, hfg, he⟩, fun ⟨_, h⟩ ↦ h.finitePresentation⟩
/-- Equivariant bijections preserve `MulAction.FinitePresentationLE`. -/
theorem FinitePresentationLE.of_equiv {S M N : Type*} [Monoid S] [MulAction S M] [MulAction S N]
    {n : ℕ} (h : FinitePresentationLE S n M) (e : M ≃[S] N) : FinitePresentationLE S n N := by
  rcases h with ⟨k, hk, ρ, hfg, ⟨e₀⟩⟩; exact ⟨k, hk, ρ, hfg, ⟨e₀.trans e⟩⟩
/-- Every empty `S`-act satisfies `FinitePresentationLE S n M` for every `n : ℕ`. -/
theorem FinitePresentationLE.of_isEmpty {S M : Type*} [Monoid S] [MulAction S M] [IsEmpty M]
    (n : ℕ) : FinitePresentationLE S n M :=
  ⟨0, Nat.zero_le n, ⊥, SMulCon.fg_bot, ⟨SMulCon.quotientBotEquiv.trans
    { toFun := isEmptyElim, invFun := isEmptyElim, left_inv := isEmptyElim,
      right_inv := isEmptyElim, map_smul' := fun _ ↦ isEmptyElim }⟩⟩
/-- `FinitePresentationLE S 0 M` holds if and only if `M` is empty. -/
@[simp, grind =] theorem finitePresentationLE_zero_iff {S M : Type*} [Monoid S] [MulAction S M] :
    FinitePresentationLE S 0 M ↔ IsEmpty M := by
  refine ⟨fun ⟨k, hk, _, _, ⟨e⟩⟩ ↦ ?_, fun _ ↦ FinitePresentationLE.of_isEmpty 0⟩
  obtain rfl : k = 0 := Nat.le_zero.mp hk
  exact ⟨fun m ↦ (e.symm m).inductionOn isEmptyElim⟩
/-- Universe-polymorphic characterization of `FinitePresentationLE S n M` via a quotient of
`FreeAct S X` (`[Finite X]` in any universe `w` with `Nat.card X ≤ n`) by a finitely generated
congruence. -/
theorem finitePresentationLE_iff_exists_finite_quotient {S : Type u} {M : Type v}
    [Monoid S] [MulAction S M] {n : ℕ} :
    FinitePresentationLE S n M ↔
      ∃ (X : Type w) (_ : Finite X) (ρ : SMulCon S (FreeAct S X)),
        Nat.card X ≤ n ∧ ρ.FG ∧ Nonempty (ρ.Quotient ≃[S] M) := by
  refine ⟨fun ⟨k, hk, ρ, hfg, ⟨e⟩⟩ ↦ ?_, fun ⟨X, hX, ρ, hcard, hfg, ⟨e⟩⟩ ↦ ?_⟩
  · let eVar := FreeAct.congrVar S (Equiv.ulift : ULift.{w} (Fin k) ≃ Fin k).symm
    have hcard : Nat.card (ULift.{w} (Fin k)) ≤ n := by
      rwa [Nat.card_congr Equiv.ulift, Nat.card_fin]
    exact ⟨ULift.{w} (Fin k), inferInstance, SMulCon.congr eVar ρ, hcard,
      (SMulCon.fg_congr_iff eVar).mpr hfg, ⟨(SMulCon.quotientCongr eVar ρ).symm.trans e⟩⟩
  · let _ : Fintype X := Fintype.ofFinite X
    let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    let eVar := FreeAct.congrVar S eX
    have hk : Fintype.card X ≤ n := by rwa [← Nat.card_eq_fintype_card]
    exact ⟨Fintype.card X, hk, SMulCon.congr eVar ρ, (SMulCon.fg_congr_iff eVar).mpr hfg,
      ⟨(SMulCon.quotientCongr eVar ρ).symm.trans e⟩⟩
/-- For `[Finite X]` with `Nat.card X ≤ n` and `hρ : ρ.FG`, `ρ.Quotient` satisfies
`FinitePresentationLE S n ρ.Quotient`. -/
theorem finitePresentationLE_quotient_freeAct {S : Type u} {X : Type w} [Monoid S] [Finite X]
    {n : ℕ} (hcard : Nat.card X ≤ n) {ρ : SMulCon S (FreeAct S X)} (hρ : ρ.FG) :
    FinitePresentationLE S n ρ.Quotient :=
  finitePresentationLE_iff_exists_finite_quotient.mpr
    ⟨X, inferInstance, ρ, hcard, hρ, ⟨MulActionEquiv.refl S _⟩⟩
/-- `FinitePresentationLE S 1 M` holds if and only if `M` is empty or `M` is both finitely
presented and monogenic. -/
theorem finitePresentationLE_one_iff {S M : Type*} [Monoid S] [MulAction S M] :
    FinitePresentationLE S 1 M ↔ IsEmpty M ∨ (FinitePresentation S M ∧ IsMonogenic S M) := by
  refine ⟨fun ⟨k, hk, ρ, hfg, ⟨e⟩⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · exact Or.inl ⟨fun m ↦ (e.symm m).inductionOn isEmptyElim⟩
    · have hmono_free : IsMonogenic S (FreeAct S (Fin 1)) :=
        ⟨FreeAct.of S 0, fun ⟨i, s⟩ ↦ ⟨s, by rw [Subsingleton.elim i 0, FreeAct.smul_of]⟩⟩
      exact Or.inr ⟨⟨1, ρ, hfg, ⟨e⟩⟩,
        (hmono_free.of_surjective ρ.mk' ρ.mk'_surjective).of_equiv e⟩
  · rcases h with hEmpty | ⟨hfp, hmono⟩
    · exact FinitePresentationLE.of_isEmpty 1
    · obtain ⟨f, hf⟩ : ∃ f : S →[S] M, Function.Surjective f :=
        (isMonogenic_tfae S M).out 1 2 |>.mp hmono
      let eFinUnit : Fin 1 ≃ Unit :=
        { toFun := fun _ ↦ (), invFun := fun _ ↦ 0,
          left_inv := fun i ↦ Subsingleton.elim _ i, right_inv := fun u ↦ Subsingleton.elim _ u }
      let e₁ : FreeAct S (Fin 1) ≃[S] S := (FreeAct.congrVar S eFinUnit).trans (FreeAct.unitEquiv S)
      let π : FreeAct S (Fin 1) →[S] M := f.comp e₁.toMulActionHom
      have hπ : Function.Surjective π := hf.comp e₁.surjective
      exact ⟨1, le_refl 1, SMulCon.ker π, hfp.ker_fg π hπ,
        ⟨SMulCon.quotientKerEquivOfSurjective π hπ⟩⟩
/-- **Gould's Diagram Extension (`n`-Absolutely Pure Acts, Universe-Polymorphic Form)**: if `A` is
`n`-absolutely pure, `M` is finitely presented on at most `n` generators, `B` is finitely
generated, and `ι : B →[S] M` is injective (`B : Type w₁`, `M : Type w₂`), then every
`θ : B →[S] A` extends along `ι` to `ψ : M →[S] A` with `ψ.comp ι = θ`. -/
theorem IsNAbsolutelyPure.exists_extension_of_fg {S : Type u} {A : Type v}
    {B : Type w₁} {M : Type w₂} [Monoid S] [MulAction S A] [MulAction S B] [MulAction S M]
    {n : ℕ} (hA : IsNAbsolutelyPure S n A) (hM : FinitePresentationLE S n M)
    (hB : FG S B) {ι : B →[S] M} (hι : Function.Injective ι) (θ : B →[S] A) :
    ∃ ψ : M →[S] A, ψ.comp ι = θ := by
  rcases hM with ⟨k, hk, ρ, ⟨H, hH_fin, hρ_eq⟩, ⟨eM⟩⟩
  rcases Nat.eq_zero_or_pos k with rfl | _
  · have _ : IsEmpty M := ⟨fun m ↦ (eM.symm m).inductionOn isEmptyElim⟩
    have _ : IsEmpty B := ⟨fun b ↦ isEmptyElim (ι b)⟩
    exact ⟨⟨isEmptyElim, fun _ ↦ isEmptyElim⟩, MulActionHom.ext isEmptyElim⟩
  · let ι' : B →[S] ρ.Quotient := eM.symm.toMulActionHom.comp ι
    have hι' : Function.Injective ι' := eM.symm.injective.comp hι
    obtain ⟨G, hG_fin, hG_gen⟩ := fg_iff_exists_finite_generating_set.mp hB
    choose rep hrep using fun b : B ↦ ρ.mk'_surjective (ι' b)
    let E_H : Set (Equation S A (Fin k)) :=
      (fun p : FreeAct S (Fin k) × FreeAct S (Fin k) ↦
        Equation.varEq p.1.var p.1.scalar p.2.var p.2.scalar) '' H
    let E_G : Set (Equation S A (Fin k)) :=
      (fun g : B ↦ Equation.varConst (rep g).var (rep g).scalar (θ g)) '' G
    have hcons : Equation.IsConsistent (E_H ∪ E_G) := by
      let η₁ := Amalgam.inl θ ι'; let η₂ := Amalgam.inr θ ι'
      let c : Fin k → Amalgam θ ι' := fun x ↦ η₂ (ρ.mk' (FreeAct.of S x))
      have hsmul_c : ∀ u : FreeAct S (Fin k), u.scalar • c u.var = η₂ (ρ.mk' u) := fun u ↦ by
        change u.scalar • η₂ (ρ.mk' (FreeAct.of S u.var)) = η₂ (ρ.mk' u)
        rw [← η₂.map_smul, ← ρ.mk'.map_smul, FreeAct.smul_of_var]
      refine Equation.IsConsistent.of_extension η₁
        (Amalgam.inl_injective_of_right_injective hι') (b := c) ?_
      rintro _ (⟨⟨u, v⟩, huv, rfl⟩ | ⟨g, _, rfl⟩)
      · change u.scalar • c u.var = v.scalar • c v.var
        rw [hsmul_c u, hsmul_c v, ρ.eq_iff.mpr (hρ_eq ▸ SMulCon.rel_smulConGen_of huv)]
      · change (rep g).scalar • c (rep g).var = η₁ (θ g)
        rw [hsmul_c (rep g), hrep g, Amalgam.inl_apply_eq_inr_apply]
    obtain ⟨a, ha⟩ := hA hk ((hH_fin.image _).union (hG_fin.image _)) hcons
    have hker : ρ ≤ SMulCon.ker (FreeAct.lift a) := hρ_eq ▸
      SMulCon.smulConGen_le.mpr fun u v huv ↦ ha _ (Or.inl ⟨(u, v), huv, rfl⟩)
    let ψ' : ρ.Quotient →[S] A := ρ.lift (FreeAct.lift a) hker
    refine ⟨ψ'.comp eM.symm.toMulActionHom, MulActionHom.ext fun b ↦ ?_⟩
    obtain ⟨g, hg, s, rfl⟩ := hG_gen b
    have hg_eq : ψ' (ι' g) = θ g := by rw [← hrep g]; exact ha _ (Or.inr ⟨g, hg, rfl⟩)
    change ψ' (ι' (s • g)) = θ (s • g); rw [ι'.map_smul, ψ'.map_smul, θ.map_smul, hg_eq]
/-- Sub-act convenience form of `IsNAbsolutelyPure.exists_extension_of_fg`. -/
theorem IsNAbsolutelyPure.exists_subact_extension_of_fg {S : Type u} {A : Type v} {M : Type w}
    [Monoid S] [MulAction S A] [MulAction S M] {n : ℕ} (hA : IsNAbsolutelyPure S n A)
    (hM : FinitePresentationLE S n M) {B : SubMulAction S M} (hB : B.FG) (θ : B →[S] A) :
    ∃ ψ : M →[S] A, ψ.comp B.subtype = θ :=
  hA.exists_extension_of_fg hM (SubMulAction.fg_iff_mulAction_fg.mp hB) Subtype.coe_injective θ
/-- **Gould's Weak-Injectivity Diagram Criterion (`n`-Absolutely Pure Acts, Sub-Act Form)**: `A` is
`n`-absolutely pure if and only if every `S`-morphism `θ : B →[S] A` from a finitely generated
sub-act `B` of an act `M : Type u` with `FinitePresentationLE S n M` extends to `M →[S] A`. -/
theorem isNAbsolutelyPure_iff_subact_extension {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] {n : ℕ} :
    IsNAbsolutelyPure S n A ↔
      ∀ (M : Type u) [MulAction S M], FinitePresentationLE S n M →
        ∀ (B : SubMulAction S M), B.FG → ∀ (θ : B →[S] A),
          ∃ ψ : M →[S] A, ψ.comp B.subtype = θ := by
  refine ⟨fun hA _ _ hM _ hB θ ↦ hA.exists_subact_extension_of_fg hM hB θ,
    fun hdiag k hk E hfin hcons ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := hdiag (Equation.varQuot E)
    ⟨k, hk, Equation.rhoCon E, Equation.rhoCon_fg_of_finite hfin, ⟨MulActionEquiv.refl S _⟩⟩
    (Equation.constSubact E) (Equation.constSubact_fg_of_finite hfin) (Equation.thetaHom hcons)
  have htfae := (Equation.hasSolution_tfae hcons).out 3 1
  exact htfae.mp ⟨ψ, hψ⟩
/-- **Gould's Weak-Injectivity Diagram Criterion (`n`-Absolutely Pure Acts, Injective-Morphism
Form)**: `A` is `n`-absolutely pure if and only if every `S`-morphism `θ : B →[S] A` extends along
any injective `S`-morphism `ι : B →[S] M` (`B, M : Type u`) with `FG S B` and
`FinitePresentationLE S n M`. -/
theorem isNAbsolutelyPure_iff_injective_extension {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] {n : ℕ} :
    IsNAbsolutelyPure S n A ↔
      ∀ (B M : Type u) [MulAction S B] [MulAction S M], FG S B → FinitePresentationLE S n M →
        ∀ (ι : B →[S] M), Function.Injective ι → ∀ (θ : B →[S] A), ∃ ψ : M →[S] A, ψ.comp ι = θ :=
  ⟨fun hA _ _ _ _ hB hM _ hι θ ↦ hA.exists_extension_of_fg hM hB hι θ,
   fun hdiag ↦ isNAbsolutelyPure_iff_subact_extension.mpr fun M _ hM B hB θ ↦
     hdiag B M (SubMulAction.fg_iff_mulAction_fg.mp hB) hM B.subtype Subtype.coe_injective θ⟩
/-- **Gould's Diagram Extension (Almost Pure Acts, Universe-Polymorphic Form)**: if `A` is almost
pure, `M` is finitely presented and monogenic, `B` is finitely generated, and `ι : B →[S] M` is
injective (`B : Type w₁`, `M : Type w₂`), then every `θ : B →[S] A` extends along `ι`. -/
theorem IsAlmostPure.exists_extension_of_isMonogenic {S : Type u} {A : Type v}
    {B : Type w₁} {M : Type w₂} [Monoid S] [MulAction S A] [MulAction S B] [MulAction S M]
    (hA : IsAlmostPure S A) (hfp : FinitePresentation S M) (hmono : IsMonogenic S M)
    (hB : FG S B) {ι : B →[S] M} (hι : Function.Injective ι) (θ : B →[S] A) :
    ∃ ψ : M →[S] A, ψ.comp ι = θ :=
  IsNAbsolutelyPure.exists_extension_of_fg hA
    (finitePresentationLE_one_iff.mpr (Or.inr ⟨hfp, hmono⟩)) hB hι θ
/-- Sub-act convenience form of `IsAlmostPure.exists_extension_of_isMonogenic`. -/
theorem IsAlmostPure.exists_subact_extension_of_isMonogenic {S : Type u} {A : Type v} {M : Type w}
    [Monoid S] [MulAction S A] [MulAction S M] (hA : IsAlmostPure S A)
    (hfp : FinitePresentation S M) (hmono : IsMonogenic S M)
    {B : SubMulAction S M} (hB : B.FG) (θ : B →[S] A) : ∃ ψ : M →[S] A, ψ.comp B.subtype = θ :=
  hA.exists_extension_of_isMonogenic hfp hmono (SubMulAction.fg_iff_mulAction_fg.mp hB)
    Subtype.coe_injective θ
/-- **Gould's Weak-Injectivity Diagram Criterion (Almost Pure Acts, Sub-Act Form)**: `A` is almost
pure if and only if every `S`-morphism `θ : B →[S] A` from a finitely generated sub-act `B` of a
finitely presented monogenic `S`-act `M : Type u` extends to `M →[S] A` (note that `M = S, B = ⊥`
already forces `Nonempty A`). -/
theorem isAlmostPure_iff_subact_extension_monogenic {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] :
    IsAlmostPure S A ↔
      ∀ (M : Type u) [MulAction S M], FinitePresentation S M → IsMonogenic S M →
        ∀ (B : SubMulAction S M), B.FG → ∀ (θ : B →[S] A),
          ∃ ψ : M →[S] A, ψ.comp B.subtype = θ := by
  rw [isAlmostPure_def, isNAbsolutelyPure_iff_subact_extension]
  refine ⟨fun h M _ hfp hmono B hB θ ↦
      h M (finitePresentationLE_one_iff.mpr (Or.inr ⟨hfp, hmono⟩)) B hB θ,
    fun h M _ hM B hB θ ↦ ?_⟩
  rcases finitePresentationLE_one_iff.mp hM with hEmpty | ⟨hfp, hmono⟩
  · have _ : IsEmpty B := ⟨fun b ↦ isEmptyElim b.1⟩
    exact ⟨⟨isEmptyElim, fun _ ↦ isEmptyElim⟩, MulActionHom.ext isEmptyElim⟩
  · exact h M hfp hmono B hB θ
/-- **Gould's Weak-Injectivity Diagram Criterion (Almost Pure Acts, Injective-Morphism Form)**:
`A` is almost pure if and only if every `S`-morphism `θ : B →[S] A` extends along any injective
`S`-morphism `ι : B →[S] M` (`B, M : Type u`) with `FG S B`, `FinitePresentation S M`, and
`IsMonogenic S M`. -/
theorem isAlmostPure_iff_injective_extension_monogenic {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] :
    IsAlmostPure S A ↔
      ∀ (B M : Type u) [MulAction S B] [MulAction S M],
        FG S B → FinitePresentation S M → IsMonogenic S M →
        ∀ (ι : B →[S] M), Function.Injective ι → ∀ (θ : B →[S] A), ∃ ψ : M →[S] A, ψ.comp ι = θ :=
  ⟨fun hA _ _ _ _ hB hfp hmono _ hι θ ↦ hA.exists_extension_of_isMonogenic hfp hmono hB hι θ,
   fun hdiag ↦ isAlmostPure_iff_subact_extension_monogenic.mpr fun M _ hfp hmono B hB θ ↦
     hdiag B M (SubMulAction.fg_iff_mulAction_fg.mp hB) hfp hmono B.subtype Subtype.coe_injective θ⟩
/-- **Gould's Diagram Extension (Absolutely Pure Acts, Universe-Polymorphic Form)**: if `A` is
absolutely pure, `M` is finitely presented, `B` is finitely generated, and `ι : B →[S] M` is
injective (`B : Type w₁`, `M : Type w₂`), then every `θ : B →[S] A` extends along `ι`. -/
theorem IsAbsolutelyPure.exists_extension_of_fg {S : Type u} {A : Type v}
    {B : Type w₁} {M : Type w₂} [Monoid S] [MulAction S A] [MulAction S B] [MulAction S M]
    (hA : IsAbsolutelyPure S A) (hM : FinitePresentation S M) (hB : FG S B)
    {ι : B →[S] M} (hι : Function.Injective ι) (θ : B →[S] A) : ∃ ψ : M →[S] A, ψ.comp ι = θ :=
  let ⟨n, hn⟩ := finitePresentation_iff_exists_finitePresentationLE.mp hM
  (hA n).exists_extension_of_fg hn hB hι θ
/-- Sub-act convenience form of `IsAbsolutelyPure.exists_extension_of_fg`. -/
theorem IsAbsolutelyPure.exists_subact_extension_of_fg {S : Type u} {A : Type v} {M : Type w}
    [Monoid S] [MulAction S A] [MulAction S M] (hA : IsAbsolutelyPure S A)
    (hM : FinitePresentation S M) {B : SubMulAction S M} (hB : B.FG) (θ : B →[S] A) :
    ∃ ψ : M →[S] A, ψ.comp B.subtype = θ :=
  hA.exists_extension_of_fg hM (SubMulAction.fg_iff_mulAction_fg.mp hB) Subtype.coe_injective θ
/-- **Gould's Weak-Injectivity Diagram Criterion (Absolutely Pure Acts, Sub-Act Form)**: `A` is
absolutely pure if and only if every `S`-morphism `θ : B →[S] A` from a finitely generated sub-act
`B` of a finitely presented `S`-act `M : Type u` extends to `M →[S] A`. -/
theorem isAbsolutelyPure_iff_subact_extension {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] :
    IsAbsolutelyPure S A ↔
      ∀ (M : Type u) [MulAction S M], FinitePresentation S M →
        ∀ (B : SubMulAction S M), B.FG → ∀ (θ : B →[S] A),
          ∃ ψ : M →[S] A, ψ.comp B.subtype = θ := by
  refine ⟨fun hA _ _ hM _ hB θ ↦ hA.exists_subact_extension_of_fg hM hB θ, fun hdiag n ↦ ?_⟩
  rw [isNAbsolutelyPure_iff_subact_extension]
  exact fun M _ hM B hB θ ↦ hdiag M hM.finitePresentation B hB θ
/-- **Gould's Weak-Injectivity Diagram Criterion (Absolutely Pure Acts, Injective-Morphism Form)**:
`A` is absolutely pure if and only if every `S`-morphism `θ : B →[S] A` extends along any injective
`S`-morphism `ι : B →[S] M` (`B, M : Type u`) with `FG S B` and `FinitePresentation S M`. -/
theorem isAbsolutelyPure_iff_injective_extension {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] :
    IsAbsolutelyPure S A ↔
      ∀ (B M : Type u) [MulAction S B] [MulAction S M], FG S B → FinitePresentation S M →
        ∀ (ι : B →[S] M), Function.Injective ι → ∀ (θ : B →[S] A), ∃ ψ : M →[S] A, ψ.comp ι = θ :=
  ⟨fun hA _ _ _ _ hB hM _ hι θ ↦ hA.exists_extension_of_fg hM hB hι θ,
   fun hdiag ↦ isAbsolutelyPure_iff_subact_extension.mpr fun M _ hM B hB θ ↦
     hdiag B M (SubMulAction.fg_iff_mulAction_fg.mp hB) hM B.subtype Subtype.coe_injective θ⟩

end GouldDiagramCriteria

/-! ### 6. Separating Witnesses (`\label{ex:ma-purity-witnesses}`) -/

section Witnesses

private inductive OrthogonalIdemMonoid : Type | one | zero | idem (k : ℕ) deriving DecidableEq
private def orthoMul : OrthogonalIdemMonoid → OrthogonalIdemMonoid → OrthogonalIdemMonoid
  | .one, s => s | .zero, _ => .zero
  | .idem k, .one => .idem k | .idem _, .zero => .zero
  | .idem k, .idem l => if k = l then .idem k else .zero
@[simp] private theorem orthoMul_one (s : OrthogonalIdemMonoid) : orthoMul s .one = s := by
  cases s <;> rfl
@[simp] private theorem orthoMul_zero (s : OrthogonalIdemMonoid) : orthoMul s .zero = .zero := by
  cases s <;> rfl
private instance instCommMonoidOrthogonalIdem : CommMonoid OrthogonalIdemMonoid where
  mul := orthoMul
  one := .one
  one_mul s := by cases s <;> rfl
  mul_one := orthoMul_one
  mul_comm a b := by
    change orthoMul a b = orthoMul b a
    rcases a with _ | _ | i <;> rcases b with _ | _ | j <;> try rfl
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij; simp [orthoMul, hij, hji]
  mul_assoc a b c := by
    change orthoMul (orthoMul a b) c = orthoMul a (orthoMul b c)
    cases a <;> cases b <;> cases c <;> try rfl
    · exact orthoMul_one _
    · exact orthoMul_zero _
    · dsimp only [orthoMul]; split_ifs <;> dsimp only [orthoMul] <;> split_ifs <;> try rfl
      all_goals omega
private def orthoActScalar (k : ℕ) : OrthogonalIdemMonoid → Bool
  | .one => true | .zero => false | .idem l => decide (l = k)
private theorem orthoActScalar_mul (k : ℕ) (a b : OrthogonalIdemMonoid) :
    orthoActScalar k (a * b) = (orthoActScalar k a && orthoActScalar k b) := by
  cases a <;> cases b <;> simp only [HMul.hMul, Mul.mul, orthoMul, orthoActScalar,
    Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false]
  split_ifs with hij
  · subst hij; exact (Bool.and_self _).symm
  · cases hik : decide (_ = k) <;> cases hjk : decide (_ = k) <;> simp_all

@[ext] private structure CoordAct (k : ℕ) where val : Bool
private instance instMulActionCoordAct (k : ℕ) :
    MulAction OrthogonalIdemMonoidᵐᵒᵖ (CoordAct k) where
  smul t x := ⟨x.val && orthoActScalar k t.unop⟩
  one_smul x := CoordAct.ext (Bool.and_true x.val)
  mul_smul t₁ t₂ x := CoordAct.ext <| by
    change (x.val && orthoActScalar k (t₂.unop * t₁.unop)) =
      ((x.val && orthoActScalar k t₂.unop) && orthoActScalar k t₁.unop)
    rw [orthoActScalar_mul, Bool.and_assoc]
private instance instIsInjectiveCoordAct (k : ℕ) :
    IsInjective OrthogonalIdemMonoidᵐᵒᵖ (CoordAct k) where
  exists_extension {_ _} _ _ ι hι f := by
    classical
    let ek : OrthogonalIdemMonoidᵐᵒᵖ := MulOpposite.op (.idem k)
    let z0 : OrthogonalIdemMonoidᵐᵒᵖ := MulOpposite.op .zero
    let gFun : _ → CoordAct k := fun v ↦ ⟨decide (∃ u, ι u = ek • v ∧ (f u).val = true)⟩
    have hz0_not : ∀ v u, ι u = z0 • v → (f u).val ≠ true := fun v u hu hfu ↦ by
      have hz0_u : z0 • u = u := hι (by rw [ι.map_smul, hu, ← mul_smul]; rfl)
      have hval := congrArg CoordAct.val (f.map_smul z0 u)
      rw [hz0_u] at hval; change (f u).val = ((f u).val && false) at hval
      rw [Bool.and_false, hfu] at hval; cases hval
    have hg_smul : ∀ (t : OrthogonalIdemMonoidᵐᵒᵖ) (v), gFun (t • v) = t • gFun v := by
      intro t v; induction t using MulOpposite.rec' with | h s =>
      refine CoordAct.ext ?_; cases s with
      | one =>
        change decide (∃ u, ι u = ek • ((1 : OrthogonalIdemMonoidᵐᵒᵖ) • v) ∧ (f u).val = true) =
          (decide (∃ u, ι u = ek • v ∧ (f u).val = true) && true)
        rw [one_smul, Bool.and_true]
      | zero =>
        change decide (∃ u, ι u = ek • (z0 • v) ∧ (f u).val = true) = (_ && false)
        rw [Bool.and_false, decide_eq_false_iff_not]; rintro ⟨u, hu, hfu⟩
        rw [← mul_smul] at hu; exact hz0_not v u hu hfu
      | idem l =>
        by_cases hlk : l = k
        · subst hlk
          change decide (∃ u, ι u = ek • (ek • v) ∧ (f u).val = true) = (_ && decide (l = l))
          have hek_idem : ek * ek = ek := by
            change MulOpposite.op (orthoMul (.idem l) (.idem l)) = ek; simp [orthoMul, ek]
          have hll : decide (l = l) = true := by simp
          rw [← mul_smul, hek_idem, hll, Bool.and_true]
        · have hfalse : orthoActScalar k (.idem l) = false := by simp [orthoActScalar, hlk]
          change decide (∃ u, ι u = ek • (MulOpposite.op (OrthogonalIdemMonoid.idem l) • v) ∧
            (f u).val = true) = (_ && orthoActScalar k (.idem l))
          rw [hfalse, Bool.and_false, decide_eq_false_iff_not]; rintro ⟨u, hu, hfu⟩
          have hek_el : ek * MulOpposite.op (OrthogonalIdemMonoid.idem l) = z0 := by
            change MulOpposite.op (orthoMul (.idem l) (.idem k)) = z0; simp [orthoMul, hlk, z0]
          rw [← mul_smul, hek_el] at hu; exact hz0_not v u hu hfu
    refine ⟨⟨gFun, hg_smul⟩, MulActionHom.ext fun u₀ ↦ CoordAct.ext ?_⟩
    change decide (∃ u, ι u = ek • ι u₀ ∧ (f u).val = true) = (f u₀).val
    cases hfu₀ : (f u₀).val
    · rw [decide_eq_false_iff_not]; rintro ⟨u, hu, hfu⟩
      rw [← ι.map_smul] at hu; have hu_eq : u = ek • u₀ := hι hu; subst hu_eq
      have hval := congrArg CoordAct.val (f.map_smul ek u₀)
      rw [hfu] at hval; change true = ((f u₀).val && orthoActScalar k (.idem k)) at hval
      rw [hfu₀, Bool.false_and] at hval; cases hval
    · rw [decide_eq_true_iff]; refine ⟨ek • u₀, ι.map_smul ek u₀, ?_⟩
      rw [f.map_smul]; change ((f u₀).val && orthoActScalar k (.idem k)) = true
      simp [hfu₀, orthoActScalar]

/-- Domain-authentic `[Nontrivial]` positive witness for `MulAction.IsInjective` (and hence for
`IsAbsolutelyPure`, `IsNAbsolutelyPure`, `IsAlmostPure`, and `HasLocalLeftZeros`). -/
theorem exists_nontrivial_isInjective :
    ∃ (S : Type) (_ : CommMonoid S) (P : Type) (_ : MulAction Sᵐᵒᵖ P) (_ : Nontrivial P),
      IsInjective Sᵐᵒᵖ P ∧ IsAbsolutelyPure Sᵐᵒᵖ P :=
  ⟨OrthogonalIdemMonoid, inferInstance, CoordAct 0, inferInstance,
   ⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ by cases h⟩⟩, inferInstance, IsInjective.isAbsolutelyPure⟩
/-- **Separating Absolute Purity from Injectivity**: there exist a commutative monoid `S` and a
`[Nontrivial]` right `S`-act `A` that is **absolutely pure** (`IsAbsolutelyPure Sᵐᵒᵖ A`) yet **not
injective** (`¬ IsInjective Sᵐᵒᵖ A`), witnessed by an infinite consistent single-variable system
`E : Set (RightEquation S A (Fin 1))` having no solution in `A`. -/
theorem exists_isAbsolutelyPure_and_infinite_consistent_no_solution :
    ∃ (S : Type) (_ : CommMonoid S) (A : Type) (_ : MulAction Sᵐᵒᵖ A) (_ : Nontrivial A),
      IsAbsolutelyPure Sᵐᵒᵖ A ∧ ¬ IsInjective Sᵐᵒᵖ A ∧
        ∃ E : Set (RightEquation S A (Fin 1)),
          Equation.IsConsistent E ∧ ¬ Equation.HasSolution E := by
  classical
  let S := OrthogonalIdemMonoid
  let P := ∀ k : ℕ, CoordAct k
  let Asub : SubMulAction Sᵐᵒᵖ P :=
    { carrier := {p : P | {k : ℕ | (p k).val = true}.Finite}
      smul_mem' := fun t p hp ↦ hp.subset fun k hk ↦ by
        change ((p k).val && orthoActScalar k t.unop) = true at hk
        exact (Bool.and_eq_true _ _).mp hk |>.1 }
  let zeroA : Asub := ⟨fun _ ↦ ⟨false⟩, Set.finite_empty.subset fun _ hk ↦ by cases hk⟩
  let delta (m : ℕ) : Asub := ⟨fun k ↦ ⟨decide (k = m)⟩,
    (Set.finite_singleton m).subset fun k hk ↦ by simpa using hk⟩
  have hnontriv : Nontrivial Asub := ⟨⟨zeroA, delta 0, fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0; simp [zeroA, delta] at h0⟩⟩
  let E_inf : Set (RightEquation S Asub (Fin 1)) :=
    Set.range fun m : ℕ ↦ RightEquation.varConst' 0 (.idem m) (delta m)
  have hcons_inf : Equation.IsConsistent E_inf := by
    refine Equation.IsConsistent.of_extension Asub.subtype Subtype.coe_injective
      (b := fun _ _ ↦ ⟨true⟩) ?_
    rintro _ ⟨m, rfl⟩; dsimp only; rw [RightEquation.varConst'_def, Equation.holdsIn_varConst]
    ext k; change (true && orthoActScalar k (.idem m)) = decide (k = m)
    simp [orthoActScalar, eq_comm]
  have hnotsol_inf : ¬ Equation.HasSolution E_inf := by
    rintro ⟨sol, hsol⟩
    let F := (sol 0).2.toFinset
    let m : ℕ := F.sup id + 1
    have hm_not : m ∉ F := fun hm ↦ by have : m ≤ F.sup id := Finset.le_sup (f := id) hm; omega
    have hm_false : ((sol 0).1 m).val = false := by
      cases hval : ((sol 0).1 m).val
      · rfl
      · exact (hm_not ((sol 0).2.mem_toFinset.mpr hval)).elim
    have heq := hsol (RightEquation.varConst' 0 (.idem m) (delta m)) ⟨m, rfl⟩
    rw [RightEquation.varConst'_def, Equation.holdsIn_varConst] at heq
    have hcoord := congrArg CoordAct.val (congrFun (congrArg Subtype.val heq) m)
    change (((sol 0).1 m).val && orthoActScalar m (.idem m)) = decide (m = m) at hcoord
    simp [hm_false, orthoActScalar] at hcoord
  have hnot_inj : ¬ IsInjective Sᵐᵒᵖ Asub := fun _ ↦
    hnotsol_inf (IsInjective.hasSolution_of_isConsistent (S := Sᵐᵒᵖ) (A := Asub) hcons_inf)
  have hpure : IsAbsolutelyPure Sᵐᵒᵖ Asub := by
    intro n; rw [isNAbsolutelyPure_iff_fin]; intro E hE_fin hE_cons
    rcases hE_cons with ⟨B, _, ι, b, hι, hb⟩
    obtain ⟨Φ, hΦ⟩ := IsInjective.extension (A := P) ι hι Asub.subtype
    let p : Fin n → P := Φ ∘ b
    have hp_sol : Equation.IsSolutionIn E Asub.subtype p := by
      have hcomp : (Φ ∘ ι : Asub → P) = Asub.subtype := congrArg DFunLike.coe hΦ
      rw [← hcomp]; exact hb.map_hom Φ
    let idemSupp : Sᵐᵒᵖ → Set ℕ := fun t ↦ match t.unop with
      | .idem l => {l} | .one | .zero => ∅
    have hidem_fin : ∀ t : Sᵐᵒᵖ, (idemSupp t).Finite := fun t ↦ by
      cases h : t.unop <;> simp [idemSupp, h]
    let K : Set ℕ :=
      (⋃ t ∈ Equation.supportScalars E, idemSupp t) ∪
      (⋃ c ∈ Equation.supportConstants E, {k : ℕ | (c.1 k).val = true})
    have hK_fin : K.Finite :=
      ((Equation.supportScalars_finite_of_finite hE_fin).biUnion fun t _ ↦ hidem_fin t).union
        ((Equation.supportConstants_finite_of_finite hE_fin).biUnion fun c _ ↦ c.2)
    let a : Fin n → Asub := fun x ↦ ⟨fun k ↦ if k ∈ K then p x k else ⟨false⟩,
      hK_fin.subset fun k hk ↦ by dsimp at hk; split_ifs at hk with hmem; exact hmem⟩
    have hsmul_in : ∀ {t : Sᵐᵒᵖ} {k : ℕ} (x : Fin n), k ∈ K →
        ((t • a x).1 k).val = ((t • p x) k).val := by
      intro t k x hk
      change ((if k ∈ K then p x k else ⟨false⟩).val && orthoActScalar k t.unop) = _
      split_ifs; rfl
    have hsmul_out : ∀ {t : Sᵐᵒᵖ} {k : ℕ} (x : Fin n), k ∉ K → ((t • a x).1 k).val = false := by
      intro t k x hk
      change ((if k ∈ K then p x k else ⟨false⟩).val && orthoActScalar k t.unop) = false
      split_ifs; rfl
    have hconst_out : ∀ {c : Asub} {k : ℕ},
        c ∈ Equation.supportConstants E → k ∉ K → (c.1 k).val = false := by
      intro c k hc hk; cases hval : (c.1 k).val
      · rfl
      · exact (hk (Or.inr (Set.mem_iUnion₂.mpr ⟨c, hc, hval⟩))).elim
    refine ⟨a, fun e he ↦ ?_⟩
    have hco := Equation.constants_subset_supportConstants he
    cases e with
    | varEq x s y t =>
      change s • a x = t • a y; ext k; by_cases hk : k ∈ K
      · rw [hsmul_in x hk, hsmul_in y hk]; exact congrArg CoordAct.val (congrFun (hp_sol _ he) k)
      · rw [hsmul_out x hk, hsmul_out y hk]
    | varConst x s c =>
      change s • a x = c; ext k; by_cases hk : k ∈ K
      · rw [hsmul_in x hk]; exact congrArg CoordAct.val (congrFun (hp_sol _ he) k)
      · rw [hsmul_out x hk, hconst_out (hco (Set.mem_singleton c)) hk]
    | constVar c x s =>
      change c = s • a x; ext k; by_cases hk : k ∈ K
      · rw [hsmul_in x hk]; exact congrArg CoordAct.val (congrFun (hp_sol _ he) k)
      · rw [hconst_out (hco (Set.mem_singleton c)) hk, hsmul_out x hk]
  exact ⟨S, inferInstance, Asub, inferInstance, hnontriv, hpure, hnot_inj,
    E_inf, hcons_inf, hnotsol_inf⟩

@[instance_reducible]
private def natShiftIntActionAux : MulAction (Multiplicative ℕ) ℤ where
  smul m z := ((Multiplicative.toAdd m : ℕ) : ℤ) + z
  one_smul := zero_add
  mul_smul m₁ m₂ z := by
    change (((Multiplicative.toAdd m₁ : ℕ) + (Multiplicative.toAdd m₂ : ℕ) : ℕ) : ℤ) + z =
      ((Multiplicative.toAdd m₁ : ℕ) : ℤ) + (((Multiplicative.toAdd m₂ : ℕ) : ℤ) + z)
    rw [Nat.cast_add, add_assoc]

/-- **Separating Local Fixed Points from Almost Purity (`ℕ ⊕ PUnit` over `Multiplicative ℕ`)**:
`ℕ ⊕ PUnit` is `[Nontrivial]` and has local fixed points (via `Sum.inr PUnit.unit`), yet is not
almost pure because `{x + 1 = .inl 0}` is consistent (solved in `ℤ ⊕ PUnit` by `.inl (-1)`) with
no solution in `ℕ ⊕ PUnit`. -/
theorem hasLocalFixedPoints_and_not_isAlmostPure_nat_sum_punit :
    HasLocalFixedPoints (Multiplicative ℕ) (ℕ ⊕ PUnit.{1}) ∧
      ¬ IsAlmostPure (Multiplicative ℕ) (ℕ ⊕ PUnit.{1}) := by
  refine ⟨fun _ _ ↦ ⟨Sum.inr PUnit.unit, fun _ _ ↦ rfl⟩, fun hpure ↦ ?_⟩
  let E : Set (Equation (Multiplicative ℕ) (ℕ ⊕ PUnit.{1}) (Fin 1)) :=
    {Equation.varConst 0 (Multiplicative.ofAdd 1) (Sum.inl 0)}
  have hcons : Equation.IsConsistent E := by
    let _ : MulAction (Multiplicative ℕ) ℤ := natShiftIntActionAux
    let ι : ℕ ⊕ PUnit.{1} →[Multiplicative ℕ] ℤ ⊕ PUnit.{1} :=
      ⟨Sum.map (fun n : ℕ ↦ (n : ℤ)) id, fun m x ↦ by
        cases x with
        | inl n => exact congrArg Sum.inl (Nat.cast_add (Multiplicative.toAdd m) n)
        | inr _ => rfl⟩
    refine Equation.IsConsistent.of_extension ι
      (Nat.cast_injective.sumMap Function.injective_id) (b := fun _ ↦ Sum.inl (-1 : ℤ)) ?_
    rw [Equation.isSolutionIn_singleton, Equation.holdsIn_varConst]; rfl
  obtain ⟨sol, hsol⟩ := isAlmostPure_iff_fin_one.mp hpure (Set.finite_singleton _) hcons
  have heq : Multiplicative.ofAdd 1 • sol 0 = Sum.inl 0 :=
    (Equation.isSolutionIn_singleton _ id sol).mp hsol
  cases h0 : sol 0 with
  | inl n => rw [h0] at heq; injection heq with hn; change 1 + n = 0 at hn; omega
  | inr _ => rw [h0] at heq; cases heq

/-- Right-act non-purity witness: over `S = Multiplicative ℕ`, `Multiplicative ℕ ⊕ PUnit` is
`[Nontrivial]` and has local left zeros (`HasLocalLeftZeros`), yet is not almost pure as a right
`S`-act (`¬ IsAlmostPure (Multiplicative ℕ)ᵐᵒᵖ _`). -/
theorem hasLocalLeftZeros_and_not_isAlmostPure_right_nat_sum_punit :
    HasLocalLeftZeros (Multiplicative ℕ) (Multiplicative ℕ ⊕ PUnit.{1}) ∧
      ¬ IsAlmostPure (Multiplicative ℕ)ᵐᵒᵖ (Multiplicative ℕ ⊕ PUnit.{1}) := by
  refine ⟨fun _ _ ↦ ⟨Sum.inr PUnit.unit, fun _ _ ↦ rfl⟩, fun hpure ↦ ?_⟩
  let E : Set (RightEquation (Multiplicative ℕ) (Multiplicative ℕ ⊕ PUnit.{1}) (Fin 1)) :=
    {RightEquation.varConst' 0 (Multiplicative.ofAdd 1) (Sum.inl 1)}
  have hcons : Equation.IsConsistent E := by
    let toInt (s : Multiplicative ℕ) : ℤ := ((Multiplicative.toAdd s : ℕ) : ℤ)
    let _ : MulAction (Multiplicative ℕ)ᵐᵒᵖ (Multiplicative ℤ) :=
      { smul := fun t z ↦ z * Multiplicative.ofAdd (toInt t.unop)
        one_smul := mul_one
        mul_smul := fun t₁ t₂ z ↦ by
          change z * Multiplicative.ofAdd (toInt (t₂.unop * t₁.unop)) =
            (z * Multiplicative.ofAdd (toInt t₂.unop)) * Multiplicative.ofAdd (toInt t₁.unop)
          rw [show toInt (t₂.unop * t₁.unop) = toInt t₂.unop + toInt t₁.unop from
            Nat.cast_add _ _, ofAdd_add, mul_assoc] }
    let ι : Multiplicative ℕ ⊕ PUnit.{1} →[(Multiplicative ℕ)ᵐᵒᵖ] Multiplicative ℤ ⊕ PUnit.{1} :=
      ⟨Sum.map (fun s ↦ Multiplicative.ofAdd (toInt s)) id, fun t x ↦ by
        cases x with
        | inl s =>
          change Sum.inl (Multiplicative.ofAdd (toInt (s * t.unop))) =
            Sum.inl (Multiplicative.ofAdd (toInt s) * Multiplicative.ofAdd (toInt t.unop))
          rw [show toInt (s * t.unop) = toInt s + toInt t.unop from Nat.cast_add _ _, ofAdd_add]
        | inr _ => rfl⟩
    have hι : Function.Injective ι := Function.Injective.sumMap
      (fun _ _ h ↦ Multiplicative.toAdd.injective
        (Nat.cast_injective (Multiplicative.ofAdd.injective h))) Function.injective_id
    refine Equation.IsConsistent.of_extension ι hι
      (b := fun _ ↦ Sum.inl (Multiplicative.ofAdd (-1 : ℤ))) ?_
    rw [Equation.isSolutionIn_singleton, RightEquation.varConst'_def, Equation.holdsIn_varConst]
    change Sum.inl (Multiplicative.ofAdd (-1 : ℤ) * Multiplicative.ofAdd (1 : ℤ)) =
      Sum.inl (Multiplicative.ofAdd (0 : ℤ))
    rw [← ofAdd_add]; rfl
  obtain ⟨sol, hsol⟩ := isAlmostPure_iff_fin_one.mp hpure (Set.finite_singleton _) hcons
  have heq := (Equation.isSolutionIn_singleton _ id sol).mp hsol
  rw [RightEquation.varConst'_def, Equation.holdsIn_varConst] at heq
  cases h0 : sol 0 with
  | inl s =>
    rw [h0] at heq; injection heq with hs
    have hadd := congrArg Multiplicative.toAdd hs; change Multiplicative.toAdd s + 1 = 0 at hadd
    omega
  | inr _ => rw [h0] at heq; cases heq

/-- Negative `[Nontrivial]` witness for `HasLocalFixedPoints`: `ℕ` under translation by
`Multiplicative ℕ` does not have local fixed points (`1 + n ≠ n` for all `n : ℕ`). -/
theorem not_hasLocalFixedPoints_nat : ¬ HasLocalFixedPoints (Multiplicative ℕ) ℕ := by
  intro h
  obtain ⟨n, hn⟩ := h (Set.finite_singleton (Multiplicative.ofAdd 1))
  have heq : Multiplicative.ofAdd 1 • n = n := hn _ (Set.mem_singleton _)
  change 1 + n = n at heq; omega

end Witnesses

end MulAction

end
