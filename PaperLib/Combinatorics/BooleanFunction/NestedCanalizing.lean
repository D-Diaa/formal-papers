module

public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import Mathlib.Data.Fintype.Perm

/-!
# Boolean Canalizing and Nested Canalizing Functions and Networks

This module develops canalizing (`PaperLib.BooleanFunction.IsCanalizingOnAt`,
`PaperLib.BooleanFunction.IsCanalizingOn`, `PaperLib.BooleanFunction.IsStrictCanalizingAt`,
`PaperLib.BooleanFunction.IsStrictCanalizing`) and nested canalizing Boolean functions and networks
(`PaperLib.BooleanFunction.IsPartialNestedCanalizingWith`,
`PaperLib.BooleanFunction.IsPartialNestedCanalizing`,
`PaperLib.BooleanFunction.IsPartialNestedCanalizingNet`,
`PaperLib.BooleanFunction.IsNestedCanalizingWith`,
`PaperLib.BooleanFunction.IsNestedCanalizing`, `PaperLib.BooleanFunction.IsNestedCanalizingNet`,
`PaperLib.BooleanFunction.IsStrictNestedCanalizingWith`,
`PaperLib.BooleanFunction.IsStrictNestedCanalizing`,
`PaperLib.BooleanFunction.IsPartialNestedCanalizingPermWith`), together with monotonicity, index
transport, coordinate pinning (`PaperLib.BooleanFunction.pinEmbed`,
`PaperLib.BooleanFunction.pinSet`,
`PaperLib.BooleanFunction.IsPartialNestedCanalizing.restrict_const`), inductive peeling
(`PaperLib.BooleanFunction.IsPartialNCPeel`,
`PaperLib.BooleanFunction.isPartialNestedCanalizing_iff_peel`), and separating Boolean witnesses
(`PaperLib.BooleanFunction.andBool`, `PaperLib.BooleanFunction.xorBool`) under standard Lean
axioms.

## Main definitions

- `PaperLib.BooleanFunction.IsCanalizingOnAt`, `PaperLib.BooleanFunction.IsCanalizingOn`,
  `PaperLib.BooleanFunction.IsStrictCanalizingAt`, `PaperLib.BooleanFunction.IsStrictCanalizing`:
  partial (soft) and strict canalization for Boolean functions.
- `PaperLib.BooleanFunction.IsPartialNestedCanalizingWith`,
  `PaperLib.BooleanFunction.IsPartialNestedCanalizing`,
  `PaperLib.BooleanFunction.IsPartialNestedCanalizingNet`,
  `PaperLib.BooleanFunction.IsNestedCanalizingWith`,
  `PaperLib.BooleanFunction.IsNestedCanalizing`, `PaperLib.BooleanFunction.IsNestedCanalizingNet`,
  `PaperLib.BooleanFunction.IsStrictNestedCanalizingWith`,
  `PaperLib.BooleanFunction.IsStrictNestedCanalizing`,
  `PaperLib.BooleanFunction.IsPartialNestedCanalizingPermWith`: partial, total, strict, and
  permutation-indexed nested canalization for Boolean functions and networks.
- `PaperLib.BooleanFunction.pinEmbed`, `PaperLib.BooleanFunction.pinSet`,
  `PaperLib.BooleanFunction.IsPartialNCPeel`, `PaperLib.BooleanFunction.andBool`,
  `PaperLib.BooleanFunction.xorBool`: coordinate pinning, inductive peeling, and standard Boolean
  gate witnesses.

## Main results

- `PaperLib.BooleanFunction.IsStrictCanalizingAt.exists_mem_sensitiveCoords`,
  `PaperLib.BooleanFunction.IsStrictCanalizing.booleanSensitivity_pos`,
  `PaperLib.BooleanFunction.IsStrictNestedCanalizing.isStrictCanalizing`: sensitivity and strict
  canalization implications.
- `PaperLib.BooleanFunction.IsPartialNestedCanalizing.mono`,
  `PaperLib.BooleanFunction.IsPartialNestedCanalizing.congr_index`,
  `PaperLib.BooleanFunction.IsPartialNestedCanalizing.restrict_const`,
  `PaperLib.BooleanFunction.isPartialNestedCanalizing_of_subsingleton`,
  `PaperLib.BooleanFunction.isPartialNestedCanalizing_iff_peel`: domain monotonicity, index
  transport, coordinate-pinning permanence, and inductive peeling equivalence.
- `PaperLib.BooleanFunction.isNestedCanalizing_const`,
  `PaperLib.BooleanFunction.not_isStrictNestedCanalizing_const_fin_one`,
  `PaperLib.BooleanFunction.isStrictNestedCanalizing_orBool`,
  `PaperLib.BooleanFunction.isStrictNestedCanalizing_andBool`,
  `PaperLib.BooleanFunction.not_isCanalizingOn_xorBool`,
  `PaperLib.BooleanFunction.not_isNestedCanalizing_xorBool`: gate classifications and separating
  witnesses.

## References

- S. Kauffman, C. Peterson, B. Samuelsson, C. Troein, *Genetic networks with canalyzing Boolean
  rules are always stable*, Proc. Natl. Acad. Sci. USA (2004), DOI: `10.1073/pnas.0407783101`.
- W. Just, I. Shmulevich, J. Konvalina, *The number and probability of canalizing functions*,
  Physica D: Nonlinear Phenomena (2004), DOI: `10.1016/j.physd.2004.07.002`.
- A. S. Jarrah, B. Raposa, R. Laubenbacher, *Nested canalyzing, unate cascade, and polynomial
  functions*, Physica D: Nonlinear Phenomena (2007), DOI: `10.1016/j.physd.2007.06.022`.
- Y. Li, J. O. Adeyeye, D. Murrugarra, B. Aguilar, R. Laubenbacher, *Boolean nested canalizing
  functions: A comprehensive analysis*, Theoretical Computer Science (2013),
  DOI: `10.1016/j.tcs.2013.02.020`.
- Q. He, M. Macauley, *Stratification and enumeration of Boolean functions by canalizing depth*,
  Physica D: Nonlinear Phenomena (2015), DOI: `10.1016/j.physd.2015.09.016`.
-/

public section

namespace PaperLib.BooleanFunction

open _root_.BooleanFunction

/-! ### Canalizing and Strictly Canalizing Boolean Functions -/

section Canalizing

variable {ι : Type*}

/-- Partial Boolean canalization: $f : X \to \mathrm{Bool}$ is canalizing at $(i, a, b)$ if
$f(x) = b$ for all $x \in X$ with $x_i = a$. -/
def IsCanalizingOnAt (X : Set (ι → Bool)) (f : X → Bool) (i : ι) (a b : Bool) : Prop :=
  ∀ x : X, x.1 i = a → f x = b

/-- Definitional unfolding of `PaperLib.BooleanFunction.IsCanalizingOnAt`. -/
lemma isCanalizingOnAt_def (X : Set (ι → Bool)) (f : X → Bool) (i : ι) (a b : Bool) :
    IsCanalizingOnAt X f i a b = (∀ x : X, x.1 i = a → f x = b) := by rfl

/-- Logical characterization of `PaperLib.BooleanFunction.IsCanalizingOnAt`. -/
@[grind =] lemma isCanalizingOnAt_iff {X : Set (ι → Bool)} {f : X → Bool} {i : ι}
    {a b : Bool} : IsCanalizingOnAt X f i a b ↔ ∀ x : X, x.1 i = a → f x = b := Iff.rfl

/-- Domain monotonicity for `PaperLib.BooleanFunction.IsCanalizingOnAt`. -/
lemma IsCanalizingOnAt.mono {X Y : Set (ι → Bool)} {f : Y → Bool} {i : ι} {a b : Bool}
    (hf : IsCanalizingOnAt Y f i a b) (hXY : X ⊆ Y) :
    IsCanalizingOnAt X (fun x ↦ f ⟨x.1, hXY x.2⟩) i a b := fun x hx ↦ hf ⟨x.1, hXY x.2⟩ hx

/-- A partial Boolean function $f : X \to \mathrm{Bool}$ is canalizing on $X$ if it satisfies
`PaperLib.BooleanFunction.IsCanalizingOnAt` at some $(i, a, b)$. -/
def IsCanalizingOn (X : Set (ι → Bool)) (f : X → Bool) : Prop :=
  ∃ i a b, IsCanalizingOnAt X f i a b

/-- Definitional unfolding of `PaperLib.BooleanFunction.IsCanalizingOn`. -/
lemma isCanalizingOn_def (X : Set (ι → Bool)) (f : X → Bool) :
    IsCanalizingOn X f = (∃ i a b, IsCanalizingOnAt X f i a b) := by rfl

/-- Existential characterization of `PaperLib.BooleanFunction.IsCanalizingOn`. -/
lemma isCanalizingOn_iff {X : Set (ι → Bool)} {f : X → Bool} :
    IsCanalizingOn X f ↔ ∃ i a b, IsCanalizingOnAt X f i a b := Iff.rfl

/-- Domain monotonicity for `PaperLib.BooleanFunction.IsCanalizingOn`. -/
lemma IsCanalizingOn.mono {X Y : Set (ι → Bool)} {f : Y → Bool}
    (hf : IsCanalizingOn Y f) (hXY : X ⊆ Y) :
    IsCanalizingOn X (fun x ↦ f ⟨x.1, hXY x.2⟩) :=
  let ⟨i, a, b, h⟩ := hf; ⟨i, a, b, h.mono hXY⟩

/-- Strict canalization at $(i, a, b)$: $x_i = a \implies f(x) = b$ and some $x$ satisfies
$x_i \ne a$ with $f(x) \ne b$. -/
def IsStrictCanalizingAt (f : (ι → Bool) → Bool) (i : ι) (a b : Bool) : Prop :=
  (∀ x, x i = a → f x = b) ∧ ∃ x, x i ≠ a ∧ f x ≠ b

/-- Definitional unfolding of `PaperLib.BooleanFunction.IsStrictCanalizingAt`. -/
lemma isStrictCanalizingAt_def (f : (ι → Bool) → Bool) (i : ι) (a b : Bool) :
    IsStrictCanalizingAt f i a b = ((∀ x, x i = a → f x = b) ∧ ∃ x, x i ≠ a ∧ f x ≠ b) := by rfl

/-- Logical characterization of `PaperLib.BooleanFunction.IsStrictCanalizingAt`. -/
@[grind =] lemma isStrictCanalizingAt_iff {f : (ι → Bool) → Bool} {i : ι} {a b : Bool} :
    IsStrictCanalizingAt f i a b ↔ (∀ x, x i = a → f x = b) ∧ ∃ x, x i ≠ a ∧ f x ≠ b := Iff.rfl

/-- A total Boolean function is strictly canalizing if it satisfies
`PaperLib.BooleanFunction.IsStrictCanalizingAt` at some $(i, a, b)$. -/
def IsStrictCanalizing (f : (ι → Bool) → Bool) : Prop := ∃ i a b, IsStrictCanalizingAt f i a b

/-- Definitional unfolding of `PaperLib.BooleanFunction.IsStrictCanalizing`. -/
lemma isStrictCanalizing_def (f : (ι → Bool) → Bool) :
    IsStrictCanalizing f = (∃ i a b, IsStrictCanalizingAt f i a b) := by rfl

/-- Existential characterization of `PaperLib.BooleanFunction.IsStrictCanalizing`. -/
lemma isStrictCanalizing_iff {f : (ι → Bool) → Bool} :
    IsStrictCanalizing f ↔ ∃ i a b, IsStrictCanalizingAt f i a b := Iff.rfl

/-- Strict canalization at $(i, a, b)$ implies `PaperLib.BooleanFunction.IsCanalizingOnAt` on
`Set.univ`. -/
lemma IsStrictCanalizingAt.isCanalizingOnAt {f : (ι → Bool) → Bool} {i : ι} {a b : Bool}
    (hf : IsStrictCanalizingAt f i a b) :
    IsCanalizingOnAt Set.univ (fun x : (Set.univ : Set (ι → Bool)) ↦ f x.1) i a b :=
  fun x hx ↦ hf.1 x.1 hx

/-- Every strictly canalizing Boolean function is canalizing on `Set.univ`. -/
lemma IsStrictCanalizing.isCanalizingOn {f : (ι → Bool) → Bool} (hf : IsStrictCanalizing f) :
    IsCanalizingOn Set.univ (fun x : (Set.univ : Set (ι → Bool)) ↦ f x.1) :=
  let ⟨i, a, b, h⟩ := hf; ⟨i, a, b, h.isCanalizingOnAt⟩

/-- Every strictly canalizing coordinate $i$ of $f$ belongs to `BooleanFunction.sensitiveCoords` of
$f$ at some input configuration $x$. -/
theorem IsStrictCanalizingAt.exists_mem_sensitiveCoords [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {i : ι} {a b : Bool} (hf : IsStrictCanalizingAt f i a b) :
    ∃ x : ι → Bool, i ∈ sensitiveCoords f x := by
  obtain ⟨hcan, x, hxa, hfb⟩ := hf
  refine ⟨x, mem_sensitiveCoords_iff.mpr ?_⟩
  have hflip : flipCoord i x i = a := by
    rw [flipCoord_same]; cases ha : a <;> cases hx : x i <;> simp_all
  rw [hcan (flipCoord i x) hflip]; exact hfb

/-- Every strictly canalizing Boolean function on a finite domain has positive global Boolean
sensitivity `BooleanFunction.booleanSensitivity`. -/
theorem IsStrictCanalizing.booleanSensitivity_pos [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsStrictCanalizing f) : 0 < booleanSensitivity f := by
  obtain ⟨i, _, _, h⟩ := hf
  obtain ⟨x, hx⟩ := h.exists_mem_sensitiveCoords
  exact lt_of_lt_of_le (by rw [pointwiseSensitivity_def]; exact Finset.card_pos.mpr ⟨i, hx⟩)
    (pointwiseSensitivity_le_booleanSensitivity f x)

end Canalizing

/-! ### Partial, Total, and Strict Nested Canalization -/

section NestedCanalizing

variable {ι : Type*} [Fintype ι]

/-- Partial nested canalization of $f : X \to \mathrm{Bool}$ with variable order
$\sigma : \mathrm{Fin}\,|\iota| \simeq \iota$, canalizing inputs $a$, and canalized outputs $b$. -/
def IsPartialNestedCanalizingWith (X : Set (ι → Bool)) (f : X → Bool)
    (σ : Fin (Fintype.card ι) ≃ ι) (a b : Fin (Fintype.card ι) → Bool) : Prop :=
  ∀ (r : Fin (Fintype.card ι)) (x : X),
    (∀ j < r, x.1 (σ j) ≠ a j) → x.1 (σ r) = a r → f x = b r

/-- Definitional unfolding of `PaperLib.BooleanFunction.IsPartialNestedCanalizingWith`. -/
lemma isPartialNestedCanalizingWith_def (X : Set (ι → Bool)) (f : X → Bool)
    (σ : Fin (Fintype.card ι) ≃ ι) (a b : Fin (Fintype.card ι) → Bool) :
    IsPartialNestedCanalizingWith X f σ a b =
      (∀ (r : Fin (Fintype.card ι)) (x : X),
        (∀ j < r, x.1 (σ j) ≠ a j) → x.1 (σ r) = a r → f x = b r) := by rfl

/-- Logical characterization of `PaperLib.BooleanFunction.IsPartialNestedCanalizingWith`. -/
@[grind =] lemma isPartialNestedCanalizingWith_iff {X : Set (ι → Bool)} {f : X → Bool}
    {σ : Fin (Fintype.card ι) ≃ ι} {a b : Fin (Fintype.card ι) → Bool} :
    IsPartialNestedCanalizingWith X f σ a b ↔
      ∀ (r : Fin (Fintype.card ι)) (x : X),
        (∀ j < r, x.1 (σ j) ≠ a j) → x.1 (σ r) = a r → f x = b r := Iff.rfl

/-- Leading-variable canalization for `PaperLib.BooleanFunction.IsPartialNestedCanalizingWith` on a
nonempty index type. -/
lemma IsPartialNestedCanalizingWith.isCanalizingOnAt_zero [Nonempty ι] {X : Set (ι → Bool)}
    {f : X → Bool} {σ : Fin (Fintype.card ι) ≃ ι} {a b : Fin (Fintype.card ι) → Bool}
    (hf : IsPartialNestedCanalizingWith X f σ a b) :
    IsCanalizingOnAt X f (σ ⟨0, Fintype.card_pos⟩) (a ⟨0, Fintype.card_pos⟩)
      (b ⟨0, Fintype.card_pos⟩) :=
  fun x hx ↦ hf ⟨0, Fintype.card_pos⟩ x (fun j hj ↦ False.elim (Nat.not_lt_zero j.1 hj)) hx

/-- A partial Boolean function $f : X \to \mathrm{Bool}$ is partial nested canalizing on $X$ if
there exist $\sigma, a, b$ witnessing `PaperLib.BooleanFunction.IsPartialNestedCanalizingWith`. -/
def IsPartialNestedCanalizing (X : Set (ι → Bool)) (f : X → Bool) : Prop :=
  ∃ σ a b, IsPartialNestedCanalizingWith X f σ a b

/-- Definitional unfolding of `PaperLib.BooleanFunction.IsPartialNestedCanalizing`. -/
lemma isPartialNestedCanalizing_def (X : Set (ι → Bool)) (f : X → Bool) :
    IsPartialNestedCanalizing X f = (∃ σ a b, IsPartialNestedCanalizingWith X f σ a b) := by rfl

/-- Existential characterization of `PaperLib.BooleanFunction.IsPartialNestedCanalizing`. -/
lemma isPartialNestedCanalizing_iff {X : Set (ι → Bool)} {f : X → Bool} :
    IsPartialNestedCanalizing X f ↔ ∃ σ a b, IsPartialNestedCanalizingWith X f σ a b := Iff.rfl

/-- Every partial nested canalizing function on a nonempty index type $\iota$ is canalizing on
$X$ at its leading variable $\sigma(0)$. -/
lemma IsPartialNestedCanalizing.isCanalizingOn [Nonempty ι] {X : Set (ι → Bool)}
    {f : X → Bool} (hf : IsPartialNestedCanalizing X f) : IsCanalizingOn X f :=
  let ⟨_, _, _, h⟩ := hf; ⟨_, _, _, h.isCanalizingOnAt_zero⟩

/-- A partial Boolean network $F : X \to X$ is nested canalizing if every coordinate update
function $x \mapsto F(x)_j$ satisfies `PaperLib.BooleanFunction.IsPartialNestedCanalizing`. -/
def IsPartialNestedCanalizingNet (X : Set (ι → Bool)) (F : X → X) : Prop :=
  ∀ j : ι, IsPartialNestedCanalizing X (fun x ↦ (F x).1 j)

/-- Definitional unfolding of `PaperLib.BooleanFunction.IsPartialNestedCanalizingNet`. -/
lemma isPartialNestedCanalizingNet_def (X : Set (ι → Bool)) (F : X → X) :
    IsPartialNestedCanalizingNet X F =
      (∀ j : ι, IsPartialNestedCanalizing X (fun x ↦ (F x).1 j)) := by rfl

/-- Coordinatewise characterization of `PaperLib.BooleanFunction.IsPartialNestedCanalizingNet`. -/
lemma isPartialNestedCanalizingNet_iff {X : Set (ι → Bool)} {F : X → X} :
    IsPartialNestedCanalizingNet X F ↔
      ∀ j : ι, IsPartialNestedCanalizing X (fun x ↦ (F x).1 j) := Iff.rfl

/-- Total nested canalization of $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ with variable
order $\sigma$, canalizing inputs $a$, and canalized outputs $b$. -/
def IsNestedCanalizingWith (f : (ι → Bool) → Bool) (σ : Fin (Fintype.card ι) ≃ ι)
    (a b : Fin (Fintype.card ι) → Bool) : Prop :=
  ∀ (r : Fin (Fintype.card ι)) (x : ι → Bool),
    (∀ j < r, x (σ j) ≠ a j) → x (σ r) = a r → f x = b r

/-- Definitional unfolding of `PaperLib.BooleanFunction.IsNestedCanalizingWith`. -/
lemma isNestedCanalizingWith_def (f : (ι → Bool) → Bool) (σ : Fin (Fintype.card ι) ≃ ι)
    (a b : Fin (Fintype.card ι) → Bool) :
    IsNestedCanalizingWith f σ a b =
      (∀ (r : Fin (Fintype.card ι)) (x : ι → Bool),
        (∀ j < r, x (σ j) ≠ a j) → x (σ r) = a r → f x = b r) := by rfl

/-- Logical characterization of `PaperLib.BooleanFunction.IsNestedCanalizingWith`. -/
@[grind =] lemma isNestedCanalizingWith_iff {f : (ι → Bool) → Bool}
    {σ : Fin (Fintype.card ι) ≃ ι} {a b : Fin (Fintype.card ι) → Bool} :
    IsNestedCanalizingWith f σ a b ↔
      ∀ (r : Fin (Fintype.card ι)) (x : ι → Bool),
        (∀ j < r, x (σ j) ≠ a j) → x (σ r) = a r → f x = b r := Iff.rfl

/-- Equivalence between `PaperLib.BooleanFunction.IsNestedCanalizingWith` and
`PaperLib.BooleanFunction.IsPartialNestedCanalizingWith` on `Set.univ`. -/
lemma isNestedCanalizingWith_iff_partial_univ (f : (ι → Bool) → Bool)
    (σ : Fin (Fintype.card ι) ≃ ι) (a b : Fin (Fintype.card ι) → Bool) :
    IsNestedCanalizingWith f σ a b ↔
      IsPartialNestedCanalizingWith Set.univ
        (fun x : (Set.univ : Set (ι → Bool)) ↦ f x.1) σ a b :=
  ⟨fun h r x hlt hr ↦ h r x.1 hlt hr, fun h r x hlt hr ↦ h r ⟨x, Set.mem_univ x⟩ hlt hr⟩

/-- A total Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ is nested
canalizing if there exist $\sigma, a, b$ witnessing
`PaperLib.BooleanFunction.IsNestedCanalizingWith`. -/
def IsNestedCanalizing (f : (ι → Bool) → Bool) : Prop := ∃ σ a b, IsNestedCanalizingWith f σ a b

/-- Definitional unfolding of `PaperLib.BooleanFunction.IsNestedCanalizing`. -/
lemma isNestedCanalizing_def (f : (ι → Bool) → Bool) :
    IsNestedCanalizing f = (∃ σ a b, IsNestedCanalizingWith f σ a b) := by rfl

/-- Existential characterization of `PaperLib.BooleanFunction.IsNestedCanalizing`. -/
lemma isNestedCanalizing_iff {f : (ι → Bool) → Bool} :
    IsNestedCanalizing f ↔ ∃ σ a b, IsNestedCanalizingWith f σ a b := Iff.rfl

/-- Total nested canalizing functions coincide with partial nested canalizing functions on
`Set.univ`. -/
theorem isNestedCanalizing_iff_partial_univ (f : (ι → Bool) → Bool) :
    IsNestedCanalizing f ↔
      IsPartialNestedCanalizing Set.univ (fun x : (Set.univ : Set (ι → Bool)) ↦ f x.1) := by
  simp only [isNestedCanalizing_iff, isPartialNestedCanalizing_iff]
  exact exists_congr fun σ ↦ exists_congr fun a ↦ exists_congr fun b ↦
    isNestedCanalizingWith_iff_partial_univ f σ a b

/-- A total Boolean network $F : (\iota \to \mathrm{Bool}) \to (\iota \to \mathrm{Bool})$ is
nested canalizing if each coordinate function $x \mapsto F(x)_j$ satisfies
`PaperLib.BooleanFunction.IsNestedCanalizing`. -/
def IsNestedCanalizingNet (F : (ι → Bool) → (ι → Bool)) : Prop :=
  ∀ j : ι, IsNestedCanalizing (fun x ↦ F x j)

/-- Definitional unfolding of `PaperLib.BooleanFunction.IsNestedCanalizingNet`. -/
lemma isNestedCanalizingNet_def (F : (ι → Bool) → (ι → Bool)) :
    IsNestedCanalizingNet F = (∀ j : ι, IsNestedCanalizing (fun x ↦ F x j)) := by rfl

/-- Coordinatewise characterization of `PaperLib.BooleanFunction.IsNestedCanalizingNet`. -/
lemma isNestedCanalizingNet_iff {F : (ι → Bool) → (ι → Bool)} :
    IsNestedCanalizingNet F ↔ ∀ j : ι, IsNestedCanalizing (fun x ↦ F x j) := Iff.rfl

/-- Total nested canalizing networks coincide with partial nested canalizing networks on
`Set.univ`. -/
theorem isNestedCanalizingNet_iff_partial_univ (F : (ι → Bool) → (ι → Bool)) :
    IsNestedCanalizingNet F ↔
      IsPartialNestedCanalizingNet Set.univ
        (fun x : (Set.univ : Set (ι → Bool)) ↦ ⟨F x.1, Set.mem_univ _⟩) := by
  simp only [isNestedCanalizingNet_iff, isPartialNestedCanalizingNet_iff]
  exact forall_congr' fun j ↦ isNestedCanalizing_iff_partial_univ (fun x ↦ F x j)

/-- Classical strict nested canalization with parameter $(\sigma, a, b)$: besides
`PaperLib.BooleanFunction.IsNestedCanalizingWith`, whenever $x_{\sigma(j)} \ne a_j$ for all $j$ and
$|\iota| > 0$, $f(x) = \overline{b_{|\iota|-1}}$. -/
def IsStrictNestedCanalizingWith (f : (ι → Bool) → Bool) (σ : Fin (Fintype.card ι) ≃ ι)
    (a b : Fin (Fintype.card ι) → Bool) : Prop :=
  IsNestedCanalizingWith f σ a b ∧
    ∀ x, (∀ j, x (σ j) ≠ a j) →
      ∀ hk : 0 < Fintype.card ι, f x = !(b ⟨Fintype.card ι - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)

/-- Definitional unfolding of `PaperLib.BooleanFunction.IsStrictNestedCanalizingWith`. -/
lemma isStrictNestedCanalizingWith_def (f : (ι → Bool) → Bool)
    (σ : Fin (Fintype.card ι) ≃ ι) (a b : Fin (Fintype.card ι) → Bool) :
    IsStrictNestedCanalizingWith f σ a b =
      (IsNestedCanalizingWith f σ a b ∧
        ∀ x, (∀ j, x (σ j) ≠ a j) →
          ∀ hk : 0 < Fintype.card ι,
            f x = !(b ⟨Fintype.card ι - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)) := by rfl

/-- Logical characterization of `PaperLib.BooleanFunction.IsStrictNestedCanalizingWith`. -/
lemma isStrictNestedCanalizingWith_iff {f : (ι → Bool) → Bool}
    {σ : Fin (Fintype.card ι) ≃ ι} {a b : Fin (Fintype.card ι) → Bool} :
    IsStrictNestedCanalizingWith f σ a b ↔
      IsNestedCanalizingWith f σ a b ∧
        ∀ x, (∀ j, x (σ j) ≠ a j) →
          ∀ hk : 0 < Fintype.card ι,
            f x = !(b ⟨Fintype.card ι - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) := Iff.rfl

/-- A total Boolean function is strictly nested canalizing if it satisfies
`PaperLib.BooleanFunction.IsStrictNestedCanalizingWith` at some $(\sigma, a, b)$. -/
def IsStrictNestedCanalizing (f : (ι → Bool) → Bool) : Prop :=
  ∃ σ a b, IsStrictNestedCanalizingWith f σ a b

/-- Definitional unfolding of `PaperLib.BooleanFunction.IsStrictNestedCanalizing`. -/
lemma isStrictNestedCanalizing_def (f : (ι → Bool) → Bool) :
    IsStrictNestedCanalizing f = (∃ σ a b, IsStrictNestedCanalizingWith f σ a b) := by rfl

/-- Existential characterization of `PaperLib.BooleanFunction.IsStrictNestedCanalizing`. -/
lemma isStrictNestedCanalizing_iff {f : (ι → Bool) → Bool} :
    IsStrictNestedCanalizing f ↔ ∃ σ a b, IsStrictNestedCanalizingWith f σ a b := Iff.rfl

/-- Every strictly nested canalizing Boolean function is nested canalizing. -/
lemma IsStrictNestedCanalizing.isNestedCanalizing {f : (ι → Bool) → Bool}
    (hf : IsStrictNestedCanalizing f) : IsNestedCanalizing f :=
  let ⟨σ, a, b, h⟩ := hf; ⟨σ, a, b, h.1⟩

/-- Every strictly nested canalizing Boolean function on a nonempty finite index type $\iota$ is
strictly canalizing (`PaperLib.BooleanFunction.IsStrictCanalizing`). -/
theorem IsStrictNestedCanalizing.isStrictCanalizing [Nonempty ι] {f : (ι → Bool) → Bool}
    (hf : IsStrictNestedCanalizing f) : IsStrictCanalizing f := by
  obtain ⟨σ, a, b, hnc, hstrict⟩ := hf
  have hk : 0 < Fintype.card ι := Fintype.card_pos
  let r₀ : Fin (Fintype.card ι) := ⟨0, hk⟩
  refine ⟨σ r₀, a r₀, b r₀,
    fun x hx ↦ hnc r₀ x (fun j hj ↦ False.elim (Nat.not_lt_zero j.1 hj)) hx, ?_⟩
  by_cases hconst : ∀ r : Fin (Fintype.card ι), b r = b r₀
  · let x : ι → Bool := fun i ↦ !(a (σ.symm i))
    have hx_ne : ∀ j, x (σ j) ≠ a j := fun j ↦ by simp [x]
    refine ⟨x, hx_ne r₀, ?_⟩
    rw [hstrict x hx_ne hk, hconst ⟨Fintype.card ι - 1, Nat.sub_lt hk Nat.zero_lt_one⟩]
    exact Bool.not_ne_self _
  · push Not at hconst; obtain ⟨r, hr_ne⟩ := hconst
    have hr_pos : r₀ < r := by
      rw [Fin.lt_def]; change 0 < r.1
      exact Nat.pos_of_ne_zero fun hz ↦ hr_ne (by rw [show r = r₀ from Fin.ext hz])
    let x : ι → Bool := fun i ↦ if σ.symm i = r then a r else !(a (σ.symm i))
    have hlt : ∀ j < r, x (σ j) ≠ a j := fun j hj ↦ by simp [x, ne_of_lt hj]
    refine ⟨x, hlt r₀ hr_pos, ?_⟩
    rw [hnc r x hlt (by simp [x])]; exact hr_ne

end NestedCanalizing

section PermNestedCanalizing

/-- Permutation-indexed partial nested canalization on $X \subseteq (\mathrm{Fin}\,k \to
\mathrm{Bool})$ using $\sigma \in \mathrm{Equiv.Perm}\,(\mathrm{Fin}\,k)$. -/
def IsPartialNestedCanalizingPermWith {k : ℕ} (X : Set (Fin k → Bool)) (f : X → Bool)
    (σ : Equiv.Perm (Fin k)) (a b : Fin k → Bool) : Prop :=
  ∀ (r : Fin k) (x : X), (∀ j < r, x.1 (σ j) ≠ a j) → x.1 (σ r) = a r → f x = b r

/-- Definitional unfolding of `PaperLib.BooleanFunction.IsPartialNestedCanalizingPermWith`. -/
lemma isPartialNestedCanalizingPermWith_def {k : ℕ} (X : Set (Fin k → Bool)) (f : X → Bool)
    (σ : Equiv.Perm (Fin k)) (a b : Fin k → Bool) :
    IsPartialNestedCanalizingPermWith X f σ a b =
      (∀ (r : Fin k) (x : X), (∀ j < r, x.1 (σ j) ≠ a j) → x.1 (σ r) = a r → f x = b r) := by rfl

/-- Logical characterization of `PaperLib.BooleanFunction.IsPartialNestedCanalizingPermWith`. -/
@[grind =] lemma isPartialNestedCanalizingPermWith_iff {k : ℕ} {X : Set (Fin k → Bool)}
    {f : X → Bool} {σ : Equiv.Perm (Fin k)} {a b : Fin k → Bool} :
    IsPartialNestedCanalizingPermWith X f σ a b ↔
      ∀ (r : Fin k) (x : X), (∀ j < r, x.1 (σ j) ≠ a j) → x.1 (σ r) = a r → f x = b r := Iff.rfl

/-- Partial nested canalization on $X \subseteq (\mathrm{Fin}\,k \to \mathrm{Bool})$ is
equivalent to `PaperLib.BooleanFunction.IsPartialNestedCanalizingPermWith`. -/
theorem isPartialNestedCanalizing_iff_perm {k : ℕ} (X : Set (Fin k → Bool)) (f : X → Bool) :
    IsPartialNestedCanalizing X f ↔
      ∃ (σ : Equiv.Perm (Fin k)) (a b : Fin k → Bool),
        IsPartialNestedCanalizingPermWith X f σ a b := by
  let c : Fin (Fintype.card (Fin k)) ≃ Fin k := finCongr (Fintype.card_fin k)
  refine ⟨fun ⟨σ, a, b, h⟩ ↦ ⟨c.symm.trans σ, a ∘ c.symm, b ∘ c.symm, fun r x hlt hr ↦ ?_⟩,
    fun ⟨σ, a, b, h⟩ ↦ ⟨c.trans σ, a ∘ c, b ∘ c, fun r x hlt hr ↦ ?_⟩⟩
  · exact h (c.symm r) x (fun j hj ↦ hlt (c j) (by rw [Fin.lt_def] at hj ⊢; exact hj)) hr
  · exact h (c r) x (fun j hj ↦ hlt (c.symm j) (by rw [Fin.lt_def] at hj ⊢; exact hj)) hr

end PermNestedCanalizing

/-! ### Domain Monotonicity, Index Equivalence, and Coordinate Pinning -/

section StructuralAPI

/-- Domain monotonicity for `PaperLib.BooleanFunction.IsPartialNestedCanalizingWith`. -/
lemma IsPartialNestedCanalizingWith.mono {ι : Type*} [Fintype ι] {X Y : Set (ι → Bool)}
    {f : Y → Bool} {σ : Fin (Fintype.card ι) ≃ ι} {a b : Fin (Fintype.card ι) → Bool}
    (hf : IsPartialNestedCanalizingWith Y f σ a b) (hXY : X ⊆ Y) :
    IsPartialNestedCanalizingWith X (fun x ↦ f ⟨x.1, hXY x.2⟩) σ a b :=
  fun r x hlt hr ↦ hf r ⟨x.1, hXY x.2⟩ hlt hr

/-- Domain monotonicity for `PaperLib.BooleanFunction.IsPartialNestedCanalizing`. -/
theorem IsPartialNestedCanalizing.mono {ι : Type*} [Fintype ι] {X Y : Set (ι → Bool)}
    {f : Y → Bool} (hf : IsPartialNestedCanalizing Y f) (hXY : X ⊆ Y) :
    IsPartialNestedCanalizing X (fun x ↦ f ⟨x.1, hXY x.2⟩) :=
  let ⟨σ, a, b, h⟩ := hf; ⟨σ, a, b, h.mono hXY⟩

/-- Any total nested canalizing function restricts to a partial nested canalizing function on every
domain $X \subseteq (\iota \to \mathrm{Bool})$. -/
lemma IsNestedCanalizing.partial_of_subset {ι : Type*} [Fintype ι] {f : (ι → Bool) → Bool}
    (hf : IsNestedCanalizing f) (X : Set (ι → Bool)) :
    IsPartialNestedCanalizing X (fun x ↦ f x.1) :=
  ((isNestedCanalizing_iff_partial_univ f).mp hf).mono (Set.subset_univ X)

private lemma isPartialNestedCanalizingWith_congr_index_iff {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] (X : Set (ι → Bool)) (f : X → Bool) (e : ι ≃ ι')
    (σ : Fin (Fintype.card ι) ≃ ι) (a b : Fin (Fintype.card ι) → Bool) :
    IsPartialNestedCanalizingWith ((fun y : ι' → Bool ↦ y ∘ e) ⁻¹' X)
        (fun y ↦ f ⟨y.1 ∘ e, y.2⟩)
        ((finCongr (Fintype.card_congr e.symm)).trans (σ.trans e))
        (a ∘ finCongr (Fintype.card_congr e.symm))
        (b ∘ finCongr (Fintype.card_congr e.symm)) ↔
      IsPartialNestedCanalizingWith X f σ a b := by
  let c : Fin (Fintype.card ι') ≃ Fin (Fintype.card ι) :=
    finCongr (Fintype.card_congr e.symm)
  constructor
  · intro h r x hlt hr
    have hback : (x.1 ∘ e.symm) ∘ e = x.1 := funext fun i ↦ by simp
    have hy_mem : x.1 ∘ e.symm ∈ (fun y : ι' → Bool ↦ y ∘ e) ⁻¹' X := by
      change (x.1 ∘ e.symm) ∘ e ∈ X; rw [hback]; exact x.2
    let y : (fun y : ι' → Bool ↦ y ∘ e) ⁻¹' X := ⟨x.1 ∘ e.symm, hy_mem⟩
    have h' := h (c.symm r) y (fun j hj ↦ by
      simpa [c, y] using hlt (c j) (by rw [Fin.lt_def] at hj ⊢; exact hj))
      (by simpa [c, y] using hr)
    have hxy : (⟨y.1 ∘ e, y.2⟩ : X) = x := Subtype.ext hback
    dsimp only at h'; rw [hxy] at h'; simpa [c] using h'
  · intro h r y hlt hr
    have h' := h (c r) ⟨y.1 ∘ e, y.2⟩ (fun j hj ↦ by
      simpa [c] using hlt (c.symm j) (by rw [Fin.lt_def] at hj ⊢; exact hj)) (by simpa [c] using hr)
    simpa [c] using h'

/-- Equivalence transport for `PaperLib.BooleanFunction.IsPartialNestedCanalizing` across an index
bijection $e : \iota \simeq \iota'$. -/
theorem IsPartialNestedCanalizing.congr_index {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {X : Set (ι → Bool)} {f : X → Bool} (e : ι ≃ ι') (hf : IsPartialNestedCanalizing X f) :
    IsPartialNestedCanalizing ((fun y : ι' → Bool ↦ y ∘ e) ⁻¹' X)
      (fun y ↦ f ⟨y.1 ∘ e, y.2⟩) :=
  let ⟨σ, a, b, h⟩ := hf
  ⟨_, _, _, (isPartialNestedCanalizingWith_congr_index_iff X f e σ a b).mpr h⟩

/-- Partial nested canalization is invariant under index-type equivalence transport. -/
theorem isPartialNestedCanalizing_congr_index_iff {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (X : Set (ι → Bool)) (f : X → Bool) (e : ι ≃ ι') :
    IsPartialNestedCanalizing ((fun y : ι' → Bool ↦ y ∘ e) ⁻¹' X)
        (fun y ↦ f ⟨y.1 ∘ e, y.2⟩) ↔ IsPartialNestedCanalizing X f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.congr_index e⟩
  obtain ⟨σ, a, b, hσ⟩ := h.congr_index e.symm
  refine ⟨σ, a, b, fun r x hlt hr ↦ ?_⟩
  have hback : (x.1 ∘ e.symm) ∘ e = x.1 := funext fun i ↦ by simp
  have hx : x.1 ∈ (fun x : ι → Bool ↦ x ∘ e.symm) ⁻¹'
      ((fun y : ι' → Bool ↦ y ∘ e) ⁻¹' X) := by
    change (x.1 ∘ e.symm) ∘ e ∈ X; rw [hback]; exact x.2
  have hval := hσ r ⟨x.1, hx⟩ hlt hr
  have hxy : (⟨(x.1 ∘ e.symm) ∘ e, hx⟩ : X) = x := Subtype.ext hback
  dsimp only at hval; rwa [hxy] at hval

/-- Equivalence transport for `PaperLib.BooleanFunction.IsNestedCanalizing` across
$e : \iota \simeq \iota'$. -/
theorem IsNestedCanalizing.congr_index {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {f : (ι → Bool) → Bool} (e : ι ≃ ι') (hf : IsNestedCanalizing f) :
    IsNestedCanalizing (fun y : ι' → Bool ↦ f (y ∘ e)) :=
  (isNestedCanalizing_iff_partial_univ _).mpr
    (((isNestedCanalizing_iff_partial_univ f).mp hf).congr_index e)

/-- Total nested canalization is invariant under index-type equivalence transport. -/
theorem isNestedCanalizing_congr_index_iff {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (f : (ι → Bool) → Bool) (e : ι ≃ ι') :
    IsNestedCanalizing (fun y : ι' → Bool ↦ f (y ∘ e)) ↔ IsNestedCanalizing f := by
  rw [isNestedCanalizing_iff_partial_univ, isNestedCanalizing_iff_partial_univ]
  exact isPartialNestedCanalizing_congr_index_iff Set.univ (fun x ↦ f x.1) e

section Pinning

variable {ι : Type*} [DecidableEq ι]

/-- Embedding $\{j : \iota \mid j \ne i_0\} \to \mathrm{Bool}$ into $\iota \to \mathrm{Bool}$
by pinning coordinate $i_0$ to $c$. -/
def pinEmbed (i₀ : ι) (c : Bool) (y : {j : ι // j ≠ i₀} → Bool) (i : ι) : Bool :=
  if h : i = i₀ then c else y ⟨i, h⟩

/-- Definitional unfolding of `PaperLib.BooleanFunction.pinEmbed`. -/
lemma pinEmbed_def (i₀ : ι) (c : Bool) (y : {j : ι // j ≠ i₀} → Bool) :
    pinEmbed i₀ c y = fun i ↦ if h : i = i₀ then c else y ⟨i, h⟩ := by rfl

/-- Evaluating `PaperLib.BooleanFunction.pinEmbed` at the pinned coordinate $i_0$ yields $c$. -/
@[simp, grind =] lemma pinEmbed_self (i₀ : ι) (c : Bool) (y : {j : ι // j ≠ i₀} → Bool) :
    pinEmbed i₀ c y i₀ = c := by simp [pinEmbed]

/-- Evaluating `PaperLib.BooleanFunction.pinEmbed` at a coordinate $j \ne i_0$ yields $y_j$. -/
@[simp, grind =] lemma pinEmbed_ne {i₀ j : ι} (c : Bool) (y : {k : ι // k ≠ i₀} → Bool)
    (hj : j ≠ i₀) : pinEmbed i₀ c y j = y ⟨j, hj⟩ := by simp [pinEmbed, hj]

/-- Coordinate-pinned domain `PaperLib.BooleanFunction.pinSet` obtained by pulling back $X$ along
`PaperLib.BooleanFunction.pinEmbed`. -/
@[expose] def pinSet (X : Set (ι → Bool)) (i₀ : ι) (c : Bool) :
    Set ({j : ι // j ≠ i₀} → Bool) :=
  pinEmbed i₀ c ⁻¹' X

/-- Definitional unfolding of `PaperLib.BooleanFunction.pinSet`. -/
lemma pinSet_def (X : Set (ι → Bool)) (i₀ : ι) (c : Bool) :
    pinSet X i₀ c = pinEmbed i₀ c ⁻¹' X := rfl

/-- Membership characterization for `PaperLib.BooleanFunction.pinSet`. -/
@[simp, grind =] lemma mem_pinSet_iff {X : Set (ι → Bool)} {i₀ : ι} {c : Bool}
    {y : {j : ι // j ≠ i₀} → Bool} : y ∈ pinSet X i₀ c ↔ pinEmbed i₀ c y ∈ X := Iff.rfl

@[simp] lemma pinSet_univ (i₀ : ι) (c : Bool) : pinSet Set.univ i₀ c = Set.univ := rfl

@[simp] lemma pinSet_empty (i₀ : ι) (c : Bool) : pinSet ∅ i₀ c = ∅ := rfl

/-- Domain monotonicity for `PaperLib.BooleanFunction.pinSet`. -/
lemma pinSet_mono {X Y : Set (ι → Bool)} (hXY : X ⊆ Y) (i₀ : ι) (c : Bool) :
    pinSet X i₀ c ⊆ pinSet Y i₀ c := fun _ hy ↦ hXY hy

/-- `PaperLib.BooleanFunction.pinEmbed` is injective. -/
lemma pinEmbed_injective (i₀ : ι) (c : Bool) : Function.Injective (pinEmbed i₀ c) := by
  intro y₁ y₂ h; ext j; simpa [pinEmbed_ne c _ j.2] using congr_fun h j.1

private lemma card_subtype_ne [Fintype ι] (i₀ : ι) :
    Fintype.card {j : ι // j ≠ i₀} = Fintype.card ι - 1 := by
  change Fintype.card {j : ι // ¬ (j = i₀)} = Fintype.card ι - 1
  rw [Fintype.card_subtype_compl (· = i₀), Fintype.card_subtype_eq i₀]

end Pinning

/-- Coordinate pinning permanence: restricting a partial nested canalizing function $f : X \to
\mathrm{Bool}$ to `PaperLib.BooleanFunction.pinSet` at $(i_0, c)$ yields a partial nested
canalizing function. -/
theorem IsPartialNestedCanalizing.restrict_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (ι → Bool)} {f : X → Bool} (hf : IsPartialNestedCanalizing X f)
    (i₀ : ι) (c : Bool) :
    IsPartialNestedCanalizing (pinSet X i₀ c) (fun y ↦ f ⟨pinEmbed i₀ c y, y.2⟩) := by
  obtain ⟨σ, a, b, h⟩ := hf
  have hk : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  let m : ℕ := Fintype.card ι - 1
  have hm : m + 1 = Fintype.card ι := Nat.sub_add_cancel hk
  let e_card : Fin (m + 1) ≃ Fin (Fintype.card ι) := finCongr hm
  let e_sub : Fin (Fintype.card {j : ι // j ≠ i₀}) ≃ Fin m := finCongr (card_subtype_ne i₀)
  let σ₀ : Fin (m + 1) ≃ ι := e_card.trans σ
  let r₀ : Fin (m + 1) := σ₀.symm i₀
  let e_ne : {q : Fin (m + 1) // q ≠ r₀} ≃ {j : ι // j ≠ i₀} :=
    Equiv.subtypeEquiv σ₀ fun q ↦ not_congr (Equiv.eq_symm_apply σ₀)
  let σ' : Fin (Fintype.card {j : ι // j ≠ i₀}) ≃ {j : ι // j ≠ i₀} :=
    e_sub.trans ((finSuccAboveEquiv r₀).trans e_ne)
  let k_of : Fin m → Fin (Fintype.card ι) := fun s ↦ e_card (r₀.succAbove s)
  let a' : Fin (Fintype.card {j : ι // j ≠ i₀}) → Bool := fun r ↦ a (k_of (e_sub r))
  let b' : Fin (Fintype.card {j : ι // j ≠ i₀}) → Bool := fun r ↦
    if c = a (e_card r₀) ∧ e_card r₀ < k_of (e_sub r) then b (e_card r₀)
    else b (k_of (e_sub r))
  have hσ_r₀ : σ (e_card r₀) = i₀ := σ₀.apply_symm_apply i₀
  have hσ'_apply : ∀ s : Fin m, (σ' (e_sub.symm s)).1 = σ (k_of s) := fun s ↦ by
    simp [σ', e_ne, finSuccAboveEquiv_apply, σ₀, k_of]
  have hk_mono : StrictMono k_of := fun s₁ s₂ hs ↦ Fin.strictMono_succAbove r₀ hs
  refine ⟨σ', a', b', fun r y hlt hr ↦ ?_⟩
  let x : X := ⟨pinEmbed i₀ c y.1, y.2⟩
  have hx_k : ∀ s : Fin m, x.1 (σ (k_of s)) = y.1 (σ' (e_sub.symm s)) := fun s ↦ by
    rw [← hσ'_apply s]; exact pinEmbed_ne c y.1 (σ' (e_sub.symm s)).2
  have hx_r₀ : x.1 (σ (e_card r₀)) = c := by rw [hσ_r₀]; exact pinEmbed_self i₀ c y.1
  have hlt_s : ∀ {s : Fin m}, s < e_sub r → x.1 (σ (k_of s)) ≠ a (k_of s) := fun {s} hs ↦ by
    rw [hx_k s]; simpa [a'] using hlt (e_sub.symm s) (by rw [Fin.lt_def] at hs ⊢; exact hs)
  dsimp only [b']
  split_ifs with hsplit
  · refine h (e_card r₀) x (fun q hq ↦ ?_) (by rw [hx_r₀, hsplit.1])
    let q₀ : Fin (m + 1) := e_card.symm q
    have hq₀ : q₀ ≠ r₀ := ne_of_lt (by rw [Fin.lt_def] at hq ⊢; exact hq)
    obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hq₀
    have hkq : k_of s = q := by simp [k_of, hs, q₀]
    exact hkq ▸ hlt_s (hk_mono.lt_iff_lt.mp (hkq.symm ▸ lt_trans hq hsplit.2))
  · refine h (k_of (e_sub r)) x (fun q hq ↦ ?_) ?_
    · by_cases hqr₀ : q = e_card r₀
      · subst hqr₀; have hc_ne : c ≠ a (e_card r₀) := fun hca ↦ hsplit ⟨hca, hq⟩; rwa [hx_r₀]
      · let q₀ : Fin (m + 1) := e_card.symm q
        have hq₀ : q₀ ≠ r₀ := fun heq ↦ hqr₀ (by rw [← heq]; simp [q₀])
        obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hq₀
        have hkq : k_of s = q := by simp [k_of, hs, q₀]
        exact hkq ▸ hlt_s (hk_mono.lt_iff_lt.mp (hkq.symm ▸ hq))
    · rw [hx_k (e_sub r), e_sub.symm_apply_apply r]; exact hr

end StructuralAPI

/-! ### Subsingleton Base Case and Inductive Peeling Characterization -/

section Peeling

/-- Every partial Boolean function $f : X \to \mathrm{Bool}$ on a subsingleton domain
$X \subseteq (\iota \to \mathrm{Bool})$ is partial nested canalizing. -/
theorem isPartialNestedCanalizing_of_subsingleton {ι : Type*} [Fintype ι]
    {X : Set (ι → Bool)} (hX : X.Subsingleton) (f : X → Bool) :
    IsPartialNestedCanalizing X f := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  by_cases hne : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨σ, fun _ ↦ false, fun _ ↦ f ⟨x₀, hx₀⟩,
      fun _ x _ _ ↦ by have hxeq : x = ⟨x₀, hx₀⟩ := Subtype.ext (hX x.2 hx₀); rw [hxeq]⟩
  · exact ⟨σ, fun _ ↦ false, fun _ ↦ false, fun _ x _ _ ↦ False.elim (hne ⟨x.1, x.2⟩)⟩

universe u

/-- Inductive peeling characterization of partial nested canalizing functions: $f : X \to
\mathrm{Bool}$ peels to a subsingleton domain by repeatedly fixing a canalizing coordinate
$(i, a, b)$ to its non-canalizing value $!a$. -/
inductive IsPartialNCPeel :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (X : Set (ι → Bool)), (X → Bool) → Prop
  | base {ι : Type u} [Fintype ι] [DecidableEq ι] {X : Set (ι → Bool)} (f : X → Bool)
      (hX : X.Subsingleton) : IsPartialNCPeel X f
  | step {ι : Type u} [Fintype ι] [DecidableEq ι] {X : Set (ι → Bool)} (f : X → Bool)
      (i : ι) (a b : Bool) (hc : IsCanalizingOnAt X f i a b)
      (hrest : IsPartialNCPeel (pinSet X i (!a)) (fun y ↦ f ⟨pinEmbed i (!a) y, y.2⟩)) :
      IsPartialNCPeel X f

private def prependIndexEquiv {ι : Type*} [DecidableEq ι] (i : ι) {m : ℕ}
    (σ₀ : Fin m ≃ {j : ι // j ≠ i}) : Fin (m + 1) ≃ ι where
  toFun := Fin.cases i (fun j ↦ (σ₀ j).1)
  invFun x := if hx : x = i then 0 else (σ₀.symm ⟨x, hx⟩).succ
  left_inv r := by induction r using Fin.cases with | zero => simp | succ j => simp [(σ₀ j).2]
  right_inv x := by by_cases hx : x = i <;> simp [hx]

private lemma isPartialNCPeel_of_card_eq :
    ∀ (k : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] {X : Set (ι → Bool)} {f : X → Bool},
      Fintype.card ι = k → IsPartialNestedCanalizing X f → IsPartialNCPeel X f
  | 0, ι, _, _, X, f, hcard, _ => by
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    exact IsPartialNCPeel.base f fun _ _ _ _ ↦ funext fun i ↦ IsEmpty.elim hempty i
  | m + 1, ι, _, _, X, f, hcard, hnc => by
    obtain ⟨σ, a, b, h⟩ := hnc
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (hcard ▸ Nat.zero_lt_succ m)
    let r₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
    have hrest_nc := IsPartialNestedCanalizing.restrict_const ⟨σ, a, b, h⟩ (σ r₀) (!(a r₀))
    have hsub : Fintype.card {j : ι // j ≠ σ r₀} = m := by
      rw [card_subtype_ne (σ r₀), hcard, Nat.add_sub_cancel]
    exact IsPartialNCPeel.step f (σ r₀) (a r₀) (b r₀) h.isCanalizingOnAt_zero
      (isPartialNCPeel_of_card_eq m hsub hrest_nc)

/-- Inductive peeling equivalence: a partial Boolean function $f : X \to \mathrm{Bool}$ is partial
nested canalizing (`PaperLib.BooleanFunction.IsPartialNestedCanalizing`) if and only if it
satisfies `PaperLib.BooleanFunction.IsPartialNCPeel`. -/
theorem isPartialNestedCanalizing_iff_peel {ι : Type u} [Fintype ι] [DecidableEq ι]
    (X : Set (ι → Bool)) (f : X → Bool) :
    IsPartialNestedCanalizing X f ↔ IsPartialNCPeel X f := by
  refine ⟨fun h ↦ isPartialNCPeel_of_card_eq (Fintype.card ι) rfl h, fun hpeel ↦ ?_⟩
  induction hpeel with
  | base f hX => exact isPartialNestedCanalizing_of_subsingleton hX f
  | @step ι _ _ X f i a b hc _ ih =>
    obtain ⟨σ₀, a₀, b₀, hnc⟩ := ih
    let m : ℕ := Fintype.card ι - 1
    let e_card : Fin (m + 1) ≃ Fin (Fintype.card ι) :=
      finCongr (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩))
    let e_sub : Fin (Fintype.card {j : ι // j ≠ i}) ≃ Fin m := finCongr (card_subtype_ne i)
    let σ : Fin (Fintype.card ι) ≃ ι :=
      e_card.symm.trans (prependIndexEquiv i (e_sub.symm.trans σ₀))
    let a' : Fin (Fintype.card ι) → Bool := fun r ↦
      Fin.cases a (fun j ↦ a₀ (e_sub.symm j)) (e_card.symm r)
    let b' : Fin (Fintype.card ι) → Bool := fun r ↦
      Fin.cases b (fun j ↦ b₀ (e_sub.symm j)) (e_card.symm r)
    have hσ_zero : σ (e_card 0) = i := by
      dsimp only [σ]; rw [Equiv.trans_apply, e_card.symm_apply_apply]; rfl
    have ha_zero : a' (e_card 0) = a := by dsimp only [a']; rw [e_card.symm_apply_apply]; rfl
    have hσ_succ : ∀ q, σ (e_card (e_sub q).succ) = (σ₀ q).1 := fun q ↦ by
      dsimp only [σ]; rw [Equiv.trans_apply, e_card.symm_apply_apply]
      change (σ₀ (e_sub.symm (e_sub q))).1 = (σ₀ q).1; rw [e_sub.symm_apply_apply]
    have ha_succ : ∀ q, a' (e_card (e_sub q).succ) = a₀ q := fun q ↦ by
      dsimp only [a']; rw [e_card.symm_apply_apply, Fin.cases_succ, e_sub.symm_apply_apply]
    refine ⟨σ, a', b', fun r x hlt hr ↦ ?_⟩
    cases hr₀ : e_card.symm r using Fin.cases with
    | zero =>
      have hr_eq : r = e_card 0 :=
        e_card.symm.injective (hr₀.trans (e_card.symm_apply_apply 0).symm)
      rw [hr_eq, hσ_zero, ha_zero] at hr
      have hbr : b' r = b := by dsimp only [b']; rw [hr₀]; rfl
      rw [hbr]; exact hc x hr
    | succ j =>
      have hr_eq : r = e_card j.succ :=
        e_card.symm.injective (hr₀.trans (e_card.symm_apply_apply j.succ).symm)
      have h0_lt : e_card 0 < r := by
        rw [Fin.lt_def]; change 0 < (e_card.symm r).1; rw [hr₀]; exact Nat.zero_lt_succ j.1
      have hxi_ne : x.1 i ≠ a := by have h0 := hlt (e_card 0) h0_lt; rwa [hσ_zero, ha_zero] at h0
      have hxi : x.1 i = !a := by cases hxa : a <;> cases hxi' : x.1 i <;> simp_all
      let y : {k : ι // k ≠ i} → Bool := fun k ↦ x.1 k.1
      have hy_eq : pinEmbed i (!a) y = x.1 := by ext k; by_cases hki : k = i <;> simp [hki, hxi, y]
      have hy_mem : y ∈ pinSet X i (!a) := by rw [mem_pinSet_iff, hy_eq]; exact x.2
      have hr' : y (σ₀ (e_sub.symm j)) = a₀ (e_sub.symm j) := by
        have hre := hr; rw [hr_eq, ← e_sub.apply_symm_apply j, hσ_succ, ha_succ] at hre; exact hre
      have hval := hnc (e_sub.symm j) ⟨y, hy_mem⟩ (fun q hq ↦ ?_) hr'
      · have hx_eq : (⟨pinEmbed i (!a) y, hy_mem⟩ : X) = x := Subtype.ext hy_eq
        have hbr : b' r = b₀ (e_sub.symm j) := by dsimp only [b']; rw [hr₀, Fin.cases_succ]
        rw [hbr, ← hx_eq]; exact hval
      · have hlt_r : e_card (e_sub q).succ < r := by
          rw [Fin.lt_def]; change (e_sub q).succ.1 < (e_card.symm r).1
          rw [hr₀]; exact Fin.succ_lt_succ_iff.mpr (by rw [Fin.lt_def] at hq ⊢; exact hq)
        have hq' := hlt (e_card (e_sub q).succ) hlt_r; rwa [hσ_succ, ha_succ] at hq'

end Peeling

/-! ### Boolean Witnesses and Separations -/

section Witnesses

/-- Finite Boolean conjunction on $\iota \to \mathrm{Bool}$. -/
def andBool {ι : Type*} [Fintype ι] (z : ι → Bool) : Bool := decide (∀ i : ι, z i = true)

/-- Definitional unfolding of `PaperLib.BooleanFunction.andBool`. -/
lemma andBool_def {ι : Type*} [Fintype ι] (z : ι → Bool) :
    andBool z = decide (∀ i : ι, z i = true) := by rfl

@[grind =] lemma andBool_eq_true_iff {ι : Type*} [Fintype ι] {z : ι → Bool} :
    andBool z = true ↔ ∀ i : ι, z i = true := decide_eq_true_iff

@[grind =] lemma andBool_eq_false_iff {ι : Type*} [Fintype ι] {z : ι → Bool} :
    andBool z = false ↔ ∃ i : ι, z i = false := by simp [andBool]

@[simp, grind =] lemma andBool_true {ι : Type*} [Fintype ι] :
    andBool (fun _ : ι ↦ true) = true := by simp [andBool]

/-- Two-variable exclusive-or on $\mathrm{Fin}\,2 \to \mathrm{Bool}$. -/
def xorBool (x : Fin 2 → Bool) : Bool := xor (x 0) (x 1)

/-- Definitional unfolding of `PaperLib.BooleanFunction.xorBool`. -/
lemma xorBool_def (x : Fin 2 → Bool) : xorBool x = xor (x 0) (x 1) := by rfl

@[simp, grind =] lemma xorBool_apply (x : Fin 2 → Bool) : xorBool x = xor (x 0) (x 1) := by rfl

/-- Every constant Boolean function on a finite index type $\iota$ is nested canalizing. -/
theorem isNestedCanalizing_const {ι : Type*} [Fintype ι] (c : Bool) :
    IsNestedCanalizing (fun _ : ι → Bool ↦ c) :=
  ⟨(Fintype.equivFin ι).symm, fun _ ↦ false, fun _ ↦ c, fun _ _ _ _ ↦ rfl⟩

/-- No constant Boolean function on a nonempty finite index type $\iota$ is strictly nested
canalizing. -/
theorem not_isStrictNestedCanalizing_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : Bool) :
    ¬ IsStrictNestedCanalizing (fun _ : ι → Bool ↦ c) := by
  rintro ⟨σ, a, b, hnc, hstrict⟩
  have hk : 0 < Fintype.card ι := Fintype.card_pos
  let last : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hb_last : c = b last := hnc last (fun i ↦ if σ.symm i = last then a last
    else !(a (σ.symm i))) (fun j hj ↦ by simp [ne_of_lt hj]) (by simp)
  have hc_not : c = !(b last) := hstrict (fun i ↦ !(a (σ.symm i))) (fun j ↦ by simp) hk
  rw [← hb_last] at hc_not; exact Bool.not_ne_self c hc_not.symm

/-- On $\mathrm{Fin}\,1 \to \mathrm{Bool}$, no constant Boolean function is strictly nested
canalizing, separating weak and strict nested canalization. -/
theorem not_isStrictNestedCanalizing_const_fin_one (c : Bool) :
    ¬ IsStrictNestedCanalizing (fun _ : Fin 1 → Bool ↦ c) :=
  not_isStrictNestedCanalizing_const c

/-- Finite Boolean disjunction `BooleanFunction.orBool` is strictly nested canalizing. -/
theorem isStrictNestedCanalizing_orBool {ι : Type*} [Fintype ι] :
    IsStrictNestedCanalizing (orBool (ι := ι)) := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨σ, fun _ ↦ true, fun _ ↦ true, fun r x _ hr ↦ orBool_eq_true_of_eq_true hr,
    fun x hx _ ↦ orBool_eq_false_iff.mpr fun i ↦
      Bool.eq_false_iff.mpr (by simpa [σ] using hx (σ.symm i))⟩

/-- Finite Boolean conjunction `PaperLib.BooleanFunction.andBool` is strictly nested canalizing. -/
theorem isStrictNestedCanalizing_andBool {ι : Type*} [Fintype ι] :
    IsStrictNestedCanalizing (andBool (ι := ι)) := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨σ, fun _ ↦ false, fun _ ↦ false, fun r x _ hr ↦ andBool_eq_false_iff.mpr ⟨σ r, hr⟩,
    fun x hx _ ↦ andBool_eq_true_iff.mpr fun i ↦
      Bool.eq_true_of_not_eq_false (by simpa [σ] using hx (σ.symm i))⟩

/-- Global parity `BooleanFunction.parity` on $\iota \to \mathrm{Bool}$ is not canalizing whenever
$|\iota| \ge 2$. -/
theorem not_isCanalizingOn_parity {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) :
    ¬ IsCanalizingOn Set.univ (fun x : (Set.univ : Set (ι → Bool)) ↦ parity x.1) := by
  classical
  rintro ⟨i, a, b, h⟩
  obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card (lt_of_lt_of_le Nat.one_lt_two hcard) i
  let x : ι → Bool := fun k ↦ if k = i then a else false
  have hx1 : parity x = b := h ⟨x, Set.mem_univ x⟩ (by simp [x])
  have hx2 : parity (flipCoord j x) = b := h ⟨flipCoord j x, Set.mem_univ _⟩ (by
    dsimp only; rw [flipCoord_of_ne x hji.symm]; simp [x])
  rw [parity_flipCoord, hx1] at hx2; exact Bool.not_ne_self b hx2

/-- Two-variable exclusive-or `PaperLib.BooleanFunction.xorBool` is not canalizing on `Set.univ`.
-/
theorem not_isCanalizingOn_xorBool :
    ¬ IsCanalizingOn Set.univ (fun x : (Set.univ : Set (Fin 2 → Bool)) ↦ xorBool x.1) := by
  rintro ⟨i, a, b, h⟩
  fin_cases i
  · have h0 : xor a false = b := h ⟨fun k ↦ if k = 0 then a else false, Set.mem_univ _⟩ rfl
    have h1 : xor a true = b := h ⟨fun k ↦ if k = 0 then a else true, Set.mem_univ _⟩ rfl
    cases a <;> cases b <;> simp_all
  · have h0 : xor false a = b := h ⟨fun k ↦ if k = 1 then a else false, Set.mem_univ _⟩ rfl
    have h1 : xor true a = b := h ⟨fun k ↦ if k = 1 then a else true, Set.mem_univ _⟩ rfl
    cases a <;> cases b <;> simp_all

/-- Two-variable exclusive-or `PaperLib.BooleanFunction.xorBool` is not nested canalizing. -/
theorem not_isNestedCanalizing_xorBool : ¬ IsNestedCanalizing xorBool := fun hnc ↦
  not_isCanalizingOn_xorBool ((isNestedCanalizing_iff_partial_univ _).mp hnc).isCanalizingOn

end Witnesses

end PaperLib.BooleanFunction
