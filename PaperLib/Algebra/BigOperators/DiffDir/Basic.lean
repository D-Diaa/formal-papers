/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Order.WithBot
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.FinRange
import TauCeti.Algebra.BigOperators.Ring.List

/-!
# Directional Derivations, Multi-Graded Shifts, and Closed Multiple Products

This module establishes algebraic and combinatorial infrastructure for horizontal and vertical
directional derivations acting on associative (not necessarily commutative) `R`-algebras endowed
with an associative `l`-ary multilinear product `MultilinearMap.mkPiAlgebraFin` and internal
multi-gradings:

1. **Directional indices and commutation relations (`PaperLib.DiffDir`)**:
   the two-element direction index `PaperLib.DiffDir` (`horiz` and `vert`) with
   opposite-direction involution `PaperLib.DiffDir.opp`, scalar commutation relations
   `PaperLib.DiffDir.SatisfiesCommRel`, endomorphism-valued commutation relations
   `PaperLib.DiffDir.SatisfiesEndCommRel`, and pairwise zero-composition predicates
   `PaperLib.DiffDir.IsZeroProduct`.
2. **Multi-index shifts (`PaperLib.DiffDir.MultiIndex`, `PaperLib.DiffDir.shiftIndex`)**:
   the finitely supported multi-index group `(ℤ →₀ ℤ) × (ℤ →₀ ℤ)` and single-slot index shift
   `n_i ↦ n_i + 1, m_i ↦ m_i - 1`.
3. **Associative `l`-ary multilinear products (`PaperLib.DiffDir.multiProd`) and Leibniz rules**:
   the `l`-ary product `(Fin l → A) →ₘₗ[R] A` realized via `MultilinearMap.mkPiAlgebraFin`,
   specialization and slot-update APIs, grading coherence `PaperLib.DiffDir.multiProd_mem_grade`,
   the `l`-ary Leibniz rule `PaperLib.DiffDir.deriv_map_multiProd` for derivations in
   `TauCeti.derivationLieAlgebra R A`, and grading homogeneity `PaperLib.DiffDir.IsHomogeneousDiff`.
4. **Distributed vanishing ideals and maximal powers**:
   distributed vanishing ideals `PaperLib.DiffDir.IsDistributedIdeal`, distributed tuple and pair
   vanishing (`PaperLib.DiffDir.VanishesWhenDistributed`, `PaperLib.DiffDir.VanishesPair`), and
   distributed maximal powers `PaperLib.DiffDir.HasDistributedMaxPower`, together with monotonicity,
   containment, and commutative nilpotency equivalences.
5. **Closed completions, maximal differential orders, and admissible words**:
   complement-vanishing closed completions `PaperLib.DiffDir.IsClosedCompletion`, maximal
   differential orders `PaperLib.DiffDir.HasMaxDiffOrder`, iterated differential words
   `PaperLib.DiffDir.DiffWord` with right-to-left evaluation `PaperLib.DiffDir.evalDiffWord`,
   recurrence admissibility `PaperLib.DiffDir.IsAdmissibleWord` with `WithTop ℕ` order bounds, and
   multi-grading coherence `PaperLib.DiffDir.evalDiffWord_mem_grade`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.DiffDir`, `PaperLib.DiffDir.opp`: horizontal/vertical differential direction index and
  opposite-direction involution.
* `PaperLib.DiffDir.SatisfiesCommRel`, `PaperLib.DiffDir.SatisfiesEndCommRel`,
  `PaperLib.DiffDir.IsZeroProduct`: scalar and endomorphism commutation relations and zero-product
  conditions.
* `PaperLib.DiffDir.MultiIndex`, `PaperLib.DiffDir.shiftIndex`: finitely supported bi-sequence
  multi-index group and single-slot shifts.
* `PaperLib.DiffDir.multiProd`, `PaperLib.DiffDir.IsHomogeneousDiff`: associative `l`-ary
  multilinear product and homogeneous derivations.
* `PaperLib.DiffDir.IsDistributedIdeal`, `PaperLib.DiffDir.VanishesWhenDistributed`,
  `PaperLib.DiffDir.VanishesPair`, `PaperLib.DiffDir.HasDistributedMaxPower`: distributed
  vanishing ideals and maximal powers.
* `PaperLib.DiffDir.IsClosedCompletion`, `PaperLib.DiffDir.HasMaxDiffOrder`,
  `PaperLib.DiffDir.DiffWord`, `PaperLib.DiffDir.evalDiffWord`,
  `PaperLib.DiffDir.IsAdmissibleWord`: closed completions, maximal differential orders, and
  admissible differential words.

## Main results

* `PaperLib.DiffDir.opp_opp`, `PaperLib.DiffDir.opp_ne`, `PaperLib.DiffDir.ne_opp`,
  `PaperLib.DiffDir.satisfiesCommRel_toEndCommRel`: involution properties and scalar-to-endomorphism
  commutation.
* `PaperLib.DiffDir.shiftIndex_fst`, `PaperLib.DiffDir.shiftIndex_snd`,
  `PaperLib.DiffDir.shiftIndex_fst_add_snd`, `PaperLib.DiffDir.add_shiftIndex_fst_self`,
  `PaperLib.DiffDir.add_shiftIndex_snd_self`, `PaperLib.DiffDir.add_shiftIndex_of_ne`:
  coordinate laws for single-slot shifts.
* `PaperLib.DiffDir.multiProd_apply`, `PaperLib.DiffDir.multiProd_append`,
  `PaperLib.DiffDir.multiProd_mem_grade`, `PaperLib.DiffDir.deriv_map_list_prod`,
  `PaperLib.DiffDir.deriv_map_multiProd`, `PaperLib.DiffDir.IsHomogeneousDiff.iterate_mem`:
  `l`-ary product identities, Leibniz rule, and grading coherence.
* `PaperLib.DiffDir.IsDistributedIdeal.mono`,
  `PaperLib.DiffDir.hasDistributedMaxPower_iff_pow_eq_zero_comm`: monotonicity, containment, and
  commutative nilpotency equivalence for distributed vanishing ideals.
* `PaperLib.DiffDir.apply_multiProd_of_isClosedCompletion`, `PaperLib.DiffDir.hasMaxDiffOrder_iff`,
  `PaperLib.DiffDir.evalDiffWord_append`, `PaperLib.DiffDir.evalDiffWord_mem_grade`: closed
  completion restriction, maximal-order characterization, and word grading coherence.

## References

* [N. Jacobson, *Structure of rings*][Jacobson1956] (1956), Colloquium Publications. American
  Mathematical Society 37, Ch. I–II, Zbl 0073.02002.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Elements of Mathematics, Ch. III,
  Sections 3, 4, and 10, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. I, Sections
  2–5; Ch. XVI, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

derivation, Leibniz rule, multilinear product, multi-index, distributed ideal, differential word
-/

public section

namespace PaperLib

open scoped BigOperators

/-- Direction index distinguishing horizontal (`horiz`) and vertical (`vert`) differentials. -/
inductive DiffDir : Type
  | horiz
  | vert
  deriving DecidableEq

namespace DiffDir

/-! ### Differential direction involution and commutation relations -/

section Direction

/-- `Fintype` instance on `PaperLib.DiffDir`. -/
instance instFintypeDiffDir : Fintype DiffDir :=
  ⟨{.horiz, .vert}, fun a ↦ by cases a <;> simp⟩

/-- The opposite differential direction (`horiz ↔ vert`). -/
@[expose]
def opp : DiffDir → DiffDir
  | .horiz => .vert
  | .vert => .horiz

/-- Opposite direction of `horiz` is `vert`. -/
@[simp]
theorem opp_horiz : DiffDir.horiz.opp = .vert :=
  rfl

/-- Opposite direction of `vert` is `horiz`. -/
@[simp]
theorem opp_vert : DiffDir.vert.opp = .horiz :=
  rfl

/-- Applying `opp` twice returns the original direction. -/
@[simp]
theorem opp_opp (a : DiffDir) : a.opp.opp = a := by
  cases a <;> rfl

/-- The opposite direction of `a : DiffDir` is distinct from `a`. -/
theorem opp_ne (a : DiffDir) : a.opp ≠ a := by
  cases a <;> decide

/-- `a : DiffDir` is distinct from its opposite direction `a.opp`. -/
theorem ne_opp (a : DiffDir) : a ≠ a.opp :=
  (opp_ne a).symm

end Direction

section CommRel

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Scalar commutation relation `d a (d b x) = coeff a b • d b (d a x)`. -/
def SatisfiesCommRel (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    (coeff : DiffDir → DiffDir → R) : Prop :=
  ∀ (a b : DiffDir) (x : A),
    (d a : Module.End R A) ((d b : Module.End R A) x) =
      coeff a b • (d b : Module.End R A) ((d a : Module.End R A) x)

/-- Characterization of `SatisfiesCommRel`. -/
theorem satisfiesCommRel_iff {d : DiffDir → TauCeti.derivationLieAlgebra R A}
    {coeff : DiffDir → DiffDir → R} :
    SatisfiesCommRel d coeff ↔
      ∀ (a b : DiffDir) (x : A),
        (d a : Module.End R A) ((d b : Module.End R A) x) =
          coeff a b • (d b : Module.End R A) ((d a : Module.End R A) x) :=
  Iff.rfl

/-- Applying a scalar commutation relation `SatisfiesCommRel`. -/
theorem SatisfiesCommRel.apply {d : DiffDir → TauCeti.derivationLieAlgebra R A}
    {coeff : DiffDir → DiffDir → R} (h : SatisfiesCommRel d coeff) (a b : DiffDir) (x : A) :
    (d a : Module.End R A) ((d b : Module.End R A) x) =
      coeff a b • (d b : Module.End R A) ((d a : Module.End R A) x) :=
  h a b x

/-- Endomorphism-valued commutation relation `d a (d b x) = op a b (d b (d a x))`. -/
def SatisfiesEndCommRel (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    (op : DiffDir → DiffDir → Module.End R A) : Prop :=
  ∀ (a b : DiffDir) (x : A),
    (d a : Module.End R A) ((d b : Module.End R A) x) =
      op a b ((d b : Module.End R A) ((d a : Module.End R A) x))

/-- Characterization of `SatisfiesEndCommRel`. -/
theorem satisfiesEndCommRel_iff {d : DiffDir → TauCeti.derivationLieAlgebra R A}
    {op : DiffDir → DiffDir → Module.End R A} :
    SatisfiesEndCommRel d op ↔
      ∀ (a b : DiffDir) (x : A),
        (d a : Module.End R A) ((d b : Module.End R A) x) =
          op a b ((d b : Module.End R A) ((d a : Module.End R A) x)) :=
  Iff.rfl

/-- Zero-product condition `d a ∘ d b = 0` for a pair of directions `a, b : DiffDir`. -/
def IsZeroProduct (d : DiffDir → TauCeti.derivationLieAlgebra R A) (a b : DiffDir) : Prop :=
  ∀ x : A, (d a : Module.End R A) ((d b : Module.End R A) x) = 0

/-- Characterization of `IsZeroProduct`. -/
theorem isZeroProduct_iff {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a b : DiffDir} :
    IsZeroProduct d a b ↔ ∀ x : A, (d a : Module.End R A) ((d b : Module.End R A) x) = 0 :=
  Iff.rfl

/-- Applying a zero-product condition `IsZeroProduct`. -/
theorem IsZeroProduct.apply {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a b : DiffDir}
    (h : IsZeroProduct d a b) (x : A) :
    (d a : Module.End R A) ((d b : Module.End R A) x) = 0 :=
  h x

/-- A scalar commutation relation induces the corresponding endomorphism commutation relation via
scalar multiplication. -/
theorem satisfiesCommRel_toEndCommRel {d : DiffDir → TauCeti.derivationLieAlgebra R A}
    {coeff : DiffDir → DiffDir → R} (h : SatisfiesCommRel d coeff) :
    SatisfiesEndCommRel d (fun a b ↦ coeff a b • 1) := by
  intro a b x
  simpa using h a b x

end CommRel

/-! ### Multi-index group and single-slot shifts -/

section MultiIndex

/-- The `ℤ`-indexed horizontal and vertical multi-index group `(ℤ →₀ ℤ) × (ℤ →₀ ℤ)` of finitely
supported `ℤ`-valued sequences `(n, m)`. -/
abbrev MultiIndex : Type := (ℤ →₀ ℤ) × (ℤ →₀ ℤ)

/-- Single-slot index shift `n_i ↦ n_i + 1, m_i ↦ m_i - 1` corresponding to the action of the
`i`-th horizontal or vertical differential, leaving all other indices fixed. -/
noncomputable def shiftIndex (i : ℤ) : MultiIndex :=
  (Finsupp.single i 1, Finsupp.single i (-1))

/-- Defining equation of `shiftIndex`. -/
theorem shiftIndex_def (i : ℤ) :
    shiftIndex i = (Finsupp.single i 1, Finsupp.single i (-1)) :=
  (rfl)

/-- Upper component of `shiftIndex i`. -/
@[simp]
theorem shiftIndex_fst (i : ℤ) : (shiftIndex i).1 = Finsupp.single i 1 :=
  (rfl)

/-- Lower component of `shiftIndex i`. -/
@[simp]
theorem shiftIndex_snd (i : ℤ) : (shiftIndex i).2 = Finsupp.single i (-1) :=
  (rfl)

/-- Coordinate evaluation of the upper component of `shiftIndex i`. -/
theorem shiftIndex_fst_apply (i j : ℤ) : (shiftIndex i).1 j = if i = j then 1 else 0 := by
  simp [Finsupp.single_apply]

/-- Coordinate evaluation of the lower component of `shiftIndex i`. -/
theorem shiftIndex_snd_apply (i j : ℤ) : (shiftIndex i).2 j = if i = j then -1 else 0 := by
  by_cases h : i = j <;> simp [h]

/-- Adding the upper and lower components of `shiftIndex i` yields `0`. -/
theorem shiftIndex_fst_add_snd (i : ℤ) : (shiftIndex i).1 + (shiftIndex i).2 = 0 := by
  ext j
  by_cases h : i = j <;> simp [h]

/-- Shifting by `shiftIndex i` increments the `i`-th upper coordinate by `1`. -/
theorem add_shiftIndex_fst_self (x : MultiIndex) (i : ℤ) :
    (x + shiftIndex i).1 i = x.1 i + 1 := by
  simp

/-- Shifting by `shiftIndex i` decrements the `i`-th lower coordinate by `1`. -/
theorem add_shiftIndex_snd_self (x : MultiIndex) (i : ℤ) :
    (x + shiftIndex i).2 i = x.2 i - 1 := by
  simp [sub_eq_add_neg]

/-- Shifting by `shiftIndex i` leaves all coordinates `j ≠ i` unchanged. -/
theorem add_shiftIndex_of_ne (x : MultiIndex) {i j : ℤ} (hij : i ≠ j) :
    (x + shiftIndex i).1 j = x.1 j ∧ (x + shiftIndex i).2 j = x.2 j := by
  simp [hij]

end MultiIndex

/-! ### Associative `l`-ary multilinear product -/

section MultiProd

variable (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- The associative `l`-ary multilinear product `A^l → A` over a commutative ring `R` in an
associative (not necessarily commutative) `R`-algebra `A`, realized via Mathlib's canonical
`MultilinearMap.mkPiAlgebraFin`. -/
def multiProd (l : ℕ) : (Fin l → A) →ₘₗ[R] A :=
  MultilinearMap.mkPiAlgebraFin R l A

/-- Defining equation of `multiProd`. -/
theorem multiProd_def (l : ℕ) :
    multiProd R (A := A) l = MultilinearMap.mkPiAlgebraFin R l A :=
  (rfl)

/-- Pointwise evaluation of `multiProd R l` as an ordered list product. -/
theorem multiProd_apply {l : ℕ} (f : Fin l → A) :
    multiProd R l f = (List.ofFn f).prod :=
  (rfl)

/-- Nullary specialization of `multiProd`. -/
@[simp]
theorem multiProd_zero (f : Fin 0 → A) :
    multiProd R 0 f = 1 := by
  simp [multiProd_apply]

/-- Unary specialization of `multiProd`. -/
@[simp]
theorem multiProd_one (f : Fin 1 → A) :
    multiProd R 1 f = f 0 := by
  simp [multiProd_apply]

/-- Binary specialization of `multiProd`. -/
@[simp]
theorem multiProd_two (f : Fin 2 → A) :
    multiProd R 2 f = f 0 * f 1 := by
  simp [multiProd_apply, List.ofFn_succ]

/-- An `l`-ary product vanishes if any entry is zero. -/
theorem multiProd_eq_zero_of_exists_zero {l : ℕ} {f : Fin l → A} (h : ∃ i, f i = 0) :
    multiProd R l f = 0 := by
  obtain ⟨i, hi⟩ := h
  exact (multiProd R l).map_coord_zero i hi

/-- The `l`-ary product of a constant tuple equals the `l`-th power. -/
@[simp]
theorem multiProd_const (l : ℕ) (x : A) :
    multiProd R l (fun _ ↦ x) = x ^ l := by
  rw [multiProd_def, MultilinearMap.mkPiAlgebraFin_apply_const]

/-- Associativity of the `l`-ary product under concatenation of tuples. -/
theorem multiProd_append {l₁ l₂ : ℕ} (f : Fin l₁ → A) (g : Fin l₂ → A) :
    multiProd R (l₁ + l₂) (Fin.append f g) = multiProd R l₁ f * multiProd R l₂ g := by
  simp [multiProd_apply]

/-- Additivity of `multiProd` in a single slot `i`. -/
theorem multiProd_update_add {l : ℕ} (f : Fin l → A) (i : Fin l) (x y : A) :
    multiProd R l (Function.update f i (x + y)) =
      multiProd R l (Function.update f i x) + multiProd R l (Function.update f i y) :=
  (multiProd R l).map_update_add f i x y

/-- `R`-scalar homogeneity of `multiProd` in a single slot `i`. -/
theorem multiProd_update_smul {l : ℕ} (f : Fin l → A) (i : Fin l) (c : R) (x : A) :
    multiProd R l (Function.update f i (c • x)) =
      c • multiProd R l (Function.update f i x) :=
  (multiProd R l).map_update_smul f i c x

/-- Negation compatibility of `multiProd` in a single slot `i`. -/
theorem multiProd_update_neg {l : ℕ} (f : Fin l → A) (i : Fin l) (x : A) :
    multiProd R l (Function.update f i (-x)) = -multiProd R l (Function.update f i x) :=
  (multiProd R l).map_update_neg f i x

/-- Replacing any slot of `multiProd` with `0` yields `0`. -/
theorem multiProd_update_zero {l : ℕ} (f : Fin l → A) (i : Fin l) :
    multiProd R l (Function.update f i 0) = 0 :=
  (multiProd R l).map_update_zero f i

/-- Grading coherence: if every factor `f i` lies in `𝒜 (deg i)`, then `multiProd R l f` lies in
`𝒜 (∑ i, deg i)`. -/
theorem multiProd_mem_grade {ι : Type*} [AddCommGroup ι]
    (𝒜 : ι → Submodule R A) [SetLike.GradedMonoid 𝒜] {l : ℕ} {f : Fin l → A}
    {deg : Fin l → ι} (hf : ∀ i, f i ∈ 𝒜 (deg i)) :
    multiProd R l f ∈ 𝒜 (∑ i, deg i) := by
  rw [multiProd_apply]
  have hmem := SetLike.list_prod_ofFn_mem_graded (A := 𝒜) deg f hf
  simpa [Fin.sum_ofFn] using hmem

end MultiProd

/-! ### `l`-ary Leibniz formula and grading homogeneity for `TauCeti.derivationLieAlgebra` -/

section DerivationLeibniz

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Leibniz rule for a list product under a noncommutative `R`-algebra derivation
`D : TauCeti.derivationLieAlgebra R A`. -/
theorem deriv_map_list_prod (D : TauCeti.derivationLieAlgebra R A) (l : List A) :
    (D : Module.End R A) l.prod =
      ((List.finRange l.length).map
        (fun i : Fin l.length ↦ (l.set i ((D : Module.End R A) l[i])).prod)).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.prod_cons, TauCeti.derivationLieAlgebra.leibniz, ih]
    simp only [List.length_cons, List.finRange_succ, List.map_cons, List.sum_cons,
      List.set_cons_zero, List.prod_cons, Fin.val_zero]
    congr 1
    rw [← List.sum_map_mul_left, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
    simp [List.set_cons_succ, List.prod_cons]

/-- The `l`-ary Leibniz formula: applying a noncommutative derivation
`D : TauCeti.derivationLieAlgebra R A` to a multiple product distributes as the sum over all slots
of replacing that factor by `(D : Module.End R A) (f i)`. -/
theorem deriv_map_multiProd (D : TauCeti.derivationLieAlgebra R A) {l : ℕ} (f : Fin l → A) :
    (D : Module.End R A) (multiProd R l f) =
      ∑ i : Fin l, multiProd R l (Function.update f i ((D : Module.End R A) (f i))) := by
  simpa [multiProd_apply] using
    TauCeti.map_prod_ofFn_of_leibniz (D : Module.End R A)
      (TauCeti.derivationLieAlgebra.leibniz D) f

end DerivationLeibniz

section Homogeneous

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup ι]

/-- A derivation `D : TauCeti.derivationLieAlgebra R A` is homogeneous of degree `shift : ι` with
respect to a family of `R`-submodules `𝒜 : ι → Submodule R A` if `(D : Module.End R A)` maps
`𝒜 g` into `𝒜 (g + shift)` for every `g : ι`. -/
def IsHomogeneousDiff (𝒜 : ι → Submodule R A) (shift : ι)
    (D : TauCeti.derivationLieAlgebra R A) : Prop :=
  ∀ ⦃g : ι⦄ ⦃x : A⦄, x ∈ 𝒜 g → (D : Module.End R A) x ∈ 𝒜 (g + shift)

/-- Characterization of `IsHomogeneousDiff`. -/
theorem isHomogeneousDiff_iff {𝒜 : ι → Submodule R A} {shift : ι}
    {D : TauCeti.derivationLieAlgebra R A} :
    IsHomogeneousDiff 𝒜 shift D ↔
      ∀ ⦃g : ι⦄ ⦃x : A⦄, x ∈ 𝒜 g → (D : Module.End R A) x ∈ 𝒜 (g + shift) :=
  Iff.rfl

/-- Applying a homogeneous derivation maps `𝒜 g` into `𝒜 (g + shift)`. -/
theorem IsHomogeneousDiff.apply {𝒜 : ι → Submodule R A} {shift : ι}
    {D : TauCeti.derivationLieAlgebra R A} (hD : IsHomogeneousDiff 𝒜 shift D) {g : ι} {x : A}
    (hx : x ∈ 𝒜 g) : (D : Module.End R A) x ∈ 𝒜 (g + shift) :=
  hD hx

/-- Iterating a homogeneous derivation `r` times shifts grading by `r • shift`. -/
theorem IsHomogeneousDiff.iterate_mem {𝒜 : ι → Submodule R A} {shift : ι}
    {D : TauCeti.derivationLieAlgebra R A} (hD : IsHomogeneousDiff 𝒜 shift D) (r : ℕ) {g : ι}
    {x : A} (hx : x ∈ 𝒜 g) : ((D : Module.End R A) ^ r) x ∈ 𝒜 (g + r • shift) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, succ_nsmul, ← add_assoc]
    exact hD ih

end Homogeneous

/-! ### Distributed vanishing ideals and maximal powers -/

section DistributedIdeals

variable (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- A subset `S : Set A` lies in the distributed ideal of order `q` if every `l`-ary product
containing at least `q` entries from `S` vanishes. -/
def IsDistributedIdeal (q : ℕ) (S : Set A) : Prop :=
  ∀ (l : ℕ) (f : Fin l → A) (s : Finset (Fin l)),
    s.card = q → (∀ i ∈ s, f i ∈ S) → multiProd R l f = 0

/-- A `q`-tuple `θ : Fin q → A` vanishes when distributed if every `l`-ary product containing the
entries `θ 0, …, θ (q - 1)` at distinct positions vanishes. -/
def VanishesWhenDistributed {q : ℕ} (θ : Fin q → A) : Prop :=
  ∀ (l : ℕ) (f : Fin l → A) (emb : Fin q ↪ Fin l),
    (∀ j, f (emb j) = θ j) → multiProd R l f = 0

/-- A pair `(x, y)` vanishes when distributed at any two distinct slots of an `l`-ary product. -/
def VanishesPair (x y : A) : Prop :=
  ∀ (l : ℕ) (f : Fin l → A) (i j : Fin l),
    i ≠ j → f i = x → f j = y → multiProd R l f = 0

/-- An element `x : A` has distributed maximal power at most `q` if every `l`-ary product
containing `q` copies of `x` at distinct positions vanishes. -/
def HasDistributedMaxPower (x : A) (q : ℕ) : Prop :=
  ∀ (l : ℕ) (f : Fin l → A) (s : Finset (Fin l)),
    s.card = q → (∀ i ∈ s, f i = x) → multiProd R l f = 0

variable {R}

/-- Characterization of `IsDistributedIdeal`. -/
theorem isDistributedIdeal_iff {q : ℕ} {S : Set A} :
    IsDistributedIdeal R q S ↔
      ∀ (l : ℕ) (f : Fin l → A) (s : Finset (Fin l)),
        s.card = q → (∀ i ∈ s, f i ∈ S) → multiProd R l f = 0 :=
  Iff.rfl

/-- Characterization of `VanishesWhenDistributed`. -/
theorem vanishesWhenDistributed_iff {q : ℕ} {θ : Fin q → A} :
    VanishesWhenDistributed R θ ↔
      ∀ (l : ℕ) (f : Fin l → A) (emb : Fin q ↪ Fin l),
        (∀ j, f (emb j) = θ j) → multiProd R l f = 0 :=
  Iff.rfl

/-- Characterization of `VanishesPair`. -/
theorem vanishesPair_iff {x y : A} :
    VanishesPair R x y ↔
      ∀ (l : ℕ) (f : Fin l → A) (i j : Fin l),
        i ≠ j → f i = x → f j = y → multiProd R l f = 0 :=
  Iff.rfl

/-- Characterization of `HasDistributedMaxPower`. -/
theorem hasDistributedMaxPower_iff {x : A} {q : ℕ} :
    HasDistributedMaxPower R x q ↔
      ∀ (l : ℕ) (f : Fin l → A) (s : Finset (Fin l)),
        s.card = q → (∀ i ∈ s, f i = x) → multiProd R l f = 0 :=
  Iff.rfl

/-- Applying `IsDistributedIdeal` to a product with `q` entries in `S`. -/
theorem IsDistributedIdeal.apply {q : ℕ} {S : Set A} (h : IsDistributedIdeal R q S)
    (l : ℕ) (f : Fin l → A) (s : Finset (Fin l)) (hs : s.card = q) (hfs : ∀ i ∈ s, f i ∈ S) :
    multiProd R l f = 0 :=
  h l f s hs hfs

/-- Applying `VanishesWhenDistributed` along an embedding of `Fin q` into `Fin l`. -/
theorem VanishesWhenDistributed.apply {q : ℕ} {θ : Fin q → A}
    (h : VanishesWhenDistributed R θ) (l : ℕ) (f : Fin l → A) (emb : Fin q ↪ Fin l)
    (hfe : ∀ j, f (emb j) = θ j) :
    multiProd R l f = 0 :=
  h l f emb hfe

/-- Applying `VanishesPair` at two distinct slots. -/
theorem VanishesPair.apply {x y : A} (h : VanishesPair R x y) (l : ℕ) (f : Fin l → A)
    (i j : Fin l) (hij : i ≠ j) (hfi : f i = x) (hfj : f j = y) :
    multiProd R l f = 0 :=
  h l f i j hij hfi hfj

/-- Applying `HasDistributedMaxPower` to a product with `q` copies of `x`. -/
theorem HasDistributedMaxPower.apply {x : A} {q : ℕ} (h : HasDistributedMaxPower R x q)
    (l : ℕ) (f : Fin l → A) (s : Finset (Fin l)) (hs : s.card = q)
    (hfs : ∀ i ∈ s, f i = x) :
    multiProd R l f = 0 :=
  h l f s hs hfs

/-- Distributed ideal membership is monotone in the threshold `q` and antitone in the subset `S`. -/
theorem IsDistributedIdeal.mono {q q' : ℕ} {S S' : Set A} (hq : q ≤ q') (hS : S' ⊆ S)
    (h : IsDistributedIdeal R q S) : IsDistributedIdeal R q' S' := by
  intro l f s hs hfs
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (hq.trans hs.symm.le)
  exact h l f t htc fun i hi ↦ hS (hfs i (hts hi))

/-- Any `q`-tuple of elements in a distributed ideal of order `q` vanishes when distributed. -/
theorem IsDistributedIdeal.vanishesWhenDistributed {q : ℕ} {S : Set A}
    (h : IsDistributedIdeal R q S) {θ : Fin q → A} (hθ : ∀ j, θ j ∈ S) :
    VanishesWhenDistributed R θ := by
  intro l f emb hfe
  refine h l f (Finset.univ.map emb) (by simp) fun i hi ↦ ?_
  rw [Finset.mem_map] at hi
  obtain ⟨j, -, rfl⟩ := hi
  rw [hfe j]
  exact hθ j

/-- Any two elements of a distributed ideal of order `2` form a vanishing pair. -/
theorem IsDistributedIdeal.vanishesPair {S : Set A} (h : IsDistributedIdeal R 2 S)
    {x y : A} (hx : x ∈ S) (hy : y ∈ S) : VanishesPair R x y := by
  intro l f i j hij hfi hfj
  have hcard : ({i, j} : Finset (Fin l)).card = 2 := Finset.card_pair hij
  refine h l f {i, j} hcard fun k hk ↦ ?_
  rcases Finset.mem_insert.mp hk with rfl | hk'
  · rw [hfi]; exact hx
  · rw [Finset.mem_singleton] at hk'
    subst hk'
    rw [hfj]; exact hy

/-- Every member of a distributed ideal of order `q` has distributed maximal power at most `q`. -/
theorem IsDistributedIdeal.hasDistributedMaxPower {q : ℕ} {S : Set A}
    (h : IsDistributedIdeal R q S) {x : A} (hx : x ∈ S) : HasDistributedMaxPower R x q := by
  intro l f s hs hfs
  exact h l f s hs fun i hi ↦ (hfs i hi).symm ▸ hx

/-- Distributed maximal power `q` implies `x ^ q = 0`. -/
theorem HasDistributedMaxPower.pow_eq_zero {x : A} {q : ℕ}
    (h : HasDistributedMaxPower R x q) : x ^ q = 0 := by
  rw [← multiProd_const R q x]
  exact h q (fun _ ↦ x) Finset.univ (by simp) fun _ _ ↦ rfl

/-- Distributed maximal power is monotone in the exponent `q`. -/
theorem HasDistributedMaxPower.mono {x : A} {q q' : ℕ} (hq : q ≤ q')
    (h : HasDistributedMaxPower R x q) : HasDistributedMaxPower R x q' := by
  intro l f s hs hfs
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (hq.trans hs.symm.le)
  exact h l f t htc fun i hi ↦ hfs i (hts hi)

/-- An `l`-ary product containing at least `q` copies of an element of maximal power `q`
vanishes. -/
theorem HasDistributedMaxPower.of_ge_card {x : A} {q : ℕ}
    (h : HasDistributedMaxPower R x q) {l : ℕ} {f : Fin l → A} {s : Finset (Fin l)}
    (hq : q ≤ s.card) (hfs : ∀ i ∈ s, f i = x) : multiProd R l f = 0 :=
  h.mono hq l f s rfl hfs

/-- Symmetry of the distributed pair-vanishing relation `VanishesPair`. -/
theorem VanishesPair.symm {x y : A} (h : VanishesPair R x y) : VanishesPair R y x := by
  intro l f i j hij hfi hfj
  exact h l f j i hij.symm hfj hfi

/-- Equivalence between `VanishesPair R x y` and `VanishesWhenDistributed R ![x, y]`. -/
theorem VanishesPair.iff_vanishesWhenDistributed (x y : A) :
    VanishesPair R x y ↔ VanishesWhenDistributed R ![x, y] := by
  constructor
  · intro h l f emb hfe
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    exact h l f (emb 0) (emb 1) (emb.injective.ne h01) (hfe 0) (hfe 1)
  · intro h l f i j hij hfi hfj
    let emb : Fin 2 ↪ Fin l :=
      ⟨![i, j], fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab hij
        · exact absurd hab.symm hij
        · rfl⟩
    refine h l f emb fun k ↦ ?_
    fin_cases k
    · exact hfi
    · exact hfj

/-- In a commutative `R`-algebra `B`, `HasDistributedMaxPower R x q` is equivalent to
`x ^ q = 0`. -/
theorem hasDistributedMaxPower_iff_pow_eq_zero_comm {B : Type*} [CommRing B] [Algebra R B]
    (x : B) (q : ℕ) : HasDistributedMaxPower R x q ↔ x ^ q = 0 := by
  constructor
  · exact HasDistributedMaxPower.pow_eq_zero
  · intro hxq l f s hs hfs
    rw [multiProd_apply, Fin.prod_ofFn]
    rw [← Finset.prod_mul_prod_compl s f]
    have hprod_s : ∏ i ∈ s, f i = x ^ q := by
      calc
        ∏ i ∈ s, f i = ∏ _i ∈ s, x := Finset.prod_congr rfl hfs
        _ = x ^ s.card := Finset.prod_const x
        _ = x ^ q := by rw [hs]
    rw [hprod_s, hxq, zero_mul]

end DistributedIdeals

/-! ### Closed completions -/

section ClosedCompletion

variable (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- A subset of slots `S : Finset (Fin l)` in a multiple product `multiProd R l f` has a closed
completion with respect to `D : TauCeti.derivationLieAlgebra R A` if the sum of the action of `D`
over the complement `Sᶜ` vanishes. -/
def IsClosedCompletion (D : TauCeti.derivationLieAlgebra R A) {l : ℕ} (f : Fin l → A)
    (S : Finset (Fin l)) : Prop :=
  ∑ j ∈ Sᶜ, multiProd R l (Function.update f j ((D : Module.End R A) (f j))) = 0

variable {R}

/-- Characterization of `IsClosedCompletion`. -/
theorem isClosedCompletion_iff {D : TauCeti.derivationLieAlgebra R A} {l : ℕ} {f : Fin l → A}
    {S : Finset (Fin l)} :
    IsClosedCompletion R D f S ↔
      ∑ j ∈ Sᶜ, multiProd R l (Function.update f j ((D : Module.End R A) (f j))) = 0 :=
  Iff.rfl

/-- On a closed completion for `S`, applying `D` to `multiProd R l f` restricts the Leibniz sum to
slots in `S`. -/
theorem apply_multiProd_of_isClosedCompletion {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {S : Finset (Fin l)} (h : IsClosedCompletion R D f S) :
    (D : Module.End R A) (multiProd R l f) =
      ∑ i ∈ S, multiProd R l (Function.update f i ((D : Module.End R A) (f i))) := by
  rw [deriv_map_multiProd D, ← Finset.sum_add_sum_compl S, isClosedCompletion_iff.mp h, add_zero]

/-- If `D` vanishes on every completion slot `j ∈ Sᶜ`, then `S` has a closed completion. -/
theorem isClosedCompletion_of_forall_compl_eq_zero {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {S : Finset (Fin l)} (h : ∀ j ∈ Sᶜ, (D : Module.End R A) (f j) = 0) :
    IsClosedCompletion R D f S := by
  rw [isClosedCompletion_iff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [h j hj, multiProd_update_zero]

/-- Updating a slot inside `S` preserves closedness when `D` vanishes on `Sᶜ`. -/
theorem isClosedCompletion_update_of_forall_compl_eq_zero {D : TauCeti.derivationLieAlgebra R A}
    {l : ℕ} {f : Fin l → A} {S : Finset (Fin l)}
    (h : ∀ j ∈ Sᶜ, (D : Module.End R A) (f j) = 0) {i : Fin l} (hi : i ∈ S) (x : A) :
    IsClosedCompletion R D (Function.update f i x) S := by
  refine isClosedCompletion_of_forall_compl_eq_zero fun j hj ↦ ?_
  have hji : j ≠ i := fun hEq ↦ (Finset.mem_compl.mp hj) (hEq ▸ hi)
  rw [Function.update_of_ne hji]
  exact h j hj

/-- Any modification of `f` supported inside `S` preserves closedness when `D` vanishes on `Sᶜ`. -/
theorem isClosedCompletion_update_of_eq_on_compl {D : TauCeti.derivationLieAlgebra R A}
    {l : ℕ} {f g : Fin l → A} {S : Finset (Fin l)}
    (hf : ∀ j ∈ Sᶜ, (D : Module.End R A) (f j) = 0) (hfg : ∀ j ∈ Sᶜ, g j = f j) :
    IsClosedCompletion R D g S := by
  refine isClosedCompletion_of_forall_compl_eq_zero fun j hj ↦ ?_
  rw [hfg j hj]
  exact hf j hj

end ClosedCompletion

/-! ### Maximal differential orders and iterated differential words -/

section DiffWords

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Maximal differential order: every iterate `D^s x` of order `s ≥ p` vanishes. -/
def HasMaxDiffOrder (D : TauCeti.derivationLieAlgebra R A) (x : A) (p : ℕ) : Prop :=
  ∀ s ≥ p, ((D : Module.End R A) ^ s) x = 0

/-- Equivalence between `HasMaxDiffOrder D x p` and vanishing of the `p`-th iterate. -/
@[simp]
theorem hasMaxDiffOrder_iff (D : TauCeti.derivationLieAlgebra R A) (x : A) (p : ℕ) :
    HasMaxDiffOrder D x p ↔ ((D : Module.End R A) ^ p) x = 0 := by
  constructor
  · intro h
    exact h p le_rfl
  · intro hp s hs
    exact Module.End.pow_map_zero_of_le hs hp

/-- A word of iterated directional differentials `[(a₁, r₁), …, (aₙ, rₙ)]` representing
`d_{a₁}^{r₁} ⋯ d_{aₙ}^{rₙ}`. -/
abbrev DiffWord : Type := List (DiffDir × ℕ)

/-- Evaluation of a differential word `J` as an `R`-linear endomorphism of `A`, applying the
rightmost pair first. -/
def evalDiffWord (d : DiffDir → TauCeti.derivationLieAlgebra R A) : DiffWord → A →ₗ[R] A
  | [] => LinearMap.id
  | (a, r) :: J' => ((d a : Module.End R A) ^ r).comp (evalDiffWord d J')

/-- Evaluating the empty differential word yields the identity map. -/
@[simp]
theorem evalDiffWord_nil (d : DiffDir → TauCeti.derivationLieAlgebra R A) :
    evalDiffWord d [] = LinearMap.id :=
  (rfl)

/-- Evaluating a cons differential word composes `(d a)^r` with the tail evaluation. -/
@[simp]
theorem evalDiffWord_cons (d : DiffDir → TauCeti.derivationLieAlgebra R A) (a : DiffDir) (r : ℕ)
    (J : DiffWord) :
    evalDiffWord d ((a, r) :: J) = ((d a : Module.End R A) ^ r).comp (evalDiffWord d J) :=
  (rfl)

/-- Composition compatibility of `evalDiffWord` under list concatenation. -/
theorem evalDiffWord_append (d : DiffDir → TauCeti.derivationLieAlgebra R A) (J₁ J₂ : DiffWord) :
    evalDiffWord d (J₁ ++ J₂) = (evalDiffWord d J₁).comp (evalDiffWord d J₂) := by
  induction J₁ with
  | nil => simp
  | cons ar J ih =>
    rcases ar with ⟨a, r⟩
    simp [ih, LinearMap.comp_assoc]

/-- Evaluation of a singleton differential word `[(a, r)]`. -/
theorem evalDiffWord_singleton (d : DiffDir → TauCeti.derivationLieAlgebra R A) (a : DiffDir)
    (r : ℕ) :
    evalDiffWord d [(a, r)] = (d a : Module.End R A) ^ r := by
  simp

/-- Admissibility of a differential word `J` on `x : A` with respect to an order bound function
`maxOrd : DiffDir → A → WithTop ℕ` (where `⊤` denotes no finite maximal differential order):
every step `(a, r)` satisfies `(r : WithTop ℕ) < maxOrd a (evalDiffWord d J' x)` where `J'` is
the inner word applied to `x`. -/
def IsAdmissibleWord (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    (maxOrd : DiffDir → A → WithTop ℕ) : DiffWord → A → Prop
  | [], _ => True
  | (a, r) :: J', x =>
    IsAdmissibleWord d maxOrd J' x ∧ (r : WithTop ℕ) < maxOrd a (evalDiffWord d J' x)

/-- The empty differential word is always admissible. -/
@[simp]
theorem isAdmissibleWord_nil (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    (maxOrd : DiffDir → A → WithTop ℕ) (x : A) : IsAdmissibleWord d maxOrd [] x :=
  trivial

/-- Cons characterization of `IsAdmissibleWord`. -/
@[simp]
theorem isAdmissibleWord_cons (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    (maxOrd : DiffDir → A → WithTop ℕ) (a : DiffDir) (r : ℕ) (J' : DiffWord) (x : A) :
    IsAdmissibleWord d maxOrd ((a, r) :: J') x ↔
      IsAdmissibleWord d maxOrd J' x ∧ (r : WithTop ℕ) < maxOrd a (evalDiffWord d J' x) :=
  Iff.rfl

/-- Multi-grading coherence of `evalDiffWord` for homogeneous directional differentials. -/
theorem evalDiffWord_mem_grade {ι : Type*} [AddCommGroup ι] (𝒜 : ι → Submodule R A)
    {d : DiffDir → TauCeti.derivationLieAlgebra R A} {shift : DiffDir → ι}
    (hd : ∀ a, IsHomogeneousDiff 𝒜 (shift a) (d a)) (J : DiffWord) {g : ι} {x : A}
    (hx : x ∈ 𝒜 g) :
    evalDiffWord d J x ∈ 𝒜 (g + (J.map fun ar ↦ ar.2 • shift ar.1).sum) := by
  induction J with
  | nil => simpa using hx
  | cons ar J' ih =>
    rcases ar with ⟨a, r⟩
    simp only [evalDiffWord_cons, LinearMap.comp_apply, List.map_cons, List.sum_cons]
    have hmem := (hd a).iterate_mem r ih
    rwa [add_comm (r • shift a), ← add_assoc]

end DiffWords

end DiffDir

end PaperLib
