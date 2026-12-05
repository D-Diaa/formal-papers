module

public import TauCeti.CategoryTheory.Graded.Multilinear.Suspension
public import TauCeti.CategoryTheory.Graded.WordPathCochain

/-!
# Path Cochains, Gerstenhaber Brackets, and Maurer–Cartan Elements on Graded Linear Quivers

Given graded linear quivers `C` and `D` over a commutative ring `R` and an object map `φ : C → D`,
a path cochain `TauCeti.GradedLinearQuiver.WordPathCochain φ` is a linear Taylor map from the
reduced tensor coalgebra `ReducedTensorWords R (TotalHom R C)` to `TotalHom R D` sending composable
words from `X` to `Y` into `φ X ⟶ φ Y` and vanishing on non-composable words.

This module develops the structure-free algebraic and homological calculus of path cochains under
standard Lean axioms:

1. **Universal component assembly and unrestricted product equivalence**: for positive arity `n`,
   `pathEndpoints` is injective on `Fin (n + 1) → C` with image `IsComposableTuple` and explicit
   left inverse `pathOfEndpoints`. Every `WordPathCochain.PathFamily R φ` assembles into
   `WordPathCochain.ofComponents`, upgrading `WordPathCochain.component` to the `R`-linear
   equivalence `WordPathCochain.componentLinearEquiv`, and `WordPathCochain.letter` is a left unit
   for the brace (`WordPathCochain.brace_letter_left`).
2. **Homogeneous path cochains and path-operation equivalences**: for shift `c : ℤ` and degree
   `p : ℤ`, `WordPathCochain.homogeneousSubmodule φ c p` is characterized arity-wise by unshifted
   degree `p + (1 - n) * c` (`WordPathCochain.mem_homogeneousSubmodule_iff_component`), yielding
   `WordPathCochain.homogeneousPathOperationEquiv` and
   `WordPathCochain.suspendedPathOperationEquiv`.
3. **Gerstenhaber graded Lie structure and Maurer–Cartan equation**: for `φ = id`,
   `WordPathCochain.gerstenhaberBracket` satisfies homogeneity closure, graded antisymmetry, right
   pre-Lie, graded Leibniz/Jacobi, and odd self-bracket laws. `WordPathCochain.IsMaurerCartan`
   characterizes square-zero odd bar coderivations and implies `[F, [F, G]] = 0` over any
   commutative ring `R`
   (`WordPathCochain.IsMaurerCartan.gerstenhaberBracket_gerstenhaberBracket_eq_zero`).
4. **Non-vacuity and sharpness witnesses**: over any nontrivial commutative ring `R`, `boolQuiver`
   equips `Bool` with a free `ℤ`-graded linear quiver admitting a Taylor map failing
   `IsWordPathCompatible`, a nonzero Maurer–Cartan cochain, and a homogeneous non-Maurer–Cartan
   cochain.

## Main definitions

* `PaperLib.CategoryTheory.GradedLinearQuiver.pathEndpoints`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.IsComposableTuple`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.pathOfEndpoints`: injective endpoint-pair encoding,
  composability predicate, and explicit reconstruction on object paths.
* `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.PathFamily`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.ofComponents`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.componentLinearEquiv`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.letter`: unrestricted path-component
  assembly, `R`-linear product equivalence, and canonical left-unital letter path cochain.
* `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.homogeneousSubmodule`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.homogeneousPathOperationEquiv`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.suspendedPathOperationEquiv`:
  shifted homogeneous path cochains and degreewise/suspended operation equivalences.
* `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.gerstenhaberBracket`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.IsMaurerCartan`: Gerstenhaber
  bracket and Maurer–Cartan predicate on endomorphism path cochains.
* `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.boolQuiver`: concrete two-object
  `ℤ`-graded linear quiver on `Bool`.

## Main results

* `PaperLib.CategoryTheory.GradedLinearQuiver.pathEndpoints_injective`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.range_pathEndpoints`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.ofComponents_eq_iff`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.component_ofComponents`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.ofComponents_component`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.brace_letter_left`: endpoint
  injectivity, path-component equivalence, and left unitality of `letter`.
* `WordPathCochain.mem_homogeneousSubmodule_iff_component`,
  `WordPathCochain.letter_mem_homogeneousSubmodule` (in
  `PaperLib.CategoryTheory.GradedLinearQuiver`): arity-wise homogeneity characterization and
  degree-zero homogeneity of `letter`.
* `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.gerstenhaberBracket_swap`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.brace_brace_sub_smul_brace_brace`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.leibniz_gerstenhaberBracket`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.WordPathCochain.gerstenhaberBracket_self_odd`,
  `WordPathCochain.gradedCoderiv_comp_self_eq_zero_iff_isMaurerCartan`,
  `WordPathCochain.IsMaurerCartan.gerstenhaberBracket_gerstenhaberBracket_eq_zero` (in
  `PaperLib.CategoryTheory.GradedLinearQuiver`): Gerstenhaber graded Lie laws, Maurer–Cartan
  equation, and characteristic-free adjoint differential law.
* `WordPathCochain.exists_not_isWordPathCompatible_nontrivial`,
  `WordPathCochain.exists_nonzero_isMaurerCartan_nontrivial`,
  `WordPathCochain.exists_not_isMaurerCartan_nontrivial` (in
  `PaperLib.CategoryTheory.GradedLinearQuiver`): nontrivial sharpness witnesses on `Bool`.

## References

* M. Gerstenhaber, *The cohomology structure of an associative ring*, Ann. of Math. (2) 78
  (1963), 267–288, doi:10.2307/1970343.
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology, Homotopy and Applications
  3 (2001), no. 1, 1–35, doi:10.4310/hha.2001.v3.n1.a1.
-/

public section

open scoped BigOperators DirectSum
open TauCeti TauCeti.GradedLinearQuiver
open ReducedTensorWords
open TauCeti.GradedLinearQuiver.WordPathCochain

namespace PaperLib.CategoryTheory.GradedLinearQuiver

universe u u' v v' w

/-! ### Endpoint-pair encoding of composable object paths -/

section PathEndpoints
variable {C : Type u}

/-- The tuple of reversed adjacent object pairs `(X (n - 1 - i), X (n - i))` traced by an object
path `X : Fin (n + 1) → C` in Keller's composable input order `(aₙ, …, a₁)`. -/
@[expose]
def pathEndpoints {n : ℕ} (X : Fin (n + 1) → C) : Fin n → C × C :=
  fun i ↦ (X i.rev.castSucc, X i.rev.succ)

/-- Definitional formula for `pathEndpoints`. -/
theorem pathEndpoints_def {n : ℕ} (X : Fin (n + 1) → C) :
    pathEndpoints X = fun i ↦ (X i.rev.castSucc, X i.rev.succ) := by rfl

@[simp, grind =]
theorem pathEndpoints_apply {n : ℕ} (X : Fin (n + 1) → C) (i : Fin n) :
    pathEndpoints X i = (X i.rev.castSucc, X i.rev.succ) := by rfl

/-- A tuple of source-target pairs `p : Fin n → C × C` is composable in Keller's input order when
the target `(p j).2` of each step `j = i + 1` matches the source `(p i).1` of the preceding
step. -/
@[expose]
def IsComposableTuple {n : ℕ} (p : Fin n → C × C) : Prop :=
  ∀ (i j : Fin n), (j : ℕ) = i + 1 → (p j).2 = (p i).1

/-- Definitional characterization of `IsComposableTuple`. -/
theorem isComposableTuple_def {n : ℕ} (p : Fin n → C × C) :
    IsComposableTuple p ↔ ∀ (i j : Fin n), (j : ℕ) = i + 1 → (p j).2 = (p i).1 := Iff.rfl

@[grind =]
theorem isComposableTuple_iff {n : ℕ} {p : Fin n → C × C} :
    IsComposableTuple p ↔ ∀ (i j : Fin n), (j : ℕ) = i + 1 → (p j).2 = (p i).1 := Iff.rfl

/-- The endpoint pairs of any object path `X : Fin (n + 1) → C` form a composable tuple. -/
theorem isComposableTuple_pathEndpoints {n : ℕ} (X : Fin (n + 1) → C) :
    IsComposableTuple (pathEndpoints X) := by
  intro i j hij
  simp only [pathEndpoints_apply]
  refine congrArg X (Fin.ext ?_)
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_rev]
  omega

/-- Explicit reconstruction of an object path `Fin (n + 1) → C` from a positive-length tuple of
endpoint pairs `p : Fin n → C × C`, reading the first `n` objects from the reversed sources and the
final object from the target of step `0`. -/
@[expose]
def pathOfEndpoints {n : ℕ} (hn : 0 < n) (p : Fin n → C × C) : Fin (n + 1) → C :=
  Fin.snoc (fun k : Fin n ↦ (p k.rev).1) (p ⟨0, hn⟩).2

/-- Definitional formula for `pathOfEndpoints`. -/
theorem pathOfEndpoints_def {n : ℕ} (hn : 0 < n) (p : Fin n → C × C) :
    pathOfEndpoints hn p = Fin.snoc (fun k : Fin n ↦ (p k.rev).1) (p ⟨0, hn⟩).2 := by rfl

@[simp, grind =]
theorem pathOfEndpoints_castSucc {n : ℕ} (hn : 0 < n) (p : Fin n → C × C) (k : Fin n) :
    pathOfEndpoints hn p k.castSucc = (p k.rev).1 := by
  rw [pathOfEndpoints_def, Fin.snoc_castSucc]

@[simp, grind =]
theorem pathOfEndpoints_last {n : ℕ} (hn : 0 < n) (p : Fin n → C × C) :
    pathOfEndpoints hn p (Fin.last n) = (p ⟨0, hn⟩).2 := by
  rw [pathOfEndpoints_def, Fin.snoc_last]

/-- Reconstructing an object path from its positive-length endpoint pairs recovers the original
path. -/
@[simp]
theorem pathOfEndpoints_pathEndpoints {n : ℕ} (hn : 0 < n) (X : Fin (n + 1) → C) :
    pathOfEndpoints hn (pathEndpoints X) = X := by
  ext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · rw [pathOfEndpoints_last, pathEndpoints_apply]
    refine congrArg X (Fin.ext ?_)
    simp only [Fin.val_succ, Fin.val_rev, Fin.val_last]
    omega
  · rw [pathOfEndpoints_castSucc, pathEndpoints_apply, Fin.rev_rev]

/-- On a composable positive-length tuple of pairs, `pathEndpoints` is right-inverse to
`pathOfEndpoints`. -/
theorem pathEndpoints_pathOfEndpoints {n : ℕ} (hn : 0 < n) {p : Fin n → C × C}
    (hp : IsComposableTuple p) :
    pathEndpoints (pathOfEndpoints hn p) = p := by
  ext i : 1
  rw [pathEndpoints_apply]
  refine Prod.ext (by dsimp only; rw [pathOfEndpoints_castSucc, Fin.rev_rev]) ?_
  dsimp only
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · obtain rfl : i = ⟨0, hn⟩ := Fin.ext hi0
    have hlast : (⟨0, hn⟩ : Fin n).rev.succ = Fin.last n := by
      ext; simp only [Fin.val_succ, Fin.val_rev, Fin.val_last]; omega
    rw [hlast, pathOfEndpoints_last]
  · let i' : Fin n := ⟨i.1 - 1, by omega⟩
    have hsucc : i.rev.succ = i'.rev.castSucc := by
      ext; simp only [i', Fin.val_succ, Fin.val_castSucc, Fin.val_rev]; omega
    rw [hsucc, pathOfEndpoints_castSucc, Fin.rev_rev]
    exact (hp i' i (by simp only [i']; omega)).symm

/-- For positive arity `0 < n`, the endpoint-pair map
`X ↦ (fun i : Fin n ↦ (X i.rev.castSucc, X i.rev.succ))` is injective on `Fin (n + 1) → C`. -/
theorem pathEndpoints_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (pathEndpoints (C := C) (n := n)) :=
  Function.LeftInverse.injective (pathOfEndpoints_pathEndpoints hn)

/-- Characterization of the image of `pathEndpoints` in positive arity: a tuple of object pairs
comes from an object path `Fin (n + 1) → C` if and only if adjacent pairs match. -/
theorem mem_range_pathEndpoints_iff {n : ℕ} (hn : 0 < n) {p : Fin n → C × C} :
    p ∈ Set.range (pathEndpoints (C := C) (n := n)) ↔ IsComposableTuple p :=
  ⟨by rintro ⟨X, rfl⟩; exact isComposableTuple_pathEndpoints X,
   fun hp ↦ ⟨pathOfEndpoints hn p, pathEndpoints_pathOfEndpoints hn hp⟩⟩

/-- For positive arity `0 < n`, the range of `pathEndpoints` is the set of composable endpoint-pair
tuples. -/
theorem range_pathEndpoints {n : ℕ} (hn : 0 < n) :
    Set.range (pathEndpoints (C := C) (n := n)) = {p | IsComposableTuple p} :=
  Set.ext fun _ ↦ mem_range_pathEndpoints_iff hn
end PathEndpoints

namespace WordPathCochain

section ComponentEquiv
variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]
  {D : Type u'} [GradedLinearQuiver.{u', v', w} R D]

/-! ### Universal component assembly and unrestricted product equivalence -/
variable (R) in
/-- An unrestricted family of multilinear operations along an object map `φ : C → D`, assigning to
every positive arity `n` and object path `X : Fin (n + 1) → C` an `R`-multilinear map from the
composable Hom modules `(X (n - 1 - i) ⟶ X (n - i))` to `φ (X 0) ⟶ φ (X n)`. -/
abbrev PathFamily (φ : C → D) :=
  ∀ (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C),
    MultilinearMap (RingHom.id R)
      (fun i : Fin n.1 ↦ homModule (R := R) (X i.rev.castSucc) (X i.rev.succ))
      (homModule (R := R) (φ (X 0)) (φ (X (Fin.last n.1))))

private noncomputable def multilinearOfPathFamily {φ : C → D} (P : PathFamily R φ)
    (n : {n : ℕ // 0 < n}) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n.1 ↦ TotalHom R C) (TotalHom R D) := by
  classical
  exact MultilinearMap.fromDirectSumEquiv fun p : Fin n.1 → C × C ↦
    if IsComposableTuple p then
      let X := pathOfEndpoints n.2 p
      (homInclusion (R := R) (φ (X 0)) (φ (X (Fin.last n.1)))).compMultilinearMap
        ((P n X).compLinearMap fun i ↦
          homProjection (R := R) (X i.rev.castSucc) (X i.rev.succ) ∘ₗ
            homInclusion (R := R) (p i).1 (p i).2)
    else 0

private theorem multilinearOfPathFamily_path {φ : C → D} (P : PathFamily R φ)
    (n : {n : ℕ // 0 < n}) (Y : Fin (n.1 + 1) → C)
    (y : ∀ i : Fin n.1, homModule (R := R) (Y i.rev.castSucc) (Y i.rev.succ)) :
    multilinearOfPathFamily P n (fun i ↦ homInclusion (Y i.rev.castSucc) (Y i.rev.succ) (y i)) =
      homInclusion (φ (Y 0)) (φ (Y (Fin.last n.1))) (P n Y y) := by
  classical
  simp only [multilinearOfPathFamily, homInclusion_eq_lof (C := C)]
  refine (MultilinearMap.fromDirectSumEquiv_lof (κ := fun _ : Fin n.1 ↦ C × C)
    (M := fun _ q ↦ homModule (R := R) q.1 q.2) _ (pathEndpoints Y) y).trans ?_
  rw [ite_eq_left (isComposableTuple_pathEndpoints Y)]
  simp only [← homInclusion_eq_lof (C := C)]
  let evalAt (X : Fin (n.1 + 1) → C) : TotalHom R D :=
    homInclusion (φ (X 0)) (φ (X (Fin.last n.1)))
      (P n X fun i ↦ homProjection (X i.rev.castSucc) (X i.rev.succ)
        (homInclusion (Y i.rev.castSucc) (Y i.rev.succ) (y i)))
  change evalAt (pathOfEndpoints n.2 (pathEndpoints Y)) = _
  rw [pathOfEndpoints_pathEndpoints]
  simp [evalAt]

private theorem multilinearOfPathFamily_of_not_composable {φ : C → D} (P : PathFamily R φ)
    (n : {n : ℕ // 0 < n}) (s t : Fin n.1 → C) (x : ∀ i : Fin n.1, homModule (R := R) (s i) (t i))
    (h : ¬ IsComposableTuple fun i ↦ (s i, t i)) :
    multilinearOfPathFamily P n (fun i ↦ homInclusion (s i) (t i) (x i)) = 0 := by
  classical
  simp only [multilinearOfPathFamily, homInclusion_eq_lof (C := C)]
  rw [MultilinearMap.fromDirectSumEquiv_lof (κ := fun _ ↦ C × C)
    (M := fun _ q ↦ homModule (R := R) q.1 q.2) _ (fun i ↦ (s i, t i)) x, ite_eq_right h]
  rfl

private theorem isPathCompatible_multilinearOfPathFamily {φ : C → D} (P : PathFamily R φ)
    (n : {n : ℕ // 0 < n}) : IsPathCompatible φ (multilinearOfPathFamily P n) where
  mem_range_homInclusion Y y := by
    rw [multilinearOfPathFamily_path]; exact LinearMap.mem_range_self _ _
  eq_zero_of_ne s t x i j hij hne :=
    multilinearOfPathFamily_of_not_composable P n s t x fun hc ↦ hne (hc i j hij)

/-- Assemble any unrestricted `PathFamily R φ` of multilinear path operations into a
`WordPathCochain φ` by lifting each arity via `PiTensorProduct.lift` and `DirectSum.toModule`,
extending by zero on non-composable tuples. -/
noncomputable def ofComponents {φ : C → D} (P : PathFamily R φ) : WordPathCochain (R := R) φ :=
  ⟨DirectSum.toModule R {n : ℕ // 0 < n} (TotalHom R D) fun n ↦
      PiTensorProduct.lift (multilinearOfPathFamily P n), by
    rw [mem_wordPathCochains, isWordPathCompatible_iff]
    intro n hn
    have hcomp :
        ((DirectSum.toModule R {k : ℕ // 0 < k} (TotalHom R D)
            (fun k ↦ PiTensorProduct.lift (multilinearOfPathFamily P k)) ∘ₗ
          of R (TotalHom R C) ⟨n, hn⟩).compMultilinearMap
            (PiTensorProduct.tprod R)) = multilinearOfPathFamily P ⟨n, hn⟩ := by
      refine MultilinearMap.ext fun x ↦ ?_
      rw [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, toModule_of,
        PiTensorProduct.lift.tprod]
    rw [hcomp]
    exact isPathCompatible_multilinearOfPathFamily P ⟨n, hn⟩⟩

private theorem coe_ofComponents {φ : C → D} (P : PathFamily R φ) :
    (ofComponents P).val = DirectSum.toModule R {n : ℕ // 0 < n} (TotalHom R D) fun n ↦
      PiTensorProduct.lift (multilinearOfPathFamily P n) := rfl

/-- Extracting the path component of an assembled path cochain recovers the prescribed multilinear
operation at every positive arity and object path. -/
@[simp, grind =]
theorem component_ofComponents {φ : C → D} (P : PathFamily R φ) {n : ℕ} (hn : 0 < n)
    (X : Fin (n + 1) → C) : (ofComponents P).component hn X = P ⟨n, hn⟩ X := by
  ext y
  rw [component_apply, coe_ofComponents, toModule_of, PiTensorProduct.lift.tprod,
    multilinearOfPathFamily_path, homProjection_homInclusion]

/-- Assembling the path components of a path cochain recovers the original path cochain. -/
@[simp]
theorem ofComponents_component {φ : C → D} (F : WordPathCochain (R := R) φ) :
    ofComponents (fun n X ↦ F.component n.2 X) = F :=
  WordPathCochain.ext fun _ hn X ↦ component_ofComponents (fun m Y ↦ F.component m.2 Y) hn X

/-- Componentwise characterization of `WordPathCochain.ofComponents`: an assembled path cochain
equals `F` if and only if each prescribed component `P n X` equals `F.component n.2 X`. -/
theorem ofComponents_eq_iff {φ : C → D} (P : PathFamily R φ) (F : WordPathCochain (R := R) φ) :
    ofComponents P = F ↔ ∀ (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C),
      P n X = F.component n.2 X := by
  constructor
  · rintro rfl n X
    exact (component_ofComponents P n.2 X).symm
  · intro h
    refine WordPathCochain.ext fun n hn X ↦ ?_
    rw [component_ofComponents]
    exact h ⟨n, hn⟩ X

/-- Canonical `R`-linear equivalence identifying path cochains `WordPathCochain φ` with
unrestricted product families `PathFamily R φ` of multilinear operations on composable paths of
positive length. -/
noncomputable def componentLinearEquiv (φ : C → D) :
    WordPathCochain (R := R) φ ≃ₗ[R] PathFamily R φ where
  toFun F n X := F.component n.2 X
  invFun := ofComponents
  left_inv := ofComponents_component
  right_inv P := funext fun n ↦ funext fun X ↦ component_ofComponents P n.2 X
  map_add' F G := funext fun n ↦ funext fun X ↦ component_add F G n.2 X
  map_smul' r F := funext fun n ↦ funext fun X ↦ component_smul r F n.2 X

/-- Definitional forward formula for `componentLinearEquiv`. -/
theorem componentLinearEquiv_def (φ : C → D) (F : WordPathCochain (R := R) φ) :
    componentLinearEquiv (R := R) φ F = fun n X ↦ F.component n.2 X := by rfl

@[simp, grind =]
theorem componentLinearEquiv_apply (φ : C → D) (F : WordPathCochain (R := R) φ)
    (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C) :
    componentLinearEquiv (R := R) φ F n X = F.component n.2 X := by rfl

@[simp, grind =]
theorem componentLinearEquiv_symm_apply (φ : C → D) (P : PathFamily R φ) :
    (componentLinearEquiv (R := R) φ).symm P = ofComponents P := by rfl

@[simp]
theorem ofComponents_zero {φ : C → D} : ofComponents (0 : PathFamily R φ) = 0 :=
  map_zero (componentLinearEquiv (R := R) φ).symm

@[simp]
theorem ofComponents_add {φ : C → D} (P Q : PathFamily R φ) :
    ofComponents (P + Q) = ofComponents P + ofComponents Q :=
  map_add (componentLinearEquiv (R := R) φ).symm P Q

@[simp]
theorem ofComponents_smul {φ : C → D} (r : R) (P : PathFamily R φ) :
    ofComponents (r • P) = r • ofComponents P :=
  map_smul (componentLinearEquiv (R := R) φ).symm r P
end ComponentEquiv

/-! ### The canonical letter path cochain -/

section Letter
variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]

/-- The canonical length-one projection `ReducedTensorWords.letter` viewed as a path cochain along
the identity object map `id : C → C`. -/
@[expose]
noncomputable def letter : WordPathCochain (R := R) (id : C → C) :=
  ⟨ReducedTensorWords.letter R (TotalHom R C), mem_wordPathCochains.mpr isWordPathCompatible_letter⟩

/-- Definitional construction of `WordPathCochain.letter`. -/
theorem letter_def :
    (letter : WordPathCochain (R := R) (id : C → C)) =
      ⟨ReducedTensorWords.letter R (TotalHom R C),
        mem_wordPathCochains.mpr isWordPathCompatible_letter⟩ := by rfl

@[simp, grind =]
theorem coe_letter :
    (letter (R := R) (C := C)).val = ReducedTensorWords.letter R (TotalHom R C) := by rfl

/-- In arity `1`, the component of `WordPathCochain.letter` on `X : Fin 2 → C` evaluates to the
unique input morphism at slot `0 : Fin 1`. -/
@[grind =]
theorem component_letter_one (X : Fin 2 → C)
    (x : ∀ i : Fin 1, homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)) :
    (letter (R := R) (C := C)).component Nat.one_pos X x = x 0 := by
  rw [component_apply, coe_letter, of_tprod_eq_subword R Nat.one_pos,
    subword_one R _ _ Nat.one_pos, letter_ofLetter]
  exact homProjection_homInclusion (X 0) (X (Fin.last 1)) (x 0)

/-- Away from arity `1`, every path component of `WordPathCochain.letter` vanishes. -/
@[simp, grind =]
theorem component_letter_of_ne_one {n : ℕ} (hn : 0 < n) (hne : n ≠ 1) (X : Fin (n + 1) → C) :
    (letter (R := R) (C := C)).component hn X = 0 := by
  ext x
  have hne' : (⟨n, hn⟩ : {k : ℕ // 0 < k}) ≠ 1 := fun h ↦ hne (congrArg Subtype.val h)
  rw [component_apply, coe_letter, letter_of_of_ne_one R _ hne', map_zero]
  rfl

/-- The letter path cochain is a left unit for the path-cochain brace at every shift `c` and twist
parameter `q`. -/
@[simp, grind =]
theorem brace_letter_left (c q : ℤ) (G : WordPathCochain (R := R) (id : C → C)) :
    brace c q letter G = G := by
  apply Subtype.ext
  rw [coe_brace, coe_letter, ReducedTensorWords.brace_def, letter_comp_gradedCoderiv]
end Letter

/-! ### Homogeneous path cochains and path-operation equivalences -/

section Homogeneous
variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]
  {D : Type u'} [GradedLinearQuiver.{u', v', w} R D]

/-- The `R`-submodule of path cochains along `φ : C → D` whose underlying Taylor map is homogeneous
of degree `p` with respect to the `c`-shifted total gradings on words and morphisms. -/
@[expose]
def homogeneousSubmodule (φ : C → D) (c p : ℤ) : Submodule R (WordPathCochain (R := R) φ) where
  carrier := {F | LinearMap.IsHomogeneous F.val
    (ReducedTensorWords.gradedPiece ((totalGrading R C).shift c))
    ((totalGrading R D).shift c).piece p}
  zero_mem' := LinearMap.isHomogeneous_zero _ _ p
  add_mem' hF hG := hF.add hG
  smul_mem' r _ hF := hF.smul r

/-- Definitional carrier of `homogeneousSubmodule`. -/
theorem homogeneousSubmodule_def (φ : C → D) (c p : ℤ) :
    (homogeneousSubmodule (R := R) φ c p).carrier =
      {F | LinearMap.IsHomogeneous F.val
        (ReducedTensorWords.gradedPiece ((totalGrading R C).shift c))
        ((totalGrading R D).shift c).piece p} := by rfl

/-- Membership in `homogeneousSubmodule φ c p` is shifted degree-`p` homogeneity of the underlying
Taylor map. -/
@[simp, grind =]
theorem mem_homogeneousSubmodule_iff {φ : C → D} {c p : ℤ} {F : WordPathCochain (R := R) φ} :
    F ∈ homogeneousSubmodule φ c p ↔
      LinearMap.IsHomogeneous F.val
        (ReducedTensorWords.gradedPiece ((totalGrading R C).shift c))
        ((totalGrading R D).shift c).piece p := Iff.rfl

/-- Arity-wise characterization of shifted homogeneity for path cochains: `F` has `c`-shifted
degree `p` on reduced tensor words if and only if for every positive arity `n` and object path
`X : Fin (n + 1) → C`, `F.component hn X` is homogeneous of unshifted degree
`p + (1 - (n : ℤ)) * c`. -/
theorem mem_homogeneousSubmodule_iff_component {φ : C → D} {c p : ℤ}
    {F : WordPathCochain (R := R) φ} :
    F ∈ homogeneousSubmodule φ c p ↔
      ∀ (n : ℕ) (hn : 0 < n) (X : Fin (n + 1) → C),
        F.component hn X ∈
          TauCeti.MultilinearMap.homogeneousSubmodule (R := R) (S := R)
            (fun i : Fin n ↦ (grading (R := R) (X i.rev.castSucc) (X i.rev.succ)).piece)
            (grading (R := R) (φ (X 0)) (φ (X (Fin.last n)))).piece
            (p + (1 - (n : ℤ)) * c) := by
  rw [mem_homogeneousSubmodule_iff]
  constructor
  · intro hF n hn X
    rw [TauCeti.MultilinearMap.mem_homogeneousSubmodule, TauCeti.MultilinearMap.isHomogeneous_def]
    intro d x hx
    have hx' : ∀ i : Fin n,
        homInclusion (X i.rev.castSucc) (X i.rev.succ) (x i) ∈
          ((totalGrading R C).shift c).piece (d i - c) := fun i ↦ by
      rw [InternalGrading.shift_piece, sub_add_cancel, homInclusion_mem_totalGrading_piece_iff]
      exact hx i
    have hw := ReducedTensorWords.mem_gradedPiece_of_tprod ((totalGrading R C).shift c) hn
      (fun i ↦ homInclusion (X i.rev.castSucc) (X i.rev.succ) (x i)) (fun i ↦ d i - c) hx'
    have hFw := hF.map_mem hw
    rw [InternalGrading.shift_piece] at hFw
    have hdeg :
        (∑ i : Fin n, (d i - c)) + p + c = (∑ i : Fin n, d i) + (p + (1 - (n : ℤ)) * c) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [hdeg] at hFw
    rw [component_apply]
    exact homProjection_mem_piece hFw (φ (X 0)) (φ (X (Fin.last n)))
  · intro hc
    rw [LinearMap.isHomogeneous_def]
    intro D_deg z hz
    refine ReducedTensorWords.gradedPiece_induction
      (motive := fun w ↦ F.val w ∈ ((totalGrading R D).shift c).piece (D_deg + p)) hz ?_ ?_ ?_
    · intro n hn 𝒟 y hy hD
      rw [InternalGrading.shift_piece]
      have hy' : ∀ i : Fin n, y i ∈ (totalGrading R C).piece (𝒟 i + c) := fun i ↦ by
        simpa only [InternalGrading.shift_piece] using hy i
      let f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R C) (TotalHom R D) :=
        (F.val ∘ₗ of R _ ⟨n, hn⟩).compMultilinearMap (PiTensorProduct.tprod R)
      change f y ∈ (totalGrading R D).piece (D_deg + p + c)
      refine multilinearMap_apply_mem_of_mem_totalGrading_piece (f := f)
        (d := fun i ↦ 𝒟 i + c) (fun s t x hx ↦ ?_) hy'
      by_cases hcomp : IsComposableTuple fun i ↦ (s i, t i)
      · obtain ⟨X, hX⟩ := (mem_range_pathEndpoints_iff hn).mpr hcomp
        have hs : s = fun i ↦ X i.rev.castSucc :=
          funext fun i ↦ congrArg Prod.fst (congrFun hX i).symm
        have ht : t = fun i ↦ X i.rev.succ :=
          funext fun i ↦ congrArg Prod.snd (congrFun hX i).symm
        subst hs ht
        change F.val (of R _ ⟨n, hn⟩ (PiTensorProduct.tprod R fun i ↦ homInclusion _ _ (x i))) ∈ _
        rw [← homInclusion_component F hn X x, homInclusion_mem_totalGrading_piece_iff]
        have hcomp_mem := (TauCeti.MultilinearMap.mem_homogeneousSubmodule.mp (hc n hn X)).map_mem
          (fun i ↦ 𝒟 i + c) x hx
        have hdeg : (∑ i : Fin n, (𝒟 i + c)) + (p + (1 - (n : ℤ)) * c) = D_deg + p + c := by
          rw [Finset.sum_add_distrib, hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
        rwa [hdeg] at hcomp_mem
      · obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin n, (j : ℕ) = i + 1 ∧ t j ≠ s i := by
          rw [isComposableTuple_iff] at hcomp; push Not at hcomp; exact hcomp
        have hzero :=
          (isWordPathCompatible_iff.mp (mem_wordPathCochains.mp F.property) n hn).eq_zero_of_ne
            s t x i j hij hne
        change (F.val ∘ₗ of R _ ⟨n, hn⟩).compMultilinearMap (PiTensorProduct.tprod R)
          (fun k ↦ homInclusion (s k) (t k) (x k)) ∈ _
        rw [hzero]
        exact zero_mem _
    · intro u v _ _ hu hv; rw [map_add]; exact add_mem hu hv
    · intro r u _ hu; rw [map_smul]; exact Submodule.smul_mem _ r hu
end Homogeneous

section HomogeneousEnd
variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]

/-- The canonical letter path cochain has shifted degree `0` for every shift `c : ℤ`. -/
theorem letter_mem_homogeneousSubmodule (c : ℤ) :
    (letter : WordPathCochain (R := R) (id : C → C)) ∈
      homogeneousSubmodule (id : C → C) c 0 :=
  ReducedTensorWords.isHomogeneous_letter ((totalGrading R C).shift c)

/-- Canonical `R`-linear equivalence identifying `c`-shifted degree-`p` homogeneous path cochains
along `id : C → C` with families of degreewise `PathOperation`s of unshifted degree
`p + (1 - n) * c` across all positive arities `n` and object paths `X : Fin (n + 1) → C`. -/
noncomputable def homogeneousPathOperationEquiv (c p : ℤ) :
    homogeneousSubmodule (R := R) (id : C → C) c p ≃ₗ[R]
      ∀ (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C),
        PathOperation R X (p + (1 - (n.1 : ℤ)) * c) where
  toFun F n X := pathOperationEquiv R X (p + (1 - (n.1 : ℤ)) * c)
    ⟨F.val.component n.2 X, (mem_homogeneousSubmodule_iff_component.mp F.property) n.1 n.2 X⟩
  invFun P :=
    ⟨ofComponents fun n X ↦ ((pathOperationEquiv R X (p + (1 - (n.1 : ℤ)) * c)).symm (P n X)).val,
      mem_homogeneousSubmodule_iff_component.mpr fun n hn X ↦ by
        rw [component_ofComponents]
        exact ((pathOperationEquiv R X (p + (1 - (n : ℤ)) * c)).symm (P ⟨n, hn⟩ X)).property⟩
  left_inv F := Subtype.ext <| WordPathCochain.ext fun n hn X ↦ by
    rw [component_ofComponents]
    exact congrArg Subtype.val
      ((pathOperationEquiv R X (p + (1 - (n : ℤ)) * c)).symm_apply_apply
        ⟨F.val.component hn X, (mem_homogeneousSubmodule_iff_component.mp F.property) n hn X⟩)
  right_inv P := by
    funext n X
    let Q : PathFamily R (id : C → C) := fun m Y ↦
      ((pathOperationEquiv R Y (p + (1 - (m.1 : ℤ)) * c)).symm (P m Y)).val
    have hmem : (ofComponents Q).component n.2 X ∈
        HomogeneousPathOperation R X (p + (1 - (n.1 : ℤ)) * c) := by
      rw [component_ofComponents]
      exact ((pathOperationEquiv R X (p + (1 - (n.1 : ℤ)) * c)).symm (P n X)).property
    have hsub : (⟨(ofComponents Q).component n.2 X, hmem⟩ :
        HomogeneousPathOperation R X (p + (1 - (n.1 : ℤ)) * c)) =
          (pathOperationEquiv R X (p + (1 - (n.1 : ℤ)) * c)).symm (P n X) :=
      Subtype.ext (component_ofComponents Q n.2 X)
    change pathOperationEquiv R X (p + (1 - (n.1 : ℤ)) * c) ⟨(ofComponents Q).component n.2 X, _⟩ =
      P n X
    rw [hsub, LinearEquiv.apply_symm_apply]
  map_add' F G := by
    funext n X; dsimp only [Pi.add_apply]; rw [← map_add]
    exact congrArg (pathOperationEquiv R X _) (Subtype.ext (component_add F.val G.val n.2 X))
  map_smul' r F := by
    funext n X; dsimp only [RingHom.id_apply, Pi.smul_apply]; rw [← map_smul]
    exact congrArg (pathOperationEquiv R X _) (Subtype.ext (component_smul r F.val n.2 X))

/-- Definitional forward formula for `homogeneousPathOperationEquiv`. -/
theorem homogeneousPathOperationEquiv_def (c p : ℤ)
    (F : homogeneousSubmodule (R := R) (id : C → C) c p)
    (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C) :
    homogeneousPathOperationEquiv c p F n X =
      pathOperationEquiv R X (p + (1 - (n.1 : ℤ)) * c)
        ⟨F.val.component n.2 X,
          (mem_homogeneousSubmodule_iff_component.mp F.property) n.1 n.2 X⟩ := by rfl

@[simp, grind =]
theorem coe_homogeneousPathOperationEquiv_apply (c p : ℤ)
    (F : homogeneousSubmodule (R := R) (id : C → C) c p)
    (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C) (d : Fin n.1 → ℤ)
    (x : ∀ i : Fin n.1, grHom R (X i.rev.castSucc) (X i.rev.succ) (d i)) :
    (homogeneousPathOperationEquiv c p F n X d x :
        homModule (R := R) (X 0) (X (Fin.last n.1))) =
      F.val.component n.2 X
        (fun i ↦ (x i : homModule (R := R) (X i.rev.castSucc) (X i.rev.succ))) := by
  rw [homogeneousPathOperationEquiv_def, coe_pathOperationEquiv_apply]

@[simp, grind =]
theorem component_homogeneousPathOperationEquiv_symm (c p : ℤ)
    (P : ∀ (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C),
      PathOperation R X (p + (1 - (n.1 : ℤ)) * c))
    (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C) :
    ((homogeneousPathOperationEquiv c p).symm P).val.component n.2 X =
      ((pathOperationEquiv R X (p + (1 - (n.1 : ℤ)) * c)).symm (P n X)).val :=
  component_ofComponents _ n.2 X

/-- Evaluating the path cochain assembled by `(homogeneousPathOperationEquiv c p).symm` on
homogeneous morphisms recovers the given `PathOperation`. -/
theorem component_homogeneousPathOperationEquiv_symm_apply (c p : ℤ)
    (P : ∀ (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C),
      PathOperation R X (p + (1 - (n.1 : ℤ)) * c))
    (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C) (d : Fin n.1 → ℤ)
    (x : ∀ i : Fin n.1, grHom R (X i.rev.castSucc) (X i.rev.succ) (d i)) :
    ((homogeneousPathOperationEquiv c p).symm P).val.component n.2 X
        (fun i ↦ (x i : homModule (R := R) (X i.rev.castSucc) (X i.rev.succ))) =
      (P n X d x : homModule (R := R) (X 0) (X (Fin.last n.1))) := by simp

private theorem two_sub_eq_one_add_one_sub_mul_one (n : ℕ) :
    1 + (1 - (n : ℤ)) * 1 = 2 - (n : ℤ) := by ring

private noncomputable def pathOperationShiftOneOneEquiv {n : ℕ} (X : Fin (n + 1) → C) :
    PathOperation R X (1 + (1 - (n : ℤ)) * 1) ≃ₗ[R] PathOperation R X (2 - (n : ℤ)) :=
  (pathOperationEquiv R X (1 + (1 - (n : ℤ)) * 1)).symm.trans
    ((LinearEquiv.ofEq (HomogeneousPathOperation R X (1 + (1 - (n : ℤ)) * 1))
        (HomogeneousPathOperation R X (2 - (n : ℤ)))
        (congrArg (HomogeneousPathOperation R X) (two_sub_eq_one_add_one_sub_mul_one n))).trans
      (pathOperationEquiv R X (2 - (n : ℤ))))

/-- Canonical `R`-linear equivalence at shift `c = 1` and degree `p = 1` identifying degree-one
suspended homogeneous path cochains with families of `SuspendedPathOperation`s across all positive
arities and composable object paths, incorporating the Getzler–Jones–Keller Koszul suspension
signs. -/
noncomputable def suspendedPathOperationEquiv :
    homogeneousSubmodule (R := R) (id : C → C) 1 1 ≃ₗ[R]
      ∀ (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C), SuspendedPathOperation R X :=
  (homogeneousPathOperationEquiv (R := R) (C := C) 1 1).trans
    (LinearEquiv.piCongrRight fun n ↦ LinearEquiv.piCongrRight fun (X : Fin (n.1 + 1) → C) ↦
      (pathOperationShiftOneOneEquiv (R := R) X).trans (pathSuspensionEquiv R X))

@[simp, grind =]
theorem coe_suspendedPathOperationEquiv_apply
    (F : homogeneousSubmodule (R := R) (id : C → C) 1 1)
    (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C) (d : Fin n.1 → ℤ)
    (x : ∀ i : Fin n.1, grHom R (X i.rev.castSucc) (X i.rev.succ) (d i + 1)) :
    (suspendedPathOperationEquiv F n X d x : homModule (R := R) (X 0) (X (Fin.last n.1))) =
      negOnePowCast R (∑ i : Fin n.1, ((n.1 : ℤ) - 1 - i) * (d i + 1)) •
        F.val.component n.2 X
          (fun i ↦ (x i : homModule (R := R) (X i.rev.castSucc) (X i.rev.succ))) := by
  simp only [suspendedPathOperationEquiv, pathOperationShiftOneOneEquiv, LinearEquiv.trans_apply,
    LinearEquiv.piCongrRight_apply, coe_pathSuspensionEquiv_apply, coe_pathOperationEquiv_apply,
    LinearEquiv.coe_ofEq_apply, homogeneousPathOperationEquiv_def, LinearEquiv.symm_apply_apply]

/-- Explicit characterization of `suspendedPathOperationEquiv` via `pathSuspensionEquiv` and
`pathOperationEquiv`. -/
theorem suspendedPathOperationEquiv_def (F : homogeneousSubmodule (R := R) (id : C → C) 1 1)
    (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C) :
    suspendedPathOperationEquiv F n X =
      pathSuspensionEquiv R X (pathOperationEquiv R X (2 - (n.1 : ℤ))
        ⟨F.val.component n.2 X, (by ring : 1 + (1 - (n.1 : ℤ)) * 1 = 2 - (n.1 : ℤ)) ▸
          (mem_homogeneousSubmodule_iff_component.mp F.property) n.1 n.2 X⟩) := by
  funext d; ext x
  rw [coe_suspendedPathOperationEquiv_apply, coe_pathSuspensionEquiv_apply,
    coe_pathOperationEquiv_apply]

@[simp, grind =]
theorem component_suspendedPathOperationEquiv_symm
    (B : ∀ (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C), SuspendedPathOperation R X)
    (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C) :
    ((suspendedPathOperationEquiv (R := R) (C := C)).symm B).val.component n.2 X =
      ((pathOperationEquiv R X (2 - (n.1 : ℤ))).symm
        ((pathSuspensionEquiv R X).symm (B n X))).val := by
  let P' : ∀ (m : {k : ℕ // 0 < k}) (Y : Fin (m.1 + 1) → C),
      PathOperation R Y (1 + (1 - (m.1 : ℤ)) * 1) :=
    fun m Y ↦ (pathOperationShiftOneOneEquiv Y).symm ((pathSuspensionEquiv R Y).symm (B m Y))
  change ((homogeneousPathOperationEquiv 1 1).symm P').val.component n.2 X = _
  rw [component_homogeneousPathOperationEquiv_symm]
  simp only [P', pathOperationShiftOneOneEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]
  rfl

/-- Unsuspending a family of `SuspendedPathOperation`s via `suspendedPathOperationEquiv.symm`
multiplies by the Koszul suspension sign on homogeneous inputs. -/
theorem component_suspendedPathOperationEquiv_symm_apply
    (B : ∀ (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C), SuspendedPathOperation R X)
    (n : {n : ℕ // 0 < n}) (X : Fin (n.1 + 1) → C) (d : Fin n.1 → ℤ)
    (x : ∀ i : Fin n.1, grHom R (X i.rev.castSucc) (X i.rev.succ) (d i + 1)) :
    ((suspendedPathOperationEquiv (R := R) (C := C)).symm B).val.component n.2 X
        (fun i ↦ (x i : homModule (R := R) (X i.rev.castSucc) (X i.rev.succ))) =
      negOnePowCast R (∑ i : Fin n.1, ((n.1 : ℤ) - 1 - i) * (d i + 1)) •
        (B n X d x : homModule (R := R) (X 0) (X (Fin.last n.1))) := by simp
end HomogeneousEnd

/-! ### Gerstenhaber graded Lie structure and Maurer–Cartan equation -/

section Gerstenhaber
variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]

/-- The `R`-bilinear Gerstenhaber bracket `[F, G] = F{G} - (-1)^(p * q) G{F}` on endomorphism path
cochains along `id : C → C` at shift `c` and twist degrees `p` and `q`. -/
@[expose]
noncomputable def gerstenhaberBracket (c p q : ℤ) :
    WordPathCochain (R := R) (id : C → C) →ₗ[R]
      WordPathCochain (R := R) (id : C → C) →ₗ[R] WordPathCochain (R := R) (id : C → C) :=
  LinearMap.mk₂ R
    (fun F G ↦
      ⟨ReducedTensorWords.gerstenhaberBracket ((totalGrading R C).shift c) p q F.val G.val,
        gerstenhaberBracket_mem_wordPathCochains F.property G.property c p q⟩)
    (fun _ _ _ ↦ Subtype.ext (ReducedTensorWords.gerstenhaberBracket_add_left ..))
    (fun _ _ _ ↦ Subtype.ext (ReducedTensorWords.gerstenhaberBracket_smul_left ..))
    (fun _ _ _ ↦ Subtype.ext (ReducedTensorWords.gerstenhaberBracket_add_right ..))
    (fun _ _ _ ↦ Subtype.ext (ReducedTensorWords.gerstenhaberBracket_smul_right ..))

/-- Definitional formula for `WordPathCochain.gerstenhaberBracket`. -/
theorem gerstenhaberBracket_def (c p q : ℤ) (F G : WordPathCochain (R := R) (id : C → C)) :
    gerstenhaberBracket c p q F G =
      ⟨ReducedTensorWords.gerstenhaberBracket ((totalGrading R C).shift c) p q F.val G.val,
        gerstenhaberBracket_mem_wordPathCochains F.property G.property c p q⟩ := by rfl

@[simp, grind =]
theorem coe_gerstenhaberBracket (c p q : ℤ) (F G : WordPathCochain (R := R) (id : C → C)) :
    (gerstenhaberBracket c p q F G).val =
      ReducedTensorWords.gerstenhaberBracket ((totalGrading R C).shift c) p q F.val G.val := by rfl

/-- The Gerstenhaber bracket of path cochains is the signed commutator of the path-cochain
brace. -/
theorem gerstenhaberBracket_eq_brace_sub (c p q : ℤ)
    (F G : WordPathCochain (R := R) (id : C → C)) :
    gerstenhaberBracket c p q F G = brace c q F G - negOnePowCast R (p * q) • brace c p G F :=
  Subtype.ext <| by simp [ReducedTensorWords.gerstenhaberBracket_def]

/-- Homogeneity closure of the path-cochain brace: bracing a cochain of `c`-shifted degree `p` with
one of `c`-shifted degree `q` produces a cochain of `c`-shifted degree `p + q`. -/
theorem brace_mem_homogeneousSubmodule {c p q : ℤ} {F G : WordPathCochain (R := R) (id : C → C)}
    (hF : F ∈ homogeneousSubmodule (id : C → C) c p)
    (hG : G ∈ homogeneousSubmodule (id : C → C) c q) :
    brace c q F G ∈ homogeneousSubmodule (id : C → C) c (p + q) := by
  rw [mem_homogeneousSubmodule_iff, coe_brace]
  exact ReducedTensorWords.isHomogeneous_brace hF hG

/-- Homogeneity closure of the path-cochain Gerstenhaber bracket: bracketing cochains of `c`-shifted
degrees `p` and `q` produces a cochain of `c`-shifted degree `p + q`. -/
theorem gerstenhaberBracket_mem_homogeneousSubmodule {c p q : ℤ}
    {F G : WordPathCochain (R := R) (id : C → C)}
    (hF : F ∈ homogeneousSubmodule (id : C → C) c p)
    (hG : G ∈ homogeneousSubmodule (id : C → C) c q) :
    gerstenhaberBracket c p q F G ∈ homogeneousSubmodule (id : C → C) c (p + q) := by
  rw [mem_homogeneousSubmodule_iff, coe_gerstenhaberBracket]
  exact ReducedTensorWords.isHomogeneous_gerstenhaberBracket hF hG

/-- Graded antisymmetry of the Gerstenhaber bracket on path cochains:
`[G, F] = -(-1)^(p * q) • [F, G]`. -/
theorem gerstenhaberBracket_swap (c p q : ℤ) (F G : WordPathCochain (R := R) (id : C → C)) :
    gerstenhaberBracket c q p G F = -negOnePowCast R (p * q) • gerstenhaberBracket c p q F G :=
  Subtype.ext <| by simpa using ReducedTensorWords.gerstenhaberBracket_swap p q F.val G.val

/-- Right graded pre-Lie identity for the path-cochain brace:
`F{G}{H} - (-1)^(q * r) • F{H}{G} = F{[G, H]}` for homogeneous `G` of degree `q` and `H` of
degree `r`. -/
theorem brace_brace_sub_smul_brace_brace (c : ℤ) (F : WordPathCochain (R := R) (id : C → C))
    {G H : WordPathCochain (R := R) (id : C → C)} {q r : ℤ}
    (hG : G ∈ homogeneousSubmodule (id : C → C) c q)
    (hH : H ∈ homogeneousSubmodule (id : C → C) c r) :
    brace c r (brace c q F G) H - negOnePowCast R (q * r) • brace c q (brace c r F H) G =
      brace c (q + r) F (gerstenhaberBracket c q r G H) := by
  apply Subtype.ext
  simpa using ReducedTensorWords.brace_brace_sub_smul_brace_brace F.val hG hH

/-- Graded Leibniz (Jacobi) identity for the Gerstenhaber bracket on homogeneous path cochains:
`[F, [G, H]] = [[F, G], H] + (-1)^(p * q) • [G, [F, H]]`. -/
theorem leibniz_gerstenhaberBracket {c p q r : ℤ} {F G H : WordPathCochain (R := R) (id : C → C)}
    (hF : F ∈ homogeneousSubmodule (id : C → C) c p)
    (hG : G ∈ homogeneousSubmodule (id : C → C) c q)
    (hH : H ∈ homogeneousSubmodule (id : C → C) c r) :
    gerstenhaberBracket c p (q + r) F (gerstenhaberBracket c q r G H) =
      gerstenhaberBracket c (p + q) r (gerstenhaberBracket c p q F G) H +
        negOnePowCast R (p * q) •
          gerstenhaberBracket c q (p + r) G (gerstenhaberBracket c p r F H) :=
  Subtype.ext <| by simpa using ReducedTensorWords.leibniz_gerstenhaberBracket hF hG hH

/-- At odd twist degree `q`, the self-bracket of any path cochain `F` is twice its self-brace
`(2 : R) • F{F}`. -/
theorem gerstenhaberBracket_self_odd (c : ℤ) {q : ℤ} (hq : Odd q)
    (F : WordPathCochain (R := R) (id : C → C)) :
    gerstenhaberBracket c q q F F = (2 : R) • brace c q F F := by
  rw [gerstenhaberBracket_eq_brace_sub, negOnePowCast_odd (hq.mul hq),
    neg_one_smul R (brace c q F F), sub_neg_eq_add, ← two_smul R]

/-- The Maurer–Cartan brace equation `F{F} = 0` for an endomorphism path cochain `F` at shift `c`
and twist parameter `q`. Formulated directly via the brace rather than `1/2 • [F, F] = 0` so that it
is valid over arbitrary commutative rings including characteristic `2`. -/
@[expose]
def IsMaurerCartan (c q : ℤ) (F : WordPathCochain (R := R) (id : C → C)) : Prop :=
  brace c q F F = 0

/-- Definitional characterization of `IsMaurerCartan`. -/
theorem isMaurerCartan_def (c q : ℤ) (F : WordPathCochain (R := R) (id : C → C)) :
    IsMaurerCartan c q F ↔ brace c q F F = 0 := Iff.rfl

@[simp, grind =]
theorem isMaurerCartan_iff {c q : ℤ} {F : WordPathCochain (R := R) (id : C → C)} :
    IsMaurerCartan c q F ↔ brace c q F F = 0 := Iff.rfl

/-- The zero path cochain trivially satisfies the Maurer–Cartan equation at every shift and twist
parameter. -/
theorem isMaurerCartan_zero (c q : ℤ) :
    IsMaurerCartan c q (0 : WordPathCochain (R := R) (id : C → C)) := by simp

/-- For a homogeneous path cochain `F` of odd `c`-shifted degree `q`, its `c`-shifted graded Taylor
coderivation squares to zero if and only if `F` satisfies the Maurer–Cartan equation
`IsMaurerCartan c q F`. -/
theorem gradedCoderiv_comp_self_eq_zero_iff_isMaurerCartan {c q : ℤ}
    {F : WordPathCochain (R := R) (id : C → C)}
    (hF : F ∈ homogeneousSubmodule (id : C → C) c q) (hq : Odd q) :
    ReducedTensorWords.gradedCoderiv ((totalGrading R C).shift c) F.val q ∘ₗ
        ReducedTensorWords.gradedCoderiv ((totalGrading R C).shift c) F.val q = 0 ↔
      IsMaurerCartan c q F := by
  rw [ReducedTensorWords.gradedCoderiv_comp_self_eq_zero_iff hF hq, isMaurerCartan_iff,
    ← Submodule.coe_eq_zero, coe_brace]

/-- Characteristic-free adjoint differential law: if `F` is a Maurer–Cartan path cochain of odd
`c`-shifted degree `q`, then bracketing twice with `F` annihilates every `c`-shifted homogeneous
path cochain `G` of any degree `p` over any commutative ring `R` (without requiring `2` to be
invertible). -/
theorem IsMaurerCartan.gerstenhaberBracket_gerstenhaberBracket_eq_zero {c q p : ℤ}
    {F G : WordPathCochain (R := R) (id : C → C)} (hmc : IsMaurerCartan c q F)
    (hF : F ∈ homogeneousSubmodule (id : C → C) c q) (hq : Odd q)
    (hG : G ∈ homogeneousSubmodule (id : C → C) c p) :
    gerstenhaberBracket c q (q + p) F (gerstenhaberBracket c q p F G) = 0 := by
  apply Subtype.ext
  simp only [coe_gerstenhaberBracket, ZeroMemClass.coe_zero]
  let 𝒢 := (totalGrading R C).shift c
  have hDF2 : ReducedTensorWords.gradedCoderiv 𝒢 F.val q ∘ₗ
      ReducedTensorWords.gradedCoderiv 𝒢 F.val q = 0 :=
    (gradedCoderiv_comp_self_eq_zero_iff_isMaurerCartan hF hq).mpr hmc
  have hFG := ReducedTensorWords.isHomogeneous_gerstenhaberBracket hF hG
  rw [← ReducedTensorWords.letter_comp_gradedCoderiv 𝒢
    (ReducedTensorWords.gerstenhaberBracket 𝒢 q (q + p) F.val
      (ReducedTensorWords.gerstenhaberBracket 𝒢 q p F.val G.val)) (q + (q + p))]
  suffices hD : ReducedTensorWords.gradedCoderiv 𝒢
      (ReducedTensorWords.gerstenhaberBracket 𝒢 q (q + p) F.val
        (ReducedTensorWords.gerstenhaberBracket 𝒢 q p F.val G.val)) (q + (q + p)) = 0 by
    rw [hD, LinearMap.comp_zero]
  rw [ReducedTensorWords.gradedCoderiv_gerstenhaberBracket hF hFG,
    ReducedTensorWords.gradedCoderiv_gerstenhaberBracket hF hG]
  let : AddCommGroup (ReducedTensorWords R (TotalHom R C)) := inferInstance
  let : AddCommGroup
      (ReducedTensorWords R (TotalHom R C) →ₗ[R] ReducedTensorWords R (TotalHom R C)) :=
    inferInstance
  set DF := ReducedTensorWords.gradedCoderiv 𝒢 F.val q
  set DG := ReducedTensorWords.gradedCoderiv 𝒢 G.val p
  have hsign : negOnePowCast R (q * (q + p)) = -negOnePowCast R (q * p) := by
    rw [mul_add, negOnePowCast_add, negOnePowCast_odd (hq.mul hq), neg_one_mul]
  rw [LinearMap.comp_sub, LinearMap.comp_smul, LinearMap.sub_comp, LinearMap.smul_comp,
    LinearMap.comp_assoc DF DF DG, ← LinearMap.comp_assoc DG DF DF, hDF2,
    LinearMap.zero_comp, LinearMap.comp_zero, smul_zero, sub_zero, zero_sub, hsign, neg_smul,
    ← LinearMap.comp_assoc DF DG DF, sub_self]
end Gerstenhaber

/-! ### Non-vacuity and sharpness witnesses on two-object graded quivers -/

section Witnesses
/-- Concrete two-object `ℤ`-graded linear quiver on `Bool` over `R`, whose Hom module between every
ordered pair of objects is `⨁ p : ℤ, R` with the canonical degreewise internal grading. -/
@[expose, instance_reducible]
noncomputable def boolQuiver (R : Type w) [Ring R] : GradedLinearQuiver.{0, w, w} R Bool :=
  ofGradedHom (R := R) fun _ _ _ ↦ ModuleCat.of R R
attribute [scoped instance] boolQuiver
/-- Definitional construction of `boolQuiver`. -/
theorem boolQuiver_def (R : Type w) [Ring R] :
    boolQuiver R = ofGradedHom (R := R) fun _ _ _ ↦ ModuleCat.of R R := by rfl
variable {R : Type w} [CommRing R]
variable (R) in
private noncomputable abbrev boolHom : Type w := ⨁ _ : ℤ, (ModuleCat.of R R : Type w)

private noncomputable def boolLof (p : ℤ) : R →ₗ[R] boolHom R :=
  DirectSum.lof R ℤ (fun _ ↦ (ModuleCat.of R R : Type w)) p

private noncomputable def boolComp (p : ℤ) : boolHom R →ₗ[R] R :=
  DirectSum.component R ℤ (fun _ ↦ (ModuleCat.of R R : Type w)) p

private theorem boolComp_boolLof_self (p : ℤ) (r : R) : boolComp p (boolLof p r) = r := by
  rw [boolComp, boolLof]
  exact DirectSum.component.lof_self (R := R) (M := fun _ : ℤ ↦ (ModuleCat.of R R : Type w)) p r

private noncomputable def liftBoolEnd (f : boolHom R →ₗ[R] boolHom R) :
    TotalHom R Bool →ₗ[R] TotalHom R Bool := DirectSum.lmap fun _ : Bool × Bool ↦ f

private theorem liftBoolEnd_homInclusion (f : boolHom R →ₗ[R] boolHom R) (X Y : Bool)
    (u : homModule (R := R) X Y) :
    liftBoolEnd f (homInclusion X Y u) = homInclusion X Y (f u) := by
  rw [homInclusion_eq_lof, liftBoolEnd, DirectSum.lmap_lof]

private theorem liftBoolEnd_comp (f g : boolHom R →ₗ[R] boolHom R) :
    liftBoolEnd f ∘ₗ liftBoolEnd g = liftBoolEnd (f ∘ₗ g) := by
  rw [liftBoolEnd, liftBoolEnd, ← DirectSum.lmap_comp]; rfl

private theorem isWordPathCompatible_liftBoolEnd_comp_letter (f : boolHom R →ₗ[R] boolHom R) :
    IsWordPathCompatible (id : Bool → Bool)
      (liftBoolEnd f ∘ₗ ReducedTensorWords.letter R (TotalHom R Bool)) where
  mem_range_of_mem_composableWords hw := by
    obtain ⟨u, hu⟩ := isWordPathCompatible_letter.mem_range_of_mem_composableWords hw
    rw [LinearMap.comp_apply, ← hu, liftBoolEnd_homInclusion]
    exact ⟨f u, rfl⟩
  eq_zero_of_mem_nonComposableWords hw := by
    rw [LinearMap.comp_apply, isWordPathCompatible_letter.eq_zero_of_mem_nonComposableWords hw,
      map_zero]

private noncomputable def unaryBoolCochain (f : boolHom R →ₗ[R] boolHom R) :
    WordPathCochain (R := R) (id : Bool → Bool) :=
  ⟨liftBoolEnd f ∘ₗ ReducedTensorWords.letter R (TotalHom R Bool),
    mem_wordPathCochains.mpr (isWordPathCompatible_liftBoolEnd_comp_letter f)⟩

private theorem unaryBoolCochain_mem_homogeneousSubmodule_one (f : boolHom R →ₗ[R] boolHom R)
    (hf : ∀ p : ℤ, ∀ r : R, f (boolLof p r) ∈ LinearMap.range (boolLof (R := R) (p + 1))) :
    unaryBoolCochain f ∈ homogeneousSubmodule (id : Bool → Bool) 1 1 := by
  rw [mem_homogeneousSubmodule_iff]
  have hf_piece : ∀ X Y : Bool,
      LinearMap.IsHomogeneous f (grading (R := R) X Y).piece (grading (R := R) X Y).piece 1 := by
    intro X Y; rw [LinearMap.isHomogeneous_def]; intro p x hx
    change x ∈ ((ofGradedHom (R := R) fun _ _ _ ↦ ModuleCat.of R R).grading X Y).piece p at hx
    rw [grading_ofGradedHom, InternalGrading.ofGradedObject_piece] at hx
    obtain ⟨r, rfl⟩ := hx
    change f (boolLof p r) ∈
      ((ofGradedHom (R := R) fun _ _ _ ↦ ModuleCat.of R R).grading X Y).piece (p + 1)
    rw [grading_ofGradedHom, InternalGrading.ofGradedObject_piece]
    exact hf p r
  have hL_unshifted : LinearMap.IsHomogeneous (liftBoolEnd f)
      (totalGrading R Bool).piece (totalGrading R Bool).piece 1 := by
    rw [LinearMap.isHomogeneous_def]; intro p x hx
    refine totalGrading_piece_induction
      (P := fun y ↦ liftBoolEnd f y ∈ (totalGrading R Bool).piece (p + 1))
      (by rw [map_zero]; exact zero_mem _)
      (fun _ _ hx' hy' ↦ by rw [map_add]; exact add_mem hx' hy')
      (fun X Y u hu ↦ ?_) hx
    rw [liftBoolEnd_homInclusion, homInclusion_mem_totalGrading_piece_iff]
    exact (hf_piece X Y).map_mem hu
  have hL : LinearMap.IsHomogeneous (liftBoolEnd f)
      ((totalGrading R Bool).shift 1).piece ((totalGrading R Bool).shift 1).piece 1 :=
    LinearMap.isHomogeneous_shift_piece_iff.mpr hL_unshifted
  have hlet := ReducedTensorWords.isHomogeneous_letter ((totalGrading R Bool).shift 1)
  change LinearMap.IsHomogeneous (liftBoolEnd f ∘ₗ ReducedTensorWords.letter R (TotalHom R Bool))
    (ReducedTensorWords.gradedPiece ((totalGrading R Bool).shift 1))
    ((totalGrading R Bool).shift 1).piece 1
  simpa only [zero_add] using hL.comp hlet

private theorem coe_brace_unaryBoolCochain (f : boolHom R →ₗ[R] boolHom R) :
    (brace 1 1 (unaryBoolCochain f) (unaryBoolCochain f)).val =
      liftBoolEnd (f ∘ₗ f) ∘ₗ ReducedTensorWords.letter R (TotalHom R Bool) := by
  rw [coe_brace, ReducedTensorWords.brace_def]
  refine ReducedTensorWords.linearMap_ext R (TotalHom R Bool) fun ⟨n, hn⟩ x ↦ ?_
  simp only [unaryBoolCochain, LinearMap.comp_apply]
  rw [ReducedTensorWords.gradedCoderiv_comp_letter_of_tprod _ (liftBoolEnd f) 1 hn x,
    map_sum, map_sum]
  by_cases hn1 : n = 1
  · subst hn1
    rw [Finset.sum_range_one, of_tprod_eq_subword R Nat.one_pos,
      subword_one R _ _ Nat.one_pos, letter_ofLetter,
      of_tprod_eq_subword R Nat.one_pos, subword_one R _ _ Nat.one_pos, letter_ofLetter]
    simp only [lt_irrefl, ↓reduceIte, ← LinearMap.comp_apply (liftBoolEnd f), liftBoolEnd_comp]
  · have hne : (⟨n, hn⟩ : {k : ℕ // 0 < k}) ≠ 1 := fun h ↦ hn1 (congrArg Subtype.val h)
    rw [letter_of_of_ne_one R _ hne, map_zero, Finset.sum_eq_zero]
    intro p _
    rw [letter_of_of_ne_one R _ hne, map_zero]

/-- Negative path-compatibility witness: over any nontrivial commutative ring `R`, there exists a
nonzero linear Taylor map on `Bool` that violates `IsWordPathCompatible id` by sending morphisms on
`false` to morphisms on `true`. -/
theorem exists_not_isWordPathCompatible_nontrivial [Nontrivial R] :
    ∃ T : ReducedTensorWords R (TotalHom R Bool) →ₗ[R] TotalHom R Bool,
      T ≠ 0 ∧ ¬ IsWordPathCompatible id T := by
  let T : ReducedTensorWords R (TotalHom R Bool) →ₗ[R] TotalHom R Bool :=
    homInclusion true true ∘ₗ homProjection false false ∘ₗ
      ReducedTensorWords.letter R (TotalHom R Bool)
  have hnot : ¬ IsWordPathCompatible id T := fun hT ↦ by
    let u : homModule (R := R) false false := boolLof 0 (1 : R)
    have hw : ofLetter R (TotalHom R Bool) (homInclusion false false u) ∈
        composableWords R false false := ofLetter_mem_composableWords ⟨u, rfl⟩
    obtain ⟨v, hv⟩ := hT.mem_range_of_mem_composableWords hw
    have hproj := congrArg (homProjection (R := R) true true) hv
    dsimp only [id_eq] at hproj
    rw [homProjection_homInclusion_of_ne
      (by decide : ((false, false) : Bool × Bool) ≠ (true, true))] at hproj
    simp only [T, LinearMap.comp_apply, letter_ofLetter, homProjection_homInclusion] at hproj
    have h := congrArg (boolComp (R := R) 0) hproj.symm
    rw [boolComp_boolLof_self, map_zero] at h
    exact one_ne_zero h
  exact ⟨T, fun h0 ↦ hnot (h0 ▸ mem_wordPathCochains.mp
    (wordPathCochains (R := R) (id : Bool → Bool)).zero_mem), hnot⟩

/-- Positive Maurer–Cartan witness: over any nontrivial commutative ring `R`, there exists a
nonzero homogeneous path cochain of degree `1` at shift `1` on `Bool` satisfying
`IsMaurerCartan 1 1`. -/
theorem exists_nonzero_isMaurerCartan_nontrivial [Nontrivial R] :
    ∃ F : WordPathCochain (R := R) (id : Bool → Bool),
      F ∈ homogeneousSubmodule id 1 1 ∧ F ≠ 0 ∧ IsMaurerCartan 1 1 F := by
  let d₁ : boolHom R →ₗ[R] boolHom R :=
    DirectSum.toModule R ℤ (boolHom R) fun p ↦ if p = 0 then boolLof 1 else 0
  have hd₁_zero (r : R) : d₁ (boolLof 0 r) = boolLof 1 r := by simp [d₁, boolLof]
  have hd₁_of_ne {p : ℤ} (hp : p ≠ 0) (r : R) : d₁ (boolLof p r) = 0 := by simp [d₁, boolLof, hp]
  have hd₁_sq : d₁ ∘ₗ d₁ = 0 := by
    refine DirectSum.linearMap_ext R fun p ↦ LinearMap.ext fun r ↦ ?_
    change d₁ (d₁ (boolLof p r)) = 0
    by_cases hp : p = 0
    · subst hp; rw [hd₁_zero, hd₁_of_ne one_ne_zero]
    · rw [hd₁_of_ne hp, map_zero]
  refine ⟨unaryBoolCochain d₁, unaryBoolCochain_mem_homogeneousSubmodule_one d₁ fun p r ↦ ?_,
    fun h0 ↦ ?_, ?_⟩
  · by_cases hp : p = 0
    · subst hp; rw [hd₁_zero]; exact ⟨r, rfl⟩
    · rw [hd₁_of_ne hp]; exact zero_mem _
  · have hval := congrArg (fun G : WordPathCochain (R := R) (id : Bool → Bool) ↦
        boolComp 1 (homProjection false false
          (G.val (ofLetter R _ (homInclusion false false (boolLof 0 (1 : R))))))) h0
    simp only [unaryBoolCochain, LinearMap.comp_apply, letter_ofLetter,
      liftBoolEnd_homInclusion, homProjection_homInclusion, hd₁_zero, boolComp_boolLof_self,
      ZeroMemClass.coe_zero, LinearMap.zero_apply, map_zero] at hval
    exact one_ne_zero hval
  · rw [isMaurerCartan_iff]; apply Subtype.ext
    rw [coe_brace_unaryBoolCochain, hd₁_sq, ZeroMemClass.coe_zero]
    have hL0 : liftBoolEnd (0 : boolHom R →ₗ[R] boolHom R) = 0 :=
      DirectSum.linearMap_ext R fun _ ↦ LinearMap.ext fun _ ↦ by simp [liftBoolEnd]
    rw [hL0, LinearMap.zero_comp]

/-- Negative Maurer–Cartan witness: over any nontrivial commutative ring `R`, there exists a
homogeneous path cochain of degree `1` at shift `1` on `Bool` failing `IsMaurerCartan 1 1`. -/
theorem exists_not_isMaurerCartan_nontrivial [Nontrivial R] :
    ∃ G : WordPathCochain (R := R) (id : Bool → Bool),
      G ∈ homogeneousSubmodule id 1 1 ∧ ¬ IsMaurerCartan 1 1 G := by
  let d₂ : boolHom R →ₗ[R] boolHom R := DirectSum.toModule R ℤ (boolHom R) fun p ↦ boolLof (p + 1)
  have hd₂_lof (p : ℤ) (r : R) : d₂ (boolLof p r) = boolLof (p + 1) r := by simp [d₂, boolLof]
  refine ⟨unaryBoolCochain d₂,
    unaryBoolCochain_mem_homogeneousSubmodule_one d₂ fun p r ↦ by rw [hd₂_lof]; exact ⟨r, rfl⟩,
    fun hmc ↦ ?_⟩
  rw [isMaurerCartan_iff] at hmc
  have hval := congrArg (fun H : WordPathCochain (R := R) (id : Bool → Bool) ↦
      boolComp 2 (homProjection false false
        (H.val (ofLetter R _ (homInclusion false false (boolLof 0 (1 : R))))))) hmc
  simp only [coe_brace_unaryBoolCochain, LinearMap.comp_apply, letter_ofLetter,
    liftBoolEnd_homInclusion, homProjection_homInclusion, hd₂_lof, zero_add,
    show (1 : ℤ) + 1 = 2 from rfl, boolComp_boolLof_self, ZeroMemClass.coe_zero,
    LinearMap.zero_apply, map_zero] at hval
  exact one_ne_zero hval
end Witnesses
end WordPathCochain
end PaperLib.CategoryTheory.GradedLinearQuiver
