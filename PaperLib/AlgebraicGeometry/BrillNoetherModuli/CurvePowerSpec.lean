/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology
public import TauCeti.AlgebraicGeometry.Curves.HighDegree
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Picard
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.TensorProduct
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.CurveConormal
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.CurvePowerScheme
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.DiagonalRestriction

/-!
# Line-Bundle Specifications and Word Induction on `C^n`

For a regular proper curve `C` over an algebraically closed field `k`, this module introduces
formal line-bundle specifications `CurveLineBundleSpec k C n` representing products of coordinate
pullbacks `p_i^* L_i` and diagonal bundles `(p_i, p_j)^* 𝒪(Δ_C)^{d_{ij}}` on `C^n`, establishes
their exact pullback formulas along `insertPoint` and `diagEmbed` matching `resPoint` and
`resDiag` in `EvenCohom g n`, and proves the word induction principle
`curveLineBundleSpec_induction`.

## Main declarations

- `diagPairs`: the finite set of strictly upper-triangular index pairs `(i, j)` with `i < j`.
- `CurveLineBundleSpec`: formal line-bundle specifications on `C^n` with operations `one`, `mul`,
  `inv`, `ofProj`, `ofDiag`.
- `CurveLineBundleSpec.toLineBundleClass`, `CurveLineBundleSpec.toCohom`: realization maps into
  `LineBundleClass (curvePower k C n)` and `EvenCohom g n`.
- `CurveLineBundleSpec.resPointSpec`, `CurveLineBundleSpec.resDiagSpec`: formal restriction
  operations along point slices and diagonals.
- `CurveLineBundleSpec.pullback_insertPoint_toLineBundleClass`,
  `CurveLineBundleSpec.toCohom_resPointSpec`: compatibility of `resPointSpec` with geometric
  pullback along `insertPoint` and algebraic restriction `resPoint`.
- `CurveLineBundleSpec.pullback_diagEmbed_toLineBundleClass`,
  `CurveLineBundleSpec.toCohom_resDiagSpec`: compatibility of `resDiagSpec` with geometric pullback
  along `diagEmbed` and algebraic contraction `resDiag`.
- `CurveLineBundleSpec.lineBundleClass_curve_induction`,
  `CurveLineBundleSpec.curveLineBundleSpec_induction`: generator and word induction principles on
  `LineBundleClass C` and `CurveLineBundleSpec k C n`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherModuli.CurvePowerCohom
open scoped PaperLib.AlgebraicGeometry.Curves

namespace AlgebraicGeometry.BrillNoetherModuli.CurvePowerEuler

universe u

noncomputable section

/-! ### Line-Bundle Specifications `CurveLineBundleSpec` and Word Induction -/

section LineBundleSpec

/-- Strictly upper-triangular index pairs `(i, j)` with `i < j` in `Fin n × Fin n`. -/
def diagPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

/-- Membership in `diagPairs n` characterizes strictly increasing pairs `p.1 < p.2`. -/
@[simp]
lemma mem_diagPairs {n : ℕ} {p : Fin n × Fin n} : p ∈ diagPairs n ↔ p.1 < p.2 := by
  simp [diagPairs]

/-- A formal line-bundle specification on `C^n`: coordinate factors
`L : Fin n → LineBundleClass C` and diagonal multiplicities `d : Fin n → Fin n → ℤ`
(only used for `i < j`). -/
structure CurveLineBundleSpec (k : Type u) [Field k] (C : Scheme.{u})
    [C.Over (Spec (.of k))] (n : ℕ) where
  /-- Coordinate line-bundle factors on `C`. -/
  L : Fin n → LineBundleClass C
  /-- Pairwise diagonal multiplicities on `C ×_k C` (read for `i < j`). -/
  d : Fin n → Fin n → ℤ

namespace CurveLineBundleSpec

variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]

/-- The trivial specification (`𝒪_{C^n}`). -/
def one (n : ℕ) : CurveLineBundleSpec k C n where
  L := fun _ ↦ 1
  d := fun _ _ ↦ 0

/-- Pointwise multiplication of line-bundle specifications. -/
def mul {n : ℕ} (s₁ s₂ : CurveLineBundleSpec k C n) : CurveLineBundleSpec k C n where
  L := fun i ↦ s₁.L i * s₂.L i
  d := fun i j ↦ s₁.d i j + s₂.d i j

/-- Pointwise inverse of a line-bundle specification. -/
def inv {n : ℕ} (s : CurveLineBundleSpec k C n) : CurveLineBundleSpec k C n where
  L := fun i ↦ (s.L i)⁻¹
  d := fun i j ↦ -s.d i j

/-- Specification for a single coordinate pullback `p_i^* M`. -/
def ofProj {n : ℕ} (i : Fin n) (M : LineBundleClass C) : CurveLineBundleSpec k C n where
  L := fun r ↦ if r = i then M else 1
  d := fun _ _ ↦ 0

/-- Specification for a single diagonal power `(p_i, p_j)^* 𝒪(Δ_C)^m` (for `i < j`). -/
def ofDiag {n : ℕ} {i j : Fin n} (_hij : i < j) (m : ℤ) : CurveLineBundleSpec k C n where
  L := fun _ ↦ 1
  d := fun r s ↦ if r = i ∧ s = j then m else 0

/-- The actual `LineBundleClass` on `C^n` determined by a specification. -/
def toLineBundleClass [IsSeparated (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] {n : ℕ}
    (s : CurveLineBundleSpec k C n) : LineBundleClass (curvePower k C n) :=
  (∏ i : Fin n, LineBundleClass.pullback (curvePowerProj k C i) (s.L i)) *
    ∏ p ∈ diagPairs n,
      (LineBundleClass.pullback (curvePowerPair k C p.1 p.2) (diagCLineBundleClass k C)) ^
        s.d p.1 p.2

/-- The formal first Chern class in `EvenCohom g n` determined by a specification. -/
def toCohom (g : ℕ) {n : ℕ} (s : CurveLineBundleSpec k C n) : EvenCohom g n :=
  (∑ i : Fin n, ((s.L i).eulerDegree k : ℚ) • xClass i) +
    ∑ p ∈ diagPairs n, (s.d p.1 p.2 : ℚ) • diagClass p.1 p.2

private lemma pullback_zpow {X Y : Scheme.{u}} (f : X ⟶ Y) (a : LineBundleClass Y) (m : ℤ) :
    LineBundleClass.pullback f (a ^ m) = (LineBundleClass.pullback f a) ^ m := by
  induction m using Int.induction_on with
  | zero => simp [LineBundleClass.pullback_one]
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, LineBundleClass.pullback_mul, ih]
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, ih]

private lemma pullback_prod {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*} (S : Finset ι)
    (g : ι → LineBundleClass Y) :
    LineBundleClass.pullback f (∏ i ∈ S, g i) =
      ∏ i ∈ S, LineBundleClass.pullback f (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [LineBundleClass.pullback_one]
  | insert i S' hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, LineBundleClass.pullback_mul, ih]

private lemma ringHom_intCast_smul {g n₁ n₂ : ℕ}
    (f : EvenCohom g n₁ →+* EvenCohom g n₂) (m : ℤ) (x : EvenCohom g n₁) :
    f ((m : ℚ) • x) = (m : ℚ) • f x := by
  rw [Int.cast_smul_eq_zsmul ℚ, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]

/-- The trivial specification `one n` realizes the trivial line-bundle class `1` on `C^n`. -/
@[simp]
lemma toLineBundleClass_one [IsSeparated (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] (n : ℕ) :
    (one (k := k) (C := C) n).toLineBundleClass = 1 := by
  simp [toLineBundleClass, one]

/-- `toLineBundleClass` sends pointwise multiplication of specifications to tensor product. -/
@[simp]
lemma toLineBundleClass_mul [IsSeparated (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] {n : ℕ}
    (s₁ s₂ : CurveLineBundleSpec k C n) :
    (s₁.mul s₂).toLineBundleClass = s₁.toLineBundleClass * s₂.toLineBundleClass := by
  simp only [toLineBundleClass, mul, LineBundleClass.pullback_mul, zpow_add,
    Finset.prod_mul_distrib]
  ac_rfl

/-- `toLineBundleClass` sends the pointwise inverse of a specification to the inverse
line-bundle class. -/
@[simp]
lemma toLineBundleClass_inv [IsSeparated (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] {n : ℕ}
    (s : CurveLineBundleSpec k C n) :
    s.inv.toLineBundleClass = (s.toLineBundleClass)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← toLineBundleClass_mul]
  have h1 : s.inv.mul s = one n := by
    cases s; simp [inv, mul, one]
  rw [h1, toLineBundleClass_one]

/-- `toLineBundleClass` sends `ofProj i M` to the coordinate pullback `p_i^* M`. -/
@[simp]
lemma toLineBundleClass_ofProj [IsSeparated (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] {n : ℕ}
    (i : Fin n) (M : LineBundleClass C) :
    (ofProj (k := k) i M).toLineBundleClass =
      LineBundleClass.pullback (curvePowerProj k C i) M := by
  simp only [toLineBundleClass, ofProj, zpow_zero, Finset.prod_const_one, mul_one]
  rw [Finset.prod_eq_single i]
  · simp
  · intro r _ hr; simp [hr]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `toLineBundleClass` sends `ofDiag hij m` to `(p_i, p_j)^* 𝒪_{C ×_k C}(Δ_C)^m`. -/
@[simp]
lemma toLineBundleClass_ofDiag [IsSeparated (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] {n : ℕ}
    {i j : Fin n} (hij : i < j) (m : ℤ) :
    (ofDiag (k := k) (C := C) hij m).toLineBundleClass =
      (LineBundleClass.pullback (curvePowerPair k C i j) (diagCLineBundleClass k C)) ^ m := by
  simp only [toLineBundleClass, ofDiag, LineBundleClass.pullback_one,
    Finset.prod_const_one, one_mul]
  rw [Finset.prod_eq_single (i, j)]
  · simp
  · intro p _ hp
    have hne : ¬ (p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
    simp [hne]
  · intro hmem; exact absurd ((mem_diagPairs (p := (i, j))).mpr hij) hmem

/-- The trivial line-bundle class on a smooth proper connected curve over `k` has Euler degree
`0`. -/
lemma eulerDegree_one_of_smooth [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [ConnectedSpace C] :
    (1 : LineBundleClass C).eulerDegree k = 0 := by
  have h := LineBundleClass.eulerDegree_mul_of_smooth k (X := C) 1 1
  rw [mul_one] at h
  omega

/-- Taking the inverse line-bundle class negates the Euler degree on a smooth proper connected
curve over `k`. -/
lemma eulerDegree_inv_of_smooth [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [ConnectedSpace C]
    (a : LineBundleClass C) :
    a⁻¹.eulerDegree k = -(a.eulerDegree k) := by
  have h := LineBundleClass.eulerDegree_mul_of_smooth k (X := C) a a⁻¹
  rw [mul_inv_cancel, eulerDegree_one_of_smooth] at h
  omega

/-- Integer powers of a line-bundle class scale the Euler degree multiplicatively on a smooth
proper connected curve over `k`. -/
lemma eulerDegree_zpow_of_smooth [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [ConnectedSpace C]
    (a : LineBundleClass C) (m : ℤ) :
    (a ^ m).eulerDegree k = m * a.eulerDegree k := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, LineBundleClass.eulerDegree_mul_of_smooth, ih]
    ring
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, LineBundleClass.eulerDegree_mul_of_smooth,
      eulerDegree_inv_of_smooth, ih]
    ring

/-- The Euler degree of a finite product of line-bundle classes on a smooth proper connected curve
over `k` equals the sum of their Euler degrees. -/
lemma eulerDegree_finset_prod_of_smooth [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [ConnectedSpace C]
    {ι : Type*} (S : Finset ι) (f : ι → LineBundleClass C) :
    (∏ i ∈ S, f i).eulerDegree k = ∑ i ∈ S, (f i).eulerDegree k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S' hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, LineBundleClass.eulerDegree_mul_of_smooth, ih]

/-- The point line-bundle class `𝒪_C(P)` for a `k`-rational point `P` on a smooth proper connected
curve over `k` has Euler degree `1`. -/
lemma eulerDegree_pointLineBundleClass_of_smooth [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [ConnectedSpace C]
    (P : Spec (.of k) ⟶ C) (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    (pointLineBundleClass k C P hP).eulerDegree k = 1 := by
  rw [pointLineBundleClass_def, eulerDegree_inv_of_smooth, LineBundleClass.eulerDegree_mk,
    Scheme.Hom.eulerDegree_ker_of_smooth P hP]
  norm_num

/-- The trivial specification `one n` maps to `0` in `EvenCohom g n`. -/
@[simp]
lemma toCohom_one (g n : ℕ) : (one (k := k) (C := C) n).toCohom g = 0 := by
  simp [toCohom, one]

/-- `toCohom` is additive with respect to `mul` on a smooth proper connected curve. -/
@[simp]
lemma toCohom_mul [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [ConnectedSpace C]
    (g : ℕ) {n : ℕ} (s₁ s₂ : CurveLineBundleSpec k C n) :
    (s₁.mul s₂).toCohom g = s₁.toCohom g + s₂.toCohom g := by
  simp only [toCohom, mul, LineBundleClass.eulerDegree_mul_of_smooth, Int.cast_add, add_smul,
    Finset.sum_add_distrib]
  abel

/-- `toCohom` sends `inv` to negation on a smooth proper connected curve. -/
@[simp]
lemma toCohom_inv [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [ConnectedSpace C]
    (g : ℕ) {n : ℕ} (s : CurveLineBundleSpec k C n) :
    s.inv.toCohom g = -(s.toCohom g) := by
  simp only [toCohom, inv, eulerDegree_inv_of_smooth, Int.cast_neg, neg_smul,
    Finset.sum_neg_distrib, neg_add]

/-- `toCohom` sends `ofProj i M` to `deg_k(M) • xClass i`. -/
@[simp]
lemma toCohom_ofProj (g : ℕ) {n : ℕ} (i : Fin n) (M : LineBundleClass C) :
    (ofProj (k := k) i M).toCohom g = (M.eulerDegree k : ℚ) • xClass i := by
  simp only [toCohom, ofProj, Int.cast_zero, zero_smul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hr; simp [hr]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `toCohom` sends `ofDiag hij m` to `m • diagClass i j` on a smooth proper connected curve. -/
@[simp]
lemma toCohom_ofDiag [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [ConnectedSpace C]
    (g : ℕ) {n : ℕ} {i j : Fin n} (hij : i < j) (m : ℤ) :
    (ofDiag (k := k) (C := C) hij m).toCohom g = (m : ℚ) • diagClass i j := by
  simp only [toCohom, ofDiag, eulerDegree_one_of_smooth, Int.cast_zero, zero_smul,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hp
    have hne : ¬ (p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
    simp [hne]
  · intro hmem; exact absurd ((mem_diagPairs (p := (i, j))).mpr hij) hmem

/-- Specification obtained by restricting along `insertPoint i P hP : C^n ⟶ C^{n+1}`. -/
def resPointSpec [IsSeparated (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] {n : ℕ} (i : Fin (n + 1))
    (P : Spec (.of k) ⟶ C) (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (s : CurveLineBundleSpec k C (n + 1)) : CurveLineBundleSpec k C n where
  L a := s.L (i.succAbove a) *
    (pointLineBundleClass k C P hP) ^
      ((if i < i.succAbove a then s.d i (i.succAbove a) else 0) +
       (if i.succAbove a < i then s.d (i.succAbove a) i else 0))
  d a b := s.d (i.succAbove a) (i.succAbove b)

/-- Specification obtained by restricting along `diagEmbed hij : C^n ⟶ C^{n+1}`. -/
def resDiagSpec [IsSeparated (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] {n : ℕ} {i j : Fin (n + 1)} (hij : i < j)
    (s : CurveLineBundleSpec k C (n + 1)) : CurveLineBundleSpec k C n where
  L a := (∏ r ∈ Finset.univ.filter (fun r ↦ contractIdx hij r = a), s.L r) *
    (if a = leftIdx hij then
      (LineBundleClass.pullback (diagC k C) (diagCLineBundleClass k C)) ^ s.d i j
    else 1)
  d a b := ∑ p ∈ (diagPairs (n + 1)).filter (fun p ↦
      (contractIdx hij p.1 = a ∧ contractIdx hij p.2 = b) ∨
      (contractIdx hij p.1 = b ∧ contractIdx hij p.2 = a)),
    s.d p.1 p.2

private lemma pullback_specField_eq_one {T : Scheme.{u}} (f : T ⟶ Spec (.of k))
    (M : LineBundleClass (Spec (.of k))) : LineBundleClass.pullback f M = 1 := by
  rw [Subsingleton.elim M 1, LineBundleClass.pullback_one]

/-- Pullback of `s.toLineBundleClass` along `insertPoint i P hP` equals
`(s.resPointSpec i P hP).toLineBundleClass`. -/
theorem pullback_insertPoint_toLineBundleClass [IsSeparated (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] {n : ℕ} (i : Fin (n + 1))
    (P : Spec (.of k) ⟶ C) (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (s : CurveLineBundleSpec k C (n + 1)) :
    LineBundleClass.pullback (insertPoint k C i P hP) s.toLineBundleClass =
      (s.resPointSpec i P hP).toLineBundleClass := by
  let ι := insertPoint k C i P hP
  change LineBundleClass.pullback ι s.toLineBundleClass = (s.resPointSpec i P hP).toLineBundleClass
  simp only [toLineBundleClass, resPointSpec, LineBundleClass.pullback_mul, pullback_prod,
    pullback_zpow, LineBundleClass.pullback_comp]
  -- Split the first product over `Fin (n + 1)` at `i`.
  have hL : (∏ r : Fin (n + 1), LineBundleClass.pullback (ι ≫ curvePowerProj k C r) (s.L r)) =
      ∏ a : Fin n, LineBundleClass.pullback (curvePowerProj k C a) (s.L (i.succAbove a)) := by
    rw [Fin.prod_univ_succAbove _ i]
    have hself : LineBundleClass.pullback (ι ≫ curvePowerProj k C i) (s.L i) = 1 := by
      rw [insertPoint_proj_self, ← LineBundleClass.pullback_comp]
      exact pullback_specField_eq_one _ _
    rw [hself, one_mul]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [insertPoint_proj_succAbove]
  -- Partition `diagPairs (n + 1)` into: `p.1 = i`, `p.2 = i`, and `p.1 ≠ i ∧ p.2 ≠ i`.
  let S1 := (diagPairs (n + 1)).filter fun p ↦ p.1 = i
  let S2 := (diagPairs (n + 1)).filter fun p ↦ p.2 = i
  let S3 := (diagPairs (n + 1)).filter fun p ↦ p.1 ≠ i ∧ p.2 ≠ i
  have hpart : diagPairs (n + 1) = S1 ∪ S2 ∪ S3 := by
    ext p
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, mem_diagPairs]
    constructor
    · intro hlt
      by_cases h1 : p.1 = i
      · exact Or.inl (Or.inl ⟨hlt, h1⟩)
      · by_cases h2 : p.2 = i
        · exact Or.inl (Or.inr ⟨hlt, h2⟩)
        · exact Or.inr ⟨hlt, h1, h2⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [S1, S2, Finset.mem_filter, mem_diagPairs] at h1 h2
    exact ne_of_lt h1.1 (h1.2.trans h2.2.symm)
  have hdisj123 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun p h12 h3 ↦ by
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter] at h12 h3
    rcases h12 with ⟨_, h⟩ | ⟨_, h⟩
    · exact h3.2.1 h
    · exact h3.2.2 h
  have hS1 : ∏ p ∈ S1, (LineBundleClass.pullback (ι ≫ curvePowerPair k C p.1 p.2)
        (diagCLineBundleClass k C)) ^ s.d p.1 p.2 =
      ∏ a : Fin n, LineBundleClass.pullback (curvePowerProj k C a)
        ((pointLineBundleClass k C P hP) ^
          (if i < i.succAbove a then s.d i (i.succAbove a) else 0)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun a : Fin n ↦ i < i.succAbove a)]
    have htriv : ∏ a ∈ Finset.univ.filter (fun a : Fin n ↦ ¬ i < i.succAbove a),
        LineBundleClass.pullback (curvePowerProj k C a)
          ((pointLineBundleClass k C P hP) ^
            (if i < i.succAbove a then s.d i (i.succAbove a) else 0)) = 1 := by
      refine Finset.prod_eq_one fun a ha ↦ ?_
      simp [(Finset.mem_filter.mp ha).2]
    rw [htriv, mul_one]
    refine Finset.prod_bij (fun p hp ↦ (Fin.exists_succAbove_eq (ne_of_gt (by
        have := Finset.mem_filter.mp hp
        rw [mem_diagPairs] at this
        exact this.2 ▸ this.1))).choose) ?_ ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      rw [mem_diagPairs] at hp'
      have hch := (Fin.exists_succAbove_eq (ne_of_gt (hp'.2 ▸ hp'.1))).choose_spec
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hch]
      exact hp'.2 ▸ hp'.1
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := Finset.mem_filter.mp hp₁
      have h2 := Finset.mem_filter.mp hp₂
      rw [mem_diagPairs] at h1 h2
      have hc1 := (Fin.exists_succAbove_eq (ne_of_gt (h1.2 ▸ h1.1))).choose_spec
      have hc2 := (Fin.exists_succAbove_eq (ne_of_gt (h2.2 ▸ h2.1))).choose_spec
      exact Prod.ext (h1.2.trans h2.2.symm) (hc1.symm.trans ((congrArg i.succAbove heq).trans hc2))
    · intro a ha
      have hlt : i < i.succAbove a := (Finset.mem_filter.mp ha).2
      refine ⟨(i, i.succAbove a), Finset.mem_filter.mpr ⟨mem_diagPairs.mpr hlt, rfl⟩, ?_⟩
      exact i.succAbove_right_injective
        (Fin.exists_succAbove_eq (ne_of_gt hlt)).choose_spec
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      rw [mem_diagPairs] at hp'
      set a := (Fin.exists_succAbove_eq (ne_of_gt (hp'.2 ▸ hp'.1))).choose
      have ha : i.succAbove a = p.2 :=
        (Fin.exists_succAbove_eq (ne_of_gt (hp'.2 ▸ hp'.1))).choose_spec
      have hlt : i < i.succAbove a := by rw [ha, ← hp'.2]; exact hp'.1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), hp'.2, ← ha,
        insertPoint_comp_pair_self_left, ← LineBundleClass.pullback_comp,
        pullback_constLeftSection_diagCLineBundleClass, pullback_zpow]
  have hS2 : ∏ p ∈ S2, (LineBundleClass.pullback (ι ≫ curvePowerPair k C p.1 p.2)
        (diagCLineBundleClass k C)) ^ s.d p.1 p.2 =
      ∏ a : Fin n, LineBundleClass.pullback (curvePowerProj k C a)
        ((pointLineBundleClass k C P hP) ^
          (if i.succAbove a < i then s.d (i.succAbove a) i else 0)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun a : Fin n ↦ i.succAbove a < i)]
    have htriv : ∏ a ∈ Finset.univ.filter (fun a : Fin n ↦ ¬ i.succAbove a < i),
        LineBundleClass.pullback (curvePowerProj k C a)
          ((pointLineBundleClass k C P hP) ^
            (if i.succAbove a < i then s.d (i.succAbove a) i else 0)) = 1 := by
      refine Finset.prod_eq_one fun a ha ↦ ?_
      simp [(Finset.mem_filter.mp ha).2]
    rw [htriv, mul_one]
    refine Finset.prod_bij (fun p hp ↦ (Fin.exists_succAbove_eq (ne_of_lt (by
        have := Finset.mem_filter.mp hp
        rw [mem_diagPairs] at this
        exact this.2 ▸ this.1))).choose) ?_ ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      rw [mem_diagPairs] at hp'
      have hch := (Fin.exists_succAbove_eq (ne_of_lt (hp'.2 ▸ hp'.1))).choose_spec
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hch]
      exact hp'.2 ▸ hp'.1
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := Finset.mem_filter.mp hp₁
      have h2 := Finset.mem_filter.mp hp₂
      rw [mem_diagPairs] at h1 h2
      have hc1 := (Fin.exists_succAbove_eq (ne_of_lt (h1.2 ▸ h1.1))).choose_spec
      have hc2 := (Fin.exists_succAbove_eq (ne_of_lt (h2.2 ▸ h2.1))).choose_spec
      exact Prod.ext (hc1.symm.trans ((congrArg i.succAbove heq).trans hc2)) (h1.2.trans h2.2.symm)
    · intro a ha
      have hlt : i.succAbove a < i := (Finset.mem_filter.mp ha).2
      refine ⟨(i.succAbove a, i), Finset.mem_filter.mpr ⟨mem_diagPairs.mpr hlt, rfl⟩, ?_⟩
      exact i.succAbove_right_injective
        (Fin.exists_succAbove_eq (ne_of_lt hlt)).choose_spec
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      rw [mem_diagPairs] at hp'
      set a := (Fin.exists_succAbove_eq (ne_of_lt (hp'.2 ▸ hp'.1))).choose
      have ha : i.succAbove a = p.1 :=
        (Fin.exists_succAbove_eq (ne_of_lt (hp'.2 ▸ hp'.1))).choose_spec
      have hlt : i.succAbove a < i := by rw [ha, ← hp'.2]; exact hp'.1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), hp'.2, ← ha,
        insertPoint_comp_pair_self_right, ← LineBundleClass.pullback_comp,
        pullback_constRightSection_diagCLineBundleClass, pullback_zpow]
  have hS3 : ∏ p ∈ S3, (LineBundleClass.pullback (ι ≫ curvePowerPair k C p.1 p.2)
        (diagCLineBundleClass k C)) ^ s.d p.1 p.2 =
      ∏ q ∈ diagPairs n, (LineBundleClass.pullback (curvePowerPair k C q.1 q.2)
        (diagCLineBundleClass k C)) ^ s.d (i.succAbove q.1) (i.succAbove q.2) := by
    refine (Finset.prod_bij (fun q _ ↦ (i.succAbove q.1, i.succAbove q.2)) ?_ ?_ ?_ ?_).symm
    · intro q hq
      rw [mem_diagPairs] at hq
      exact Finset.mem_filter.mpr ⟨mem_diagPairs.mpr (i.succAbove_lt_succAbove_iff.mpr hq),
        i.succAbove_ne q.1, i.succAbove_ne q.2⟩
    · intro q₁ _ q₂ _ heq
      exact Prod.ext (i.succAbove_right_injective (congrArg Prod.fst heq))
        (i.succAbove_right_injective (congrArg Prod.snd heq))
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      rw [mem_diagPairs] at hp'
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hp'.2.1
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hp'.2.2
      refine ⟨(a, b),
        mem_diagPairs.mpr (i.succAbove_lt_succAbove_iff.mp (by rw [ha, hb]; exact hp'.1)),
        Prod.ext ha hb⟩
    · intro q _
      rw [insertPoint_comp_pair_succAbove]
  rw [hL, hpart, Finset.prod_union hdisj123, Finset.prod_union hdisj12, hS1, hS2, hS3]
  simp only [zpow_add, pullback_zpow, Finset.prod_mul_distrib]
  ac_rfl

/-- Compatibility of `resPointSpec` with `resPoint` in `EvenCohom g n`. -/
theorem toCohom_resPointSpec [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [ConnectedSpace C]
    (g : ℕ) {n : ℕ} (i : Fin (n + 1)) (P : Spec (.of k) ⟶ C)
    (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) (s : CurveLineBundleSpec k C (n + 1)) :
    (s.resPointSpec i P hP).toCohom g = resPoint i (s.toCohom g) := by
  have hdegP := eulerDegree_pointLineBundleClass_of_smooth P hP
  simp only [toCohom, resPointSpec, map_add, map_sum, ringHom_intCast_smul,
    LineBundleClass.eulerDegree_mul_of_smooth, eulerDegree_zpow_of_smooth, hdegP, mul_one,
    Int.cast_add, add_smul, Finset.sum_add_distrib]
  have hL : ∑ r : Fin (n + 1), ((s.L r).eulerDegree k : ℚ) • resPoint (g := g) i (xClass r) =
      ∑ a : Fin n, ((s.L (i.succAbove a)).eulerDegree k : ℚ) • xClass a := by
    rw [Fin.sum_univ_succAbove _ i, resPoint_xClass_self, smul_zero, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [resPoint_xClass_succAbove]
  let S1 := (diagPairs (n + 1)).filter fun p ↦ p.1 = i
  let S2 := (diagPairs (n + 1)).filter fun p ↦ p.2 = i
  let S3 := (diagPairs (n + 1)).filter fun p ↦ p.1 ≠ i ∧ p.2 ≠ i
  have hpart : diagPairs (n + 1) = S1 ∪ S2 ∪ S3 := by
    ext p
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, mem_diagPairs]
    constructor
    · intro hlt
      by_cases h1 : p.1 = i
      · exact Or.inl (Or.inl ⟨hlt, h1⟩)
      · by_cases h2 : p.2 = i
        · exact Or.inl (Or.inr ⟨hlt, h2⟩)
        · exact Or.inr ⟨hlt, h1, h2⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [S1, S2, Finset.mem_filter, mem_diagPairs] at h1 h2
    exact ne_of_lt h1.1 (h1.2.trans h2.2.symm)
  have hdisj123 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun p h12 h3 ↦ by
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter] at h12 h3
    rcases h12 with ⟨_, h⟩ | ⟨_, h⟩
    · exact h3.2.1 h
    · exact h3.2.2 h
  have hS1 : ∑ p ∈ S1, (s.d p.1 p.2 : ℚ) • resPoint (g := g) i (diagClass p.1 p.2) =
      ∑ a : Fin n, (((if i < i.succAbove a then s.d i (i.succAbove a) else 0) : ℤ) : ℚ) •
        xClass a := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n ↦ i < i.succAbove a)]
    have htriv : ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ ¬ i < i.succAbove a),
        (((if i < i.succAbove a then s.d i (i.succAbove a) else 0) : ℤ) : ℚ) •
          xClass (g := g) a = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      simp [(Finset.mem_filter.mp ha).2]
    rw [htriv, add_zero]
    refine Finset.sum_bij (fun p hp ↦ (Fin.exists_succAbove_eq (ne_of_gt (by
        have := Finset.mem_filter.mp hp
        rw [mem_diagPairs] at this
        exact this.2 ▸ this.1))).choose) ?_ ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      rw [mem_diagPairs] at hp'
      have hch := (Fin.exists_succAbove_eq (ne_of_gt (hp'.2 ▸ hp'.1))).choose_spec
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hch]
      exact hp'.2 ▸ hp'.1
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := Finset.mem_filter.mp hp₁
      have h2 := Finset.mem_filter.mp hp₂
      rw [mem_diagPairs] at h1 h2
      have hc1 := (Fin.exists_succAbove_eq (ne_of_gt (h1.2 ▸ h1.1))).choose_spec
      have hc2 := (Fin.exists_succAbove_eq (ne_of_gt (h2.2 ▸ h2.1))).choose_spec
      exact Prod.ext (h1.2.trans h2.2.symm) (hc1.symm.trans ((congrArg i.succAbove heq).trans hc2))
    · intro a ha
      have hlt : i < i.succAbove a := (Finset.mem_filter.mp ha).2
      refine ⟨(i, i.succAbove a), Finset.mem_filter.mpr ⟨mem_diagPairs.mpr hlt, rfl⟩, ?_⟩
      exact i.succAbove_right_injective
        (Fin.exists_succAbove_eq (ne_of_gt hlt)).choose_spec
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      rw [mem_diagPairs] at hp'
      set a := (Fin.exists_succAbove_eq (ne_of_gt (hp'.2 ▸ hp'.1))).choose
      have ha : i.succAbove a = p.2 :=
        (Fin.exists_succAbove_eq (ne_of_gt (hp'.2 ▸ hp'.1))).choose_spec
      have hlt : i < i.succAbove a := by rw [ha, ← hp'.2]; exact hp'.1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), hp'.2, ← ha, resPoint_diagClass_self_left]
  have hS2 : ∑ p ∈ S2, (s.d p.1 p.2 : ℚ) • resPoint (g := g) i (diagClass p.1 p.2) =
      ∑ a : Fin n, (((if i.succAbove a < i then s.d (i.succAbove a) i else 0) : ℤ) : ℚ) •
        xClass a := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n ↦ i.succAbove a < i)]
    have htriv : ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ ¬ i.succAbove a < i),
        (((if i.succAbove a < i then s.d (i.succAbove a) i else 0) : ℤ) : ℚ) •
          xClass (g := g) a = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      simp [(Finset.mem_filter.mp ha).2]
    rw [htriv, add_zero]
    refine Finset.sum_bij (fun p hp ↦ (Fin.exists_succAbove_eq (ne_of_lt (by
        have := Finset.mem_filter.mp hp
        rw [mem_diagPairs] at this
        exact this.2 ▸ this.1))).choose) ?_ ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      rw [mem_diagPairs] at hp'
      have hch := (Fin.exists_succAbove_eq (ne_of_lt (hp'.2 ▸ hp'.1))).choose_spec
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hch]
      exact hp'.2 ▸ hp'.1
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := Finset.mem_filter.mp hp₁
      have h2 := Finset.mem_filter.mp hp₂
      rw [mem_diagPairs] at h1 h2
      have hc1 := (Fin.exists_succAbove_eq (ne_of_lt (h1.2 ▸ h1.1))).choose_spec
      have hc2 := (Fin.exists_succAbove_eq (ne_of_lt (h2.2 ▸ h2.1))).choose_spec
      exact Prod.ext (hc1.symm.trans ((congrArg i.succAbove heq).trans hc2)) (h1.2.trans h2.2.symm)
    · intro a ha
      have hlt : i.succAbove a < i := (Finset.mem_filter.mp ha).2
      refine ⟨(i.succAbove a, i), Finset.mem_filter.mpr ⟨mem_diagPairs.mpr hlt, rfl⟩, ?_⟩
      exact i.succAbove_right_injective
        (Fin.exists_succAbove_eq (ne_of_lt hlt)).choose_spec
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      rw [mem_diagPairs] at hp'
      set a := (Fin.exists_succAbove_eq (ne_of_lt (hp'.2 ▸ hp'.1))).choose
      have ha : i.succAbove a = p.1 :=
        (Fin.exists_succAbove_eq (ne_of_lt (hp'.2 ▸ hp'.1))).choose_spec
      have hlt : i.succAbove a < i := by rw [ha, ← hp'.2]; exact hp'.1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), hp'.2, ← ha,
        resPoint_diagClass_self_right]
  have hS3 : ∑ p ∈ S3, (s.d p.1 p.2 : ℚ) • resPoint (g := g) i (diagClass p.1 p.2) =
      ∑ q ∈ diagPairs n,
        (s.d (i.succAbove q.1) (i.succAbove q.2) : ℚ) • diagClass q.1 q.2 := by
    refine (Finset.sum_bij (fun q _ ↦ (i.succAbove q.1, i.succAbove q.2)) ?_ ?_ ?_ ?_).symm
    · intro q hq
      rw [mem_diagPairs] at hq
      exact Finset.mem_filter.mpr ⟨mem_diagPairs.mpr (i.succAbove_lt_succAbove_iff.mpr hq),
        i.succAbove_ne q.1, i.succAbove_ne q.2⟩
    · intro q₁ _ q₂ _ heq
      exact Prod.ext (i.succAbove_right_injective (congrArg Prod.fst heq))
        (i.succAbove_right_injective (congrArg Prod.snd heq))
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      rw [mem_diagPairs] at hp'
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hp'.2.1
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hp'.2.2
      refine ⟨(a, b),
        mem_diagPairs.mpr (i.succAbove_lt_succAbove_iff.mp (by rw [ha, hb]; exact hp'.1)),
        Prod.ext ha hb⟩
    · intro q _
      rw [resPoint_diagClass_succAbove]
  rw [hL, hpart, Finset.sum_union hdisj123, Finset.sum_union hdisj12, hS1, hS2, hS3]
  abel

private lemma contractIdx_ne_of_lt_ne {n : ℕ} {i j : Fin (n + 1)} (hij : i < j)
    {r s : Fin (n + 1)} (hrs : r < s) (hne : (r, s) ≠ (i, j)) :
    contractIdx hij r ≠ contractIdx hij s := by
  intro heq
  by_cases hsj : s = j
  · have hrj : r ≠ j := ne_of_lt (hsj ▸ hrs)
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hrj
    rw [hsj, contractIdx_j, ← ha, contractIdx_succAbove] at heq
    have hri : r = i := by rw [← ha, heq, succAbove_leftIdx]
    exact hne (Prod.ext hri hsj)
  · by_cases hrj : r = j
    · obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hsj
      rw [hrj, contractIdx_j, ← hb, contractIdx_succAbove] at heq
      have hsi : s = i := by rw [← hb, ← heq, succAbove_leftIdx]
      exact not_lt_of_gt hij (hsi ▸ hrj ▸ hrs)
    · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hrj
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hsj
      rw [← ha, ← hb, contractIdx_succAbove, contractIdx_succAbove] at heq
      exact ne_of_lt hrs (by rw [← ha, ← hb, heq])

/-- Pullback of `s.toLineBundleClass` along `diagEmbed hij` equals
`(s.resDiagSpec hij).toLineBundleClass`. -/
theorem pullback_diagEmbed_toLineBundleClass [IsSeparated (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] {n : ℕ} {i j : Fin (n + 1)} (hij : i < j)
    (s : CurveLineBundleSpec k C (n + 1)) :
    LineBundleClass.pullback (diagEmbed k C hij) s.toLineBundleClass =
      (s.resDiagSpec hij).toLineBundleClass := by
  let δ := diagEmbed k C hij
  change LineBundleClass.pullback δ s.toLineBundleClass = (s.resDiagSpec hij).toLineBundleClass
  simp only [toLineBundleClass, resDiagSpec, LineBundleClass.pullback_mul, pullback_prod,
    pullback_zpow, LineBundleClass.pullback_comp]
  have hL : (∏ r : Fin (n + 1), LineBundleClass.pullback (δ ≫ curvePowerProj k C r) (s.L r)) =
      ∏ a : Fin n, ∏ r ∈ Finset.univ.filter (fun r ↦ contractIdx hij r = a),
        LineBundleClass.pullback (curvePowerProj k C a) (s.L r) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := contractIdx hij) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun r hr ↦ ?_
    rw [diagEmbed_proj, (Finset.mem_filter.mp hr).2]
  have hself : ∏ a : Fin n, LineBundleClass.pullback (curvePowerProj k C a)
      (if a = leftIdx hij then
        (LineBundleClass.pullback (diagC k C) (diagCLineBundleClass k C)) ^ s.d i j
      else 1) =
      (LineBundleClass.pullback (δ ≫ curvePowerPair k C i j) (diagCLineBundleClass k C)) ^
        s.d i j := by
    rw [Finset.prod_eq_single (leftIdx hij)]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), pullback_zpow, diagEmbed_comp_pair_self,
        LineBundleClass.pullback_comp]
    · intro a _ ha; simp [ha]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let mapPair : Fin (n + 1) × Fin (n + 1) → Fin n × Fin n := fun p ↦
    if contractIdx hij p.1 < contractIdx hij p.2 then
      (contractIdx hij p.1, contractIdx hij p.2)
    else
      (contractIdx hij p.2, contractIdx hij p.1)
  have hD : ∏ p ∈ diagPairs (n + 1),
        (LineBundleClass.pullback (δ ≫ curvePowerPair k C p.1 p.2) (diagCLineBundleClass k C)) ^
          s.d p.1 p.2 =
      ((LineBundleClass.pullback (δ ≫ curvePowerPair k C i j) (diagCLineBundleClass k C)) ^
          s.d i j) *
        ∏ q ∈ diagPairs n,
          (LineBundleClass.pullback (curvePowerPair k C q.1 q.2) (diagCLineBundleClass k C)) ^
            (∑ p ∈ (diagPairs (n + 1)).filter (fun p ↦
              (contractIdx hij p.1 = q.1 ∧ contractIdx hij p.2 = q.2) ∨
              (contractIdx hij p.1 = q.2 ∧ contractIdx hij p.2 = q.1)), s.d p.1 p.2) := by
    rw [← Finset.mul_prod_erase (diagPairs (n + 1)) _ ((mem_diagPairs (p := (i, j))).mpr hij)]
    congr 1
    rw [← Finset.prod_fiberwise_of_maps_to (s := (diagPairs (n + 1)).erase (i, j))
      (t := diagPairs n) (g := mapPair)]
    · refine Finset.prod_congr rfl fun q hq ↦ ?_
      rw [mem_diagPairs] at hq
      have hfilt : ((diagPairs (n + 1)).erase (i, j)).filter (fun p ↦ mapPair p = q) =
          (diagPairs (n + 1)).filter (fun p ↦
            (contractIdx hij p.1 = q.1 ∧ contractIdx hij p.2 = q.2) ∨
            (contractIdx hij p.1 = q.2 ∧ contractIdx hij p.2 = q.1)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_erase, mem_diagPairs]
        constructor
        · rintro ⟨⟨hne, hlt⟩, hmp⟩
          refine ⟨hlt, ?_⟩
          dsimp only [mapPair] at hmp
          split_ifs at hmp with hcmp
          · exact Or.inl ⟨congrArg Prod.fst hmp, congrArg Prod.snd hmp⟩
          · exact Or.inr ⟨congrArg Prod.snd hmp, congrArg Prod.fst hmp⟩
        · rintro ⟨hlt, hdisj⟩
          have hne : p ≠ (i, j) := by
            intro heq
            subst heq
            simp only [contractIdx_i, contractIdx_j] at hdisj
            rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ne_of_lt hq (h1.symm.trans h2)
            · exact ne_of_lt hq (h2.symm.trans h1)
          refine ⟨⟨hne, hlt⟩, ?_⟩
          dsimp only [mapPair]
          rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]
          · rw [h1, h2, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hq))]
      have hzpowSum : ∀ {ι : Type} (S : Finset ι) (a : LineBundleClass (curvePower k C n))
          (f : ι → ℤ), a ^ (∑ x ∈ S, f x) = ∏ x ∈ S, a ^ f x := by
        intro ι S a f
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert x S' hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add, ih]
      rw [hfilt, hzpowSum]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp' := Finset.mem_filter.mp hp
      rw [diagEmbed_comp_pair]
      rcases hp'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, pullback_pair_swap_diagCLineBundleClass]
    · intro p hp
      have hp' := Finset.mem_erase.mp hp
      have hne := contractIdx_ne_of_lt_ne hij (mem_diagPairs.mp hp'.2) hp'.1
      rw [mem_diagPairs]
      dsimp only [mapPair]
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
  rw [hL, hD, ← hself]
  simp only [Finset.prod_mul_distrib]
  ac_rfl

/-- Compatibility of `resDiagSpec` with `resDiag` in `EvenCohom g n` on a regular proper curve
over an algebraically closed field. -/
theorem toCohom_resDiagSpec [IsAlgClosed k] (C : RegularProperCurveCat k) {n : ℕ}
    {i j : Fin (n + 1)} (hij : i < j) (s : CurveLineBundleSpec k C.toScheme (n + 1)) :
    have := smoothOfRelativeDimension_regularProperCurve C
    (s.resDiagSpec hij).toCohom (C.toScheme.genus k) =
      resDiag hij (s.toCohom (C.toScheme.genus k)) := by
  have hSmooth := smoothOfRelativeDimension_regularProperCurve C
  let g := C.toScheme.genus k
  have hcon := eulerDegree_pullback_diagCLineBundleClass k C
  simp only [toCohom, resDiagSpec, map_add, map_sum, ringHom_intCast_smul,
    LineBundleClass.eulerDegree_mul_of_smooth, eulerDegree_finset_prod_of_smooth,
    Int.cast_sum, Finset.sum_smul, Int.cast_add, add_smul, Finset.sum_add_distrib]
  have hL : ∑ r : Fin (n + 1), ((s.L r).eulerDegree k : ℚ) • resDiag (g := g) hij (xClass r) =
      ∑ a : Fin n, ∑ r ∈ Finset.univ.filter (fun r ↦ contractIdx hij r = a),
        ((s.L r).eulerDegree k : ℚ) • xClass a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := contractIdx hij) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
    rw [resDiag_xClass, (Finset.mem_filter.mp hr).2]
  have hself : ∑ a : Fin n,
      (((if a = leftIdx hij then
          (LineBundleClass.pullback (diagC k C.toScheme)
            (diagCLineBundleClass k C.toScheme)) ^ s.d i j
        else 1).eulerDegree k : ℤ) : ℚ) • xClass (g := g) a =
      (s.d i j : ℚ) • resDiag (g := g) hij (diagClass i j) := by
    rw [Finset.sum_eq_single (leftIdx hij)]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), eulerDegree_zpow_of_smooth, hcon,
        resDiag_diagClass_ij, smul_smul]
      congr 1
      push_cast
      ring
    · intro a _ ha
      simp [ha]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let mapPair : Fin (n + 1) × Fin (n + 1) → Fin n × Fin n := fun p ↦
    if contractIdx hij p.1 < contractIdx hij p.2 then
      (contractIdx hij p.1, contractIdx hij p.2)
    else
      (contractIdx hij p.2, contractIdx hij p.1)
  have hD : ∑ p ∈ diagPairs (n + 1),
        (s.d p.1 p.2 : ℚ) • resDiag (g := g) hij (diagClass p.1 p.2) =
      ((s.d i j : ℚ) • resDiag (g := g) hij (diagClass i j)) +
        ∑ q ∈ diagPairs n,
          ((∑ p ∈ (diagPairs (n + 1)).filter (fun p ↦
            (contractIdx hij p.1 = q.1 ∧ contractIdx hij p.2 = q.2) ∨
            (contractIdx hij p.1 = q.2 ∧ contractIdx hij p.2 = q.1)),
              s.d p.1 p.2 : ℤ) : ℚ) •
              diagClass q.1 q.2 := by
    rw [← Finset.add_sum_erase (diagPairs (n + 1)) _ ((mem_diagPairs (p := (i, j))).mpr hij)]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := (diagPairs (n + 1)).erase (i, j))
      (t := diagPairs n) (g := mapPair)]
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [mem_diagPairs] at hq
      have hfilt : ((diagPairs (n + 1)).erase (i, j)).filter (fun p ↦ mapPair p = q) =
          (diagPairs (n + 1)).filter (fun p ↦
            (contractIdx hij p.1 = q.1 ∧ contractIdx hij p.2 = q.2) ∨
            (contractIdx hij p.1 = q.2 ∧ contractIdx hij p.2 = q.1)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_erase, mem_diagPairs]
        constructor
        · rintro ⟨⟨hne, hlt⟩, hmp⟩
          refine ⟨hlt, ?_⟩
          dsimp only [mapPair] at hmp
          split_ifs at hmp with hcmp
          · exact Or.inl ⟨congrArg Prod.fst hmp, congrArg Prod.snd hmp⟩
          · exact Or.inr ⟨congrArg Prod.snd hmp, congrArg Prod.fst hmp⟩
        · rintro ⟨hlt, hdisj⟩
          have hne : p ≠ (i, j) := by
            intro heq
            subst heq
            simp only [contractIdx_i, contractIdx_j] at hdisj
            rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ne_of_lt hq (h1.symm.trans h2)
            · exact ne_of_lt hq (h2.symm.trans h1)
          refine ⟨⟨hne, hlt⟩, ?_⟩
          dsimp only [mapPair]
          rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]
          · rw [h1, h2, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hq))]
      rw [hfilt, Int.cast_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp' := Finset.mem_filter.mp hp
      have hneC : contractIdx hij p.1 ≠ contractIdx hij p.2 := by
        rcases hp'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ne_of_lt hq
        · rw [h1, h2]; exact ne_of_gt hq
      rw [resDiag_diagClass_of_contractIdx_ne hij hneC]
      rcases hp'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, diagClass_symm]
    · intro p hp
      have hp' := Finset.mem_erase.mp hp
      have hne := contractIdx_ne_of_lt_ne hij (mem_diagPairs.mp hp'.2) hp'.1
      rw [mem_diagPairs]
      dsimp only [mapPair]
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
  rw [hL, hD, ← hself]
  simp only [Int.cast_sum, Finset.sum_smul]
  abel

/-- Every `LineBundleClass` on a regular proper curve `C` over an algebraically closed field `k`
is generated by `(pointLineBundleClass k C P hP)⁻¹` under `1`, `*`, and `⁻¹`. -/
theorem lineBundleClass_curve_induction [IsAlgClosed k] (C : RegularProperCurveCat k)
    (P : LineBundleClass C.toScheme → Prop)
    (hone : P 1)
    (hmul : ∀ a b, P a → P b → P (a * b))
    (hinv : ∀ a, P a → P a⁻¹)
    (hpt : ∀ (Q : Spec (.of k) ⟶ C.toScheme)
      (hQ : Q ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))),
      have := smoothOfRelativeDimension_regularProperCurve C
      P (pointLineBundleClass k C.toScheme Q hQ)⁻¹) :
    ∀ a : LineBundleClass C.toScheme, P a := by
  have hSmooth := smoothOfRelativeDimension_regularProperCurve C
  have _ : Smooth (C.toScheme ↘ Spec (.of k)) :=
    SmoothOfRelativeDimension.smooth 1 (C.toScheme ↘ Spec (.of k))
  have _ : IsLocallyNoetherian C.toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (C.toScheme ↘ Spec (.of k))
  have _ : ∀ y : C.toScheme, IsRegularLocalRing (C.toScheme.presheaf.stalk y) :=
    isRegularLocalRing_stalk_of_smooth (C.toScheme ↘ Spec (.of k))
  have _ : IsIntegral C.toScheme := isIntegral_of_connected_of_isRegularLocalRing_stalk C.toScheme
  have _ : ∀ y : CodimensionOnePoint C.toScheme,
      IsDiscreteValuationRing (C.toScheme.presheaf.stalk (y : C.toScheme)) :=
    fun _ ↦ inferInstance
  have hdim : ∀ y : C.toScheme, Order.coheight y ≤ 1 :=
    PaperLib.AlgebraicGeometry.Curves.coheight_le_one C
  intro a
  obtain ⟨D, rfl⟩ := SchemeWeilDivisor.toLineBundleClass_surjective hdim a
  have hPpoint : ∀ x : CodimensionOnePoint C.toScheme,
      P (SchemeWeilDivisor.toLineBundleClass hdim (WeilDivisor.ofPoint x)) := by
    intro x
    have hxClosed : IsClosed ({(x : C.toScheme)} : Set C.toScheme) :=
      TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hdim x.property
    let Q := pointOfClosedPoint (C.toScheme ↘ Spec (.of k)) (x : C.toScheme) hxClosed
    have hQ : Q ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) :=
      pointOfClosedPoint_comp (C.toScheme ↘ Spec (.of k)) (x : C.toScheme) hxClosed
    have _ : IsClosedImmersion Q := Q.isClosedImmersion_of_comp_eq_id hQ
    have hQx : Q (IsLocalRing.closedPoint k) = (x : C.toScheme) :=
      pointOfClosedPoint_apply (C.toScheme ↘ Spec (.of k)) (x : C.toScheme) hxClosed _
    have hIrel := Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension Q hQ
    have hI := hIrel.isEffectiveCartier
    have heIso : hI.toInvertibleSheaf.obj ≅ SchemeWeilDivisor.sheaf (-WeilDivisor.ofPoint x) :=
      eqToIso hI.toInvertibleSheaf_obj ≪≫ Scheme.Hom.kerSheafIsoNegPoint Q hQx.symm hdim
    have hclass : (pointLineBundleClass k C.toScheme Q hQ)⁻¹ =
        SchemeWeilDivisor.toLineBundleClass hdim (-WeilDivisor.ofPoint x) := by
      rw [pointLineBundleClass_def, inv_inv]
      exact ((SchemeWeilDivisor.toLineBundleClass_eq_mk_iff hdim).mpr
        ⟨eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hdim _) ≪≫ heIso.symm⟩).symm
    have hneg : SchemeWeilDivisor.toLineBundleClass hdim (-WeilDivisor.ofPoint x) =
        (SchemeWeilDivisor.toLineBundleClass hdim (WeilDivisor.ofPoint x))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← SchemeWeilDivisor.toLineBundleClass_add, neg_add_cancel,
        SchemeWeilDivisor.toLineBundleClass_zero]
    have hpos : SchemeWeilDivisor.toLineBundleClass hdim (WeilDivisor.ofPoint x) =
        ((pointLineBundleClass k C.toScheme Q hQ)⁻¹)⁻¹ := by
      rw [hclass, hneg, inv_inv]
    rw [hpos]
    exact hinv _ (hpt Q hQ)
  have hPzsmul : ∀ (x : CodimensionOnePoint C.toScheme) (m : ℤ),
      P (SchemeWeilDivisor.toLineBundleClass hdim (m • WeilDivisor.ofPoint x)) := by
    intro x m
    induction m using Int.induction_on with
    | zero => simpa [SchemeWeilDivisor.toLineBundleClass_zero] using hone
    | succ m ih =>
      rw [add_smul, one_smul, SchemeWeilDivisor.toLineBundleClass_add]
      exact hmul _ _ ih (hPpoint x)
    | pred m ih =>
      rw [sub_eq_add_neg, add_smul, neg_one_smul, SchemeWeilDivisor.toLineBundleClass_add]
      have hneg : SchemeWeilDivisor.toLineBundleClass hdim (-WeilDivisor.ofPoint x) =
          (SchemeWeilDivisor.toLineBundleClass hdim (WeilDivisor.ofPoint x))⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← SchemeWeilDivisor.toLineBundleClass_add, neg_add_cancel,
          SchemeWeilDivisor.toLineBundleClass_zero]
      rw [hneg]
      exact hmul _ _ ih (hinv _ (hPpoint x))
  have hFinsupp : ∀ D : SchemeWeilDivisor C.toScheme,
      P (SchemeWeilDivisor.toLineBundleClass hdim D) := by
    intro D
    induction D using Finsupp.induction with
    | zero => simpa [SchemeWeilDivisor.toLineBundleClass_zero] using hone
    | single_add x m D' _ _ ih =>
      rw [SchemeWeilDivisor.toLineBundleClass_add]
      have hsingle : Finsupp.single x m = m • WeilDivisor.ofPoint x := by
        ext y
        change (Finsupp.single x m) y = m * (WeilDivisor.ofPoint x).coeff y
        by_cases hy : y = x
        · subst hy
          rw [Finsupp.single_eq_same, WeilDivisor.coeff_ofPoint_self, mul_one]
        · rw [Finsupp.single_eq_of_ne hy, WeilDivisor.coeff_ofPoint_of_ne hy, mul_zero]
      rw [hsingle]
      exact hmul _ _ (hPzsmul x m) ih
  exact hFinsupp D

/-- Word induction on `CurveLineBundleSpec k C.toScheme n`: any property invariant under specs with
the same `(toLineBundleClass, toCohom)` that holds for `one`, is closed under `mul` and `inv`, and
holds for point-slice ideal generators `ofProj i (pointLineBundleClass Q hQ)⁻¹` and diagonal
ideal generators `ofDiag hij (-1)` holds for EVERY `CurveLineBundleSpec`. -/
theorem curveLineBundleSpec_induction [IsAlgClosed k] (C : RegularProperCurveCat k) {n : ℕ}
    (P : CurveLineBundleSpec k C.toScheme n → Prop)
    (hcongr : ∀ s₁ s₂ : CurveLineBundleSpec k C.toScheme n,
      (have := smoothOfRelativeDimension_regularProperCurve C
       s₁.toLineBundleClass = s₂.toLineBundleClass) →
      s₁.toCohom (C.toScheme.genus k) = s₂.toCohom (C.toScheme.genus k) →
      P s₁ → P s₂)
    (hone : P (one n))
    (hmul : ∀ s₁ s₂, P s₁ → P s₂ → P (s₁.mul s₂))
    (hinv : ∀ s, P s → P s.inv)
    (hpt : ∀ (i : Fin n) (Q : Spec (.of k) ⟶ C.toScheme)
      (hQ : Q ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))),
      have := smoothOfRelativeDimension_regularProperCurve C
      P (ofProj i (pointLineBundleClass k C.toScheme Q hQ)⁻¹))
    (hdiag : ∀ {i j : Fin n} (hij : i < j), P (ofDiag hij (-1))) :
    ∀ s : CurveLineBundleSpec k C.toScheme n, P s := by
  have hSmooth := smoothOfRelativeDimension_regularProperCurve C
  have hLgen : ∀ (i : Fin n) (M : LineBundleClass C.toScheme), P (ofProj i M) := by
    intro i
    refine lineBundleClass_curve_induction C (fun M ↦ P (ofProj i M)) ?_ ?_ ?_ (hpt i)
    · refine hcongr (one n) (ofProj i 1) ?_ ?_ hone
      · simp
      · simp
    · intro a b ha hb
      refine hcongr ((ofProj i a).mul (ofProj i b)) (ofProj i (a * b)) ?_ ?_ (hmul _ _ ha hb)
      · simp
      · simp [LineBundleClass.eulerDegree_mul_of_smooth, add_smul]
    · intro a ha
      refine hcongr (ofProj i a).inv (ofProj i a⁻¹) ?_ ?_ (hinv _ ha)
      · simp
      · simp [eulerDegree_inv_of_smooth]
  have hDgen : ∀ {i j : Fin n} (hij : i < j) (m : ℤ), P (ofDiag hij m) := by
    intro i j hij m
    have hD1 : P (ofDiag hij 1) := by
      refine hcongr (ofDiag hij (-1)).inv (ofDiag hij 1) ?_ ?_ (hinv _ (hdiag hij))
      · simp
      · simp
    induction m using Int.induction_on with
    | zero =>
      refine hcongr (one n) (ofDiag hij 0) ?_ ?_ hone <;> simp
    | succ m ih =>
      refine hcongr ((ofDiag hij m).mul (ofDiag hij 1)) (ofDiag hij (m + 1)) ?_ ?_
        (hmul _ _ ih hD1)
      · simp [zpow_add]
      · simp [add_smul]
    | pred m ih =>
      refine hcongr ((ofDiag hij (-↑m)).mul (ofDiag hij (-1))) (ofDiag hij (-↑m - 1)) ?_ ?_
        (hmul _ _ ih (hdiag hij))
      · simp [sub_eq_add_neg, zpow_add]
      · simp [sub_eq_add_neg, add_smul]
  intro s
  -- Build `s` as a finite product of `ofProj i (s.L i)` and `ofDiag p (s.d p.1 p.2)`.
  have hprod : ∀ (ι : Type) (S : Finset ι) (f : ι → CurveLineBundleSpec k C.toScheme n),
      (∀ a ∈ S, P (f a)) →
      ∃ t : CurveLineBundleSpec k C.toScheme n, P t ∧
        t.toLineBundleClass = ∏ a ∈ S, (f a).toLineBundleClass ∧
        t.toCohom (C.toScheme.genus k) = ∑ a ∈ S, (f a).toCohom (C.toScheme.genus k) := by
    intro ι S f hf
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨one n, hone, by simp, by simp⟩
    | insert a S' ha ih =>
      obtain ⟨t', ht', ht'L, ht'C⟩ := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
      refine ⟨(f a).mul t', hmul _ _ (hf a (Finset.mem_insert_self a S')) ht', ?_, ?_⟩
      · rw [toLineBundleClass_mul, ht'L, Finset.prod_insert ha]
      · rw [toCohom_mul, ht'C, Finset.sum_insert ha]
  obtain ⟨tL, htL, htLL, htLC⟩ := hprod (Fin n) Finset.univ
    (fun i : Fin n ↦ ofProj i (s.L i)) (fun i _ ↦ hLgen i (s.L i))
  obtain ⟨tD, htD, htDL, htDC⟩ := hprod (Fin n × Fin n) (diagPairs n)
    (fun p : Fin n × Fin n ↦
      if h : p.1 < p.2 then ofDiag h (s.d p.1 p.2) else one n)
    (fun p hp ↦ by
      simp only [mem_diagPairs.mp hp, ↓reduceDIte]
      exact hDgen (mem_diagPairs.mp hp) (s.d p.1 p.2))
  refine hcongr (tL.mul tD) s ?_ ?_ (hmul tL tD htL htD)
  · dsimp only
    rw [toLineBundleClass_mul, htLL, htDL, toLineBundleClass]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ toLineBundleClass_ofProj i (s.L i)
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      simp only [mem_diagPairs.mp hp, ↓reduceDIte, toLineBundleClass_ofDiag]
  · rw [toCohom_mul, htLC, htDC, toCohom]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ toCohom_ofProj _ i (s.L i)
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [mem_diagPairs.mp hp, ↓reduceDIte, toCohom_ofDiag]

end CurveLineBundleSpec

end LineBundleSpec

end

end AlgebraicGeometry.BrillNoetherModuli.CurvePowerEuler
