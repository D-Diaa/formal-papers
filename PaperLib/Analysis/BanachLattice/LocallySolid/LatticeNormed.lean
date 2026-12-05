module

public import PaperLib.Algebra.VectorLattice.OrthogonallyAdditive
public import PaperLib.Algebra.VectorLattice.UnboundedOrderConvergence
public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Lattice-Normed Spaces and Lattice-Normed Vector Lattices

Vector-valued norms (`PaperLib.VectorLatticeNorm`), lattice-normed spaces (LNS), lattice-normed
vector lattices (LNVL, `PaperLib.LatticeNorm`), $p$-boundedness, $p$-convergence, $p$-completeness,
unbounded $p$-convergence ($up$-convergence), mixed-normed spaces (`PaperLib.MixedNormedSpace`),
canonical constructions (`PaperLib.LatticeNorm.abs`, `PaperLib.LatticeNorm.ofNorm`,
`PaperLib.LatticeNorm.dualBall`), and Dedekind-completion extension
(`PaperLib.LatticeNorm.extendOfOrderCompletion`). All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.VectorLatticeNorm`, `PaperLib.VectorLatticeNorm.IsDecomposable`,
  `PaperLib.VectorLatticeNorm.abs_sub_map_le`
- `PaperLib.LatticeNorm`, `PaperLib.LatticeNorm.map_abs`,
  `PaperLib.LatticeNorm.map_sup_sub_sup_le`, `PaperLib.LatticeNorm.map_inf_sub_inf_le`,
  `PaperLib.LatticeNorm.map_posPart_sub_posPart_le`,
  `PaperLib.LatticeNorm.map_negPart_sub_negPart_le`, `PaperLib.LatticeNorm.restrict`
- `PaperLib.VectorLatticeNorm.IsPBounded`,
  `PaperLib.VectorLatticeNorm.isPBounded_iff_isOrderBoundedSet_image`,
  `PaperLib.VectorLatticeNorm.PTendsto`, `PaperLib.VectorLatticeNorm.IsPCauchy`,
  `PaperLib.VectorLatticeNorm.IsPComplete`,
  `PaperLib.VectorLatticeNorm.IsPComplete.exists_pTendsto`,
  `PaperLib.VectorLatticeNorm.IsSeqPComplete`, `PaperLib.LatticeNorm.IsOPContinuous`,
  `PaperLib.LatticeNorm.UPTendsto`, `PaperLib.VectorLatticeNorm.PTendsto.upTendsto`
- `PaperLib.MixedNormedSpace`, `PaperLib.MixedNormedSpace.instNormedAddCommGroup`,
  `PaperLib.MixedNormedSpace.instNormedSpace`, `PaperLib.MixedNormedSpace.instHasSolidNorm`
- `PaperLib.LatticeNorm.abs`, `PaperLib.LatticeNorm.isDecomposable_abs`,
  `PaperLib.LatticeNorm.ofNorm`, `PaperLib.DualUnitBall`, `PaperLib.LatticeNorm.dualBall`,
  `PaperLib.LatticeNorm.extendOfOrderCompletion`,
  `PaperLib.LatticeNorm.extendOfOrderCompletion_apply_coe`

## References

- A. Aydın, E. Emelyanov, N. Erkurşun-Özcan, M. Marabeh, *Unbounded $p$-Convergence in
  Lattice-Normed Vector Lattices*, Siberian Advances in Mathematics 29 (2019), no. 3, 164–182,
  DOI:10.3103/s1055134419030027.
- A. G. Kusraev, *Dominated Operators*, Springer, 2000, DOI:10.1007/978-94-015-9349-6.
- P. Meyer-Nieberg, *Banach Lattices*, Springer, 1991, DOI:10.1007/978-3-642-76724-1.
- C. D. Aliprantis, O. Burkinshaw, *Positive Operators*, Springer, 2006,
  DOI:10.1007/978-1-4020-5008-4.
- H. H. Schaefer, *Banach Lattices and Positive Operators*, Springer, 1974,
  DOI:10.1007/978-3-642-65970-6.
-/

public section

open Filter Metric Set
open scoped BoundedContinuousFunction

namespace PaperLib

/-! ### Section 1: Vector Norms and Lattice-Normed Spaces -/

/-- An `E`-valued *vector norm* on a real vector space `X`, turning `(X, p, E)` into an LNS. -/
structure VectorLatticeNorm (X E : Type*) [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [Module ℝ E] where
  /-- Underlying vector-valued norm map `X → E`. -/ toFun : X → E
  /-- Nonnegativity `0 ≤ p x`. -/ apply_nonneg' : ∀ x : X, 0 ≤ toFun x
  /-- Definiteness `p x = 0 ↔ x = 0`. -/ eq_zero_iff' : ∀ x : X, toFun x = 0 ↔ x = 0
  /-- Absolute homogeneity `p (c • x) = |c| • p x`. -/
  map_smul' : ∀ (c : ℝ) (x : X), toFun (c • x) = |c| • toFun x
  /-- Subadditivity `p (x + y) ≤ p x + p y`. -/
  map_add_le' : ∀ x y : X, toFun (x + y) ≤ toFun x + toFun y

namespace VectorLatticeNorm
section BasicAPI
variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Lattice E] [Module ℝ E]
instance instFunLike : FunLike (VectorLatticeNorm X E) X E where
  coe := toFun
  coe_injective p q h := by cases p; cases q; congr

@[ext] theorem ext {p q : VectorLatticeNorm X E} (h : ∀ x : X, p x = q x) : p = q :=
  DFunLike.ext p q h

@[simp, grind =] lemma toFun_eq_coe (p : VectorLatticeNorm X E) : p.toFun = p := rfl

@[simp, grind =] lemma coe_mk (f : X → E) (h₁ h₂ h₃ h₄) : ⇑(mk f h₁ h₂ h₃ h₄) = f := rfl

/-- Nonnegativity of a vector norm: `0 ≤ p x`. -/
theorem apply_nonneg (p : VectorLatticeNorm X E) (x : X) : 0 ≤ p x := p.apply_nonneg' x

@[simp, grind =] theorem map_eq_zero_iff (p : VectorLatticeNorm X E) {x : X} : p x = 0 ↔ x = 0 :=
  p.eq_zero_iff' x

@[simp, grind =] theorem map_zero (p : VectorLatticeNorm X E) : p 0 = 0 := p.map_eq_zero_iff.mpr rfl

/-- Strict positivity characterization `0 < p x ↔ x ≠ 0`. -/
theorem apply_pos_iff (p : VectorLatticeNorm X E) {x : X} : 0 < p x ↔ x ≠ 0 :=
  ⟨fun h hx ↦ h.ne' (hx ▸ p.map_zero),
    fun h ↦ lt_of_le_of_ne (p.apply_nonneg x) (Ne.symm (mt p.map_eq_zero_iff.mp h))⟩

@[simp, grind =] theorem map_smul (p : VectorLatticeNorm X E) (c : ℝ) (x : X) : p (c • x) = |c| • p
  x :=
  p.map_smul' c x

@[simp, grind =] theorem map_neg (p : VectorLatticeNorm X E) (x : X) : p (-x) = p x := by
  simpa [neg_one_smul] using p.map_smul (-1) x

/-- Triangle inequality `p (x + y) ≤ p x + p y`. -/
theorem map_add_le (p : VectorLatticeNorm X E) (x y : X) : p (x + y) ≤ p x + p y :=
  p.map_add_le' x y

/-- Triangle inequality for subtraction: `p (x - y) ≤ p x + p y`. -/
theorem map_sub_le (p : VectorLatticeNorm X E) (x y : X) : p (x - y) ≤ p x + p y := by
  rw [sub_eq_add_neg, ← p.map_neg y]; exact p.map_add_le x (-y)

/-- Symmetry of vector-norm distance: `p (x - y) = p (y - x)`. -/
theorem map_sub_comm (p : VectorLatticeNorm X E) (x y : X) : p (x - y) = p (y - x) := by
  rw [← neg_sub y x, p.map_neg]

/-- Reverse triangle inequality in the lattice codomain: `|p x - p y| ≤ p (x - y)`. -/
theorem abs_sub_map_le [IsOrderedAddMonoid E] (p : VectorLatticeNorm X E) (x y : X) :
    |p x - p y| ≤ p (x - y) := by
  refine abs_le'.mpr ⟨sub_le_iff_le_add.mpr ?_, ?_⟩
  · simpa only [sub_add_cancel] using p.map_add_le (x - y) y
  · rw [neg_sub]; refine sub_le_iff_le_add.mpr ?_
    rw [p.map_sub_comm x y]; simpa only [sub_add_cancel] using p.map_add_le (y - x) x

@[simp] theorem map_nsmul (p : VectorLatticeNorm X E) (n : ℕ) (x : X) : p (n • x) = n • p x := by
  have h1 : ((n : ℝ) • x) = n • x := Nat.cast_smul_eq_nsmul ℝ n x
  have h2 : ((n : ℝ) • p x) = n • p x := Nat.cast_smul_eq_nsmul ℝ n (p x)
  rw [← h1, p.map_smul, abs_of_nonneg (Nat.cast_nonneg n), h2]

/-- Finite-sum triangle inequality `p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i)`. -/
theorem map_sum_le [IsOrderedAddMonoid E] {ι : Type*} (p : VectorLatticeNorm X E) (s : Finset ι)
    (f : ι → X) : p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (p.map_add_le (f i) (∑ j ∈ s, f j)).trans (add_le_add le_rfl ih)

/-- A vector norm `p : VectorLatticeNorm X E` is *decomposable* if `p x = e₁ + e₂` with `e₁, e₂ ≥ 0`
splits `x = x₁ + x₂` with `p x₁ = e₁` and `p x₂ = e₂`. -/
@[expose] def IsDecomposable (p : VectorLatticeNorm X E) : Prop :=
  ∀ ⦃x : X⦄ ⦃e₁ e₂ : E⦄, 0 ≤ e₁ → 0 ≤ e₂ → p x = e₁ + e₂ →
    ∃ x₁ x₂ : X, x = x₁ + x₂ ∧ p x₁ = e₁ ∧ p x₂ = e₂

lemma isDecomposable_def (p : VectorLatticeNorm X E) :
    p.IsDecomposable = (∀ ⦃x : X⦄ ⦃e₁ e₂ : E⦄, 0 ≤ e₁ → 0 ≤ e₂ → p x = e₁ + e₂ →
      ∃ x₁ x₂ : X, x = x₁ + x₂ ∧ p x₁ = e₁ ∧ p x₂ = e₂) := rfl

@[grind =] lemma isDecomposable_iff {p : VectorLatticeNorm X E} :
    p.IsDecomposable ↔ ∀ ⦃x : X⦄ ⦃e₁ e₂ : E⦄, 0 ≤ e₁ → 0 ≤ e₂ → p x = e₁ + e₂ →
      ∃ x₁ x₂ : X, x = x₁ + x₂ ∧ p x₁ = e₁ ∧ p x₂ = e₂ := Iff.rfl
end BasicAPI
end VectorLatticeNorm

/-! ### Section 2: Lattice Norms and Lattice-Normed Vector Lattices -/

/-- An `E`-valued *lattice norm* on a real vector lattice `X`: a monotone vector norm
(`|x| ≤ |y| → p x ≤ p y`), turning `(X, p, E)` into an LNVL. -/
structure LatticeNorm (X E : Type*) [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [Module ℝ E] extends VectorLatticeNorm X E where
  /-- Modulus monotonicity: `|x| ≤ |y| → p x ≤ p y`. -/
  mono_abs' : ∀ ⦃x y : X⦄, |x| ≤ |y| → toFun x ≤ toFun y

namespace LatticeNorm
section BasicAPI
variable {X E : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
  [AddCommGroup E] [Lattice E] [Module ℝ E]
instance instFunLike : FunLike (LatticeNorm X E) X E where
  coe p := p.toFun
  coe_injective p q h := by cases p; cases q; congr; exact DFunLike.coe_injective h

instance instCoeOut : CoeOut (LatticeNorm X E) (VectorLatticeNorm X E) :=
  ⟨LatticeNorm.toVectorLatticeNorm⟩

@[ext] theorem ext {p q : LatticeNorm X E} (h : ∀ x : X, p x = q x) : p = q := DFunLike.ext p q h

@[simp, grind =] lemma toVectorLatticeNorm_apply (p : LatticeNorm X E) (x : X) :
    p.toVectorLatticeNorm x = p x := rfl

@[simp, grind =] lemma coe_mk (q : VectorLatticeNorm X E) (h) : ⇑(mk q h) = q := rfl

/-- Nonnegativity of a lattice norm: `0 ≤ p x`. -/
theorem apply_nonneg (p : LatticeNorm X E) (x : X) : 0 ≤ p x := p.toVectorLatticeNorm.apply_nonneg x

@[simp, grind =] theorem map_eq_zero_iff (p : LatticeNorm X E) {x : X} : p x = 0 ↔ x = 0 :=
  p.toVectorLatticeNorm.map_eq_zero_iff

@[simp, grind =] theorem map_zero (p : LatticeNorm X E) : p 0 = 0 := p.toVectorLatticeNorm.map_zero

/-- Strict positivity characterization `0 < p x ↔ x ≠ 0`. -/
theorem apply_pos_iff (p : LatticeNorm X E) {x : X} : 0 < p x ↔ x ≠ 0 :=
  p.toVectorLatticeNorm.apply_pos_iff

@[simp, grind =] theorem map_smul (p : LatticeNorm X E) (c : ℝ) (x : X) : p (c • x) = |c| • p x :=
  p.toVectorLatticeNorm.map_smul c x

@[simp, grind =] theorem map_neg (p : LatticeNorm X E) (x : X) : p (-x) = p x :=
  p.toVectorLatticeNorm.map_neg x

/-- Triangle inequality `p (x + y) ≤ p x + p y`. -/
theorem map_add_le (p : LatticeNorm X E) (x y : X) : p (x + y) ≤ p x + p y :=
  p.toVectorLatticeNorm.map_add_le x y

/-- Triangle inequality for subtraction: `p (x - y) ≤ p x + p y`. -/
theorem map_sub_le (p : LatticeNorm X E) (x y : X) : p (x - y) ≤ p x + p y :=
  p.toVectorLatticeNorm.map_sub_le x y

/-- Symmetry of lattice-norm distance: `p (x - y) = p (y - x)`. -/
theorem map_sub_comm (p : LatticeNorm X E) (x y : X) : p (x - y) = p (y - x) :=
  p.toVectorLatticeNorm.map_sub_comm x y

/-- Reverse triangle inequality `|p x - p y| ≤ p (x - y)`. -/
theorem abs_sub_map_le [IsOrderedAddMonoid E] (p : LatticeNorm X E) (x y : X) :
    |p x - p y| ≤ p (x - y) := p.toVectorLatticeNorm.abs_sub_map_le x y

/-- Modulus monotonicity `|x| ≤ |y| → p x ≤ p y`. -/
theorem mono_abs (p : LatticeNorm X E) {x y : X} (h : |x| ≤ |y|) : p x ≤ p y := p.mono_abs' h

section OrderedLatticeOps
variable [IsOrderedAddMonoid X]
/-- Order monotonicity on the positive cone: `0 ≤ x → x ≤ y → p x ≤ p y`. -/
theorem mono_of_nonneg (p : LatticeNorm X E) {x y : X} (hx : 0 ≤ x) (hxy : x ≤ y) :
    p x ≤ p y := p.mono_abs (abs_le_abs_of_nonneg hx hxy)

@[simp, grind =] theorem map_abs (p : LatticeNorm X E) (x : X) : p |x| = p x :=
  le_antisymm (p.mono_abs (abs_abs x).le) (p.mono_abs (abs_abs x).ge)

/-- Contraction on positive parts: `p x⁺ ≤ p x`. -/
theorem map_posPart_le (p : LatticeNorm X E) (x : X) : p x⁺ ≤ p x :=
  p.mono_abs <| by
    rw [abs_of_nonneg (posPart_nonneg x), posPart_def]; exact sup_le (le_abs_self x) (abs_nonneg x)

/-- Contraction on negative parts: `p x⁻ ≤ p x`. -/
theorem map_negPart_le (p : LatticeNorm X E) (x : X) : p x⁻ ≤ p x :=
  (posPart_neg x ▸ p.map_posPart_le (-x)).trans_eq (p.map_neg x)

/-- Birkhoff-Lipschitz bound for positive parts: `p (x⁺ - y⁺) ≤ p (x - y)`. -/
theorem map_posPart_sub_posPart_le (p : LatticeNorm X E) (x y : X) : p (x⁺ - y⁺) ≤ p (x - y) :=
  p.mono_abs <| by simpa only [posPart_def] using abs_sup_sub_sup_le_abs x y 0

/-- Birkhoff-Lipschitz bound for negative parts: `p (x⁻ - y⁻) ≤ p (x - y)`. -/
theorem map_negPart_sub_negPart_le (p : LatticeNorm X E) (x y : X) : p (x⁻ - y⁻) ≤ p (x - y) := by
  have h1 : x⁻ - y⁻ = (-x)⁺ - (-y)⁺ := by rw [posPart_neg, posPart_neg]
  have h2 : (-x) - (-y) = -(x - y) := by abel
  rw [h1]; exact (p.map_posPart_sub_posPart_le (-x) (-y)).trans_eq (by rw [h2, p.map_neg])

/-- Birkhoff-Lipschitz bound for suprema: `p (x ⊔ y - x' ⊔ y') ≤ p (x - x') + p (y - y')`. -/
theorem map_sup_sub_sup_le (p : LatticeNorm X E) (x y x' y' : X) :
    p (x ⊔ y - x' ⊔ y') ≤ p (x - x') + p (y - y') := by
  have habs0 : |x - x'| + |y - y'| = |(|x - x'| + |y - y'|)| :=
    (abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).symm
  have habs : |(x ⊔ y) - (x' ⊔ y')| ≤ |(|x - x'| + |y - y'|)| := habs0 ▸
    calc |(x ⊔ y) - (x' ⊔ y')|
        = |((x ⊔ y) - (x' ⊔ y)) + ((x' ⊔ y) - (x' ⊔ y'))| := by abel_nf
      _ ≤ |(x ⊔ y) - (x' ⊔ y)| + |(x' ⊔ y) - (x' ⊔ y')| := abs_add_le _ _
      _ ≤ |x - x'| + |y - y'| := add_le_add (abs_sup_sub_sup_le_abs x x' y)
          (by simpa only [sup_comm] using abs_sup_sub_sup_le_abs y y' x')
  calc p (x ⊔ y - x' ⊔ y') ≤ p (|x - x'| + |y - y'|) := p.mono_abs habs
    _ ≤ p |x - x'| + p |y - y'| := p.map_add_le _ _
    _ = p (x - x') + p (y - y') := by rw [p.map_abs, p.map_abs]

/-- Birkhoff-Lipschitz bound for infima: `p (x ⊓ y - x' ⊓ y') ≤ p (x - x') + p (y - y')`. -/
theorem map_inf_sub_inf_le (p : LatticeNorm X E) (x y x' y' : X) :
    p (x ⊓ y - x' ⊓ y') ≤ p (x - x') + p (y - y') := by
  have heq : x ⊓ y - x' ⊓ y' = -((-x ⊔ -y) - (-x' ⊔ -y')) := by rw [← neg_inf, ← neg_inf]; abel
  rw [heq, p.map_neg]; refine (p.map_sup_sub_sup_le (-x) (-y) (-x') (-y')).trans_eq ?_
  rw [show -x - -x' = -(x - x') by abel, show -y - -y' = -(y - y') by abel, p.map_neg, p.map_neg]
end OrderedLatticeOps

/-- Restriction of a lattice norm `p : LatticeNorm X E` to a Riesz subspace `Y`. -/
@[expose]
def restrict (p : LatticeNorm X E) (Y : VectorLattice.VectorSublattice X) : LatticeNorm ↥Y E where
  toFun y := p y.1
  apply_nonneg' y := p.apply_nonneg y.1
  eq_zero_iff' y := p.map_eq_zero_iff.trans ZeroMemClass.coe_eq_zero
  map_smul' c y := p.map_smul c y.1
  map_add_le' y₁ y₂ := p.map_add_le y₁.1 y₂.1
  mono_abs' _ _ h := p.mono_abs (by exact VectorLattice.VectorSublattice.coe_le_coe.mpr h)

@[simp, grind =] theorem restrict_apply (p : LatticeNorm X E) (Y : VectorLattice.VectorSublattice X)
    (y : ↥Y) : p.restrict Y y = p y.1 := rfl
end BasicAPI
end LatticeNorm

/-! ### Section 3: $p$-Boundedness, $p$-Convergence, $p$-Completeness, and $up$-Convergence -/

namespace VectorLatticeNorm
section PBounded
variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Lattice E] [Module ℝ E]
/-- A subset `A : Set X` is *$p$-bounded* if `p '' A` is bounded above by some `e : E`. -/
@[expose] def IsPBounded (p : VectorLatticeNorm X E) (A : Set X) : Prop := ∃ e : E, ∀ x ∈ A, p x ≤ e

lemma isPBounded_def (p : VectorLatticeNorm X E) (A : Set X) :
    p.IsPBounded A = (∃ e : E, ∀ x ∈ A, p x ≤ e) := rfl

@[grind =] lemma isPBounded_iff {p : VectorLatticeNorm X E} {A : Set X} :
    p.IsPBounded A ↔ ∃ e : E, ∀ x ∈ A, p x ≤ e := Iff.rfl

/-- `A` is $p$-bounded if and only if its image `p '' A` is order bounded in `E`. -/
theorem isPBounded_iff_isOrderBoundedSet_image (p : VectorLatticeNorm X E) (A : Set X) :
    p.IsPBounded A ↔ VectorLattice.IsOrderBoundedSet (p '' A) := by
  rw [isPBounded_iff, VectorLattice.isOrderBoundedSet_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨0, e, ?_⟩, fun ⟨_, b, hb⟩ ↦ ⟨b, fun x hx ↦ (hb ⟨x, hx, rfl⟩).2⟩⟩
  rintro _ ⟨x, hx, rfl⟩; exact ⟨p.apply_nonneg x, he x hx⟩

/-- $p$-boundedness is hereditary under subsets. -/
theorem IsPBounded.subset {p : VectorLatticeNorm X E} {A B : Set X} (hB : p.IsPBounded B) (hAB : A ⊆
  B) :
    p.IsPBounded A := let ⟨e, he⟩ := hB; ⟨e, fun x hx ↦ he x (hAB hx)⟩

/-- The empty set is $p$-bounded. -/
theorem isPBounded_empty (p : VectorLatticeNorm X E) : p.IsPBounded ∅ := ⟨0, fun _ h ↦ h.elim⟩

/-- Every singleton `{a}` is $p$-bounded. -/
theorem isPBounded_singleton (p : VectorLatticeNorm X E) (a : X) : p.IsPBounded {a} :=
  ⟨p a, fun _ h ↦ h ▸ le_rfl⟩

/-- Binary unions of $p$-bounded sets are $p$-bounded. -/
theorem IsPBounded.union {p : VectorLatticeNorm X E} {A B : Set X} (hA : p.IsPBounded A)
    (hB : p.IsPBounded B) : p.IsPBounded (A ∪ B) :=
  let ⟨e₁, he₁⟩ := hA; let ⟨e₂, he₂⟩ := hB
  ⟨e₁ ⊔ e₂, fun x hx ↦ hx.elim (fun h ↦ (he₁ x h).trans le_sup_left)
    (fun h ↦ (he₂ x h).trans le_sup_right)⟩

/-- Real scalar scaling preserves $p$-boundedness when `[PosSMulMono ℝ E]`. -/
theorem IsPBounded.smul [PosSMulMono ℝ E] {p : VectorLatticeNorm X E} {A : Set X} (c : ℝ)
    (hA : p.IsPBounded A) : p.IsPBounded ((c • ·) '' A) := by
  obtain ⟨e, he⟩ := hA; refine ⟨|c| • e, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; rw [p.map_smul]; exact smul_le_smul_of_nonneg_left (he x hx) (abs_nonneg c)
end PBounded

section PConvergence
private lemma orderTendsto_zero_of_nonneg_le {Γ E : Type*} [Preorder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {f g : Γ → E}
    (hg : VectorLattice.OrderTendsto g 0) (hf0 : ∀ α, 0 ≤ f α) (hle : ∀ α, f α ≤ g α) :
    VectorLattice.OrderTendsto f 0 := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := VectorLattice.orderTendsto_iff.mp hg
  refine VectorLattice.orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  refine ⟨α₀, fun α hα ↦ ?_⟩
  rw [sub_zero, abs_of_nonneg (hf0 α)]
  exact (hle α).trans <| (le_abs_self _).trans <| by simpa only [sub_zero] using hα₀ α hα

private lemma orderTendsto_comp_cofinal {Γ Λ E : Type*} [Preorder Γ] [Preorder Λ]
    [AddCommGroup E] [Lattice E] {x : Γ → E} {a : E} {φ : Λ → Γ}
    (hx : VectorLattice.OrderTendsto x a) (hφ : ∀ α₀ : Γ, ∃ β₀ : Λ, ∀ β ≥ β₀, α₀ ≤ φ β) :
    VectorLattice.OrderTendsto (x ∘ φ) a := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := VectorLattice.orderTendsto_iff.mp hx
  refine VectorLattice.orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs; obtain ⟨β₀, hβ₀⟩ := hφ α₀
  exact ⟨β₀, fun β hβ ↦ hα₀ (φ β) (hβ₀ β hβ)⟩

private instance instIsDirectedOrderProd {Γ₁ Γ₂ : Type*} [Preorder Γ₁] [IsDirectedOrder Γ₁]
    [Preorder Γ₂] [IsDirectedOrder Γ₂] : IsDirectedOrder (Γ₁ × Γ₂) where
  directed p q := let ⟨a, ha₁, ha₂⟩ := exists_ge_ge p.1 q.1
    let ⟨b, hb₁, hb₂⟩ := exists_ge_ge p.2 q.2; ⟨(a, b), ⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩

private lemma exists_ge_finset {Γ α : Type*} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
    (f : α → Γ) (s : Finset α) : ∃ γ : Γ, ∀ p ∈ s, f p ≤ γ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary Γ, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨γ₁, hγ₁⟩ := ih; obtain ⟨γ, h₁, h₂⟩ := exists_ge_ge (f p) γ₁
    exact ⟨γ, fun q hq ↦ (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ h₁) fun h ↦ (hγ₁ q h).trans h₂⟩

variable {Γ X E : Type*} [Preorder Γ] [AddCommGroup X] [Module ℝ X]
  [AddCommGroup E] [Lattice E] [Module ℝ E]
/-- A net `x : Γ → X` *$p$-converges* to `a : X` (`x_α →^p a`) if `p (x α - a) →^o 0` in `E`. -/
@[expose] def PTendsto (p : VectorLatticeNorm X E) (x : Γ → X) (a : X) : Prop :=
  VectorLattice.OrderTendsto (fun α ↦ p (x α - a)) 0

lemma pTendsto_def (p : VectorLatticeNorm X E) (x : Γ → X) (a : X) :
    p.PTendsto x a = VectorLattice.OrderTendsto (fun α ↦ p (x α - a)) 0 := rfl

@[simp, grind =] lemma pTendsto_iff {p : VectorLatticeNorm X E} {x : Γ → X} {a : X} :
    p.PTendsto x a ↔ VectorLattice.OrderTendsto (fun α ↦ p (x α - a)) 0 := Iff.rfl

/-- A net `x : Γ → X` is *$p$-Cauchy* if `(q.1, q.2) ↦ x q.1 - x q.2` $p$-converges to `0`. -/
@[expose] def IsPCauchy (p : VectorLatticeNorm X E) (x : Γ → X) : Prop :=
  p.PTendsto (fun q : Γ × Γ ↦ x q.1 - x q.2) 0

lemma isPCauchy_def (p : VectorLatticeNorm X E) (x : Γ → X) :
    p.IsPCauchy x = p.PTendsto (fun q : Γ × Γ ↦ x q.1 - x q.2) 0 := rfl

@[simp, grind =] lemma isPCauchy_iff {p : VectorLatticeNorm X E} {x : Γ → X} :
    p.IsPCauchy x ↔ p.PTendsto (fun q : Γ × Γ ↦ x q.1 - x q.2) 0 := Iff.rfl

/-- Constant nets $p$-converge to their value on any nonempty preorder. -/
theorem pTendsto_const [Nonempty Γ] [IsOrderedAddMonoid E] (p : VectorLatticeNorm X E) (a : X) :
    p.PTendsto (fun _ : Γ ↦ a) a := by
  simpa only [pTendsto_iff, sub_self, map_zero] using
    VectorLattice.orderTendsto_const (Γ := Γ) (0 : E)

/-- Negation preserves $p$-convergence. -/
theorem PTendsto.neg {p : VectorLatticeNorm X E} {x : Γ → X} {a : X} (hx : p.PTendsto x a) :
    p.PTendsto (fun α ↦ -x α) (-a) := by
  rw [pTendsto_iff] at hx ⊢
  have heq : (fun α ↦ p (-x α - -a)) = fun α ↦ p (x α - a) := funext fun α ↦ by
    rw [show -x α - -a = -(x α - a) by abel, p.map_neg]
  rwa [heq]

/-- Scalar multiplication preserves $p$-convergence. -/
theorem PTendsto.smul [PosSMulMono ℝ E] {p : VectorLatticeNorm X E} {x : Γ → X} {a : X} (c : ℝ)
    (hx : p.PTendsto x a) : p.PTendsto (fun α ↦ c • x α) (c • a) := by
  rw [pTendsto_iff] at hx ⊢
  have heq : (fun α ↦ p (c • x α - c • a)) = fun α ↦ |c| • p (x α - a) := funext fun α ↦ by
    rw [← smul_sub, p.map_smul]
  rw [heq]; simpa only [smul_zero] using hx.smul |c|

section OrderedCodomain
variable [IsOrderedAddMonoid E]
/-- If `x_α →^p a`, then `p (x_α) →^o p a` in `E`. -/
theorem PTendsto.orderTendsto_map {p : VectorLatticeNorm X E} {x : Γ → X} {a : X} (hx : p.PTendsto x
  a) :
    VectorLattice.OrderTendsto (fun α ↦ p (x α)) (p a) := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := VectorLattice.orderTendsto_iff.mp hx
  refine VectorLattice.orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  refine ⟨α₀, fun α hα ↦ (p.abs_sub_map_le (x α) a).trans ?_⟩
  simpa only [sub_zero, abs_of_nonneg (p.apply_nonneg _)] using hα₀ α hα
variable [IsDirectedOrder Γ]
/-- Addition of nets preserves $p$-convergence on directed preorders. -/
theorem PTendsto.add {p : VectorLatticeNorm X E} {x y : Γ → X} {a b : X}
    (hx : p.PTendsto x a) (hy : p.PTendsto y b) : p.PTendsto (fun α ↦ x α + y α) (a + b) := by
  rw [pTendsto_iff] at hx hy ⊢
  refine orderTendsto_zero_of_nonneg_le (by simpa only [add_zero] using hx.add hy)
    (fun _ ↦ p.apply_nonneg _) fun α ↦ ?_
  calc p ((x α + y α) - (a + b)) = p ((x α - a) + (y α - b)) := by congr 1; abel
    _ ≤ p (x α - a) + p (y α - b) := p.map_add_le _ _

/-- Subtraction of nets preserves $p$-convergence on directed preorders. -/
theorem PTendsto.sub {p : VectorLatticeNorm X E} {x y : Γ → X} {a b : X}
    (hx : p.PTendsto x a) (hy : p.PTendsto y b) : p.PTendsto (fun α ↦ x α - y α) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Uniqueness of $p$-limits on directed preorders. -/
theorem PTendsto.unique {p : VectorLatticeNorm X E} {x : Γ → X} {a b : X}
    (ha : p.PTendsto x a) (hb : p.PTendsto x b) : a = b := by
  obtain ⟨_, ⟨s₀, hs₀⟩, _, _, hbound⟩ := VectorLattice.orderTendsto_iff.mp ha
  obtain ⟨α₀, _⟩ := hbound s₀ hs₀; let _ : Nonempty Γ := ⟨α₀⟩
  have hsum : VectorLattice.OrderTendsto (fun α ↦ p (x α - a) + p (x α - b)) 0 := by
    simpa only [add_zero] using (pTendsto_iff.mp ha).add (pTendsto_iff.mp hb)
  have hconst : VectorLattice.OrderTendsto (fun _ : Γ ↦ p (a - b)) 0 :=
    orderTendsto_zero_of_nonneg_le hsum (fun _ ↦ p.apply_nonneg _) fun α ↦ by
      calc p (a - b) = p ((a - x α) + (x α - b)) := by congr 1; abel
        _ ≤ p (a - x α) + p (x α - b) := p.map_add_le _ _
        _ = p (x α - a) + p (x α - b) := by rw [p.map_sub_comm]
  exact sub_eq_zero.mp (p.map_eq_zero_iff.mp
    ((VectorLattice.orderTendsto_const (p (a - b))).unique hconst))

/-- Every $p$-convergent net on a directed preorder is $p$-Cauchy. -/
theorem PTendsto.isPCauchy {p : VectorLatticeNorm X E} {x : Γ → X} {a : X} (hx : p.PTendsto x a) :
    p.IsPCauchy x := by
  obtain ⟨_, ⟨s₀, hs₀⟩, _, _, hbound⟩ := VectorLattice.orderTendsto_iff.mp hx
  obtain ⟨γ₀, _⟩ := hbound s₀ hs₀; rw [pTendsto_iff] at hx
  have h₁ : p.PTendsto (x ∘ Prod.fst) a := orderTendsto_comp_cofinal (x := fun α ↦ p (x α - a))
    (φ := Prod.fst) hx fun α₀ ↦ ⟨(α₀, γ₀), fun _ hq ↦ (Prod.mk_le_mk.mp hq).1⟩
  have h₂ : p.PTendsto (x ∘ Prod.snd) a := orderTendsto_comp_cofinal (x := fun α ↦ p (x α - a))
    (φ := Prod.snd) hx fun α₀ ↦ ⟨(γ₀, α₀), fun _ hq ↦ (Prod.mk_le_mk.mp hq).2⟩
  simpa only [isPCauchy_iff, Function.comp_apply, sub_self] using h₁.sub h₂
end OrderedCodomain
end PConvergence

section PCompleteness
universe u v w
/-- An LNS `(X, p, E)` is *$p$-complete* if every nonempty directed $p$-Cauchy net indexed in
`Type (max u v)` $p$-converges in `X`. -/
@[expose] def IsPComplete {X : Type u} {E : Type v} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [Module ℝ E] (p : VectorLatticeNorm X E) : Prop :=
  ∀ ⦃Γ : Type (max u v)⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X),
    p.IsPCauchy x → ∃ a : X, p.PTendsto x a

lemma isPComplete_def {X : Type u} {E : Type v} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [Module ℝ E] (p : VectorLatticeNorm X E) :
    p.IsPComplete = (∀ ⦃Γ : Type (max u v)⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
      (x : Γ → X), p.IsPCauchy x → ∃ a : X, p.PTendsto x a) := rfl

@[grind =] lemma isPComplete_iff {X : Type u} {E : Type v} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [Module ℝ E] {p : VectorLatticeNorm X E} :
    p.IsPComplete ↔ ∀ ⦃Γ : Type (max u v)⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
      (x : Γ → X), p.IsPCauchy x → ∃ a : X, p.PTendsto x a := Iff.rfl

private structure PCauchyKelleyIndex {X : Type u} {E : Type v} (S : Set E)
    (Q : Finset ↥S → X → Prop) : Type (max u v) where
  reqs : Finset ↥S
  val : X
  mem : Q reqs val

/-- **Universe-polymorphic $p$-completeness lift**: in a $p$-complete LNS, every nonempty directed
$p$-Cauchy net `x : Γ → X` in any universe `w` $p$-converges in `X`. -/
theorem IsPComplete.exists_pTendsto {X : Type u} {E : Type v} {Γ : Type w}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] {p : VectorLatticeNorm X E}
    (hp : p.IsPComplete) {x : Γ → X} (hx : p.IsPCauchy x) : ∃ a : X, p.PTendsto x a := by
  classical
  obtain ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, hbound⟩ := VectorLattice.orderTendsto_iff.mp hx
  have hγ : ∀ s : ↥S, ∃ γ₀ : Γ, ∀ α β : Γ, γ₀ ≤ α → γ₀ ≤ β → p (x α - x β) ≤ s.1 := fun s ↦ by
    obtain ⟨q₀, hq₀⟩ := hbound s.1 s.2; obtain ⟨γ₀, h₁, h₂⟩ := exists_ge_ge q₀.1 q₀.2
    refine ⟨γ₀, fun α β hα hβ ↦ ?_⟩
    simpa only [sub_zero, abs_of_nonneg (p.apply_nonneg _)] using
      hq₀ (α, β) ⟨h₁.trans hα, h₂.trans hβ⟩
  choose γ₀ hγ₀ using hγ
  let Δ : Type (max u v) :=
    PCauchyKelleyIndex S (fun F val ↦ ∃ α : Γ, (∀ s ∈ F, γ₀ s ≤ α) ∧ x α = val)
  let _ : Preorder Δ := { le := fun d₁ d₂ ↦ d₁.reqs ⊆ d₂.reqs, le_refl := fun _ ↦ Subset.rfl
                          le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂ }
  have hneΔ : Nonempty Δ := ⟨⟨∅, x (Classical.arbitrary Γ), Classical.arbitrary Γ, by simp, rfl⟩⟩
  have hdirΔ : IsDirectedOrder Δ := ⟨fun d₁ d₂ ↦ by
    obtain ⟨α, hα⟩ := exists_ge_finset γ₀ (d₁.reqs ∪ d₂.reqs)
    exact ⟨⟨d₁.reqs ∪ d₂.reqs, x α, α, hα, rfl⟩, Finset.subset_union_left,
      Finset.subset_union_right⟩⟩
  let y : Δ → X := fun d ↦ d.val
  have hy : p.IsPCauchy y := by
    refine VectorLattice.orderTendsto_iff.mpr ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, fun s hs ↦ ?_⟩
    let d₀ : Δ := ⟨{⟨s, hs⟩}, x (γ₀ ⟨s, hs⟩), γ₀ ⟨s, hs⟩, by simp, rfl⟩
    refine ⟨(d₀, d₀), fun q hq ↦ ?_⟩
    obtain ⟨α₁, hα₁, hEq₁⟩ := q.1.mem; obtain ⟨α₂, hα₂, hEq₂⟩ := q.2.mem
    have hs₁ : ⟨s, hs⟩ ∈ q.1.reqs := (Prod.mk_le_mk.mp hq).1 (Finset.mem_singleton_self _)
    have hs₂ : ⟨s, hs⟩ ∈ q.2.reqs := (Prod.mk_le_mk.mp hq).2 (Finset.mem_singleton_self _)
    rw [sub_zero, abs_of_nonneg (p.apply_nonneg _), sub_zero]
    change p (q.1.val - q.2.val) ≤ s; rw [← hEq₁, ← hEq₂]
    exact hγ₀ ⟨s, hs⟩ α₁ α₂ (hα₁ _ hs₁) (hα₂ _ hs₂)
  obtain ⟨a, ha⟩ := hp y hy
  obtain ⟨T, hTne, hTdir, hTglb, hTbound⟩ := VectorLattice.orderTendsto_iff.mp ha
  refine ⟨a, VectorLattice.orderTendsto_iff.mpr ⟨T, hTne, hTdir, hTglb, fun t ht ↦ ?_⟩⟩
  obtain ⟨d₀, hd₀⟩ := hTbound t ht; obtain ⟨α₀, hα₀⟩ := exists_ge_finset γ₀ d₀.reqs
  exact ⟨α₀, fun α hα ↦ hd₀ ⟨d₀.reqs, x α, α, fun s hs ↦ (hα₀ s hs).trans hα, rfl⟩ Subset.rfl⟩

/-- An LNS `(X, p, E)` is *sequentially $p$-complete* if every $p$-Cauchy sequence `ℕ → X`
$p$-converges in `X`. -/
@[expose] def IsSeqPComplete {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [Module ℝ E] (p : VectorLatticeNorm X E) : Prop :=
  ∀ x : ℕ → X, p.IsPCauchy x → ∃ a : X, p.PTendsto x a

lemma isSeqPComplete_def {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [Module ℝ E] (p : VectorLatticeNorm X E) :
    p.IsSeqPComplete = (∀ x : ℕ → X, p.IsPCauchy x → ∃ a : X, p.PTendsto x a) := rfl

@[grind =] lemma isSeqPComplete_iff {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [Module ℝ E] {p : VectorLatticeNorm X E} :
    p.IsSeqPComplete ↔ ∀ x : ℕ → X, p.IsPCauchy x → ∃ a : X, p.PTendsto x a := Iff.rfl

/-- Every $p$-complete LNS is sequentially $p$-complete. -/
theorem IsPComplete.toIsSeqPComplete {X : Type u} {E : Type v} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    {p : VectorLatticeNorm X E} (hp : p.IsPComplete) : p.IsSeqPComplete :=
  fun _ hx ↦ hp.exists_pTendsto hx
end PCompleteness
end VectorLatticeNorm

namespace LatticeNorm
section OrderContinuityAndUP
universe u v w

private lemma inf_add_le_add_inf {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    {a b c : G} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a ⊓ (b + c) ≤ (a ⊓ b) + (a ⊓ c) := by
  have h1 : a ⊓ (b + c) - (a ⊓ b) ≤ a ⊓ c := by
    refine le_inf ((sub_le_self _ (le_inf ha hb)).trans inf_le_left) ?_
    rw [sub_eq_add_neg, neg_inf, add_sup, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact sup_le ((sub_nonpos.mpr inf_le_left).trans hc)
      (sub_le_iff_le_add'.mpr (inf_le_right.trans (add_comm b c ▸ le_rfl)))
  exact le_add_of_sub_left_le h1

/-- A lattice norm `p : LatticeNorm X E` is *order-to-$p$ continuous* if `x_α →^o 0` implies
`p (x_α) →^o 0` in `E`. -/
@[expose] def IsOPContinuous {X : Type u} {E : Type v} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [Module ℝ E] (p : LatticeNorm X E) : Prop :=
  ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X),
    VectorLattice.OrderTendsto x 0 → VectorLattice.OrderTendsto (p ∘ x) 0

lemma isOPContinuous_def {X : Type u} {E : Type v} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [Module ℝ E] (p : LatticeNorm X E) :
    p.IsOPContinuous = (∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X),
      VectorLattice.OrderTendsto x 0 → VectorLattice.OrderTendsto (p ∘ x) 0) := rfl

@[grind =] lemma isOPContinuous_iff {X : Type u} {E : Type v} [AddCommGroup X] [Lattice X]
    [Module ℝ X] [AddCommGroup E] [Lattice E] [Module ℝ E] {p : LatticeNorm X E} :
    p.IsOPContinuous ↔ ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X),
      VectorLattice.OrderTendsto x 0 → VectorLattice.OrderTendsto (p ∘ x) 0 := Iff.rfl

/-- An order-to-$p$ continuous lattice norm is `VectorLattice.IsOrderContinuous`. -/
theorem IsOPContinuous.isOrderContinuous {X : Type u} {E : Type v} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] {p : LatticeNorm X E} (hp : p.IsOPContinuous) :
    VectorLattice.IsOrderContinuous (p : X → E) := by
  rw [VectorLattice.isOrderContinuous_iff]; intro Γ _ _ _ x a hx
  have hx0 : VectorLattice.OrderTendsto (fun α ↦ x α - a) 0 := by
    simpa only [sub_self] using hx.sub (VectorLattice.orderTendsto_const a)
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := VectorLattice.orderTendsto_iff.mp (hp _ hx0)
  refine VectorLattice.orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  refine ⟨α₀, fun α hα ↦ (p.abs_sub_map_le (x α) a).trans ?_⟩
  simpa only [Function.comp_apply, sub_zero, abs_of_nonneg (p.apply_nonneg _)] using hα₀ α hα

/-- Equivalence between `IsOPContinuous p` and `VectorLattice.IsOrderContinuous p`. -/
theorem isOPContinuous_iff_isOrderContinuous {X : Type u} {E : Type v} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] {p : LatticeNorm X E} :
    p.IsOPContinuous ↔ VectorLattice.IsOrderContinuous (p : X → E) :=
  ⟨IsOPContinuous.isOrderContinuous, fun hc _ _ _ _ x hx ↦ by
    simpa only [p.map_zero] using hc x 0 hx⟩

/-- **Universe-polymorphic lift** of `IsOPContinuous`: `x_α →^o 0` implies `p (x_α) →^o 0` for
nets in any universe `w`. -/
theorem IsOPContinuous.orderTendsto_zero {X : Type u} {E : Type v} {Γ : Type w}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [Preorder Γ] {p : LatticeNorm X E} (hp : p.IsOPContinuous) {x : Γ → X}
    (hx : VectorLattice.OrderTendsto x 0) : VectorLattice.OrderTendsto (p ∘ x) 0 := by
  simpa only [p.map_zero] using hp.isOrderContinuous.orderTendsto hx

/-- A net `x : Γ → X` *unbounded $p$-converges* ($up$-converges) to `a : X` if
`p (|x α - a| ⊓ u) →^o 0` in `E` for every `u ≥ 0` in `X`. -/
@[expose] def UPTendsto {Γ X E : Type*} [Preorder Γ] [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [Module ℝ E] (p : LatticeNorm X E) (x : Γ → X) (a : X) : Prop :=
  ∀ u : X, 0 ≤ u → VectorLattice.OrderTendsto (fun α ↦ p (|x α - a| ⊓ u)) 0

lemma upTendsto_def {Γ X E : Type*} [Preorder Γ] [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [Module ℝ E] (p : LatticeNorm X E) (x : Γ → X) (a : X) :
    p.UPTendsto x a =
      (∀ u : X, 0 ≤ u → VectorLattice.OrderTendsto (fun α ↦ p (|x α - a| ⊓ u)) 0) := rfl

@[grind =] lemma upTendsto_iff {Γ X E : Type*} [Preorder Γ] [AddCommGroup X] [Lattice X]
    [Module ℝ X] [AddCommGroup E] [Lattice E] [Module ℝ E]
    {p : LatticeNorm X E} {x : Γ → X} {a : X} :
    p.UPTendsto x a ↔ ∀ u : X, 0 ≤ u → VectorLattice.OrderTendsto (fun α ↦ p (|x α - a| ⊓ u)) 0 :=
  Iff.rfl
end OrderContinuityAndUP
end LatticeNorm

namespace VectorLatticeNorm
/-- $p$-convergence implies unbounded $p$-convergence. -/
theorem PTendsto.upTendsto {Γ X E : Type*} [Preorder Γ]
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    {p : LatticeNorm X E} {x : Γ → X} {a : X} (hx : p.toVectorLatticeNorm.PTendsto x a) :
    p.UPTendsto x a := fun u hu ↦ by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := VectorLattice.orderTendsto_iff.mp hx
  refine VectorLattice.orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs; refine ⟨α₀, fun α hα ↦ ?_⟩
  have hle : p (|x α - a| ⊓ u) ≤ p (x α - a) :=
    (p.mono_of_nonneg (le_inf (abs_nonneg _) hu) inf_le_left).trans_eq (p.map_abs _)
  rw [sub_zero, abs_of_nonneg (p.apply_nonneg _)]
  exact hle.trans (by
    simpa only [LatticeNorm.toVectorLatticeNorm_apply, sub_zero,
      abs_of_nonneg (p.apply_nonneg _)] using
      hα₀ α hα)
end VectorLatticeNorm

namespace LatticeNorm
section UPTheory
variable {Γ X E : Type*} [Preorder Γ] [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [Module ℝ X] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
private lemma upTendsto_of_abs_le {p : LatticeNorm X E} {x y : Γ → X} {a b : X}
    (hx : p.UPTendsto x a) (hle : ∀ α, |y α - b| ≤ |x α - a|) : p.UPTendsto y b := fun u hu ↦
  VectorLatticeNorm.orderTendsto_zero_of_nonneg_le (hx u hu) (fun _ ↦ p.apply_nonneg _) fun α ↦
    p.mono_of_nonneg (le_inf (abs_nonneg _) hu) (inf_le_inf_right u (hle α))

private lemma upTendsto_of_abs_le_add [IsDirectedOrder Γ] {p : LatticeNorm X E}
    {x y z : Γ → X} {a b c : X} (hx : p.UPTendsto x a) (hy : p.UPTendsto y b)
    (hle : ∀ α, |z α - c| ≤ |x α - a| + |y α - b|) : p.UPTendsto z c := fun u hu ↦ by
  have hsum : VectorLattice.OrderTendsto (fun α ↦ p (|x α - a| ⊓ u) + p (|y α - b| ⊓ u)) 0 := by
    simpa only [add_zero] using (hx u hu).add (hy u hu)
  refine VectorLatticeNorm.orderTendsto_zero_of_nonneg_le hsum (fun _ ↦ p.apply_nonneg _) fun α ↦ ?_
  have htri : |z α - c| ⊓ u ≤ (|x α - a| ⊓ u) + (|y α - b| ⊓ u) :=
    (inf_le_inf_right u (hle α)).trans <| by
      rw [inf_comm (|x α - a| + |y α - b|) u, inf_comm |x α - a| u, inf_comm |y α - b| u]
      exact inf_add_le_add_inf hu (abs_nonneg _) (abs_nonneg _)
  exact (p.mono_of_nonneg (le_inf (abs_nonneg _) hu) htri).trans (p.map_add_le _ _)

/-- Negation preserves $up$-convergence. -/
theorem UPTendsto.neg {p : LatticeNorm X E} {x : Γ → X} {a : X} (hx : p.UPTendsto x a) :
    p.UPTendsto (fun α ↦ -x α) (-a) :=
  upTendsto_of_abs_le hx fun α ↦ by rw [show -x α - -a = -(x α - a) by abel, abs_neg]

/-- Lattice modulus `|·|` preserves $up$-convergence. -/
theorem UPTendsto.abs {p : LatticeNorm X E} {x : Γ → X} {a : X} (hx : p.UPTendsto x a) :
    p.UPTendsto (fun α ↦ |x α|) |a| := upTendsto_of_abs_le hx fun α ↦ abs_abs_sub_abs_le (x α) a

/-- Positive part `x⁺` preserves $up$-convergence. -/
theorem UPTendsto.posPart {p : LatticeNorm X E} {x : Γ → X} {a : X} (hx : p.UPTendsto x a) :
    p.UPTendsto (fun α ↦ (x α)⁺) a⁺ :=
  upTendsto_of_abs_le hx fun α ↦ by simpa only [posPart_def] using abs_sup_sub_sup_le_abs (x α) a 0

/-- Negative part `x⁻` preserves $up$-convergence. -/
theorem UPTendsto.negPart {p : LatticeNorm X E} {x : Γ → X} {a : X} (hx : p.UPTendsto x a) :
    p.UPTendsto (fun α ↦ (x α)⁻) a⁻ := by simpa only [posPart_neg] using hx.neg.posPart

/-- Real scalar multiplication preserves $up$-convergence. -/
theorem UPTendsto.smul [PosSMulMono ℝ X] [PosSMulMono ℝ E] {p : LatticeNorm X E}
    {x : Γ → X} {a : X} (c : ℝ) (hx : p.UPTendsto x a) :
    p.UPTendsto (fun α ↦ c • x α) (c • a) := fun u hu ↦ by
  obtain ⟨_, ⟨s₀, hs₀⟩, _, _, hbound⟩ := VectorLattice.orderTendsto_iff.mp (hx 0 le_rfl)
  obtain ⟨γ₀, _⟩ := hbound s₀ hs₀; let _ : Nonempty Γ := ⟨γ₀⟩
  rcases eq_or_ne c 0 with rfl | hc
  · have heq : (fun α : Γ ↦ p (|(0 : ℝ) • x α - (0 : ℝ) • a| ⊓ u)) = fun _ ↦ 0 :=
      funext fun _ ↦ by simp [inf_eq_left.mpr hu]
    rw [heq]; exact VectorLattice.orderTendsto_const 0
  · have hpos : 0 < |c| := abs_pos.mpr hc
    have hscaled := (hx (|c|⁻¹ • u) (smul_nonneg (inv_nonneg.mpr hpos.le) hu)).smul |c|
    have heq : (fun α ↦ |c| • p (|x α - a| ⊓ (|c|⁻¹ • u))) =
        fun α ↦ p (|c • x α - c • a| ⊓ u) := funext fun α ↦ by
      calc |c| • p (|x α - a| ⊓ (|c|⁻¹ • u))
          = p (|c| • (|x α - a| ⊓ (|c|⁻¹ • u))) := by rw [p.map_smul, abs_of_pos hpos]
        _ = p ((|c| • |x α - a|) ⊓ u) := by
            rw [VectorLattice.smul_inf_of_nonneg hpos.le, smul_inv_smul₀ hpos.ne']
        _ = p (|c • x α - c • a| ⊓ u) := by rw [← VectorLattice.abs_smul c (x α - a), smul_sub]
    rwa [heq, smul_zero] at hscaled
variable [IsDirectedOrder Γ]
/-- Uniqueness of $up$-limits on directed preorders. -/
theorem UPTendsto.unique {p : LatticeNorm X E} {x : Γ → X} {a b : X}
    (ha : p.UPTendsto x a) (hb : p.UPTendsto x b) : a = b := by
  obtain ⟨_, ⟨s₀, hs₀⟩, _, _, hbound⟩ := VectorLattice.orderTendsto_iff.mp (ha 0 le_rfl)
  obtain ⟨γ₀, _⟩ := hbound s₀ hs₀; let _ : Nonempty Γ := ⟨γ₀⟩
  set u := |a - b|; have hu : 0 ≤ u := abs_nonneg _
  have hsum : VectorLattice.OrderTendsto (fun α ↦ p (|x α - a| ⊓ u) + p (|x α - b| ⊓ u)) 0 := by
    simpa only [add_zero] using (ha u hu).add (hb u hu)
  have hconst : VectorLattice.OrderTendsto (fun _ : Γ ↦ p (a - b)) 0 :=
    VectorLatticeNorm.orderTendsto_zero_of_nonneg_le hsum (fun _ ↦ p.apply_nonneg _) fun α ↦ by
      have htri : u ≤ |x α - a| + |x α - b| :=
        (show |a - b| = |(a - x α) + (x α - b)| by abel_nf).trans_le
          ((abs_add_le _ _).trans_eq (by rw [abs_sub_comm a (x α)]))
      have hinf : u ≤ (|x α - a| ⊓ u) + (|x α - b| ⊓ u) := (inf_idem u).symm.trans_le <|
        calc u ⊓ u ≤ (|x α - a| + |x α - b|) ⊓ u := inf_le_inf_right u htri
          _ = u ⊓ (|x α - a| + |x α - b|) := inf_comm _ _
          _ ≤ (u ⊓ |x α - a|) + (u ⊓ |x α - b|) :=
              inf_add_le_add_inf hu (abs_nonneg _) (abs_nonneg _)
          _ = (|x α - a| ⊓ u) + (|x α - b| ⊓ u) := by
              rw [inf_comm u |x α - a|, inf_comm u |x α - b|]
      calc p (a - b) = p u := (p.map_abs (a - b)).symm
        _ ≤ p ((|x α - a| ⊓ u) + (|x α - b| ⊓ u)) := p.mono_of_nonneg hu hinf
        _ ≤ p (|x α - a| ⊓ u) + p (|x α - b| ⊓ u) := p.map_add_le _ _
  exact sub_eq_zero.mp (p.map_eq_zero_iff.mp
    ((VectorLattice.orderTendsto_const (p (a - b))).unique hconst))

/-- Addition of nets preserves $up$-convergence on directed preorders. -/
theorem UPTendsto.add {p : LatticeNorm X E} {x y : Γ → X} {a b : X}
    (hx : p.UPTendsto x a) (hy : p.UPTendsto y b) : p.UPTendsto (fun α ↦ x α + y α) (a + b) :=
  upTendsto_of_abs_le_add hx hy fun α ↦
    (show |x α + y α - (a + b)| = |(x α - a) + (y α - b)| by abel_nf).trans_le (abs_add_le _ _)

/-- Subtraction of nets preserves $up$-convergence on directed preorders. -/
theorem UPTendsto.sub {p : LatticeNorm X E} {x y : Γ → X} {a b : X}
    (hx : p.UPTendsto x a) (hy : p.UPTendsto y b) : p.UPTendsto (fun α ↦ x α - y α) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Binary supremum preserves $up$-convergence on directed preorders. -/
theorem UPTendsto.sup {p : LatticeNorm X E} {x y : Γ → X} {a b : X}
    (hx : p.UPTendsto x a) (hy : p.UPTendsto y b) : p.UPTendsto (fun α ↦ x α ⊔ y α) (a ⊔ b) :=
  upTendsto_of_abs_le_add hx hy fun α ↦
    ((show |(x α ⊔ y α) - (a ⊔ b)| = |((x α ⊔ y α) - (a ⊔ y α)) + ((a ⊔ y α) - (a ⊔ b))| by
      abel_nf).trans_le (abs_add_le _ _)).trans
      (add_le_add (abs_sup_sub_sup_le_abs (x α) a (y α))
        (by simpa only [sup_comm] using abs_sup_sub_sup_le_abs (y α) b a))

/-- Binary infimum preserves $up$-convergence on directed preorders. -/
theorem UPTendsto.inf {p : LatticeNorm X E} {x y : Γ → X} {a b : X}
    (hx : p.UPTendsto x a) (hy : p.UPTendsto y b) : p.UPTendsto (fun α ↦ x α ⊓ y α) (a ⊓ b) :=
  upTendsto_of_abs_le_add hx hy fun α ↦
    ((show |(x α ⊓ y α) - (a ⊓ b)| = |((x α ⊓ y α) - (a ⊓ y α)) + ((a ⊓ y α) - (a ⊓ b))| by
      abel_nf).trans_le (abs_add_le _ _)).trans
      (add_le_add (abs_inf_sub_inf_le_abs (x α) a (y α))
        (by simpa only [inf_comm] using abs_inf_sub_inf_le_abs (y α) b a))

/-- Eventually order-bounded $up$-convergent nets on directed preorders are $p$-convergent. -/
theorem UPTendsto.pTendsto_of_eventually_bdd {p : LatticeNorm X E} {x : Γ → X} {a : X}
    (hx : p.UPTendsto x a) (hbdd : ∃ α₀ : Γ, ∃ v : X, 0 ≤ v ∧ ∀ α ≥ α₀, |x α| ≤ v) :
    p.toVectorLatticeNorm.PTendsto x a := by
  obtain ⟨α₀, v, hv0, hv⟩ := hbdd; set u := v + |a|
  obtain ⟨S, hne, hdir, hglb, hbound⟩ :=
    VectorLattice.orderTendsto_iff.mp (hx u (add_nonneg hv0 (abs_nonneg a)))
  refine VectorLattice.orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₁, hα₁⟩ := hbound s hs; obtain ⟨α₂, h₀, h₁⟩ := exists_ge_ge α₀ α₁
  refine ⟨α₂, fun α hα ↦ ?_⟩
  have hle : |x α - a| ≤ u := (sub_eq_add_neg (x α) a ▸ abs_add_le (x α) (-a)).trans
    ((abs_neg a).symm ▸ add_le_add_left (hv α (h₀.trans hα)) |a|)
  change |p (x α - a) - 0| ≤ s; rw [sub_zero, abs_of_nonneg (p.apply_nonneg _)]
  simpa only [inf_eq_left.mpr hle, p.map_abs, sub_zero, abs_of_nonneg (p.apply_nonneg _)] using
    hα₁ α (h₁.trans hα)
end UPTheory
end LatticeNorm

/-! ### Section 4: Mixed-Normed Spaces -/

namespace VectorLatticeNorm
/-- The scalar *mixed norm* `‖x‖_{p, E} := ‖p x‖` on an LNS `(X, p, E)`. -/
@[expose] noncomputable def mixedNorm {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [Module ℝ E] [Norm E] (p : VectorLatticeNorm X E) (x : X) : ℝ :=
      ‖p x‖

lemma mixedNorm_def {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [Module ℝ E] [Norm E] (p : VectorLatticeNorm X E) (x : X) :
    p.mixedNorm x = ‖p x‖ := rfl

@[simp, grind =] lemma mixedNorm_apply {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [Module ℝ E] [Norm E] (p : VectorLatticeNorm X E) (x : X) :
    p.mixedNorm x = ‖p x‖ := rfl
end VectorLatticeNorm

/-- Pure type synonym for `X` equipped with the scalar mixed norm `‖x‖ := ‖p x‖` induced by a
vector norm `p : VectorLatticeNorm X E`. -/
@[expose] def MixedNormedSpace {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Lattice E] [Module ℝ E] (_p : VectorLatticeNorm X E) : Type _ := X

namespace MixedNormedSpace
section AlgebraicStructure
variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Lattice E] [Module ℝ E]
  (p : VectorLatticeNorm X E)
instance instAddCommGroup : AddCommGroup (MixedNormedSpace p) := inferInstanceAs (AddCommGroup X)

instance instModule : Module ℝ (MixedNormedSpace p) := inferInstanceAs (Module ℝ X)

instance instInhabited : Inhabited (MixedNormedSpace p) := ⟨0⟩

/-- Canonical `ℝ`-linear equivalence from `X` to `MixedNormedSpace p`. -/
@[expose] def toMixedNormedSpace : X ≃ₗ[ℝ] MixedNormedSpace p := LinearEquiv.refl ℝ X

/-- Canonical `ℝ`-linear equivalence from `MixedNormedSpace p` to `X`. -/
@[expose] def ofMixedNormedSpace : MixedNormedSpace p ≃ₗ[ℝ] X := LinearEquiv.refl ℝ X

@[simp, grind =] theorem ofMixedNormedSpace_toMixedNormedSpace (x : X) :
    ofMixedNormedSpace p (toMixedNormedSpace p x) = x := rfl

@[simp, grind =] theorem toMixedNormedSpace_ofMixedNormedSpace (x : MixedNormedSpace p) :
    toMixedNormedSpace p (ofMixedNormedSpace p x) = x := rfl

@[simp, grind =] theorem toMixedNormedSpace_symm :
    (toMixedNormedSpace p).symm = ofMixedNormedSpace p := rfl

@[simp, grind =] theorem ofMixedNormedSpace_symm :
    (ofMixedNormedSpace p).symm = toMixedNormedSpace p := rfl

@[ext] theorem ext {x y : MixedNormedSpace p}
    (h : ofMixedNormedSpace p x = ofMixedNormedSpace p y) : x = y :=
  (ofMixedNormedSpace p).injective h
end AlgebraicStructure

section LatticeStructure
variable {X E : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
  [AddCommGroup E] [Lattice E] [Module ℝ E] (p : VectorLatticeNorm X E)
instance instLattice : Lattice (MixedNormedSpace p) := inferInstanceAs (Lattice X)

@[simp, grind =] theorem le_iff {x y : MixedNormedSpace p} :
    x ≤ y ↔ ofMixedNormedSpace p x ≤ ofMixedNormedSpace p y := Iff.rfl

@[simp, grind =] theorem ofMixedNormedSpace_abs (x : MixedNormedSpace p) :
    ofMixedNormedSpace p |x| = |ofMixedNormedSpace p x| := rfl

@[simp, grind =] theorem toMixedNormedSpace_abs (x : X) :
    toMixedNormedSpace p |x| = |toMixedNormedSpace p x| := rfl

instance instIsOrderedAddMonoid [IsOrderedAddMonoid X] : IsOrderedAddMonoid (MixedNormedSpace p) :=
  inferInstanceAs (IsOrderedAddMonoid X)

instance instPosSMulMono [PosSMulMono ℝ X] : PosSMulMono ℝ (MixedNormedSpace p) :=
  inferInstanceAs (PosSMulMono ℝ X)

instance instIsArchimedeanLatticeGroup [IsArchimedeanLatticeGroup X] :
    IsArchimedeanLatticeGroup (MixedNormedSpace p) := inferInstanceAs (IsArchimedeanLatticeGroup X)
end LatticeStructure

section NormedStructure
variable {X E : Type*} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  (p : VectorLatticeNorm X E)
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (MixedNormedSpace p) :=
  fast_instance% AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ ‖p (ofMixedNormedSpace p x)‖
      map_zero' := by simp
      neg' := fun x ↦ by simp
      add_le' := fun x y ↦ (norm_le_norm_of_nonneg_of_le (p.apply_nonneg _)
        (by simpa only [map_add] using
          p.map_add_le (ofMixedNormedSpace p x) (ofMixedNormedSpace p y))).trans (norm_add_le _ _)
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        rw [norm_eq_zero, p.map_eq_zero_iff] at hx
        exact (ofMixedNormedSpace p).injective (hx.trans (map_zero (ofMixedNormedSpace p)).symm) }

noncomputable instance instNormedSpace : NormedSpace ℝ (MixedNormedSpace p) where
  norm_smul_le c x := by
    change ‖p (ofMixedNormedSpace p (c • x))‖ ≤ ‖c‖ * ‖p (ofMixedNormedSpace p x)‖
    rw [map_smul, p.map_smul, norm_smul, Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]

@[grind =] theorem norm_def (x : MixedNormedSpace p) :
    ‖x‖ = ‖p (ofMixedNormedSpace p x)‖ := rfl

@[simp, grind =] theorem norm_toMixedNormedSpace (x : X) : ‖toMixedNormedSpace p x‖ = ‖p x‖ := rfl

/-- On an LNVL `(X, q, E)` into a normed vector lattice `E`, the mixed norm on
`MixedNormedSpace q.toVectorLatticeNorm` is solid (`HasSolidNorm`). -/
instance instHasSolidNorm [Lattice X] (q : LatticeNorm X E) :
    HasSolidNorm (MixedNormedSpace q.toVectorLatticeNorm) where
  solid {x y} h := by
    rw [norm_def, norm_def, LatticeNorm.toVectorLatticeNorm_apply,
      LatticeNorm.toVectorLatticeNorm_apply]
    exact norm_le_norm_of_nonneg_of_le (q.apply_nonneg _)
      (q.mono_abs
        (by simpa only [ofMixedNormedSpace_abs] using (le_iff q.toVectorLatticeNorm).mp h))
end NormedStructure
end MixedNormedSpace

/-! ### Section 5: Canonical Constructions and Order-Completion Extension -/

namespace LatticeNorm
section ModulusAndScalar
/-- The modulus map `x ↦ |x|` as an `E`-valued decomposable lattice norm on any real vector
lattice `E`. -/
@[expose] def abs (E : Type*) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] : LatticeNorm E E where
  toFun x := |x|
  apply_nonneg' := abs_nonneg
  eq_zero_iff' x := ⟨fun h ↦ le_antisymm ((le_abs_self x).trans_eq h)
    (neg_nonpos.mp ((neg_le_abs x).trans_eq h)), by rintro rfl; exact abs_zero⟩
  map_smul' := VectorLattice.abs_smul
  map_add_le' := abs_add_le
  mono_abs' _ _ h := h

@[simp, grind =] theorem abs_apply (E : Type*) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] (x : E) : LatticeNorm.abs E x = |x| := rfl

/-- The modulus lattice norm `x ↦ |x|` is decomposable via signed Riesz decomposition. -/
theorem isDecomposable_abs (E : Type*) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] : (LatticeNorm.abs E).toVectorLatticeNorm.IsDecomposable := by
  intro x e₁ e₂ he₁ he₂ hx
  simp only [toVectorLatticeNorm_apply, abs_apply] at hx ⊢
  obtain ⟨x₁, x₂, hsum, hx₁, hx₂⟩ := VectorLattice.riesz_decomp_abs_le he₁ he₂ hx.le
  have hadd : |x₁| + |x₂| = e₁ + e₂ :=
    le_antisymm (add_le_add hx₁ hx₂) (hx ▸ hsum ▸ abs_add_le x₁ x₂)
  refine ⟨x₁, x₂, hsum, ?_, ?_⟩
  · exact le_antisymm hx₁ (le_of_add_le_add_right ((add_le_add le_rfl hx₂).trans_eq hadd.symm))
  · exact le_antisymm hx₂ (le_of_add_le_add_left ((add_le_add hx₁ le_rfl).trans_eq hadd.symm))

/-- The modulus lattice norm `x ↦ |x|` is order-to-$p$ continuous. -/
theorem isOPContinuous_abs (E : Type*) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] : (LatticeNorm.abs E).IsOPContinuous := by
  intro Γ _ _ _ x hx; change VectorLattice.OrderTendsto (fun α ↦ |x α|) 0
  simpa only [abs_zero] using hx.abs

/-- Unbounded `LatticeNorm.abs E`-convergence coincides with `VectorLattice.UnboundedOrderTendsto`.
-/
theorem upTendsto_abs_iff {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {x : Γ → E} {a : E} :
    (LatticeNorm.abs E).UPTendsto x a ↔ VectorLattice.UnboundedOrderTendsto x a := by
  refine forall₂_congr fun u hu ↦ ?_
  simp only [abs_apply, abs_of_nonneg (le_inf (abs_nonneg _) hu)]

/-- Every solid real norm `‖·‖` on a normed vector lattice `X` gives an `ℝ`-valued lattice norm
`LatticeNorm.ofNorm X`. -/
@[expose] noncomputable def ofNorm (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [HasSolidNorm X] : LatticeNorm X ℝ where
  toFun := norm
  apply_nonneg' := norm_nonneg
  eq_zero_iff' _ := norm_eq_zero
  map_smul' c x := by rw [norm_smul, Real.norm_eq_abs, smul_eq_mul]
  map_add_le' := norm_add_le
  mono_abs' _ _ h := HasSolidNorm.solid h

@[simp, grind =] theorem ofNorm_apply (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [HasSolidNorm X] (x : X) : LatticeNorm.ofNorm X x = ‖x‖ := rfl
end ModulusAndScalar
end LatticeNorm

private instance instPosSMulMonoBCF {α 𝕜 β : Type*} [TopologicalSpace α] [PseudoMetricSpace 𝕜]
    [Zero 𝕜] [Preorder 𝕜] [NormedAddCommGroup β] [Lattice β]
    [SMul 𝕜 β] [IsBoundedSMul 𝕜 β] [PosSMulMono 𝕜 β] : PosSMulMono 𝕜 (α →ᵇ β) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg x := smul_le_smul_of_nonneg_left (hfg x) hc

/-- The closed dual unit ball `B_{X^*} = {f ∈ X^* : ‖f‖ ≤ 1}` in `StrongDual ℝ X`. -/
@[expose] noncomputable def DualUnitBall (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    Set (StrongDual ℝ X) := Metric.closedBall 0 1

lemma dualUnitBall_def (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    DualUnitBall X = Metric.closedBall 0 1 := rfl

@[simp, grind =] theorem mem_dualUnitBall_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {f : StrongDual ℝ X} : f ∈ DualUnitBall X ↔ ‖f‖ ≤ 1 := by
  rw [dualUnitBall_def, Metric.mem_closedBall, dist_zero_right]

namespace LatticeNorm
section DualBallConstruction
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
private def dualAbsSet (f : StrongDual ℝ X) (u : X) : Set ℝ :=
  {r : ℝ | ∃ z : X, |z| ≤ u ∧ r = |f z|}

omit [PosSMulMono ℝ X] [HasSolidNorm X] in
private lemma dualAbsSet_nonempty (f : StrongDual ℝ X) {u : X} (hu : 0 ≤ u) :
    (dualAbsSet f u).Nonempty := ⟨0, 0, by simpa only [abs_zero] using hu, by simp⟩

omit [PosSMulMono ℝ X] in
private lemma dualAbsSet_bddAbove (f : StrongDual ℝ X) {u : X} (hu : 0 ≤ u) :
    BddAbove (dualAbsSet f u) := by
  refine ⟨‖f‖ * ‖u‖, ?_⟩; rintro _ ⟨z, hzu, rfl⟩
  exact (f.le_opNorm z).trans (mul_le_mul_of_nonneg_left
    (HasSolidNorm.solid (hzu.trans_eq (abs_of_nonneg hu).symm)) (norm_nonneg f))

variable (X) in
/-- **Dual unit-ball lattice norm**: evaluation on `DualUnitBall X` via
`p x f = |f|(|x|) = sup { |f z| : |z| ≤ |x| }`. -/
@[expose]
noncomputable def dualBall : LatticeNorm X (BoundedContinuousFunction (DualUnitBall X) ℝ) :=
  have hne : ∀ (a : StrongDual ℝ X) {u : X}, 0 ≤ u →
      {r : ℝ | ∃ z : X, |z| ≤ u ∧ r = |a z|}.Nonempty := fun _ _ hu ↦
    ⟨0, 0, by simpa only [abs_zero] using hu, by simp⟩
  have hbdd : ∀ (a : StrongDual ℝ X) {u : X}, 0 ≤ u →
      BddAbove {r : ℝ | ∃ z : X, |z| ≤ u ∧ r = |a z|} := fun a u hu ↦
    ⟨‖a‖ * ‖u‖, by
      rintro _ ⟨z, hzu, rfl⟩
      exact (a.le_opNorm z).trans
        (mul_le_mul_of_nonneg_left (HasSolidNorm.solid (hzu.trans_eq (abs_of_nonneg hu).symm))
          (norm_nonneg a))⟩
  have hzero : ∀ a : StrongDual ℝ X, sSup {r : ℝ | ∃ z : X, |z| ≤ (0 : X) ∧ r = |a z|} = 0 :=
    fun a ↦ le_antisymm (csSup_le (hne a le_rfl) fun _ ⟨z, hz, hr⟩ ↦ by
      simp [hr, le_antisymm ((le_abs_self z).trans hz) (neg_nonpos.mp ((neg_le_abs z).trans hz))])
      (le_csSup (hbdd a le_rfl) ⟨0, by simp, by simp⟩)
  { toFun := fun x ↦
      have hle_diff : ∀ a b : StrongDual ℝ X,
          sSup {r : ℝ | ∃ z : X, |z| ≤ |x| ∧ r = |a z|} -
            sSup {r : ℝ | ∃ z : X, |z| ≤ |x| ∧ r = |b z|} ≤ ‖a - b‖ * ‖|x|‖ := fun a b ↦ by
        refine sub_le_iff_le_add.mpr (csSup_le (hne a (abs_nonneg x)) ?_)
        rintro _ ⟨z, hzu, rfl⟩
        have h1 : |(a - b) z| ≤ ‖a - b‖ * ‖|x|‖ := ((a - b).le_opNorm z).trans
          (mul_le_mul_of_nonneg_left (HasSolidNorm.solid (hzu.trans_eq (abs_abs x).symm))
            (norm_nonneg _))
        have h2 := le_csSup (hbdd b (abs_nonneg x)) ⟨z, hzu, rfl⟩
        calc |a z| = |(a - b) z + b z| := by congr 1; simp
          _ ≤ |(a - b) z| + |b z| := abs_add_le _ _
          _ ≤ ‖a - b‖ * ‖|x|‖ + _ := add_le_add h1 h2
      have hcont : Continuous (fun f : DualUnitBall X ↦
          sSup {r : ℝ | ∃ z : X, |z| ≤ |x| ∧ r = |f.1 z|}) := by
        refine (LipschitzWith.of_dist_le_mul (K := ‖|x|‖₊) fun f g ↦ ?_).continuous
        have h1 := hle_diff f.1 g.1; have h2 := hle_diff g.1 f.1; rw [norm_sub_rev] at h2
        have hdist : ‖f.1 - g.1‖ = dist f g := (dist_eq_norm f.1 g.1).symm
        rw [hdist] at h1 h2; rw [Real.dist_eq, abs_le, coe_nnNorm]; exact ⟨by linarith, by linarith⟩
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun f : DualUnitBall X ↦ sSup {r : ℝ | ∃ z : X, |z| ≤ |x| ∧ r = |f.1 z|}) hcont ‖x‖
        fun f ↦ by
          have hnn : 0 ≤ sSup {r : ℝ | ∃ z : X, |z| ≤ |x| ∧ r = |f.1 z|} := le_csSup
            (hbdd f.1 (abs_nonneg x)) ⟨0, by simp only [abs_zero]; exact abs_nonneg x, by simp⟩
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          refine (csSup_le (a := ‖f.1‖ * ‖|x|‖) (hne f.1 (abs_nonneg x)) ?_).trans ?_
          · rintro _ ⟨z, hzu, rfl⟩; exact (f.1.le_opNorm z).trans (mul_le_mul_of_nonneg_left
              (HasSolidNorm.solid (hzu.trans_eq (abs_abs x).symm)) (norm_nonneg _))
          · exact (mul_le_of_le_one_left (norm_nonneg _) (mem_dualUnitBall_iff.mp f.2)).trans_eq
              (norm_abs_eq_norm x)
    apply_nonneg' := fun x f ↦ le_csSup (hbdd f.1 (abs_nonneg x))
      ⟨0, by simp only [abs_zero]; exact abs_nonneg x, by simp⟩
    eq_zero_iff' := fun x ↦ ⟨fun h ↦ by
      by_contra hx0
      obtain ⟨g, hg1, hgx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx0)
      have hgx' : g x = ‖x‖ := by simpa using hgx
      have hgmem : g ∈ DualUnitBall X := mem_dualUnitBall_iff.mpr hg1.le
      have hval := DFunLike.congr_fun h ⟨g, hgmem⟩
      rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at hval
      change sSup {r : ℝ | ∃ z : X, |z| ≤ |x| ∧ r = |g z|} = 0 at hval
      have hge : ‖x‖ ≤ sSup {r : ℝ | ∃ z : X, |z| ≤ |x| ∧ r = |g z|} := by
        rw [← abs_of_nonneg (norm_nonneg x), ← hgx']
        exact le_csSup (hbdd g (abs_nonneg x)) ⟨x, le_rfl, rfl⟩
      rw [hval] at hge; exact hx0 (norm_le_zero_iff.mp hge), fun h ↦ by
      subst h; ext f; change sSup {r : ℝ | ∃ z : X, |z| ≤ |0| ∧ r = |f.1 z|} = 0
      simp only [abs_zero]; exact hzero f.1⟩
    map_smul' := fun c x ↦ by
      ext f; change sSup {r : ℝ | ∃ z : X, |z| ≤ |c • x| ∧ r = |f.1 z|} =
        |c| * sSup {r : ℝ | ∃ z : X, |z| ≤ |x| ∧ r = |f.1 z|}
      rw [VectorLattice.abs_smul]
      rcases eq_or_ne c 0 with rfl | hc
      · simp only [abs_zero, zero_smul, zero_mul]; exact hzero f.1
      · have hpos : 0 < |c| := abs_pos.mpr hc; refine le_antisymm ?_ ?_
        · refine csSup_le (hne _ (smul_nonneg hpos.le (abs_nonneg x))) ?_
          rintro _ ⟨z, hz, rfl⟩
          have hz' : |(|c|⁻¹ • z)| ≤ |x| := by
            rw [VectorLattice.abs_smul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
            exact (inv_smul_le_iff_of_pos hpos).mpr hz
          have hmem := le_csSup (hbdd f.1 (abs_nonneg x)) ⟨|c|⁻¹ • z, hz', rfl⟩
          have hscale : |f.1 z| = |c| * |f.1 (|c|⁻¹ • z)| := by
            rw [f.1.map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos), ← mul_assoc,
              mul_inv_cancel₀ hpos.ne', one_mul]
          rw [hscale]; exact mul_le_mul_of_nonneg_left hmem hpos.le
        · rw [← le_div_iff₀' hpos]; refine csSup_le (hne f.1 (abs_nonneg x)) ?_
          rintro _ ⟨z, hz, rfl⟩; rw [le_div_iff₀' hpos]
          have hcz : |(|c| • z)| ≤ |c| • |x| := by
            rw [VectorLattice.abs_smul, abs_of_nonneg hpos.le]
            exact smul_le_smul_of_nonneg_left hz hpos.le
          have hmem := le_csSup (hbdd f.1 (smul_nonneg hpos.le (abs_nonneg x))) ⟨|c| • z, hcz, rfl⟩
          rwa [f.1.map_smul, smul_eq_mul, abs_mul, abs_of_pos hpos] at hmem
    map_add_le' := fun x y f ↦ by
      change sSup {r : ℝ | ∃ z : X, |z| ≤ |x + y| ∧ r = |f.1 z|} ≤
        sSup {r : ℝ | ∃ z : X, |z| ≤ |x| ∧ r = |f.1 z|} +
        sSup {r : ℝ | ∃ z : X, |z| ≤ |y| ∧ r = |f.1 z|}
      refine csSup_le (hne f.1 (abs_nonneg _)) ?_; rintro _ ⟨z, hz, rfl⟩
      obtain ⟨z₁, z₂, hsum, hz₁, hz₂⟩ := VectorLattice.riesz_decomp_abs_le
        (abs_nonneg x) (abs_nonneg y) (hz.trans (abs_add_le x y))
      have h1 := le_csSup (hbdd f.1 (abs_nonneg x)) ⟨z₁, hz₁, rfl⟩
      have h2 := le_csSup (hbdd f.1 (abs_nonneg y)) ⟨z₂, hz₂, rfl⟩
      calc |f.1 z| = |f.1 z₁ + f.1 z₂| := by rw [hsum, map_add]
        _ ≤ |f.1 z₁| + |f.1 z₂| := abs_add_le _ _
        _ ≤ _ := add_le_add h1 h2
    mono_abs' := fun x y hxy f ↦ by
      change sSup {r : ℝ | ∃ z : X, |z| ≤ |x| ∧ r = |f.1 z|} ≤
        sSup {r : ℝ | ∃ z : X, |z| ≤ |y| ∧ r = |f.1 z|}
      refine csSup_le (hne f.1 (abs_nonneg x)) ?_; rintro _ ⟨z, hz, rfl⟩
      exact le_csSup (hbdd f.1 (abs_nonneg y)) ⟨z, hz.trans hxy, rfl⟩ }

/-- Evaluation formula for `LatticeNorm.dualBall X`. -/
theorem dualBall_apply (x : X) (f : DualUnitBall X) :
    dualBall X x f = sSup {r : ℝ | ∃ z : X, |z| ≤ |x| ∧ r = |f.1 z|} := rfl

/-- Riesz–Kantorovich splitting formula `dualBall X x f = f⁺(|x|) + (-f)⁺(|x|)`. -/
theorem dualBall_apply_eq_add_posPart (x : X) (f : DualUnitBall X) :
    dualBall X x f =
      sSup {r : ℝ | ∃ y : X, 0 ≤ y ∧ y ≤ |x| ∧ r = f.1 y} +
        sSup {r : ℝ | ∃ y : X, 0 ≤ y ∧ y ≤ |x| ∧ r = (-f.1) y} := by
  rw [dualBall_apply]
  set Spos := {r : ℝ | ∃ y : X, 0 ≤ y ∧ y ≤ |x| ∧ r = f.1 y}
  set Sneg := {r : ℝ | ∃ y : X, 0 ≤ y ∧ y ≤ |x| ∧ r = (-f.1) y}
  have hne_pos : Spos.Nonempty := ⟨0, 0, le_rfl, abs_nonneg x, by simp⟩
  have hne_neg : Sneg.Nonempty := ⟨0, 0, le_rfl, abs_nonneg x, by simp⟩
  have hbdd_pos : BddAbove Spos := ⟨‖f.1‖ * ‖x‖, by
    rintro _ ⟨y, hy0, hyx, rfl⟩
    have hyn := (HasSolidNorm.solid (abs_le_abs_of_nonneg hy0 hyx)).trans_eq (norm_abs_eq_norm x)
    exact (Real.le_norm_self _).trans
      ((f.1.le_opNorm y).trans (mul_le_mul_of_nonneg_left hyn (norm_nonneg _)))⟩
  have hbdd_neg : BddAbove Sneg := ⟨‖f.1‖ * ‖x‖, by
    rintro _ ⟨y, hy0, hyx, rfl⟩
    have hyn := (HasSolidNorm.solid (abs_le_abs_of_nonneg hy0 hyx)).trans_eq (norm_abs_eq_norm x)
    exact (Real.le_norm_self _).trans (((-f.1).le_opNorm y).trans
      ((mul_le_mul_of_nonneg_left hyn (norm_nonneg _)).trans_eq (by rw [norm_neg])))⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (dualAbsSet_nonempty f.1 (abs_nonneg x)) ?_
    rintro _ ⟨z, hzx, rfl⟩
    have hzp : z⁺ ≤ |x| := (sup_le (le_abs_self z) (abs_nonneg z)).trans hzx
    have hzn : z⁻ ≤ |x| := (sup_le (neg_le_abs z) (abs_nonneg z)).trans hzx
    have hp1 := le_csSup hbdd_pos ⟨z⁺, posPart_nonneg z, hzp, rfl⟩
    have hn1 := le_csSup hbdd_neg ⟨z⁻, negPart_nonneg z, hzn, rfl⟩
    have hp2 := le_csSup hbdd_neg ⟨z⁺, posPart_nonneg z, hzp, rfl⟩
    have hn2 := le_csSup hbdd_pos ⟨z⁻, negPart_nonneg z, hzn, rfl⟩
    have hfz : f.1 z = f.1 z⁺ + (-f.1) z⁻ := by
      rw [neg_apply, ← sub_eq_add_neg, ← map_sub, posPart_sub_negPart]
    have hnfz : -f.1 z = (-f.1) z⁺ + f.1 z⁻ := by rw [hfz, neg_apply, neg_apply]; ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨y₁, hy₁0, hy₁x, rfl⟩, h1⟩ :=
      exists_lt_of_lt_csSup hne_pos (sub_lt_self (sSup Spos) (half_pos hε))
    obtain ⟨_, ⟨y₂, hy₂0, hy₂x, rfl⟩, h2⟩ :=
      exists_lt_of_lt_csSup hne_neg (sub_lt_self (sSup Sneg) (half_pos hε))
    have habs_y : |y₁ - y₂| ≤ |x| := abs_le'.mpr ⟨(sub_le_self y₁ hy₂0).trans hy₁x,
      (neg_sub y₁ y₂).trans_le ((sub_le_self y₂ hy₁0).trans hy₂x)⟩
    have hmem : |f.1 (y₁ - y₂)| ≤ sSup (dualAbsSet f.1 |x|) :=
      le_csSup (dualAbsSet_bddAbove f.1 (abs_nonneg x)) ⟨y₁ - y₂, habs_y, rfl⟩
    have hsum_eq : f.1 y₁ + (-f.1) y₂ = f.1 (y₁ - y₂) := by rw [map_sub, neg_apply, sub_eq_add_neg]
    change sSup Spos + sSup Sneg ≤ sSup (dualAbsSet f.1 |x|) + ε
    linarith [le_abs_self (f.1 (y₁ - y₂))]

/-- The mixed norm induced by `LatticeNorm.dualBall X` coincides with the original norm on `X`. -/
@[simp, grind =] theorem norm_dualBall (x : X) : ‖dualBall X x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr fun f ↦ ?_
    have hnn : 0 ≤ dualBall X x f := (dualBall X).apply_nonneg x f
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, dualBall_apply]
    have hle : sSup (dualAbsSet f.1 |x|) ≤ ‖f.1‖ * ‖|x|‖ := csSup_le
      (dualAbsSet_nonempty f.1 (abs_nonneg x)) fun _ ⟨z, hzu, hr⟩ ↦ hr ▸ (f.1.le_opNorm z).trans
        (mul_le_mul_of_nonneg_left (HasSolidNorm.solid (hzu.trans_eq (abs_abs x).symm))
          (norm_nonneg _))
    exact hle.trans <| (mul_le_of_le_one_left (norm_nonneg _)
      (mem_dualUnitBall_iff.mp f.2)).trans_eq (norm_abs_eq_norm x)
  · by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨g, hg1, hgx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
      have hgx' : g x = ‖x‖ := by simpa using hgx
      have hgmem : g ∈ DualUnitBall X := mem_dualUnitBall_iff.mpr hg1.le
      have h1 : ‖x‖ ≤ dualBall X x ⟨g, hgmem⟩ := by
        rw [dualBall_apply, ← abs_of_nonneg (norm_nonneg x), ← hgx']
        exact le_csSup (dualAbsSet_bddAbove g (abs_nonneg x)) ⟨x, le_rfl, rfl⟩
      exact h1.trans <| (Real.le_norm_self _).trans ((dualBall X x).norm_coe_le_norm ⟨g, hgmem⟩)
end DualBallConstruction

section OrderCompletionExtension
private lemma map_abs_of_map_sup {X Z : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup Z] [Lattice Z] [Module ℝ Z] {ι : X →ₗ[ℝ] Z}
    (hι_sup : ∀ x y : X, ι (x ⊔ y) = ι x ⊔ ι y) (x : X) : ι |x| = |ι x| :=
  show ι (x ⊔ -x) = ι x ⊔ -ι x by rw [hι_sup, ι.map_neg]

private lemma map_le_map_iff_of_inj_sup {X Z : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup Z] [Lattice Z] [Module ℝ Z] {ι : X →ₗ[ℝ] Z}
    (hι_inj : Function.Injective ι) (hι_sup : ∀ x y : X, ι (x ⊔ y) = ι x ⊔ ι y)
    {x y : X} : ι x ≤ ι y ↔ x ≤ y := by
  rw [← sup_eq_right, ← hι_sup, hι_inj.eq_iff, sup_eq_right]

variable {X Z E : Type*}
  [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
  [AddCommGroup Z] [ConditionallyCompleteLattice Z] [IsOrderedAddMonoid Z]
  [Module ℝ Z] [PosSMulMono ℝ Z]
  [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- **Order-completion extension of a lattice norm**: given `p : LatticeNorm X E` into a Dedekind
complete vector lattice `E` and an injective `ℝ`-linear lattice map `ι : X →ₗ[ℝ] Z` into a
Dedekind complete vector lattice `Z` with majorizing and order-dense range,
`z ↦ sInf { p y | |z| ≤ ι y }` defines a lattice norm on `Z`. -/
@[expose] noncomputable def extendOfOrderCompletion (p : LatticeNorm X E) (ι : X →ₗ[ℝ] Z)
    (hι_inj : Function.Injective ι) (hι_sup : ∀ x y : X, ι (x ⊔ y) = ι x ⊔ ι y)
    (hι_maj : VectorLattice.IsMajorizing (Set.range ι))
    (hι_dense : VectorLattice.IsOrderDenseSet (Set.range ι)) : LatticeNorm Z E :=
  have hne : ∀ w : Z, {e : E | ∃ y : X, |w| ≤ ι y ∧ p y = e}.Nonempty := fun w ↦ by
    obtain ⟨_, ⟨y, rfl⟩, hwy⟩ := VectorLattice.isMajorizing_iff.mp hι_maj |w|
    exact ⟨p y, y, hwy, rfl⟩
  have hbdd : ∀ w : Z, BddBelow {e : E | ∃ y : X, |w| ≤ ι y ∧ p y = e} := fun _ ↦
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact p.apply_nonneg y⟩
  have hle_map : ∀ {a b : X}, ι a ≤ ι b ↔ a ≤ b := fun {a b} ↦ by
    rw [← sup_eq_right, ← hι_sup, hι_inj.eq_iff, sup_eq_right]
  have hzero : sInf {e : E | ∃ y : X, |(0 : Z)| ≤ ι y ∧ p y = e} = 0 := le_antisymm
    (csInf_le (hbdd 0) ⟨0, by simp, p.map_zero⟩)
    (le_csInf (hne 0) fun _ ⟨_, _, he⟩ ↦ he ▸ p.apply_nonneg _)
  { toFun := fun z ↦ sInf {e : E | ∃ y : X, |z| ≤ ι y ∧ p y = e}
    apply_nonneg' := fun z ↦ le_csInf (hne z) fun _ ⟨_, _, he⟩ ↦ he ▸ p.apply_nonneg _
    eq_zero_iff' := fun z ↦ ⟨fun hz ↦ by
      by_contra hzne
      have hzpos : 0 < |z| := lt_of_le_of_ne (abs_nonneg z) <|
        Ne.symm fun h ↦ hzne <| le_antisymm ((le_abs_self z).trans_eq h)
          (neg_nonpos.mp ((neg_le_abs z).trans_eq h))
      obtain ⟨_, ⟨x, rfl⟩, hwx0, hwxz⟩ := VectorLattice.isOrderDenseSet_iff.mp hι_dense |z| hzpos
      have hxpos : 0 < x := lt_of_le_of_ne (hle_map.mp (by rw [ι.map_zero]; exact hwx0.le))
        fun h0 ↦ hwx0.ne' (h0 ▸ ι.map_zero)
      have hpx_pos : 0 < p x := p.apply_pos_iff.mpr hxpos.ne'
      have hpx_le : p x ≤ sInf {e : E | ∃ y : X, |z| ≤ ι y ∧ p y = e} := le_csInf (hne z)
        fun _ ⟨y, hzy, he⟩ ↦ he ▸ p.mono_of_nonneg hxpos.le (hle_map.mp (hwxz.trans hzy))
      rw [hz] at hpx_le; exact hpx_pos.not_ge hpx_le, fun hz ↦ by subst hz; exact hzero⟩
    map_smul' := fun c z ↦ by
      rcases eq_or_ne c 0 with rfl | hc
      · simpa only [zero_smul, abs_zero] using hzero
      · have hpos : 0 < |c| := abs_pos.mpr hc
        have heq : |c • z| = |c| • |z| := VectorLattice.abs_smul c z
        refine le_antisymm ?_ ?_
        · have hle : |c|⁻¹ • sInf {e : E | ∃ y : X, |c • z| ≤ ι y ∧ p y = e} ≤
              sInf {e : E | ∃ y : X, |z| ≤ ι y ∧ p y = e} := by
            refine le_csInf (hne z) fun e ⟨y, hzy, hy⟩ ↦ ?_
            rw [← hy, ← inv_smul_smul₀ hpos.ne' (p y)]
            refine smul_le_smul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le)
            have hcy : |c • z| ≤ ι (|c| • y) := by
              rw [heq, ι.map_smul]; exact smul_le_smul_of_nonneg_left hzy hpos.le
            exact (csInf_le (hbdd (c • z)) ⟨|c| • y, hcy, rfl⟩).trans_eq
              (by rw [p.map_smul, abs_of_pos hpos])
          simpa only [smul_inv_smul₀ hpos.ne'] using smul_le_smul_of_nonneg_left hle hpos.le
        · refine le_csInf (hne (c • z)) fun e ⟨y, hczy, hy⟩ ↦ ?_
          rw [← hy]
          have hzy : |z| ≤ ι (|c|⁻¹ • y) := by
            rw [ι.map_smul, ← inv_smul_smul₀ hpos.ne' |z|]
            exact smul_le_smul_of_nonneg_left (heq ▸ hczy) (inv_nonneg.mpr hpos.le)
          have h1 : sInf {e : E | ∃ y : X, |z| ≤ ι y ∧ p y = e} ≤ |c|⁻¹ • p y :=
            (csInf_le (hbdd z) ⟨|c|⁻¹ • y, hzy, rfl⟩).trans_eq
              (by rw [p.map_smul, abs_of_pos (inv_pos.mpr hpos)])
          simpa only [smul_inv_smul₀ hpos.ne'] using smul_le_smul_of_nonneg_left h1 hpos.le
    map_add_le' := fun z₁ z₂ ↦ by
      have hstep : ∀ e₂ ∈ {e : E | ∃ y : X, |z₂| ≤ ι y ∧ p y = e},
          sInf {e : E | ∃ y : X, |z₁ + z₂| ≤ ι y ∧ p y = e} - e₂ ≤
            sInf {e : E | ∃ y : X, |z₁| ≤ ι y ∧ p y = e} := by
        rintro _ ⟨y₂, hy₂, rfl⟩
        refine le_csInf (hne z₁) ?_; rintro _ ⟨y₁, hy₁, rfl⟩
        refine sub_le_iff_le_add.mpr ?_
        have hbound : |z₁ + z₂| ≤ ι (y₁ + y₂) :=
          (abs_add_le z₁ z₂).trans ((add_le_add hy₁ hy₂).trans_eq (map_add ι y₁ y₂).symm)
        exact (csInf_le (hbdd (z₁ + z₂)) ⟨y₁ + y₂, hbound, rfl⟩).trans (p.map_add_le y₁ y₂)
      exact sub_le_iff_le_add'.mp <| le_csInf (hne z₂) fun e₂ he₂ ↦
        sub_le_iff_le_add.mpr (add_comm (sInf {e : E | ∃ y : X, |z₁| ≤ ι y ∧ p y = e}) e₂ ▸
          sub_le_iff_le_add.mp (hstep e₂ he₂))
    mono_abs' := fun _ z₂ hle ↦
      le_csInf (hne z₂) fun _ ⟨y, hzy, he⟩ ↦ csInf_le (hbdd _) ⟨y, hle.trans hzy, he⟩ }

/-- Evaluation formula for `LatticeNorm.extendOfOrderCompletion`. -/
theorem extendOfOrderCompletion_apply (p : LatticeNorm X E) (ι : X →ₗ[ℝ] Z)
    (hι_inj : Function.Injective ι) (hι_sup : ∀ x y : X, ι (x ⊔ y) = ι x ⊔ ι y)
    (hι_maj : VectorLattice.IsMajorizing (Set.range ι))
    (hι_dense : VectorLattice.IsOrderDenseSet (Set.range ι)) (z : Z) :
    p.extendOfOrderCompletion ι hι_inj hι_sup hι_maj hι_dense z =
      sInf {e : E | ∃ y : X, |z| ≤ ι y ∧ p y = e} := rfl

/-- `extendOfOrderCompletion` extends `p` along `ι`: `p^δ (ι x) = p x`. -/
@[simp, grind =] theorem extendOfOrderCompletion_apply_coe (p : LatticeNorm X E) (ι : X →ₗ[ℝ] Z)
    (hι_inj : Function.Injective ι) (hι_sup : ∀ x y : X, ι (x ⊔ y) = ι x ⊔ ι y)
    (hι_maj : VectorLattice.IsMajorizing (Set.range ι))
    (hι_dense : VectorLattice.IsOrderDenseSet (Set.range ι)) (x : X) :
    p.extendOfOrderCompletion ι hι_inj hι_sup hι_maj hι_dense (ι x) = p x := by
  rw [extendOfOrderCompletion_apply]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact p.apply_nonneg u⟩
      ⟨|x|, by rw [map_abs_of_map_sup hι_sup], p.map_abs x⟩
  · obtain ⟨_, ⟨y₀, rfl⟩, hy₀⟩ := VectorLattice.isMajorizing_iff.mp hι_maj |ι x|
    refine le_csInf ⟨p y₀, y₀, hy₀, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [← map_abs_of_map_sup hι_sup, map_le_map_iff_of_inj_sup hι_inj hι_sup] at hy
    exact (p.map_abs x).symm.trans_le (p.mono_of_nonneg (abs_nonneg x) hy)
end OrderCompletionExtension
end LatticeNorm

/-! ### Section 6: Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Diagonal lattice norm `x ↦ (|x|, |x|)` from `ℝ` into `ℝ × ℝ`. -/
@[expose] def diagLatticeNormReal : LatticeNorm ℝ (ℝ × ℝ) where
  toFun x := (|x|, |x|)
  apply_nonneg' x := ⟨abs_nonneg x, abs_nonneg x⟩
  eq_zero_iff' x := by simp [Prod.ext_iff]
  map_smul' c x := by ext <;> simp [abs_mul]
  map_add_le' x y := ⟨abs_add_le x y, abs_add_le x y⟩
  mono_abs' _ _ h := ⟨h, h⟩

@[simp, grind =] lemma diagLatticeNormReal_apply (x : ℝ) :
    diagLatticeNormReal x = (|x|, |x|) := rfl

/-- Negative decomposability witness: `diagLatticeNormReal` is not decomposable. -/
theorem not_isDecomposable_diagLatticeNormReal :
    ¬ diagLatticeNormReal.toVectorLatticeNorm.IsDecomposable := by
  intro hdec
  have h1 : diagLatticeNormReal.toVectorLatticeNorm (1 : ℝ) =
      ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    simp [diagLatticeNormReal]
  obtain ⟨x₁, _, _, hx₁, _⟩ := hdec (x := (1 : ℝ)) (e₁ := ((1 : ℝ), (0 : ℝ)))
    (e₂ := ((0 : ℝ), (1 : ℝ))) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ h1
  have hfst : |x₁| = 1 := congrArg Prod.fst hx₁
  have hsnd : |x₁| = 0 := congrArg Prod.snd hx₁
  linarith

/-- Negative `IsOPContinuous` witness: `LatticeNorm.ofNorm (ℕ →ᵇ ℝ)` is not order-to-$p$
continuous (`f n k = if k < n then 0 else 1` satisfies `f_n ↓ 0` while `‖f_n‖ = 1`). -/
theorem not_isOPContinuous_ofNorm_nat_bcf :
    ¬ (LatticeNorm.ofNorm (ℕ →ᵇ ℝ)).IsOPContinuous := by
  intro hoc
  let f : ℕ → (ℕ →ᵇ ℝ) := fun n ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun k : ℕ ↦ if k < n then (0 : ℝ) else 1) continuous_of_discreteTopology 1 fun k ↦ by
        split_ifs <;> norm_num
  have hf_apply : ∀ n k, f n k = if k < n then (0 : ℝ) else 1 := fun _ _ ↦ rfl
  have hf_down : VectorLattice.TendstoDown f 0 := by
    refine ⟨fun m n hmn k ↦ ?_, ⟨?_, fun g hg k ↦ ?_⟩⟩
    · change f n k ≤ f m k; rw [hf_apply, hf_apply]; split_ifs <;> linarith
    · rintro _ ⟨n, rfl⟩ k; change (0 : ℝ) ≤ f n k; rw [hf_apply]; split_ifs <;> norm_num
    · have hgk := hg (Set.mem_range_self (k + 1)) k; change g k ≤ f (k + 1) k at hgk
      have hlt : k < k + 1 := Nat.lt_succ_self k
      rwa [hf_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hgk
  have hnorm_ord : VectorLattice.OrderTendsto (fun n : ℕ ↦ ‖f n‖) 0 := by
    simpa only [Function.comp_def, LatticeNorm.ofNorm_apply] using
      hoc f (VectorLattice.OrderTendsto.of_tendstoDown hf_down)
  have hfn_norm : ∀ n : ℕ, ‖f n‖ = 1 := fun n ↦ le_antisymm
    ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun k ↦ by
      rw [Real.norm_eq_abs, hf_apply]; split_ifs <;> simp)
    (by
      have h1 := (f n).norm_coe_le_norm n
      rwa [hf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl n), norm_one] at h1)
  have heq : (fun n : ℕ ↦ ‖f n‖) = fun _ ↦ (1 : ℝ) := funext hfn_norm
  exact one_ne_zero ((VectorLattice.orderTendsto_const (1 : ℝ)).unique (heq ▸ hnorm_ord))

/-- Proper majorizing and order-dense Riesz subspace of `ℕ → ℝ`: sequences eventually constant on
adjacent pairs `(2 * n, 2 * n + 1)`. -/
def evenOddTailSubspace : VectorLattice.VectorSublattice (ℕ → ℝ) where
  carrier := {f : ℕ → ℝ | ∃ N : ℕ, ∀ n ≥ N, f (2 * n) = f (2 * n + 1)}
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := fun {f g} ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨max N₁ N₂, fun n hn ↦ by
    simp only [Pi.add_apply, h₁ n ((le_max_left N₁ N₂).trans hn),
      h₂ n ((le_max_right N₁ N₂).trans hn)]⟩
  smul_mem' := fun c {f} ⟨N, h⟩ ↦ ⟨N, fun n hn ↦ by simp only [Pi.smul_apply, h n hn]⟩
  sup_mem' := fun {f g} ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨max N₁ N₂, fun n hn ↦ by
    simp only [Pi.sup_apply, h₁ n ((le_max_left N₁ N₂).trans hn),
      h₂ n ((le_max_right N₁ N₂).trans hn)]⟩
  inf_mem' := fun {f g} ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨max N₁ N₂, fun n hn ↦ by
    simp only [Pi.inf_apply, h₁ n ((le_max_left N₁ N₂).trans hn),
      h₂ n ((le_max_right N₁ N₂).trans hn)]⟩

/-- `n ↦ (-1 : ℝ) ^ n` does not belong to `evenOddTailSubspace`, showing it is a proper subspace. -/
theorem neg_one_pow_not_mem_evenOddTailSubspace :
    (fun n : ℕ ↦ (-1 : ℝ) ^ n) ∉ evenOddTailSubspace := by
  rintro ⟨N, hN⟩; have h := hN N le_rfl; norm_num [pow_add, pow_mul] at h

/-- `evenOddTailSubspace` is majorizing in `ℕ → ℝ`. -/
theorem isMajorizing_evenOddTailSubspace :
    VectorLattice.IsMajorizing (evenOddTailSubspace : Set (ℕ → ℝ)) := by
  rw [VectorLattice.isMajorizing_iff]; intro g
  refine ⟨fun k ↦ max (g (2 * (k / 2))) (g (2 * (k / 2) + 1)), ⟨0, fun n _ ↦ ?_⟩, fun k ↦ ?_⟩
  · have h1 : (2 * n) / 2 = n := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    dsimp only; rw [h1, h2]
  · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hm : (2 * m) / 2 = m := by omega
      dsimp only; rw [hm]; exact le_max_left _ _
    · have hm : (2 * m + 1) / 2 = m := by omega
      dsimp only; rw [hm]; exact le_max_right _ _

/-- `evenOddTailSubspace` is order-dense in `ℕ → ℝ`. -/
theorem isOrderDenseSet_evenOddTailSubspace :
    VectorLattice.IsOrderDenseSet (evenOddTailSubspace : Set (ℕ → ℝ)) := by
  rw [VectorLattice.isOrderDenseSet_iff]; intro f hf
  have hex : ∃ k : ℕ, 0 < f k := by
    by_contra h; push Not at h; exact hf.ne' (funext fun k ↦ le_antisymm (h k) (hf.le k))
  obtain ⟨k, hk⟩ := hex
  refine ⟨Pi.single k (f k), ⟨k + 1, fun n hn ↦ ?_⟩, ?_, ?_⟩
  · rw [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) (by omega),
      Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) (by omega)]
  · refine lt_of_le_of_ne (fun j ↦ ?_) fun h0 ↦ hk.ne' (by simpa using (congrFun h0 k).symm)
    by_cases hjk : j = k
    · subst hjk; simp [hk.le]
    · change (0 : ℝ) ≤ (Pi.single k (f k) : ℕ → ℝ) j
      rw [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk]
  · intro j; by_cases hjk : j = k
    · subst hjk; simp
    · change (Pi.single k (f k) : ℕ → ℝ) j ≤ f j
      rw [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk]; exact hf.le j

/-- Non-trivial infinite-dimensional order-completion extension of
`(LatticeNorm.abs (ℕ → ℝ)).restrict evenOddTailSubspace` to `ℕ → ℝ`. -/
noncomputable def extendEvenOddTailLatticeNorm : LatticeNorm (ℕ → ℝ) (ℕ → ℝ) :=
  ((LatticeNorm.abs (ℕ → ℝ)).restrict evenOddTailSubspace).extendOfOrderCompletion
    evenOddTailSubspace.toSubmodule.subtype (Submodule.subtype_injective _) (fun _ _ ↦ rfl)
    (by
      rw [Submodule.coe_subtype, Subtype.range_coe_subtype]
      exact isMajorizing_evenOddTailSubspace)
    (by
      rw [Submodule.coe_subtype, Subtype.range_coe_subtype]
      exact isOrderDenseSet_evenOddTailSubspace)

@[simp] theorem extendEvenOddTailLatticeNorm_apply_coe (y : ↥evenOddTailSubspace) :
    extendEvenOddTailLatticeNorm (y : ℕ → ℝ) = |y.1| := by
  change (((LatticeNorm.abs (ℕ → ℝ)).restrict evenOddTailSubspace).extendOfOrderCompletion
    evenOddTailSubspace.toSubmodule.subtype _ _ _ _
    (evenOddTailSubspace.toSubmodule.subtype y)) = |y.1|
  simpa only [LatticeNorm.restrict_apply, LatticeNorm.abs_apply] using
    ((LatticeNorm.abs (ℕ → ℝ)).restrict evenOddTailSubspace).extendOfOrderCompletion_apply_coe
      evenOddTailSubspace.toSubmodule.subtype (Submodule.subtype_injective _) (fun _ _ ↦ rfl)
      _ _ y

/-- Positive witness: `MixedNormedSpace (LatticeNorm.dualBall (Fin 2 → ℝ))` is a solid normed
vector lattice recovering the `ℓ^∞_2` norm. -/
theorem norm_toMixedNormedSpace_dualBall_fin_two (x : Fin 2 → ℝ) :
    ‖MixedNormedSpace.toMixedNormedSpace (LatticeNorm.dualBall (Fin 2 → ℝ)).toVectorLatticeNorm x‖ =
      ‖x‖ := by
  rw [MixedNormedSpace.norm_toMixedNormedSpace, LatticeNorm.toVectorLatticeNorm_apply,
    LatticeNorm.norm_dualBall]

end Witnesses

end PaperLib

end

