module

public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Topology.Algebra.Group.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finsupp.Pointwise

/-!
# Discrete Mask Laplacians and Finite Propagation on Lattices

This module develops lattice translation operators `PaperLib.Dynamics.shiftMap` on `G → R` and
`PaperLib.Dynamics.shiftOp` on finitely supported configurations `G →₀ R`, discrete mask
Laplacians `PaperLib.Dynamics.laplacianMap` and `PaperLib.Dynamics.laplacianOp`, their
identification with global sliding-block codes (`SymbolicDynamics.FullShift.slidingBlockCode`),
standard two-dimensional neighborhood masks on `ℤ × ℤ` (`PaperLib.Dynamics.mooreMask`,
`PaperLib.Dynamics.vonNeumannMask`, `PaperLib.Dynamics.diagonalMask`), and the
finite-propagation (discrete light-cone) support bounds.

## Main definitions

* `PaperLib.Dynamics.shiftMap`, `PaperLib.Dynamics.shiftOp`: lattice translation operators
  `(S_a u)(x) = u(x - a)` on `G → R` and `G →₀ R`.
* `PaperLib.Dynamics.laplacianMap`, `PaperLib.Dynamics.laplacianOp`: discrete mask Laplacians
  `L_M = ∑ a ∈ M, S_a - |M| • I` on `G → R` and `G →₀ R`.
* `PaperLib.Dynamics.laplacianWindow`, `PaperLib.Dynamics.laplacianLocalRule`: finite neighborhood
  window and local sliding-block rule on `G → R`.
* `PaperLib.Dynamics.mooreMask`, `PaperLib.Dynamics.vonNeumannMask`,
  `PaperLib.Dynamics.diagonalMask`: the eight-neighbor Moore mask, four-neighbor axial von
  Neumann mask, and four-neighbor diagonal mask on `ℤ × ℤ`.
* `PaperLib.Dynamics.minkowskiPow`: `n`-fold Minkowski mask sum on `G`.

## Main results

* `PaperLib.Dynamics.shiftMap_comp`, `PaperLib.Dynamics.shiftOp_comp`,
  `PaperLib.Dynamics.commute_shiftMap`, `PaperLib.Dynamics.commute_shiftOp`,
  `PaperLib.Dynamics.support_shiftOp`, `PaperLib.Dynamics.commute_laplacianMap_shiftMap`,
  `PaperLib.Dynamics.commute_laplacianOp_shiftOp`: algebraic translation and commutation APIs.
* `PaperLib.Dynamics.laplacianMap_eq_slidingBlockCode`, `PaperLib.Dynamics.continuous_laplacianMap`,
  `PaperLib.Dynamics.continuous_laplacianMap_of_discrete`, `PaperLib.Dynamics.laplacianMap_shift`:
  sliding-block realization, prodiscrete continuity, and shift equivariance.
* `PaperLib.Dynamics.support_laplacianOp_subset`,
  `PaperLib.Dynamics.support_laplacianOp_pow_subset`,
  `PaperLib.Dynamics.support_perturbation_sub_subset`,
  `PaperLib.Dynamics.support_laplacianOp_pow_rect_subset`: finite propagation speed (discrete
  light cone) and rectangular support growth bounds.

## References

* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics,
  American Mathematical Society, 1996, `doi:10.1090/cbms/092`.
* G. A. Hedlund, *Endomorphisms and automorphisms of the shift dynamical system*,
  Math. Systems Theory **3** (1969), 320–375, `doi:10.1007/bf01691062`.
* T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer Monographs
  in Mathematics, Springer, 2010, `doi:10.1007/978-3-642-14034-1`.
-/

public section

namespace PaperLib.Dynamics

open Pointwise

/-! ### Lattice translation operators -/

section Translations

variable {G R : Type*} [AddCommGroup G] [Semiring R]

/-- Lattice translation operator on `G → R`, mapping `u` to `x ↦ u (x - a)`. -/
def shiftMap (a : G) : Module.End R (G → R) where
  toFun u x := u (x - a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `shiftMap`. -/
theorem shiftMap_def (a : G) (u : G → R) :
    shiftMap (R := R) a u = fun x ↦ u (x - a) := by rfl

/-- Pointwise evaluation of `shiftMap`. -/
@[simp, grind =]
theorem shiftMap_apply (a : G) (u : G → R) (x : G) :
    shiftMap (R := R) a u x = u (x - a) := by rfl

/-- Translating by `0` is the identity operator on `G → R`. -/
@[simp]
theorem shiftMap_zero : shiftMap (G := G) (R := R) 0 = 1 := by
  ext u x
  simp

/-- Composition of lattice translations on `G → R` adds the shift vectors. -/
@[simp]
theorem shiftMap_comp (a b : G) :
    shiftMap (R := R) a ∘ₗ shiftMap (R := R) b = shiftMap (R := R) (a + b) := by
  ext u x
  simp [sub_sub]

/-- Multiplication in `Module.End R (G → R)` of lattice translations adds the shift vectors. -/
@[simp]
theorem shiftMap_mul (a b : G) :
    shiftMap (R := R) a * shiftMap (R := R) b = shiftMap (R := R) (a + b) :=
  shiftMap_comp a b

/-- Iterating `shiftMap a` `k` times scales the translation vector by `k`. -/
@[simp]
theorem shiftMap_pow (a : G) (k : ℕ) :
    shiftMap (R := R) a ^ k = shiftMap (R := R) (k • a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, shiftMap_mul, succ_nsmul, add_comm]

/-- Lattice translations on `G → R` pairwise commute. -/
theorem commute_shiftMap (a b : G) :
    Commute (shiftMap (R := R) a) (shiftMap (R := R) b) := by
  simp only [Commute, SemiconjBy, shiftMap_mul]
  rw [add_comm]

/-- Lattice translation operator on finitely supported configurations `G →₀ R`, mapping `u` to
`x ↦ u (x - a)`. -/
noncomputable def shiftOp (a : G) : Module.End R (G →₀ R) :=
  Finsupp.lmapDomain R R (· + a)

/-- Definitional expansion of `shiftOp`. -/
theorem shiftOp_def (a : G) (u : G →₀ R) :
    shiftOp (R := R) a u = Finsupp.mapDomain (· + a) u := by rfl

/-- Pointwise evaluation of `shiftOp`. -/
@[simp, grind =]
theorem shiftOp_apply (a : G) (u : G →₀ R) (x : G) :
    shiftOp (R := R) a u x = u (x - a) := by
  have hx : x = (x - a) + a := (sub_add_cancel x a).symm
  rw [shiftOp_def]
  nth_rw 1 [hx]
  exact Finsupp.mapDomain_apply_of_injective (add_left_injective a) u (x - a)

/-- Coercion of `shiftOp a u` to `G → R` coincides with `shiftMap a ⇑u`. -/
@[simp]
theorem coe_shiftOp (a : G) (u : G →₀ R) :
    ⇑(shiftOp (R := R) a u) = shiftMap (R := R) a u := by
  ext x
  exact shiftOp_apply a u x

/-- Translating by `0` is the identity operator on `G →₀ R`. -/
@[simp]
theorem shiftOp_zero : shiftOp (G := G) (R := R) 0 = 1 := by
  ext u x
  simp

/-- Composition of lattice translations on `G →₀ R` adds the shift vectors. -/
@[simp]
theorem shiftOp_comp (a b : G) :
    shiftOp (R := R) a ∘ₗ shiftOp (R := R) b = shiftOp (R := R) (a + b) := by
  ext u x
  simp [sub_sub]

/-- Multiplication in `Module.End R (G →₀ R)` of lattice translations adds the shift vectors. -/
@[simp]
theorem shiftOp_mul (a b : G) :
    shiftOp (R := R) a * shiftOp (R := R) b = shiftOp (R := R) (a + b) :=
  shiftOp_comp a b

/-- Iterating `shiftOp a` `k` times scales the translation vector by `k`. -/
@[simp]
theorem shiftOp_pow (a : G) (k : ℕ) :
    shiftOp (R := R) a ^ k = shiftOp (R := R) (k • a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, shiftOp_mul, succ_nsmul, add_comm]

/-- Lattice translations on `G →₀ R` pairwise commute. -/
theorem commute_shiftOp (a b : G) :
    Commute (shiftOp (R := R) a) (shiftOp (R := R) b) := by
  simp only [Commute, SemiconjBy, shiftOp_mul]
  rw [add_comm]

/-- Support of a translated finitely supported configuration `shiftOp a u`. -/
@[simp]
theorem support_shiftOp [DecidableEq G] (a : G) (u : G →₀ R) :
    (shiftOp (R := R) a u).support = u.support + {a} := by
  ext x
  rw [Finsupp.mem_support_iff, shiftOp_apply, Finset.mem_add]
  constructor
  · intro hx
    exact ⟨x - a, Finsupp.mem_support_iff.mpr hx, a, Finset.mem_singleton_self a,
      sub_add_cancel x a⟩
  · rintro ⟨y, hy, w, hw, rfl⟩
    rw [Finset.mem_singleton] at hw
    subst hw
    rw [add_sub_cancel_right]
    exact Finsupp.mem_support_iff.mp hy

end Translations

/-! ### Discrete mask Laplacians and sliding-block bridge -/

section Laplacian

variable {G R : Type*} [AddCommGroup G] [CommRing R]

/-- Discrete mask Laplacian on `G → R` associated with a finite neighborhood mask `M : Finset G`,
defined by `(L_M u)(x) = ∑ a ∈ M, u (x - a) - |M| * u x`. -/
def laplacianMap (M : Finset G) : Module.End R (G → R) :=
  ∑ a ∈ M, shiftMap (R := R) a - (M.card : R) • 1

/-- Definitional expansion of `laplacianMap`. -/
theorem laplacianMap_def (M : Finset G) :
    laplacianMap (R := R) M = ∑ a ∈ M, shiftMap (R := R) a - (M.card : R) • 1 := by rfl

/-- Pointwise evaluation of `laplacianMap`. -/
@[simp, grind =]
theorem laplacianMap_apply (M : Finset G) (u : G → R) (x : G) :
    laplacianMap (R := R) M u x = ∑ a ∈ M, u (x - a) - (M.card : R) * u x := by
  classical
  have hsum : (∑ a ∈ M, shiftMap (R := R) a) u x = ∑ a ∈ M, u (x - a) := by
    induction M using Finset.induction_on with
    | empty => simp
    | insert a M ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearMap.add_apply, Pi.add_apply, ih,
        shiftMap_apply]
  rw [laplacianMap_def, LinearMap.sub_apply, Pi.sub_apply, hsum, LinearMap.smul_apply,
    one_apply_eq_self, Pi.smul_apply, smul_eq_mul]

/-- Discrete mask Laplacian on finitely supported configurations `G →₀ R`, defined by
`L_M = ∑ a ∈ M, shiftOp a - |M| • 1`. -/
noncomputable def laplacianOp (M : Finset G) : Module.End R (G →₀ R) :=
  ∑ a ∈ M, shiftOp (R := R) a - (M.card : R) • 1

/-- Definitional expansion of `laplacianOp`. -/
theorem laplacianOp_def (M : Finset G) :
    laplacianOp (R := R) M = ∑ a ∈ M, shiftOp (R := R) a - (M.card : R) • 1 := by rfl

/-- Pointwise evaluation of `laplacianOp`. -/
@[simp, grind =]
theorem laplacianOp_apply (M : Finset G) (u : G →₀ R) (x : G) :
    laplacianOp (R := R) M u x = ∑ a ∈ M, u (x - a) - (M.card : R) * u x := by
  classical
  have hsum : ((∑ a ∈ M, shiftOp (R := R) a) u) x = ∑ a ∈ M, u (x - a) := by
    induction M using Finset.induction_on with
    | empty => simp
    | insert a M ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearMap.add_apply, Finsupp.coe_add,
        Pi.add_apply, ih, shiftOp_apply]
  rw [laplacianOp_def, LinearMap.sub_apply, Finsupp.coe_sub, Pi.sub_apply, hsum,
    LinearMap.smul_apply, one_apply_eq_self, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Coercion of `laplacianOp M u` to `G → R` coincides with `laplacianMap M ⇑u`. -/
@[simp]
theorem coe_laplacianOp (M : Finset G) (u : G →₀ R) :
    ⇑(laplacianOp (R := R) M u) = laplacianMap (R := R) M u := by
  ext x
  simp

/-- `laplacianMap M` commutes with every lattice translation `shiftMap a`. -/
theorem commute_laplacianMap_shiftMap (M : Finset G) (a : G) :
    Commute (laplacianMap (R := R) M) (shiftMap (R := R) a) := by
  rw [laplacianMap_def]
  refine Commute.sub_left (Commute.sum_left M _ _ fun b _ ↦ commute_shiftMap b a) ?_
  exact Commute.smul_left (Commute.one_left _) _

/-- `laplacianOp M` commutes with every lattice translation `shiftOp a`. -/
theorem commute_laplacianOp_shiftOp (M : Finset G) (a : G) :
    Commute (laplacianOp (R := R) M) (shiftOp (R := R) a) := by
  rw [laplacianOp_def]
  refine Commute.sub_left
    (Commute.sum_left M _ (shiftOp (R := R) a) fun b _ ↦ commute_shiftOp b a) ?_
  exact Commute.smul_left (Commute.one_left _) _

/-- Neighborhood window `insert 0 (M.image (- ·))` realizing `laplacianMap M` as a global
sliding-block code on `G → R`. -/
def laplacianWindow [DecidableEq G] (M : Finset G) : Finset G :=
  insert 0 (M.image (- ·))

/-- Definitional expansion of `laplacianWindow`. -/
theorem laplacianWindow_def [DecidableEq G] (M : Finset G) :
    laplacianWindow M = insert 0 (M.image (- ·)) := by rfl

/-- `0` belongs to `laplacianWindow M`. -/
@[simp]
theorem zero_mem_laplacianWindow [DecidableEq G] (M : Finset G) :
    (0 : G) ∈ laplacianWindow M :=
  Finset.mem_insert_self 0 _

/-- For every `a ∈ M`, `-a` belongs to `laplacianWindow M`. -/
theorem neg_mem_laplacianWindow [DecidableEq G] {M : Finset G} {a : G} (ha : a ∈ M) :
    -a ∈ laplacianWindow M :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)

/-- Local rule `(laplacianWindow M → R) → R` inducing `laplacianMap M` as a sliding-block
code. -/
def laplacianLocalRule [DecidableEq G] (M : Finset G) (w : laplacianWindow M → R) : R :=
  ∑ a : M, w ⟨-a.1, neg_mem_laplacianWindow a.2⟩ - (M.card : R) * w ⟨0, zero_mem_laplacianWindow M⟩

/-- Definitional expansion of `laplacianLocalRule`. -/
theorem laplacianLocalRule_def [DecidableEq G] (M : Finset G) (w : laplacianWindow M → R) :
    laplacianLocalRule (R := R) M w =
      ∑ a : M, w ⟨-a.1, neg_mem_laplacianWindow a.2⟩ -
        (M.card : R) * w ⟨0, zero_mem_laplacianWindow M⟩ := by rfl

/-- `laplacianMap M` coincides with the global sliding-block code on `laplacianWindow M` with
local rule `laplacianLocalRule M`. -/
theorem laplacianMap_eq_slidingBlockCode [DecidableEq G] (M : Finset G) :
    ⇑(laplacianMap (R := R) M) =
      SymbolicDynamics.FullShift.slidingBlockCode (laplacianWindow M)
        (laplacianLocalRule (R := R) M) := by
  ext u x
  rw [laplacianMap_apply, SymbolicDynamics.FullShift.slidingBlockCode_apply,
    laplacianLocalRule_def, ← Finset.sum_coe_sort M (fun a ↦ u (x - a))]
  simp only [sub_eq_add_neg, add_zero]

/-- `laplacianMap M` is continuous on `G → R` for any topological ring or additive topological
group `R` with continuous addition and negation. -/
@[fun_prop]
theorem continuous_laplacianMap [TopologicalSpace R] [ContinuousAdd R] [ContinuousNeg R]
    (M : Finset G) : Continuous (laplacianMap (R := R) M) := by
  classical
  rw [laplacianMap_eq_slidingBlockCode]
  refine SymbolicDynamics.FullShift.continuous_slidingBlockCode (laplacianWindow M) ?_
  have hfun : laplacianLocalRule (R := R) M = fun w : laplacianWindow M → R ↦
      ∑ a : M, w ⟨-a.1, neg_mem_laplacianWindow a.2⟩ +
        (-(M.card • w ⟨0, zero_mem_laplacianWindow M⟩)) := by
    ext w
    rw [laplacianLocalRule_def, sub_eq_add_neg, nsmul_eq_mul]
  rw [hfun]
  fun_prop

/-- `laplacianMap M` is continuous on `G → R` when `R` carries the discrete topology. -/
theorem continuous_laplacianMap_of_discrete [TopologicalSpace R] [DiscreteTopology R]
    (M : Finset G) : Continuous (laplacianMap (R := R) M) := by
  classical
  rw [laplacianMap_eq_slidingBlockCode]
  exact SymbolicDynamics.FullShift.continuous_slidingBlockCode_of_discrete _ _

/-- `laplacianMap M` commutes with every lattice shift `SymbolicDynamics.FullShift.shift g`. -/
theorem laplacianMap_shift (M : Finset G) (g : G) (u : G → R) :
    laplacianMap (R := R) M (SymbolicDynamics.FullShift.shift g u) =
      SymbolicDynamics.FullShift.shift g (laplacianMap (R := R) M u) := by
  classical
  have h := SymbolicDynamics.FullShift.slidingBlockCode_shift
    (laplacianWindow M) (laplacianLocalRule (R := R) M) g u
  simpa [laplacianMap_eq_slidingBlockCode] using h

end Laplacian

/-! ### Standard two-dimensional neighborhood masks on `ℤ × ℤ` -/

section StandardMasks

/-- Eight-neighbor Moore mask on `ℤ × ℤ`: `{-1, 0, 1}² \ {(0, 0)}`. -/
def mooreMask : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-1 : ℤ) 1) ×ˢ (Finset.Icc (-1 : ℤ) 1)).erase (0, 0)

/-- Definitional expansion of `mooreMask`. -/
theorem mooreMask_def :
    mooreMask = ((Finset.Icc (-1 : ℤ) 1) ×ˢ (Finset.Icc (-1 : ℤ) 1)).erase (0, 0) := by rfl

/-- Membership characterization for `mooreMask`. -/
@[grind =]
theorem mem_mooreMask_iff (p : ℤ × ℤ) :
    p ∈ mooreMask ↔ (-1 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-1 ≤ p.2 ∧ p.2 ≤ 1) ∧ p ≠ (0, 0) := by
  rw [mooreMask_def, Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  tauto

/-- The origin `(0, 0)` does not belong to `mooreMask`. -/
theorem zero_notMem_mooreMask : ((0 : ℤ), (0 : ℤ)) ∉ mooreMask := by
  decide

/-- The Moore mask has cardinality `8`. -/
@[simp]
theorem card_mooreMask : mooreMask.card = 8 := by
  decide

/-- Four-neighbor axial von Neumann mask on `ℤ × ℤ`: `{(±1, 0), (0, ±1)}`. -/
def vonNeumannMask : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- Definitional expansion of `vonNeumannMask`. -/
theorem vonNeumannMask_def :
    vonNeumannMask = {(1, 0), (-1, 0), (0, 1), (0, -1)} := by rfl

/-- The origin `(0, 0)` does not belong to `vonNeumannMask`. -/
@[simp]
theorem zero_notMem_vonNeumannMask : ((0 : ℤ), (0 : ℤ)) ∉ vonNeumannMask := by
  decide

/-- The axial von Neumann mask has cardinality `4`. -/
@[simp]
theorem card_vonNeumannMask : vonNeumannMask.card = 4 := by
  decide

/-- `vonNeumannMask` is a subset of `mooreMask`. -/
theorem vonNeumannMask_subset_mooreMask : vonNeumannMask ⊆ mooreMask := by
  decide

/-- Four-neighbor diagonal mask on `ℤ × ℤ`: `{(±1, ±1)}`. -/
def diagonalMask : Finset (ℤ × ℤ) :=
  {(1, 1), (1, -1), (-1, 1), (-1, -1)}

/-- Definitional expansion of `diagonalMask`. -/
theorem diagonalMask_def :
    diagonalMask = {(1, 1), (1, -1), (-1, 1), (-1, -1)} := by rfl

/-- The origin `(0, 0)` does not belong to `diagonalMask`. -/
@[simp]
theorem zero_notMem_diagonalMask : ((0 : ℤ), (0 : ℤ)) ∉ diagonalMask := by
  decide

/-- The diagonal mask has cardinality `4`. -/
@[simp]
theorem card_diagonalMask : diagonalMask.card = 4 := by
  decide

/-- `diagonalMask` is a subset of `mooreMask`. -/
theorem diagonalMask_subset_mooreMask : diagonalMask ⊆ mooreMask := by
  decide

end StandardMasks

/-! ### Finite propagation speed (discrete light cone) -/

section LightCone

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- `n`-fold Minkowski sum of a finite subset `D : Finset G`, with `0 ↦ {0}` and
`n + 1 ↦ minkowskiPow D n + D`. -/
def minkowskiPow (D : Finset G) : ℕ → Finset G
  | 0 => {0}
  | n + 1 => minkowskiPow D n + D

/-- Definitional expansion of `minkowskiPow` at `0`. -/
@[simp]
theorem minkowskiPow_zero (D : Finset G) : minkowskiPow D 0 = {0} := by rfl

/-- Definitional expansion of `minkowskiPow` at `n + 1`. -/
@[simp]
theorem minkowskiPow_succ (D : Finset G) (n : ℕ) :
    minkowskiPow D (n + 1) = minkowskiPow D n + D := by rfl

/-- One-step support growth for `laplacianOp M`: `supp(L_M u) ⊆ supp(u) + insert 0 M`. -/
theorem support_laplacianOp_subset {R : Type*} [CommRing R] (M : Finset G) (u : G →₀ R) :
    (laplacianOp (R := R) M u).support ⊆ u.support + insert 0 M := by
  intro x hx
  rw [Finsupp.mem_support_iff, laplacianOp_apply] at hx
  by_cases hux : u x = 0
  · have hsum : ∑ a ∈ M, u (x - a) ≠ 0 := by
      intro h0
      apply hx
      simp [h0, hux]
    obtain ⟨a, haM, hua⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    rw [Finset.mem_add]
    refine ⟨x - a, Finsupp.mem_support_iff.mpr hua, a, Finset.mem_insert_of_mem haM, ?_⟩
    exact sub_add_cancel x a
  · rw [Finset.mem_add]
    exact ⟨x, Finsupp.mem_support_iff.mpr hux, 0, Finset.mem_insert_self 0 M, add_zero x⟩

/-- `n`-step support growth for `laplacianOp M`:
`supp(L_M^n u) ⊆ supp(u) + minkowskiPow (insert 0 M) n`. -/
theorem support_laplacianOp_pow_subset {R : Type*} [CommRing R] (M : Finset G) (u : G →₀ R)
    (n : ℕ) :
    ((laplacianOp (R := R) M ^ n) u).support ⊆ u.support + minkowskiPow (insert 0 M) n := by
  induction n with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, minkowskiPow_zero]
    intro x hx
    exact Finset.mem_add.mpr ⟨x, hx, 0, Finset.mem_singleton_self 0, add_zero x⟩
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, minkowskiPow_succ, ← add_assoc]
    exact (support_laplacianOp_subset M _).trans (Finset.add_subset_add_right ih)

/-- Finite propagation of perturbations: if `v` evolves under `laplacianOp M` from `v s = u s + η`
with `supp(η) ⊆ S`, then `supp(v t - u t) ⊆ S + minkowskiPow (insert 0 M) (t - s)` for all
`s ≤ t`. -/
theorem support_perturbation_sub_subset {R : Type*} [CommRing R] (M : Finset G)
    (u v : ℕ → G →₀ R) (η : G →₀ R) (S : Finset G) (s : ℕ)
    (hu : ∀ t, u (t + 1) = laplacianOp (R := R) M (u t))
    (hv : ∀ t ≥ s, v (t + 1) = laplacianOp (R := R) M (v t))
    (hvs : v s = u s + η) (hη : η.support ⊆ S) {t : ℕ} (hst : s ≤ t) :
    (v t - u t).support ⊆ S + minkowskiPow (insert 0 M) (t - s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  have hdiff : ∀ j : ℕ, v (s + j) - u (s + j) = (laplacianOp (R := R) M ^ j) η := by
    intro j
    induction j with
    | zero => simp [hvs]
    | succ j ih =>
      rw [← add_assoc, hv (s + j) (Nat.le_add_right s j), hu (s + j), ← map_sub, ih,
        pow_succ', mul_apply_eq_comp]
  rw [hdiff k, Nat.add_sub_cancel_left]
  exact (support_laplacianOp_pow_subset M η k).trans (Finset.add_subset_add_right hη)

/-- Rectangular propagation bound on `ℤ × ℤ`: if `M ⊆ mooreMask` and `supp(u₀)` lies in
`[x₀, x₁] × [y₀, y₁]`, then `supp(L_M^t u₀)` lies in `[x₀ - t, x₁ + t] × [y₀ - t, y₁ + t]`. -/
theorem support_laplacianOp_pow_rect_subset {R : Type*} [CommRing R] {M : Finset (ℤ × ℤ)}
    (hM : M ⊆ mooreMask) (u₀ : ℤ × ℤ →₀ R) {x₀ x₁ y₀ y₁ : ℤ}
    (hu₀ : ∀ p ∈ u₀.support, x₀ ≤ p.1 ∧ p.1 ≤ x₁ ∧ y₀ ≤ p.2 ∧ p.2 ≤ y₁) (t : ℕ) :
    ∀ p ∈ ((laplacianOp (R := R) M ^ t) u₀).support,
      x₀ - t ≤ p.1 ∧ p.1 ≤ x₁ + t ∧ y₀ - t ≤ p.2 ∧ p.2 ≤ y₁ + t := by
  have hD : ∀ d ∈ insert (0 : ℤ × ℤ) M, -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hdM
    · decide
    · have := (mem_mooreMask_iff d).mp (hM hdM)
      exact ⟨this.1.1, this.1.2, this.2.1.1, this.2.1.2⟩
  have hpow : ∀ n : ℕ, ∀ d ∈ minkowskiPow (insert (0 : ℤ × ℤ) M) n,
      -(n : ℤ) ≤ d.1 ∧ d.1 ≤ n ∧ -(n : ℤ) ≤ d.2 ∧ d.2 ≤ n := by
    intro n
    induction n with
    | zero =>
      intro d hd
      rw [minkowskiPow_zero, Finset.mem_singleton] at hd
      subst hd
      simp
    | succ n ih =>
      intro d hd
      rw [minkowskiPow_succ, Finset.mem_add] at hd
      rcases hd with ⟨a, ha, b, hb, rfl⟩
      obtain ⟨ha1, ha2, ha3, ha4⟩ := ih a ha
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hD b hb
      simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_one]
      omega
  intro p hp
  have hp' := Finset.mem_add.mp (support_laplacianOp_pow_subset M u₀ t hp)
  rcases hp' with ⟨a, ha, d, hd, rfl⟩
  obtain ⟨ha1, ha2, ha3, ha4⟩ := hu₀ a ha
  obtain ⟨hd1, hd2, hd3, hd4⟩ := hpow t d hd
  simp only [Prod.fst_add, Prod.snd_add]
  omega

end LightCone

end PaperLib.Dynamics
