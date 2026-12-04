module

public import PaperLib.Analysis.Convex.KreinMilman
public import PaperLib.Combinatorics.Polytope.GeneralizedPermutahedron.Basic
public import PaperLib.Optimization.Combinatorial.Greedy
public import PaperLib.Optimization.Combinatorial.LovaszSubdifferential
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Supermodular Set Functions, Complement Duality, Set Reductions, and Extreme Points

Complement duality ($f^\#(A) = f(E) - f(E \setminus A)$) for submodular and supermodular
(`PaperLib.GeneralizedPermutahedron.IsSupermodular`) set functions, supermodular polyhedra
$SP(g)$ and base polyhedra $B'(g) = B(f^\#)$, tight-set uncrossing, real and integral base
domination, upper/lower set reductions $f^v$ and $g^v$ (Fujishige 2005, Theorem 3.3),
compactness, extreme-point characterization $\mathrm{ext}(B(f)) = \{y^\sigma\}$ and integrality
(Fujishige--Tomizawa 1983, Theorem 3.4), and `Fin 2` witnesses under standard Lean axioms.

## Main declarations

* `Optimization.dualSetFn`, `Optimization.supermodularPolyhedron`,
  `Optimization.supermodularBasePolyhedron`,
  `Optimization.basePolyhedron_eq_supermodularBasePolyhedron_dualSetFn`,
  `Optimization.isTightSet_union_and_inter_of_isSupermodular`, `Optimization.intVectors`,
  `Optimization.exists_mem_basePolyhedron_ge`,
  `Optimization.exists_mem_basePolyhedron_ge_of_mem_intVectors`,
  `Optimization.exists_mem_supermodularBasePolyhedron_le`,
  `Optimization.exists_mem_supermodularBasePolyhedron_le_of_mem_intVectors`,
  `Optimization.setReduction`, `Optimization.isSubmodular_setReduction`,
  `Optimization.extendedPolymatroid_setReduction`,
  `Optimization.extendedPolymatroid_setReduction_inter_intVectors`,
  `Optimization.supermodularReduction`, `Optimization.isSupermodular_supermodularReduction`,
  `Optimization.supermodularPolyhedron_supermodularReduction`,
  `Optimization.supermodularPolyhedron_supermodularReduction_inter_intVectors`,
  `Optimization.isCompact_supermodularBasePolyhedron`,
  `Optimization.mem_basePolyhedron_extremePoints_iff`,
  `Optimization.exists_perm_greedyVec_of_mem_extremePoints_basePolyhedron`,
  `Optimization.basePolyhedron_eq_convexHull_greedyVec`,
  `Optimization.extremePoints_basePolyhedron_subset_intVectors`,
  `Optimization.basePolyhedron_inter_intVectors_eq_convexHull_inter_intVectors`.
-/

public section

namespace Optimization

variable {E K : Type*}

/-! ### Complement duality for submodular and supermodular set functions -/

section DualSetFn
variable [Fintype E] [DecidableEq E]

/-- The complement-dual set function `f^#(A) = f Finset.univ - f (Finset.univ \ A)`. -/
@[expose] def dualSetFn [Sub K] (f : Finset E → K) (A : Finset E) : K :=
  f Finset.univ - f (Finset.univ \ A)

/-- Definitional equality for `Optimization.dualSetFn`. -/
theorem dualSetFn_def [Sub K] (f : Finset E → K) :
    dualSetFn f = fun A ↦ f Finset.univ - f (Finset.univ \ A) := rfl

/-- Pointwise evaluation of `Optimization.dualSetFn`. -/
@[simp, grind =] theorem dualSetFn_apply [Sub K] (f : Finset E → K) (A : Finset E) :
    dualSetFn f A = f Finset.univ - f (Finset.univ \ A) := rfl

/-- Evaluating `dualSetFn f` at the empty set yields `0`. -/
theorem dualSetFn_empty [AddGroup K] (f : Finset E → K) : dualSetFn f ∅ = 0 := by simp

/-- Evaluating `dualSetFn f` at `Finset.univ` yields `f Finset.univ - f ∅`. -/
theorem dualSetFn_univ [Sub K] (f : Finset E → K) :
    dualSetFn f Finset.univ = f Finset.univ - f ∅ := by simp

/-- When `f ∅ = 0`, `dualSetFn f Finset.univ = f Finset.univ`. -/
theorem dualSetFn_univ_of_map_empty [AddGroup K] {f : Finset E → K} (h0 : f ∅ = 0) :
    dualSetFn f Finset.univ = f Finset.univ := by rw [dualSetFn_univ, h0, sub_zero]

/-- Double complement duality shifts `f A` by `- f ∅`. -/
theorem dualSetFn_dualSetFn_apply [AddCommGroup K] (f : Finset E → K) (A : Finset E) :
    dualSetFn (dualSetFn f) A = f A - f ∅ := by
  simp only [dualSetFn_apply, Finset.sdiff_self,
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ A)]
  abel

/-- On normalized set functions (`f ∅ = 0`), `dualSetFn` is an involution. -/
theorem dualSetFn_dualSetFn [AddCommGroup K] {f : Finset E → K} (h0 : f ∅ = 0) :
    dualSetFn (dualSetFn f) = f := by ext A; rw [dualSetFn_dualSetFn_apply, h0, sub_zero]

private lemma sdiff_union_compl (A B : Finset E) :
    Finset.univ \ (A ∪ B) = (Finset.univ \ A) ∩ (Finset.univ \ B) := by ext e; simp

private lemma sdiff_inter_compl (A B : Finset E) :
    Finset.univ \ (A ∩ B) = (Finset.univ \ A) ∪ (Finset.univ \ B) := by ext e; simp; tauto

/-- Complement duality sends submodular functions to supermodular functions. -/
theorem isSupermodular_dualSetFn_of_isSubmodular [AddCommGroup K] [Preorder K]
    [IsOrderedAddMonoid K] {f : Finset E → K} (hf : TauCeti.IsSubmodular f) :
    PaperLib.GeneralizedPermutahedron.IsSupermodular (dualSetFn f) := fun A B ↦ by
  have hsub := hf.apply (Finset.univ \ A) (Finset.univ \ B)
  simp only [dualSetFn_apply, sdiff_union_compl, sdiff_inter_compl]
  have hid : ((f Finset.univ - f ((Finset.univ \ A) ∩ (Finset.univ \ B))) +
      (f Finset.univ - f ((Finset.univ \ A) ∪ (Finset.univ \ B)))) -
      ((f Finset.univ - f (Finset.univ \ A)) + (f Finset.univ - f (Finset.univ \ B))) =
      (f (Finset.univ \ A) + f (Finset.univ \ B)) -
        (f ((Finset.univ \ A) ∪ (Finset.univ \ B)) +
          f ((Finset.univ \ A) ∩ (Finset.univ \ B))) := by abel
  exact sub_nonneg.mp (hid ▸ sub_nonneg.mpr hsub)

/-- Complement duality sends supermodular functions to submodular functions. -/
theorem isSubmodular_dualSetFn_of_isSupermodular [AddCommGroup K] [Preorder K]
    [IsOrderedAddMonoid K] {g : Finset E → K}
    (hg : PaperLib.GeneralizedPermutahedron.IsSupermodular g) :
    TauCeti.IsSubmodular (dualSetFn g) := by
  have heq : dualSetFn g = fun A ↦ -dualSetFn (fun S ↦ -g S) A := by
    ext A; simp only [dualSetFn_apply]; abel
  rw [heq]
  exact (isSupermodular_dualSetFn_of_isSubmodular hg.neg).neg

/-- A set function `f` is submodular if and only if `dualSetFn f` is supermodular. -/
theorem isSupermodular_dualSetFn_iff [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K]
    {f : Finset E → K} :
    PaperLib.GeneralizedPermutahedron.IsSupermodular (dualSetFn f) ↔ TauCeti.IsSubmodular f := by
  refine ⟨fun h ↦ ?_, isSupermodular_dualSetFn_of_isSubmodular⟩
  simpa only [dualSetFn_dualSetFn_apply, sub_add_cancel] using
    (isSubmodular_dualSetFn_of_isSupermodular h).add (TauCeti.isSubmodular_const (f ∅))

/-- A set function `g` is supermodular if and only if `dualSetFn g` is submodular. -/
theorem isSubmodular_dualSetFn_iff [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K]
    {g : Finset E → K} :
    TauCeti.IsSubmodular (dualSetFn g) ↔ PaperLib.GeneralizedPermutahedron.IsSupermodular g := by
  refine ⟨fun h ↦ ?_, isSubmodular_dualSetFn_of_isSupermodular⟩
  simpa only [dualSetFn_dualSetFn_apply, sub_add_cancel] using
    (isSupermodular_dualSetFn_of_isSubmodular h).add
      (PaperLib.GeneralizedPermutahedron.isSupermodular_const (g ∅))

end DualSetFn

/-! ### Supermodular polyhedra, tight-set uncrossing, and base domination -/

/-- The *supermodular polyhedron* `SP(g) = {x : E → K | ∀ S : Finset E, g S ≤ ∑ e ∈ S, x e}`. -/
@[expose] def supermodularPolyhedron [AddCommMonoid K] [LE K] (g : Finset E → K) : Set (E → K) :=
  {x | ∀ S : Finset E, g S ≤ ∑ e ∈ S, x e}

/-- Definitional equality for `Optimization.supermodularPolyhedron`. -/
theorem supermodularPolyhedron_def [AddCommMonoid K] [LE K] (g : Finset E → K) :
    supermodularPolyhedron g = {x | ∀ S : Finset E, g S ≤ ∑ e ∈ S, x e} := rfl

/-- Membership characterization for `Optimization.supermodularPolyhedron`. -/
@[simp, grind =] theorem mem_supermodularPolyhedron_iff [AddCommMonoid K] [LE K]
    {g : Finset E → K} {x : E → K} :
    x ∈ supermodularPolyhedron g ↔ ∀ S : Finset E, g S ≤ ∑ e ∈ S, x e := Iff.rfl

/-- Every coordinate `x e` of a point `x ∈ supermodularPolyhedron g` satisfies `g {e} ≤ x e`. -/
theorem singleton_le_apply_of_mem_supermodularPolyhedron [AddCommMonoid K] [LE K]
    {g : Finset E → K} {x : E → K} (hx : x ∈ supermodularPolyhedron g) (e : E) :
    g {e} ≤ x e := by simpa using hx {e}

/-- Supermodular polyhedra are upward-closed under coordinatewise inequality `x ≤ y`. -/
theorem mem_supermodularPolyhedron_of_le [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    {g : Finset E → K} {x y : E → K} (hx : x ∈ supermodularPolyhedron g) (hxy : x ≤ y) :
    y ∈ supermodularPolyhedron g :=
  fun S ↦ (hx S).trans (Finset.sum_le_sum fun e _ ↦ hxy e)

/-- `x ∈ supermodularPolyhedron g` iff `-x ∈ extendedPolymatroid (fun S ↦ -g S)`. -/
theorem mem_supermodularPolyhedron_iff_neg_mem_extendedPolymatroid [AddCommGroup K] [Preorder K]
    [IsOrderedAddMonoid K] {g : Finset E → K} {x : E → K} :
    x ∈ supermodularPolyhedron g ↔ -x ∈ extendedPolymatroid (fun S ↦ -g S) := by
  simp only [mem_supermodularPolyhedron_iff, mem_extendedPolymatroid_iff, Pi.neg_apply,
    Finset.sum_neg_distrib, neg_le_neg_iff]

/-- The *supermodular base polyhedron* `B'(g) = {x ∈ SP(g) | ∑ e, x e = g univ}`. -/
@[expose] def supermodularBasePolyhedron [Fintype E] [AddCommMonoid K] [LE K]
    (g : Finset E → K) : Set (E → K) :=
  {x | x ∈ supermodularPolyhedron g ∧ ∑ e : E, x e = g Finset.univ}

/-- Definitional equality for `Optimization.supermodularBasePolyhedron`. -/
theorem supermodularBasePolyhedron_def [Fintype E] [AddCommMonoid K] [LE K] (g : Finset E → K) :
    supermodularBasePolyhedron g =
      {x | x ∈ supermodularPolyhedron g ∧ ∑ e : E, x e = g Finset.univ} := rfl

/-- Membership characterization for `Optimization.supermodularBasePolyhedron`. -/
@[simp, grind =] theorem mem_supermodularBasePolyhedron_iff [Fintype E] [AddCommMonoid K] [LE K]
    {g : Finset E → K} {x : E → K} :
    x ∈ supermodularBasePolyhedron g ↔
      x ∈ supermodularPolyhedron g ∧ ∑ e : E, x e = g Finset.univ := Iff.rfl

/-- Every point of `supermodularBasePolyhedron g` belongs to `supermodularPolyhedron g`. -/
theorem supermodularBasePolyhedron_subset_supermodularPolyhedron [Fintype E] [AddCommMonoid K]
    [LE K] (g : Finset E → K) : supermodularBasePolyhedron g ⊆ supermodularPolyhedron g :=
  fun _ hx ↦ hx.1

/-- `x ∈ supermodularBasePolyhedron g` iff `-x ∈ basePolyhedron (fun S ↦ -g S)`. -/
theorem mem_supermodularBasePolyhedron_iff_neg_mem_basePolyhedron [Fintype E] [AddCommGroup K]
    [Preorder K] [IsOrderedAddMonoid K] {g : Finset E → K} {x : E → K} :
    x ∈ supermodularBasePolyhedron g ↔ -x ∈ basePolyhedron (fun S ↦ -g S) := by
  rw [mem_supermodularBasePolyhedron_iff, mem_basePolyhedron_iff,
    mem_supermodularPolyhedron_iff_neg_mem_extendedPolymatroid]
  simp [Finset.sum_neg_distrib, neg_inj]

/-- `supermodularPolyhedron g` is convex over any ordered module. -/
theorem convex_supermodularPolyhedron {R : Type*} [Semiring R] [PartialOrder R] [AddCommMonoid K]
    [PartialOrder K] [IsOrderedAddMonoid K] [Module R K] [PosSMulMono R K] (g : Finset E → K) :
    Convex R (supermodularPolyhedron g) := by
  rw [convex_iff_add_mem]; intro x hx y hy a b ha hb hab S
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
  exact (by rw [← add_smul, hab, one_smul] : g S = a • g S + b • g S).trans_le
    (add_le_add (smul_le_smul_of_nonneg_left (hx S) ha) (smul_le_smul_of_nonneg_left (hy S) hb))

/-- `supermodularBasePolyhedron g` is convex over any ordered module. -/
theorem convex_supermodularBasePolyhedron {R : Type*} [Fintype E] [Semiring R] [PartialOrder R]
    [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K] [Module R K] [PosSMulMono R K]
    (g : Finset E → K) : Convex R (supermodularBasePolyhedron g) := by
  rw [convex_iff_add_mem]; intro x hx y hy a b ha hb hab
  refine ⟨convex_iff_add_mem.mp (convex_supermodularPolyhedron g) hx.1 hy.1 ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, hx.2, hy.2,
    ← add_smul, hab, one_smul]

/-- For normalized `f` (`f ∅ = 0`),
`basePolyhedron f = supermodularBasePolyhedron (dualSetFn f)`. -/
theorem basePolyhedron_eq_supermodularBasePolyhedron_dualSetFn [Fintype E] [DecidableEq E]
    [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K] {f : Finset E → K} (h0 : f ∅ = 0) :
    basePolyhedron f = supermodularBasePolyhedron (dualSetFn f) := by
  ext x; rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff,
    mem_supermodularBasePolyhedron_iff, mem_supermodularPolyhedron_iff]
  refine ⟨fun ⟨hxEP, hxTot⟩ ↦ ⟨fun A ↦ ?_, by rw [hxTot, dualSetFn_univ_of_map_empty h0]⟩,
    fun ⟨hxSP, hxTot⟩ ↦ ?_⟩
  · rw [dualSetFn_apply, ← hxTot, ← Finset.sum_sdiff (f := x) (Finset.subset_univ A)]
    exact sub_le_iff_le_add'.mpr (add_le_add (hxEP (Finset.univ \ A)) le_rfl)
  · have htot : ∑ e : E, x e = f Finset.univ := by rwa [dualSetFn_univ_of_map_empty h0] at hxTot
    refine ⟨fun S ↦ ?_, htot⟩
    have hcomp := hxSP (Finset.univ \ S)
    rw [dualSetFn_apply, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)] at hcomp
    have h1 := sub_le_iff_le_add.mp hcomp
    rw [← (Finset.sum_sdiff (f := x) (Finset.subset_univ S)).trans htot] at h1
    exact le_of_add_le_add_left h1

/-- For normalized `g` (`g ∅ = 0`),
`supermodularBasePolyhedron g = basePolyhedron (dualSetFn g)`. -/
theorem supermodularBasePolyhedron_eq_basePolyhedron_dualSetFn [Fintype E] [DecidableEq E]
    [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K] {g : Finset E → K} (h0 : g ∅ = 0) :
    supermodularBasePolyhedron g = basePolyhedron (dualSetFn g) := by
  rw [basePolyhedron_eq_supermodularBasePolyhedron_dualSetFn (dualSetFn_empty g),
    dualSetFn_dualSetFn h0]

/-- For normalized supermodular `g`, `greedyVec (dualSetFn g) σ` lies in
`supermodularBasePolyhedron g`. -/
theorem greedyVec_dualSetFn_mem_supermodularBasePolyhedron [Fintype E] [DecidableEq E]
    [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K] {n : ℕ} {g : Finset E → K}
    (h0 : g ∅ = 0) (hg : PaperLib.GeneralizedPermutahedron.IsSupermodular g) (σ : Fin n ≃ E) :
    greedyVec (dualSetFn g) σ ∈ supermodularBasePolyhedron g := by
  rw [supermodularBasePolyhedron_eq_basePolyhedron_dualSetFn h0]
  exact greedyVec_mem_basePolyhedron (dualSetFn_empty g)
    (isSubmodular_dualSetFn_of_isSupermodular hg) σ

/-- **Dual Edmonds Greedy Theorem (`B'(g)`)**: for normalized supermodular `g` and nondecreasing
`τ` for `c`, `greedyVec (dualSetFn g) τ` minimizes `∑ e, c e * x e` over
`supermodularBasePolyhedron g`. -/
theorem edmonds_greedy_supermodularBasePolyhedron [Fintype E] [DecidableEq E] [CommRing K]
    [LinearOrder K] [IsOrderedRing K] {n : ℕ} {g : Finset E → K} (h0 : g ∅ = 0)
    (hg : PaperLib.GeneralizedPermutahedron.IsSupermodular g) {c : E → K} {τ : Fin n ≃ E}
    (hcτ : Monotone (c ∘ τ)) :
    greedyVec (dualSetFn g) τ ∈ supermodularBasePolyhedron g ∧
      ∀ x ∈ supermodularBasePolyhedron g,
        ∑ e : E, c e * greedyVec (dualSetFn g) τ e ≤ ∑ e : E, c e * x e := by
  refine ⟨greedyVec_dualSetFn_mem_supermodularBasePolyhedron h0 hg τ, fun x hx ↦ ?_⟩
  have hanti : Antitone ((fun e ↦ -c e) ∘ τ) := fun _ _ hij ↦ neg_le_neg (hcτ hij)
  rw [supermodularBasePolyhedron_eq_basePolyhedron_dualSetFn h0] at hx
  have hopt := (edmonds_greedy_basePolyhedron (dualSetFn_empty g)
    (isSubmodular_dualSetFn_of_isSupermodular hg) hanti).2 x hx
  simpa only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] using hopt

/-! ### Tight-set uncrossing for supermodular functions and base domination -/

/-- For supermodular `g` and `x ∈ supermodularPolyhedron g`, tight sets satisfy
`g (S ∪ T) + g (S ∩ T) = g S + g T`. -/
theorem map_union_add_map_inter_of_isSupermodular [DecidableEq E] [AddCommMonoid K]
    [PartialOrder K] [IsOrderedCancelAddMonoid K] {g : Finset E → K} {x : E → K}
    {S T : Finset E} (hg : PaperLib.GeneralizedPermutahedron.IsSupermodular g)
    (hx : x ∈ supermodularPolyhedron g) (hS : IsTightSet g x S) (hT : IsTightSet g x T) :
    g (S ∪ T) + g (S ∩ T) = g S + g T := by
  refine le_antisymm ?_ (hg.apply S T)
  rw [← isTightSet_iff.mp hS, ← isTightSet_iff.mp hT, ← Finset.sum_union_inter]
  exact add_le_add (hx (S ∪ T)) (hx (S ∩ T))

/-- **Supermodular Tight-Set Uncrossing**: for supermodular `g` and
`x ∈ supermodularPolyhedron g`, both `S ∪ T` and `S ∩ T` are `x`-tight when `S`, `T` are. -/
theorem isTightSet_union_and_inter_of_isSupermodular [DecidableEq E] [AddCommMonoid K]
    [PartialOrder K] [IsOrderedCancelAddMonoid K] {g : Finset E → K} {x : E → K}
    {S T : Finset E} (hg : PaperLib.GeneralizedPermutahedron.IsSupermodular g)
    (hx : x ∈ supermodularPolyhedron g) (hS : IsTightSet g x S) (hT : IsTightSet g x T) :
    IsTightSet g x (S ∪ T) ∧ IsTightSet g x (S ∩ T) := by
  have heq : (∑ e ∈ S ∪ T, x e) + ∑ e ∈ S ∩ T, x e = g (S ∪ T) + g (S ∩ T) := by
    rw [Finset.sum_union_inter, isTightSet_iff.mp hS, isTightSet_iff.mp hT,
      ← map_union_add_map_inter_of_isSupermodular hg hx hS hT]
  rw [isTightSet_iff, isTightSet_iff]
  exact ⟨le_antisymm
      (le_of_add_le_add_right ((add_le_add le_rfl (hx (S ∩ T))).trans_eq' heq.symm))
      (hx (S ∪ T)),
    le_antisymm
      (le_of_add_le_add_left ((add_le_add (hx (S ∪ T)) le_rfl).trans_eq' heq.symm))
      (hx (S ∩ T))⟩

/-- For supermodular `g` and `x ∈ supermodularPolyhedron g`, tight sets form a sublattice. -/
theorem isSublattice_setOf_isTightSet_of_isSupermodular [DecidableEq E] [AddCommMonoid K]
    [PartialOrder K] [IsOrderedCancelAddMonoid K] {g : Finset E → K} {x : E → K}
    (hg : PaperLib.GeneralizedPermutahedron.IsSupermodular g)
    (hx : x ∈ supermodularPolyhedron g) :
    IsSublattice {S : Finset E | IsTightSet g x S} :=
  ⟨fun _ hS _ hT ↦ (isTightSet_union_and_inter_of_isSupermodular hg hx hS hT).1,
    fun _ hS _ hT ↦ (isTightSet_union_and_inter_of_isSupermodular hg hx hS hT).2⟩

/-- When `g ∅ = 0`, `g` is supermodular, and `x ∈ supermodularPolyhedron g`, finite unions of
tight sets are tight. -/
theorem isTightSet_biUnion_of_isSupermodular {ι : Type*} [DecidableEq E] [AddCommMonoid K]
    [PartialOrder K] [IsOrderedCancelAddMonoid K] {g : Finset E → K} {x : E → K} (h0 : g ∅ = 0)
    (hg : PaperLib.GeneralizedPermutahedron.IsSupermodular g)
    (hx : x ∈ supermodularPolyhedron g) (I : Finset ι) (S : ι → Finset E)
    (hS : ∀ i ∈ I, IsTightSet g x (S i)) :
    IsTightSet g x (I.biUnion S) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using isTightSet_empty_of_map_empty h0 x
  | @insert i I' _ ih =>
    rw [Finset.biUnion_insert]
    exact (isTightSet_union_and_inter_of_isSupermodular hg hx (hS i (Finset.mem_insert_self i I'))
      (ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))).1

/-- The set of integer-valued vectors `{x : E → ℝ | ∀ e, x e ∈ Set.range (Int.cast : ℤ → ℝ)}`. -/
@[expose] def intVectors (E : Type*) : Set (E → ℝ) :=
  {x | ∀ e, x e ∈ Set.range (Int.cast : ℤ → ℝ)}

/-- Definitional equality for `Optimization.intVectors`. -/
theorem intVectors_def (E : Type*) :
    intVectors E = {x | ∀ e, x e ∈ Set.range (Int.cast : ℤ → ℝ)} := rfl

/-- Membership characterization for `Optimization.intVectors`. -/
@[simp, grind =] theorem mem_intVectors_iff {E : Type*} {x : E → ℝ} :
    x ∈ intVectors E ↔ ∀ e, x e ∈ Set.range (Int.cast : ℤ → ℝ) := Iff.rfl

/-- Every integer vector casts into `Optimization.intVectors`. -/
theorem mem_intVectors_of_int {E : Type*} (z : E → ℤ) :
    (fun e ↦ (z e : ℝ)) ∈ intVectors E := fun e ↦ ⟨z e, rfl⟩

/-- Every vector in `Optimization.intVectors E` lifts to an integer vector `E → ℤ`. -/
theorem exists_int_eq_of_mem_intVectors {E : Type*} {x : E → ℝ} (hx : x ∈ intVectors E) :
    ∃ z : E → ℤ, (fun e ↦ (z e : ℝ)) = x :=
  ⟨fun e ↦ (hx e).choose, funext fun e ↦ (hx e).choose_spec⟩

private lemma neg_mem_intVectors {α : Type*} {x : α → ℝ} (hx : x ∈ intVectors α) :
    (fun a ↦ -x a) ∈ intVectors α := fun a ↦ by
  obtain ⟨z, hz⟩ := hx a; exact ⟨-z, by simp [hz]⟩

private lemma sum_update_add_of_mem {E K : Type*} [DecidableEq E] [AddCommMonoid K]
    (y : E → K) {e : E} {S : Finset E} (he : e ∈ S) (δ : K) :
    ∑ i ∈ S, Function.update y e (y e + δ) i = (∑ i ∈ S, y i) + δ := by
  rw [← Finset.add_sum_erase S _ he, Function.update_self,
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _,
    add_comm (y e) δ, add_assoc, Finset.add_sum_erase S y he, add_comm]

private lemma sum_update_add_of_notMem {E K : Type*} [DecidableEq E] [AddCommMonoid K]
    (y : E → K) {e : E} {S : Finset E} (he : e ∉ S) (δ : K) :
    ∑ i ∈ S, Function.update y e (y e + δ) i = ∑ i ∈ S, y i :=
  Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (by rintro rfl; exact he hi) _ _

private lemma exists_mem_basePolyhedron_ge_of_isTightSet {E K : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] {f : Finset E → K}
    (hf : TauCeti.IsSubmodular f) :
    ∀ (k : ℕ) {y : E → K} {T : Finset E}, (Finset.univ \ T).card = k →
      y ∈ extendedPolymatroid f → IsTightSet f y T → ∃ y' ∈ basePolyhedron f, y ≤ y' := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y T hk hy hT
    rcases eq_or_ne k 0 with rfl | hk0
    · have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)
      have hTun : T = Finset.univ := Finset.eq_univ_of_forall fun e ↦ hsub (Finset.mem_univ e)
      exact ⟨y, mem_basePolyhedron_iff.mpr ⟨hy, hTun ▸ isTightSet_iff.mp hT⟩, le_rfl⟩
    · obtain ⟨e, he_sdiff⟩ := Finset.card_pos.mp (hk.symm ▸ Nat.pos_of_ne_zero hk0)
      have heT : e ∉ T := (Finset.mem_sdiff.mp he_sdiff).2
      let ℱ : Finset (Finset E) := Finset.univ.filter (fun S ↦ e ∈ S)
      have hℱ : ℱ.Nonempty := ⟨{e}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      let δ : K := ℱ.inf' hℱ (fun S ↦ f S - ∑ i ∈ S, y i)
      have hδ : 0 ≤ δ := (Finset.le_inf'_iff _ _).mpr fun S _ ↦
        sub_nonneg.mpr (mem_extendedPolymatroid_iff.mp hy S)
      let y₁ : E → K := Function.update y e (y e + δ)
      have hy_le : y ≤ y₁ := fun i ↦ by by_cases hi : i = e <;> simp [y₁, hi, hδ]
      have hy₁_EP : y₁ ∈ extendedPolymatroid f := by
        rw [mem_extendedPolymatroid_iff]; intro S; by_cases heS : e ∈ S
        · rw [sum_update_add_of_mem y heS δ]
          exact (add_le_add_right (Finset.inf'_le _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ S, heS⟩)) _).trans_eq (add_sub_cancel _ _)
        · rw [sum_update_add_of_notMem y heS δ]; exact mem_extendedPolymatroid_iff.mp hy S
      have hT₁ : IsTightSet f y₁ T := by
        rw [isTightSet_iff, sum_update_add_of_notMem y heT δ]; exact isTightSet_iff.mp hT
      obtain ⟨Se, hSe_mem, hSe_eq⟩ := Finset.exists_mem_eq_inf' hℱ (fun S ↦ f S - ∑ i ∈ S, y i)
      have heSe : e ∈ Se := (Finset.mem_filter.mp hSe_mem).2
      have hSe_tight : IsTightSet f y₁ Se := by
        rw [isTightSet_iff, sum_update_add_of_mem y heSe δ]
        dsimp only [δ]; rw [hSe_eq, add_sub_cancel]
      have hssub : Finset.univ \ (T ∪ Se) ⊂ Finset.univ \ T :=
        (Finset.ssubset_iff_of_subset
          (Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_left)).mpr
          ⟨e, he_sdiff, fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right T heSe)⟩
      obtain ⟨y', hy'_mem, hy₁_le⟩ := ih (Finset.univ \ (T ∪ Se)).card
        (hk ▸ Finset.card_lt_card hssub) rfl hy₁_EP (hT₁.union hf hy₁_EP hSe_tight)
      exact ⟨y', hy'_mem, hy_le.trans hy₁_le⟩

/-- **Base Domination Lemma (`EP(f)` to `B(f)`)**: for normalized submodular `f`, every
`x ∈ extendedPolymatroid f` is dominated by some `y ∈ basePolyhedron f` with `x ≤ y`. -/
theorem exists_mem_basePolyhedron_ge [Fintype E] [DecidableEq E] [AddCommGroup K] [LinearOrder K]
    [IsOrderedAddMonoid K] {f : Finset E → K} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f)
    {x : E → K} (hx : x ∈ extendedPolymatroid f) : ∃ y ∈ basePolyhedron f, x ≤ y :=
  exists_mem_basePolyhedron_ge_of_isTightSet hf (Finset.univ \ ∅).card rfl hx
    (isTightSet_empty_of_map_empty h0 x)

/-- **Integral Real Base Domination Lemma**: for normalized submodular `f ∈ intVectors (Finset E)`
and `x ∈ extendedPolymatroid f ∩ intVectors E`, some `y ∈ basePolyhedron f ∩ intVectors E`
satisfies `x ≤ y`. -/
theorem exists_mem_basePolyhedron_ge_of_mem_intVectors [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f)
    (hf_int : f ∈ intVectors (Finset E)) {x : E → ℝ} (hx : x ∈ extendedPolymatroid f)
    (hx_int : x ∈ intVectors E) : ∃ y ∈ basePolyhedron f ∩ intVectors E, x ≤ y := by
  obtain ⟨fZ, hfZ⟩ := exists_int_eq_of_mem_intVectors hf_int
  obtain ⟨xZ, hxZ⟩ := exists_int_eq_of_mem_intVectors hx_int
  have h0Z : fZ ∅ = 0 := Int.cast_injective (by rw [congrFun hfZ ∅, h0, Int.cast_zero])
  have hfZ_sub : TauCeti.IsSubmodular fZ := by
    rw [TauCeti.isSubmodular_def]; intro A B
    have h := hf.apply A B; rw [← hfZ] at h; exact Int.cast_le.mp (by push_cast; exact h)
  have hxZ_EP : xZ ∈ extendedPolymatroid fZ := by
    rw [mem_extendedPolymatroid_iff]; intro S
    have h := mem_extendedPolymatroid_iff.mp hx S; rw [← hxZ, ← hfZ] at h
    exact Int.cast_le.mp (by push_cast; exact h)
  obtain ⟨yZ, hyZ_mem, hxyZ⟩ := exists_mem_basePolyhedron_ge h0Z hfZ_sub hxZ_EP
  refine ⟨fun e ↦ (yZ e : ℝ), ⟨?_, mem_intVectors_of_int yZ⟩,
    fun e ↦ by rw [← congrFun hxZ e]; exact Int.cast_le.mpr (hxyZ e)⟩
  rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff] at hyZ_mem ⊢; rw [← hfZ]
  exact ⟨fun S ↦ by rw [← Int.cast_sum]; exact Int.cast_le.mpr (hyZ_mem.1 S),
    by rw [← Int.cast_sum]; exact Int.cast_inj.mpr hyZ_mem.2⟩

/-- **Dual Base Domination Lemma (`SP(g)` to `B'(g)`)**: for normalized supermodular `g`, every
`x ∈ supermodularPolyhedron g` dominates some `y ∈ supermodularBasePolyhedron g` with `y ≤ x`. -/
theorem exists_mem_supermodularBasePolyhedron_le [Fintype E] [DecidableEq E] [AddCommGroup K]
    [LinearOrder K] [IsOrderedAddMonoid K] {g : Finset E → K} (h0 : g ∅ = 0)
    (hg : PaperLib.GeneralizedPermutahedron.IsSupermodular g) {x : E → K}
    (hx : x ∈ supermodularPolyhedron g) :
    ∃ y ∈ supermodularBasePolyhedron g, y ≤ x := by
  obtain ⟨y', hy'_mem, hxy'⟩ := exists_mem_basePolyhedron_ge (by simp [h0] : (fun S ↦ -g S) ∅ = 0)
    hg.neg (mem_supermodularPolyhedron_iff_neg_mem_extendedPolymatroid.mp hx)
  refine ⟨-y', ?_, fun e ↦ neg_le.mp (hxy' e)⟩
  rwa [mem_supermodularBasePolyhedron_iff_neg_mem_basePolyhedron, neg_neg]

/-- **Integral Real Dual Base Domination Lemma**: for normalized supermodular `g ∈ intVectors`
and `x ∈ supermodularPolyhedron g ∩ intVectors E`, some
`y ∈ supermodularBasePolyhedron g ∩ intVectors E` satisfies `y ≤ x`. -/
theorem exists_mem_supermodularBasePolyhedron_le_of_mem_intVectors [Fintype E] [DecidableEq E]
    {g : Finset E → ℝ} (h0 : g ∅ = 0) (hg : PaperLib.GeneralizedPermutahedron.IsSupermodular g)
    (hg_int : g ∈ intVectors (Finset E)) {x : E → ℝ} (hx : x ∈ supermodularPolyhedron g)
    (hx_int : x ∈ intVectors E) : ∃ y ∈ supermodularBasePolyhedron g ∩ intVectors E, y ≤ x := by
  obtain ⟨y', ⟨hy'_mem, hy'_int⟩, hxy'⟩ := exists_mem_basePolyhedron_ge_of_mem_intVectors
    (by simp [h0]) hg.neg (neg_mem_intVectors hg_int)
    (mem_supermodularPolyhedron_iff_neg_mem_extendedPolymatroid.mp hx) (neg_mem_intVectors hx_int)
  refine ⟨-y', ⟨?_, neg_mem_intVectors hy'_int⟩, fun e ↦ neg_le.mp (hxy' e)⟩
  rwa [mem_supermodularBasePolyhedron_iff_neg_mem_basePolyhedron, neg_neg]

/-! ### Reduction of submodular and supermodular set functions -/

private lemma sum_sdiff_union_add_sum_sdiff_inter [DecidableEq E] [AddCommMonoid K]
    (v : E → K) {A B X Y : Finset E} (hXA : X ⊆ A) (hYB : Y ⊆ B) :
    (∑ e ∈ (A ∪ B) \ (X ∪ Y), v e) + (∑ e ∈ (A ∩ B) \ (X ∩ Y), v e) =
      (∑ e ∈ A \ X, v e) + (∑ e ∈ B \ Y, v e) := by
  have hu : ((A ∪ B) \ (X ∪ Y)) ∪ ((A ∩ B) \ (X ∩ Y)) = (A \ X) ∪ (B \ Y) := by
    ext e; have := @hXA e; have := @hYB e
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hi : ((A ∪ B) \ (X ∪ Y)) ∩ ((A ∩ B) \ (X ∩ Y)) = (A \ X) ∩ (B \ Y) := by
    ext e; have := @hXA e; have := @hYB e
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]; tauto
  rw [← Finset.sum_union_inter, hu, hi, Finset.sum_union_inter]

private lemma sum_sdiff_ineq_step [DecidableEq E] [AddCommMonoid K] [Preorder K]
    [IsOrderedAddMonoid K] {g : Finset E → K} (v : E → K) {A B X Y : Finset E}
    (hXA : X ⊆ A) (hYB : Y ⊆ B) (hg : g (X ∪ Y) + g (X ∩ Y) ≤ g X + g Y) :
    (g (X ∪ Y) + ∑ e ∈ (A ∪ B) \ (X ∪ Y), v e) +
      (g (X ∩ Y) + ∑ e ∈ (A ∩ B) \ (X ∩ Y), v e) ≤
      (g X + ∑ e ∈ A \ X, v e) + (g Y + ∑ e ∈ B \ Y, v e) := by
  have hid1 : (g (X ∪ Y) + ∑ e ∈ (A ∪ B) \ (X ∪ Y), v e) +
      (g (X ∩ Y) + ∑ e ∈ (A ∩ B) \ (X ∩ Y), v e) = (g (X ∪ Y) + g (X ∩ Y)) +
      ((∑ e ∈ (A ∪ B) \ (X ∪ Y), v e) + (∑ e ∈ (A ∩ B) \ (X ∩ Y), v e)) := by ac_rfl
  have hid2 : (g X + g Y) + ((∑ e ∈ A \ X, v e) + (∑ e ∈ B \ Y, v e)) =
      (g X + ∑ e ∈ A \ X, v e) + (g Y + ∑ e ∈ B \ Y, v e) := by ac_rfl
  have hsum := sum_sdiff_union_add_sum_sdiff_inter v hXA hYB
  exact (hid1.trans_le (add_le_add hg hsum.le)).trans_eq hid2

/-- The *upper reduction* `f^v(A) = min_{Z ⊆ A} (f Z + ∑ e ∈ A \ Z, v e)` of `f` by `v`. -/
@[expose] def setReduction [DecidableEq E] [AddCommMonoid K] [LinearOrder K]
    (f : Finset E → K) (v : E → K) (A : Finset E) : K :=
  A.powerset.inf' (Finset.powerset_nonempty A) (fun Z ↦ f Z + ∑ e ∈ A \ Z, v e)

/-- Definitional equality for `Optimization.setReduction`. -/
theorem setReduction_def [DecidableEq E] [AddCommMonoid K] [LinearOrder K]
    (f : Finset E → K) (v : E → K) (A : Finset E) :
    setReduction f v A =
      A.powerset.inf' (Finset.powerset_nonempty A) (fun Z ↦ f Z + ∑ e ∈ A \ Z, v e) := rfl

/-- Upper bound `setReduction f v A ≤ f Z + ∑ e ∈ A \ Z, v e` for any `Z ⊆ A`. -/
theorem setReduction_le [DecidableEq E] [AddCommMonoid K] [LinearOrder K]
    (f : Finset E → K) (v : E → K) {Z A : Finset E} (hZA : Z ⊆ A) :
    setReduction f v A ≤ f Z + ∑ e ∈ A \ Z, v e :=
  Finset.inf'_le _ (Finset.mem_powerset.mpr hZA)

/-- Lower bound characterization for `setReduction f v A`. -/
theorem le_setReduction_iff [DecidableEq E] [AddCommMonoid K] [LinearOrder K]
    {f : Finset E → K} {v : E → K} {A : Finset E} {c : K} :
    c ≤ setReduction f v A ↔ ∀ Z ⊆ A, c ≤ f Z + ∑ e ∈ A \ Z, v e := by
  rw [setReduction_def, Finset.le_inf'_iff]; simp only [Finset.mem_powerset]

/-- Every `setReduction f v A` is attained by some subset `Z ⊆ A`. -/
theorem exists_subset_setReduction_eq [DecidableEq E] [AddCommMonoid K] [LinearOrder K]
    (f : Finset E → K) (v : E → K) (A : Finset E) :
    ∃ Z ⊆ A, setReduction f v A = f Z + ∑ e ∈ A \ Z, v e := by
  obtain ⟨Z, hZ, hEq⟩ := Finset.exists_mem_eq_inf'
    (Finset.powerset_nonempty A) (fun Z ↦ f Z + ∑ e ∈ A \ Z, v e)
  exact ⟨Z, Finset.mem_powerset.mp hZ, hEq⟩

/-- `setReduction f v A` is bounded above by `f A`. -/
theorem setReduction_le_self [DecidableEq E] [AddCommMonoid K] [LinearOrder K]
    (f : Finset E → K) (v : E → K) (A : Finset E) : setReduction f v A ≤ f A := by
  simpa using setReduction_le f v (Finset.Subset.refl A)

/-- Evaluating `setReduction f v` at the empty set yields `f ∅`. -/
@[simp, grind =] theorem setReduction_empty [DecidableEq E] [AddCommMonoid K] [LinearOrder K]
    (f : Finset E → K) (v : E → K) : setReduction f v ∅ = f ∅ := by
  refine le_antisymm (setReduction_le_self f v ∅) (le_setReduction_iff.mpr fun Z hZ ↦ ?_)
  obtain rfl := Finset.subset_empty.mp hZ; simp

/-- **Fujishige Reduction Submodularity**: `setReduction f v` is submodular when `f` is. -/
theorem isSubmodular_setReduction [DecidableEq E] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {f : Finset E → K} (hf : TauCeti.IsSubmodular f) (v : E → K) :
    TauCeti.IsSubmodular (setReduction f v) := by
  rw [TauCeti.isSubmodular_def]; intro A B
  obtain ⟨X, hXA, hX⟩ := exists_subset_setReduction_eq f v A
  obtain ⟨Y, hYB, hY⟩ := exists_subset_setReduction_eq f v B
  rw [hX, hY]; exact (add_le_add (setReduction_le f v (Finset.union_subset_union hXA hYB))
    (setReduction_le f v (Finset.inter_subset_inter hXA hYB))).trans
    (sum_sdiff_ineq_step v hXA hYB (hf.apply X Y))

/-- **Fujishige Theorem 3.3 (`EP(f^v)`)**: for `f ∅ = 0`,
`extendedPolymatroid (setReduction f v) = {x ∈ extendedPolymatroid f | x ≤ v}`. -/
theorem extendedPolymatroid_setReduction [DecidableEq E] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {f : Finset E → K} (h0 : f ∅ = 0) (v : E → K) :
    extendedPolymatroid (setReduction f v) = {x ∈ extendedPolymatroid f | x ≤ v} := by
  ext x; simp only [mem_extendedPolymatroid_iff]
  refine ⟨fun hx ↦ ⟨fun A ↦ (hx A).trans (setReduction_le_self f v A), fun e ↦ ?_⟩, ?_⟩
  · simpa [h0] using (hx {e}).trans (setReduction_le f v (Finset.empty_subset {e}))
  · rintro ⟨hxEP, hxv⟩ A; rw [le_setReduction_iff]; intro Z hZA
    rw [← Finset.sum_sdiff hZA, add_comm]
    exact add_le_add (hxEP Z) (Finset.sum_le_sum fun e _ ↦ hxv e)

private lemma int_val_of_int_sdiff {f : Finset E → ℝ} [DecidableEq E]
    (hf_int : f ∈ intVectors (Finset E)) {v : E → ℝ} (hv_int : v ∈ intVectors E)
    (A Z : Finset E) : f Z + ∑ e ∈ A \ Z, v e ∈ Set.range (Int.cast : ℤ → ℝ) := by
  obtain ⟨fZ, hfZ⟩ := exists_int_eq_of_mem_intVectors hf_int
  obtain ⟨vZ, hvZ⟩ := exists_int_eq_of_mem_intVectors hv_int
  refine ⟨fZ Z + ∑ e ∈ A \ Z, vZ e, ?_⟩; rw [← hfZ, ← hvZ]; push_cast; rfl

/-- If `f` and `v` are integer-valued, then `setReduction f v` is integer-valued. -/
theorem setReduction_mem_intVectors [DecidableEq E] {f : Finset E → ℝ}
    (hf_int : f ∈ intVectors (Finset E)) {v : E → ℝ} (hv_int : v ∈ intVectors E) :
    setReduction f v ∈ intVectors (Finset E) := fun A ↦ by
  obtain ⟨Z, -, hZ⟩ := exists_subset_setReduction_eq f v A
  rw [hZ]; exact int_val_of_int_sdiff hf_int hv_int A Z

/-- **Integral Fujishige Theorem 3.3**:
`extendedPolymatroid (setReduction f v) ∩ intVectors E` equals
`{x ∈ extendedPolymatroid f ∩ intVectors E | x ≤ v}`. -/
theorem extendedPolymatroid_setReduction_inter_intVectors [DecidableEq E] {f : Finset E → ℝ}
    (h0 : f ∅ = 0) (v : E → ℝ) :
    extendedPolymatroid (setReduction f v) ∩ intVectors E =
      {x ∈ extendedPolymatroid f ∩ intVectors E | x ≤ v} := by
  rw [extendedPolymatroid_setReduction h0 v]; ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto

/-- The *lower reduction* `g^v(A) = max_{Z ⊆ A} (g Z + ∑ e ∈ A \ Z, v e)` of `g` by `v`. -/
@[expose] def supermodularReduction [DecidableEq E] [AddCommMonoid K] [LinearOrder K]
    (g : Finset E → K) (v : E → K) (A : Finset E) : K :=
  A.powerset.sup' (Finset.powerset_nonempty A) (fun Z ↦ g Z + ∑ e ∈ A \ Z, v e)

/-- Definitional equality for `Optimization.supermodularReduction`. -/
theorem supermodularReduction_def [DecidableEq E] [AddCommMonoid K] [LinearOrder K]
    (g : Finset E → K) (v : E → K) (A : Finset E) :
    supermodularReduction g v A =
      A.powerset.sup' (Finset.powerset_nonempty A) (fun Z ↦ g Z + ∑ e ∈ A \ Z, v e) := rfl

/-- Lower bound `g Z + ∑ e ∈ A \ Z, v e ≤ supermodularReduction g v A` for any `Z ⊆ A`. -/
theorem le_supermodularReduction [DecidableEq E] [AddCommMonoid K] [LinearOrder K]
    (g : Finset E → K) (v : E → K) {Z A : Finset E} (hZA : Z ⊆ A) :
    g Z + ∑ e ∈ A \ Z, v e ≤ supermodularReduction g v A :=
  Finset.le_sup' (fun Z ↦ g Z + ∑ e ∈ A \ Z, v e) (Finset.mem_powerset.mpr hZA)

/-- Upper bound characterization for `supermodularReduction g v A`. -/
theorem supermodularReduction_le_iff [DecidableEq E] [AddCommMonoid K] [LinearOrder K]
    {g : Finset E → K} {v : E → K} {A : Finset E} {c : K} :
    supermodularReduction g v A ≤ c ↔ ∀ Z ⊆ A, g Z + ∑ e ∈ A \ Z, v e ≤ c := by
  rw [supermodularReduction_def, Finset.sup'_le_iff]; simp only [Finset.mem_powerset]

/-- Every `supermodularReduction g v A` is attained by some subset `Z ⊆ A`. -/
theorem exists_subset_supermodularReduction_eq [DecidableEq E] [AddCommMonoid K] [LinearOrder K]
    (g : Finset E → K) (v : E → K) (A : Finset E) :
    ∃ Z ⊆ A, supermodularReduction g v A = g Z + ∑ e ∈ A \ Z, v e := by
  obtain ⟨Z, hZ, hEq⟩ := Finset.exists_mem_eq_sup'
    (Finset.powerset_nonempty A) (fun Z ↦ g Z + ∑ e ∈ A \ Z, v e)
  exact ⟨Z, Finset.mem_powerset.mp hZ, hEq⟩

/-- `g A` is bounded above by `supermodularReduction g v A`. -/
theorem self_le_supermodularReduction [DecidableEq E] [AddCommMonoid K] [LinearOrder K]
    (g : Finset E → K) (v : E → K) (A : Finset E) : g A ≤ supermodularReduction g v A := by
  simpa using le_supermodularReduction g v (Finset.Subset.refl A)

/-- Evaluating `supermodularReduction g v` at the empty set yields `g ∅`. -/
@[simp, grind =] theorem supermodularReduction_empty [DecidableEq E] [AddCommMonoid K]
    [LinearOrder K] (g : Finset E → K) (v : E → K) : supermodularReduction g v ∅ = g ∅ := by
  refine le_antisymm (supermodularReduction_le_iff.mpr fun Z hZ ↦ ?_)
    (self_le_supermodularReduction g v ∅)
  obtain rfl := Finset.subset_empty.mp hZ; simp

/-- **Dual Fujishige Reduction Supermodularity**: `supermodularReduction g v` is supermodular. -/
theorem isSupermodular_supermodularReduction [DecidableEq E] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {g : Finset E → K}
    (hg : PaperLib.GeneralizedPermutahedron.IsSupermodular g) (v : E → K) :
    PaperLib.GeneralizedPermutahedron.IsSupermodular (supermodularReduction g v) := by
  rw [PaperLib.GeneralizedPermutahedron.isSupermodular_iff]; intro A B
  obtain ⟨X, hXA, hX⟩ := exists_subset_supermodularReduction_eq g v A
  obtain ⟨Y, hYB, hY⟩ := exists_subset_supermodularReduction_eq g v B
  have h1 := add_le_add (hg.apply X Y) (sum_sdiff_union_add_sum_sdiff_inter v hXA hYB).ge
  have h2 := add_le_add (le_supermodularReduction g v (Finset.union_subset_union hXA hYB))
    (le_supermodularReduction g v (Finset.inter_subset_inter hXA hYB))
  have hid1 : supermodularReduction g v A + supermodularReduction g v B =
      (g X + g Y) + ((∑ e ∈ A \ X, v e) + (∑ e ∈ B \ Y, v e)) := by rw [hX, hY]; ac_rfl
  have hid2 : (g (X ∪ Y) + g (X ∩ Y)) +
      ((∑ e ∈ (A ∪ B) \ (X ∪ Y), v e) + (∑ e ∈ (A ∩ B) \ (X ∩ Y), v e)) =
      (g (X ∪ Y) + ∑ e ∈ (A ∪ B) \ (X ∪ Y), v e) +
      (g (X ∩ Y) + ∑ e ∈ (A ∩ B) \ (X ∩ Y), v e) := by ac_rfl
  exact (hid1.trans_le h1).trans (hid2.trans_le h2)

/-- **Dual Fujishige Theorem 3.3 (`SP(g^v)`)**: for `g ∅ = 0`,
`supermodularPolyhedron (supermodularReduction g v) = {x ∈ supermodularPolyhedron g | v ≤ x}`. -/
theorem supermodularPolyhedron_supermodularReduction [DecidableEq E] [AddCommMonoid K]
    [LinearOrder K] [IsOrderedAddMonoid K] {g : Finset E → K} (h0 : g ∅ = 0) (v : E → K) :
    supermodularPolyhedron (supermodularReduction g v) =
      {x ∈ supermodularPolyhedron g | v ≤ x} := by
  ext x; simp only [mem_supermodularPolyhedron_iff]
  refine ⟨fun hx ↦ ⟨fun A ↦ (self_le_supermodularReduction g v A).trans (hx A), fun e ↦ ?_⟩, ?_⟩
  · simpa [h0] using (le_supermodularReduction g v (Finset.empty_subset {e})).trans (hx {e})
  · rintro ⟨hxSP, hvx⟩ A; rw [supermodularReduction_le_iff]; intro Z hZA
    rw [← Finset.sum_sdiff hZA, add_comm]
    exact add_le_add (Finset.sum_le_sum fun e _ ↦ hvx e) (hxSP Z)

/-- If `g` and `v` are integer-valued, then `supermodularReduction g v` is integer-valued. -/
theorem supermodularReduction_mem_intVectors [DecidableEq E] {g : Finset E → ℝ}
    (hg_int : g ∈ intVectors (Finset E)) {v : E → ℝ} (hv_int : v ∈ intVectors E) :
    supermodularReduction g v ∈ intVectors (Finset E) := fun A ↦ by
  obtain ⟨Z, -, hZ⟩ := exists_subset_supermodularReduction_eq g v A
  rw [hZ]; exact int_val_of_int_sdiff hg_int hv_int A Z

/-- **Integral Dual Fujishige Theorem 3.3**:
`supermodularPolyhedron (supermodularReduction g v) ∩ intVectors E` equals
`{x ∈ supermodularPolyhedron g ∩ intVectors E | v ≤ x}`. -/
theorem supermodularPolyhedron_supermodularReduction_inter_intVectors [DecidableEq E]
    {g : Finset E → ℝ} (h0 : g ∅ = 0) (v : E → ℝ) :
    supermodularPolyhedron (supermodularReduction g v) ∩ intVectors E =
      {x ∈ supermodularPolyhedron g ∩ intVectors E | v ≤ x} := by
  rw [supermodularPolyhedron_supermodularReduction h0 v]; ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto

/-! ### Compactness, extreme points, and integrality of base polyhedra -/

/-- On any finite ground type `E`, `supermodularBasePolyhedron g` is compact in `E → ℝ`. -/
theorem isCompact_supermodularBasePolyhedron {E : Type*} [Fintype E] (g : Finset E → ℝ) :
    IsCompact (supermodularBasePolyhedron g) := by
  have heq : supermodularBasePolyhedron g =
      (Homeomorph.neg (E → ℝ)) ⁻¹' basePolyhedron (fun S ↦ -g S) := by
    ext x; exact mem_supermodularBasePolyhedron_iff_neg_mem_basePolyhedron (E := E) (K := ℝ)
  rw [heq]; exact (Homeomorph.neg (E → ℝ)).isCompact_preimage.mpr (isCompact_basePolyhedron _)

private def finsetSumDual {E : Type*} (S : Finset E) : Module.Dual ℝ (E → ℝ) where
  toFun x := ∑ e ∈ S, x e
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum]

private def dualSumSet {E : Type*} [Fintype E] : Finset E ⊕ Unit → Finset E
  | Sum.inl S => S
  | Sum.inr () => Finset.univ

private def basePolyhedronDual {E : Type*} [Fintype E] :
    Finset E ⊕ Unit → Module.Dual ℝ (E → ℝ)
  | Sum.inl S => -finsetSumDual S
  | Sum.inr () => finsetSumDual Finset.univ

private def basePolyhedronRhs {E : Type*} [Fintype E] (f : Finset E → ℝ) :
    Finset E ⊕ Unit → ℝ
  | Sum.inl S => -f S
  | Sum.inr () => f Finset.univ

private lemma basePolyhedron_eq_tauCeti_polyhedron {E : Type*} [Fintype E] (f : Finset E → ℝ) :
    basePolyhedron f = TauCeti.polyhedron basePolyhedronDual (basePolyhedronRhs f) := by
  ext x; rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff, TauCeti.mem_polyhedron]
  refine ⟨fun ⟨hxEP, hxTot⟩ j ↦ ?_, fun h ↦ ⟨fun S ↦ ?_, ?_⟩⟩
  · cases j with
    | inl S => simpa [basePolyhedronDual, basePolyhedronRhs, finsetSumDual] using hxEP S
    | inr u => simpa [basePolyhedronDual, basePolyhedronRhs, finsetSumDual] using hxTot.ge
  · simpa [basePolyhedronDual, basePolyhedronRhs, finsetSumDual] using h (Sum.inl S)
  · have hle := h (Sum.inl Finset.univ); have hge := h (Sum.inr ())
    simp only [basePolyhedronDual, basePolyhedronRhs, finsetSumDual, LinearMap.neg_apply,
      LinearMap.coe_mk, AddHom.coe_mk] at hle hge
    exact le_antisymm (neg_le_neg_iff.mp hle) hge

private lemma mem_extremePoints_basePolyhedron_iff_tight_ker {E : Type*} [Fintype E]
    (f : Finset E → ℝ) {z : E → ℝ} :
    z ∈ (basePolyhedron f).extremePoints ℝ ↔
      z ∈ basePolyhedron f ∧
        ∀ w : E → ℝ, (∀ S : Finset E, IsTightSet f z S → ∑ e ∈ S, w e = 0) → w = 0 := by
  rw [basePolyhedron_eq_tauCeti_polyhedron f, TauCeti.mem_extremePoints_polyhedron_iff,
    ← basePolyhedron_eq_tauCeti_polyhedron f]
  have hact : ∀ j, j ∈ TauCeti.activeSet basePolyhedronDual (basePolyhedronRhs f) z ↔
      IsTightSet f z (dualSumSet j) := by
    rintro (S | ⟨⟩) <;> simp [TauCeti.mem_activeSet, basePolyhedronDual, basePolyhedronRhs,
      finsetSumDual, dualSumSet, isTightSet_iff]
  have hdual : ∀ (j) (w : E → ℝ), basePolyhedronDual j w = 0 ↔ ∑ e ∈ dualSumSet j, w e = 0 := by
    rintro (S | ⟨⟩) w <;> simp [basePolyhedronDual, finsetSumDual, dualSumSet]
  refine and_congr_right fun _ ↦ ⟨fun hker w hw ↦ hker w fun j hj ↦ ?_, fun hker w hw ↦ ?_⟩
  · exact (hdual j w).mpr (hw _ ((hact j).mp hj))
  · exact hker w fun S hS ↦ (hdual (Sum.inl S) w).mp (hw (Sum.inl S) ((hact (Sum.inl S)).mpr hS))

/-- Every greedy vector `greedyVec f σ` of normalized submodular `f` is an extreme point of
`basePolyhedron f`. -/
theorem greedyVec_mem_extremePoints_basePolyhedron {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f)
    (σ : Fin (Fintype.card E) ≃ E) :
    greedyVec f σ ∈ (basePolyhedron f).extremePoints ℝ := by
  rw [mem_extremePoints_basePolyhedron_iff_tight_ker]
  refine ⟨greedyVec_mem_basePolyhedron h0 hf σ, fun w hw ↦ ?_⟩
  ext e; obtain ⟨i, rfl⟩ := σ.surjective e
  have h1 := hw (chainPrefix σ i.succ) (isTightSet_greedyVec_chainPrefix h0 σ i.succ)
  have h0' := hw (chainPrefix σ i.castSucc) (isTightSet_greedyVec_chainPrefix h0 σ i.castSucc)
  rwa [chainPrefix_succ, Finset.sum_insert (notMem_chainPrefix_castSucc σ i), h0', add_zero] at h1

private lemma tight_step_card_one {E : Type*} [Fintype E] [DecidableEq E] {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) {z : E → ℝ} (hz : z ∈ basePolyhedron f)
    (hext : ∀ w : E → ℝ, (∀ U : Finset E, IsTightSet f z U → ∑ e ∈ U, w e = 0) → w = 0)
    {T T₁ : Finset E} (hT : IsTightSet f z T) (hT₁ : IsTightSet f z T₁) (hTT₁ : T ⊂ T₁)
    (hmin : ∀ U : Finset E, IsTightSet f z U → T ⊂ U → T₁.card ≤ U.card) :
    (T₁ \ T).card = 1 := by
  have hpos : 0 < (T₁ \ T).card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hTT₁.not_subset)
  suffices hle1 : (T₁ \ T).card ≤ 1 by omega
  by_contra hgt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hgt)
  obtain ⟨haT₁, haT⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbT₁, hbT⟩ := Finset.mem_sdiff.mp hb
  let w : E → ℝ := fun e ↦ if e = a then 1 else if e = b then -1 else 0
  have hw_zero : ∀ U : Finset E, IsTightSet f z U → ∑ e ∈ U, w e = 0 := fun U hU ↦ by
    have hno_sep : ∀ x y : E, x ∈ T₁ → x ∉ T → y ∈ T₁ → y ∉ T → x ≠ y → ¬(x ∈ U ∧ y ∉ U) := by
      rintro x y hxT₁ hxT hyT₁ hyT _ ⟨hxU, hyU⟩
      let U' : Finset E := (U ∩ T₁) ∪ T
      have hTU' : T ⊂ U' := (Finset.ssubset_iff_of_subset Finset.subset_union_right).mpr
        ⟨x, Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxU, hxT₁⟩), hxT⟩
      have hU'T₁ : U' ⊂ T₁ :=
        (Finset.ssubset_iff_of_subset (Finset.union_subset Finset.inter_subset_right hTT₁.le)).mpr
          ⟨y, hyT₁, fun h ↦ (Finset.mem_union.mp h).elim
            (fun h1 ↦ hyU (Finset.mem_inter.mp h1).1) hyT⟩
      have hlt : U'.card < T₁.card := Finset.card_lt_card hU'T₁
      have hle : T₁.card ≤ U'.card := hmin U' ((hU.inter hf hz.1 hT₁).union hf hz.1 hT) hTU'
      omega
    have hw_eq : ∀ e, w e = (if e = a then (1 : ℝ) else 0) + (if e = b then (-1 : ℝ) else 0) :=
      fun e ↦ by dsimp only [w]; split_ifs with h1 h2
                 · exact absurd (h1.symm.trans h2) hab
                 all_goals norm_num
    simp_rw [hw_eq, Finset.sum_add_distrib, Finset.sum_ite_eq']
    by_cases haU : a ∈ U
    · have hbU : b ∈ U := by_contra fun hbU ↦ hno_sep a b haT₁ haT hbT₁ hbT hab ⟨haU, hbU⟩
      simp [haU, hbU]
    · have hbU : b ∉ U := fun hbU ↦ hno_sep b a hbT₁ hbT haT₁ haT hab.symm ⟨hbU, haU⟩
      simp [haU, hbU]
  have hwa : w a = 0 := congrFun (hext w hw_zero) a; simp [w] at hwa

private lemma exists_chain_from_tight {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f) {z : E → ℝ} (hz : z ∈ basePolyhedron f)
    (hext : ∀ w : E → ℝ, (∀ U : Finset E, IsTightSet f z U → ∑ e ∈ U, w e = 0) → w = 0) :
    ∀ (k : ℕ) (T : Finset E), (Finset.univ \ T).card = k → IsTightSet f z T →
      ∃ (S : Fin (k + 1) → Finset E) (e : Fin k → E),
        S 0 = T ∧ (∀ j, IsTightSet f z (S j)) ∧
          ∀ i : Fin k, e i ∉ S i.castSucc ∧ S i.succ = insert (e i) (S i.castSucc) := by
  classical
  intro k; induction k with
  | zero =>
    intro T hk hT
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)
    have hTun : T = Finset.univ := Finset.eq_univ_of_forall fun e ↦ hsub (Finset.mem_univ e)
    exact ⟨fun _ ↦ Finset.univ, Fin.elim0, hTun.symm, fun _ ↦ hTun ▸ hT, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro T hk hT
    have hT_ssub_univ : T ⊂ Finset.univ :=
      (Finset.ssubset_iff_of_subset (Finset.subset_univ T)).mpr (by
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ T).card)
        exact ⟨e, Finset.mem_univ e, (Finset.mem_sdiff.mp he).2⟩)
    let ℱ : Finset (Finset E) := Finset.univ.filter (fun U ↦ IsTightSet f z U ∧ T ⊂ U)
    have hℱ_ne : ℱ.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, isTightSet_univ_of_mem_basePolyhedron hz, hT_ssub_univ⟩⟩
    obtain ⟨T₁, hT₁_mem, hT₁_min⟩ := Finset.exists_min_image ℱ Finset.card hℱ_ne
    obtain ⟨_, hT₁_tight, hTT₁⟩ := Finset.mem_filter.mp hT₁_mem
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp (tight_step_card_one hf hz hext hT hT₁_tight hTT₁
      fun U hU hTU ↦ hT₁_min U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU, hTU⟩))
    have he₀T : e₀ ∉ T := (Finset.mem_sdiff.mp (he₀ ▸ Finset.mem_singleton_self e₀)).2
    have hT₁_eq : T₁ = insert e₀ T := by
      rw [← Finset.union_sdiff_of_subset hTT₁.le, he₀, Finset.union_comm, Finset.singleton_union]
    have hk' : (Finset.univ \ T₁).card = k := by
      have hsdiff : Finset.univ \ T₁ = (Finset.univ \ T).erase e₀ := by ext e; simp [hT₁_eq]
      rw [hsdiff, Finset.card_erase_of_mem
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e₀, he₀T⟩), hk]; omega
    obtain ⟨S', e', hS'0, hS'tight, hS'step⟩ := ih T₁ hk' hT₁_tight
    refine ⟨Fin.cons T S', Fin.cons e₀ e', by simp, ?_, ?_⟩
    · intro j; refine Fin.cases hT (fun j' ↦ ?_) j; simpa using hS'tight j'
    · intro i; refine Fin.cases ?_ (fun i' ↦ ?_) i
      · exact ⟨by simpa using he₀T, by simpa [hT₁_eq] using hS'0⟩
      · simpa using hS'step i'

/-- **Fujishige–Tomizawa Extreme-Point Theorem (1983, Theorem 3.4)**: every extreme point of
`basePolyhedron f` is `greedyVec f σ` for some `σ : Fin (Fintype.card E) ≃ E`. -/
theorem exists_perm_greedyVec_of_mem_extremePoints_basePolyhedron {E : Type*} [Fintype E]
    [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f)
    {z : E → ℝ} (hz : z ∈ (basePolyhedron f).extremePoints ℝ) :
    ∃ σ : Fin (Fintype.card E) ≃ E, z = greedyVec f σ := by
  obtain ⟨hzB, hext⟩ := (mem_extremePoints_basePolyhedron_iff_tight_ker f).mp hz
  obtain ⟨S, e, hS0, hStight, hSstep⟩ := exists_chain_from_tight hf hzB hext (Fintype.card E) ∅
    (by simp) (isTightSet_empty_of_map_empty h0 z)
  have he_notMem : ∀ i, e i ∉ S i.castSucc := fun i ↦ (hSstep i).1
  have hS_succ : ∀ i, S i.succ = insert (e i) (S i.castSucc) := fun i ↦ (hSstep i).2
  have hS_mono : Monotone S := Fin.monotone_iff_le_succ.mpr fun i ↦ by
    rw [hS_succ i]; exact Finset.subset_insert _ _
  have he_inj : Function.Injective e := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (hij ▸ hS_mono (Nat.succ_le_of_lt hlt)
        (hS_succ i ▸ Finset.mem_insert_self _ _)) (he_notMem j)
    · rfl
    · exact absurd (hij.symm ▸ hS_mono (Nat.succ_le_of_lt hgt)
        (hS_succ j ▸ Finset.mem_insert_self _ _)) (he_notMem i)
  let σ : Fin (Fintype.card E) ≃ E := Equiv.ofBijective e
    ((Fintype.bijective_iff_injective_and_card e).mpr ⟨he_inj, Fintype.card_fin _⟩)
  have hpref : ∀ k : Fin (Fintype.card E + 1), chainPrefix σ k = S k := fun k ↦ by
    induction k using Fin.induction with
    | zero => rw [chainPrefix_zero, hS0]
    | succ i ih => rw [chainPrefix_succ, ih, hS_succ i]; rfl
  refine ⟨σ, ?_⟩
  ext x; obtain ⟨i, rfl⟩ := σ.surjective x
  rw [greedyVec_sigma, hpref i.succ, hpref i.castSucc, ← isTightSet_iff.mp (hStight i.succ),
    ← isTightSet_iff.mp (hStight i.castSucc), hS_succ i, Finset.sum_insert (he_notMem i),
    add_sub_cancel_right]; rfl

/-- The extreme points of `basePolyhedron f` equal
`Set.range (greedyVec (n := Fintype.card E) f)`. -/
theorem extremePoints_basePolyhedron_eq_range_greedyVec {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) :
    (basePolyhedron f).extremePoints ℝ = Set.range (greedyVec (n := Fintype.card E) f) := by
  ext z
  refine ⟨fun hz ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ greedyVec_mem_extremePoints_basePolyhedron h0 hf σ⟩
  obtain ⟨σ, rfl⟩ := exists_perm_greedyVec_of_mem_extremePoints_basePolyhedron h0 hf hz
  exact ⟨σ, rfl⟩

/-- **Fujishige–Tomizawa Extreme-Point Characterization** for `basePolyhedron f`. -/
theorem mem_basePolyhedron_extremePoints_iff {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) {z : E → ℝ} :
    z ∈ (basePolyhedron f).extremePoints ℝ ↔
      ∃ σ : Fin (Fintype.card E) ≃ E, z = greedyVec f σ :=
  ⟨exists_perm_greedyVec_of_mem_extremePoints_basePolyhedron h0 hf,
    fun ⟨σ, hσ⟩ ↦ hσ ▸ greedyVec_mem_extremePoints_basePolyhedron h0 hf σ⟩

/-- **Convex Hull of Greedy Vectors (`B(f)`)**: `basePolyhedron f` equals the convex hull of
greedy vectors. -/
theorem basePolyhedron_eq_convexHull_greedyVec {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) :
    basePolyhedron f = convexHull ℝ (Set.range (greedyVec (n := Fintype.card E) f)) := by
  rw [← extremePoints_basePolyhedron_eq_range_greedyVec h0 hf,
    Convex.convexHull_extremePoints (isCompact_basePolyhedron f) (convex_basePolyhedron f)]

/-- Every greedy vector of an integer-valued set function is integer-valued. -/
theorem greedyVec_mem_intVectors {E : Type*} [DecidableEq E] {n : ℕ} {f : Finset E → ℝ}
    (hf_int : f ∈ intVectors (Finset E)) (σ : Fin n ≃ E) : greedyVec f σ ∈ intVectors E := by
  obtain ⟨fZ, hfZ⟩ := exists_int_eq_of_mem_intVectors hf_int
  exact fun e ↦ ⟨greedyVec fZ σ e,
    by simp only [greedyVec_apply, marginalReturn_def, ← hfZ, Int.cast_sub]⟩

/-- **Integrality of Extreme Points**: extreme points of `basePolyhedron f` lie in `intVectors E`
when `f` is integer-valued. -/
theorem extremePoints_basePolyhedron_subset_intVectors {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f)
    (hf_int : f ∈ intVectors (Finset E)) :
    (basePolyhedron f).extremePoints ℝ ⊆ intVectors E := by
  rw [extremePoints_basePolyhedron_eq_range_greedyVec h0 hf]
  rintro _ ⟨σ, rfl⟩; exact greedyVec_mem_intVectors hf_int σ

/-- **Hole-Free Property of Integral Base Polyhedra**: integer points of `basePolyhedron f`
coincide with those of `convexHull ℝ (Set.range (greedyVec (n := Fintype.card E) f))`. -/
theorem basePolyhedron_inter_intVectors_eq_convexHull_inter_intVectors {E : Type*} [Fintype E]
    [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) :
    basePolyhedron f ∩ intVectors E =
      convexHull ℝ (Set.range (greedyVec (n := Fintype.card E) f)) ∩ intVectors E :=
  congrArg (· ∩ intVectors E) (basePolyhedron_eq_convexHull_greedyVec h0 hf)

/-- Extreme-point characterization for `supermodularBasePolyhedron g` via `dualSetFn g`. -/
theorem mem_supermodularBasePolyhedron_extremePoints_iff {E : Type*} [Fintype E] [DecidableEq E]
    {g : Finset E → ℝ} (h0 : g ∅ = 0) (hg : PaperLib.GeneralizedPermutahedron.IsSupermodular g)
    {z : E → ℝ} :
    z ∈ (supermodularBasePolyhedron g).extremePoints ℝ ↔
      ∃ σ : Fin (Fintype.card E) ≃ E, z = greedyVec (dualSetFn g) σ := by
  rw [supermodularBasePolyhedron_eq_basePolyhedron_dualSetFn h0]
  exact mem_basePolyhedron_extremePoints_iff (dualSetFn_empty g)
    (isSubmodular_dualSetFn_of_isSupermodular hg)

/-- Convex hull representation of `supermodularBasePolyhedron g` via `dualSetFn g`. -/
theorem supermodularBasePolyhedron_eq_convexHull_greedyVec {E : Type*} [Fintype E] [DecidableEq E]
    {g : Finset E → ℝ} (h0 : g ∅ = 0) (hg : PaperLib.GeneralizedPermutahedron.IsSupermodular g) :
    supermodularBasePolyhedron g =
      convexHull ℝ (Set.range (greedyVec (n := Fintype.card E) (dualSetFn g))) := by
  rw [supermodularBasePolyhedron_eq_basePolyhedron_dualSetFn h0]
  exact basePolyhedron_eq_convexHull_greedyVec (dualSetFn_empty g)
    (isSubmodular_dualSetFn_of_isSupermodular hg)

/-! ### Non-vacuity and separation witnesses on `Fin 2` -/

/-- `cardSqFinTwo` (`S ↦ |S|^2` on `Fin 2`) is supermodular. -/
theorem isSupermodular_cardSqFinTwo :
    PaperLib.GeneralizedPermutahedron.IsSupermodular cardSqFinTwo := by
  rw [PaperLib.GeneralizedPermutahedron.isSupermodular_iff]; decide

/-- Non-vacuity and separation witnesses for `supermodularBasePolyhedron cardSqFinTwo`. -/
theorem supermodularBasePolyhedron_cardSqFinTwo_witnesses :
    (![3, 1] : Fin 2 → ℤ) ∈ supermodularBasePolyhedron cardSqFinTwo ∧
      (![1, 3] : Fin 2 → ℤ) ∈ supermodularBasePolyhedron cardSqFinTwo ∧
      (![3, 2] : Fin 2 → ℤ) ∈ supermodularPolyhedron cardSqFinTwo ∧
      (![3, 2] : Fin 2 → ℤ) ∉ supermodularBasePolyhedron cardSqFinTwo ∧
      (0 : Fin 2 → ℤ) ∉ supermodularPolyhedron cardSqFinTwo := by
  simp only [mem_supermodularBasePolyhedron_iff, mem_supermodularPolyhedron_iff]; decide

/-- Real-valued rank-one uniform cap function on `Finset (Fin 2)`. -/
@[expose] def uniformCapOneFinTwoReal (S : Finset (Fin 2)) : ℝ := (uniformCapOneFinTwo S : ℝ)

/-- Definitional equality for `Optimization.uniformCapOneFinTwoReal`. -/
theorem uniformCapOneFinTwoReal_def (S : Finset (Fin 2)) :
    uniformCapOneFinTwoReal S = (uniformCapOneFinTwo S : ℝ) := rfl

/-- Pointwise evaluation of `Optimization.uniformCapOneFinTwoReal`. -/
@[simp, grind =] theorem uniformCapOneFinTwoReal_apply (S : Finset (Fin 2)) :
    uniformCapOneFinTwoReal S = (uniformCapOneFinTwo S : ℝ) := rfl

/-- `uniformCapOneFinTwoReal` is normalized, submodular, and integer-valued. -/
theorem isSubmodular_uniformCapOneFinTwoReal :
    uniformCapOneFinTwoReal ∅ = 0 ∧ TauCeti.IsSubmodular uniformCapOneFinTwoReal ∧
      uniformCapOneFinTwoReal ∈ intVectors (Finset (Fin 2)) := by
  refine ⟨by rw [uniformCapOneFinTwoReal_apply, uniformCapOneFinTwo_apply]; simp, ?_,
    fun S ↦ ⟨uniformCapOneFinTwo S, rfl⟩⟩
  rw [TauCeti.isSubmodular_def]; intro A B
  have h := isPolymatroidFn_uniformCapOneFinTwo.submodular.apply A B
  simpa only [uniformCapOneFinTwoReal_apply, Int.cast_add] using Int.cast_le.mpr h

/-- Extreme-point and integrality witnesses on `Fin 2` for `uniformCapOneFinTwoReal`. -/
theorem extremePoints_uniformCapOneFinTwoReal_witnesses :
    (![1, 0] : Fin 2 → ℝ) ∈ (basePolyhedron uniformCapOneFinTwoReal).extremePoints ℝ ∧
      (![0, 1] : Fin 2 → ℝ) ∈ (basePolyhedron uniformCapOneFinTwoReal).extremePoints ℝ ∧
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ basePolyhedron uniformCapOneFinTwoReal ∧
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∉
        (basePolyhedron uniformCapOneFinTwoReal).extremePoints ℝ := by
  obtain ⟨h0, hsub, hint⟩ := isSubmodular_uniformCapOneFinTwoReal
  have h10 : (![1, 0] : Fin 2 → ℝ) = greedyVec uniformCapOneFinTwoReal (Equiv.refl (Fin 2)) := by
    ext i; fin_cases i <;> simp [greedyVec_apply, marginalReturn_def]
  have h01 : (![0, 1] : Fin 2 → ℝ) = greedyVec uniformCapOneFinTwoReal (Equiv.swap 0 1) := by
    ext i; fin_cases i <;> simp [greedyVec_apply, marginalReturn_def]
  have hhalf_mem : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ basePolyhedron uniformCapOneFinTwoReal := by
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
    refine ⟨fun S ↦ ?_, by norm_num [Fin.sum_univ_two, uniformCapOneFinTwo_apply]⟩
    fin_cases S <;> norm_num [Fin.sum_univ_two, uniformCapOneFinTwo_apply]
  have hhalf_not_int : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∉ intVectors (Fin 2) := by
    intro h; obtain ⟨z, hz⟩ := h 0; simp only [Matrix.cons_val_zero] at hz
    have hz1 : 0 < z :=
      Int.cast_lt.mp (by push_cast; linarith : ((0 : ℤ) : ℝ) < (z : ℝ))
    have hz2 : z < 1 :=
      Int.cast_lt.mp (by push_cast; linarith : (z : ℝ) < ((1 : ℤ) : ℝ))
    omega
  refine ⟨h10 ▸ greedyVec_mem_extremePoints_basePolyhedron h0 hsub _,
    h01 ▸ greedyVec_mem_extremePoints_basePolyhedron h0 hsub _, hhalf_mem, fun h_ext ↦
      hhalf_not_int (extremePoints_basePolyhedron_subset_intVectors h0 hsub hint h_ext)⟩

/-- Set-reduction separation witness on `Fin 2` for `setReduction uniformCapOneFinTwo ![0, 1]`. -/
theorem setReduction_uniformCapOneFinTwo_witnesses :
    TauCeti.IsSubmodular (setReduction uniformCapOneFinTwo (![0, 1] : Fin 2 → ℤ)) ∧
      (![0, 1] : Fin 2 → ℤ) ∈
        extendedPolymatroid (setReduction uniformCapOneFinTwo (![0, 1] : Fin 2 → ℤ)) ∧
      (![1, 0] : Fin 2 → ℤ) ∉
        extendedPolymatroid (setReduction uniformCapOneFinTwo (![0, 1] : Fin 2 → ℤ)) := by
  refine ⟨isSubmodular_setReduction isPolymatroidFn_uniformCapOneFinTwo.submodular _, ?_, ?_⟩
  · rw [extendedPolymatroid_setReduction (by decide : uniformCapOneFinTwo ∅ = 0)]
    exact ⟨by rw [mem_extendedPolymatroid_iff]; decide, fun i ↦ by fin_cases i <;> decide⟩
  · rw [extendedPolymatroid_setReduction (by decide : uniformCapOneFinTwo ∅ = 0)]
    rintro ⟨_, hle⟩; exact absurd (hle 0) (by decide)

end Optimization
