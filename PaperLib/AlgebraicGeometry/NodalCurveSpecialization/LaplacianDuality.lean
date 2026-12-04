module

public import PaperLib.AlgebraicGeometry.Curves.BalancedMultidegree
public import PaperLib.AlgebraicGeometry.NodalCurveSpecialization.DualGraphSmoothing.Smoothing
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Picard.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Space

import PaperLib.AlgebraicGeometry.NodalCurveSpecialization.DualGraphSmoothing.TailContraction
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic

/-!
# Semistable Laplacian-Intersection Duality and Abstract Baker Specialization

Connects projective Riemann–Roch linear-system ranks on proper integral curves over a field to
combinatorial chip-firing on `TauCeti.DualGraph`, proves negative-Laplacian duality between
`TauCeti.NumericalType` Picard groups and `TauCeti.DualGraph` Picard groups, establishes the
axiomatic Baker Specialization Principle for ordered divisor groups, and exhibits strict
specialization and smoothing rank-jumping witnesses on the genus-`2` theta graph.

## Main declarations

* `SchemeWeilDivisor.linearSystemRank`, `SchemeWeilDivisor.linearSystemRank_zero_projectiveLine`:
  algebraic linear-system rank $r_C(D) = \dim_k H^0(C, \mathcal{O}_C(D)) - 1 \in \mathbb{Z}$,
  proper-curve finiteness guards, complete-linear-system nonemptiness, linear-equivalence
  invariance, single-point residue-degree bounds, and rational-combination subtraction.
* `TauCeti.DualGraph.IsLaplacianCompatible`, `TauCeti.DualGraph.laplacianIntersectionMatrix`:
  symmetric row-sum-zero integer matrices whose off-diagonal entries match `G.halfEdgeLink`, with
  existence, uniqueness, diagonal cut-valence formulas, and negative-Laplacian identities.
* `TauCeti.DualGraph.toNumericalType`, `TauCeti.DualGraph.numericalTypePicEquiv`,
  `TauCeti.DualGraph.numericalTypePicZeroEquiv`,
  `TauCeti.DualGraph.arithmeticGenus_numericalType_of_equiv`: canonical semistable
  `TauCeti.NumericalType` and Picard, Jacobian, and signed-genus isomorphisms.
* `TauCeti.DualGraph.le_bakerNorineRank_of_specialization`,
  `TauCeti.DualGraph.le_bakerNorineRank_of_exists_unit_specialization`,
  `TauCeti.DualGraph.bakerNorineRank_canonicalDivisor_thetaGraph`,
  `TauCeti.DualGraph.bakerNorineRank_lt_smoothing_univ_one_neg_one_thetaGraph`: axiomatic Baker
  Specialization Principle and `thetaGraph` rank-jumping witnesses.
-/

@[expose] public section

open CategoryTheory Limits Order AlgebraicGeometry Finset Matrix

/-! ### Algebraic linear-system rank on integral curves over a field -/

namespace TauCeti.AlgebraicGeometry.SchemeWeilDivisor

universe u

section Defs

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C]
  [IsLocallyNoetherian C]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]

/-- Algebraic linear-system rank (projective Riemann–Roch dimension)
$r_C(D) := \dim_k H^0(C, \mathcal{O}_C(D)) - 1 \in \mathbb{Z}$ of a Weil divisor `D` on an integral
locally Noetherian scheme `C` over `k` whose codimension-one local rings are discrete valuation
rings.

To guard Mathlib's totalized `Module.finrank` default (`0` on infinite-dimensional spaces), all
geometric rank theorems assume `[IsProper (C ↘ Spec (.of k))]` and
`hC : ∀ y : C, Order.coheight y ≤ 1`, under which `finiteDimensional_cohomology_zero_sheaf k hC D`
guarantees that $H^0(C, \mathcal{O}_C(D))$ is finite-dimensional over `k`. -/
noncomputable def linearSystemRank (D : SchemeWeilDivisor C) : ℤ :=
  (Module.finrank k (Scheme.Modules.Cohomology (sheaf D) 0) : ℤ) - 1

/-- Definitional unfolding of `linearSystemRank k D` as `finrank k H^0(C, O_C(D)) - 1`. -/
lemma linearSystemRank_def (D : SchemeWeilDivisor C) :
    linearSystemRank k D = (Module.finrank k (Scheme.Modules.Cohomology (sheaf D) 0) : ℤ) - 1 :=
  rfl

/-- Adding `1` to `linearSystemRank k D` recovers `Module.finrank k (Cohomology (sheaf D) 0)`. -/
@[simp, grind =] lemma linearSystemRank_add_one (D : SchemeWeilDivisor C) :
    linearSystemRank k D + 1 = (Module.finrank k (Scheme.Modules.Cohomology (sheaf D) 0) : ℤ) :=
  sub_add_cancel _ 1

/-- Every Weil divisor satisfies $-1 \le r_C(D)$. -/
theorem neg_one_le_linearSystemRank (D : SchemeWeilDivisor C) : -1 ≤ linearSystemRank k D := by
  rw [linearSystemRank_def]
  have hnn : (0 : ℤ) ≤ Module.finrank k (Scheme.Modules.Cohomology (sheaf D) 0) :=
    Int.natCast_nonneg _
  omega

end Defs

section ProperCurve

variable (k : Type u) [Field k]

section LocallyNoetherianCurve

variable {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C] [IsLocallyNoetherian C]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
  [IsProper (C ↘ Spec (.of k))]

/-- On a proper integral curve `C` over `k` whose codimension-one local rings are discrete
valuation rings, $H^0(C, \mathcal{O}_C(D))$ is finite-dimensional over `k` (and
`IsLocallyNoetherian C` holds automatically via `LocallyOfFiniteType.isLocallyNoetherian`),
guarding `Module.finrank` in `linearSystemRank`. -/
theorem finiteDimensional_cohomology_zero_of_isProper (hC : ∀ y : C, coheight y ≤ 1)
    (D : SchemeWeilDivisor C) :
    FiniteDimensional k (Scheme.Modules.Cohomology (sheaf D) 0) :=
  finiteDimensional_cohomology_zero_sheaf k hC D

/-- Subtracting a codimension-one point `y` on a proper integral curve over `k` decreases
`linearSystemRank` by at most the residue degree $[\kappa(y) : k]$ and never increases it. -/
theorem linearSystemRank_sub_residueDegree_le_and_le (hC : ∀ y : C, coheight y ≤ 1)
    (D : SchemeWeilDivisor C) (y : CodimensionOnePoint C) :
    linearSystemRank k D - ((C ↘ Spec (.of k)).residueDegree y : ℤ) ≤
        linearSystemRank k (D - WeilDivisor.ofPoint y) ∧
      linearSystemRank k (D - WeilDivisor.ofPoint y) ≤ linearSystemRank k D := by
  have : CompactSpace C := (quasiCompact_iff_compactSpace (C ↘ Spec (.of k))).mp inferInstance
  have : IsNoetherian C := {}
  have hclosed : IsClosed ({(y : C)} : Set C) :=
    isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hC y.property
  have hy_ne : (C ↘ Spec (.of k)).residueDegree y ≠ 0 :=
    Scheme.Hom.residueDegree_ne_zero_of_isClosed _ hclosed
  let D' : SchemeWeilDivisor C := D - WeilDivisor.ofPoint y
  have hDD' : D' + WeilDivisor.ofPoint y = D := sub_add_cancel D _
  obtain ⟨g, hg⟩ := exists_orderAt_eq y (WeilDivisor.coeff D' y + 1)
  rw [orderAt_apply] at hg
  let S := residueShortComplex (Additive.toMul g) hg
  have hS : S.ShortExact := residueShortComplex_shortExact hclosed hg
  have hX₁ : S.X₁ = sheaf D' := residueShortComplex_X₁ hg
  have hX₂ : S.X₂ = sheaf (D' + WeilDivisor.ofPoint y) := residueShortComplex_X₂ hg
  have hX₃ : S.X₃ = Scheme.skyscraperResidueField (y : C) := residueShortComplex_X₃ hg
  have : FiniteDimensional k (Scheme.Modules.Cohomology S.X₁ 0) := by
    rw [hX₁]; exact finiteDimensional_cohomology_zero_sheaf k hC D'
  have : FiniteDimensional k (Scheme.Modules.Cohomology S.X₂ 0) := by
    rw [hX₂]; exact finiteDimensional_cohomology_zero_sheaf k hC (D' + WeilDivisor.ofPoint y)
  have : FiniteDimensional k (Scheme.Modules.Cohomology S.X₃ 0) := by
    rw [hX₃]; exact Scheme.finiteDimensional_cohomology_skyscraperResidueField k hy_ne 0
  have hinj : Function.Injective (Scheme.Modules.cohomologyMapBaseLinear k C S.f 0) := by
    have := hS.mono_f
    rw [Scheme.Modules.coe_cohomologyMapBaseLinear]
    exact Scheme.Modules.cohomologyMap_injective S.f
  have hex : Function.Exact (Scheme.Modules.cohomologyMapBaseLinear k C S.f 0)
      (Scheme.Modules.cohomologyMapBaseLinear k C S.g 0) := by
    rw [Scheme.Modules.coe_cohomologyMapBaseLinear, Scheme.Modules.coe_cohomologyMapBaseLinear]
    exact Scheme.Modules.exact_cohomologyMap_cohomologyMap hS 0
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (Scheme.Modules.cohomologyMapBaseLinear k C S.g 0)
  rw [LinearMap.exact_iff.mp hex, LinearMap.finrank_range_of_inj hinj] at hrn
  have hle₃ : Module.finrank k
      (LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear k C S.g 0)) ≤
      (C ↘ Spec (.of k)).residueDegree y := by
    refine (Submodule.finrank_le _).trans ?_
    rw [hX₃, (Scheme.Modules.cohomologyZeroBaseLinearEquiv k C _).finrank_eq,
      Scheme.finrank_cohomology_zero_skyscraperResidueField]
  have heq₁ : Module.finrank k (Scheme.Modules.Cohomology S.X₁ 0) =
      Module.finrank k (Scheme.Modules.Cohomology (sheaf (D - WeilDivisor.ofPoint y)) 0) := by
    rw [hX₁]
  have heq₂ : Module.finrank k (Scheme.Modules.Cohomology S.X₂ 0) =
      Module.finrank k (Scheme.Modules.Cohomology (sheaf D) 0) := by
    rw [hX₂, hDD']
  rw [linearSystemRank_def, linearSystemRank_def]; omega

/-- Subtracting a single codimension-one point on a proper integral curve over `k` never increases
`linearSystemRank`. -/
theorem linearSystemRank_sub_ofPoint_le (hC : ∀ y : C, coheight y ≤ 1)
    (D : SchemeWeilDivisor C) (y : CodimensionOnePoint C) :
    linearSystemRank k (D - WeilDivisor.ofPoint y) ≤ linearSystemRank k D :=
  (linearSystemRank_sub_residueDegree_le_and_le k hC D y).2

/-- For a $k$-rational codimension-one point `y` (`residueDegree y = 1`), subtracting `[y]`
decreases `linearSystemRank` by at most `1`: $r_C(D) - 1 \le r_C(D - [y])$. -/
theorem linearSystemRank_sub_le_sub_ofPoint_of_residueDegree_eq_one
    (hC : ∀ y : C, coheight y ≤ 1) (D : SchemeWeilDivisor C) {y : CodimensionOnePoint C}
    (hy : (C ↘ Spec (.of k)).residueDegree y = 1) :
    linearSystemRank k D - 1 ≤ linearSystemRank k (D - WeilDivisor.ofPoint y) := by
  have h := (linearSystemRank_sub_residueDegree_le_and_le k hC D y).1
  rwa [hy, Nat.cast_one] at h

private lemma linearSystemRank_sub_nsmul_ofPoint_ge (hC : ∀ y : C, coheight y ≤ 1)
    (D : SchemeWeilDivisor C) {y : CodimensionOnePoint C}
    (hy : (C ↘ Spec (.of k)).residueDegree y = 1) (m : ℕ) :
    linearSystemRank k D - (m : ℤ) ≤ linearSystemRank k (D - (m : ℤ) • WeilDivisor.ofPoint y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := linearSystemRank_sub_le_sub_ofPoint_of_residueDegree_eq_one k hC
      (D - (m : ℤ) • WeilDivisor.ofPoint y) hy
    have hrew : D - ((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint y =
        D - (m : ℤ) • WeilDivisor.ofPoint y - WeilDivisor.ofPoint y := by
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, sub_sub]
    rw [hrew]; push_cast; linarith

/-- Subtracting a finite nonnegative combination $\sum_{i \in I} n_i [y_i]$ of $k$-rational
codimension-one points decreases `linearSystemRank` by at most $\sum_{i \in I} n_i$. -/
theorem linearSystemRank_sub_sum_ge (hC : ∀ y : C, coheight y ≤ 1) (D : SchemeWeilDivisor C)
    {α : Type*} (I : Finset α) (y : α → CodimensionOnePoint C)
    (hy : ∀ i ∈ I, (C ↘ Spec (.of k)).residueDegree (y i) = 1) (n : α → ℕ) :
    linearSystemRank k D - (∑ i ∈ I, n i : ℕ) ≤
      linearSystemRank k (D - ∑ i ∈ I, (n i : ℤ) • WeilDivisor.ofPoint (y i)) := by
  classical
  induction I using Finset.induction_on generalizing D with
  | empty => simp
  | @insert a J ha ih =>
    have hJ : ∀ i ∈ J, (C ↘ Spec (.of k)).residueDegree (y i) = 1 :=
      fun i hi ↦ hy i (mem_insert_of_mem hi)
    have hstep₁ := linearSystemRank_sub_nsmul_ofPoint_ge k hC D (hy a (mem_insert_self a J)) (n a)
    have hstep₂ := ih (D - (n a : ℤ) • WeilDivisor.ofPoint (y a)) hJ
    rw [sum_insert ha, Nat.cast_add, sub_add_eq_sub_sub, sum_insert ha, sub_add_eq_sub_sub]
    linarith

/-- If $s \le r_C(D)$, then subtracting any finite nonnegative combination
$\sum_{i \in I} n_i [y_i]$ of $k$-rational points with $\sum_{i \in I} n_i = s$ leaves
nonnegative `linearSystemRank`. -/
theorem linearSystemRank_sub_sum_nonneg_of_le (hC : ∀ y : C, coheight y ≤ 1)
    {D : SchemeWeilDivisor C} {s : ℤ} (hs : s ≤ linearSystemRank k D)
    {α : Type*} (I : Finset α) (y : α → CodimensionOnePoint C)
    (hy : ∀ i ∈ I, (C ↘ Spec (.of k)).residueDegree (y i) = 1) (n : α → ℕ)
    (hsum : ((∑ i ∈ I, n i : ℕ) : ℤ) = s) :
    0 ≤ linearSystemRank k (D - ∑ i ∈ I, (n i : ℤ) • WeilDivisor.ofPoint (y i)) := by
  have hbound := linearSystemRank_sub_sum_ge k hC D I y hy n
  rw [hsum] at hbound; linarith

/-- Support-form rational-combination subtraction: if `E : SchemeWeilDivisor C` is effective,
supported on $k$-rational codimension-one points, and satisfies `WeilDivisor.degree E = s` with
`s ≤ linearSystemRank k D`, then `0 ≤ linearSystemRank k (D - E)`. -/
theorem linearSystemRank_sub_nonneg_of_degree_le (hC : ∀ y : C, coheight y ≤ 1)
    {D E : SchemeWeilDivisor C} (hE : 0 ≤ E)
    (hrat : ∀ y ∈ E.support, (C ↘ Spec (.of k)).residueDegree y = 1)
    {s : ℤ} (hdeg : WeilDivisor.degree E = s) (hs : s ≤ linearSystemRank k D) :
    0 ≤ linearSystemRank k (D - E) := by
  let n : CodimensionOnePoint C → ℕ := fun y ↦ (WeilDivisor.coeff E y).toNat
  have hn_cast (y : CodimensionOnePoint C) : (n y : ℤ) = WeilDivisor.coeff E y :=
    Int.toNat_of_nonneg (WeilDivisor.coeff_nonneg hE y)
  have hE_eq : E = ∑ y ∈ E.support, (n y : ℤ) • WeilDivisor.ofPoint y := by
    conv_lhs => rw [← Finsupp.sum_single E]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [WeilDivisor.single_eq_zsmul_ofPoint, hn_cast]; rfl
  have hsum : ((∑ y ∈ E.support, n y : ℕ) : ℤ) = s := by
    rw [Nat.cast_sum, sum_congr rfl fun y _ ↦ hn_cast y]; exact hdeg
  rw [hE_eq]
  exact linearSystemRank_sub_sum_nonneg_of_le k hC hs E.support id hrat n hsum

end LocallyNoetherianCurve

section NoetherianScheme

variable {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C] [IsNoetherian C]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]

/-- Linearly equivalent Weil divisors on a Noetherian integral scheme over `k` whose
codimension-one local rings are discrete valuation rings have equal algebraic linear-system
rank. -/
theorem linearSystemRank_eq_of_linearlyEquivalent {D₁ D₂ : SchemeWeilDivisor C}
    (h : (WeilDivisor.OrderSystem.ofScheme C).LinearlyEquivalent D₁ D₂) :
    linearSystemRank k D₁ = linearSystemRank k D₂ := by
  obtain ⟨e⟩ := nonempty_iso_sheaf_of_linearlyEquivalent h
  rw [linearSystemRank_def, linearSystemRank_def,
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso k e 0).finrank_eq]

end NoetherianScheme

section NoetherianCurve

variable {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C] [IsNoetherian C]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
  [IsProper (C ↘ Spec (.of k))]

/-- On a proper integral curve `C` over `k`, $0 \le r_C(D)$ holds if and only if the complete
linear system $|D|$ is nonempty. -/
theorem linearSystemRank_nonneg_iff_nonempty_completeLinearSystem
    (hC : ∀ y : C, coheight y ≤ 1) (D : SchemeWeilDivisor C) :
    0 ≤ linearSystemRank k D ↔
      ((WeilDivisor.OrderSystem.ofScheme C).completeLinearSystem D).Nonempty := by
  have : FiniteDimensional k (Scheme.Modules.Cohomology (sheaf D) 0) :=
    finiteDimensional_cohomology_zero_sheaf k hC D
  rw [nonempty_completeLinearSystem_iff_nontrivial_globalSections_sheaf,
    ← (Scheme.Modules.cohomologyZeroBaseLinearEquiv k C (sheaf D)).toEquiv.nontrivial_congr,
    ← Module.finrank_pos_iff (R := k), linearSystemRank_def]
  omega

/-- If $s \le r_C(D)$, then for every finite nonnegative combination
$E = \sum_{i \in I} n_i [y_i]$ of $k$-rational points with $\sum_{i \in I} n_i = s$, the complete
linear system $|D - E|$ is nonempty. -/
theorem nonempty_completeLinearSystem_sub_sum_of_le (hC : ∀ y : C, coheight y ≤ 1)
    {D : SchemeWeilDivisor C} {s : ℤ} (hs : s ≤ linearSystemRank k D)
    {α : Type*} (I : Finset α) (y : α → CodimensionOnePoint C)
    (hy : ∀ i ∈ I, (C ↘ Spec (.of k)).residueDegree (y i) = 1) (n : α → ℕ)
    (hsum : ((∑ i ∈ I, n i : ℕ) : ℤ) = s) :
    ((WeilDivisor.OrderSystem.ofScheme C).completeLinearSystem
      (D - ∑ i ∈ I, (n i : ℤ) • WeilDivisor.ofPoint (y i))).Nonempty :=
  (linearSystemRank_nonneg_iff_nonempty_completeLinearSystem k hC _).mp
    (linearSystemRank_sub_sum_nonneg_of_le k hC hs I y hy n hsum)

/-- Support-form rational-combination nonemptiness: if `E : SchemeWeilDivisor C` is effective,
supported on $k$-rational codimension-one points, and satisfies `WeilDivisor.degree E = s` with
`s ≤ linearSystemRank k D`, then `|D - E|` is nonempty. -/
theorem nonempty_completeLinearSystem_sub_of_degree_le (hC : ∀ y : C, coheight y ≤ 1)
    {D E : SchemeWeilDivisor C} (hE : 0 ≤ E)
    (hrat : ∀ y ∈ E.support, (C ↘ Spec (.of k)).residueDegree y = 1)
    {s : ℤ} (hdeg : WeilDivisor.degree E = s) (hs : s ≤ linearSystemRank k D) :
    ((WeilDivisor.OrderSystem.ofScheme C).completeLinearSystem (D - E)).Nonempty :=
  (linearSystemRank_nonneg_iff_nonempty_completeLinearSystem k hC (D - E)).mp
    (linearSystemRank_sub_nonneg_of_degree_le k hC hE hrat hdeg hs)

end NoetherianCurve

/-- Active geometric witness on the projective line $\mathbb{P}^1_k$: the zero Weil divisor has
algebraic linear-system rank $r_{\mathbb{P}^1_k}(0) = 0$. -/
@[simp, grind =] theorem linearSystemRank_zero_projectiveLine :
    linearSystemRank k (0 : SchemeWeilDivisor (projectiveLine k)) = 0 := by
  have hC : ∀ y : projectiveLine k, coheight y ≤ 1 :=
    Scheme.IsCurveOver.coheight_le_one (k := k)
  have e₁ := Scheme.Modules.cohomologyBaseLinearEquivOfIso k (sheafZeroIsoTrivial hC) 0
  have e₂ := projectiveLine.cohomologyZeroTrivialLinearEquiv k
  have hfin : Module.finrank k
      (Scheme.Modules.Cohomology (sheaf (0 : SchemeWeilDivisor (projectiveLine k))) 0) = 1 := by
    simpa using (e₁.trans e₂).finrank_eq
  rw [linearSystemRank_def, hfin]; norm_num

end ProperCurve

end TauCeti.AlgebraicGeometry.SchemeWeilDivisor

/-! ### Laplacian-compatible intersection matrices and numerical-type Picard duality -/

namespace TauCeti.DualGraph

universe u u' v

section LaplacianCompatibility

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- An integer matrix `A : Matrix G.Vertex G.Vertex ℤ` is Laplacian-compatible with `G` if `A` is
symmetric, every row sum of `A` vanishes, and every off-diagonal entry `A u v` (`u ≠ v`) equals
the half-edge link multiplicity `(G.halfEdgeLink u v : ℤ)`. -/
def IsLaplacianCompatible (A : Matrix G.Vertex G.Vertex ℤ) : Prop :=
  A.IsSymm ∧ (∀ v : G.Vertex, ∑ w : G.Vertex, A v w = 0) ∧
    (∀ u v : G.Vertex, u ≠ v → A u v = (G.halfEdgeLink u v : ℤ))

/-- Definitional unfolding of `DualGraph.IsLaplacianCompatible`. -/
lemma isLaplacianCompatible_def (A : Matrix G.Vertex G.Vertex ℤ) :
    G.IsLaplacianCompatible A =
      (A.IsSymm ∧ (∀ v : G.Vertex, ∑ w : G.Vertex, A v w = 0) ∧
        (∀ u v : G.Vertex, u ≠ v → A u v = (G.halfEdgeLink u v : ℤ))) := rfl

/-- Characterization of `G.IsLaplacianCompatible A` by symmetry, zero row sums, and off-diagonal
half-edge link multiplicities. -/
@[grind =] lemma isLaplacianCompatible_iff (A : Matrix G.Vertex G.Vertex ℤ) :
    G.IsLaplacianCompatible A ↔
      A.IsSymm ∧ (∀ v : G.Vertex, ∑ w : G.Vertex, A v w = 0) ∧
        (∀ u v : G.Vertex, u ≠ v → A u v = (G.halfEdgeLink u v : ℤ)) := Iff.rfl

/-- Canonical Laplacian-compatible intersection matrix of a dual graph `G`, with off-diagonal
entries `(G.halfEdgeLink u v : ℤ)` and diagonal entries
`-((G.valence u : ℤ) - (G.halfEdgeLink u u : ℤ))`. -/
def laplacianIntersectionMatrix : Matrix G.Vertex G.Vertex ℤ :=
  Matrix.of fun u v ↦
    if u = v then -((G.valence u : ℤ) - (G.halfEdgeLink u u : ℤ))
    else (G.halfEdgeLink u v : ℤ)

/-- Definitional unfolding of `DualGraph.laplacianIntersectionMatrix`. -/
lemma laplacianIntersectionMatrix_def :
    G.laplacianIntersectionMatrix = Matrix.of fun u v ↦
      if u = v then -((G.valence u : ℤ) - (G.halfEdgeLink u u : ℤ))
      else (G.halfEdgeLink u v : ℤ) := rfl

/-- Entry formula for `G.laplacianIntersectionMatrix u v`. -/
@[simp, grind =] lemma laplacianIntersectionMatrix_apply (u v : G.Vertex) :
    G.laplacianIntersectionMatrix u v =
      if u = v then -((G.valence u : ℤ) - (G.halfEdgeLink u u : ℤ))
      else (G.halfEdgeLink u v : ℤ) := rfl

/-- Diagonal entry formula for `G.laplacianIntersectionMatrix v v`. -/
lemma laplacianIntersectionMatrix_apply_self (v : G.Vertex) :
    G.laplacianIntersectionMatrix v v = -((G.valence v : ℤ) - (G.halfEdgeLink v v : ℤ)) := by
  simp

/-- Off-diagonal entry formula for `G.laplacianIntersectionMatrix u v` when `u ≠ v`. -/
lemma laplacianIntersectionMatrix_apply_of_ne {u v : G.Vertex} (huv : u ≠ v) :
    G.laplacianIntersectionMatrix u v = (G.halfEdgeLink u v : ℤ) := by
  simp [huv]

private lemma halfEdgeLink_self_add_sum_erase (v : G.Vertex) :
    (G.halfEdgeLink v v : ℤ) + ∑ w ∈ univ.erase v, (G.halfEdgeLink v w : ℤ) =
      (G.valence v : ℤ) := by
  rw [add_sum_erase univ (fun w ↦ (G.halfEdgeLink v w : ℤ)) (mem_univ v)]
  exact_mod_cast G.sum_halfEdgeLink_eq_valence v

/-- `G.laplacianIntersectionMatrix` is Laplacian-compatible with `G`. -/
theorem isLaplacianCompatible_laplacianIntersectionMatrix :
    G.IsLaplacianCompatible G.laplacianIntersectionMatrix := by
  refine ⟨Matrix.IsSymm.ext fun u v ↦ ?_, fun v ↦ ?_, fun u v huv ↦ by simp [huv]⟩
  · by_cases huv : u = v
    · subst huv; rfl
    · rw [G.laplacianIntersectionMatrix_apply_of_ne huv,
        G.laplacianIntersectionMatrix_apply_of_ne (Ne.symm huv), G.halfEdgeLink_comm]
  · rw [← add_sum_erase univ _ (mem_univ v), G.laplacianIntersectionMatrix_apply_self,
      sum_congr rfl fun w hw ↦
        G.laplacianIntersectionMatrix_apply_of_ne (ne_of_mem_erase hw).symm]
    have hval := G.halfEdgeLink_self_add_sum_erase v
    linarith

variable {G} in
/-- Diagonal self-intersection formula for any matrix Laplacian-compatible with `G`:
$A_{v, v} = -(\mathrm{val}_G(v) - \ell_G(v, v))$. -/
theorem IsLaplacianCompatible.diag_eq {A : Matrix G.Vertex G.Vertex ℤ}
    (hA : G.IsLaplacianCompatible A) (v : G.Vertex) :
    A v v = -((G.valence v : ℤ) - (G.halfEdgeLink v v : ℤ)) := by
  have hrow := hA.2.1 v
  rw [← add_sum_erase univ _ (mem_univ v),
    sum_congr rfl fun w hw ↦ hA.2.2 v w (ne_of_mem_erase hw).symm] at hrow
  have hval := G.halfEdgeLink_self_add_sum_erase v
  linarith

variable {G} in
/-- Diagonal cut-valence formula for any matrix Laplacian-compatible with `G`:
$A_{v, v} = -\partial_G(\{v\})$. -/
theorem IsLaplacianCompatible.diag_eq_neg_cutValence {A : Matrix G.Vertex G.Vertex ℤ}
    (hA : G.IsLaplacianCompatible A) (v : G.Vertex) :
    A v v = -(G.cutValence {v} : ℤ) := by
  have hle : G.halfEdgeLink v v ≤ G.valence v := by
    rw [← G.sum_halfEdgeLink_eq_valence v]
    exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ v)
  rw [hA.diag_eq v, G.cutValence_singleton v, Nat.cast_sub hle]

/-- Uniqueness of Laplacian-compatible matrices: `A` is Laplacian-compatible with `G` if and only
if `A = G.laplacianIntersectionMatrix`. -/
theorem isLaplacianCompatible_iff_eq_laplacianIntersectionMatrix
    (A : Matrix G.Vertex G.Vertex ℤ) :
    G.IsLaplacianCompatible A ↔ A = G.laplacianIntersectionMatrix := by
  refine ⟨fun hA ↦ Matrix.ext fun u v ↦ ?_,
    fun h ↦ h ▸ G.isLaplacianCompatible_laplacianIntersectionMatrix⟩
  by_cases huv : u = v
  · subst huv; rw [hA.diag_eq u, G.laplacianIntersectionMatrix_apply_self]
  · rw [hA.2.2 u v huv, G.laplacianIntersectionMatrix_apply_of_ne huv]

variable {G} in
/-- Pointwise negative-Laplacian identity: for `A` Laplacian-compatible with `G` and any integer
potential `f : G.Vertex → ℤ`, $(A f)(v) = -\mathrm{div}_G(f)(v)$. -/
theorem IsLaplacianCompatible.mulVec_apply_eq_neg_prinDiv {A : Matrix G.Vertex G.Vertex ℤ}
    (hA : G.IsLaplacianCompatible A) (f : G.Vertex → ℤ) (v : G.Vertex) :
    (A *ᵥ f) v = -G.prinDiv f v := by
  have herase : (∑ w ∈ univ.erase v, (G.halfEdgeLink v w : ℤ)) =
      (G.valence v : ℤ) - (G.halfEdgeLink v v : ℤ) := by
    have hval := G.halfEdgeLink_self_add_sum_erase v; linarith
  rw [Matrix.mulVec, dotProduct, ← add_sum_erase univ _ (mem_univ v), G.prinDiv_apply,
    ← add_sum_erase univ _ (mem_univ v), sub_self, mul_zero, zero_add]
  have hoff : ∑ w ∈ univ.erase v, A v w * f w =
      ∑ w ∈ univ.erase v, (G.halfEdgeLink v w : ℤ) * f w :=
    sum_congr rfl fun w hw ↦ by rw [hA.2.2 v w (ne_of_mem_erase hw).symm]
  have hprin : ∑ w ∈ univ.erase v, (G.halfEdgeLink v w : ℤ) * (f v - f w) =
      (∑ w ∈ univ.erase v, (G.halfEdgeLink v w : ℤ)) * f v -
        ∑ w ∈ univ.erase v, (G.halfEdgeLink v w : ℤ) * f w := by
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hoff, hprin, herase, hA.diag_eq v]; ring

variable {G} in
/-- Matrix-vector negative-Laplacian identity: `A *ᵥ f = -G.prinDiv f`. -/
theorem IsLaplacianCompatible.mulVec_eq_neg_prinDiv {A : Matrix G.Vertex G.Vertex ℤ}
    (hA : G.IsLaplacianCompatible A) (f : G.Vertex → ℤ) :
    A *ᵥ f = -G.prinDiv f :=
  funext (hA.mulVec_apply_eq_neg_prinDiv f)

variable {G} in
/-- Vector-matrix negative-Laplacian identity: `f ᵥ* A = -G.prinDiv f`. -/
theorem IsLaplacianCompatible.vecMul_eq_neg_prinDiv {A : Matrix G.Vertex G.Vertex ℤ}
    (hA : G.IsLaplacianCompatible A) (f : G.Vertex → ℤ) :
    f ᵥ* A = -G.prinDiv f := by
  rw [← Matrix.mulVec_transpose, hA.1.eq, hA.mulVec_eq_neg_prinDiv]

end LaplacianCompatibility

section NumericalTypeComparison

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- Canonical reduced split semistable `TauCeti.NumericalType` attached to a dual graph `G`, with
component set `G.Vertex`, unit multiplicities, unit weights, intersection matrix
`G.laplacianIntersectionMatrix`, and component genera `G.genus`. -/
def toNumericalType : NumericalType.{u} where
  Component := G.Vertex
  multiplicity _ := 1
  weight _ := 1
  intersection := G.laplacianIntersectionMatrix
  intersection_isSymm := G.isLaplacianCompatible_laplacianIntersectionMatrix.1
  offDiagonal_nonneg u v huv := by simp [huv]
  connected u v := by
    induction G.reflTransGen_adj u v with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      by_cases hbc_eq : b = c
      · exact hbc_eq ▸ ih
      · refine ih.tail ⟨hbc_eq, ?_⟩
        rw [G.laplacianIntersectionMatrix_apply_of_ne hbc_eq, Nat.cast_pos]
        exact G.halfEdgeLink_pos_iff_adj.mpr hbc
  fiber_relation v := by
    simpa using G.isLaplacianCompatible_laplacianIntersectionMatrix.2.1 v
  weight_dvd _ _ := one_dvd _
  genus := G.genus

/-- The component index type of `G.toNumericalType` is `G.Vertex`. -/
@[simp, grind =] lemma toNumericalType_component : G.toNumericalType.Component = G.Vertex := rfl

/-- Every component of `G.toNumericalType` has multiplicity `1`. -/
@[simp, grind =]
lemma toNumericalType_multiplicity (v : G.Vertex) : G.toNumericalType.multiplicity v = 1 := rfl

/-- Every component of `G.toNumericalType` has weight `1`. -/
@[simp, grind =] lemma toNumericalType_weight (v : G.Vertex) : G.toNumericalType.weight v = 1 := rfl

/-- The intersection matrix of `G.toNumericalType` is `G.laplacianIntersectionMatrix`. -/
@[simp, grind =] lemma toNumericalType_intersection :
    G.toNumericalType.intersection = G.laplacianIntersectionMatrix := rfl

/-- The component genus function of `G.toNumericalType` is `G.genus`. -/
@[simp, grind =]
lemma toNumericalType_genus (v : G.Vertex) : G.toNumericalType.genus v = G.genus v := rfl

/-- When every component of a `TauCeti.NumericalType` has weight `1`, its weighted intersection
matrix coincides with its raw intersection matrix. -/
theorem weightedIntersection_eq_intersection_of_weight_eq_one (T : NumericalType.{u'})
    (hw : ∀ i : T.Component, T.weight i = 1) :
    T.weightedIntersection = T.intersection := by
  ext i j; simp [hw j]

/-- Across any bijection `e : G.Vertex ≃ T.Component`, if `T` has unit weights and
`T.intersection.submatrix e e` is Laplacian-compatible with `G`, reindexing carries
`G.prinSubmodule` onto `T.principalDivisors`. -/
theorem map_prinSubmodule_eq_principalDivisors (T : NumericalType.{u'})
    (e : G.Vertex ≃ T.Component) (hw : ∀ c : T.Component, T.weight c = 1)
    (hA : G.IsLaplacianCompatible (T.intersection.submatrix e e)) :
    G.prinSubmodule.map (LinearEquiv.funCongrLeft ℤ ℤ e.symm).toLinearMap =
      T.principalDivisors := by
  have hwA := weightedIntersection_eq_intersection_of_weight_eq_one T hw
  ext d
  simp only [Submodule.mem_map, G.mem_prinSubmodule_iff, T.mem_principalDivisors_iff, hwA,
    LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply]
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    refine ⟨-(f ∘ e.symm), funext fun c ↦ ?_⟩
    have hv := congr_fun (hA.vecMul_eq_neg_prinDiv f) (e.symm c)
    rw [Pi.neg_apply] at hv
    have hmul : (-(f ∘ e.symm) ᵥ* T.intersection) c =
        -((f ᵥ* T.intersection.submatrix e e) (e.symm c)) := by
      simp only [Matrix.vecMul, dotProduct, Pi.neg_apply, neg_mul, sum_neg_distrib, neg_inj,
        Function.comp_apply, Matrix.submatrix_apply]
      exact (Fintype.sum_equiv e _ _ fun v ↦ by simp).symm
    change (-(f ∘ e.symm) ᵥ* T.intersection) c = G.prinDiv f (e.symm c)
    rw [hmul, hv, neg_neg]
  · rintro ⟨g, rfl⟩
    refine ⟨G.prinDiv (-(g ∘ e)), ⟨-(g ∘ e), rfl⟩, funext fun c ↦ ?_⟩
    have hv := congr_fun (hA.vecMul_eq_neg_prinDiv (g ∘ e)) (e.symm c)
    rw [Pi.neg_apply] at hv
    change G.prinDiv (-(g ∘ e)) (e.symm c) = (g ᵥ* T.intersection) c
    rw [map_neg, Pi.neg_apply, ← hv]
    simp only [Matrix.vecMul, dotProduct, Function.comp_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e _ _ fun v ↦ by simp

/-- On any `T` with `G.Vertex = T.Component`, unit weights, and Laplacian-compatible intersection
matrix, transporting along `heq` identifies `T.principalDivisors` with `G.prinSubmodule`. -/
theorem principalDivisors_eq_prinSubmodule (T : NumericalType.{u})
    (heq : G.Vertex = T.Component) (hw : ∀ i : T.Component, T.weight i = 1)
    (hA : G.IsLaplacianCompatible (T.intersection.submatrix (Equiv.cast heq) (Equiv.cast heq))) :
    T.principalDivisors.map (LinearEquiv.funCongrLeft ℤ ℤ (Equiv.cast heq)).toLinearMap =
      G.prinSubmodule := by
  rw [← G.map_prinSubmodule_eq_principalDivisors T (Equiv.cast heq) hw hA]
  let e : G.Vertex ≃ T.Component := Equiv.cast heq
  change (G.prinSubmodule.map (LinearEquiv.funCongrLeft ℤ ℤ e.symm).toLinearMap).map
      (LinearEquiv.funCongrLeft ℤ ℤ e).toLinearMap = G.prinSubmodule
  ext d
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply]
  refine ⟨?_, fun hd ↦ ⟨d ∘ e.symm, ⟨d, hd, rfl⟩, funext fun v ↦ congrArg d (e.symm_apply_apply v)⟩⟩
  rintro ⟨_, ⟨d', hd', rfl⟩, rfl⟩
  have hcomp : LinearMap.funLeft ℤ ℤ e (LinearMap.funLeft ℤ ℤ e.symm d') = d' :=
    funext fun v ↦ congrArg d' (e.symm_apply_apply v)
  rwa [hcomp]

/-- Direct equality `G.toNumericalType.principalDivisors = G.prinSubmodule`. -/
@[simp, grind =] theorem principalDivisors_toNumericalType :
    G.toNumericalType.principalDivisors = G.prinSubmodule := by
  rw [← G.map_prinSubmodule_eq_principalDivisors G.toNumericalType (Equiv.refl G.Vertex)
    (fun _ ↦ rfl) G.isLaplacianCompatible_laplacianIntersectionMatrix]
  ext d
  simp

/-- Canonical $\mathbb{Z}$-linear Picard isomorphism $\mathrm{Pic}(T) \simeq_{\mathbb{Z}}
\mathrm{Pic}(G)$ induced by a bijection `e : G.Vertex ≃ T.Component` whenever `T` has unit weights
and `T.intersection.submatrix e e` is Laplacian-compatible with `G`. -/
noncomputable def numericalTypePicEquiv (T : NumericalType.{u'}) (e : G.Vertex ≃ T.Component)
    (hw : ∀ c : T.Component, T.weight c = 1)
    (hA : G.IsLaplacianCompatible (T.intersection.submatrix e e)) :
    T.Pic ≃ₗ[ℤ] G.Pic :=
  (Submodule.Quotient.equiv G.prinSubmodule T.principalDivisors
    (LinearEquiv.funCongrLeft ℤ ℤ e.symm)
    (G.map_prinSubmodule_eq_principalDivisors T e hw hA)).symm

/-- Action of `G.numericalTypePicEquiv T e hw hA` on a divisor class `Submodule.Quotient.mk d`. -/
@[simp, grind =]
lemma numericalTypePicEquiv_mk (T : NumericalType.{u'}) (e : G.Vertex ≃ T.Component)
    (hw : ∀ c : T.Component, T.weight c = 1)
    (hA : G.IsLaplacianCompatible (T.intersection.submatrix e e)) (d : T.Component → ℤ) :
    G.numericalTypePicEquiv T e hw hA (Submodule.Quotient.mk d) =
      Submodule.Quotient.mk (d ∘ e) := rfl

/-- Action of `(G.numericalTypePicEquiv T e hw hA).symm` on `Submodule.Quotient.mk D`. -/
@[simp, grind =]
lemma numericalTypePicEquiv_symm_mk (T : NumericalType.{u'}) (e : G.Vertex ≃ T.Component)
    (hw : ∀ c : T.Component, T.weight c = 1)
    (hA : G.IsLaplacianCompatible (T.intersection.submatrix e e)) (D : G.Vertex → ℤ) :
    (G.numericalTypePicEquiv T e hw hA).symm (Submodule.Quotient.mk D) =
      Submodule.Quotient.mk (D ∘ e.symm) := rfl

/-- When `T` also has unit multiplicities (`∀ c, T.multiplicity c = 1`), `numericalTypePicEquiv`
intertwines `T.degree` with `G.picDeg`. -/
@[simp, grind =]
theorem picDeg_numericalTypePicEquiv (T : NumericalType.{u'}) (e : G.Vertex ≃ T.Component)
    (hm : ∀ c : T.Component, T.multiplicity c = 1) (hw : ∀ c : T.Component, T.weight c = 1)
    (hA : G.IsLaplacianCompatible (T.intersection.submatrix e e)) (x : T.Pic) :
    G.picDeg (G.numericalTypePicEquiv T e hw hA x) = T.degree x :=
  Submodule.Quotient.induction_on _ x fun d ↦ by
    rw [numericalTypePicEquiv_mk, G.picDeg_mk, T.degree_mk, T.totalDegree_apply, divDeg_def]
    exact Fintype.sum_equiv e _ _ fun v ↦ by simp [hm (e v), hw (e v)]

/-- Under unit multiplicities and weights, `(G.numericalTypePicEquiv T e hw hA).symm` intertwines
`G.picDeg` with `T.degree`. -/
@[simp, grind =]
lemma degree_numericalTypePicEquiv_symm (T : NumericalType.{u'}) (e : G.Vertex ≃ T.Component)
    (hm : ∀ c : T.Component, T.multiplicity c = 1) (hw : ∀ c : T.Component, T.weight c = 1)
    (hA : G.IsLaplacianCompatible (T.intersection.submatrix e e)) (y : G.Pic) :
    T.degree ((G.numericalTypePicEquiv T e hw hA).symm y) = G.picDeg y := by
  simpa using (G.picDeg_numericalTypePicEquiv T e hm hw hA
    ((G.numericalTypePicEquiv T e hw hA).symm y)).symm

/-- Canonical $\mathbb{Z}$-linear isomorphism of degree-zero Jacobians
$\ker(\deg_T) \simeq_{\mathbb{Z}} \mathrm{Pic}^0(G)$ for a numerical type `T` with unit
multiplicities, unit weights, and Laplacian-compatible intersection matrix. -/
noncomputable def numericalTypePicZeroEquiv (T : NumericalType.{u'}) (e : G.Vertex ≃ T.Component)
    (hm : ∀ c : T.Component, T.multiplicity c = 1) (hw : ∀ c : T.Component, T.weight c = 1)
    (hA : G.IsLaplacianCompatible (T.intersection.submatrix e e)) :
    LinearMap.ker T.degree ≃ₗ[ℤ] G.picZeroSubmodule where
  toFun x := ⟨G.numericalTypePicEquiv T e hw hA x.1,
    G.mem_picZeroSubmodule_iff.mpr
      ((G.picDeg_numericalTypePicEquiv T e hm hw hA x.1).trans (LinearMap.mem_ker.mp x.2))⟩
  map_add' x y := Subtype.ext (map_add (G.numericalTypePicEquiv T e hw hA) x.1 y.1)
  map_smul' n x := Subtype.ext (map_smul (G.numericalTypePicEquiv T e hw hA) n x.1)
  invFun y := ⟨(G.numericalTypePicEquiv T e hw hA).symm y.1,
    LinearMap.mem_ker.mpr
      ((G.degree_numericalTypePicEquiv_symm T e hm hw hA y.1).trans
        (G.picDeg_coe_picZeroSubmodule y))⟩
  left_inv x := Subtype.ext ((G.numericalTypePicEquiv T e hw hA).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((G.numericalTypePicEquiv T e hw hA).apply_symm_apply y.1)

/-- Underlying `G.Pic` element of `G.numericalTypePicZeroEquiv T e hm hw hA x`. -/
@[simp, grind =]
lemma coe_numericalTypePicZeroEquiv (T : NumericalType.{u'}) (e : G.Vertex ≃ T.Component)
    (hm : ∀ c : T.Component, T.multiplicity c = 1) (hw : ∀ c : T.Component, T.weight c = 1)
    (hA : G.IsLaplacianCompatible (T.intersection.submatrix e e)) (x : LinearMap.ker T.degree) :
    ((G.numericalTypePicZeroEquiv T e hm hw hA x : G.picZeroSubmodule) : G.Pic) =
      G.numericalTypePicEquiv T e hw hA x.1 := rfl

/-- Underlying `T.Pic` element of `(G.numericalTypePicZeroEquiv T e hm hw hA).symm y`. -/
@[simp, grind =]
lemma coe_numericalTypePicZeroEquiv_symm (T : NumericalType.{u'}) (e : G.Vertex ≃ T.Component)
    (hm : ∀ c : T.Component, T.multiplicity c = 1) (hw : ∀ c : T.Component, T.weight c = 1)
    (hA : G.IsLaplacianCompatible (T.intersection.submatrix e e)) (y : G.picZeroSubmodule) :
    (((G.numericalTypePicZeroEquiv T e hm hw hA).symm y : LinearMap.ker T.degree) : T.Pic) =
      (G.numericalTypePicEquiv T e hw hA).symm y.1 := rfl

/-- Specialization of `numericalTypePicEquiv` when `G.Vertex = T.Component`. -/
noncomputable def numericalTypePicEquivOfEq (T : NumericalType.{u}) (heq : G.Vertex = T.Component)
    (hw : ∀ c : T.Component, T.weight c = 1)
    (hA : G.IsLaplacianCompatible (T.intersection.submatrix (Equiv.cast heq) (Equiv.cast heq))) :
    T.Pic ≃ₗ[ℤ] G.Pic :=
  G.numericalTypePicEquiv T (Equiv.cast heq) hw hA

/-- Action of `G.numericalTypePicEquivOfEq T heq hw hA` on `Submodule.Quotient.mk d`. -/
@[simp, grind =]
lemma numericalTypePicEquivOfEq_mk (T : NumericalType.{u}) (heq : G.Vertex = T.Component)
    (hw : ∀ c : T.Component, T.weight c = 1)
    (hA : G.IsLaplacianCompatible (T.intersection.submatrix (Equiv.cast heq) (Equiv.cast heq)))
    (d : T.Component → ℤ) :
    G.numericalTypePicEquivOfEq T heq hw hA (Submodule.Quotient.mk d) =
      Submodule.Quotient.mk (d ∘ Equiv.cast heq) := rfl

/-- Specialization of `numericalTypePicZeroEquiv` when `G.Vertex = T.Component`. -/
noncomputable def numericalTypePicZeroEquivOfEq (T : NumericalType.{u})
    (heq : G.Vertex = T.Component) (hm : ∀ c : T.Component, T.multiplicity c = 1)
    (hw : ∀ c : T.Component, T.weight c = 1)
    (hA : G.IsLaplacianCompatible (T.intersection.submatrix (Equiv.cast heq) (Equiv.cast heq))) :
    LinearMap.ker T.degree ≃ₗ[ℤ] G.picZeroSubmodule :=
  G.numericalTypePicZeroEquiv T (Equiv.cast heq) hm hw hA

/-- Underlying `G.Pic` element of `G.numericalTypePicZeroEquivOfEq T heq hm hw hA x`. -/
@[simp, grind =]
lemma coe_numericalTypePicZeroEquivOfEq (T : NumericalType.{u}) (heq : G.Vertex = T.Component)
    (hm : ∀ c : T.Component, T.multiplicity c = 1) (hw : ∀ c : T.Component, T.weight c = 1)
    (hA : G.IsLaplacianCompatible (T.intersection.submatrix (Equiv.cast heq) (Equiv.cast heq)))
    (x : LinearMap.ker T.degree) :
    ((G.numericalTypePicZeroEquivOfEq T heq hm hw hA x : G.picZeroSubmodule) : G.Pic) =
      G.numericalTypePicEquivOfEq T heq hw hA x.1 := rfl

/-- Signed-genus agreement across any component bijection `e : G.Vertex ≃ T.Component`: if `T`
has unit multiplicities, unit weights, Laplacian-compatible intersection matrix, and component
genera matching `G.genus` (`∀ v, T.genus (e v) = G.genus v`), and `G` has no self-loops
(`∀ v, G.halfEdgeLink v v = 0`), then `T.arithmeticGenus = (G.arithmeticGenus : ℤ)`. -/
theorem arithmeticGenus_numericalType_of_equiv (T : NumericalType.{u'})
    (e : G.Vertex ≃ T.Component) (hm : ∀ c : T.Component, T.multiplicity c = 1)
    (hw : ∀ c : T.Component, T.weight c = 1)
    (hA : G.IsLaplacianCompatible (T.intersection.submatrix e e))
    (hloop : ∀ v : G.Vertex, G.halfEdgeLink v v = 0)
    (hg : ∀ v : G.Vertex, T.genus (e v) = G.genus v) :
    T.arithmeticGenus = (G.arithmeticGenus : ℤ) := by
  have h2T := T.two_mul_arithmeticGenus
  have hsum_gen : (∑ i : T.Component,
      (T.multiplicity i : ℤ) * (T.weight i : ℤ) * ((T.genus i : ℤ) - 1)) =
      (∑ v : G.Vertex, (G.genus v : ℤ)) - (Fintype.card G.Vertex : ℤ) := by
    rw [← Fintype.sum_equiv e
      (fun v ↦ (T.multiplicity (e v) : ℤ) * (T.weight (e v) : ℤ) * ((T.genus (e v) : ℤ) - 1))
      (fun i ↦ (T.multiplicity i : ℤ) * (T.weight i : ℤ) * ((T.genus i : ℤ) - 1))
      (fun _ ↦ rfl)]
    simp only [hm, hw, hg, PNat.val_ofNat, Nat.cast_one, one_mul, sum_sub_distrib, sum_const,
      card_univ, nsmul_eq_mul, mul_one]
  have hsum_diag : (∑ i : T.Component, (T.multiplicity i : ℤ) * T.intersection i i) =
      -2 * (Fintype.card G.Edge : ℤ) := by
    rw [← Fintype.sum_equiv e
      (fun v ↦ (T.multiplicity (e v) : ℤ) * T.intersection (e v) (e v))
      (fun i ↦ (T.multiplicity i : ℤ) * T.intersection i i) (fun _ ↦ rfl)]
    have hdiag (v : G.Vertex) :
        (T.multiplicity (e v) : ℤ) * T.intersection (e v) (e v) = -(G.valence v : ℤ) := by
      have hd := hA.diag_eq v
      simp only [Matrix.submatrix_apply, hloop v, Nat.cast_zero, sub_zero] at hd
      simp [hm (e v), hd]
    rw [sum_congr rfl fun v _ ↦ hdiag v, sum_neg_distrib]
    have hval : (∑ v : G.Vertex, (G.valence v : ℤ)) = 2 * (Fintype.card G.Edge : ℤ) := by
      exact_mod_cast G.sum_valence
    linarith
  have hG : (G.arithmeticGenus : ℤ) + (Fintype.card G.Vertex : ℤ) =
      (∑ v : G.Vertex, (G.genus v : ℤ)) + (Fintype.card G.Edge : ℤ) + 1 := by
    exact_mod_cast G.arithmeticGenus_add_card_vertex
  rw [hsum_gen, hsum_diag] at h2T; linarith

/-- On a loop-free dual graph `G` (`∀ v, G.halfEdgeLink v v = 0`), the signed genus of
`G.toNumericalType` equals `(G.arithmeticGenus : ℤ)`. -/
theorem arithmeticGenus_numericalType (hloop : ∀ v : G.Vertex, G.halfEdgeLink v v = 0) :
    G.toNumericalType.arithmeticGenus = (G.arithmeticGenus : ℤ) :=
  G.arithmeticGenus_numericalType_of_equiv G.toNumericalType (Equiv.refl G.Vertex)
    (fun _ ↦ rfl) (fun _ ↦ rfl) G.isLaplacianCompatible_laplacianIntersectionMatrix
    hloop (fun _ ↦ rfl)

end NumericalTypeComparison

/-! ### Axiomatic Baker Specialization Principle -/

section AxiomaticSpecialization

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- **Axiomatic Baker Specialization Principle** (chosen lift family `P : G.Vertex → Δ`):
let `Δ` be a partially ordered additive commutative group with principal subgroup `P₀`, and let
`ρ : Δ →+ (G.Vertex → ℤ)` preserve effectivity (`0 ≤ E → 0 ≤ ρ E`) and map `P₀` into
`G.prinSubmodule`. Given unit specializations `P : G.Vertex → Δ` with `ρ (P v) = Pi.single v 1`,
if for a divisor `D : Δ` and an integer `0 ≤ s`, subtracting every nonnegative combination
`∑ v, (n v : ℤ) • P v` of total weight `∑ v, n v = s` leaves an element equivalent modulo `P₀` to
some `F ≥ 0`, then `s ≤ G.bakerNorineRank (ρ D)`. -/
theorem le_bakerNorineRank_of_specialization {Δ : Type*} [AddCommGroup Δ] [PartialOrder Δ]
    (P₀ : AddSubgroup Δ) (ρ : Δ →+ (G.Vertex → ℤ))
    (heff : ∀ E : Δ, 0 ≤ E → 0 ≤ ρ E) (hprin : ∀ δ ∈ P₀, ρ δ ∈ G.prinSubmodule)
    (P : G.Vertex → Δ) (hP_spec : ∀ v : G.Vertex, ρ (P v) = Pi.single v 1)
    {D : Δ} {s : ℤ} (hs : 0 ≤ s)
    (hlin : ∀ n : G.Vertex → ℕ, ((∑ v : G.Vertex, n v : ℕ) : ℤ) = s →
      ∃ F : Δ, 0 ≤ F ∧ F - (D - ∑ v : G.Vertex, (n v : ℤ) • P v) ∈ P₀) :
    s ≤ G.bakerNorineRank (ρ D) := by
  rw [G.le_bakerNorineRank_iff (ρ D) hs]
  intro E hE hdegE
  let n : G.Vertex → ℕ := fun v ↦ (E v).toNat
  have hn_eq (v : G.Vertex) : (n v : ℤ) = E v := Int.toNat_of_nonneg (hE v)
  have hsum : ((∑ v : G.Vertex, n v : ℕ) : ℤ) = s := by
    rw [Nat.cast_sum, sum_congr rfl fun v _ ↦ hn_eq v, ← divDeg_def, hdegE]
  obtain ⟨F, hF, hmem⟩ := hlin n hsum
  have hρE : ρ (∑ v : G.Vertex, (n v : ℤ) • P v) = E := by
    rw [map_sum]
    ext w
    rw [Finset.sum_apply,
      sum_congr rfl fun v _ ↦ by rw [map_zsmul, hP_spec v, hn_eq v, Pi.smul_apply, smul_eq_mul],
      sum_eq_single w
        (fun v _ hvw ↦ by rw [Pi.single_eq_of_ne (Ne.symm hvw), mul_zero])
        (fun hw ↦ False.elim (hw (mem_univ w))),
      Pi.single_eq_same, mul_one]
  have hρ_mem : ρ F - (ρ D - E) ∈ G.prinSubmodule := by
    have hmap : ρ (F - (D - ∑ v : G.Vertex, (n v : ℤ) • P v)) = ρ F - (ρ D - E) := by
      rw [map_sub, map_sub, hρE]
    exact hmap ▸ hprin _ hmem
  exact ⟨ρ F, heff F hF, (G.sub_mem_prinSubmodule_iff).mp hρ_mem⟩

/-- Natural-number specialization of `le_bakerNorineRank_of_specialization`. -/
theorem natCast_le_bakerNorineRank_of_specialization {Δ : Type*} [AddCommGroup Δ] [PartialOrder Δ]
    (P₀ : AddSubgroup Δ) (ρ : Δ →+ (G.Vertex → ℤ))
    (heff : ∀ E : Δ, 0 ≤ E → 0 ≤ ρ E) (hprin : ∀ δ ∈ P₀, ρ δ ∈ G.prinSubmodule)
    (P : G.Vertex → Δ) (hP_spec : ∀ v : G.Vertex, ρ (P v) = Pi.single v 1)
    {D : Δ} (s : ℕ)
    (hlin : ∀ n : G.Vertex → ℕ, ∑ v : G.Vertex, n v = s →
      ∃ F : Δ, 0 ≤ F ∧ F - (D - ∑ v : G.Vertex, (n v : ℤ) • P v) ∈ P₀) :
    (s : ℤ) ≤ G.bakerNorineRank (ρ D) :=
  G.le_bakerNorineRank_of_specialization P₀ ρ heff hprin P hP_spec (Nat.cast_nonneg s)
    fun n hn ↦ hlin n (Int.ofNat.inj hn)

/-- Existential-surjectivity form of the **Axiomatic Baker Specialization Principle**: assuming
`∀ v, ∃ Pv ≥ 0, ρ Pv = Pi.single v 1`, if for every effective `E' ≥ 0` whose specialization
`ρ E'` has total degree `s` there exists `F ≥ 0` with `F - (D - E') ∈ P₀`, then
`s ≤ G.bakerNorineRank (ρ D)`. -/
theorem le_bakerNorineRank_of_exists_unit_specialization {Δ : Type*} [AddCommGroup Δ]
    [PartialOrder Δ] [IsOrderedAddMonoid Δ] (P₀ : AddSubgroup Δ) (ρ : Δ →+ (G.Vertex → ℤ))
    (heff : ∀ E : Δ, 0 ≤ E → 0 ≤ ρ E) (hprin : ∀ δ ∈ P₀, ρ δ ∈ G.prinSubmodule)
    (hP : ∀ v : G.Vertex, ∃ Pv : Δ, 0 ≤ Pv ∧ ρ Pv = Pi.single v 1)
    {D : Δ} {s : ℤ} (hs : 0 ≤ s)
    (hlin : ∀ E' : Δ, 0 ≤ E' → divDeg (ρ E') = s → ∃ F : Δ, 0 ≤ F ∧ F - (D - E') ∈ P₀) :
    s ≤ G.bakerNorineRank (ρ D) := by
  choose P hP_eff hP_spec using hP
  refine G.le_bakerNorineRank_of_specialization P₀ ρ heff hprin P hP_spec hs fun n hsum ↦ ?_
  have hE'_eff : 0 ≤ ∑ v : G.Vertex, (n v : ℤ) • P v :=
    sum_nonneg fun v _ ↦ zsmul_nonneg (hP_eff v) (Nat.cast_nonneg (n v))
  have hE'_deg : divDeg (ρ (∑ v : G.Vertex, (n v : ℤ) • P v)) = s := by
    rw [map_sum, divDeg_def]
    simp only [Finset.sum_apply, map_zsmul, hP_spec]
    rw [sum_comm]
    have hinner (v : G.Vertex) :
        (∑ w : G.Vertex, ((n v : ℤ) • Pi.single (M := fun _ : G.Vertex ↦ ℤ) v 1) w) = (n v : ℤ) :=
      (divDeg_zsmul (n v : ℤ) (Pi.single v 1)).trans (by rw [divDeg_single, mul_one])
    rw [sum_congr rfl fun v _ ↦ hinner v, ← Nat.cast_sum, hsum]
  exact hlin _ hE'_eff hE'_deg

end AxiomaticSpecialization

/-! ### Theta-graph Laplacian witnesses and strict rank jumping -/

section ThetaGraphWitnesses

/-- Positive `[Nontrivial]` witness for `IsLaplacianCompatible` on `thetaGraph` (`Vertex = Fin 2`,
`nontrivial_vertex_thetaGraph`). -/
theorem isLaplacianCompatible_thetaGraph :
    thetaGraph.IsLaplacianCompatible thetaGraph.laplacianIntersectionMatrix :=
  thetaGraph.isLaplacianCompatible_laplacianIntersectionMatrix

/-- Negative `[Nontrivial]` witness for `IsLaplacianCompatible`: the identity `2 × 2` matrix is not
Laplacian-compatible with `thetaGraph` (row sum `1 ≠ 0` and off-diagonal link `3 ≠ 0`). -/
theorem not_isLaplacianCompatible_one_thetaGraph :
    ¬ thetaGraph.IsLaplacianCompatible (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro h
  have hrow := h.2.1 0
  rw [Fin.sum_univ_two] at hrow
  norm_num at hrow

private lemma halfEdgeLink_self_thetaGraph (v : Fin 2) : thetaGraph.halfEdgeLink v v = 0 := by
  rw [halfEdgeLink_def]; revert v; decide

/-- On `thetaGraph`, the signed genus of `thetaGraph.toNumericalType` equals `2`. -/
@[simp, grind =] theorem arithmeticGenus_toNumericalType_thetaGraph :
    thetaGraph.toNumericalType.arithmeticGenus = 2 := by
  rw [thetaGraph.arithmeticGenus_numericalType halfEdgeLink_self_thetaGraph,
    arithmeticGenus_thetaGraph]; rfl

private lemma isReducedDiv_zero_neg_one_one_thetaGraph :
    thetaGraph.IsReducedDiv 0 ![-1, 1] := by
  refine ⟨fun v hv ↦ ?_, fun A hA h0A ↦ ?_⟩
  · fin_cases v <;> [exact False.elim (hv rfl); decide]
  · obtain ⟨v, hvA⟩ := hA
    have hv1 : v = 1 := by fin_cases v <;> [exact False.elim (h0A hvA); rfl]
    subst hv1
    have hA1 : A = {1} := by ext w; fin_cases w <;> simp [h0A, hvA]
    refine ⟨1, hvA, ?_⟩
    rw [hA1]; simp only [halfEdgeLink_def]; decide

private lemma isReducedDiv_one_one_neg_one_thetaGraph :
    thetaGraph.IsReducedDiv 1 ![1, -1] := by
  refine ⟨fun v hv ↦ ?_, fun A hA h1A ↦ ?_⟩
  · fin_cases v <;> [decide; exact False.elim (hv rfl)]
  · obtain ⟨v, hvA⟩ := hA
    have hv0 : v = 0 := by fin_cases v <;> [rfl; exact False.elim (h1A hvA)]
    subst hv0
    have hA0 : A = {0} := by ext w; fin_cases w <;> simp [h1A, hvA]
    refine ⟨0, hvA, ?_⟩
    rw [hA0]; simp only [halfEdgeLink_def]; decide

/-- On `thetaGraph`, the bidegree-`(1, 1)` divisor `![1, 1]` has Baker–Norine rank `1`. -/
@[simp, grind =] theorem bakerNorineRank_one_one_thetaGraph :
    thetaGraph.bakerNorineRank ![1, 1] = 1 := by
  have hge1 : 1 ≤ thetaGraph.bakerNorineRank ![1, 1] := by
    rw [thetaGraph.le_bakerNorineRank_iff _ zero_le_one]
    intro E hE hdeg
    have h0 : 0 ≤ E 0 := hE 0
    have h1 : 0 ≤ E 1 := hE 1
    rw [divDeg_def, Fin.sum_univ_two] at hdeg
    exact .of_nonneg thetaGraph fun v ↦ by fin_cases v <;> simp <;> omega
  have hnot2 : ¬ 2 ≤ thetaGraph.bakerNorineRank ![1, 1] := by
    rw [thetaGraph.le_bakerNorineRank_iff _ (by decide)]
    intro hall
    have heff := hall ![2, 0] (fun v ↦ by fin_cases v <;> decide)
      (by rw [divDeg_def, Fin.sum_univ_two]; decide)
    have hsub : (![1, 1] - ![2, 0] : Fin 2 → ℤ) = ![-1, 1] := by
      ext v; fin_cases v <;> decide
    rw [hsub] at heff
    have hnn := isReducedDiv_zero_neg_one_one_thetaGraph.bakerNorineRank_nonneg_iff.mp
      ((thetaGraph.bakerNorineRank_nonneg_iff _).mpr heff)
    revert hnn; decide
  omega

/-- On the genus-`2` theta graph $\Theta$, the canonical divisor $K_\Theta = (1, 1)$ has
Baker–Norine rank $r_\Theta(K_\Theta) = 1 = p_a(\Theta) - 1$. -/
theorem bakerNorineRank_canonicalDivisor_thetaGraph :
    thetaGraph.bakerNorineRank thetaGraph.canonicalDivisor = 1 := by
  rw [canonicalDivisor_thetaGraph, bakerNorineRank_one_one_thetaGraph]

/-- On `thetaGraph`, the degree-`0` divisor `![1, -1]` has Baker–Norine rank `-1`. -/
@[simp, grind =] theorem bakerNorineRank_one_neg_one_thetaGraph :
    thetaGraph.bakerNorineRank ![1, -1] = -1 := by
  rw [thetaGraph.bakerNorineRank_eq_neg_one_iff, ← thetaGraph.bakerNorineRank_nonneg_iff,
    isReducedDiv_one_one_neg_one_thetaGraph.bakerNorineRank_nonneg_iff]
  decide

/-- On `thetaGraph`, the degree-`0` divisor `![1, -1]` is non-principal (`∉ prinSubmodule`). -/
theorem notMem_prinSubmodule_one_neg_one_thetaGraph :
    (![1, -1] : Fin 2 → ℤ) ∉ thetaGraph.prinSubmodule := by
  rw [thetaGraph.mem_prinSubmodule_iff_linearlyEquiv_zero]
  intro hlin
  have hr := hlin.bakerNorineRank_eq
  rw [thetaGraph.bakerNorineRank_zero, bakerNorineRank_one_neg_one_thetaGraph] at hr
  omega

/-- On `thetaGraph`, the degree-`1` divisor `![1, 0]` has Baker–Norine rank `0`. -/
@[simp, grind =] theorem bakerNorineRank_one_zero_thetaGraph :
    thetaGraph.bakerNorineRank ![1, 0] = 0 := by
  have hnn : 0 ≤ thetaGraph.bakerNorineRank ![1, 0] :=
    (thetaGraph.bakerNorineRank_nonneg_iff _).mpr
      (.of_nonneg thetaGraph fun v ↦ by fin_cases v <;> decide)
  have hnot1 : ¬ 1 ≤ thetaGraph.bakerNorineRank ![1, 0] := by
    rw [thetaGraph.le_bakerNorineRank_iff _ zero_le_one]
    intro hall
    have heff := hall ![0, 1] (fun v ↦ by fin_cases v <;> decide)
      (by rw [divDeg_def, Fin.sum_univ_two]; decide)
    have hsub : (![1, 0] - ![0, 1] : Fin 2 → ℤ) = ![1, -1] := by
      ext v; fin_cases v <;> decide
    rw [hsub, ← thetaGraph.bakerNorineRank_nonneg_iff,
      bakerNorineRank_one_neg_one_thetaGraph] at heff
    omega
  omega

/-- Full smoothing `S = Finset.univ` on `thetaGraph` pushes the non-principal degree-`0` divisor
`![1, -1]` of Baker–Norine rank `-1` forward to `0` of Baker–Norine rank `0 > -1`. -/
theorem bakerNorineRank_lt_smoothing_univ_one_neg_one_thetaGraph :
    divDeg (![1, -1] : Fin 2 → ℤ) = 0 ∧
      (![1, -1] : Fin 2 → ℤ) ∉ thetaGraph.prinSubmodule ∧
      thetaGraph.bakerNorineRank ![1, -1] = -1 ∧
      thetaGraph.smoothingPushforward Finset.univ ![1, -1] = 0 ∧
      (thetaGraph.smoothing Finset.univ).bakerNorineRank
        (thetaGraph.smoothingPushforward Finset.univ ![1, -1]) = 0 ∧
      thetaGraph.bakerNorineRank ![1, -1] <
        (thetaGraph.smoothing Finset.univ).bakerNorineRank
          (thetaGraph.smoothingPushforward Finset.univ ![1, -1]) := by
  have hdeg : divDeg (![1, -1] : Fin 2 → ℤ) = 0 := by
    rw [divDeg_def, Fin.sum_univ_two]; norm_num
  have hpush0 : thetaGraph.smoothingPushforward Finset.univ ![1, -1] = 0 := by
    have hsplit : (![1, -1] : Fin 2 → ℤ) = Pi.single 0 1 - Pi.single 1 1 := by
      ext v; fin_cases v <;> decide
    rw [hsplit, map_sub, thetaGraph.smoothingPushforward_single,
      thetaGraph.smoothingPushforward_single,
      thetaGraph.smoothingVertex_univ_eq 0 1, sub_self]
  have hrank_sm : (thetaGraph.smoothing Finset.univ).bakerNorineRank
      (thetaGraph.smoothingPushforward Finset.univ ![1, -1]) = 0 := by
    rw [thetaGraph.bakerNorineRank_smoothingPushforward_univ, hdeg]; decide
  exact ⟨hdeg, notMem_prinSubmodule_one_neg_one_thetaGraph,
    bakerNorineRank_one_neg_one_thetaGraph, hpush0, hrank_sm, by
      rw [bakerNorineRank_one_neg_one_thetaGraph, hrank_sm]; omega⟩

end ThetaGraphWitnesses

end TauCeti.DualGraph
