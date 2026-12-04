/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.CWComplex.ComplexGrassmannian
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Cellular.Incidence
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

/-!
# Cellular Homology, Singular Cohomology, and Euler Characteristic of the Complex Grassmannian

The classical Schubert CW complex structure `TauCeti.finiteGrassmannian.cwComplex` on the complex
Grassmannian `TauCeti.finiteGrassmannian ℂ k n` of `k`-dimensional subspaces of `ℂⁿ` has cells
exclusively in even real dimensions `0, 2, …, 2 * (k * (n - k))` (and is empty when `n < k`).
Because all odd-dimensional cell sets are empty, no two cells lie in adjacent dimensions and every
differential of the cellular chain complex vanishes identically for coefficients in any abelian
category with countable coproducts.

Combining this differential vanishing with the cellular–singular homology comparison
(`TauCeti.cellularSingularHomologyIsoUniv`), the universal coefficient theorem for spaces with
projective homology (`TopCat.singularKroneckerEquivOfProjectiveHomology`), and the cellular Euler
characteristic comparison (`TauCeti.eulerChar_eq_cwEulerChar`), this module establishes under
standard Lean axioms:

1. **Vanishing cellular differentials and singular homology**: every differential of the cellular
   chain complex of `finiteGrassmannian ℂ k n` vanishes (`cellularChainComplex_d_eq_zero`),
   `Hₘ(Gr_k(ℂⁿ); R)` is canonically isomorphic to the cellular chain group and to the coproduct
   indexed by `m`-cells (`singularHomologyIsoCellularChainGroup`, `singularHomologyIsoCoprod`),
   and `Hₘ(Gr_k(ℂⁿ); R)` vanishes when `m` is odd, when `2 * (k * (n - k)) < m`, or when `n < k`
   (`isZero_singularHomology_of_odd`, `isZero_singularHomology_of_lt`,
   `isZero_singularHomology_of_gt`).
2. **Projective homology and additive singular cohomology**: over any commutative ring `K` and
   projective `K`-module `R`, `Hₘ(Gr_k(ℂⁿ); R)` is projective in every degree
   (`projective_singularHomology`), `Hᵐ(Gr_k(ℂⁿ); R, M)` vanishes when `m` is odd, when
   `2 * (k * (n - k)) < m`, or when `n < k` (`isZero_singularCohomology_of_odd`,
   `isZero_singularCohomology_of_lt`, `isZero_singularCohomology_of_gt`), and Kronecker
   evaluation on cellular basis elements yields `K`-linear equivalences identifying
   `Hᵐ(Gr_k(ℂⁿ); K, M)` with functions on `m`-cells (`singularCohomologyCellEquiv`) and, for
   `k ≤ n` in even degree `2 * i`, with functions on Young diagrams of size `i` inside the
   `k × (n - k)` box (`cellEvenEquiv`, `singularCohomologyEvenEquiv`). Consequently
   `Hᵐ(Gr_k(ℂⁿ); K, M)` inherits freeness and finite generation from `M`
   (`free_singularCohomology`, `finite_singularCohomology`), and over any nontrivial commutative
   ring `K` the `K`-finrank of `Hᵐ(Gr_k(ℂⁿ); K, K)` equals
   `PaperLib.YoungDiagram.boxPartitionCount (m / 2) k (n - k)` when `k ≤ n ∧ Even m` and `0`
   otherwise (`finrank_singularCohomology`).
3. **Euler characteristic**: the cellular, cohomological, and homotopy Euler characteristics of
   `finiteGrassmannian ℂ k n` equal `(n.choose k : ℤ)` for all `k, n : ℕ`
   (`cwEulerChar_cwComplex`, `finsum_finrank_singularCohomology`,
   `eulerChar_complexGrassmannian`).

## Main definitions

- `TauCeti.finiteGrassmannian.singularHomologyIsoCellularChainGroup` and
  `TauCeti.finiteGrassmannian.singularHomologyIsoCoprod`: canonical isomorphisms identifying
  `Hₘ(finiteGrassmannian ℂ k n; R)` with the `m`-th cellular chain group and cell-indexed
  coproduct.
- `TauCeti.finiteGrassmannian.cellEvenEquiv`: bijection identifying `(2 * i)`-cells of
  `cwComplex k n` for `k ≤ n` with Young diagrams of size `i` inside `k × (n - k)`.
- `TauCeti.finiteGrassmannian.singularCohomologyCellEquiv` and
  `TauCeti.finiteGrassmannian.singularCohomologyEvenEquiv`: `K`-linear equivalences identifying
  singular cohomology with cell-indexed and bounded-Young-diagram-indexed functions into `M`.

## Main results

- `TauCeti.finiteGrassmannian.cellularChainComplex_d_eq_zero`: every differential of the cellular
  chain complex of `finiteGrassmannian ℂ k n` vanishes.
- `TauCeti.finiteGrassmannian.isZero_singularHomology_of_odd`,
  `TauCeti.finiteGrassmannian.isZero_singularHomology_of_lt`, and
  `TauCeti.finiteGrassmannian.isZero_singularHomology_of_gt`: vanishing of singular homology in odd
  degrees, above real dimension `2 * (k * (n - k))`, and for `n < k`.
- `TauCeti.finiteGrassmannian.projective_singularHomology`,
  `TauCeti.finiteGrassmannian.free_singularCohomology`,
  `TauCeti.finiteGrassmannian.finite_singularCohomology`, and
  `TauCeti.finiteGrassmannian.finrank_singularCohomology`: projectivity of singular homology,
  freeness and finite generation of singular cohomology, and graded `K`-finrank formula in terms of
  `PaperLib.YoungDiagram.boxPartitionCount`.
- `TauCeti.finiteGrassmannian.isZero_singularCohomology_of_odd`,
  `TauCeti.finiteGrassmannian.isZero_singularCohomology_of_lt`, and
  `TauCeti.finiteGrassmannian.isZero_singularCohomology_of_gt`: vanishing of singular cohomology
  in odd degrees, above real dimension `2 * (k * (n - k))`, and for `n < k`.
- `TauCeti.finiteGrassmannian.cwEulerChar_cwComplex`,
  `TauCeti.finiteGrassmannian.finsum_finrank_singularCohomology`, and
  `TauCeti.finiteGrassmannian.eulerChar_complexGrassmannian`: Euler characteristic formulas
  `χ(finiteGrassmannian ℂ k n) = (n.choose k : ℤ)`.

## References

* John W. Milnor and James D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §6, doi:10.1515/9781400881826, ISBN 0-691-08122-0.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  §§2.2, 3.1, ISBN 0-521-79540-0, Zbl 1044.55001.
* William Fulton, *Intersection Theory*, 2nd ed., Springer-Verlag, 1998,
  doi:10.1007/978-1-4612-1700-8.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module Set Topology Topology.RelCWComplex

universe v u

namespace TauCeti.finiteGrassmannian

/-! ### 1. Vanishing cellular differentials and singular homology -/

section SingularHomology

attribute [local instance] cwComplex Abelian.hasFiniteBiproducts

variable {k n : ℕ} {A : Type u} [Category.{v} A] [HasCoproducts.{0} A] [Abelian A] (R : A)

/-- The cells of `finiteGrassmannian ℂ k n` in each dimension form a finite type. -/
private instance instFiniteCell (m : ℕ) :
    _root_.Finite (cell (univ : Set (finiteGrassmannian ℂ k n)) m) :=
  have := finite_cwComplex k n
  FiniteType.finite_cell m

/-- In odd dimensions, `finiteGrassmannian ℂ k n` has no cells. -/
private lemma isEmpty_cell_of_odd {m : ℕ} (hm : Odd m) :
    IsEmpty (cell (univ : Set (finiteGrassmannian ℂ k n)) m) :=
  Finite.card_eq_zero_iff.1 <| by
    rw [nat_card_cell_cwComplex, ite_eq_right_iff]
    rintro ⟨_, hev⟩
    exact absurd hev (Nat.not_even_iff_odd.2 hm)

/-- Above real dimension `2 * (k * (n - k))`, `finiteGrassmannian ℂ k n` has no cells. -/
private lemma isEmpty_cell_of_lt {m : ℕ} (hm : 2 * (k * (n - k)) < m) :
    IsEmpty (cell (univ : Set (finiteGrassmannian ℂ k n)) m) :=
  Finite.card_eq_zero_iff.1 <| by
    rw [nat_card_cell_cwComplex]
    split_ifs with h
    · obtain ⟨_, d, rfl⟩ := h
      exact PaperLib.YoungDiagram.boxPartitionCount_eq_zero_of_lt (by omega)
    · rfl

/-- When `n < k`, `finiteGrassmannian ℂ k n` is empty and has no cells in any dimension. -/
private lemma isEmpty_cell_of_gt (hnk : n < k) (m : ℕ) :
    IsEmpty (cell (univ : Set (finiteGrassmannian ℂ k n)) m) :=
  Finite.card_eq_zero_iff.1 (nat_card_cell_cwComplex_of_lt hnk m)

/-- Local shorthand for the cellular chain complex of `finiteGrassmannian ℂ k n`. -/
local notation "CGr" => cellularChainComplex (univ : Set (finiteGrassmannian ℂ k n)) R

/-- The cellular chain complex of `finiteGrassmannian ℂ k n` vanishes in degrees without cells. -/
private lemma isZero_X_of_isEmpty {m : ℕ}
    [IsEmpty (cell (univ : Set (finiteGrassmannian ℂ k n)) m)] :
    IsZero ((CGr).X m) := by
  rw [cellularChainComplex_X]
  exact isZero_cellularChainGroup _ m R

/-- The cellular chain complex of `finiteGrassmannian ℂ k n` vanishes in odd degrees. -/
private lemma isZero_X_of_odd {m : ℕ} (hm : Odd m) : IsZero ((CGr).X m) :=
  have := isEmpty_cell_of_odd (k := k) (n := n) hm
  isZero_X_of_isEmpty R

/-- Every differential of the cellular chain complex of `finiteGrassmannian ℂ k n` vanishes:
for any adjacent degrees `m + 1` and `m`, one is odd, so either the source or the target chain
object is a zero object. -/
@[simp]
theorem cellularChainComplex_d_eq_zero (j m : ℕ) :
    (let _ := cwComplex k n
     cellularChainComplex (univ : Set (finiteGrassmannian ℂ k n)) R).d j m = 0 := by
  by_cases hjm : j = m + 1
  · subst hjm
    rcases Nat.even_or_odd m with hm | hm
    · have hodd : Odd (m + 1) := hm.add_one
      exact (isZero_X_of_odd R (k := k) (n := n) hodd).eq_of_src _ _
    · exact (isZero_X_of_odd R (k := k) (n := n) hm).eq_of_tgt _ _
  · exact (CGr).shape j m fun h ↦ hjm h.symm

/-- Since all cellular differentials vanish, cellular homology in each degree `m` is canonically
isomorphic to the `m`-th cellular chain object. -/
private def cellularHomologyIsoX (m : ℕ) : (CGr).homology m ≅ (CGr).X m :=
  ((CGr).isoHomologyπ _ m rfl (cellularChainComplex_d_eq_zero R _ m)).symm ≪≫
    (CGr).iCyclesIso m _ rfl (cellularChainComplex_d_eq_zero R m _)

/-- Singular homology in degree `m` is canonically isomorphic to `(CGr).X m`. -/
private def singularHomologyIsoX (m : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor A m).obj R).obj
      (TopCat.of (finiteGrassmannian ℂ k n)) ≅ (CGr).X m :=
  have := finite_cwComplex k n
  (cellularSingularHomologyIsoUniv R m).symm ≪≫ cellularHomologyIsoX R m

/-- Canonical isomorphism identifying `Hₘ(finiteGrassmannian ℂ k n; R)` with the `m`-th cellular
chain group `cellularChainGroup (univ : Set (finiteGrassmannian ℂ k n)) R m`. -/
def singularHomologyIsoCellularChainGroup (m : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor A m).obj R).obj
      (TopCat.of (finiteGrassmannian ℂ k n)) ≅
      (let _ := cwComplex k n
       cellularChainGroup (univ : Set (finiteGrassmannian ℂ k n)) R m) :=
  singularHomologyIsoX R m ≪≫ eqToIso (cellularChainComplex_X _ R m)

/-- Canonical isomorphism identifying `Hₘ(finiteGrassmannian ℂ k n; R)` with the coproduct of
copies of `R` indexed by the `m`-cells of `cwComplex k n`. -/
def singularHomologyIsoCoprod (m : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor A m).obj R).obj
      (TopCat.of (finiteGrassmannian ℂ k n)) ≅
      (let _ := cwComplex k n
       ∐ fun _ : cell (univ : Set (finiteGrassmannian ℂ k n)) m ↦ R) :=
  singularHomologyIsoCellularChainGroup R m ≪≫ cellularChainGroupIso _ R m

/-- In odd degrees `m`, the singular homology `Hₘ(finiteGrassmannian ℂ k n; R)` vanishes. -/
theorem isZero_singularHomology_of_odd {m : ℕ} (hm : Odd m) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor A m).obj R).obj
      (TopCat.of (finiteGrassmannian ℂ k n))) :=
  (isZero_X_of_odd R hm).of_iso (singularHomologyIsoX R m)

/-- Above real dimension `2 * (k * (n - k))`, the singular homology
`Hₘ(finiteGrassmannian ℂ k n; R)` vanishes. -/
theorem isZero_singularHomology_of_lt {m : ℕ} (hm : 2 * (k * (n - k)) < m) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor A m).obj R).obj
      (TopCat.of (finiteGrassmannian ℂ k n))) :=
  have := isEmpty_cell_of_lt (k := k) (n := n) hm
  (isZero_X_of_isEmpty R).of_iso (singularHomologyIsoX R m)

/-- When `n < k`, `finiteGrassmannian ℂ k n` is empty and `Hₘ(finiteGrassmannian ℂ k n; R)`
vanishes in every degree `m`. -/
theorem isZero_singularHomology_of_gt (hnk : n < k) (m : ℕ) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor A m).obj R).obj
      (TopCat.of (finiteGrassmannian ℂ k n))) :=
  have := isEmpty_cell_of_gt hnk m
  (isZero_X_of_isEmpty R).of_iso (singularHomologyIsoX R m)

end SingularHomology

/-! ### 2. Even-degree cell bijection with bounded Young diagrams -/

section EvenCellBijection

/-- For `k ≤ n` and any `i : ℕ`, complementation `YoungDiagram.BoxDiagram.dual` inside the
`k × (n - k)` rectangle identifies `(2 * i)`-cells of `cwComplex k n` bijectively with Young
diagrams in `YoungDiagram.BoxDiagram k (n - k)` of size `i`. -/
def cellEvenEquiv {k n : ℕ} (hkn : k ≤ n) (i : ℕ) :
    (let _ := cwComplex k n; cell (univ : Set (finiteGrassmannian ℂ k n)) (2 * i)) ≃
      {lam : YoungDiagram.BoxDiagram k (n - k) // lam.1.card = i} :=
  (cellEquiv k n (2 * i)).trans
    { toFun := fun c ↦
        ⟨c.1.dual, by
          have := c.1.card_add_card_dual
          have := c.2.2
          omega⟩
      invFun := fun mu ↦
        ⟨mu.1.dual, hkn, by
          have := mu.1.card_add_card_dual
          have := mu.2
          omega⟩
      left_inv := fun c ↦ Subtype.ext c.1.dual_dual
      right_inv := fun mu ↦ Subtype.ext mu.1.dual_dual }

/-- Unfolding formula for `cellEvenEquiv`. -/
theorem cellEvenEquiv_def {k n : ℕ} (hkn : k ≤ n) (i : ℕ) :
    cellEvenEquiv hkn i =
      (cellEquiv k n (2 * i)).trans
        { toFun := fun c ↦
            ⟨c.1.dual, by
              have := c.1.card_add_card_dual
              have := c.2.2
              omega⟩
          invFun := fun mu ↦
            ⟨mu.1.dual, hkn, by
              have := mu.1.card_add_card_dual
              have := mu.2
              omega⟩
          left_inv := fun c ↦ Subtype.ext c.1.dual_dual
          right_inv := fun mu ↦ Subtype.ext mu.1.dual_dual } := by
  rfl

/-- Underlying box diagram of `cellEvenEquiv hkn i c` via `YoungDiagram.BoxDiagram.dual`. -/
@[simp]
theorem coe_cellEvenEquiv_apply {k n : ℕ} (hkn : k ≤ n) (i : ℕ)
    (c : let _ := cwComplex k n; cell (univ : Set (finiteGrassmannian ℂ k n)) (2 * i)) :
    (cellEvenEquiv hkn i c).1 = (cellEquiv k n (2 * i) c).1.dual := by
  rfl

/-- Underlying `(2 * i)`-cell of `(cellEvenEquiv hkn i).symm mu` via `cellEquiv` and
`YoungDiagram.BoxDiagram.dual`. -/
@[simp]
theorem coe_cellEvenEquiv_symm_apply {k n : ℕ} (hkn : k ≤ n) (i : ℕ)
    (mu : {lam : YoungDiagram.BoxDiagram k (n - k) // lam.1.card = i}) :
    (cellEquiv k n (2 * i) ((cellEvenEquiv hkn i).symm mu)).1 = mu.1.dual := by
  rw [cellEvenEquiv_def, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  rfl

end EvenCellBijection

/-! ### 3. Projective homology and additive singular cohomology -/

section SingularCohomologyProjective

attribute [local instance] cwComplex

variable {k n : ℕ} {K : Type} [CommRing K] (R M : ModuleCat.{0} K) [Module.Projective K R]

private lemma projective_cellularChainGroup_univ (m : ℕ) :
    Projective (cellularChainGroup (A := ModuleCat.{0} K)
      (univ : Set (finiteGrassmannian ℂ k n)) R m) := by
  classical
  have : Module.Projective K (cellularChainGroup (A := ModuleCat.{0} K)
      (univ : Set (finiteGrassmannian ℂ k n)) R m) :=
    .of_equiv' (cellularChainGroupIso (A := ModuleCat.{0} K)
      (univ : Set (finiteGrassmannian ℂ k n)) R m ≪≫
      ModuleCat.coprodIsoDirectSum
        fun _ : cell (univ : Set (finiteGrassmannian ℂ k n)) m ↦ R).toLinearEquiv.symm
  exact ModuleCat.projective_of_categoryTheory_projective _

/-- With coefficients in a projective `K`-module `R`, the singular homology
`Hₘ(finiteGrassmannian ℂ k n; R)` is projective in every degree `m`, being isomorphic to the
cellular chain group `cellularChainGroup _ R m`. -/
scoped instance projective_singularHomology (m : ℕ) :
    Projective (((singularHomologyFunctor (ModuleCat.{0} K) m).obj R).obj
      (TopCat.of (finiteGrassmannian ℂ k n))) :=
  Projective.of_iso (singularHomologyIsoCellularChainGroup R m).symm
    (projective_cellularChainGroup_univ R m)

private lemma isZero_singularCohomology_of_isZero_homology {m : ℕ}
    (h0 : IsZero (((singularHomologyFunctor (ModuleCat.{0} K) m).obj R).obj
      (TopCat.of (finiteGrassmannian ℂ k n)))) :
    IsZero ((TopCat.of (finiteGrassmannian ℂ k n)).singularCohomology R K M m) := by
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} K) m).obj R).obj
      (TopCat.of (finiteGrassmannian ℂ k n)) ⟶ M) :=
    ⟨h0.eq_of_src⟩
  exact (ModuleCat.isZero_of_subsingleton _).of_iso
    ((TopCat.of (finiteGrassmannian ℂ k n)).singularKroneckerEquivOfProjectiveHomology
      R M m).toModuleIso

/-- In odd degrees `m`, the singular cohomology `Hᵐ(finiteGrassmannian ℂ k n; R, M)` vanishes
for every projective `K`-module `R` and every `K`-module `M`. -/
theorem isZero_singularCohomology_of_odd {m : ℕ} (hm : Odd m) :
    IsZero ((TopCat.of (finiteGrassmannian ℂ k n)).singularCohomology R K M m) :=
  isZero_singularCohomology_of_isZero_homology R M (isZero_singularHomology_of_odd R hm)

/-- Above real dimension `2 * (k * (n - k))`, the singular cohomology
`Hᵐ(finiteGrassmannian ℂ k n; R, M)` vanishes for every projective `K`-module `R` and every
`K`-module `M`. -/
theorem isZero_singularCohomology_of_lt {m : ℕ} (hm : 2 * (k * (n - k)) < m) :
    IsZero ((TopCat.of (finiteGrassmannian ℂ k n)).singularCohomology R K M m) :=
  isZero_singularCohomology_of_isZero_homology R M (isZero_singularHomology_of_lt R hm)

/-- When `n < k`, the singular cohomology `Hᵐ(finiteGrassmannian ℂ k n; R, M)` vanishes in every
degree `m` for every projective `K`-module `R` and every `K`-module `M`. -/
theorem isZero_singularCohomology_of_gt (hnk : n < k) (m : ℕ) :
    IsZero ((TopCat.of (finiteGrassmannian ℂ k n)).singularCohomology R K M m) :=
  isZero_singularCohomology_of_isZero_homology R M (isZero_singularHomology_of_gt R hnk m)

end SingularCohomologyProjective

section SingularCohomologyRing

attribute [local instance] cwComplex

variable {k n : ℕ} (K : Type) [CommRing K]

/-- Over any commutative ring `K` and `K`-module `M`, Kronecker evaluation on the cellular basis
identifies `Hᵐ(finiteGrassmannian ℂ k n; K, M)` `K`-linearly with functions from the `m`-cells of
`cwComplex k n` to `M`. -/
def singularCohomologyCellEquiv (M : ModuleCat.{0} K) (m : ℕ) :
    (TopCat.of (finiteGrassmannian ℂ k n)).singularCohomology (ModuleCat.of K K) K M m ≃ₗ[K]
      (let _ := cwComplex k n; cell (univ : Set (finiteGrassmannian ℂ k n)) m → M) :=
  (TopCat.of (finiteGrassmannian ℂ k n)).singularKroneckerEquivOfProjectiveHomology
      (ModuleCat.of K K) M m ≪≫ₗ
    Linear.homCongr K
      (singularHomologyIsoCellularChainGroup (k := k) (n := n) (ModuleCat.of K K) m)
      (Iso.refl M) ≪≫ₗ
    ModuleCat.homLinearEquiv ≪≫ₗ
    ((cellularChainBasis (univ : Set (finiteGrassmannian ℂ k n)) K m).constr K).symm

/-- Unfolding formula for `singularCohomologyCellEquiv`. -/
theorem singularCohomologyCellEquiv_def (M : ModuleCat.{0} K) (m : ℕ) :
    singularCohomologyCellEquiv (k := k) (n := n) K M m =
      ((TopCat.of (finiteGrassmannian ℂ k n)).singularKroneckerEquivOfProjectiveHomology
          (ModuleCat.of K K) M m ≪≫ₗ
        Linear.homCongr K
          (singularHomologyIsoCellularChainGroup (k := k) (n := n) (ModuleCat.of K K) m)
          (Iso.refl M) ≪≫ₗ
        ModuleCat.homLinearEquiv ≪≫ₗ
        ((cellularChainBasis (univ : Set (finiteGrassmannian ℂ k n)) K m).constr K).symm) := by
  rfl

/-- `singularCohomologyCellEquiv` evaluates a cohomology class `α` at an `m`-cell `c` by pairing
`α` via `singularKronecker` with the homology class of `cellularChainBasis _ K m c`. -/
@[simp]
theorem singularCohomologyCellEquiv_apply (M : ModuleCat.{0} K) (m : ℕ)
    (α : (TopCat.of (finiteGrassmannian ℂ k n)).singularCohomology (ModuleCat.of K K) K M m)
    (c : let _ := cwComplex k n; cell (univ : Set (finiteGrassmannian ℂ k n)) m) :
    singularCohomologyCellEquiv K M m α c =
      (TopCat.of (finiteGrassmannian ℂ k n)).singularKronecker K m α
        ((singularHomologyIsoCellularChainGroup (k := k) (n := n) (ModuleCat.of K K) m).inv
          (cellularChainBasis (univ : Set (finiteGrassmannian ℂ k n)) K m c)) := by
  simp only [singularCohomologyCellEquiv_def, LinearEquiv.trans_apply,
    TopCat.singularKroneckerEquivOfProjectiveHomology_apply, Linear.homCongr_apply, Iso.refl_hom,
    Category.comp_id, Module.Basis.constr_symm_apply]
  rw [ModuleCat.homLinearEquiv_apply]
  exact ModuleCat.comp_apply _ _ _

/-- For `k ≤ n`, any commutative ring `K`, any `K`-module `M`, and any `i : ℕ`,
`H²ⁱ(finiteGrassmannian ℂ k n; K, M)` is `K`-linearly equivalent to functions into `M` indexed by
Young diagrams of size `i` inside the `k × (n - k)` rectangle. -/
def singularCohomologyEvenEquiv (M : ModuleCat.{0} K) (hkn : k ≤ n) (i : ℕ) :
    (TopCat.of (finiteGrassmannian ℂ k n)).singularCohomology (ModuleCat.of K K) K M (2 * i) ≃ₗ[K]
      ({lam : YoungDiagram.BoxDiagram k (n - k) // lam.1.card = i} → M) :=
  singularCohomologyCellEquiv K M (2 * i) ≪≫ₗ
    LinearEquiv.funCongrLeft K M (cellEvenEquiv hkn i).symm

/-- Unfolding formula for `singularCohomologyEvenEquiv`. -/
theorem singularCohomologyEvenEquiv_def (M : ModuleCat.{0} K) (hkn : k ≤ n) (i : ℕ) :
    singularCohomologyEvenEquiv K M hkn i =
      (singularCohomologyCellEquiv K M (2 * i) ≪≫ₗ
        LinearEquiv.funCongrLeft K M (cellEvenEquiv hkn i).symm) := by
  rfl

/-- Pointwise evaluation of `singularCohomologyEvenEquiv` on a bounded Young diagram `mu` of size
`i`. -/
@[simp]
theorem singularCohomologyEvenEquiv_apply (M : ModuleCat.{0} K) (hkn : k ≤ n) (i : ℕ)
    (α : (TopCat.of (finiteGrassmannian ℂ k n)).singularCohomology
      (ModuleCat.of K K) K M (2 * i))
    (mu : {lam : YoungDiagram.BoxDiagram k (n - k) // lam.1.card = i}) :
    singularCohomologyEvenEquiv K M hkn i α mu =
      singularCohomologyCellEquiv K M (2 * i) α ((cellEvenEquiv hkn i).symm mu) := by
  rfl

/-- Whenever `M` is a free `K`-module, `Hᵐ(finiteGrassmannian ℂ k n; K, M)` is a free `K`-module
in every degree `m` (registered as a scoped instance in `TauCeti.finiteGrassmannian`). -/
scoped instance free_singularCohomology (M : ModuleCat.{0} K) [Module.Free K M] (m : ℕ) :
    Module.Free K ((TopCat.of (finiteGrassmannian ℂ k n)).singularCohomology
      (ModuleCat.of K K) K M m) := by
  have := instFiniteCell (k := k) (n := n) m
  let _ : Fintype (cell (univ : Set (finiteGrassmannian ℂ k n)) m) := Fintype.ofFinite _
  exact Module.Free.of_equiv (singularCohomologyCellEquiv (k := k) (n := n) K M m).symm

/-- Whenever `M` is a finitely generated `K`-module, `Hᵐ(finiteGrassmannian ℂ k n; K, M)` is
finitely generated over `K` in every degree `m` (registered as a scoped instance in
`TauCeti.finiteGrassmannian`). -/
scoped instance finite_singularCohomology (M : ModuleCat.{0} K) [Module.Finite K M] (m : ℕ) :
    Module.Finite K ((TopCat.of (finiteGrassmannian ℂ k n)).singularCohomology
      (ModuleCat.of K K) K M m) := by
  have := instFiniteCell (k := k) (n := n) m
  exact Module.Finite.equiv (singularCohomologyCellEquiv (k := k) (n := n) K M m).symm

/-- Over any commutative ring `K` satisfying `StrongRankCondition K` (including every nontrivial
commutative ring and every field), the `K`-finrank of
`Hᵐ(finiteGrassmannian ℂ k n; K, K)` equals
`PaperLib.YoungDiagram.boxPartitionCount (m / 2) k (n - k)` when `k ≤ n` and `m` is even, and `0`
otherwise. -/
theorem finrank_singularCohomology [StrongRankCondition K] (m : ℕ) :
    finrank K ((TopCat.of (finiteGrassmannian ℂ k n)).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) m) =
      if k ≤ n ∧ Even m then PaperLib.YoungDiagram.boxPartitionCount (m / 2) k (n - k) else 0 := by
  have := instFiniteCell (k := k) (n := n) m
  let _ : Fintype (cell (univ : Set (finiteGrassmannian ℂ k n)) m) := Fintype.ofFinite _
  rw [(singularCohomologyCellEquiv (k := k) (n := n) K (ModuleCat.of K K) m).finrank_eq]
  change finrank K (cell (univ : Set (finiteGrassmannian ℂ k n)) m → K) = _
  rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, nat_card_cell_cwComplex]

end SingularCohomologyRing

/-! ### 4. Cellular, cohomological, and homotopy Euler characteristics -/

section EulerCharacteristic

private theorem sum_range_even_div_two (f : ℕ → ℤ) (D : ℕ) :
    ∑ m ∈ Finset.range (2 * D + 1), (if Even m then f (m / 2) else 0) =
      ∑ i ∈ Finset.range (D + 1), f i := by
  induction D with
  | zero => simp
  | succ D ih =>
    have hstep : 2 * (D + 1) + 1 = (2 * D + 1) + 1 + 1 := by omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ f (D + 1)]
    have hodd : ¬ Even (2 * D + 1) := Nat.not_even_iff_odd.2 ⟨D, rfl⟩
    have heven : Even (2 * D + 1 + 1) := ⟨D + 1, by omega⟩
    have hdiv : (2 * D + 1 + 1) / 2 = D + 1 := by omega
    simp only [hodd, heven, hdiv, ↓reduceIte, add_zero]

/-- The cellular Euler characteristic of `cwComplex k n` on `finiteGrassmannian ℂ k n` equals
`(n.choose k : ℤ)` for all `k, n : ℕ`. -/
theorem cwEulerChar_cwComplex (k n : ℕ) :
    (let _ := cwComplex k n; cwEulerChar (univ : Set (finiteGrassmannian ℂ k n))) =
      (n.choose k : ℤ) := by
  let _ := cwComplex k n
  have := finite_cwComplex k n
  by_cases hkn : k ≤ n
  · rw [cwEulerChar_eq_sum_range (C := (univ : Set (finiteGrassmannian ℂ k n)))
      (N := 2 * (k * (n - k)) + 1) fun m hm ↦ isEmpty_cell_of_lt (by omega)]
    have hcongr :
        ∑ m ∈ Finset.range (2 * (k * (n - k)) + 1),
          (-1 : ℤ) ^ m * (Nat.card (cell (univ : Set (finiteGrassmannian ℂ k n)) m) : ℤ) =
        ∑ m ∈ Finset.range (2 * (k * (n - k)) + 1),
          (if Even m then
            (PaperLib.YoungDiagram.boxPartitionCount (m / 2) k (n - k) : ℤ)
          else 0) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [nat_card_cell_cwComplex_of_le hkn]
      by_cases hm : Even m
      · simp [hm, hm.neg_one_pow]
      · simp [hm]
    rw [hcongr,
      sum_range_even_div_two (fun i ↦ (PaperLib.YoungDiagram.boxPartitionCount i k (n - k) : ℤ)),
      ← Nat.cast_sum, PaperLib.YoungDiagram.sum_boxPartitionCount, Nat.add_sub_cancel' hkn]
  · have hnk : n < k := Nat.lt_of_not_ge hkn
    rw [cwEulerChar_eq_sum_range (C := (univ : Set (finiteGrassmannian ℂ k n))) (N := 0)
        fun m _ ↦ isEmpty_cell_of_gt hnk m,
      Finset.sum_range_zero, Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero]

/-- Over any commutative ring `K` satisfying `StrongRankCondition K`, the alternating sum of the
`K`-finranks of `Hᵐ(finiteGrassmannian ℂ k n; K, K)` equals `(n.choose k : ℤ)`. -/
theorem finsum_finrank_singularCohomology (K : Type) [CommRing K] [StrongRankCondition K]
    (k n : ℕ) :
    ∑ᶠ m : ℕ, (-1 : ℤ) ^ m * finrank K
      ((TopCat.of (finiteGrassmannian ℂ k n)).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) m) = (n.choose k : ℤ) := by
  let _ := cwComplex k n
  rw [← cwEulerChar_cwComplex k n, cwEulerChar_def]
  simp_rw [finrank_singularCohomology, nat_card_cell_cwComplex]

/-- The homotopy Euler characteristic of the complex Grassmannian `finiteGrassmannian ℂ k n`
equals `(n.choose k : ℤ)` for all `k, n : ℕ`. -/
theorem eulerChar_complexGrassmannian (k n : ℕ) :
    eulerChar (finiteGrassmannian ℂ k n) = (n.choose k : ℤ) := by
  let _ := cwComplex k n
  have := finite_cwComplex k n
  rw [eulerChar_eq_cwEulerChar (Homeomorph.Set.univ _).symm.toHomotopyEquiv,
    cwEulerChar_cwComplex]

end EulerCharacteristic

end TauCeti.finiteGrassmannian

end
