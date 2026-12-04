/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.QuaternionicProjectiveSpace.CWComplex
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.Topology.ComplexProjectiveSpace.Basic

import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.ComplexProjective

/-!
# Singular Homology, Additive Cohomology, Euler Characteristic, and Rigidity of `HPⁿ`

The classical finite CW structure `TauCeti.QuaternionicProjectiveSpace.cwComplex` on quaternionic
projective space `HPⁿ` (`TauCeti.QuaternionicProjectiveSpace`) has a single cell in each dimension
`0, 4, 8, …, 4n` and no cells in other dimensions. Because no two cells ever sit in adjacent
dimensions, every differential in the cellular chain complex of `HPⁿ` vanishes identically for
coefficients in any abelian category with countable coproducts.

Combining this vanishing with the cellular–singular homology comparison
(`TauCeti.cellularSingularHomologyIsoUniv`), the universal coefficient theorem for spaces with
projective homology (`TopCat.singularKroneckerEquivOfProjectiveHomology`), and homotopy invariance
of the Euler characteristic (`ContinuousMap.HomotopyEquiv.eulerChar_eq`) and singular homology
(`ContinuousMap.HomotopyEquiv.singularHomologyIso`), this module establishes under standard Lean
axioms:

1. **Vanishing cellular differentials and singular homology**: every cellular differential of `HPⁿ`
   is zero (`PaperLib.QuaternionicProjectiveSpace.cellularChainComplex_d_eq_zero`),
   `H₄ᵢ(HPⁿ; R) ≅ R` for `i ≤ n` (`PaperLib.QuaternionicProjectiveSpace.singularHomologyIso`), and
   `Hₖ(HPⁿ; R) = 0` whenever `4 ∤ k` or `4n < k`
   (`PaperLib.QuaternionicProjectiveSpace.isZero_singularHomology_of_not_dvd`,
   `PaperLib.QuaternionicProjectiveSpace.isZero_singularHomology_of_lt`).
2. **Projective homology and additive singular cohomology**: over any commutative ring `k` and
   projective `k`-module `R`, `Hₘ(HPⁿ; R)` is projective in every degree
   (`PaperLib.QuaternionicProjectiveSpace.projective_singularHomology`), the Kronecker map gives
   linear equivalences `H⁴ⁱ(HPⁿ; R, M) ≃ₗ[k] (R ⟶ M)`
   (`PaperLib.QuaternionicProjectiveSpace.singularCohomologyEquiv`) and `H⁴ⁱ(HPⁿ; k, M) ≃ₗ[k] M`
   (`PaperLib.QuaternionicProjectiveSpace.singularCohomologyEquivSelf`) for `i ≤ n`,
   `Hᵐ(HPⁿ; R, M) = 0` for `4 ∤ m` or `4n < m`, and for nontrivial `k` the rank of `Hᵐ(HPⁿ; k, k)`
   is `1` when `4 ∣ m ∧ m ≤ 4n` and `0` otherwise
   (`PaperLib.QuaternionicProjectiveSpace.finrank_singularCohomology`).
3. **Euler characteristic, contractibility, and homotopy rigidity**: the cellular, homotopy, and
   cohomological Euler characteristics of `HPⁿ` all equal `n + 1`
   (`PaperLib.QuaternionicProjectiveSpace.cwEulerChar_cwComplex`,
   `PaperLib.QuaternionicProjectiveSpace.eulerChar_quaternionicProjectiveSpace`,
   `PaperLib.QuaternionicProjectiveSpace.finsum_finrank_singularCohomology`); `HPⁿ` is
   contractible iff `n = 0` (`PaperLib.QuaternionicProjectiveSpace.contractibleSpace_iff`); `HPᵐ`
   and `HPⁿ` are homotopy equivalent iff they are homeomorphic iff `m = n`
   (`PaperLib.QuaternionicProjectiveSpace.nonempty_homotopyEquiv_tfae`); and `HPⁿ` is homotopy
   equivalent or homeomorphic to `CPᵐ` iff `n = 0 ∧ m = 0`
   (`PaperLib.QuaternionicProjectiveSpace.nonempty_homotopyEquiv_complexProjectiveSpace_tfae`).

## Main definitions

- `PaperLib.QuaternionicProjectiveSpace.singularHomologyIso`: canonical isomorphism
  `H₄ᵢ(HPⁿ; R) ≅ R` for `i ≤ n`.
- `PaperLib.QuaternionicProjectiveSpace.projective_singularHomology`: scoped instance showing that
  `Hₘ(HPⁿ; R)` is projective in every degree for projective `R`.
- `PaperLib.QuaternionicProjectiveSpace.singularCohomologyEquiv` and
  `PaperLib.QuaternionicProjectiveSpace.singularCohomologyEquivSelf`: linear equivalences
  `H⁴ⁱ(HPⁿ; R, M) ≃ₗ[k] (R ⟶ M)` and `H⁴ⁱ(HPⁿ; k, M) ≃ₗ[k] M` for `i ≤ n`, with `free_*` and
  `finite_*` scoped instances for `k` and `ℤ` coefficients.
- `PaperLib.QuaternionicProjectiveSpace.homeomorphComplexProjectiveSpaceZero`: canonical
  homeomorphism `HP⁰ ≃ₜ CP⁰`, together with `instContractibleSpaceZero`.

## Main results

- `PaperLib.QuaternionicProjectiveSpace.cellularChainComplex_d_eq_zero`,
  `PaperLib.QuaternionicProjectiveSpace.isZero_singularHomology_of_not_dvd`, and
  `PaperLib.QuaternionicProjectiveSpace.isZero_singularHomology_of_lt`: vanishing cellular
  differentials and vanishing of singular homology outside degrees `4i ≤ 4n`.
- `PaperLib.QuaternionicProjectiveSpace.isZero_singularCohomology_of_not_dvd`,
  `PaperLib.QuaternionicProjectiveSpace.isZero_singularCohomology_of_lt`,
  `PaperLib.QuaternionicProjectiveSpace.finrank_singularCohomology`, and
  `PaperLib.QuaternionicProjectiveSpace.finrank_singularCohomology_int`: vanishing and exact
  Betti-rank formulas for singular cohomology.
- `PaperLib.QuaternionicProjectiveSpace.cwEulerChar_cwComplex`,
  `PaperLib.QuaternionicProjectiveSpace.eulerChar_quaternionicProjectiveSpace`,
  `PaperLib.QuaternionicProjectiveSpace.finsum_finrank_singularCohomology`, and
  `PaperLib.QuaternionicProjectiveSpace.finsum_finrank_singularCohomology_int`: cellular,
  topological, and cohomological Euler characteristic formulas `χ(HPⁿ) = n + 1`.
- `PaperLib.QuaternionicProjectiveSpace.contractibleSpace_iff` and
  `PaperLib.QuaternionicProjectiveSpace.not_contractibleSpace`: sharp contractibility dichotomy.
- `PaperLib.QuaternionicProjectiveSpace.nonempty_homotopyEquiv_tfae`,
  `PaperLib.QuaternionicProjectiveSpace.nonempty_homotopyEquiv_iff`, and
  `PaperLib.QuaternionicProjectiveSpace.nonempty_homeomorph_iff`: homotopy and topological rigidity
  within the quaternionic projective family.
- `PaperLib.QuaternionicProjectiveSpace.nonempty_homotopyEquiv_complexProjectiveSpace_tfae`,
  `PaperLib.QuaternionicProjectiveSpace.nonempty_homotopyEquiv_complexProjectiveSpace_iff`, and
  `PaperLib.QuaternionicProjectiveSpace.nonempty_homeomorph_complexProjectiveSpace_iff`:
  incomparability between quaternionic and complex projective spaces outside dimension zero.

## References

- [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge University Press, Ch. 2–3,
  ISBN 0-521-79540-0, Zbl 1044.55001.
- J. W. Milnor and J. D. Stasheff, *Characteristic Classes* (1974), Annals of Mathematics Studies
  76, Princeton University Press, doi:10.1515/9781400881826, ISBN 0-691-08122-0, Zbl 0298.57008.
- G. E. Bredon, *Topology and Geometry* (1993), Springer-Verlag, New York,
  doi:10.1007/978-1-4757-6848-0.

## Tags

quaternionic projective space, cellular homology, singular homology, singular cohomology,
universal coefficient theorem, Euler characteristic, homotopy rigidity
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module Set Topology Topology.RelCWComplex

universe v u

namespace PaperLib

namespace QuaternionicProjectiveSpace

open TauCeti TauCeti.QuaternionicProjectiveSpace

section SingularHomology

attribute [local instance] cwComplex Abelian.hasFiniteBiproducts

variable {n : ℕ} {A : Type u} [Category.{v} A] [HasCoproducts.{0} A] [Abelian A] (R : A)

/-- The cells of `HPⁿ` in each dimension form a finite type. -/
private instance instFiniteCell (m : ℕ) :
    _root_.Finite (cell (univ : Set (QuaternionicProjectiveSpace n)) m) :=
  have := finite_cwComplex (n := n)
  FiniteType.finite_cell m

/-- In dimensions not divisible by `4`, `HPⁿ` has no cells. -/
private lemma isEmpty_cell_of_not_dvd {k : ℕ} (hk : ¬ 4 ∣ k) :
    IsEmpty (cell (univ : Set (QuaternionicProjectiveSpace n)) k) :=
  Finite.card_eq_zero_iff.1 <| by
    rw [nat_card_cell_cwComplex, ite_eq_right_iff]
    exact fun h ↦ absurd h.1 hk

/-- Above dimension `4n`, `HPⁿ` has no cells. -/
private lemma isEmpty_cell_of_lt {k : ℕ} (hk : 4 * n < k) :
    IsEmpty (cell (univ : Set (QuaternionicProjectiveSpace n)) k) :=
  Finite.card_eq_zero_iff.1 <| by
    rw [nat_card_cell_cwComplex, ite_eq_right_iff]
    exact fun h ↦ absurd h.2 (by omega)

/-- For `i ≤ n`, `HPⁿ` has a unique cell of dimension `4i`. -/
@[instance_reducible]
private def uniqueCell {i : ℕ} (hi : i ≤ n) :
    Unique (cell (univ : Set (QuaternionicProjectiveSpace n)) (4 * i)) :=
  have h := Nat.card_eq_one_iff_unique.1 <| by
    rw [nat_card_cell_cwComplex, ite_eq_left_iff]
    exact fun h ↦ absurd ⟨⟨i, rfl⟩, by omega⟩ h
  { default := h.2.some
    uniq := fun _ ↦ h.1.elim _ _ }

/-- Local shorthand for the cellular chain complex of `HPⁿ` with coefficients in `R`. -/
local notation "K" => cellularChainComplex (univ : Set (QuaternionicProjectiveSpace n)) R

/-- The cellular chain complex of `HPⁿ` vanishes in degrees carrying no cells. -/
private lemma isZero_X_of_isEmpty {k : ℕ}
    [IsEmpty (cell (univ : Set (QuaternionicProjectiveSpace n)) k)] : IsZero ((K).X k) := by
  rw [cellularChainComplex_X]
  exact isZero_cellularChainGroup _ k R

/-- The cellular chain complex of `HPⁿ` vanishes in degrees not divisible by `4`. -/
private lemma isZero_X_of_not_dvd {k : ℕ} (hk : ¬ 4 ∣ k) : IsZero ((K).X k) :=
  have := isEmpty_cell_of_not_dvd (n := n) hk
  isZero_X_of_isEmpty R

/-- Every differential of the cellular chain complex of `HPⁿ` vanishes: since `k` and `k + 1`
cannot both be divisible by `4`, at least one of the two adjacent cellular chain objects is a zero
object. -/
theorem cellularChainComplex_d_eq_zero (j k : ℕ) : (K).d j k = 0 := by
  by_cases hjk : j = k + 1
  · subst hjk
    by_cases hk : 4 ∣ k
    · exact (isZero_X_of_not_dvd R (n := n) (by omega)).eq_of_src _ _
    · exact (isZero_X_of_not_dvd R (n := n) hk).eq_of_tgt _ _
  · exact (K).shape j k fun h ↦ hjk h.symm

/-- The cellular homology of `HPⁿ` in each degree is canonically isomorphic to its cellular chain
object, since all cellular differentials vanish. -/
private def cellularHomologyIsoX (k : ℕ) : (K).homology k ≅ (K).X k :=
  ((K).isoHomologyπ _ k rfl (cellularChainComplex_d_eq_zero R _ k)).symm ≪≫
    (K).iCyclesIso k _ rfl (cellularChainComplex_d_eq_zero R k _)

/-- The singular homology of `HPⁿ` in each degree is canonically isomorphic to its cellular chain
object via `cellularSingularHomologyIsoUniv`. -/
private def singularHomologyIsoX (k : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor A k).obj R).obj
        (TopCat.of (QuaternionicProjectiveSpace n)) ≅ (K).X k :=
  have := finite_cwComplex (n := n)
  (cellularSingularHomologyIsoUniv R k).symm ≪≫ cellularHomologyIsoX R k

/-- For `i ≤ n`, the singular homology `H₄ᵢ(HPⁿ; R)` is canonically isomorphic to `R`, combining
the cellular–singular comparison `TauCeti.cellularSingularHomologyIsoUniv` with the identification
`TauCeti.cellularChainGroupIso` on the unique `4i`-cell. -/
def singularHomologyIso {i : ℕ} (hi : i ≤ n) :
    ((AlgebraicTopology.singularHomologyFunctor A (4 * i)).obj R).obj
        (TopCat.of (QuaternionicProjectiveSpace n)) ≅ R :=
  let _ := uniqueCell hi
  singularHomologyIsoX R (4 * i) ≪≫ eqToIso (cellularChainComplex_X _ R (4 * i)) ≪≫
    cellularChainGroupIso _ R (4 * i) ≪≫ coproductUniqueIso _

/-- In degrees `k` not divisible by `4`, the singular homology `Hₖ(HPⁿ; R)` is a zero object. -/
theorem isZero_singularHomology_of_not_dvd {k : ℕ} (hk : ¬ 4 ∣ k) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor A k).obj R).obj
      (TopCat.of (QuaternionicProjectiveSpace n))) :=
  (isZero_X_of_not_dvd R hk).of_iso (singularHomologyIsoX R k)

/-- Above degree `4n`, the singular homology `Hₖ(HPⁿ; R)` is a zero object. -/
theorem isZero_singularHomology_of_lt {k : ℕ} (hk : 4 * n < k) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor A k).obj R).obj
      (TopCat.of (QuaternionicProjectiveSpace n))) :=
  have := isEmpty_cell_of_lt (n := n) hk
  (isZero_X_of_isEmpty R).of_iso (singularHomologyIsoX R k)

end SingularHomology

section SingularCohomologyProjective

variable {n : ℕ} {k : Type} [CommRing k] (R M : ModuleCat.{0} k) [Module.Projective k R]

/-- With coefficients in a projective `k`-module `R`, the singular homology `Hₘ(HPⁿ; R)` is
projective in every degree `m`: it is isomorphic to `R` in degrees `0, 4, …, 4n` and zero
otherwise. -/
scoped instance projective_singularHomology (m : ℕ) :
    Projective (((singularHomologyFunctor (ModuleCat.{0} k) m).obj R).obj
      (TopCat.of (QuaternionicProjectiveSpace n))) := by
  by_cases hm : 4 ∣ m
  · obtain ⟨i, rfl⟩ := hm
    by_cases hi : i ≤ n
    · exact Projective.of_iso (singularHomologyIso R hi).symm inferInstance
    · exact (isZero_singularHomology_of_lt R (by omega)).projective
  · exact (isZero_singularHomology_of_not_dvd R hm).projective

/-- For a projective `k`-module `R`, any `k`-module `M`, and `i ≤ n`, the Kronecker pairing
identifies `H⁴ⁱ(HPⁿ; R, M)` `k`-linearly with `R ⟶ M` through `singularHomologyIso`. -/
def singularCohomologyEquiv {i : ℕ} (hi : i ≤ n) :
    (TopCat.of (QuaternionicProjectiveSpace n)).singularCohomology R k M (4 * i) ≃ₗ[k] (R ⟶ M) :=
  (TopCat.of (QuaternionicProjectiveSpace n)).singularKroneckerEquivOfProjectiveHomology R M
      (4 * i) ≪≫ₗ
    Linear.homCongr k (singularHomologyIso R hi) (Iso.refl M)

/-- Unfolding formula for `singularCohomologyEquiv` as the composite of
`singularKroneckerEquivOfProjectiveHomology` and `Linear.homCongr`. -/
theorem singularCohomologyEquiv_def {i : ℕ} (hi : i ≤ n) :
    singularCohomologyEquiv R M hi =
      ((TopCat.of (QuaternionicProjectiveSpace n)).singularKroneckerEquivOfProjectiveHomology R M
        (4 * i) ≪≫ₗ Linear.homCongr k (singularHomologyIso R hi) (Iso.refl M)) := by
  rfl

/-- `singularCohomologyEquiv` evaluates a cohomology class via `singularKronecker` precomposed with
the inverse of `singularHomologyIso`. -/
@[simp]
theorem singularCohomologyEquiv_apply {i : ℕ} (hi : i ≤ n)
    (α : (TopCat.of (QuaternionicProjectiveSpace n)).singularCohomology R k M (4 * i)) :
    singularCohomologyEquiv R M hi α =
      (singularHomologyIso R hi).inv ≫
        (TopCat.of (QuaternionicProjectiveSpace n)).singularKronecker k (4 * i) α := by
  simp [singularCohomologyEquiv, Linear.homCongr_apply]

/-- The inverse of `singularCohomologyEquiv` precomposes a homomorphism `f : R ⟶ M` with
`(singularHomologyIso R hi).hom` and applies the inverse Kronecker equivalence. -/
@[simp]
theorem singularCohomologyEquiv_symm_apply {i : ℕ} (hi : i ≤ n) (f : R ⟶ M) :
    (singularCohomologyEquiv R M hi).symm f =
      ((TopCat.of (QuaternionicProjectiveSpace n)).singularKroneckerEquivOfProjectiveHomology R M
        (4 * i)).symm ((singularHomologyIso R hi).hom ≫ f) := by
  simp [singularCohomologyEquiv, Linear.homCongr_symm_apply]

private lemma isZero_singularCohomology_of_isZero_homology {m : ℕ}
    (hH : IsZero (((singularHomologyFunctor (ModuleCat.{0} k) m).obj R).obj
      (TopCat.of (QuaternionicProjectiveSpace n)))) :
    IsZero ((TopCat.of (QuaternionicProjectiveSpace n)).singularCohomology R k M m) := by
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} k) m).obj R).obj
      (TopCat.of (QuaternionicProjectiveSpace n)) ⟶ M) := ⟨hH.eq_of_src⟩
  exact (ModuleCat.isZero_of_subsingleton _).of_iso
    ((TopCat.of (QuaternionicProjectiveSpace n)).singularKroneckerEquivOfProjectiveHomology
      R M m).toModuleIso

/-- In degrees `m` not divisible by `4`, the singular cohomology `Hᵐ(HPⁿ; R, M)` vanishes for every
projective `k`-module `R` and every `k`-module `M`. -/
theorem isZero_singularCohomology_of_not_dvd {m : ℕ} (hm : ¬ 4 ∣ m) :
    IsZero ((TopCat.of (QuaternionicProjectiveSpace n)).singularCohomology R k M m) :=
  isZero_singularCohomology_of_isZero_homology R M (isZero_singularHomology_of_not_dvd R hm)

/-- Above degree `4n`, the singular cohomology `Hᵐ(HPⁿ; R, M)` vanishes for every projective
`k`-module `R` and every `k`-module `M`. -/
theorem isZero_singularCohomology_of_lt {m : ℕ} (hm : 4 * n < m) :
    IsZero ((TopCat.of (QuaternionicProjectiveSpace n)).singularCohomology R k M m) :=
  isZero_singularCohomology_of_isZero_homology R M (isZero_singularHomology_of_lt R hm)

end SingularCohomologyProjective

section SingularCohomologyRing

variable {n : ℕ} (k : Type) [CommRing k]

/-- For `i ≤ n` and any `k`-module `M`, the Kronecker pairing with ring coefficients `k` identifies
`H⁴ⁱ(HPⁿ; k, M)` `k`-linearly with `M`. -/
def singularCohomologyEquivSelf (M : ModuleCat.{0} k) {i : ℕ} (hi : i ≤ n) :
    (TopCat.of (QuaternionicProjectiveSpace n)).singularCohomology (ModuleCat.of k k) k M (4 * i)
      ≃ₗ[k] M :=
  singularCohomologyEquiv (ModuleCat.of k k) M hi ≪≫ₗ ModuleCat.homLinearEquiv ≪≫ₗ
    LinearMap.ringLmapEquivSelf k k M

/-- Unfolding formula for `singularCohomologyEquivSelf`. -/
theorem singularCohomologyEquivSelf_def (M : ModuleCat.{0} k) {i : ℕ} (hi : i ≤ n) :
    singularCohomologyEquivSelf k M hi =
      (singularCohomologyEquiv (ModuleCat.of k k) M hi ≪≫ₗ ModuleCat.homLinearEquiv ≪≫ₗ
        LinearMap.ringLmapEquivSelf k k M) := by
  rfl

/-- `singularCohomologyEquivSelf` evaluates a cohomology class on the homology class corresponding
to `1 : k` under `singularHomologyIso`. -/
@[simp]
theorem singularCohomologyEquivSelf_apply (M : ModuleCat.{0} k) {i : ℕ} (hi : i ≤ n)
    (α : (TopCat.of (QuaternionicProjectiveSpace n)).singularCohomology (ModuleCat.of k k) k M
      (4 * i)) :
    singularCohomologyEquivSelf k M hi α =
      (TopCat.of (QuaternionicProjectiveSpace n)).singularKronecker k (4 * i) α
        ((singularHomologyIso (ModuleCat.of k k) hi).inv (1 : k)) := by
  simp only [singularCohomologyEquivSelf, LinearEquiv.trans_apply, singularCohomologyEquiv_apply,
    LinearMap.ringLmapEquivSelf_apply]
  rw [ModuleCat.homLinearEquiv_apply]
  exact ModuleCat.comp_apply _ _ _

/-- The inverse of `singularCohomologyEquivSelf` sends `x : M` to the cohomology class corresponding
under `singularCohomologyEquiv` to scalar multiplication by `x` on `k`. -/
@[simp]
theorem singularCohomologyEquivSelf_symm_apply (M : ModuleCat.{0} k) {i : ℕ} (hi : i ≤ n)
    (x : M) :
    (singularCohomologyEquivSelf k M hi).symm x =
      (singularCohomologyEquiv (ModuleCat.of k k) M hi).symm
        (ModuleCat.ofHom ((LinearMap.ringLmapEquivSelf k k M).symm x)) := by
  rfl

private lemma subsingleton_singularCohomology (M : ModuleCat.{0} k) {m : ℕ}
    (hm : ¬ (4 ∣ m ∧ m ≤ 4 * n)) :
    Subsingleton ((TopCat.of (QuaternionicProjectiveSpace n)).singularCohomology
      (ModuleCat.of k k) k M m) := by
  rw [not_and_or, not_le] at hm
  exact ModuleCat.subsingleton_of_isZero <| hm.elim
    (isZero_singularCohomology_of_not_dvd (n := n) (ModuleCat.of k k) M)
    (isZero_singularCohomology_of_lt (n := n) (ModuleCat.of k k) M)

/-- Whenever `M` is a free `k`-module, `Hᵐ(HPⁿ; k, M)` is a free `k`-module in every degree `m`. -/
scoped instance free_singularCohomology (M : ModuleCat.{0} k) [Module.Free k M] (m : ℕ) :
    Module.Free k ((TopCat.of (QuaternionicProjectiveSpace n)).singularCohomology
      (ModuleCat.of k k) k M m) := by
  by_cases hm : 4 ∣ m ∧ m ≤ 4 * n
  · obtain ⟨⟨i, rfl⟩, hle⟩ := hm
    exact Module.Free.of_equiv (singularCohomologyEquivSelf k M (n := n) (i := i) (by omega)).symm
  · have := subsingleton_singularCohomology k M hm
    infer_instance

/-- Whenever `M` is a finitely generated `k`-module, `Hᵐ(HPⁿ; k, M)` is finitely generated in every
degree `m`. -/
scoped instance finite_singularCohomology (M : ModuleCat.{0} k) [Module.Finite k M] (m : ℕ) :
    Module.Finite k ((TopCat.of (QuaternionicProjectiveSpace n)).singularCohomology
      (ModuleCat.of k k) k M m) := by
  by_cases hm : 4 ∣ m ∧ m ≤ 4 * n
  · obtain ⟨⟨i, rfl⟩, hle⟩ := hm
    exact Module.Finite.equiv (singularCohomologyEquivSelf k M (n := n) (i := i) (by omega)).symm
  · have := subsingleton_singularCohomology k M hm
    infer_instance

/-- Over a nontrivial commutative ring `k`, `Hᵐ(HPⁿ; k, k)` is free of rank `1` when `4 ∣ m` and
`m ≤ 4n`, and zero of rank `0` otherwise. -/
theorem finrank_singularCohomology [Nontrivial k] (m : ℕ) :
    finrank k ((TopCat.of (QuaternionicProjectiveSpace n)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) m) = if 4 ∣ m ∧ m ≤ 4 * n then 1 else 0 := by
  split_ifs with h
  · obtain ⟨⟨i, rfl⟩, hm⟩ := h
    rw [(singularCohomologyEquivSelf k (ModuleCat.of k k) (n := n) (i := i) (by omega)).finrank_eq]
    exact finrank_self k
  · have := subsingleton_singularCohomology k (ModuleCat.of k k) h
    exact finrank_zero_of_subsingleton

private lemma preadditiveIntLinear_eq_instLinear :
    @CategoryTheory.Linear.preadditiveIntLinear (ModuleCat.{0} ℤ) _ _ =
      @ModuleCat.instLinear ℤ _ := by
  cases (@CategoryTheory.Linear.preadditiveIntLinear (ModuleCat.{0} ℤ) _ _)
  cases (@ModuleCat.instLinear ℤ _)
  congr
  funext X Y
  exact Subsingleton.elim _ _

/-- Whenever `M` is a free `ℤ`-module, integral singular cohomology `Hᵐ(HPⁿ; ℤ, M)` is a free
`ℤ`-module in every degree `m`. -/
scoped instance free_singularCohomology_int (M : ModuleCat.{0} ℤ) [Module.Free ℤ M] (m : ℕ) :
    Module.Free ℤ ((TopCat.of (QuaternionicProjectiveSpace n)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ M m) := by
  rw [preadditiveIntLinear_eq_instLinear]
  exact free_singularCohomology ℤ M m

/-- Whenever `M` is a finitely generated `ℤ`-module, integral singular cohomology `Hᵐ(HPⁿ; ℤ, M)`
is finitely generated in every degree `m`. -/
scoped instance finite_singularCohomology_int (M : ModuleCat.{0} ℤ) [Module.Finite ℤ M] (m : ℕ) :
    Module.Finite ℤ ((TopCat.of (QuaternionicProjectiveSpace n)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ M m) := by
  rw [preadditiveIntLinear_eq_instLinear]
  exact finite_singularCohomology ℤ M m

/-- Integral singular cohomology `Hᵐ(HPⁿ; ℤ, ℤ)` has rank `1` when `4 ∣ m` and `m ≤ 4n`, and rank
`0` otherwise. -/
theorem finrank_singularCohomology_int (m : ℕ) :
    finrank ℤ ((TopCat.of (QuaternionicProjectiveSpace n)).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) m) = if 4 ∣ m ∧ m ≤ 4 * n then 1 else 0 := by
  rw [preadditiveIntLinear_eq_instLinear]
  exact finrank_singularCohomology ℤ m

end SingularCohomologyRing

private lemma sum_range_four_dvd (N : ℕ) :
    ∑ m ∈ Finset.range (4 * N + 1), (if 4 ∣ m then (1 : ℤ) else 0) = N + 1 := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one]
    simp
  | succ N ih =>
    have hN : 4 * (N + 1) + 1 = 4 * N + 1 + 1 + 1 + 1 + 1 := by ring
    rw [hN, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h1 : ¬ 4 ∣ 4 * N + 1 := by omega
    have h2 : ¬ 4 ∣ 4 * N + 1 + 1 := by omega
    have h3 : ¬ 4 ∣ 4 * N + 1 + 1 + 1 := by omega
    have h4 : 4 ∣ 4 * N + 1 + 1 + 1 + 1 := ⟨N + 1, by ring⟩
    simp only [h1, h2, h3, h4, ↓reduceIte, add_zero]
    push_cast
    ring

/-- The CW structure `cwComplex n` on `HPⁿ`, having one cell in each dimension `0, 4, …, 4n` and no
other cells, has cellular Euler characteristic `n + 1`. -/
theorem cwEulerChar_cwComplex {n : ℕ} :
    (let _ := cwComplex n; cwEulerChar (univ : Set (QuaternionicProjectiveSpace n))) = n + 1 := by
  let _ := cwComplex n
  have := finite_cwComplex (n := n)
  rw [cwEulerChar_eq_sum_range (C := (univ : Set (QuaternionicProjectiveSpace n))) (N := 4 * n + 1)
      fun m hm ↦
      (Nat.card_eq_zero.1 (by rw [nat_card_cell_cwComplex, ite_eq_right (by omega)])).resolve_right
        (not_infinite_iff_finite.2 (FiniteType.finite_cell m)), ← sum_range_four_dvd n]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ 4 * n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  rw [nat_card_cell_cwComplex]
  by_cases hd : 4 ∣ m
  · obtain ⟨i, rfl⟩ := hd
    have he : Even (4 * i) := ⟨2 * i, by ring⟩
    simp [hle, he.neg_one_pow]
  · simp [hd]

/-- Over any nontrivial commutative ring `k`, the alternating sum of the `k`-ranks of
`Hᵐ(HPⁿ; k, k)` equals `n + 1`. -/
theorem finsum_finrank_singularCohomology {n : ℕ} (k : Type) [CommRing k] [Nontrivial k] :
    ∑ᶠ m : ℕ, (-1 : ℤ) ^ m * finrank k
      ((TopCat.of (QuaternionicProjectiveSpace n)).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) m) = n + 1 := by
  let _ := cwComplex n
  rw [← cwEulerChar_cwComplex, cwEulerChar_def]
  simp_rw [finrank_singularCohomology, nat_card_cell_cwComplex]

/-- The alternating sum of the `ℤ`-ranks of integral singular cohomology `Hᵐ(HPⁿ; ℤ, ℤ)` equals
`n + 1`. -/
theorem finsum_finrank_singularCohomology_int (n : ℕ) :
    ∑ᶠ m : ℕ, (-1 : ℤ) ^ m * finrank ℤ
      ((TopCat.of (QuaternionicProjectiveSpace n)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) m) = n + 1 := by
  rw [preadditiveIntLinear_eq_instLinear]
  exact finsum_finrank_singularCohomology ℤ

/-- Quaternionic projective space `HPⁿ` has Euler characteristic `χ(HPⁿ) = n + 1`. -/
theorem eulerChar_quaternionicProjectiveSpace (n : ℕ) :
    eulerChar (QuaternionicProjectiveSpace n) = n + 1 := by
  let _ := cwComplex n
  have := finite_cwComplex (n := n)
  rw [eulerChar_eq_cwEulerChar (Homeomorph.Set.univ _).symm.toHomotopyEquiv, cwEulerChar_cwComplex]

/-- Quaternionic projective `0`-space `HP⁰` is contractible as a nonempty subsingleton space. -/
scoped instance instContractibleSpaceZero : ContractibleSpace (QuaternionicProjectiveSpace 0) :=
  inferInstance

/-- Quaternionic projective space `HPⁿ` is contractible if and only if `n = 0`. -/
theorem contractibleSpace_iff (n : ℕ) :
    ContractibleSpace (QuaternionicProjectiveSpace n) ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hchi : eulerChar (QuaternionicProjectiveSpace n) = 1 := eulerChar_of_contractibleSpace
    rw [eulerChar_quaternionicProjectiveSpace] at hchi
    omega
  · rintro rfl
    exact instContractibleSpaceZero

/-- For `n ≠ 0`, quaternionic projective space `HPⁿ` is not contractible. -/
theorem not_contractibleSpace (n : ℕ) [NeZero n] :
    ¬ ContractibleSpace (QuaternionicProjectiveSpace n) := by
  rw [contractibleSpace_iff]
  exact NeZero.ne n

/-- **Homotopy and topological rigidity of quaternionic projective spaces**: for `m, n : ℕ`, the
following are equivalent:
1. `HPᵐ` and `HPⁿ` are homotopy equivalent;
2. `HPᵐ` and `HPⁿ` are homeomorphic;
3. `m = n`. -/
theorem nonempty_homotopyEquiv_tfae (m n : ℕ) :
    List.TFAE
      [Nonempty (ContinuousMap.HomotopyEquiv (QuaternionicProjectiveSpace m)
          (QuaternionicProjectiveSpace n)),
        Nonempty (QuaternionicProjectiveSpace m ≃ₜ QuaternionicProjectiveSpace n),
        m = n] := by
  tfae_have 3 → 2 := by
    rintro rfl
    exact ⟨Homeomorph.refl _⟩
  tfae_have 2 → 1 := fun ⟨e⟩ ↦ ⟨e.toHomotopyEquiv⟩
  tfae_have 1 → 3 := by
    rintro ⟨e⟩
    have hchi := e.eulerChar_eq
    rw [eulerChar_quaternionicProjectiveSpace, eulerChar_quaternionicProjectiveSpace] at hchi
    omega
  tfae_finish

/-- Two quaternionic projective spaces `HPᵐ` and `HPⁿ` are homotopy equivalent iff `m = n`. -/
theorem nonempty_homotopyEquiv_iff (m n : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv (QuaternionicProjectiveSpace m)
      (QuaternionicProjectiveSpace n)) ↔ m = n :=
  (nonempty_homotopyEquiv_tfae m n).out 1 3

/-- Two quaternionic projective spaces `HPᵐ` and `HPⁿ` are homeomorphic iff `m = n`. -/
theorem nonempty_homeomorph_iff (m n : ℕ) :
    Nonempty (QuaternionicProjectiveSpace m ≃ₜ QuaternionicProjectiveSpace n) ↔ m = n :=
  (nonempty_homotopyEquiv_tfae m n).out 2 3

/-- The unique homeomorphism `HP⁰ ≃ₜ CP⁰` between the singleton projective `0`-spaces, sending
every point of `HP⁰` to `[e₀] ∈ CP⁰` and every point of `CP⁰` to `[e₀] ∈ HP⁰`. -/
def homeomorphComplexProjectiveSpaceZero :
    QuaternionicProjectiveSpace 0 ≃ₜ ComplexProjectiveSpace 0 where
  toFun _ := ComplexProjectiveSpace.mk 0 ⟨EuclideanSpace.single 0 1, by simp⟩
  invFun _ := mk 0 ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- Unfolding formula for `homeomorphComplexProjectiveSpaceZero`. -/
theorem homeomorphComplexProjectiveSpaceZero_def :
    homeomorphComplexProjectiveSpaceZero =
      { toFun := fun _ ↦ ComplexProjectiveSpace.mk 0 ⟨EuclideanSpace.single 0 1, by simp⟩
        invFun := fun _ ↦ mk 0 ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const } := by
  rfl

/-- `homeomorphComplexProjectiveSpaceZero` sends every point of `HP⁰` to `[e₀] ∈ CP⁰`. -/
@[simp, grind =]
theorem homeomorphComplexProjectiveSpaceZero_apply (x : QuaternionicProjectiveSpace 0) :
    homeomorphComplexProjectiveSpaceZero x =
      ComplexProjectiveSpace.mk 0 ⟨EuclideanSpace.single 0 1, by simp⟩ := by
  rfl

/-- The inverse of `homeomorphComplexProjectiveSpaceZero` sends every point of `CP⁰` to
`[e₀] ∈ HP⁰`. -/
@[simp, grind =]
theorem homeomorphComplexProjectiveSpaceZero_symm_apply (y : ComplexProjectiveSpace 0) :
    homeomorphComplexProjectiveSpaceZero.symm y =
      mk 0 ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩ := by
  rfl

/-- **Incomparability of quaternionic and complex projective spaces**: for `n, m : ℕ`, the
following are equivalent:
1. `HPⁿ` is homotopy equivalent to `CPᵐ`;
2. `HPⁿ` is homeomorphic to `CPᵐ`;
3. `n = 0 ∧ m = 0`. -/
theorem nonempty_homotopyEquiv_complexProjectiveSpace_tfae (n m : ℕ) :
    List.TFAE
      [Nonempty (ContinuousMap.HomotopyEquiv (QuaternionicProjectiveSpace n)
          (ComplexProjectiveSpace m)),
        Nonempty (QuaternionicProjectiveSpace n ≃ₜ ComplexProjectiveSpace m),
        n = 0 ∧ m = 0] := by
  tfae_have 3 → 2 := by
    rintro ⟨rfl, rfl⟩
    exact ⟨homeomorphComplexProjectiveSpaceZero⟩
  tfae_have 2 → 1 := fun ⟨e⟩ ↦ ⟨e.toHomotopyEquiv⟩
  tfae_have 1 → 3 := by
    rintro ⟨e⟩
    have hchi := e.eulerChar_eq
    rw [eulerChar_quaternionicProjectiveSpace, eulerChar_complexProjectiveSpace] at hchi
    have hnm : n = m := by omega
    by_cases hm : m = 0
    · exact ⟨hnm.trans hm, hm⟩
    · have hm1 : 1 ≤ m := by omega
      have hiso : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
            (TopCat.of (QuaternionicProjectiveSpace n)) ≅ ModuleCat.of ℤ ℤ :=
        e.singularHomologyIso (ModuleCat.of ℤ ℤ) 2 ≪≫
          ComplexProjectiveSpace.singularHomologyIso (ModuleCat.of ℤ ℤ) (i := 1) hm1
      have hzero : IsZero (ModuleCat.of ℤ ℤ) :=
        (isZero_singularHomology_of_not_dvd (n := n) (ModuleCat.of ℤ ℤ) (k := 2)
          (by decide)).of_iso hiso.symm
      have : Subsingleton (ModuleCat.of ℤ ℤ) := ModuleCat.subsingleton_of_isZero hzero
      exact absurd (Subsingleton.elim (0 : ModuleCat.of ℤ ℤ) (1 : ModuleCat.of ℤ ℤ)) zero_ne_one
  tfae_finish

/-- `HPⁿ` is homotopy equivalent to `CPᵐ` if and only if `n = 0 ∧ m = 0`. -/
theorem nonempty_homotopyEquiv_complexProjectiveSpace_iff (n m : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv (QuaternionicProjectiveSpace n)
      (ComplexProjectiveSpace m)) ↔ n = 0 ∧ m = 0 :=
  (nonempty_homotopyEquiv_complexProjectiveSpace_tfae n m).out 1 3

/-- `HPⁿ` is homeomorphic to `CPᵐ` if and only if `n = 0 ∧ m = 0`. -/
theorem nonempty_homeomorph_complexProjectiveSpace_iff (n m : ℕ) :
    Nonempty (QuaternionicProjectiveSpace n ≃ₜ ComplexProjectiveSpace m) ↔ n = 0 ∧ m = 0 :=
  (nonempty_homotopyEquiv_complexProjectiveSpace_tfae n m).out 2 3

end QuaternionicProjectiveSpace

end PaperLib

end
