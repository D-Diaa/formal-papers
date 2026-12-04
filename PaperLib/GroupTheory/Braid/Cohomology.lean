module

public import PaperLib.AlgebraicTopology.ConfigurationSpace.GrassmannianClassifying
public import PaperLib.GroupTheory.Braid.ArtinRepresentation
public import PaperLib.GroupTheory.Braid.SalvettiComplex
public import PaperLib.GroupTheory.Braid.SurfaceBraid.ConfigurationBraid
public import PaperLib.Meta.Megatheorem
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology

import PaperLib.AlgebraicTopology.Cohomology.ElementaryAbelian
import PaperLib.GroupTheory.Braid.GarsideTwist
import PaperLib.GroupTheory.Braid.Linearity
import PaperLib.GroupTheory.Braid.SalvettiCohomology
import PaperLib.GroupTheory.Braid.SalvettiModTwo
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Order.Lattice
import TauCeti.AlgebraicTopology.ClassifyingSpace.Circle.Basic
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.AlgebraicTopology.EilenbergMacLane.Covering
import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv

/-!
# Cohomology of Artin Braid Groups, Dyadic Power Partitions, and Planar Configuration Spaces

This module develops the topological cross-sections, low-degree and two-strand cohomology, dyadic
power multiset combinatorics, and classical published structure theorems of Fadell–Neuwirth,
Fox–Neuwirth, Arnol'd, and Fuks on the integral and mod-$2$ cohomology of Artin's braid groups
`TauCeti.BraidGroup n` and planar unordered configuration spaces:

1. **Euclidean Fadell–Neuwirth cross-section** (proved under standard Lean axioms):
   - `PaperLib.Topology.OrderedConfigurationSpace.euclideanCrossSection` and
     `PaperLib.Topology.OrderedConfigurationSpace.forgetLast_comp_euclideanCrossSection`: for every
     dimension $d \ge 1$ and $n \in \mathbb{N}$, placing an $(n + 1)$-st particle strictly beyond
     the maximum first coordinate defines a continuous cross-section of the coordinate-forgetting
     projection $\mathrm{F}(\mathbb{R}^d, n + 1) \to \mathrm{F}(\mathbb{R}^d, n)$.
2. **Low-degree and low-strand classifying-space cohomology of $\mathcal{B}_n$** (proved under
   standard Lean axioms):
   - `PaperLib.BraidGroup.classifyingCohomologyZeroLinearEquiv`: $H^0(\mathrm{B}\mathcal{B}_n; R)
     \simeq_R R$ for all $n \in \mathbb{N}$.
   - `PaperLib.BraidGroup.isZero_classifyingCohomology_of_le_one`: $H^i(\mathrm{B}\mathcal{B}_n; R)
     = 0$ for all $n \le 1$ and $i \ge 1$ (establishing in particular $H^1(\mathrm{B}\mathcal{B}_1;
     \mathbb{Z}) = 0 \not\cong \mathbb{Z}$).
   - `PaperLib.BraidGroup.classifyingCohomologyOneLinearEquiv`: $H^1(\mathrm{B}\mathcal{B}_n; R)
     \simeq_R R$ for all $n \ge 2$ via conjugacy of elementary Artin generators and splitting of the
     Artin exponent sum.
   - `PaperLib.BraidGroup.isZero_twoClassifyingCohomology_of_two_le`: identifying $\mathrm{B}
     \mathcal{B}_2 \simeq \mathrm{B}\mathbb{Z} \simeq_h S^1$ proves $H^i(\mathrm{B}\mathcal{B}_2; R)
     = 0$ for all $i \ge 2$, and yields `not_nonempty_two_one_cohomology_equiv_zero_one` witnessing
     failure of naive stability $H^i(\mathcal{B}_n; \mathbb{Z}) \cong H^i(\mathcal{B}_{2i-2};
     \mathbb{Z})$ at $(n, i) = (2, 1)$.
3. **Dyadic power multisets versus sets** (proved under standard Lean axioms):
   - `PaperLib.Nat.dyadicPowerMultisets` and `PaperLib.Nat.dyadicPowerSets`: finite enumerations
     of size-$r$ multisets versus sets of nonnegative integers summing under $i \mapsto 2^i$ to
     $n$, with universal membership characterizations, single-part characterization
     `#(dyadicPowerMultisets n 1) ≠ 0 ↔ ∃ m, n = 2 ^ m`, and explicit discrepancy witness at
     $(n, r) = (2, 2)$ where `#(dyadicPowerMultisets 2 2) = 1 ≠ 0 = #(dyadicPowerSets 2 2)`.
4. **Top Stiefel–Whitney vanishing** (proved under standard Lean axioms):
   - `PaperLib.Topology.UnorderedConfigurationSpace.fuks_topStiefelWhitney_plane_eq_zero`: the
     permutation representation on $\mathbb{R}^n$ splits off the trivial diagonal line for $n \ge
     1$, so $\xi_{\mathbb{R}^2, n} \cong \underline{\mathbb{R}} \oplus \xi_{\mathrm{red}}$ has
     $w_n(\xi_{\mathbb{R}^2, n}) = 0$ for every natural Stiefel–Whitney class family.
5. **Derived structure theorems and published pillar**:
   - `PaperLib.Topology.UnorderedConfigurationSpace.fadell_neuwirth_plane_ordered_aspherical`,
     `PaperLib.Topology.UnorderedConfigurationSpace.fadell_neuwirth_plane_ordered_fundamentalGroup`,
     and `PaperLib.Topology.UnorderedConfigurationSpace.fox_neuwirth_plane_unordered_homotopyEquiv`:
     derived from `PaperLib.Topology.SurfaceBraidGroup.fox_neuwirth_disk_classifying_homotopyEquiv`
     via radial homotopy equivalence $C_n(\mathbb{R}^2) \simeq_h C_n(D^2)$ and covering-space
     asphericity.
   - `PaperLib.BraidGroup.arnold_finite_braidClassifyingCohomology`,
     `PaperLib.BraidGroup.arnold_isZero_braidClassifyingCohomology_of_le`,
     `PaperLib.BraidGroup.arnold_bijective_singularCohomologyMap_castSucc_two_mul`, and
     `PaperLib.BraidGroup.arnold_braidClassifyingCohomology_stability`: Arnol'd (1970) finiteness,
     vanishing, odd-to-even repetition, and sharp stability for $H^i(\mathrm{B}\mathcal{B}_n;
     \mathbb{Z})$, derived from `PaperLib.BraidGroup.salvetti_cohomology_equiv` and the algebraic
     Salvetti complex theorems in `PaperLib.GroupTheory.Braid.SalvettiCohomology`.
   - `PaperLib.Topology.UnorderedConfigurationSpace.fuks_adjoin_stiefelWhitney_plane_eq_top`
     (published pillar, Fuks 1970) and derived corollaries `adjoin_stiefelWhitney_plane_eq_top` and
     `fuks_veroneseClassifying_modTwo_surjective`.
   - `PaperLib.BraidGroup.fuks_modTwo_cohomology_finrank`,
     `PaperLib.BraidGroup.fuks_modTwo_cohomology_castSucc_surjective`, and
     `PaperLib.BraidGroup.fuks_modTwo_cohomology_castSucc_bijective_of_even`: Fuks (1970) dyadic
     multiset dimension formula, stabilization surjectivity, even-$n$ bijectivity, and derived
     top-degree power-of-two criterion, derived from `PaperLib.BraidGroup.salvetti_cohomology_equiv`
     and `PaperLib.GroupTheory.Braid.SalvettiModTwo` / `SalvettiCohomology`.

## Main definitions

- `PaperLib.Topology.OrderedConfigurationSpace.euclideanCrossSection`
- `PaperLib.BraidGroup.braidClassifyingCohomology`
- `PaperLib.BraidGroup.classifyingCohomologyZeroLinearEquiv`
- `PaperLib.BraidGroup.classifyingCohomologyOneLinearEquiv`
- `PaperLib.Nat.boundedMultisets`
- `PaperLib.Nat.dyadicPowerMultisets`
- `PaperLib.Nat.dyadicPowerSets`

## Main results

- `PaperLib.Topology.OrderedConfigurationSpace.forgetLast_comp_euclideanCrossSection`
- `PaperLib.BraidGroup.isZero_classifyingCohomology_of_le_one`
- `PaperLib.BraidGroup.isZero_twoClassifyingCohomology_of_two_le`
- `PaperLib.BraidGroup.not_nonempty_one_cohomology_one_equiv_int`
- `PaperLib.BraidGroup.not_nonempty_two_one_cohomology_equiv_zero_one`
- `PaperLib.Nat.mem_dyadicPowerMultisets_iff`
- `PaperLib.Nat.mem_dyadicPowerSets_iff`
- `PaperLib.Nat.card_dyadicPowerMultisets_one_ne_zero_iff`
- `PaperLib.Nat.card_dyadicPowerMultisets_two_two`
- `PaperLib.Nat.card_dyadicPowerSets_two_two`
- `PaperLib.Nat.card_dyadicPowerSets_zero_two`
- `PaperLib.Topology.UnorderedConfigurationSpace.fadell_neuwirth_plane_ordered_aspherical`
- `PaperLib.Topology.UnorderedConfigurationSpace.fadell_neuwirth_plane_ordered_fundamentalGroup`
- `PaperLib.Topology.UnorderedConfigurationSpace.fox_neuwirth_plane_unordered_homotopyEquiv`
- `PaperLib.Topology.UnorderedConfigurationSpace.fadell_neuwirth_plane_aspherical_braid`
- `PaperLib.Topology.UnorderedConfigurationSpace.planeSingularCohomologyRingEquivBraid`
- `PaperLib.Topology.UnorderedConfigurationSpace.fuks_veroneseClassifying_modTwo_surjective`
- `PaperLib.Topology.UnorderedConfigurationSpace.fuks_topStiefelWhitney_plane_eq_zero`
- `PaperLib.Topology.UnorderedConfigurationSpace.fuks_adjoin_stiefelWhitney_plane_eq_top`
- `PaperLib.Topology.UnorderedConfigurationSpace.adjoin_stiefelWhitney_plane_eq_top`
- `PaperLib.BraidGroup.salvetti_cohomology_equiv`
- `PaperLib.BraidGroup.salvetti_cohomology_equiv_of_le_one`
- `PaperLib.BraidGroup.salvetti_cohomology_equiv_two`
- `PaperLib.BraidGroup.arnold_finite_braidClassifyingCohomology`
- `PaperLib.BraidGroup.arnold_isZero_braidClassifyingCohomology_of_le`
- `PaperLib.BraidGroup.arnold_bijective_singularCohomologyMap_castSucc_two_mul`
- `PaperLib.BraidGroup.arnold_braidClassifyingCohomology_stability`
- `PaperLib.BraidGroup.arnold_integral_cohomology_finiteness_stability`
- `PaperLib.BraidGroup.fuks_modTwo_cohomology_finrank`
- `PaperLib.BraidGroup.fuks_modTwo_cohomology_castSucc_surjective`
- `PaperLib.BraidGroup.fuks_modTwo_cohomology_castSucc_bijective_of_even`
- `PaperLib.BraidGroup.fuks_modTwo_cohomology_finrank_and_stabilization`
- `PaperLib.BraidGroup.nontrivial_modTwoCohomology_pred_iff_powerOfTwo`

## References

- E. Fadell and L. Neuwirth, "Configuration spaces", *Math. Scand.* **10** (1962), 111–118.
- R. Fox and L. Neuwirth, "The braid groups", *Math. Scand.* **10** (1962), 119–126.
- V. I. Arnol'd, "On some topological invariants of algebraic functions" (Russian),
  *Trudy Moskov. Mat. Obshch.* **21** (1970), 27–46; English transl., *Trans. Moscow Math. Soc.*
  **21** (1970), 30–52.
- D. B. Fuks, "Cohomology of the braid group mod 2", *Funktsional. Anal. i Prilozhen.* **4**
  (1970), no. 2, 62–73.
- M. Salvetti, "The homotopy type of Artin groups", *Math. Res. Lett.* **1** (1994), no. 5,
  565–577.
- C. De Concini and M. Salvetti, "Cohomology of Artin groups", *Math. Res. Lett.* **3** (1996),
  no. 2, 293–297.
- C. De Concini, C. Procesi, and M. Salvetti, "Arithmetic properties of the cohomology of braid
  groups", *Topology* **40** (2001), no. 4, 739–751.
-/

public section

noncomputable section

universe u

open AlgebraicTopology CategoryTheory Limits Topology TauCeti

namespace PaperLib

/-! ### 1. Euclidean Fadell–Neuwirth Continuous Cross-Section -/

namespace Topology.OrderedConfigurationSpace

private def euclideanCrossSectionMax {d m : ℕ} (hd : 1 ≤ d)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin (m + 1))) :
    ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 1) ↦ p k ⟨0, hd⟩

private def euclideanCrossSectionNewPt {d m : ℕ} (hd : 1 ≤ d)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  (euclideanCrossSectionMax hd p + 1) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)

private lemma continuous_euclideanCrossSectionNewPt {d m : ℕ} (hd : 1 ≤ d) :
    Continuous (euclideanCrossSectionNewPt (m := m) hd) := by
  have hcont_max : Continuous (euclideanCrossSectionMax (m := m) hd) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
      (continuous_apply (⟨0, hd⟩ : Fin d)).comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_eval k))
  exact (hcont_max.add continuous_const).smul continuous_const

private lemma euclideanCrossSectionNewPt_zero {d m : ℕ} (hd : 1 ≤ d)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin (m + 1))) :
    euclideanCrossSectionNewPt hd p ⟨0, hd⟩ = euclideanCrossSectionMax hd p + 1 := by
  simp [euclideanCrossSectionNewPt]

/-- Explicit continuous cross-section of the last-coordinate forgetting map
`forgetCoord (Fin.last n) : OrderedConfigurationSpace (ℝ^d) (Fin (n + 1)) →
OrderedConfigurationSpace (ℝ^d) (Fin n)` for $d \ge 1$, placing the new point strictly to the right
of all existing first coordinates. -/
def euclideanCrossSection {d : ℕ} (hd : 1 ≤ d) :
    ∀ n : ℕ,
      C(OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n),
        OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin (n + 1)))
  | 0 =>
    { toFun := fun _ ↦ ⟨fun _ ↦ 0, fun i j _ ↦ Fin.ext (by omega)⟩
      continuous_toFun := continuous_const }
  | m + 1 =>
    { toFun := fun p ↦
        ⟨Fin.lastCases (euclideanCrossSectionNewPt hd p) (fun k ↦ p k), by
          intro a b
          refine Fin.lastCases ?_ (fun ja ↦ ?_) a
          · refine Fin.lastCases (fun _ ↦ rfl) (fun jb h ↦ ?_) b
            exfalso
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
            have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
            rw [euclideanCrossSectionNewPt_zero] at hcoord
            have hle : p jb ⟨0, hd⟩ ≤ euclideanCrossSectionMax hd p :=
              Finset.le_sup' (fun k : Fin (m + 1) ↦ p k ⟨0, hd⟩) (Finset.mem_univ jb)
            linarith
          · refine Fin.lastCases (fun h ↦ ?_) (fun jb h ↦ ?_) b
            · exfalso
              simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
              have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
              rw [euclideanCrossSectionNewPt_zero] at hcoord
              have hle : p ja ⟨0, hd⟩ ≤ euclideanCrossSectionMax hd p :=
                Finset.le_sup' (fun k : Fin (m + 1) ↦ p k ⟨0, hd⟩) (Finset.mem_univ ja)
              linarith
            · simp only [Fin.lastCases_castSucc] at h
              exact congrArg Fin.castSucc (p.injective h)⟩
      continuous_toFun := by
        rw [continuous_iff]
        intro idx
        cases idx using Fin.lastCases with
        | last =>
          exact (continuous_euclideanCrossSectionNewPt hd).congr fun z ↦
            (@Fin.lastCases_last (m + 1) (fun _ ↦ EuclideanSpace ℝ (Fin d))
              (euclideanCrossSectionNewPt hd z) (fun k ↦ z k)).symm
        | cast k =>
          exact (continuous_eval k).congr fun z ↦
            (@Fin.lastCases_castSucc (m + 1) (fun _ ↦ EuclideanSpace ℝ (Fin d))
              (euclideanCrossSectionNewPt hd z) (fun j ↦ z j) k).symm }

/-- At $n = 0$, `euclideanCrossSection hd 0` sends the unique empty configuration to the origin. -/
@[simp]
theorem euclideanCrossSection_zero_apply {d : ℕ} (hd : 1 ≤ d)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin 0))
    (i : Fin 1) :
    euclideanCrossSection hd 0 p i = 0 := by
  rfl

/-- On existing indices `k.castSucc`, `euclideanCrossSection hd (m + 1)` preserves `p k`. -/
@[simp]
theorem euclideanCrossSection_succ_castSucc {d m : ℕ} (hd : 1 ≤ d)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin (m + 1)))
    (k : Fin (m + 1)) :
    euclideanCrossSection hd (m + 1) p k.castSucc = p k := by
  exact @Fin.lastCases_castSucc (m + 1) (fun _ ↦ EuclideanSpace ℝ (Fin d))
    (euclideanCrossSectionNewPt hd p) (fun j ↦ p j) k

/-- On `Fin.last (m + 1)`, `euclideanCrossSection hd (m + 1)` places the new particle one unit
beyond the supremum of existing first coordinates along the first basis vector. -/
theorem euclideanCrossSection_succ_last {d m : ℕ} (hd : 1 ≤ d)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin (m + 1))) :
    euclideanCrossSection hd (m + 1) p (Fin.last (m + 1)) =
      (Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (m + 1) ↦ p k ⟨0, hd⟩) + 1) •
        EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := by
  exact @Fin.lastCases_last (m + 1) (fun _ ↦ EuclideanSpace ℝ (Fin d))
    (euclideanCrossSectionNewPt hd p) (fun j ↦ p j)

/-- Explicit coordinate formula for `euclideanCrossSection hd (m + 1)`. -/
theorem euclideanCrossSection_apply {d m : ℕ} (hd : 1 ≤ d)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin (m + 1)))
    (idx : Fin (m + 2)) :
    euclideanCrossSection hd (m + 1) p idx =
      Fin.lastCases
        ((Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (m + 1) ↦ p k ⟨0, hd⟩) + 1) •
          EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))
        (fun k ↦ p k) idx := by
  rfl

/-- `euclideanCrossSection hd n` is a right inverse to `forgetCoord (Fin.last n)`. -/
@[simp]
theorem forgetLast_comp_euclideanCrossSection {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (_root_.Topology.OrderedConfigurationSpace.forgetCoord
          (X := EuclideanSpace ℝ (Fin d)) (Fin.last n)).comp
        (euclideanCrossSection hd n) =
      ContinuousMap.id _ := by
  refine ContinuousMap.ext fun p ↦ OrderedConfigurationSpace.ext fun k ↦ ?_
  cases n with
  | zero => exact k.elim0
  | succ m =>
    change euclideanCrossSection hd (m + 1) p ((Fin.last (m + 1)).succAbove k) = p k
    rw [Fin.succAbove_last]
    exact euclideanCrossSection_succ_castSucc hd p k

end Topology.OrderedConfigurationSpace

/-! ### 2. Low-Degree and Two-Strand Cohomology of `TauCeti.BraidGroup n` -/

namespace BraidGroup

/-- Abbreviates degree-`i` singular cohomology of `classifyingSpace (TauCeti.BraidGroup n)` with
trivial coefficients in a commutative ring `R`. -/
abbrev braidClassifyingCohomology (R : Type u) [CommRing R] (n i : ℕ) : ModuleCat.{u} R :=
  (TopCat.of (classifyingSpace (TauCeti.BraidGroup n))).singularCohomology
    (ModuleCat.of R R) R (ModuleCat.of R R) i

/-- For every commutative ring `R` and every `n : ℕ`, $H^0(\mathrm{B}\mathcal{B}_n; R) \simeq_R R$.
-/
def classifyingCohomologyZeroLinearEquiv (R : Type) [CommRing R] (n : ℕ) :
    braidClassifyingCohomology R n 0 ≃ₗ[R] R :=
  (classifyingSpaceSingularCohomologyIsoGroupCohomology R (TauCeti.BraidGroup n) R 0).toLinearEquiv
    ≪≫ₗ (groupCohomology.H0IsoOfIsTrivial (Rep.trivial R (TauCeti.BraidGroup n) R)).toLinearEquiv

/-- Explicit action of `classifyingCohomologyZeroLinearEquiv`. -/
theorem classifyingCohomologyZeroLinearEquiv_apply (R : Type) [CommRing R] (n : ℕ)
    (x : braidClassifyingCohomology R n 0) :
    classifyingCohomologyZeroLinearEquiv R n x =
      (groupCohomology.H0IsoOfIsTrivial (Rep.trivial R (TauCeti.BraidGroup n) R)).hom
        ((classifyingSpaceSingularCohomologyIsoGroupCohomology
          R (TauCeti.BraidGroup n) R 0).hom x) := by
  rfl

/-- For `n ≤ 1`, `TauCeti.BraidGroup n` is subsingleton, so
`classifyingSpace (TauCeti.BraidGroup n)` is contractible and its positive-degree singular
cohomology vanishes over every commutative ring `R`. -/
theorem isZero_classifyingCohomology_of_le_one (R : Type) [CommRing R] {n : ℕ} (hn : n ≤ 1)
    {i : ℕ} (hi : 1 ≤ i) :
    IsZero (braidClassifyingCohomology R n i) := by
  have : Subsingleton (TauCeti.BraidGroup n) := TauCeti.BraidGroup.subsingleton_of_le_one hn
  have : ContractibleSpace (classifyingSpace (TauCeti.BraidGroup n)) :=
    AlgebraicTopology.instContractibleSpaceClassifyingSpaceOfSubsingleton (TauCeti.BraidGroup n)
  exact isZero_singularCohomology_of_contractibleSpace _ _ _ _ (_root_.Nat.ne_of_gt hi)

private def additiveHomBraidLinearEquiv (R : Type) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (Additive (TauCeti.BraidGroup n) →+ R) ≃ₗ[R] R where
  toFun f := f (Additive.ofMul (TauCeti.BraidGroup.sigma (n := n) ⟨0, by omega⟩))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r :=
    { toFun := fun b ↦
        Multiplicative.toAdd
          (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) (Additive.toMul b)) • r
      map_zero' := by simp
      map_add' := fun a b ↦ by
        change Multiplicative.toAdd
            (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))
              (Additive.toMul a * Additive.toMul b)) • r = _
        rw [map_mul, toAdd_mul, add_zsmul] }
  left_inv f := by
    apply AddMonoidHom.toMultiplicative.injective
    refine TauCeti.BraidGroup.hom_ext fun i ↦ Multiplicative.toAdd.injective ?_
    change Multiplicative.toAdd
        (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) (TauCeti.BraidGroup.sigma i)) •
        f (Additive.ofMul (TauCeti.BraidGroup.sigma (n := n) ⟨0, by omega⟩)) =
      f (Additive.ofMul (TauCeti.BraidGroup.sigma i))
    rw [TauCeti.BraidGroup.exponentSum_sigma, toAdd_ofAdd, one_zsmul]
    obtain ⟨c, hc⟩ :=
      isConj_iff.mp (TauCeti.BraidGroup.isConj_sigma (n := n) ⟨0, by omega⟩ i)
    rw [← hc]
    have hmul1 :
        Additive.ofMul (c * TauCeti.BraidGroup.sigma (n := n) ⟨0, by omega⟩ * c⁻¹) =
          Additive.ofMul c +
            Additive.ofMul (TauCeti.BraidGroup.sigma (n := n) ⟨0, by omega⟩) -
            Additive.ofMul c := by
      rw [sub_eq_add_neg, ← ofMul_inv, ← ofMul_mul, ← ofMul_mul]
    rw [hmul1, map_sub, map_add]
    abel
  right_inv r := by
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul]
    rw [TauCeti.BraidGroup.exponentSum_sigma, toAdd_ofAdd, one_zsmul]

/-- For every commutative ring `R` and every `n ≥ 2`,
$H^1(\mathrm{B}\mathcal{B}_n; R) \simeq_R R$. -/
def classifyingCohomologyOneLinearEquiv (R : Type) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    braidClassifyingCohomology R n 1 ≃ₗ[R] R :=
  (classifyingSpaceSingularCohomologyIsoGroupCohomology
      R (TauCeti.BraidGroup n) R 1).toLinearEquiv
    ≪≫ₗ (groupCohomology.H1IsoOfIsTrivial
      (Rep.trivial R (TauCeti.BraidGroup n) R)).toLinearEquiv
    ≪≫ₗ additiveHomBraidLinearEquiv R hn

/-- `classifyingCohomologyOneLinearEquiv R hn` evaluates the group-$H^1$ cocycle at the first
Artin generator $\sigma_0$. -/
theorem classifyingCohomologyOneLinearEquiv_apply (R : Type) [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (x : braidClassifyingCohomology R n 1) :
    classifyingCohomologyOneLinearEquiv R hn x =
      (groupCohomology.H1IsoOfIsTrivial (Rep.trivial R (TauCeti.BraidGroup n) R)).hom
        ((classifyingSpaceSingularCohomologyIsoGroupCohomology
          R (TauCeti.BraidGroup n) R 1).hom x)
        (Additive.ofMul (TauCeti.BraidGroup.sigma (n := n) ⟨0, by omega⟩)) := by
  rfl

/-- On `2` strands, `TauCeti.BraidGroup 2 ≃* Multiplicative ℤ` and `Circle ≃ₕ classifyingSpace
(Multiplicative ℤ)` identify `classifyingSpace (TauCeti.BraidGroup 2)` up to homotopy equivalence
with `TopCat.sphere 1`, proving $H^i(\mathrm{B}\mathcal{B}_2; R) = 0$ for every $i \ge 2$. -/
theorem isZero_twoClassifyingCohomology_of_two_le (R : Type) [CommRing R] {i : ℕ} (hi : 2 ≤ i) :
    IsZero (braidClassifyingCohomology R 2 i) := by
  let φ : TauCeti.BraidGroup 2 →* Multiplicative ℤ := TauCeti.BraidGroup.twoMulEquiv.toMonoidHom
  let ψ : Multiplicative ℤ →* TauCeti.BraidGroup 2 :=
    TauCeti.BraidGroup.twoMulEquiv.symm.toMonoidHom
  let fTop : TopCat.of (classifyingSpace (TauCeti.BraidGroup 2)) ⟶
      TopCat.of (classifyingSpace (Multiplicative ℤ)) :=
    TopCat.ofHom φ.classifyingSpaceMap
  let gTop : TopCat.of (classifyingSpace (Multiplicative ℤ)) ⟶
      TopCat.of (classifyingSpace (TauCeti.BraidGroup 2)) :=
    TopCat.ofHom ψ.classifyingSpaceMap
  have hfg : fTop ≫ gTop = 𝟙 _ := by
    rw [← TopCat.ofHom_comp, ← MonoidHom.classifyingSpaceMap_comp]
    have hcomp : ψ.comp φ = MonoidHom.id _ :=
      MonoidHom.ext fun x ↦ TauCeti.BraidGroup.twoMulEquiv.symm_apply_apply x
    rw [hcomp, MonoidHom.classifyingSpaceMap_id]
    rfl
  have hgf : gTop ≫ fTop = 𝟙 _ := by
    rw [← TopCat.ofHom_comp, ← MonoidHom.classifyingSpaceMap_comp]
    have hcomp : φ.comp ψ = MonoidHom.id _ :=
      MonoidHom.ext fun x ↦ TauCeti.BraidGroup.twoMulEquiv.apply_symm_apply x
    rw [hcomp, MonoidHom.classifyingSpaceMap_id]
    rfl
  let isoBZ : braidClassifyingCohomology R 2 i ≅
      (TopCat.of (classifyingSpace (Multiplicative ℤ))).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) i :=
    { hom := TopCat.singularCohomologyMap gTop i
      inv := TopCat.singularCohomologyMap fTop i
      hom_inv_id := by
        rw [← TopCat.singularCohomologyMap_comp, hfg, TopCat.singularCohomologyMap_id]
      inv_hom_id := by
        rw [← TopCat.singularCohomologyMap_comp, hgf, TopCat.singularCohomologyMap_id] }
  let heq := circleHomotopyEquivClassifyingSpace
  let cTo : TopCat.of Circle ⟶ TopCat.of (classifyingSpace (Multiplicative ℤ)) :=
    TopCat.ofHom heq.toFun
  let cInv : TopCat.of (classifyingSpace (Multiplicative ℤ)) ⟶ TopCat.of Circle :=
    TopCat.ofHom heq.invFun
  obtain ⟨Hl⟩ := heq.left_inv
  obtain ⟨Hr⟩ := heq.right_inv
  let isoCircle :
      (TopCat.of (classifyingSpace (Multiplicative ℤ))).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) i ≅
      (TopCat.of Circle).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) i :=
    { hom := TopCat.singularCohomologyMap cTo i
      inv := TopCat.singularCohomologyMap cInv i
      hom_inv_id := by
        rw [← TopCat.singularCohomologyMap_comp]
        exact (TopCat.Homotopy.congr_singularCohomologyMap Hr _ R _ i).trans
          (TopCat.singularCohomologyMap_id _ i)
      inv_hom_id := by
        rw [← TopCat.singularCohomologyMap_comp]
        exact (TopCat.Homotopy.congr_singularCohomologyMap Hl _ R _ i).trans
          (TopCat.singularCohomologyMap_id _ i) }
  let sphereToCircle : TopCat.sphere.{0} 1 ≅ TopCat.of Circle :=
    sphereOneIsoCircle.{0} ≪≫ TopCat.isoOfHomeo Homeomorph.ulift
  let isoSphere :
      (TopCat.of Circle).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) i ≅
      (TopCat.sphere.{0} 1).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) i :=
    { hom := TopCat.singularCohomologyMap sphereToCircle.hom i
      inv := TopCat.singularCohomologyMap sphereToCircle.inv i
      hom_inv_id := by
        rw [← TopCat.singularCohomologyMap_comp, sphereToCircle.inv_hom_id,
          TopCat.singularCohomologyMap_id]
      inv_hom_id := by
        rw [← TopCat.singularCohomologyMap_comp, sphereToCircle.hom_inv_id,
          TopCat.singularCohomologyMap_id] }
  have hzSphere :
      IsZero ((TopCat.sphere.{0} 1).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) i) :=
    by
      obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
      exact isZero_singularCohomology_topCatSphere_of_ne R (ModuleCat.of R R) 1 q (by omega)
  exact hzSphere.of_iso (isoBZ ≪≫ isoCircle ≪≫ isoSphere)

/-- Boundary counterexample at $n = 1$: $H^1(\mathrm{B}\mathcal{B}_1; \mathbb{Z})$ is NOT
isomorphic to $\mathbb{Z}$. -/
theorem not_nonempty_one_cohomology_one_equiv_int :
    ¬ Nonempty ((braidClassifyingCohomology ℤ 1 1 : Type) ≃+ ℤ) := by
  rintro ⟨e⟩
  have hz := isZero_classifyingCohomology_of_le_one ℤ (le_refl 1) (le_refl 1)
  have hsub : Subsingleton (braidClassifyingCohomology ℤ 1 1 : Type) :=
    ModuleCat.subsingleton_of_isZero hz
  exact zero_ne_one (e.symm.injective (hsub.elim (e.symm 0) (e.symm 1)))

/-- Boundary counterexample at $(n, i) = (2, 1)$: $H^1(\mathrm{B}\mathcal{B}_2; \mathbb{Z}) \cong
\mathbb{Z}$ is NOT isomorphic to $H^1(\mathrm{B}\mathcal{B}_{2 \cdot 1 - 2}; \mathbb{Z}) =
H^1(\mathrm{B}\mathcal{B}_0; \mathbb{Z}) = 0$. -/
theorem not_nonempty_two_one_cohomology_equiv_zero_one :
    ¬ Nonempty ((braidClassifyingCohomology ℤ 2 1 : Type) ≃+
      (braidClassifyingCohomology ℤ 0 1 : Type)) := by
  rintro ⟨e⟩
  have hz := isZero_classifyingCohomology_of_le_one ℤ (_root_.Nat.zero_le 1) (le_refl 1)
  have hsub0 : Subsingleton (braidClassifyingCohomology ℤ 0 1 : Type) :=
    ModuleCat.subsingleton_of_isZero hz
  let eInt := (classifyingCohomologyOneLinearEquiv ℤ (le_refl 2)).toAddEquiv
  have hsubZ : Subsingleton ℤ := (eInt.symm.trans e).subsingleton
  exact zero_ne_one (hsubZ.elim (0 : ℤ) 1)

end BraidGroup

/-! ### 3. Dyadic Power Multisets versus Dyadic Power Sets -/

namespace Nat

/-- Auxiliary finite set of all multisets of natural numbers of cardinality `r` with entries
strictly below `B`. -/
def boundedMultisets (B : ℕ) : ℕ → Finset (Multiset ℕ)
  | 0 => {0}
  | r + 1 =>
    (boundedMultisets B r).biUnion fun m ↦
      (Finset.range B).image fun i ↦ i ::ₘ m

/-- Membership characterization for `PaperLib.Nat.boundedMultisets`: `m ∈ boundedMultisets B r`
if and only if `m.card = r` and every element of `m` is strictly less than `B`. -/
theorem mem_boundedMultisets_iff (B : ℕ) :
    ∀ {r : ℕ} {m : Multiset ℕ},
      m ∈ boundedMultisets B r ↔ m.card = r ∧ ∀ i ∈ m, i < B
  | 0, m => by
    simp only [boundedMultisets, Finset.mem_singleton, Multiset.card_eq_zero]
    exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun h ↦ h.1⟩
  | r + 1, m => by
    simp only [boundedMultisets, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨m', hm', i, hi, rfl⟩
      obtain ⟨hcard, hlt⟩ := (mem_boundedMultisets_iff B).mp hm'
      refine ⟨by simp [hcard], fun j hj ↦ ?_⟩
      rcases Multiset.mem_cons.mp hj with rfl | hj'
      · exact hi
      · exact hlt j hj'
    · rintro ⟨hcard, hlt⟩
      have hm0 : m ≠ 0 := by
        intro h
        simp [h] at hcard
      obtain ⟨i, hi_mem⟩ := Multiset.exists_mem_of_ne_zero hm0
      have hm_eq : i ::ₘ m.erase i = m := Multiset.cons_erase hi_mem
      rw [← hm_eq] at hcard hlt
      simp only [Multiset.card_cons, _root_.Nat.add_right_cancel_iff] at hcard
      refine ⟨m.erase i, (mem_boundedMultisets_iff B).mpr
        ⟨hcard, fun j hj ↦ hlt j (Multiset.mem_cons_of_mem hj)⟩,
        i, hlt i (Multiset.mem_cons_self i (m.erase i)), hm_eq⟩

/-- Finite set of all representations of $n \in \mathbb{N}$ as a sum of $r$ powers of $2$, modeled
as multisets $m$ of $r$ nonnegative integers satisfying $\sum_{i \in m} 2^i = n$. -/
def dyadicPowerMultisets (n r : ℕ) : Finset (Multiset ℕ) :=
  (boundedMultisets n r).filter fun m ↦ (m.map (2 ^ ·)).sum = n

/-- Universal characterization of `PaperLib.Nat.dyadicPowerMultisets`: no artificial upper bound on
entries is needed because $i < 2^i \le \sum_{j \in m} 2^j = n$. -/
theorem mem_dyadicPowerMultisets_iff {n r : ℕ} {m : Multiset ℕ} :
    m ∈ dyadicPowerMultisets n r ↔ m.card = r ∧ (m.map (2 ^ ·)).sum = n := by
  simp only [dyadicPowerMultisets, Finset.mem_filter, mem_boundedMultisets_iff]
  refine ⟨fun ⟨⟨hc, _⟩, hs⟩ ↦ ⟨hc, hs⟩, fun ⟨hc, hs⟩ ↦ ⟨⟨hc, fun i hi ↦ ?_⟩, hs⟩⟩
  have hmem : 2 ^ i ∈ m.map (2 ^ ·) := Multiset.mem_map_of_mem (2 ^ ·) hi
  have hle : 2 ^ i ≤ (m.map (2 ^ ·)).sum :=
    Multiset.single_le_sum (fun _ _ ↦ _root_.Nat.zero_le _) _ hmem
  exact _root_.Nat.lt_two_pow_self.trans_le (hle.trans_eq hs)

/-- Finite set of all representations of $n \in \mathbb{N}$ as a sum of $r$ *distinct* powers of
$2$, modeled as `Finset ℕ` subsets $s$ of cardinality $r$ satisfying $\sum_{i \in s} 2^i = n$. -/
def dyadicPowerSets (n r : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range n).powersetCard r).filter fun s ↦ (∑ i ∈ s, 2 ^ i) = n

/-- Universal characterization of `PaperLib.Nat.dyadicPowerSets`. -/
theorem mem_dyadicPowerSets_iff {n r : ℕ} {s : Finset ℕ} :
    s ∈ dyadicPowerSets n r ↔ s.card = r ∧ (∑ i ∈ s, 2 ^ i) = n := by
  simp only [dyadicPowerSets, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
    Finset.mem_range]
  refine ⟨fun ⟨⟨_, hc⟩, hs⟩ ↦ ⟨hc, hs⟩, fun ⟨hc, hs⟩ ↦ ⟨⟨fun i hi ↦ ?_, hc⟩, hs⟩⟩
  have hle : 2 ^ i ≤ ∑ j ∈ s, 2 ^ j :=
    Finset.single_le_sum (fun _ _ ↦ _root_.Nat.zero_le _) hi
  exact _root_.Nat.lt_two_pow_self.trans_le (hle.trans_eq hs)

/-- At $r = 1$, a representation of $n \ge 1$ as a single power of $2$ exists if and only if
$n = 2^m$ for some $m \in \mathbb{N}$. -/
theorem card_dyadicPowerMultisets_one_ne_zero_iff (n : ℕ) :
    (dyadicPowerMultisets n 1).card ≠ 0 ↔ ∃ m : ℕ, n = 2 ^ m := by
  rw [Finset.card_ne_zero, Finset.Nonempty]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨hc, hsum⟩ := mem_dyadicPowerMultisets_iff.mp hs
    obtain ⟨m, rfl⟩ := Multiset.card_eq_one.mp hc
    exact ⟨m, by simpa using hsum.symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨{m}, mem_dyadicPowerMultisets_iff.mpr ⟨by simp, by simp⟩⟩

/-- Multiset count at $(n, r) = (2, 2)$: $2 = 2^0 + 2^0$ is the unique $2$-part dyadic multiset
representation of $2$. -/
theorem card_dyadicPowerMultisets_two_two :
    (dyadicPowerMultisets 2 2).card = 1 := by
  decide

/-- Set count at $(n, r) = (2, 2)$: there is NO set of $2$ distinct powers of $2$ summing to $2$,
witnessing the multiset-versus-set discrepancy in Fuks's Betti formula at $(n, k) = (2, 0)$. -/
theorem card_dyadicPowerSets_two_two :
    (dyadicPowerSets 2 2).card = 0 := by
  decide

/-- Literal-sum set count at $(n, r) = (0, 2)$: there is also NO set of $2$ nonnegative integers
with $2^{i_1} + 2^{i_2} = 0$. -/
theorem card_dyadicPowerSets_zero_two :
    (dyadicPowerSets 0 2).card = 0 := by
  decide

end Nat

/-! ### 4. Planar Configuration Spaces and Braid Group Cohomology -/

namespace Topology.UnorderedConfigurationSpace

private def stdDiskConfig (n : ℕ) :
    PaperLib.Topology.OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n) :=
  PaperLib.Topology.OrderedConfigurationSpace.orderedRadialRetract n
    ⟨fun i ↦ (i : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ), fun i j hij ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      simp only [PiLp.smul_apply, smul_eq_mul] at h0
      have hs : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by
        simp [EuclideanSpace.single]
      rw [hs, mul_one, mul_one] at h0
      exact Fin.ext (Nat.cast_injective h0)⟩

/-- **Fox–Neuwirth Classifying-Space Theorem (1962)**: for every $n \in \mathbb{N}$, the planar
unordered configuration space $\mathrm{F}(\mathbb{R}^2, n)/\mathfrak{S}_n$ is homotopy equivalent
to Milnor's classifying space $\mathrm{B}\mathcal{B}_n$ of Artin's braid group $\mathcal{B}_n$.

Citation: R. Fox and L. Neuwirth, "The braid groups", *Math. Scand.* **10** (1962), 119–126,
Main Theorem (Section 2). -/
@[megatheorem_corollary]
theorem fox_neuwirth_plane_unordered_homotopyEquiv (n : ℕ) :
    Nonempty
      (ContinuousMap.HomotopyEquiv
        (PaperLib.Topology.UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n))
        (classifyingSpace (TauCeti.BraidGroup n))) := by
  obtain ⟨e, _, _⟩ :=
    PaperLib.Topology.SurfaceBraidGroup.fox_neuwirth_disk_classifying_homotopyEquiv n
      (stdDiskConfig n)
  exact ⟨(PaperLib.Topology.UnorderedConfigurationSpace.euclideanTwoHomotopyEquivDisk n).trans e⟩

/-- **Fadell–Neuwirth Theorem (1962)**: for every $n \in \mathbb{N}$, the planar ordered
configuration space $\mathrm{F}(\mathbb{R}^2, n)$ is aspherical.

Citation: E. Fadell and L. Neuwirth, "Configuration spaces", *Math. Scand.* **10** (1962),
111–118, Theorem 1 and Corollary 2.2. -/
@[megatheorem_corollary]
theorem fadell_neuwirth_plane_ordered_aspherical (n : ℕ)
    (p₀ : PaperLib.Topology.OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) :
    IsAspherical
      (PaperLib.Topology.OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) p₀ := by
  obtain ⟨he⟩ := fox_neuwirth_plane_unordered_homotopyEquiv n
  have hBG : IsAspherical (classifyingSpace (TauCeti.BraidGroup n))
      (classifyingSpaceBasepoint (TauCeti.BraidGroup n)) :=
    (isEilenbergMacLaneSpaceOne_classifyingSpace (TauCeti.BraidGroup n)).isAspherical
  have hunord : IsAspherical
      (PaperLib.Topology.UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n))
      (PaperLib.Topology.UnorderedConfigurationSpace.mk p₀) :=
    hBG.of_homotopyEquiv he.symm _
  have hDiskPC := _root_.Topology.isSurfaceWithBoundary_compactClosedDisk2
  have _ : PathConnectedSpace
      (PaperLib.Topology.OrderedConfigurationSpace
        _root_.Topology.CompactClosedDisk2 (Fin n)) :=
    hDiskPC.pathConnectedSpace_orderedConfigurationSpace (Fin n)
  let hOrdEquiv := PaperLib.Topology.OrderedConfigurationSpace.euclideanTwoHomotopyEquivDisk n
  have _ : PathConnectedSpace
      (PaperLib.Topology.OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) :=
    hOrdEquiv.symm.pathConnectedSpace
  exact (PaperLib.Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk
      (X := EuclideanSpace ℝ (Fin 2)) (I := Fin n)).isCoveringMap.isAspherical_totalSpace rfl
    hunord

/-- **Fadell–Neuwirth / Fox–Neuwirth Fundamental Group Theorem (1962)**: for every
$n \in \mathbb{N}$, the fundamental group $\pi_1(\mathrm{F}(\mathbb{R}^2, n), p_0)$ is isomorphic
to Artin's pure braid group $\mathcal{P}_n$.

Citation: E. Fadell and L. Neuwirth, "Configuration spaces", *Math. Scand.* **10** (1962),
111–118; R. Fox and L. Neuwirth, "The braid groups", *Math. Scand.* **10** (1962), 119–126. -/
@[megatheorem_corollary]
theorem fadell_neuwirth_plane_ordered_fundamentalGroup (n : ℕ)
    (p₀ : PaperLib.Topology.OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) :
    Nonempty
      (FundamentalGroup
        (PaperLib.Topology.OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) p₀ ≃*
        TauCeti.BraidGroup.pureSubgroup n) :=
  ⟨PaperLib.Topology.SurfacePureBraidGroup.euclideanTwoPureBraidMulEquiv n p₀⟩

/-- Combined Fadell–Neuwirth & Fox–Neuwirth planar $K(\pi, 1)$ theorem derived from the three
theorems above. -/
@[megatheorem_corollary]
theorem fadell_neuwirth_plane_aspherical_braid (n : ℕ) :
    (∀ p₀ : PaperLib.Topology.OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n),
      IsAspherical
          (PaperLib.Topology.OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n))
          p₀ ∧
        Nonempty
          (FundamentalGroup
              (PaperLib.Topology.OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n))
              p₀ ≃*
            TauCeti.BraidGroup.pureSubgroup n)) ∧
    Nonempty
      (ContinuousMap.HomotopyEquiv
        (PaperLib.Topology.UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n))
        (classifyingSpace (TauCeti.BraidGroup n))) :=
  ⟨fun p₀ ↦ ⟨fadell_neuwirth_plane_ordered_aspherical n p₀,
      fadell_neuwirth_plane_ordered_fundamentalGroup n p₀⟩,
    fox_neuwirth_plane_unordered_homotopyEquiv n⟩

/-- Induced graded singular cohomology $K$-algebra isomorphism
$H^*(\mathrm{B}\mathcal{B}_n; K) \simeq_{\mathrm{alg}}
H^*(\mathrm{F}(\mathbb{R}^2, n)/\mathfrak{S}_n; K)$ over every commutative ring $K$. -/
@[megatheorem_corollary]
theorem planeSingularCohomologyRingEquivBraid (K : Type) [CommRing K] (n : ℕ) :
    Nonempty
      ((TopCat.of (classifyingSpace (TauCeti.BraidGroup n))).SingularCohomologyRing K ≃ₐ[K]
        (TopCat.of
          (PaperLib.Topology.UnorderedConfigurationSpace
            (EuclideanSpace ℝ (Fin 2)) (Fin n))).SingularCohomologyRing
          K) := by
  obtain ⟨heq⟩ := fox_neuwirth_plane_unordered_homotopyEquiv n
  exact ⟨TopCat.singularCohomologyRingEquivOfHomotopyEquiv K heq⟩

private def extendZeroHead {m : ℕ} (w : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases 0 w

private def reducedPermCLM (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w j ↦
        extendZeroHead w (σ⁻¹ j.succ) - extendZeroHead w (σ⁻¹ 0)
      map_add' := fun u v ↦ by
        funext j
        have hadd : ∀ i : Fin (m + 1),
            extendZeroHead (u + v) i = extendZeroHead u i + extendZeroHead v i := by
          intro i; cases i using Fin.cases <;> simp [extendZeroHead]
        simp only [Pi.add_apply, hadd]
        ring
      map_smul' := fun r w ↦ by
        funext j
        have hsmul : ∀ i : Fin (m + 1),
            extendZeroHead (r • w) i = r * extendZeroHead w i := by
          intro i; cases i using Fin.cases <;> simp [extendZeroHead]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hsmul]
        ring }

private theorem extendZeroHead_reducedPermCLM {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (w : Fin m → ℝ) (i : Fin (m + 1)) :
    extendZeroHead (reducedPermCLM m σ w) i =
      extendZeroHead w (σ⁻¹ i) - extendZeroHead w (σ⁻¹ 0) := by
  cases i using Fin.cases with
  | zero => simp [extendZeroHead]
  | succ j => rfl

private theorem reducedPermCLM_one (m : ℕ) :
    reducedPermCLM m 1 = ContinuousLinearMap.id ℝ (Fin m → ℝ) := by
  ext w j
  simp [reducedPermCLM, extendZeroHead]

private theorem reducedPermCLM_mul (m : ℕ) (σ τ : Equiv.Perm (Fin (m + 1))) :
    reducedPermCLM m (σ * τ) = (reducedPermCLM m σ).comp (reducedPermCLM m τ) := by
  ext w j
  change extendZeroHead w ((σ * τ)⁻¹ j.succ) - extendZeroHead w ((σ * τ)⁻¹ 0) =
    extendZeroHead (reducedPermCLM m τ w) (σ⁻¹ j.succ) -
      extendZeroHead (reducedPermCLM m τ w) (σ⁻¹ 0)
  rw [extendZeroHead_reducedPermCLM, extendZeroHead_reducedPermCLM, mul_inv_rev]
  simp only [Equiv.Perm.mul_apply]
  ring

private def reducedPermRep (m : ℕ) :
    Equiv.Perm (Fin (m + 1)) →* ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ))ˣ where
  toFun σ :=
    { val := reducedPermCLM m σ
      inv := reducedPermCLM m σ⁻¹
      val_inv := by
        change (reducedPermCLM m σ).comp (reducedPermCLM m σ⁻¹) = ContinuousLinearMap.id ℝ _
        rw [← reducedPermCLM_mul, mul_inv_cancel, reducedPermCLM_one]
      inv_val := by
        change (reducedPermCLM m σ⁻¹).comp (reducedPermCLM m σ) = ContinuousLinearMap.id ℝ _
        rw [← reducedPermCLM_mul, inv_mul_cancel, reducedPermCLM_one] }
  map_one' := Units.ext (reducedPermCLM_one m)
  map_mul' σ τ := Units.ext (reducedPermCLM_mul m σ τ)

private def permSplitEquiv (m : ℕ) : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (1 + m) → ℝ) :=
  (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (fun _ : Fin 1 ↦ ∑ i : Fin (m + 1), v i, fun j : Fin m ↦ v j.succ - v 0)
      invFun := fun p i ↦
        let v0 : ℝ := (p.1 0 - ∑ j : Fin m, p.2 j) / (m + 1 : ℝ)
        v0 + extendZeroHead p.2 i
      map_add' := fun u v ↦ by
        ext
        · simp [Finset.sum_add_distrib]
        · simp; ring
      map_smul' := fun r v ↦ by
        ext
        · simp [Finset.mul_sum]
        · simp; ring
      left_inv := fun v ↦ by
        funext i
        have hm0 : (m + 1 : ℝ) ≠ 0 := by positivity
        have hsum : (∑ j : Fin m, (v j.succ - v 0)) =
            (∑ k : Fin (m + 1), v k) - (m + 1 : ℝ) * v 0 := by
          rw [Fin.sum_univ_succ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
        have hv0 : ((∑ k : Fin (m + 1), v k) - ∑ j : Fin m, (v j.succ - v 0)) / (m + 1 : ℝ) =
            v 0 := by
          rw [hsum]
          field_simp [hm0]
          ring
        dsimp only
        rw [hv0]
        cases i using Fin.cases <;> simp [extendZeroHead]
      right_inv := fun ⟨s, w⟩ ↦ by
        have hm0 : (m + 1 : ℝ) ≠ 0 := by positivity
        ext i
        · have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          dsimp only
          rw [Fin.sum_univ_succ]
          simp only [extendZeroHead, Fin.cases_zero, Fin.cases_succ, add_zero,
            Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          field_simp [hm0]
          ring
        · dsimp only
          simp [extendZeroHead] }).trans (TauCeti.splitCoords (𝕜 := ℝ) 1 m).symm

private theorem permSplitEquiv_intertwines (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    (permSplitEquiv m).toContinuousLinearMap.comp (Bundle.permRep ℝ (m + 1) σ).val =
      (Bundle.repDirectSum (1 : Equiv.Perm (Fin (m + 1)) →*
          ((Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))ˣ) (reducedPermRep m) σ).val.comp
        (permSplitEquiv m).toContinuousLinearMap := by
  ext v : 1
  apply (TauCeti.splitCoords (𝕜 := ℝ) 1 m).injective
  simp only [ContinuousLinearMap.comp_apply, Bundle.val_repDirectSum,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.coe_prodMap', Prod.map_apply']
  have hsplit : ∀ x : Fin (m + 1) → ℝ,
      TauCeti.splitCoords (𝕜 := ℝ) 1 m (permSplitEquiv m x) =
        (fun _ : Fin 1 ↦ ∑ i : Fin (m + 1), x i, fun j : Fin m ↦ x j.succ - x 0) := by
    intro x
    simp [permSplitEquiv]
  rw [hsplit, hsplit]
  refine Prod.ext (funext fun _ ↦ ?_) (funext fun j ↦ ?_)
  · dsimp only
    simp only [MonoidHom.one_apply, Units.val_one, one_apply_eq_self, Bundle.permRep_apply]
    exact Equiv.sum_comp σ⁻¹ v
  · dsimp only
    simp only [Bundle.permRep_apply]
    have hdiff : ∀ i : Fin (m + 1),
        extendZeroHead (fun k : Fin m ↦ v k.succ - v 0) i = v i - v 0 := by
      intro i; cases i using Fin.cases <;> simp [extendZeroHead]
    change v (σ⁻¹ j.succ) - v (σ⁻¹ 0) =
      extendZeroHead (fun k : Fin m ↦ v k.succ - v 0) (σ⁻¹ j.succ) -
        extendZeroHead (fun k : Fin m ↦ v k.succ - v 0) (σ⁻¹ 0)
    rw [hdiff, hdiff]
    ring

/-- **Fuks's Top Stiefel–Whitney Vanishing (1970)** (proved under standard Lean axioms): under any
natural Stiefel–Whitney characteristic class family `w` on real finite-rank vector bundles, for
every $n \ge 1$, the top Stiefel–Whitney class $w_n(\xi_{\mathbb{R}^2, n})$ vanishes in
$H^n(\mathrm{F}(\mathbb{R}^2, n)/\mathfrak{S}_n; \mathbb{F}_2)$, because the permutation
representation on $\mathbb{R}^n$ splits off the trivial diagonal line.

Citation: D. B. Fuks, "Cohomology of the braid group mod 2", *Funktsional. Anal. i Prilozhen.*
**4** (1970), no. 2, 62–73, Section 2 / Theorem 1. -/
theorem fuks_topStiefelWhitney_plane_eq_zero
    (sqInst : ∀ X : TopCat.{0}, AlgebraicTopology.SteenrodSquares X.modTwoCohomology)
    (w : ∀ {B : Type} [TopologicalSpace B], TauCeti.FiniteRankBundleCore ℝ B →
      ∀ i : ℕ, (TopCat.of B).modTwoCohomology i)
    (hw : AlgebraicTopology.IsNaturalBundleStiefelWhitney sqInst @w) {n : ℕ} (hn : 1 ≤ n) :
    w ((PaperLib.Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk
        (X := EuclideanSpace ℝ (Fin 2)) (I := Fin n)).associatedFiniteRankBundle
        (Bundle.permRep ℝ n)) n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let hp := PaperLib.Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk
    (X := EuclideanSpace ℝ (Fin 2)) (I := Fin (m + 1))
  let Ered := hp.associatedFiniteRankBundle (reducedPermRep m)
  let e1 : hp.associatedFiniteRankBundle (Bundle.permRep ℝ (m + 1)) ≅
      hp.associatedFiniteRankBundle (Bundle.repDirectSum
        (1 : Equiv.Perm (Fin (m + 1)) →* ((Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))ˣ) (reducedPermRep m)) :=
    hp.associatedFiniteRankBundleIso (permSplitEquiv m) (permSplitEquiv_intertwines m)
  let e2 := hp.associatedFiniteRankBundleWhitneyIso
    (1 : Equiv.Perm (Fin (m + 1)) →* ((Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))ˣ) (reducedPermRep m)
  let e3 := TauCeti.FiniteRankBundleCore.whitneySumMapIso
    (hp.associatedFiniteRankBundleOneIso (𝕜 := ℝ) 1) (Iso.refl Ered)
  have heq : w (hp.associatedFiniteRankBundle (Bundle.permRep ℝ (m + 1))) = w Ered := by
    rw [hw.eq_of_iso ((e1.trans e2).trans e3), hw.whitneySum_eq, hw.eq_trivialSWSeq_trivial,
      AlgebraicTopology.swWhitneySum_trivialSWSeq_left]
  rw [heq]
  have hsw := (AlgebraicTopology.isStiefelWhitneySeq_iff Ered.rank (w Ered)).mp
    (hw.isStiefelWhitneySeq Ered)
  exact hsw.2 (m + 1) (by simp [Ered])

/-- **Fuks's Stiefel–Whitney Algebra Generation Theorem (1970)**: under any natural
Stiefel–Whitney characteristic class family `w` on real finite-rank vector bundles, for every
$n \ge 1$, the $\mathbb{F}_2$-algebra $H^*(\mathrm{F}(\mathbb{R}^2, n)/\mathfrak{S}_n;
\mathbb{F}_2)$ is generated by $w_1(\xi_{\mathbb{R}^2, n}), \dots, w_{n-1}(\xi_{\mathbb{R}^2, n})$.

Citation: D. B. Fuks, "Cohomology of the braid group mod 2", *Funktsional. Anal. i Prilozhen.*
**4** (1970), no. 2, 62–73, Section 2 / Theorem 1. -/
megatheorem fuks_adjoin_stiefelWhitney_plane_eq_top
    (sqInst : ∀ X : TopCat.{0}, AlgebraicTopology.SteenrodSquares X.modTwoCohomology)
    (w : ∀ {B : Type} [TopologicalSpace B], TauCeti.FiniteRankBundleCore ℝ B →
      ∀ i : ℕ, (TopCat.of B).modTwoCohomology i)
    (hw : AlgebraicTopology.IsNaturalBundleStiefelWhitney sqInst @w) {n : ℕ} (hn : 1 ≤ n) :
    Algebra.adjoin (ZMod 2)
        (Set.range fun j : Fin (n - 1) ↦
          DirectSum.of
            (TopCat.of
              (PaperLib.Topology.UnorderedConfigurationSpace
                (EuclideanSpace ℝ (Fin 2)) (Fin n))).modTwoCohomology
            ((j : ℕ) + 1)
            (w ((PaperLib.Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk
                (X := EuclideanSpace ℝ (Fin 2)) (I := Fin n)).associatedFiniteRankBundle
                (Bundle.permRep ℝ n)) ((j : ℕ) + 1))) =
      ⊤

/-- **Derived Fuks Corollary**: for every $n \ge 1$,
$H^*(\mathrm{F}(\mathbb{R}^2, n)/\mathfrak{S}_n; \mathbb{F}_2)$ is generated as an
$\mathbb{F}_2$-algebra by the canonical classes
`bundleStiefelWhitney` $w_1(\xi_{\mathbb{R}^2, n}), \dots, w_{n-1}(\xi_{\mathbb{R}^2, n})$. -/
@[megatheorem_corollary]
theorem adjoin_stiefelWhitney_plane_eq_top {n : ℕ} (hn : 1 ≤ n) :
    Algebra.adjoin (ZMod 2)
        (Set.range fun j : Fin (n - 1) ↦
          DirectSum.of
            (TopCat.of
              (PaperLib.Topology.UnorderedConfigurationSpace
                (EuclideanSpace ℝ (Fin 2)) (Fin n))).modTwoCohomology
            ((j : ℕ) + 1)
            (bundleStiefelWhitney
              ((PaperLib.Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk
                (X := EuclideanSpace ℝ (Fin 2)) (I := Fin n)).associatedFiniteRankBundle
                (Bundle.permRep ℝ n)) ((j : ℕ) + 1))) =
      ⊤ :=
  fuks_adjoin_stiefelWhitney_plane_eq_top TopCat.instSteenrodSquaresModTwoCohomology
    @bundleStiefelWhitney isNaturalBundleStiefelWhitney_bundleStiefelWhitney hn

/-- **Fuks's Veronese Classifying Pullback Surjectivity (1970)**: for every $n \ge 1$, the mod-$2$
cohomology ring pullback $\chi_{2, n}^* \colon H^*(\mathrm{Gr}_n(\mathbb{R}^\infty); \mathbb{F}_2)
\to H^*(\mathrm{F}(\mathbb{R}^2, n)/\mathfrak{S}_n; \mathbb{F}_2)$ along the Veronese classifying
map is surjective.

Citation: D. B. Fuks, "Cohomology of the braid group mod 2", *Funktsional. Anal. i Prilozhen.*
**4** (1970), no. 2, 62–73, Section 2 / Theorem 1. -/
@[megatheorem_corollary]
theorem fuks_veroneseClassifying_modTwo_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective
      (TopCat.modTwoCohomologyRingMap
        (TopCat.ofHom (AlgebraicTopology.veroneseClassifying 2 n))) := by
  have htop := adjoin_stiefelWhitney_plane_eq_top hn
  rw [← AlgHom.range_eq_top, eq_top_iff, ← htop, Algebra.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  refine ⟨DirectSum.of (TopCat.of (infiniteGrassmannian ℝ n)).modTwoCohomology
      ((j : ℕ) + 1)
      (bundleStiefelWhitney (infiniteGrassmannian.tautologicalCore ℝ n) ((j : ℕ) + 1)),
    ?_⟩
  change TopCat.modTwoCohomologyRingMap
      (TopCat.ofHom (AlgebraicTopology.veroneseClassifying 2 n))
      (DirectSum.of (TopCat.of (infiniteGrassmannian ℝ n)).modTwoCohomology
        ((j : ℕ) + 1)
        (bundleStiefelWhitney (infiniteGrassmannian.tautologicalCore ℝ n) ((j : ℕ) + 1))) = _
  rw [TopCat.modTwoCohomologyRingMap_of]
  exact congrArg (DirectSum.of _ ((j : ℕ) + 1))
    (AlgebraicTopology.bundleStiefelWhitney_veroneseClassifying 2 n ((j : ℕ) + 1))

end Topology.UnorderedConfigurationSpace

namespace BraidGroup

/-- **Salvetti / De Concini–Salvetti Cohomology Theorem for Artin Braid Groups (1994/1996/2001)**:
for every commutative ring `R`, there exists a family of $R$-linear isomorphisms
$H^k(C_{\mathrm{Sal}}^\bullet(n; R)) \simeq_R H^k(\mathrm{B}\mathcal{B}_n; R)$ (for all
$n, k \in \mathbb{N}$) intertwining the parabolic restriction map
`salvettiRestrictCohomology R (n + 1) k` with the singular cohomology pullback induced by the
canonical strand inclusion
`TauCeti.BraidGroup.strandIncl : TauCeti.BraidGroup (n + 1) →* TauCeti.BraidGroup (n + 2)`.

Citations:
- M. Salvetti, "The homotopy type of Artin groups", *Math. Res. Lett.* **1** (1994), no. 5,
  565–577, Theorem 1 (DOI: `10.4310/MRL.1994.v1.n5.a5`).
- C. De Concini and M. Salvetti, "Cohomology of Artin groups", *Math. Res. Lett.* **3** (1996),
  no. 2, 293–297, Theorem 1 (DOI: `10.4310/MRL.1996.v3.n2.a13`).
- C. De Concini, C. Procesi, and M. Salvetti, "Arithmetic properties of the cohomology of braid
  groups", *Topology* **40** (2001), no. 4, 739–751, Section 1
  (DOI: `10.1016/S0040-9383(99)00081-6`). -/
megatheorem salvetti_cohomology_equiv (R : Type u) [CommRing R] :
    ∃ e : ∀ (n k : ℕ),
      salvettiCohomology R n k ≃ₗ[R] braidClassifyingCohomology R n k,
      ∀ (n k : ℕ) (x : salvettiCohomology R (n + 2) k),
        (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
          (TopCat.ofHom (TauCeti.BraidGroup.strandIncl (n := n)).classifyingSpaceMap) k)
          (e (n + 2) k x) =
          e (n + 1) k (salvettiRestrictCohomology R (n + 1) k x)

/-- Unconditional $n \le 1$ base case of `salvetti_cohomology_equiv`, proved under standard Lean
axioms over every commutative ring `R`, including intertwining with `castSuccHom 0`. -/
theorem salvetti_cohomology_equiv_of_le_one (R : Type) [CommRing R] :
    ∃ e : ∀ (n : ℕ), n ≤ 1 → ∀ (k : ℕ),
      salvettiCohomology R n k ≃ₗ[R] braidClassifyingCohomology R n k,
      ∀ (k : ℕ) (x : salvettiCohomology R 1 k),
        (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
          (TopCat.ofHom (TauCeti.BraidGroup.castSuccHom 0).classifyingSpaceMap) k)
          (e 1 (le_refl 1) k x) =
          e 0 (_root_.Nat.zero_le 1) k (salvettiRestrictCohomology R 0 k x) := by
  have _ : Subsingleton (TauCeti.BraidGroup 0) :=
    TauCeti.BraidGroup.subsingleton_of_le_one (_root_.Nat.zero_le 1)
  have _ : Subsingleton (TauCeti.BraidGroup 1) :=
    TauCeti.BraidGroup.subsingleton_of_le_one (le_refl 1)
  let cTo : TopCat.of (classifyingSpace (TauCeti.BraidGroup 0)) ⟶
      TopCat.of (classifyingSpace (TauCeti.BraidGroup 1)) :=
    TopCat.ofHom (TauCeti.BraidGroup.castSuccHom 0).classifyingSpaceMap
  let cInv : TopCat.of (classifyingSpace (TauCeti.BraidGroup 1)) ⟶
      TopCat.of (classifyingSpace (TauCeti.BraidGroup 0)) :=
    TopCat.ofHom (1 : TauCeti.BraidGroup 1 →* TauCeti.BraidGroup 0).classifyingSpaceMap
  have hcToInv : cTo ≫ cInv = 𝟙 _ := by
    have hcomp : (1 : TauCeti.BraidGroup 1 →* TauCeti.BraidGroup 0).comp
        (TauCeti.BraidGroup.castSuccHom 0) = MonoidHom.id _ :=
      MonoidHom.ext fun _ ↦ Subsingleton.elim _ _
    change TopCat.ofHom ((1 : TauCeti.BraidGroup 1 →* TauCeti.BraidGroup 0).classifyingSpaceMap.comp
      (TauCeti.BraidGroup.castSuccHom 0).classifyingSpaceMap) = TopCat.ofHom (ContinuousMap.id _)
    rw [← MonoidHom.classifyingSpaceMap_comp, hcomp, MonoidHom.classifyingSpaceMap_id]
  have hcInvTo : cInv ≫ cTo = 𝟙 _ := by
    have hcomp : (TauCeti.BraidGroup.castSuccHom 0).comp
        (1 : TauCeti.BraidGroup 1 →* TauCeti.BraidGroup 0) = MonoidHom.id _ :=
      MonoidHom.ext fun _ ↦ Subsingleton.elim _ _
    change TopCat.ofHom ((TauCeti.BraidGroup.castSuccHom 0).classifyingSpaceMap.comp
      (1 : TauCeti.BraidGroup 1 →* TauCeti.BraidGroup 0).classifyingSpaceMap) =
      TopCat.ofHom (ContinuousMap.id _)
    rw [← MonoidHom.classifyingSpaceMap_comp, hcomp, MonoidHom.classifyingSpaceMap_id]
  let hMapIso : braidClassifyingCohomology R 1 0 ≃ₗ[R] braidClassifyingCohomology R 0 0 :=
    { toFun := TopCat.singularCohomologyMap cTo 0
      invFun := TopCat.singularCohomologyMap cInv 0
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun y ↦ by
        have h : (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
            (M := ModuleCat.of R R) cTo 0 ≫
            TopCat.singularCohomologyMap cInv 0) y = y := by
          rw [← TopCat.singularCohomologyMap_comp, hcInvTo, TopCat.singularCohomologyMap_id]
          rfl
        exact h
      right_inv := fun y ↦ by
        have h : (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
            (M := ModuleCat.of R R) cInv 0 ≫
            TopCat.singularCohomologyMap cTo 0) y = y := by
          rw [← TopCat.singularCohomologyMap_comp, hcToInv, TopCat.singularCohomologyMap_id]
          rfl
        exact h }
  let e10 : salvettiCohomology R 1 0 ≃ₗ[R] braidClassifyingCohomology R 1 0 :=
    (salvettiCohomologyZeroLinearEquivOfLeOne R (le_refl 1)).trans
      (classifyingCohomologyZeroLinearEquiv R 1).symm
  let eRestr : salvettiCohomology R 1 0 ≃ₗ[R] salvettiCohomology R 0 0 :=
    LinearEquiv.ofBijective (salvettiRestrictCohomology R 0 0)
      (bijective_salvettiRestrictCohomology_of_even R 0 0)
  let e00 : salvettiCohomology R 0 0 ≃ₗ[R] braidClassifyingCohomology R 0 0 :=
    eRestr.symm.trans (e10.trans hMapIso)
  have hSalSub : ∀ {n k : ℕ}, n ≤ 1 → 1 ≤ k → Subsingleton (salvettiCohomology R n k) := by
    intro n k hn hk
    rcases _root_.Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · have : IsEmpty (SalvettiComp 0 k) := ⟨fun c ↦ by have := c.2.2.2; omega⟩
      have : Subsingleton (SalvettiCochain R 0 k) := inferInstance
      have : Subsingleton (salvettiZ R 0 k) := inferInstance
      exact Submodule.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)
    · exact subsingleton_salvettiCohomology_of_le R (le_refl 1) hk
  refine ⟨fun n hn k ↦ ?_, fun k x ↦ ?_⟩
  · cases k with
    | zero =>
      cases n with
      | zero => exact e00
      | succ m =>
        have hm : m = 0 := by omega
        subst hm
        exact e10
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := _root_.Nat.succ_le_succ (_root_.Nat.zero_le k')
      have _ : Subsingleton (salvettiCohomology R n (k' + 1)) := hSalSub hn hk1
      have _ : Subsingleton (braidClassifyingCohomology R n (k' + 1)) :=
        ModuleCat.subsingleton_of_isZero (isZero_classifyingCohomology_of_le_one R hn hk1)
      exact LinearEquiv.ofSubsingleton _ _
  · cases k with
    | zero =>
      change hMapIso (e10 x) = hMapIso (e10 (eRestr.symm (eRestr x)))
      rw [eRestr.symm_apply_apply]
    | succ k' =>
      have hsub : Subsingleton (braidClassifyingCohomology R 0 (k' + 1)) :=
        ModuleCat.subsingleton_of_isZero
          (isZero_classifyingCohomology_of_le_one R (_root_.Nat.zero_le 1)
            (_root_.Nat.succ_le_succ (_root_.Nat.zero_le k')))
      exact hsub.elim _ _

/-- Unconditional $n = 2$ base case of `salvetti_cohomology_equiv`, proved under standard Lean
axioms over every commutative ring `R`: in degree $0$ and degree $1$ both sides are isomorphic to
`R` (since $w(1, 1) = 0$ makes $d^0 = 0$ on $C_{\mathrm{Sal}}^\bullet(2; R)$), and in degrees
$k \ge 2$ both sides vanish. -/
theorem salvetti_cohomology_equiv_two (R : Type) [CommRing R] (k : ℕ) :
    Nonempty (salvettiCohomology R 2 k ≃ₗ[R] braidClassifyingCohomology R 2 k) := by
  let huniq21 : Unique (SalvettiComp 2 1) :=
    ⟨⟨⟨[2], by simp⟩⟩, fun c ↦ Subtype.ext (by
      have hlen : c.1.length = 1 := by have := c.2.2.2; omega
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
      have hsum : a = 2 := by simpa [ha] using c.2.2.1
      rw [ha, hsum]
      rfl)⟩
  have hdiff0 : salvettiDiff R 2 0 = 0 := by
    refine LinearMap.ext fun f ↦ funext fun c ↦ ?_
    have hc : c = ⟨[2], by simp⟩ := huniq21.uniq c
    subst hc
    rw [salvettiDiff_apply_sum_range]
    have hw : salvettiWeight 1 1 = 0 := by
      rw [salvettiWeight_def]
      simp
    have hIco : Finset.Ico 1 2 = {1} := by decide
    simp [hIco, hw]
  match k with
  | 0 =>
    let huniq20 : Unique (SalvettiComp 2 0) :=
      ⟨⟨⟨[1, 1], by simp⟩⟩, fun c ↦ Subtype.ext (by
        have hlen : c.1.length = 2 := by have := c.2.2.2; omega
        obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
        have ha : 1 ≤ a := c.2.1 a (by simp [hab])
        have hb : 1 ≤ b := c.2.1 b (by simp [hab])
        have hsum : a + b = 2 := by simpa [hab] using c.2.2.1
        have ha1 : a = 1 := by omega
        have hb1 : b = 1 := by omega
        rw [hab, ha1, hb1]
        rfl)⟩
    have hker : salvettiZ R 2 0 = ⊤ := by
      rw [eq_top_iff]
      intro f _
      rw [LinearMap.mem_ker, hdiff0, LinearMap.zero_apply]
    have hbot : (salvettiB R 2 0).comap (salvettiZ R 2 0).subtype = ⊥ := by
      rw [salvettiB_zero, Submodule.comap_bot]
      exact Submodule.ker_subtype _
    exact ⟨((Submodule.quotEquivOfEqBot _ hbot)
      ≪≫ₗ (LinearEquiv.ofEq _ _ hker ≪≫ₗ Submodule.topEquiv)
      ≪≫ₗ LinearEquiv.funUnique (SalvettiComp 2 0) R R).trans
      (classifyingCohomologyZeroLinearEquiv R 2).symm⟩
  | 1 =>
    have hker : salvettiZ R 2 1 = ⊤ := by
      rw [eq_top_iff]
      intro f _
      rw [LinearMap.mem_ker]
      funext c
      exact (isEmpty_salvettiComp_of_le (by omega) le_rfl).elim c
    have hbot : (salvettiB R 2 1).comap (salvettiZ R 2 1).subtype = ⊥ := by
      rw [salvettiB_succ, hdiff0, LinearMap.range_zero, Submodule.comap_bot]
      exact Submodule.ker_subtype _
    exact ⟨((Submodule.quotEquivOfEqBot _ hbot)
      ≪≫ₗ (LinearEquiv.ofEq _ _ hker ≪≫ₗ Submodule.topEquiv)
      ≪≫ₗ LinearEquiv.funUnique (SalvettiComp 2 1) R R).trans
      (classifyingCohomologyOneLinearEquiv R (le_refl 2)).symm⟩
  | k' + 2 =>
    have _ : Subsingleton (salvettiCohomology R 2 (k' + 2)) :=
      subsingleton_salvettiCohomology_of_le R (by omega) (by omega)
    have _ : Subsingleton (braidClassifyingCohomology R 2 (k' + 2)) :=
      ModuleCat.subsingleton_of_isZero (isZero_twoClassifyingCohomology_of_two_le R (by omega))
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- **Arnol'd's Integral Cohomology Finiteness Theorem (1970)**: for all $n \in \mathbb{N}$ and all
$i \ge 2$, $H^i(\mathrm{B}\mathcal{B}_n; \mathbb{Z})$ is finite.

Citation: V. I. Arnol'd, "On some topological invariants of algebraic functions" (Russian),
*Trudy Moskov. Mat. Obshch.* **21** (1970), 27–46 (Theorem 1); English transl., *Trans. Moscow
Math. Soc.* **21** (1970), 30–52. -/
@[megatheorem_corollary]
theorem arnold_finite_braidClassifyingCohomology (n : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    Finite (braidClassifyingCohomology ℤ n i : Type) := by
  obtain ⟨e, _⟩ := salvetti_cohomology_equiv ℤ
  have _ : Finite (salvettiCohomology ℤ n i) := finite_salvettiCohomology_int n hi
  exact Finite.of_equiv _ (e n i).toEquiv

/-- **Arnol'd's Integral Cohomology Vanishing Theorem (1970)**: for all $n \ge 1$ and $i \ge n$,
$H^i(\mathrm{B}\mathcal{B}_n; \mathbb{Z}) = 0$.

Citation: V. I. Arnol'd, "On some topological invariants of algebraic functions" (Russian),
*Trudy Moskov. Mat. Obshch.* **21** (1970), 27–46 (Theorem 2); English transl., *Trans. Moscow
Math. Soc.* **21** (1970), 30–52. -/
@[megatheorem_corollary]
theorem arnold_isZero_braidClassifyingCohomology_of_le {n i : ℕ} (hn : 1 ≤ n)
    (hi : n ≤ i) :
    IsZero (braidClassifyingCohomology ℤ n i) := by
  obtain ⟨e, _⟩ := salvetti_cohomology_equiv ℤ
  have _ : Subsingleton (salvettiCohomology ℤ n i) := subsingleton_salvettiCohomology_of_le ℤ hn hi
  have hsub : Subsingleton (braidClassifyingCohomology ℤ n i : Type) :=
    (e n i).symm.toEquiv.subsingleton
  rw [Limits.IsZero.iff_id_eq_zero]
  ext x
  exact hsub.elim _ _

/-- **Arnol'd's Odd-to-Even Repetition Theorem (1970)**: for all $m \ge 1$ and $i \in \mathbb{N}$,
strand inclusion $\mathcal{B}_{2m} \to \mathcal{B}_{2m+1}$ induces a bijection
$H^i(\mathrm{B}\mathcal{B}_{2m+1}; \mathbb{Z}) \xrightarrow{\sim}
H^i(\mathrm{B}\mathcal{B}_{2m}; \mathbb{Z})$.

Citation: V. I. Arnol'd, "On some topological invariants of algebraic functions" (Russian),
*Trudy Moskov. Mat. Obshch.* **21** (1970), 27–46 (Theorem 3); English transl., *Trans. Moscow
Math. Soc.* **21** (1970), 30–52. -/
@[megatheorem_corollary]
theorem arnold_bijective_singularCohomologyMap_castSucc_two_mul {m : ℕ} (i : ℕ)
    (hm : 1 ≤ m) :
    Function.Bijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom (TauCeti.BraidGroup.castSuccHom (2 * m)).classifyingSpaceMap) i) := by
  obtain ⟨r, hr⟩ : ∃ r, 2 * m = r + 1 := ⟨2 * m - 1, by omega⟩
  obtain ⟨e, he⟩ := salvetti_cohomology_equiv ℤ
  have hbij := bijective_salvettiRestrictCohomology_of_even ℤ m i
  rw [hr] at hbij ⊢
  rw [TauCeti.BraidGroup.castSuccHom_succ]
  have hcomp :
      ⇑(TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom (TauCeti.BraidGroup.strandIncl (n := r)).classifyingSpaceMap) i) =
      fun y ↦ e (r + 1) i (salvettiRestrictCohomology ℤ (r + 1) i ((e (r + 2) i).symm y)) := by
    funext y
    have h1 := he r i ((e (r + 2) i).symm y)
    have h2 : (e (r + 2) i) ((e (r + 2) i).symm y) = y :=
      (e (r + 2) i).apply_symm_apply y
    rw [h2] at h1
    exact h1
  rw [hcomp]
  exact (e (r + 1) i).bijective.comp (hbij.comp (e (r + 2) i).symm.bijective)

/-- **Arnol'd's Homological Stability Theorem (1970)**: for all $i \ge 2$ and $n \ge 2i - 2$,
$H^i(\mathrm{B}\mathcal{B}_n; \mathbb{Z}) \cong H^i(\mathrm{B}\mathcal{B}_{2i-2}; \mathbb{Z})$.

Citation: V. I. Arnol'd, "On some topological invariants of algebraic functions" (Russian),
*Trudy Moskov. Mat. Obshch.* **21** (1970), 27–46 (Theorem 4); English transl., *Trans. Moscow
Math. Soc.* **21** (1970), 30–52. -/
@[megatheorem_corollary]
theorem arnold_braidClassifyingCohomology_stability {n i : ℕ} (hi : 2 ≤ i)
    (hn : 2 * i - 2 ≤ n) :
    Nonempty
      ((braidClassifyingCohomology ℤ n i : Type) ≃+
        (braidClassifyingCohomology ℤ (2 * i - 2) i : Type)) := by
  obtain ⟨e, _⟩ := salvetti_cohomology_equiv ℤ
  obtain ⟨s⟩ := salvettiCohomology_int_stability hi hn
  exact ⟨((e n i).symm.trans (s.trans (e (2 * i - 2) i))).toAddEquiv⟩

/-- Combined summary of Arnol'd's four integral braid-cohomology theorems (1970), derived from the
Salvetti complex theorems above. -/
@[megatheorem_corollary]
theorem arnold_integral_cohomology_finiteness_stability :
    (∀ (n : ℕ) {i : ℕ}, 2 ≤ i → Finite (braidClassifyingCohomology ℤ n i : Type)) ∧
    (∀ {n i : ℕ}, 1 ≤ n → n ≤ i → IsZero (braidClassifyingCohomology ℤ n i)) ∧
    (∀ {m : ℕ} (i : ℕ), 1 ≤ m →
      Function.Bijective
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
          (TopCat.ofHom (TauCeti.BraidGroup.castSuccHom (2 * m)).classifyingSpaceMap) i)) ∧
    (∀ {n i : ℕ}, 2 ≤ i → 2 * i - 2 ≤ n →
      Nonempty
        ((braidClassifyingCohomology ℤ n i : Type) ≃+
          (braidClassifyingCohomology ℤ (2 * i - 2) i : Type))) :=
  ⟨fun n {_} hi ↦ arnold_finite_braidClassifyingCohomology n hi,
   fun hn hi ↦ arnold_isZero_braidClassifyingCohomology_of_le hn hi,
   fun i hm ↦ arnold_bijective_singularCohomologyMap_castSucc_two_mul i hm,
   fun hi hn ↦ arnold_braidClassifyingCohomology_stability hi hn⟩

/-- **Fuks's Mod-Two Cohomology Dimension Theorem (1970)**: for every $n \ge 1$ and $k \in
\mathbb{N}$, $H^k(\mathrm{B}\mathcal{B}_n; \mathbb{F}_2)$ is finite-dimensional over $\mathbb{F}_2$
of dimension $\#\mathrm{dyadicPowerMultisets}(n, n - k)$ for $k \le n$ and $0$ for $k > n$.

Citation: D. B. Fuks, "Cohomology of the braid group mod 2", *Funktsional. Anal. i Prilozhen.*
**4** (1970), no. 2, 62–73, Section 3 / Theorem 1. -/
@[megatheorem_corollary]
theorem fuks_modTwo_cohomology_finrank {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Module.Finite (ZMod 2)
        ((TopCat.of (classifyingSpace (TauCeti.BraidGroup n))).modTwoCohomology k) ∧
      Module.finrank (ZMod 2)
          ((TopCat.of (classifyingSpace (TauCeti.BraidGroup n))).modTwoCohomology k) =
        if k ≤ n then (PaperLib.Nat.dyadicPowerMultisets n (n - k)).card else 0 := by
  let _ := hn
  obtain ⟨e, _⟩ := salvetti_cohomology_equiv (ZMod 2)
  obtain ⟨hfin, hfr⟩ := finite_and_finrank_salvettiCohomology_modTwo n k
    (PaperLib.Nat.dyadicPowerMultisets n (n - k))
    (fun _ ↦ PaperLib.Nat.mem_dyadicPowerMultisets_iff)
  have _ : Module.Finite (ZMod 2) (salvettiCohomology (ZMod 2) n k) := hfin
  exact ⟨Module.Finite.equiv (e n k), by rw [← (e n k).finrank_eq, hfr]⟩

private theorem modTwoCohomologyRingMap_apply_deg {X Y : TopCat.{0}} (f : X ⟶ Y)
    (x : Y.ModTwoCohomologyRing) (k : ℕ) :
    (TopCat.modTwoCohomologyRingMap f x) k = TopCat.singularCohomologyMap f k (x k) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j a =>
    rw [TopCat.modTwoCohomologyRingMap_of]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hjk),
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hjk), map_zero]
  | add x y ihx ihy =>
    simp [map_add, ihx, ihy]

private theorem surjective_modTwoCohomologyRingMap_of_deg {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hdeg : ∀ k : ℕ, Function.Surjective
      (TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2)
        (M := ModuleCat.of (ZMod 2) (ZMod 2)) f k)) :
    Function.Surjective (TopCat.modTwoCohomologyRingMap f) := by
  intro y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of k a =>
    obtain ⟨b, hb⟩ := hdeg k a
    exact ⟨DirectSum.of Y.modTwoCohomology k b, by
      rw [TopCat.modTwoCohomologyRingMap_of, hb]⟩
  | add y₁ y₂ ih₁ ih₂ =>
    obtain ⟨x₁, hx₁⟩ := ih₁
    obtain ⟨x₂, hx₂⟩ := ih₂
    exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩

private theorem bijective_modTwoCohomologyRingMap_of_deg {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hdeg : ∀ k : ℕ, Function.Bijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2)
        (M := ModuleCat.of (ZMod 2) (ZMod 2)) f k)) :
    Function.Bijective (TopCat.modTwoCohomologyRingMap f) := by
  refine ⟨fun x₁ x₂ h ↦ ?_, surjective_modTwoCohomologyRingMap_of_deg f fun k ↦ (hdeg k).2⟩
  ext k
  have hk := congrArg (fun z : X.ModTwoCohomologyRing ↦ z k) h
  rw [modTwoCohomologyRingMap_apply_deg, modTwoCohomologyRingMap_apply_deg] at hk
  exact (hdeg k).1 hk

/-- **Fuks's Mod-Two Stabilization Surjectivity Theorem (1970)**: for every $n \ge 1$, strand
inclusion $\varphi_n \colon \mathcal{B}_n \to \mathcal{B}_{n+1}$ induces a surjective algebra
homomorphism $\varphi_n^* \colon H^*(\mathrm{B}\mathcal{B}_{n+1}; \mathbb{F}_2) \to
H^*(\mathrm{B}\mathcal{B}_n; \mathbb{F}_2)$.

Citation: D. B. Fuks, "Cohomology of the braid group mod 2", *Funktsional. Anal. i Prilozhen.*
**4** (1970), no. 2, 62–73, Section 3 / Theorem 2. -/
@[megatheorem_corollary]
theorem fuks_modTwo_cohomology_castSucc_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective
      (TopCat.modTwoCohomologyRingMap
        (TopCat.ofHom (TauCeti.BraidGroup.castSuccHom n).classifyingSpaceMap)) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  rw [TauCeti.BraidGroup.castSuccHom_succ]
  obtain ⟨e, he⟩ := salvetti_cohomology_equiv (ZMod 2)
  refine surjective_modTwoCohomologyRingMap_of_deg _ fun k ↦ ?_
  have hsurj := surjective_salvettiRestrictCohomology (ZMod 2) (r + 1) k
  have hcomp :
      ⇑(TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2)
        (M := ModuleCat.of (ZMod 2) (ZMod 2))
        (TopCat.ofHom (TauCeti.BraidGroup.strandIncl (n := r)).classifyingSpaceMap) k) =
      fun y ↦ e (r + 1) k
        (salvettiRestrictCohomology (ZMod 2) (r + 1) k ((e (r + 2) k).symm y)) := by
    funext y
    have h1 := he r k ((e (r + 2) k).symm y)
    have h2 : (e (r + 2) k) ((e (r + 2) k).symm y) = y :=
      (e (r + 2) k).apply_symm_apply y
    rw [h2] at h1
    exact h1
  rw [hcomp]
  exact (e (r + 1) k).surjective.comp (hsurj.comp (e (r + 2) k).symm.surjective)

/-- **Fuks's Even-Strand Mod-Two Stability Theorem (1970)**: for every even $n \ge 1$, strand
inclusion $\varphi_n \colon \mathcal{B}_n \to \mathcal{B}_{n+1}$ induces a bijective algebra
homomorphism $\varphi_n^* \colon H^*(\mathrm{B}\mathcal{B}_{n+1}; \mathbb{F}_2) \xrightarrow{\sim}
H^*(\mathrm{B}\mathcal{B}_n; \mathbb{F}_2)$.

Citation: D. B. Fuks, "Cohomology of the braid group mod 2", *Funktsional. Anal. i Prilozhen.*
**4** (1970), no. 2, 62–73, Section 3 / Theorem 2. -/
@[megatheorem_corollary]
theorem fuks_modTwo_cohomology_castSucc_bijective_of_even {n : ℕ} (hn : 1 ≤ n) (he : Even n) :
    Function.Bijective
      (TopCat.modTwoCohomologyRingMap
        (TopCat.ofHom (TauCeti.BraidGroup.castSuccHom n).classifyingSpaceMap)) := by
  obtain ⟨m, hm⟩ := he
  have hnm : n = 2 * m := by omega
  subst hnm
  obtain ⟨r, hr⟩ : ∃ r, 2 * m = r + 1 := ⟨2 * m - 1, by omega⟩
  obtain ⟨e, heq⟩ := salvetti_cohomology_equiv (ZMod 2)
  refine bijective_modTwoCohomologyRingMap_of_deg _ fun k ↦ ?_
  have hbij := bijective_salvettiRestrictCohomology_of_even (ZMod 2) m k
  rw [hr] at hbij ⊢
  rw [TauCeti.BraidGroup.castSuccHom_succ]
  have hcomp :
      ⇑(TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2)
        (M := ModuleCat.of (ZMod 2) (ZMod 2))
        (TopCat.ofHom (TauCeti.BraidGroup.strandIncl (n := r)).classifyingSpaceMap) k) =
      fun y ↦ e (r + 1) k
        (salvettiRestrictCohomology (ZMod 2) (r + 1) k ((e (r + 2) k).symm y)) := by
    funext y
    have h1 := heq r k ((e (r + 2) k).symm y)
    have h2 : (e (r + 2) k) ((e (r + 2) k).symm y) = y :=
      (e (r + 2) k).apply_symm_apply y
    rw [h2] at h1
    exact h1
  rw [hcomp]
  exact (e (r + 1) k).bijective.comp (hbij.comp (e (r + 2) k).symm.bijective)

/-- Combined summary of Fuks's mod-$2$ dimension and stabilization theorems (1970), derived from
the atomic pillars above. -/
@[megatheorem_corollary]
theorem fuks_modTwo_cohomology_finrank_and_stabilization {n : ℕ} (hn : 1 ≤ n) :
    (∀ k : ℕ,
      Module.Finite (ZMod 2)
          ((TopCat.of (classifyingSpace (TauCeti.BraidGroup n))).modTwoCohomology k) ∧
        Module.finrank (ZMod 2)
            ((TopCat.of (classifyingSpace (TauCeti.BraidGroup n))).modTwoCohomology k) =
          if k ≤ n then (PaperLib.Nat.dyadicPowerMultisets n (n - k)).card else 0) ∧
    Function.Surjective
      (TopCat.modTwoCohomologyRingMap
        (TopCat.ofHom (TauCeti.BraidGroup.castSuccHom n).classifyingSpaceMap)) ∧
    (Even n →
      Function.Bijective
        (TopCat.modTwoCohomologyRingMap
          (TopCat.ofHom (TauCeti.BraidGroup.castSuccHom n).classifyingSpaceMap))) :=
  ⟨fun k ↦ fuks_modTwo_cohomology_finrank hn k,
   fuks_modTwo_cohomology_castSucc_surjective hn,
   fun he ↦ fuks_modTwo_cohomology_castSucc_bijective_of_even hn he⟩

/-- **Derived Fuks Power-of-Two Criterion**: for every $n \ge 1$, $H^{n-1}(\mathrm{B}\mathcal{B}_n;
\mathbb{F}_2)$ is nontrivial if and only if $n$ is a power of $2$. -/
@[megatheorem_corollary]
theorem nontrivial_modTwoCohomology_pred_iff_powerOfTwo {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial
        ((TopCat.of (classifyingSpace (TauCeti.BraidGroup n))).modTwoCohomology (n - 1)) ↔
      ∃ m : ℕ, n = 2 ^ m := by
  obtain ⟨hfin, hfr⟩ := fuks_modTwo_cohomology_finrank hn (n - 1)
  have : Module.Finite (ZMod 2)
      ((TopCat.of (classifyingSpace (TauCeti.BraidGroup n))).modTwoCohomology (n - 1)) := hfin
  have hle : n - 1 ≤ n := _root_.Nat.sub_le n 1
  have hsub : n - (n - 1) = 1 := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Module.finrank_pos_iff (R := ZMod 2), hfr]
  simp only [hle, ↓reduceIte, hsub, _root_.Nat.pos_iff_ne_zero,
    PaperLib.Nat.card_dyadicPowerMultisets_one_ne_zero_iff]

end BraidGroup

end PaperLib

end
