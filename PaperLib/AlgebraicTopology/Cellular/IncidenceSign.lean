/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cellular.RegularIncidence
public import TauCeti.AlgebraicTopology.Cellular.Comparison
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.Cellular.EdgeIncidence
import TauCeti.AlgebraicTopology.Cellular.Permutation
import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Combinatorial Incidence-Sign Orientations, Gauge Rigidity, and Poset Reconstruction

For a regular CW complex `C` in a Hausdorff space `X`, the face poset `FacePoset C` determines
cellular homology and cellular cohomology completely, up to a canonical `{±1}` cell-orientation
gauge. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicTopology.Cellular.IsRegularIncidenceSign`: purely combinatorial augmented
  regular incidence-sign systems `ε : ∀ n, cell C n → cell C (n + 1) → ℤ` on `(C, D)`.
* `PaperLib.AlgebraicTopology.Cellular.regularFaceSupport`: the finite set of `n`-cells strictly
  below an `(n + 1)`-cell in `FacePoset C`.
* `PaperLib.AlgebraicTopology.Cellular.AreIncidenceSignGaugeEquivalent`: `{±1}` cell-orientation
  gauge equivalence between two incidence-sign assignments.
* `PaperLib.AlgebraicTopology.Cellular.regularPosetChainComplex`: combinatorial chain complex
  over a commutative ring `R` built purely from `regularFaceSupport` and `ε`.
* `PaperLib.AlgebraicTopology.Cellular.regularPosetCochainComplex`: combinatorial coordinate
  cochain complex with coefficients in a module `M`.

## Main results

* `PaperLib.AlgebraicTopology.Cellular.integralCellularIncidence_isRegularIncidenceSign`:
  topological realization of `IsRegularIncidenceSign` on every Hausdorff regular CW complex.
* `PaperLib.AlgebraicTopology.Cellular.exists_lt_succ_of_isRegular`: every `(n + 1)`-cell of a
  Hausdorff regular CW complex has at least one strict `n`-face.
* `PaperLib.AlgebraicTopology.Cellular.existsUnique_unitGauge_eq_cellularIncidence`,
  `PaperLib.AlgebraicTopology.Cellular.existsUnique_signGauge_eq_integralCellularIncidence`,
  `PaperLib.AlgebraicTopology.Cellular.areIncidenceSignGaugeEquivalent_of_isRegularIncidenceSign`:
  Massey–Lundell–Weingram gauge rigidity over any commutative ring `R` and `{±1}` gauge uniqueness
  over `ℤ`.
* `PaperLib.AlgebraicTopology.Cellular.regularPosetChainComplexIsoCellular`,
  `PaperLib.AlgebraicTopology.Cellular.regularPosetHomologyIsoSingular`,
  `PaperLib.AlgebraicTopology.Cellular.regularPosetCohomologyEquivSingular`: canonical isomorphism
  with cellular chains and direct combinatorial reconstruction of singular homology and (over a
  field) singular cohomology.
* `PaperLib.AlgebraicTopology.Cellular.unitInterval_isRegularIncidenceSign` and
  `exists_regular_circle_not_gaugeEquivalent_without_augmentation`:
  realization on `[0, 1]` and necessity of the degree-`0` augmentation axiom on `|∂Δ²| ≅ S¹`.

## References

* William S. Massey, *Singular Homology Theory*, Springer-Verlag, New York (1980),
  doi:10.1007/978-1-4684-9231-6.
* Albert T. Lundell and Stephen Weingram, *The Topology of CW Complexes*, Van Nostrand Reinhold /
  Springer (1969), doi:10.1007/978-1-4684-6254-8.
* Rudolf Fritsch and Renzo A. Piccinini, *Cellular Structures in Topology*, Cambridge University
  Press (1990), doi:10.1017/cbo9780511983948.
* Anders Björner, *Posets, Regular CW Complexes and Bruhat Order*, European Journal of
  Combinatorics 5(1) (1984), 7–16, doi:10.1016/s0195-6698(84)80012-8.

## Tags

CW complex, regular CW complex, face poset, incidence sign, gauge rigidity, cellular homology
-/

public section

noncomputable section

open CategoryTheory Limits Function Set Topology Topology.RelCWComplex HomologicalComplex

universe w

namespace PaperLib.AlgebraicTopology.Cellular

open TauCeti

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : s.sum f a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => rw [Finset.sum_insert hnot, Finsupp.add_apply, ih, Finset.sum_insert hnot]

/-! ### 1. Combinatorial `IsRegularIncidenceSign` Systems and `{±1}` Gauge Equivalence -/

/-- An **augmented regular incidence-sign system** on a relative CW complex `(C, D)` is an
assignment `ε : ∀ n, cell C n → cell C (n + 1) → ℤ` supported on covering pairs
`(⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩` with values in `{1, -1}` there, vanishing endpoint sum on
`1`-cells, and vanishing two-step boundary compositions (`d² = 0`). -/
class IsRegularIncidenceSign {X : Type w} [TopologicalSpace X] (C : Set X) {D : Set X}
    [RelCWComplex C D] (ε : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ) : Prop where
  /-- Incidence vanishes outside strict face-poset comparability. -/
  eq_zero_of_not_lt :
    ∀ {n : ℕ} {i : cell C n} {j : cell C (n + 1)},
      ¬ ((⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩) → ε n i j = 0
  /-- Incidence equals `+1` or `-1` on strict covering pairs. -/
  eq_one_or_neg_one_of_lt :
    ∀ {n : ℕ} {i : cell C n} {j : cell C (n + 1)},
      (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩ → ε n i j = 1 ∨ ε n i j = -1
  /-- Augmentation condition: every `1`-cell has total endpoint incidence `0`. -/
  finsum_zero : ∀ j : cell C 1, ∑ᶠ i : cell C 0, ε 0 i j = 0
  /-- Square-zero condition (`d² = 0`) across codimension-two pairs. -/
  finsum_mul_eq_zero :
    ∀ (n : ℕ) (k : cell C n) (j : cell C (n + 2)),
      ∑ᶠ i : cell C (n + 1), ε (n + 1) i j * ε n k i = 0

/-- Definitional characterization of
`PaperLib.AlgebraicTopology.Cellular.IsRegularIncidenceSign`. -/
theorem isRegularIncidenceSign_def {X : Type w} [TopologicalSpace X] (C : Set X) {D : Set X}
    [RelCWComplex C D] (ε : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ) :
    IsRegularIncidenceSign C ε ↔
      (∀ {n : ℕ} {i : cell C n} {j : cell C (n + 1)},
        ¬ ((⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩) → ε n i j = 0) ∧
      (∀ {n : ℕ} {i : cell C n} {j : cell C (n + 1)},
        (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩ → ε n i j = 1 ∨ ε n i j = -1) ∧
      (∀ j : cell C 1, ∑ᶠ i : cell C 0, ε 0 i j = 0) ∧
      (∀ (n : ℕ) (k : cell C n) (j : cell C (n + 2)),
        ∑ᶠ i : cell C (n + 1), ε (n + 1) i j * ε n k i = 0) :=
  ⟨fun h ↦ ⟨h.eq_zero_of_not_lt, h.eq_one_or_neg_one_of_lt, h.finsum_zero, h.finsum_mul_eq_zero⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Combinatorial `Finset` of `n`-cells strictly below an `(n + 1)`-cell `j` in `FacePoset C`,
defined unconditionally from `FacePoset.finite_Iio`. -/
def regularFaceSupport {X : Type w} [TopologicalSpace X] (C : Set X) {D : Set X}
    [RelCWComplex C D] (n : ℕ) (j : cell C (n + 1)) : Finset (cell C n) := by
  classical
  exact (Set.Finite.preimage
    (f := fun i : cell C n ↦ (⟨n, i⟩ : FacePoset C))
    (fun _ _ _ _ h ↦ eq_of_heq (FacePoset.mk.inj h).2)
    (FacePoset.finite_Iio (⟨n + 1, j⟩ : FacePoset C))).toFinset

@[simp, grind =]
theorem mem_regularFaceSupport_iff {X : Type w} [TopologicalSpace X] (C : Set X) {D : Set X}
    [RelCWComplex C D] {n : ℕ} {i : cell C n} {j : cell C (n + 1)} :
    i ∈ regularFaceSupport C n j ↔ (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩ := by
  classical
  simp [regularFaceSupport]

/-- **Topological realization of `IsRegularIncidenceSign`**: on every Hausdorff regular CW complex
`C`, `integralCellularIncidence C` is an augmented regular incidence-sign system. -/
instance integralCellularIncidence_isRegularIncidenceSign {X : Type w} [TopologicalSpace X]
    [T2Space X] (C : Set X) [CWComplex C] [CWComplex.IsRegular C] :
    IsRegularIncidenceSign C (integralCellularIncidence C) where
  eq_zero_of_not_lt h := integralCellularIncidence_eq_zero_of_not_lt C h
  eq_one_or_neg_one_of_lt h := integralCellularIncidence_eq_one_or_neg_one_of_lt C h
  finsum_zero j := finsum_integralCellularIncidence_zero C j
  finsum_mul_eq_zero n k j := by
    classical
    have hsupp : Function.support
        (fun i : cell C (n + 1) ↦
          integralCellularIncidence C (n + 1) i j * integralCellularIncidence C n k i) ⊆
        codimTwoCells C n k j := by
      intro i hi
      rw [Function.mem_support] at hi
      rw [Finset.mem_coe, mem_codimTwoCells_iff]
      exact ⟨(integralCellularIncidence_ne_zero_iff_lt C).mp (right_ne_zero_of_mul hi),
        (integralCellularIncidence_ne_zero_iff_lt C).mp (left_ne_zero_of_mul hi)⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    exact sum_codimTwoCells_integralCellularIncidence_mul C n k j

/-- Two incidence assignments `ε₁, ε₂` on `(C, D)` are **`{±1}`-gauge equivalent** (differ by a
reorientation of cells) if there exist signs `σ n i ∈ {1, -1}` such that
`ε₂ n i j = σ n i * σ (n + 1) j * ε₁ n i j` for all `n, i, j`. -/
def AreIncidenceSignGaugeEquivalent {X : Type w} [TopologicalSpace X] (C : Set X) {D : Set X}
    [RelCWComplex C D] (ε₁ ε₂ : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ) : Prop :=
  ∃ σ : ∀ n : ℕ, cell C n → ℤ,
    (∀ (n : ℕ) (i : cell C n), σ n i = 1 ∨ σ n i = -1) ∧
    ∀ (n : ℕ) (i : cell C n) (j : cell C (n + 1)),
      ε₂ n i j = σ n i * σ (n + 1) j * ε₁ n i j

/-- Definitional unfolding of
`PaperLib.AlgebraicTopology.Cellular.AreIncidenceSignGaugeEquivalent`. -/
theorem areIncidenceSignGaugeEquivalent_def {X : Type w} [TopologicalSpace X] (C : Set X)
    {D : Set X} [RelCWComplex C D] (ε₁ ε₂ : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ) :
    AreIncidenceSignGaugeEquivalent C ε₁ ε₂ =
      ∃ σ : ∀ n : ℕ, cell C n → ℤ,
        (∀ (n : ℕ) (i : cell C n), σ n i = 1 ∨ σ n i = -1) ∧
        ∀ (n : ℕ) (i : cell C n) (j : cell C (n + 1)),
          ε₂ n i j = σ n i * σ (n + 1) j * ε₁ n i j := (rfl)

/-- `{±1}`-gauge equivalence of incidence-sign assignments is reflexive. -/
theorem AreIncidenceSignGaugeEquivalent.refl {X : Type w} [TopologicalSpace X] {C D : Set X}
    [RelCWComplex C D] (ε : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ) :
    AreIncidenceSignGaugeEquivalent C ε ε :=
  ⟨fun _ _ ↦ 1, fun _ _ ↦ Or.inl rfl, fun _ _ _ ↦ by ring⟩

/-- `{±1}`-gauge equivalence of incidence-sign assignments is symmetric. -/
theorem AreIncidenceSignGaugeEquivalent.symm {X : Type w} [TopologicalSpace X] {C D : Set X}
    [RelCWComplex C D] {ε₁ ε₂ : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ}
    (h : AreIncidenceSignGaugeEquivalent C ε₁ ε₂) :
    AreIncidenceSignGaugeEquivalent C ε₂ ε₁ := by
  obtain ⟨σ, hσ, heq⟩ := h
  refine ⟨σ, hσ, fun n i j ↦ ?_⟩
  have hsq₁ : σ n i * σ n i = 1 := by rcases hσ n i with h1 | h1 <;> simp [h1]
  have hsq₂ : σ (n + 1) j * σ (n + 1) j = 1 := by rcases hσ (n + 1) j with h1 | h1 <;> simp [h1]
  have hgoal : σ n i * σ (n + 1) j * ε₂ n i j = ε₁ n i j := by
    rw [heq n i j]
    calc σ n i * σ (n + 1) j * (σ n i * σ (n + 1) j * ε₁ n i j)
      _ = (σ n i * σ n i) * (σ (n + 1) j * σ (n + 1) j) * ε₁ n i j := by ring
      _ = ε₁ n i j := by rw [hsq₁, hsq₂]; ring
  exact hgoal.symm

/-- `{±1}`-gauge equivalence of incidence-sign assignments is transitive. -/
theorem AreIncidenceSignGaugeEquivalent.trans {X : Type w} [TopologicalSpace X] {C D : Set X}
    [RelCWComplex C D] {ε₁ ε₂ ε₃ : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ}
    (h₁₂ : AreIncidenceSignGaugeEquivalent C ε₁ ε₂)
    (h₂₃ : AreIncidenceSignGaugeEquivalent C ε₂ ε₃) :
    AreIncidenceSignGaugeEquivalent C ε₁ ε₃ := by
  obtain ⟨σ₁, hσ₁, heq₁⟩ := h₁₂
  obtain ⟨σ₂, hσ₂, heq₂⟩ := h₂₃
  refine ⟨fun n i ↦ σ₂ n i * σ₁ n i, fun n i ↦ ?_, fun n i j ↦ ?_⟩
  · rcases hσ₂ n i with a | a <;> rcases hσ₁ n i with b | b <;> simp [a, b]
  · rw [heq₂ n i j, heq₁ n i j]; ring

/-! ### 2. Massey–Lundell–Weingram `{±1}`-Gauge Rigidity Theorem -/

section RigidityProof

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
  [CWComplex.IsRegular C]

private def cyclesIsoHomologyOfIsZeroPrev {R : Type w} [CommRing R]
    (K : ChainComplex (ModuleCat.{w} R) ℕ) (n : ℕ) (hZ : IsZero (K.X (n + 1))) :
    K.cycles n ≅ K.homology n :=
  (LinearEquiv.ofBijective (K.homologyπ n).hom
    ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ by
      have hprev : (ComplexShape.down ℕ).prev n = n + 1 := by simp
      obtain ⟨y, hy⟩ := (K.moduleCat_homologyπ_eq_zero_iff hprev z).mp hz
      have hy0 : y = 0 := (ModuleCat.isZero_iff_subsingleton.mp hZ).elim y 0
      rw [← hy, hy0, map_zero],
      K.moduleCat_homologyπ_surjective n⟩).toModuleIso

/-- Every `(n + 1)`-cell of a Hausdorff regular CW complex has at least one `n`-cell strictly
below it in `FacePoset C`. -/
theorem exists_lt_succ_of_isRegular {n : ℕ} (j : cell C (n + 1)) :
    ∃ i : cell C n, (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩ := by
  cases n with
  | zero =>
    obtain ⟨i_minus, _, _, hlt, _, _, _, _⟩ := exists_endpoints_integralCellularIncidence_zero C j
    exact ⟨i_minus, hlt⟩
  | succ m =>
    let F := cellFrontierSubcomplex C (⟨m + 2, j⟩ : FacePoset C)
    let K := cellularChainComplex (F : Set X) (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))
    have hFEq : (F : Set X) = cellFrontier (C := C) (m + 2) j :=
      (coe_cellFrontierSubcomplex C ⟨m + 2, j⟩).trans (FacePoset.cellFrontier_def _)
    let hHomeo : TopCat.of (F : Set X) ≅ TopCat.sphere.{w} (m + 1) :=
      TopCat.isoOfHomeo <|
        (Homeomorph.setCongr hFEq).trans <|
          (cellFrontierHomeomorphEuclidean (C := C) (m + 2) j).symm.trans Homeomorph.ulift.symm
    let eHom : K.homology (m + 1) ≅ ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ) :=
      cellularSingularHomologyIsoOfCWComplex (F : Set X)
          (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) (m + 1) ≪≫
        ((AlgebraicTopology.singularHomologyFunctor.{w} (ModuleCat.{w} (ULift.{w} ℤ)) (m + 1)).obj
          (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))).mapIso hHomeo ≪≫
        ((reducedSingularHomologySuccIso (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) m).app
          (TopCat.sphere.{w} (m + 1))).symm ≪≫
        reducedSingularHomologyTopCatSphereIso (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) (m + 1)
    by_contra hemp
    push Not at hemp
    have _ : IsEmpty (cell (F : Set X) (m + 1)) := ⟨fun i ↦
      hemp i.1 ((Set.ext_iff.mp (cellFrontierSubcomplex_I C ⟨m + 2, j⟩ (m + 1)) i.1).mp i.2)⟩
    have hZ_mid : IsZero (K.X (m + 1)) :=
      (cellularChainComplex_X (F : Set X)
        (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) (m + 1)).symm ▸
        isZero_cellularChainGroup (F : Set X) (m + 1) (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))
    have hZ_hom : IsZero (K.homology (m + 1)) :=
      IsZero.of_epi (K.homologyπ (m + 1)) (IsZero.of_mono (K.iCycles (m + 1)) hZ_mid)
    have hZ_R : IsZero (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) := hZ_hom.of_iso eHom.symm
    have h10 : (ULift.up 1 : ULift.{w} ℤ) = ULift.up 0 :=
      (ModuleCat.isZero_iff_subsingleton.mp hZ_R).elim _ _
    exact one_ne_zero (congrArg ULift.down h10)

omit [CWComplex.IsRegular C] in
private theorem cellularIncidence_subcomplex_aux (E : Subcomplex C) (R : Type w) [Ring R]
    (n : ℕ) (i : cell (E : Set X) n) (j : cell (E : Set X) (n + 1)) :
    cellularIncidence (E : Set X) R n i j = cellularIncidence C R n i.1 j.1 := by
  classical
  let incl : TopCat.of (E : Set X) ⟶ TopCat.of C :=
    TopCat.ofHom (ContinuousMap.inclusion E.subset_complex)
  have hincl : IsCellular (E : Set X) C incl :=
    isCellular_of_map_eq (E : Set X) C (fun _ hx ↦ hx) fun _ k ↦ ⟨k.1, fun _ _ _ ↦ rfl⟩
  have hbasis (m : ℕ) (k : cell (E : Set X) m) :
      cellularChainGroupMap (E : Set X) C hincl (ModuleCat.of R R) m
          (cellularChainBasis (E : Set X) R m k) =
        cellularChainBasis C R m k.1 :=
    cellularChainGroupMap_cellularChainBasis (E : Set X) C hincl R fun _ _ _ ↦ rfl
  have hcomm := congrArg (fun f ↦ f.hom (cellularChainBasis (E : Set X) R (n + 1) j))
    (cellularChainGroupMap_comp_cellularDifferential (E : Set X) C hincl (ModuleCat.of R R) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hbasis (n + 1) j] at hcomm
  let f := (Finsupp.lapply i.1).comp ((cellularChainBasis C R n).repr.toLinearMap.comp
    (cellularChainGroupMap (E : Set X) C hincl (ModuleCat.of R R) n).hom)
  let g := (Finsupp.lapply i).comp (cellularChainBasis (E : Set X) R n).repr.toLinearMap
  have hfg : f = g := (cellularChainBasis (E : Set X) R n).ext fun k ↦ by
    change (cellularChainBasis C R n).repr
        (cellularChainGroupMap (E : Set X) C hincl (ModuleCat.of R R) n
          (cellularChainBasis (E : Set X) R n k)) i.1 =
      (cellularChainBasis (E : Set X) R n).repr (cellularChainBasis (E : Set X) R n k) i
    simp only [hbasis n k, Module.Basis.repr_self, Finsupp.single_apply]
    exact ite_congr (propext Subtype.val_inj) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hrepr := congrArg (fun v ↦ (cellularChainBasis C R n).repr v i.1) hcomm
  have hfg_apply : (cellularChainBasis C R n).repr
        ((cellularChainGroupMap (E : Set X) C hincl (ModuleCat.of R R) n).hom
          ((cellularDifferential (E : Set X) (ModuleCat.of R R) n).hom
            (cellularChainBasis (E : Set X) R (n + 1) j))) i.1 =
      (cellularChainBasis (E : Set X) R n).repr
        ((cellularDifferential (E : Set X) (ModuleCat.of R R) n).hom
          (cellularChainBasis (E : Set X) R (n + 1) j)) i :=
    DFunLike.congr_fun hfg _
  rw [← cellularIncidence_def C R n i.1 j.1] at hrepr
  rw [hrepr, hfg_apply]
  exact cellularIncidence_def (E : Set X) R n i j

omit [T2Space X] [CWComplex.IsRegular C] in
private def regularEpsilonUnit (R : Type w) [Ring R]
    (ε : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ)
    {n : ℕ} (i : cell C n) (j : cell C (n + 1)) : Rˣ :=
  if ε n i j = 1 then 1 else -1

omit [T2Space X] [CWComplex.IsRegular C] in
private lemma regularEpsilonUnit_val (R : Type w) [Ring R]
    (ε : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ) [IsRegularIncidenceSign C ε]
    {n : ℕ} {i : cell C n} {j : cell C (n + 1)}
    (h : (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩) :
    (regularEpsilonUnit C R ε i j : R) = (ε n i j : R) := by
  rcases IsRegularIncidenceSign.eq_one_or_neg_one_of_lt (C := C) (ε := ε) h with h1 | h1 <;>
    simp [regularEpsilonUnit, h1]

private lemma inductive_step_unitGauge (R : Type w) [CommRing R]
    (ε : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ) [IsRegularIncidenceSign C ε]
    (m : ℕ) (σ_m : cell C m → Rˣ) (σ_succ : cell C (m + 1) → Rˣ)
    (hprev : ∀ (k : cell C m) (i : cell C (m + 1)),
      (ε m k i : R) * (σ_m k : R) = (σ_succ i : R) * cellularIncidence C R m k i)
    (j : cell C (m + 2)) :
    ∃ s : Rˣ, ∀ i : cell C (m + 1),
      (ε (m + 1) i j : R) * (σ_succ i : R) =
        (s : R) * cellularIncidence C R (m + 1) i j := by
  classical
  let F := cellFrontierSubcomplex C (⟨m + 2, j⟩ : FacePoset C)
  have hFI : F.I (m + 1) = {i : cell C (m + 1) | (⟨m + 1, i⟩ : FacePoset C) < ⟨m + 2, j⟩} :=
    cellFrontierSubcomplex_I C ⟨m + 2, j⟩ (m + 1)
  let K := cellularChainComplex (F : Set X) (ModuleCat.of R R)
  have hF_fin : _root_.Finite (cell (F : Set X) (m + 1)) := by
    have hset : (F.I (m + 1)).Finite := by
      rw [hFI]
      exact (regularFaceSupport C (m + 1) j).finite_toSet.subset fun i hi ↦
        Finset.mem_coe.mpr ((mem_regularFaceSupport_iff C).mpr hi)
    exact hset.to_subtype
  let _ : Fintype (cell (F : Set X) (m + 1)) := Fintype.ofFinite _
  have _ : IsEmpty (cell (F : Set X) (m + 2)) :=
    isEmpty_cell_cellFrontierSubcomplex_of_le C ⟨m + 2, j⟩ le_rfl
  have hZ_top : IsZero (K.X (m + 2)) :=
    (cellularChainComplex_X (F : Set X) (ModuleCat.of R R) (m + 2)).symm ▸
      isZero_cellularChainGroup (F : Set X) (m + 2) (ModuleCat.of R R)
  let eCyc := cyclesIsoHomologyOfIsZeroPrev K (m + 1) hZ_top
  have hFEq : (F : Set X) = cellFrontier (C := C) (m + 2) j :=
    (coe_cellFrontierSubcomplex C ⟨m + 2, j⟩).trans (FacePoset.cellFrontier_def _)
  let hHomeo : TopCat.of (F : Set X) ≅ TopCat.sphere.{w} (m + 1) :=
    TopCat.isoOfHomeo <|
      (Homeomorph.setCongr hFEq).trans <|
        (cellFrontierHomeomorphEuclidean (C := C) (m + 2) j).symm.trans Homeomorph.ulift.symm
  let eRank1 : K.cycles (m + 1) ≅ ModuleCat.of R R :=
    eCyc ≪≫
      cellularSingularHomologyIsoOfCWComplex (F : Set X) (ModuleCat.of R R) (m + 1) ≪≫
      ((AlgebraicTopology.singularHomologyFunctor.{w} (ModuleCat.{w} R) (m + 1)).obj
        (ModuleCat.of R R)).mapIso hHomeo ≪≫
      ((reducedSingularHomologySuccIso (ModuleCat.of R R) m).app
        (TopCat.sphere.{w} (m + 1))).symm ≪≫
      reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) (m + 1)
  let eX := eqToIso (cellularChainComplex_X (F : Set X) (ModuleCat.of R R) (m + 1))
  let bF := (cellularChainBasis (F : Set X) R (m + 1)).map eX.symm.toLinearEquiv
  let z₀ : K.X (m + 1) :=
    ∑ i : cell (F : Set X) (m + 1), cellularIncidence C R (m + 1) i.1 j • bF i
  let z₁ : K.X (m + 1) :=
    ∑ i : cell (F : Set X) (m + 1), ((ε (m + 1) i.1 j : R) * (σ_succ i.1 : R)) • bF i
  have hd_mk (coeff : cell C (m + 1) → R)
      (hsum0 : ∀ k : cell (F : Set X) m,
        ∑ i : cell (F : Set X) (m + 1), coeff i.1 * cellularIncidence C R m k.1 i.1 = 0) :
      (K.d (m + 1) m).hom (∑ i : cell (F : Set X) (m + 1), coeff i.1 • bF i) = 0 := by
    rw [cellularChainComplex_d]
    have heq_in : eX.toLinearEquiv (∑ i : cell (F : Set X) (m + 1), coeff i.1 • bF i) =
        ∑ i : cell (F : Set X) (m + 1),
          coeff i.1 • cellularChainBasis (F : Set X) R (m + 1) i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      exact congrArg _ (eX.toLinearEquiv.apply_symm_apply _)
    let eXm := eqToIso (cellularChainComplex_X (F : Set X) (ModuleCat.of R R) m)
    change eXm.inv.hom
      ((cellularDifferential (F : Set X) (ModuleCat.of R R) m).hom (eX.toLinearEquiv _)) = 0
    rw [heq_in]
    suffices hdiff :
        (cellularDifferential (F : Set X) (ModuleCat.of R R) m).hom
          (∑ i : cell (F : Set X) (m + 1),
            coeff i.1 • cellularChainBasis (F : Set X) R (m + 1) i) = 0 by
      rw [hdiff, map_zero]
    apply (cellularChainBasis (F : Set X) R m).repr.injective
    rw [map_zero]
    ext k
    rw [Finsupp.zero_apply, map_sum, map_sum, finsupp_finset_sum_apply]
    have hsum_step : (∑ i : cell (F : Set X) (m + 1),
        (cellularChainBasis (F : Set X) R m).repr
          ((cellularDifferential (F : Set X) (ModuleCat.of R R) m).hom
            (coeff i.1 • cellularChainBasis (F : Set X) R (m + 1) i)) k) =
        ∑ i : cell (F : Set X) (m + 1), coeff i.1 * cellularIncidence C R m k.1 i.1 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          ← cellularIncidence_def, cellularIncidence_subcomplex_aux C F R m k i]
    rw [hsum_step]
    exact hsum0 k
  have hdz₀ : (K.d (m + 1) m).hom z₀ = 0 :=
    hd_mk (fun i ↦ cellularIncidence C R (m + 1) i j) fun k ↦ by
      let T : Finset (cell (F : Set X) (m + 1)) :=
        Finset.univ.filter fun i ↦ i.1 ∈ codimTwoCells C m k.1 j
      have hsub : (∑ i : cell (F : Set X) (m + 1),
          cellularIncidence C R (m + 1) i.1 j * cellularIncidence C R m k.1 i.1) =
          ∑ i ∈ T, cellularIncidence C R (m + 1) i.1 j * cellularIncidence C R m k.1 i.1 :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
          rw [Finset.mem_filter] at hi
          have hnot : i.1 ∉ codimTwoCells C m k.1 j := fun hm ↦ hi ⟨Finset.mem_univ _, hm⟩
          rw [mem_codimTwoCells_iff] at hnot
          have hi_lt : (⟨m + 1, i.1⟩ : FacePoset C) < ⟨m + 2, j⟩ := by simpa [hFI] using i.2
          have hnk : ¬ ((⟨m, k.1⟩ : FacePoset C) < ⟨m + 1, i.1⟩) :=
            fun hlt ↦ hnot ⟨hlt, hi_lt⟩
          rw [cellularIncidence_eq_zero_of_not_lt C R hnk, mul_zero]).symm
      rw [hsub]
      refine (Finset.sum_bij (fun i _ ↦ i.1) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, hFI ▸ ((mem_codimTwoCells_iff C).mp hx).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
        (fun _ _ ↦ rfl)).trans (sum_codimTwoCells_cellularIncidence_mul C R m k.1 j)
  have hdz₁ : (K.d (m + 1) m).hom z₁ = 0 :=
    hd_mk (fun i ↦ (ε (m + 1) i j : R) * (σ_succ i : R)) fun k ↦ by
      have hterm (i : cell C (m + 1)) :
          ((ε (m + 1) i j : R) * (σ_succ i : R)) * cellularIncidence C R m k.1 i =
            (σ_m k.1 : R) * ((ε (m + 1) i j : R) * (ε m k.1 i : R)) := by
        calc ((ε (m + 1) i j : R) * (σ_succ i : R)) * cellularIncidence C R m k.1 i
          _ = (ε (m + 1) i j : R) * ((σ_succ i : R) * cellularIncidence C R m k.1 i) := by ring
          _ = (ε (m + 1) i j : R) * ((ε m k.1 i : R) * (σ_m k.1 : R)) := by rw [hprev k.1 i]
          _ = (σ_m k.1 : R) * ((ε (m + 1) i j : R) * (ε m k.1 i : R)) := by ring
      simp_rw [hterm, ← Finset.mul_sum]
      suffices hsum_inner :
          ∑ i : cell (F : Set X) (m + 1), (ε (m + 1) i.1 j : R) * (ε m k.1 i.1 : R) = 0 by
        rw [hsum_inner, mul_zero]
      have hfin := IsRegularIncidenceSign.finsum_mul_eq_zero (C := C) (ε := ε) m k.1 j
      have hsupp : Function.support (fun i : cell C (m + 1) ↦ ε (m + 1) i j * ε m k.1 i) ⊆
          Set.range (Subtype.val : cell (F : Set X) (m + 1) → cell C (m + 1)) := by
        intro i hi
        rw [Function.mem_support] at hi
        exact ⟨⟨i, hFI ▸ by_contra fun hnot ↦ left_ne_zero_of_mul hi
          (IsRegularIncidenceSign.eq_zero_of_not_lt (C := C) (ε := ε) hnot)⟩, rfl⟩
      rw [finsum_eq_sum_of_support_subset_of_finite _ hsupp (Set.finite_range _)] at hfin
      have hsumZ : ∑ i : cell (F : Set X) (m + 1), ε (m + 1) i.1 j * ε m k.1 i.1 = 0 :=
        (Finset.sum_bij (fun i _ ↦ i.1) (fun _ _ ↦ by simp)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ by
            obtain ⟨i, rfl⟩ := (Set.Finite.mem_toFinset _).mp hx
            exact ⟨i, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)).trans hfin
      have hcast := congrArg (Int.castRingHom R) hsumZ
      rw [map_sum, map_zero] at hcast
      exact (Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; rfl).trans hcast
  have hnext : (ComplexShape.down ℕ).next (m + 1) = m := ChainComplex.next_nat_succ m
  let ζ₀ : K.cycles (m + 1) := K.moduleCatCyclesMk z₀ m hnext hdz₀
  let ζ₁ : K.cycles (m + 1) := K.moduleCatCyclesMk z₁ m hnext hdz₁
  let g : K.X (m + 1) := (K.iCycles (m + 1)).hom (eRank1.inv.hom (1 : R))
  let c₀ : R := eRank1.hom.hom ζ₀
  let c₁ : R := eRank1.hom.hom ζ₁
  have hcycle_eq (z : K.X (m + 1)) (hdz : (K.d (m + 1) m).hom z = 0) :
      z = (eRank1.hom.hom (K.moduleCatCyclesMk z m hnext hdz)) • g := by
    let ζ := K.moduleCatCyclesMk z m hnext hdz
    have hζ : ζ = (eRank1.hom.hom ζ) • eRank1.inv.hom (1 : R) := by
      apply eRank1.toLinearEquiv.injective
      change eRank1.hom.hom ζ = eRank1.hom.hom ((eRank1.hom.hom ζ) • eRank1.inv.hom (1 : R))
      rw [map_smul, Iso.inv_hom_id_apply, smul_eq_mul, mul_one]
    calc z = (K.iCycles (m + 1)).hom ζ := (K.iCycles_moduleCatCyclesMk (m + 1) z m hnext hdz).symm
      _ = (eRank1.hom.hom ζ) • g := by conv_lhs => rw [hζ, map_smul]
  have hz₀_eq : z₀ = c₀ • g := hcycle_eq z₀ hdz₀
  have hz₁_eq : z₁ = c₁ • g := hcycle_eq z₁ hdz₁
  obtain ⟨i₀_val, hi₀_lt⟩ := exists_lt_succ_of_isRegular C j
  let i₀ : cell (F : Set X) (m + 1) := ⟨i₀_val, hFI ▸ hi₀_lt⟩
  have hrepr_sum (coeff : cell C (m + 1) → R) (i : cell (F : Set X) (m + 1)) :
      bF.repr (∑ l : cell (F : Set X) (m + 1), coeff l.1 • bF l) i = coeff i.1 := by
    rw [map_sum, finsupp_finset_sum_apply]
    calc ∑ x : cell (F : Set X) (m + 1), bF.repr (coeff x.1 • bF x) i
      _ = ∑ x : cell (F : Set X) (m + 1), if x = i then coeff x.1 else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
              smul_eq_mul, Finsupp.single_apply]
            split_ifs <;> simp
      _ = coeff i.1 := by simp
  have hc₀_coord : cellularIncidence C R (m + 1) i₀_val j = c₀ * bF.repr g i₀ := by
    have h := congrArg (fun v ↦ bF.repr v i₀) hz₀_eq
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h
    exact (hrepr_sum (fun i ↦ cellularIncidence C R (m + 1) i j) i₀).symm.trans h
  have hc₁_coord : (ε (m + 1) i₀_val j : R) * (σ_succ i₀_val : R) = c₁ * bF.repr g i₀ := by
    have h := congrArg (fun v ↦ bF.repr v i₀) hz₁_eq
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h
    exact (hrepr_sum (fun i ↦ (ε (m + 1) i j : R) * (σ_succ i : R)) i₀).symm.trans h
  have hc₀_unit : IsUnit c₀ :=
    isUnit_of_mul_isUnit_left (hc₀_coord ▸ isUnit_cellularIncidence_of_lt C R hi₀_lt)
  have hc₁_unit : IsUnit c₁ := by
    have hε_unit : IsUnit (ε (m + 1) i₀_val j : R) := by
      rcases IsRegularIncidenceSign.eq_one_or_neg_one_of_lt (C := C) (ε := ε) hi₀_lt
        with h1 | h1 <;> simp [h1]
    exact isUnit_of_mul_isUnit_left (hc₁_coord ▸ hε_unit.mul (σ_succ i₀_val).isUnit)
  let s : Rˣ := hc₁_unit.unit * hc₀_unit.unit⁻¹
  have hs_mul : (s : R) * c₀ = c₁ := by
    calc (s : R) * c₀
      _ = ((hc₁_unit.unit : R) * ((hc₀_unit.unit⁻¹ : Rˣ) : R)) * (hc₀_unit.unit : R) := by
          rw [Units.val_mul, hc₁_unit.unit_spec, hc₀_unit.unit_spec]
      _ = (hc₁_unit.unit : R) * (((hc₀_unit.unit⁻¹ : Rˣ) : R) * (hc₀_unit.unit : R)) :=
          mul_assoc _ _ _
      _ = c₁ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, hc₁_unit.unit_spec]
  have hz_eq : z₁ = (s : R) • z₀ := by rw [hz₁_eq, hz₀_eq, smul_smul, hs_mul]
  refine ⟨s, fun i ↦ ?_⟩
  by_cases hlt : (⟨m + 1, i⟩ : FacePoset C) < ⟨m + 2, j⟩
  · let iF : cell (F : Set X) (m + 1) := ⟨i, hFI ▸ hlt⟩
    have hcoord := congrArg (fun v ↦ bF.repr v iF) hz_eq
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hcoord
    exact (hrepr_sum (fun l ↦ (ε (m + 1) l j : R) * (σ_succ l : R)) iF).symm.trans
      (hcoord.trans (congrArg ((s : R) * ·)
        (hrepr_sum (fun l ↦ cellularIncidence C R (m + 1) l j) iF)))
  · rw [IsRegularIncidenceSign.eq_zero_of_not_lt (C := C) (ε := ε) hlt,
      cellularIncidence_eq_zero_of_not_lt C R hlt, Int.cast_zero, zero_mul, mul_zero]

private lemma unitGauge_step_unique (R : Type w) [CommRing R]
    (ε : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ) [IsRegularIncidenceSign C ε]
    {n : ℕ} {i₀ : cell C n} {j : cell C (n + 1)} (hi₀ : (⟨n, i₀⟩ : FacePoset C) < ⟨n + 1, j⟩)
    (u s : Rˣ) (heq : (ε n i₀ j : R) * (u : R) = (s : R) * cellularIncidence C R n i₀ j) :
    regularEpsilonUnit C R ε i₀ j * u * (isUnit_cellularIncidence_of_lt C R hi₀).unit⁻¹ = s := by
  have hunit : regularEpsilonUnit C R ε i₀ j * u =
      s * (isUnit_cellularIncidence_of_lt C R hi₀).unit := by
    apply Units.ext
    rw [Units.val_mul, regularEpsilonUnit_val C R ε hi₀, Units.val_mul, IsUnit.unit_spec]
    exact heq
  rw [hunit, mul_inv_cancel_right]

/-- **Massey–Lundell–Weingram Canonical Unit-Gauge Theorem over any commutative ring**: for
every Hausdorff regular CW complex `C`, every commutative ring `R`, and every augmented regular
incidence-sign system `ε`, there exists a **unique** unit gauge `σ : ∀ n, cell C n → Rˣ` fixing
all `0`-cells (`σ 0 i = 1`) such that
`(ε n i j : R) * (σ n i : R) = (σ (n + 1) j : R) * cellularIncidence C R n i j` for all
`n, i, j`. -/
theorem existsUnique_unitGauge_eq_cellularIncidence (R : Type w) [CommRing R]
    (ε : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ) [IsRegularIncidenceSign C ε] :
    ∃! σ : ∀ n : ℕ, cell C n → Rˣ,
      (∀ i : cell C 0, σ 0 i = 1) ∧
      ∀ (n : ℕ) (i : cell C n) (j : cell C (n + 1)),
        (ε n i j : R) * (σ n i : R) = (σ (n + 1) j : R) * cellularIncidence C R n i j := by
  classical
  let σ : ∀ n : ℕ, cell C n → Rˣ :=
    Nat.rec (fun _ ↦ 1) fun n σ_n j ↦
      let h := exists_lt_succ_of_isRegular C j
      let i₀ := Classical.choose h
      let hi₀ : (⟨n, i₀⟩ : FacePoset C) < ⟨n + 1, j⟩ := Classical.choose_spec h
      regularEpsilonUnit C R ε i₀ j * σ_n i₀ *
        (isUnit_cellularIncidence_of_lt C R hi₀).unit⁻¹
  have hbase : ∀ (i : cell C 0) (j : cell C 1),
      (ε 0 i j : R) * (σ 0 i).val = (σ 1 j).val * cellularIncidence C R 0 i j := by
    intro i j
    obtain ⟨i_minus, i_plus, hne, _, _, hm_val, hp_val, hother⟩ :=
      exists_endpoints_integralCellularIncidence_zero C j
    rw [integralCellularIncidence_def, cellularIncidence_zero C (ULift.{w} ℤ) i_minus j] at hm_val
    rw [integralCellularIncidence_def, cellularIncidence_zero C (ULift.{w} ℤ) i_plus j] at hp_val
    have hm_pts : ((cellAttachingMap (C := C) j sphereMinus : skeletonObj C 1) : X) ∈
          openCell (C := C) 0 i_minus ∧
        ((cellAttachingMap (C := C) j spherePlus : skeletonObj C 1) : X) ∉
          openCell (C := C) 0 i_minus := by
      by_cases h1 : ((cellAttachingMap (C := C) j sphereMinus : skeletonObj C 1) : X) ∈
          openCell (C := C) 0 i_minus <;>
        by_cases h2 : ((cellAttachingMap (C := C) j spherePlus : skeletonObj C 1) : X) ∈
          openCell (C := C) 0 i_minus
      · simp only [h1, h2, ↓reduceIte] at hm_val; exact absurd hm_val (by decide)
      · exact ⟨h1, h2⟩
      · simp only [h1, h2, ↓reduceIte] at hm_val; exact absurd hm_val (by decide)
      · simp only [h1, h2, ↓reduceIte] at hm_val; exact absurd hm_val (by decide)
    have hp_pts : ((cellAttachingMap (C := C) j sphereMinus : skeletonObj C 1) : X) ∉
          openCell (C := C) 0 i_plus ∧
        ((cellAttachingMap (C := C) j spherePlus : skeletonObj C 1) : X) ∈
          openCell (C := C) 0 i_plus := by
      by_cases h1 : ((cellAttachingMap (C := C) j sphereMinus : skeletonObj C 1) : X) ∈
          openCell (C := C) 0 i_plus <;>
        by_cases h2 : ((cellAttachingMap (C := C) j spherePlus : skeletonObj C 1) : X) ∈
          openCell (C := C) 0 i_plus
      · simp only [h1, h2, ↓reduceIte] at hp_val; exact absurd hp_val (by decide)
      · simp only [h1, h2, ↓reduceIte] at hp_val; exact absurd hp_val (by decide)
      · exact ⟨h1, h2⟩
      · simp only [h1, h2, ↓reduceIte] at hp_val; exact absurd hp_val (by decide)
    have hcR_minus : cellularIncidence C R 0 i_minus j = 1 := by
      rw [cellularIncidence_zero C R i_minus j]; simp [hm_pts.1, hm_pts.2]
    have hcR_plus : cellularIncidence C R 0 i_plus j = -1 := by
      rw [cellularIncidence_zero C R i_plus j]; simp [hp_pts.1, hp_pts.2]
    have hsupp : Function.support (fun k : cell C 0 ↦ ε 0 k j) ⊆
        ({i_minus, i_plus} : Finset (cell C 0)) := by
      intro k hk
      rw [Function.mem_support] at hk
      have hlt_k : (⟨0, k⟩ : FacePoset C) < ⟨1, j⟩ := by_contra fun hnot ↦
        hk (IsRegularIncidenceSign.eq_zero_of_not_lt (C := C) (ε := ε) hnot)
      have hnz := (integralCellularIncidence_ne_zero_iff_lt C).mpr hlt_k
      by_cases h1 : k = i_minus
      · simp [h1]
      · by_cases h2 : k = i_plus
        · simp [h2]
        · exact absurd (hother k h1 h2) hnz
    have hsum_ε := IsRegularIncidenceSign.finsum_zero (C := C) (ε := ε) j
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair hne] at hsum_ε
    have hplus_eq : ε 0 i_plus j = -ε 0 i_minus j := by linarith
    let i₀ := Classical.choose (exists_lt_succ_of_isRegular C j)
    have hi₀ : (⟨0, i₀⟩ : FacePoset C) < ⟨1, j⟩ :=
      Classical.choose_spec (exists_lt_succ_of_isRegular C j)
    have hi₀_cases : i₀ = i_minus ∨ i₀ = i_plus := by
      have hnz := (integralCellularIncidence_ne_zero_iff_lt C).mpr hi₀
      by_cases h1 : i₀ = i_minus
      · exact Or.inl h1
      · by_cases h2 : i₀ = i_plus
        · exact Or.inr h2
        · exact absurd (hother i₀ h1 h2) hnz
    have hσ1 : (σ 1 j).val = (ε 0 i_minus j : R) := by
      change (regularEpsilonUnit C R ε i₀ j * (1 : Rˣ) *
          (isUnit_cellularIncidence_of_lt C R hi₀).unit⁻¹).val = (ε 0 i_minus j : R)
      rw [mul_one, Units.val_mul, regularEpsilonUnit_val C R ε hi₀]
      rcases hi₀_cases with h1 | h2
      · have hu_eq : (isUnit_cellularIncidence_of_lt C R hi₀).unit = 1 :=
          Units.ext ((IsUnit.unit_spec _).trans (by rw [h1, hcR_minus]; rfl))
        rw [hu_eq, inv_one, Units.val_one, mul_one, h1]
      · have hu_eq : (isUnit_cellularIncidence_of_lt C R hi₀).unit = -1 :=
          Units.ext ((IsUnit.unit_spec _).trans (by rw [h2, hcR_plus]; rfl))
        rw [hu_eq, inv_neg, inv_one, Units.val_neg, Units.val_one, h2, hplus_eq, Int.cast_neg]
        ring
    change (ε 0 i j : R) * (1 : Rˣ).val = (σ 1 j).val * cellularIncidence C R 0 i j
    rw [Units.val_one, mul_one, hσ1]
    by_cases h1 : i = i_minus
    · rw [h1, hcR_minus, mul_one]
    · by_cases h2 : i = i_plus
      · rw [h2, hcR_plus, hplus_eq, Int.cast_neg]; ring
      · have hnot : ¬ ((⟨0, i⟩ : FacePoset C) < ⟨1, j⟩) := fun hlt_i ↦
          (integralCellularIncidence_ne_zero_iff_lt C).mpr hlt_i (hother i h1 h2)
        rw [IsRegularIncidenceSign.eq_zero_of_not_lt (C := C) (ε := ε) hnot,
          cellularIncidence_eq_zero_of_not_lt C R hnot, Int.cast_zero, mul_zero]
  have hstep : ∀ (n : ℕ) (i : cell C n) (j : cell C (n + 1)),
      (ε n i j : R) * (σ n i).val = (σ (n + 1) j).val * cellularIncidence C R n i j := by
    intro n
    induction n with
    | zero => exact hbase
    | succ m ih =>
      intro i j
      obtain ⟨s, hs_eq⟩ := inductive_step_unitGauge C R ε m (σ m) (σ (m + 1)) ih j
      let h := exists_lt_succ_of_isRegular C j
      let i₀ := Classical.choose h
      have hs_val : σ (m + 2) j = s :=
        unitGauge_step_unique C R ε (Classical.choose_spec h) (σ (m + 1) i₀) s (hs_eq i₀)
      rw [hs_val]
      exact hs_eq i
  refine ⟨σ, ⟨fun _ ↦ rfl, hstep⟩, ?_⟩
  intro σ' ⟨hσ'₀, hσ'_eq⟩
  funext n
  induction n with
  | zero => funext i; exact hσ'₀ i
  | succ n ih =>
    funext j
    let h := exists_lt_succ_of_isRegular C j
    let i₀ := Classical.choose h
    have heq_j := hσ'_eq n i₀ j
    rw [ih] at heq_j
    exact (unitGauge_step_unique C R ε (Classical.choose_spec h) (σ n i₀) (σ' (n + 1) j)
      heq_j).symm

/-- **Massey–Lundell–Weingram Canonical Sign-Gauge Theorem**: for every Hausdorff regular CW
complex `C` and every augmented regular incidence-sign system `ε` (`IsRegularIncidenceSign C ε`),
there exists a **unique** `{±1}` sign gauge `σ : ∀ n, cell C n → ℤ` fixing all `0`-cells
(`σ 0 i = 1`) such that `ε n i j = σ n i * σ (n + 1) j * integralCellularIncidence C n i j` for
all `n, i, j`. -/
theorem existsUnique_signGauge_eq_integralCellularIncidence
    (ε : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ) [IsRegularIncidenceSign C ε] :
    ∃! σ : ∀ n : ℕ, cell C n → ℤ,
      (∀ i : cell C 0, σ 0 i = 1) ∧
      (∀ (n : ℕ) (i : cell C n), σ n i = 1 ∨ σ n i = -1) ∧
      ∀ (n : ℕ) (i : cell C n) (j : cell C (n + 1)),
        ε n i j = σ n i * σ (n + 1) j * integralCellularIncidence C n i j := by
  have hU := existsUnique_unitGauge_eq_cellularIncidence C (ULift.{w} ℤ) ε
  let σ_U := hU.choose
  have hσ_U := hU.choose_spec.1
  let σ : ∀ n : ℕ, cell C n → ℤ := fun n i ↦ (σ_U n i : ULift.{w} ℤ).down
  have hσ_pm : ∀ (n : ℕ) (i : cell C n), σ n i = 1 ∨ σ n i = -1 := fun n i ↦
    Int.isUnit_iff.mp ((σ_U n i).isUnit.map (ULift.ringEquiv : ULift.{w} ℤ ≃+* ℤ).toRingHom)
  refine ⟨σ, ⟨fun i ↦ by have h0 : σ_U 0 i = 1 := hσ_U.1 i; dsimp only [σ]; rw [h0]; rfl,
    hσ_pm, fun n i j ↦ ?_⟩, ?_⟩
  · have hdown' : ε n i j * σ n i = σ (n + 1) j * integralCellularIncidence C n i j := by
      simpa [σ, integralCellularIncidence_def] using congrArg ULift.down (hσ_U.2 n i j)
    have hsq : σ n i * σ n i = 1 := by rcases hσ_pm n i with h1 | h1 <;> simp [h1]
    calc ε n i j = (ε n i j * σ n i) * σ n i := by rw [mul_assoc, hsq, mul_one]
      _ = (σ (n + 1) j * integralCellularIncidence C n i j) * σ n i := by rw [hdown']
      _ = σ n i * σ (n + 1) j * integralCellularIncidence C n i j := by ring
  · intro σ' ⟨hσ'₀, hσ'_pm, hσ'_eq⟩
    let σ'_U : ∀ n : ℕ, cell C n → (ULift.{w} ℤ)ˣ := fun n i ↦
      { val := ULift.up (σ' n i)
        inv := ULift.up (σ' n i)
        val_inv := ULift.ext (by rcases hσ'_pm n i with h1 | h1 <;> simp [h1])
        inv_val := ULift.ext (by rcases hσ'_pm n i with h1 | h1 <;> simp [h1]) }
    have hU' : σ'_U = σ_U := hU.choose_spec.2 σ'_U
      ⟨fun i ↦ Units.ext (ULift.ext (hσ'₀ i)), fun n i j ↦ ULift.ext (by
        have hsq : σ' n i * σ' n i = 1 := by rcases hσ'_pm n i with h1 | h1 <;> simp [h1]
        have hcalc : ε n i j * σ' n i = σ' (n + 1) j * integralCellularIncidence C n i j := by
          rw [hσ'_eq n i j, show (σ' n i * σ' (n + 1) j * integralCellularIncidence C n i j) *
            σ' n i = (σ' n i * σ' n i) * (σ' (n + 1) j * integralCellularIncidence C n i j) by
            ring, hsq, one_mul]
        simpa [σ'_U, integralCellularIncidence_def] using hcalc)⟩
    funext n i
    exact congrArg (fun u : (ULift.{w} ℤ)ˣ ↦ (u : ULift.{w} ℤ).down)
      (congrFun (congrFun hU' n) i)

/-- **Massey–Lundell–Weingram `{±1}`-Gauge Uniqueness Theorem**: on any Hausdorff regular CW
complex `C`, *any* two augmented regular incidence-sign systems `ε₁` and `ε₂` on `FacePoset C` are
`{±1}`-gauge equivalent. -/
theorem areIncidenceSignGaugeEquivalent_of_isRegularIncidenceSign
    (ε₁ ε₂ : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ)
    [IsRegularIncidenceSign C ε₁] [IsRegularIncidenceSign C ε₂] :
    AreIncidenceSignGaugeEquivalent C ε₁ ε₂ := by
  obtain ⟨σ₁, ⟨_, hσ₁, heq₁⟩, _⟩ := existsUnique_signGauge_eq_integralCellularIncidence C ε₁
  obtain ⟨σ₂, ⟨_, hσ₂, heq₂⟩, _⟩ := existsUnique_signGauge_eq_integralCellularIncidence C ε₂
  exact (AreIncidenceSignGaugeEquivalent.symm ⟨σ₁, hσ₁, heq₁⟩).trans ⟨σ₂, hσ₂, heq₂⟩

end RigidityProof

/-! ### 3. Purely Combinatorial Poset Chain and Cochain Complexes and Singular Comparison -/

section PosetChainReconstruction

variable {X : Type w} [TopologicalSpace X] (C : Set X) {D : Set X} [RelCWComplex C D]
  (ε : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ)

/-- Purely combinatorial boundary column of an `(n + 1)`-cell `j` over a unital ring `R`, defined
solely from `regularFaceSupport C n j` (`FacePoset C`) and an incidence-sign assignment `ε`. -/
def regularPosetBoundaryColumn (R : Type w) [Ring R] (n : ℕ) (j : cell C (n + 1)) :
    cell C n →₀ R := by
  classical
  exact (regularFaceSupport C n j).sum fun i ↦ Finsupp.single i (ε n i j : R)

@[simp, grind =]
theorem regularPosetBoundaryColumn_apply [IsRegularIncidenceSign C ε] (R : Type w) [Ring R]
    (n : ℕ) (j : cell C (n + 1)) (i : cell C n) :
    regularPosetBoundaryColumn C ε R n j i = (ε n i j : R) := by
  classical
  rw [regularPosetBoundaryColumn, finsupp_finset_sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [mem_regularFaceSupport_iff C] at hi
    rw [IsRegularIncidenceSign.eq_zero_of_not_lt (C := C) (ε := ε) hi, Int.cast_zero]

/-- Purely combinatorial `R`-linear boundary map `(cell C (n + 1) →₀ R) →ₗ[R] (cell C n →₀ R)`
induced by `FacePoset C` and `ε`. -/
def regularPosetBoundary (R : Type w) [CommRing R] (n : ℕ) :
    (cell C (n + 1) →₀ R) →ₗ[R] (cell C n →₀ R) :=
  Finsupp.linearCombination R (regularPosetBoundaryColumn C ε R n)

@[simp, grind =]
theorem regularPosetBoundary_single (R : Type w) [CommRing R] (n : ℕ) (j : cell C (n + 1))
    (r : R) :
    regularPosetBoundary C ε R n (Finsupp.single j r) =
      r • regularPosetBoundaryColumn C ε R n j := by
  rw [regularPosetBoundary, Finsupp.linearCombination_single]

theorem regularPosetBoundary_comp_regularPosetBoundary [IsRegularIncidenceSign C ε] (R : Type w)
    [CommRing R] (n : ℕ) :
    (regularPosetBoundary C ε R n).comp (regularPosetBoundary C ε R (n + 1)) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun j ↦ LinearMap.ext_ring ?_
  ext k
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, regularPosetBoundary_single, one_smul,
    LinearMap.zero_apply, Finsupp.zero_apply]
  have hsub : (regularPosetBoundaryColumn C ε R (n + 1) j).support ⊆
      regularFaceSupport C (n + 1) j := by
    intro i hi
    rw [Finsupp.mem_support_iff, regularPosetBoundaryColumn_apply] at hi
    rw [mem_regularFaceSupport_iff]
    exact by_contra fun hnot ↦
      hi (by rw [IsRegularIncidenceSign.eq_zero_of_not_lt (C := C) (ε := ε) hnot, Int.cast_zero])
  have hsum_eq : regularPosetBoundary C ε R n (regularPosetBoundaryColumn C ε R (n + 1) j) =
      ∑ i ∈ regularFaceSupport C (n + 1) j,
        (regularPosetBoundaryColumn C ε R (n + 1) j i) • regularPosetBoundaryColumn C ε R n i :=
    Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ zero_smul _ _)
  rw [hsum_eq, finsupp_finset_sum_apply]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, regularPosetBoundaryColumn_apply]
  have hfin := IsRegularIncidenceSign.finsum_mul_eq_zero (C := C) (ε := ε) n k j
  have hsuppZ : Function.support (fun i : cell C (n + 1) ↦ ε (n + 1) i j * ε n k i) ⊆
      regularFaceSupport C (n + 1) j := by
    intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, mem_regularFaceSupport_iff]
    exact by_contra fun hnot ↦
      left_ne_zero_of_mul hi (IsRegularIncidenceSign.eq_zero_of_not_lt (C := C) (ε := ε) hnot)
  rw [finsum_eq_sum_of_support_subset _ hsuppZ] at hfin
  have hcast := congrArg (Int.castRingHom R) hfin
  rw [map_sum, map_zero] at hcast
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; rfl).trans hcast

/-- The purely combinatorial chain complex `C_*^poset(C, ε; R)` of free `R`-modules on the cells
of `C` with differential `regularPosetBoundary C ε R`. -/
def regularPosetChainComplex [IsRegularIncidenceSign C ε] (R : Type w) [CommRing R] :
    ChainComplex (ModuleCat.{w} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (cell C n →₀ R))
    (fun n ↦ ModuleCat.ofHom (regularPosetBoundary C ε R n))
    fun n ↦ ModuleCat.hom_ext (regularPosetBoundary_comp_regularPosetBoundary C ε R n)

@[simp]
lemma regularPosetChainComplex_X [IsRegularIncidenceSign C ε] (R : Type w) [CommRing R] (n : ℕ) :
    (regularPosetChainComplex C ε R).X n = ModuleCat.of R (cell C n →₀ R) := (rfl)

/-- Purely combinatorial coordinate coboundary `(cell C n → M) →ₗ[k] (cell C (n + 1) → M)`
defined from `regularFaceSupport C n j` and `ε`. -/
def regularPosetCoboundary (k : Type*) [Ring k] (M : Type*) [AddCommGroup M] [Module k M]
    (n : ℕ) : (cell C n → M) →ₗ[k] (cell C (n + 1) → M) where
  toFun φ j := ∑ i ∈ regularFaceSupport C n j, ε n i j • φ i
  map_add' φ ψ := by ext j; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    ext j; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm (ε n i j) c (φ i)

@[simp, grind =]
theorem regularPosetCoboundary_apply (k : Type*) [Ring k] (M : Type*) [AddCommGroup M] [Module k M]
    (n : ℕ) (φ : cell C n → M) (j : cell C (n + 1)) :
    regularPosetCoboundary C ε k M n φ j = ∑ i ∈ regularFaceSupport C n j, ε n i j • φ i := (rfl)

theorem regularPosetCoboundary_comp_regularPosetCoboundary [IsRegularIncidenceSign C ε]
    (k : Type*) [Ring k] (M : Type*) [AddCommGroup M] [Module k M] (n : ℕ) :
    (regularPosetCoboundary C ε k M (n + 1)).comp (regularPosetCoboundary C ε k M n) = 0 := by
  classical
  ext φ j
  simp only [LinearMap.comp_apply, regularPosetCoboundary_apply, LinearMap.zero_apply,
    Pi.zero_apply]
  let S₁ := regularFaceSupport C (n + 1) j
  let S₀ := S₁.biUnion (regularFaceSupport C n)
  calc ∑ i ∈ S₁, ε (n + 1) i j • ∑ l ∈ regularFaceSupport C n i, ε n l i • φ l
    _ = ∑ i ∈ S₁, ε (n + 1) i j • ∑ l ∈ S₀, ε n l i • φ l :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.sum_subset (Finset.subset_biUnion_of_mem (regularFaceSupport C n) hi)
            fun l _ hl ↦ by
              rw [mem_regularFaceSupport_iff] at hl
              rw [IsRegularIncidenceSign.eq_zero_of_not_lt (C := C) (ε := ε) hl, zero_smul]]
    _ = ∑ i ∈ S₁, ∑ l ∈ S₀, (ε (n + 1) i j * ε n l i) • φ l := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ (mul_smul _ _ _).symm
    _ = ∑ l ∈ S₀, (∑ i ∈ S₁, ε (n + 1) i j * ε n l i) • φ l := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_smul).symm
    _ = 0 := Finset.sum_eq_zero fun l _ ↦ by
        have hfin := IsRegularIncidenceSign.finsum_mul_eq_zero (C := C) (ε := ε) n l j
        have hsuppZ : Function.support (fun i : cell C (n + 1) ↦ ε (n + 1) i j * ε n l i) ⊆ S₁ := by
          intro i hi
          rw [Function.mem_support] at hi
          rw [Finset.mem_coe, show S₁ = regularFaceSupport C (n + 1) j from rfl,
            mem_regularFaceSupport_iff]
          exact by_contra fun hnot ↦
            left_ne_zero_of_mul hi (IsRegularIncidenceSign.eq_zero_of_not_lt (C := C) (ε := ε) hnot)
        rw [finsum_eq_sum_of_support_subset _ hsuppZ] at hfin
        rw [hfin, zero_smul]

/-- The purely combinatorial cochain complex `C^*_poset(C, ε; k, M)` on `cell C n → M` with
coboundary `regularPosetCoboundary C ε k M`. -/
def regularPosetCochainComplex [IsRegularIncidenceSign C ε] (k : Type*) [Ring k] (M : Type*)
    [AddCommGroup M] [Module k M] : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of k (cell C n → M))
    (fun n ↦ ModuleCat.ofHom (regularPosetCoboundary C ε k M n))
    fun n ↦ by
      ext φ j
      exact congrFun (LinearMap.congr_fun
        (regularPosetCoboundary_comp_regularPosetCoboundary C ε k M n) φ) j

@[simp]
lemma regularPosetCochainComplex_X [IsRegularIncidenceSign C ε] (k : Type*) [Ring k] (M : Type*)
    [AddCommGroup M] [Module k M] (n : ℕ) :
    (regularPosetCochainComplex C ε k M).X n = ModuleCat.of k (cell C n → M) := (rfl)

@[simp]
lemma regularPosetCochainComplex_d [IsRegularIncidenceSign C ε] (k : Type*) [Ring k] (M : Type*)
    [AddCommGroup M] [Module k M] (n : ℕ) :
    (regularPosetCochainComplex C ε k M).d n (n + 1) =
      eqToHom (regularPosetCochainComplex_X C ε k M n) ≫
        ModuleCat.ofHom (regularPosetCoboundary C ε k M n) ≫
          eqToHom (regularPosetCochainComplex_X C ε k M (n + 1)).symm := by
  exact (CochainComplex.of_d (fun m ↦ ModuleCat.of k (cell C m → M))
    (fun m ↦ ModuleCat.ofHom (regularPosetCoboundary C ε k M m)) n).trans <| by
    change ModuleCat.ofHom _ = 𝟙 _ ≫ ModuleCat.ofHom _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

end PosetChainReconstruction

section DualHomDuality

private abbrev dualHomComplex (k : Type w) [Field k] (K : ChainComplex (ModuleCat.{w} k) ℕ) :
    CochainComplex (ModuleCat.{w} k) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of k (Module.Dual k (K.X n)))
    (fun n ↦ ModuleCat.ofHom ((K.d (n + 1) n).hom.dualMap))
    fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
        LinearMap.comp_apply, LinearMap.dualMap_apply, LinearMap.zero_apply]
      have hdd : (K.d (n + 1) n).hom ((K.d (n + 1 + 1) (n + 1)).hom x) = 0 :=
        K.d_comp_d_apply (n + 1 + 1) (n + 1) n x
      rw [hdd, map_zero]

private lemma dualHomComplex_d (k : Type w) [Field k] (K : ChainComplex (ModuleCat.{w} k) ℕ)
    (n : ℕ) :
    (dualHomComplex k K).d n (n + 1) = ModuleCat.ofHom ((K.d (n + 1) n).hom.dualMap) := by
  dsimp only [dualHomComplex]
  rw [CochainComplex.of_d]

private def dualHomComplexHomologyEquiv (k : Type w) [Field k]
    (K : ChainComplex (ModuleCat.{w} k) ℕ) (n : ℕ) :
    (dualHomComplex k K).homology n ≃ₗ[k] Module.Dual k (K.homology n) := by
  let D := dualHomComplex k K
  have hcycles (φ : D.cycles n) (y : K.X (n + 1)) :
      ((D.iCycles n).hom φ) ((K.d (n + 1) n).hom y) = 0 := by
    have hd := HomologicalComplex.moduleCat_d_iCycles_apply D n (n + 1) φ
    rw [dualHomComplex_d] at hd
    exact congrArg (fun f : Module.Dual k (K.X (n + 1)) ↦ f y) hd
  have hdesc_cond (φ : D.cycles n) :
      K.toCycles (n + 1) n ≫ (K.iCycles n ≫ ModuleCat.ofHom ((D.iCycles n).hom φ)) = 0 := by
    ext y
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply]
    have htc : (K.iCycles n).hom ((K.toCycles (n + 1) n).hom y) = (K.d (n + 1) n).hom y :=
      K.moduleCat_iCycles_toCycles_apply n (n + 1) y
    change ((D.iCycles n).hom φ) ((K.iCycles n).hom ((K.toCycles (n + 1) n).hom y)) = 0
    rw [htc]
    exact hcycles φ y
  let descCyc (φ : D.cycles n) : K.homology n ⟶ ModuleCat.of k k :=
    (CokernelCofork.IsColimit.desc' (K.homologyIsCokernel (n + 1) n (by simp))
      (K.iCycles n ≫ ModuleCat.ofHom ((D.iCycles n).hom φ)) (hdesc_cond φ)).1
  have hdescCyc (φ : D.cycles n) (z : K.cycles n) :
      (descCyc φ).hom (K.homologyπ n z) = ((D.iCycles n).hom φ) ((K.iCycles n).hom z) := by
    have hfac := (CokernelCofork.IsColimit.desc' (K.homologyIsCokernel (n + 1) n (by simp))
      (K.iCycles n ≫ ModuleCat.ofHom ((D.iCycles n).hom φ)) (hdesc_cond φ)).2
    exact ConcreteCategory.congr_hom hfac z
  have hdesc_add (φ₁ φ₂ : D.cycles n) :
      (descCyc (φ₁ + φ₂)).hom = (descCyc φ₁).hom + (descCyc φ₂).hom := by
    refine LinearMap.ext fun h ↦ ?_
    obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n h
    rw [LinearMap.add_apply, hdescCyc (φ₁ + φ₂) z, hdescCyc φ₁ z, hdescCyc φ₂ z, map_add,
      LinearMap.add_apply]
  have hdesc_smul (r : k) (φ : D.cycles n) :
      (descCyc (r • φ)).hom = r • (descCyc φ).hom := by
    refine LinearMap.ext fun h ↦ ?_
    obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n h
    rw [LinearMap.smul_apply, hdescCyc (r • φ) z, hdescCyc φ z, map_smul,
      LinearMap.smul_apply]
  let κCyc : D.cycles n ⟶ ModuleCat.of k (Module.Dual k (K.homology n)) :=
    ModuleCat.ofHom (X := D.cycles n) (Y := ModuleCat.of k (Module.Dual k (K.homology n)))
      { toFun := fun φ ↦ (descCyc φ).hom
        map_add' := fun φ₁ φ₂ ↦ hdesc_add φ₁ φ₂
        map_smul' := fun r φ ↦ hdesc_smul r φ }
  have hcobound : D.toCycles ((ComplexShape.up ℕ).prev n) n ≫ κCyc = 0 := by
    ext ψ h
    obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n h
    change (descCyc ((D.toCycles ((ComplexShape.up ℕ).prev n) n).hom ψ)).hom
      (K.homologyπ n z) = 0
    rw [hdescCyc, D.moduleCat_iCycles_toCycles_apply n ((ComplexShape.up ℕ).prev n) ψ]
    cases n with
    | zero =>
      have hnp : ¬ (ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev 0) 0 := by simp
      rw [D.shape ((ComplexShape.up ℕ).prev 0) 0 hnp]
      rfl
    | succ m =>
      have hp : (ComplexShape.up ℕ).prev (m + 1) = m := by simp
      revert ψ
      rw [hp]
      intro ψ
      rw [dualHomComplex_d]
      change ψ ((K.d (m + 1) m).hom ((K.iCycles (m + 1)).hom z)) = 0
      rw [K.iCycles_d_apply (m + 1) m z, map_zero]
  let κ : D.homology n →ₗ[k] Module.Dual k (K.homology n) :=
    (CokernelCofork.IsColimit.desc'
      (D.homologyIsCokernel ((ComplexShape.up ℕ).prev n) n rfl) κCyc hcobound).1.hom
  have hκ (φ : D.cycles n) (z : K.cycles n) :
      κ (D.homologyπ n φ) (K.homologyπ n z) =
        ((D.iCycles n).hom φ) ((K.iCycles n).hom z) := by
    have hfac := ConcreteCategory.congr_hom
      (CokernelCofork.IsColimit.desc'
        (D.homologyIsCokernel ((ComplexShape.up ℕ).prev n) n rfl) κCyc hcobound).2 φ
    exact (congrArg (fun (f : Module.Dual k (K.homology n)) ↦ f (K.homologyπ n z))
      hfac).trans (hdescCyc φ z)
  refine LinearEquiv.ofBijective κ ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨φ, rfl⟩ := D.moduleCat_homologyπ_surjective n x
    let φ₀ : Module.Dual k (K.X n) := (D.iCycles n).hom φ
    have hkill : ∀ z : K.cycles n, φ₀ ((K.iCycles n).hom z) = 0 := fun z ↦ by
      rw [← hκ φ z, hx]; rfl
    cases n with
    | zero =>
      have hφ0 : φ₀ = 0 := LinearMap.ext fun v ↦ by
        let q := (ComplexShape.down ℕ).next 0
        have hnq : ¬ (ComplexShape.down ℕ).Rel 0 q := by simp [q]
        have hd0 : (K.d 0 q).hom v = 0 := by rw [K.shape 0 q hnq]; rfl
        let z := K.moduleCatCyclesMk v q rfl hd0
        simpa [z, K.iCycles_moduleCatCyclesMk] using hkill z
      have hφ : φ = 0 := D.moduleCat_iCycles_injective 0 (hφ0.trans (map_zero _).symm)
      rw [hφ, map_zero]
    | succ m =>
      let d : K.X (m + 1) →ₗ[k] K.X m := (K.d (m + 1) m).hom
      have hle : LinearMap.ker d ≤ LinearMap.ker φ₀ := fun v hv ↦ by
        rw [LinearMap.mem_ker] at hv ⊢
        let z := K.moduleCatCyclesMk v m (ChainComplex.next_nat_succ m) hv
        simpa [z, K.iCycles_moduleCatCyclesMk] using hkill z
      obtain ⟨W, hRW⟩ := Submodule.exists_isCompl (LinearMap.range d)
      let projR := (LinearMap.range d).projectionOnto W hRW
      let ψ : Module.Dual k (K.X m) :=
        ((LinearMap.ker d).liftQ φ₀ hle).comp (d.quotKerEquivRange.symm.toLinearMap.comp projR)
      have hdψ : (D.d m (m + 1)).hom ψ = φ₀ := by
        rw [dualHomComplex_d]
        ext v
        change ((LinearMap.ker d).liftQ φ₀ hle)
          (d.quotKerEquivRange.symm (projR (d v))) = φ₀ v
        have hmem : d v ∈ LinearMap.range d := LinearMap.mem_range_self d v
        have hproj : projR (d v) = ⟨d v, hmem⟩ :=
          Submodule.projectionOnto_apply_left hRW ⟨d v, hmem⟩
        rw [hproj, LinearMap.quotKerEquivRange_symm_apply_image d v hmem]
        exact (LinearMap.ker d).liftQ_apply φ₀ v
      have hφ : D.toCycles m (m + 1) ψ = φ :=
        D.moduleCat_iCycles_injective (m + 1)
          ((D.moduleCat_iCycles_toCycles_apply (m + 1) m ψ).trans hdψ)
      rw [← hφ]
      exact ConcreteCategory.congr_hom (D.toCycles_comp_homologyπ m (m + 1)) ψ
  · intro f
    let Z := LinearMap.range (K.iCycles n).hom
    obtain ⟨W, hZW⟩ := Submodule.exists_isCompl Z
    let projZ := Z.projectionOnto W hZW
    let eZ := LinearEquiv.ofInjective (K.iCycles n).hom (K.moduleCat_iCycles_injective n)
    let g : Module.Dual k (K.X n) :=
      f.comp ((K.homologyπ n).hom.comp (eZ.symm.toLinearMap.comp projZ))
    have hg : (D.d n (n + 1)).hom g = 0 := by
      rw [dualHomComplex_d]
      ext y
      have htc : (K.d (n + 1) n).hom y = (K.iCycles n).hom (K.toCycles (n + 1) n y) :=
        (K.moduleCat_iCycles_toCycles_apply n (n + 1) y).symm
      change f ((K.homologyπ n).hom (eZ.symm (projZ ((K.d (n + 1) n).hom y)))) = 0
      rw [htc]
      have hproj : projZ ((K.iCycles n).hom (K.toCycles (n + 1) n y)) =
          eZ (K.toCycles (n + 1) n y) :=
        Submodule.projectionOnto_apply_left hZW (eZ (K.toCycles (n + 1) n y))
      rw [hproj, eZ.symm_apply_apply]
      have h0 : (K.homologyπ n).hom (K.toCycles (n + 1) n y) = 0 :=
        ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (n + 1) n) y
      rw [h0, map_zero]
    let φ := D.moduleCatCyclesMk g (n + 1) (by simp) hg
    refine ⟨D.homologyπ n φ, LinearMap.ext fun h ↦ ?_⟩
    obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n h
    rw [hκ φ z, D.iCycles_moduleCatCyclesMk n g (n + 1) (by simp) hg]
    change f ((K.homologyπ n).hom (eZ.symm (projZ ((K.iCycles n).hom z)))) = f (K.homologyπ n z)
    have hproj : projZ ((K.iCycles n).hom z) = eZ z :=
      Submodule.projectionOnto_apply_left hZW (eZ z)
    rw [hproj, eZ.symm_apply_apply]

end DualHomDuality

section TopologicalComparison

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
  [CWComplex.IsRegular C] (ε : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ)
  [IsRegularIncidenceSign C ε]

/-- **Combinatorial reconstruction of the cellular chain complex**: for any Hausdorff regular CW
complex `C`, any augmented regular incidence-sign system `ε` on `FacePoset C`, and any commutative
ring `R`, `regularPosetChainComplex C ε R` is isomorphic to
`cellularChainComplex C (ModuleCat.of R R)`. -/
def regularPosetChainComplexIsoCellular (R : Type w) [CommRing R] :
    regularPosetChainComplex C ε R ≅ cellularChainComplex C (ModuleCat.of R R) := by
  classical
  let σ := (existsUnique_unitGauge_eq_cellularIncidence C R ε).choose
  have hσ := (existsUnique_unitGauge_eq_cellularIncidence C R ε).choose_spec.1
  let diagMap (n : ℕ) : (cell C n →₀ R) →ₗ[R] (cell C n →₀ R) :=
    Finsupp.linearCombination R fun i ↦ Finsupp.single i (σ n i : R)
  let diagInv (n : ℕ) : (cell C n →₀ R) →ₗ[R] (cell C n →₀ R) :=
    Finsupp.linearCombination R fun i ↦ Finsupp.single i ((σ n i)⁻¹ : Rˣ)
  have hdiag_apply (n : ℕ) (x : cell C n →₀ R) (i : cell C n) :
      diagMap n x i = x i * (σ n i : R) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h1 h2 => simp [h1, h2, add_mul]
    | single k r =>
      simp only [diagMap, Finsupp.linearCombination_single, Finsupp.smul_single,
        Finsupp.single_apply, smul_eq_mul]
      split_ifs with hki
      · subst hki; rfl
      · simp
  have hdiag_lr (n : ℕ) : (diagMap n).comp (diagInv n) = LinearMap.id := by
    refine Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring ?_
    simp [diagMap, diagInv, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]
  have hdiag_rl (n : ℕ) : (diagInv n).comp (diagMap n) = LinearMap.id := by
    refine Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring ?_
    simp [diagMap, diagInv, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]
  let diagEquiv (n : ℕ) : (cell C n →₀ R) ≃ₗ[R] (cell C n →₀ R) :=
    LinearEquiv.ofLinearMap (diagMap n) (diagInv n) (hdiag_lr n) (hdiag_rl n)
  let compIso (n : ℕ) :
      (regularPosetChainComplex C ε R).X n ≅ (cellularChainComplex C (ModuleCat.of R R)).X n :=
    eqToIso (regularPosetChainComplex_X C ε R n) ≪≫
      (diagEquiv n).toModuleIso ≪≫
      (cellularChainBasis C R n).repr.symm.toModuleIso ≪≫
      (eqToIso (cellularChainComplex_X C (ModuleCat.of R R) n)).symm
  refine HomologicalComplex.Hom.isoOfComponents compIso ?_
  rintro _ n rfl
  have hd_poset : (regularPosetChainComplex C ε R).d (n + 1) n =
      eqToHom (regularPosetChainComplex_X C ε R (n + 1)) ≫
        ModuleCat.ofHom (regularPosetBoundary C ε R n) ≫
          eqToHom (regularPosetChainComplex_X C ε R n).symm := by
    exact (ChainComplex.of_d (fun m ↦ ModuleCat.of R (cell C m →₀ R))
      (fun m ↦ ModuleCat.ofHom (regularPosetBoundary C ε R m)) n).trans <| by
      change ModuleCat.ofHom _ = 𝟙 _ ≫ ModuleCat.ofHom _ ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
  rw [hd_poset, cellularChainComplex_d]
  dsimp only [compIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
  rw [← cancel_epi (eqToHom (regularPosetChainComplex_X C ε R (n + 1)).symm),
    ← cancel_mono (eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n))]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  apply ModuleCat.hom_ext
  refine Finsupp.lhom_ext' fun j ↦ LinearMap.ext_ring ?_
  apply (cellularChainBasis C R n).repr.injective
  ext i
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have hlhs : (cellularChainBasis C R n).repr
      (((ModuleCat.ofHom (regularPosetBoundary C ε R n) ≫
        (diagEquiv n).toModuleIso.hom ≫
        (cellularChainBasis C R n).repr.symm.toModuleIso.hom)).hom (Finsupp.single j 1)) i =
      diagMap n (regularPosetBoundary C ε R n (Finsupp.single j 1)) i :=
    congrArg (fun f : cell C n →₀ R ↦ f i)
      ((cellularChainBasis C R n).repr.apply_symm_apply
        (diagMap n (regularPosetBoundary C ε R n (Finsupp.single j 1))))
  have hrhs_in : (((diagEquiv (n + 1)).toModuleIso.hom ≫
      (cellularChainBasis C R (n + 1)).repr.symm.toModuleIso.hom).hom (Finsupp.single j 1)) =
      (σ (n + 1) j : R) • cellularChainBasis C R (n + 1) j := by
    change (cellularChainBasis C R (n + 1)).repr.symm (diagMap (n + 1) (Finsupp.single j 1)) = _
    simp [diagMap, Finsupp.linearCombination_single, one_smul]
  rw [hlhs, hdiag_apply, regularPosetBoundary_single, one_smul, regularPosetBoundaryColumn_apply,
    show ((diagEquiv (n + 1)).toModuleIso.hom ≫
      (cellularChainBasis C R (n + 1)).repr.symm.toModuleIso.hom ≫
      cellularDifferential C (ModuleCat.of R R) n).hom (Finsupp.single j 1) =
    (cellularDifferential C (ModuleCat.of R R) n).hom
      ((((diagEquiv (n + 1)).toModuleIso.hom ≫
        (cellularChainBasis C R (n + 1)).repr.symm.toModuleIso.hom)).hom (Finsupp.single j 1))
      from rfl,
    hrhs_in, map_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    ← cellularIncidence_def]
  exact (hσ.2 n i j).symm

/-- **Poset-to-singular homology isomorphism**: for any Hausdorff regular CW complex `C`, any
augmented regular incidence-sign system `ε`, and any commutative ring `R`, the homology of
`regularPosetChainComplex C ε R` is isomorphic to `H_n(C; R)`. -/
def regularPosetHomologyIsoSingular (R : Type w) [CommRing R] (n : ℕ) :
    (regularPosetChainComplex C ε R).homology n ≅
      ((AlgebraicTopology.singularHomologyFunctor.{w} (ModuleCat.{w} R) n).obj
        (ModuleCat.of R R)).obj (TopCat.of C) :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (regularPosetChainComplexIsoCellular C ε R) ≪≫
    cellularSingularHomologyIsoOfCWComplex C (ModuleCat.of R R) n

private def regularPosetCochainComplexIsoDual (k : Type w) [Field k] :
    regularPosetCochainComplex C ε k k ≅
      dualHomComplex k (regularPosetChainComplex C ε k) := by
  classical
  let K := regularPosetChainComplex C ε k
  let eX (m : ℕ) : (cell C m → k) ≃ₗ[k] Module.Dual k (cell C m →₀ k) :=
    Finsupp.llift k k k (cell C m)
  let eqChain (m : ℕ) : K.X m ≅ ModuleCat.of k (cell C m →₀ k) :=
    eqToIso (regularPosetChainComplex_X C ε k m)
  let eqCochain (m : ℕ) :
      (regularPosetCochainComplex C ε k k).X m ≅ ModuleCat.of k (cell C m → k) :=
    eqToIso (regularPosetCochainComplex_X C ε k k m)
  let compIso (m : ℕ) :
      (regularPosetCochainComplex C ε k k).X m ≅ (dualHomComplex k K).X m :=
    eqCochain m ≪≫ (eX m).toModuleIso ≪≫ (eqChain m).toLinearEquiv.dualMap.toModuleIso
  refine HomologicalComplex.Hom.isoOfComponents compIso ?_
  rintro m _ rfl
  have hd_poset : K.d (m + 1) m =
      (eqChain (m + 1)).hom ≫
        ModuleCat.ofHom (regularPosetBoundary C ε k m) ≫
          (eqChain m).inv := by
    exact (ChainComplex.of_d (fun r ↦ ModuleCat.of k (cell C r →₀ k))
      (fun r ↦ ModuleCat.ofHom (regularPosetBoundary C ε k r)) m).trans <| by
      change ModuleCat.ofHom _ = 𝟙 _ ≫ ModuleCat.ofHom _ ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
  rw [regularPosetCochainComplex_d, dualHomComplex_d]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun v ↦ ?_
  let φ₀ : cell C m → k := (eqCochain m).hom.hom φ
  let v₀ : cell C (m + 1) →₀ k := (eqChain (m + 1)).hom.hom v
  have hlhs :
      (((eqToHom (regularPosetCochainComplex_X C ε k k m) ≫
          ModuleCat.ofHom (regularPosetCoboundary C ε k k m) ≫
          eqToHom (regularPosetCochainComplex_X C ε k k (m + 1)).symm) ≫
        (compIso (m + 1)).hom).hom φ) v =
      (eX (m + 1) (regularPosetCoboundary C ε k k m φ₀)) v₀ := by
    simp only [compIso, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearEquiv.toModuleIso_hom, LinearEquiv.coe_coe,
      LinearEquiv.dualMap_apply, ModuleCat.hom_ofHom]
    change (eX (m + 1) ((eqCochain (m + 1)).hom.hom ((eqCochain (m + 1)).inv.hom
      (regularPosetCoboundary C ε k k m φ₀)))) v₀ = _
    have hcc : (eqCochain (m + 1)).hom.hom ((eqCochain (m + 1)).inv.hom
        (regularPosetCoboundary C ε k k m φ₀)) = regularPosetCoboundary C ε k k m φ₀ :=
      ConcreteCategory.congr_hom (eqCochain (m + 1)).inv_hom_id
        (regularPosetCoboundary C ε k k m φ₀)
    rw [hcc]
  have hrhs :
      (((compIso m).hom ≫ ModuleCat.ofHom ((K.d (m + 1) m).hom.dualMap)).hom φ) v =
      (eX m φ₀) (regularPosetBoundary C ε k m v₀) := by
    simp only [compIso, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_ofHom, LinearMap.dualMap_apply, LinearEquiv.toModuleIso_hom,
      LinearEquiv.coe_coe, LinearEquiv.dualMap_apply, hd_poset]
    have hcc : (eqChain m).hom.hom ((eqChain m).inv.hom
        (regularPosetBoundary C ε k m v₀)) = regularPosetBoundary C ε k m v₀ :=
      ConcreteCategory.congr_hom (eqChain m).inv_hom_id (regularPosetBoundary C ε k m v₀)
    change (eX m φ₀) ((eqChain m).hom.hom ((eqChain m).inv.hom
      (regularPosetBoundary C ε k m v₀))) = _
    rw [hcc]
  rw [hlhs, hrhs]
  induction v₀ using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h1 h2 => simp only [map_add, h1, h2]
  | single j r =>
    rw [regularPosetBoundary_single, map_smul, smul_eq_mul]
    simp only [eX, Finsupp.llift_apply, Finsupp.lift_apply, smul_eq_mul,
      regularPosetCoboundary_apply]
    have hsub : (regularPosetBoundaryColumn C ε k m j).support ⊆
        regularFaceSupport C m j := by
      intro i hi
      rw [Finsupp.mem_support_iff, regularPosetBoundaryColumn_apply] at hi
      rw [mem_regularFaceSupport_iff]
      exact by_contra fun hnot ↦
        hi (by rw [IsRegularIncidenceSign.eq_zero_of_not_lt (C := C) (ε := ε) hnot,
          Int.cast_zero])
    rw [Finsupp.sum_single_index (by simp),
      Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ by simp)]
    refine (congrArg (r * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)).symm
    rw [regularPosetBoundaryColumn_apply, zsmul_eq_mul]

/-- **Poset-to-singular cohomology equivalence over a field**: for any Hausdorff regular CW
complex `C`, any augmented regular incidence-sign system `ε`, and any field `k`, the
cohomology of `regularPosetCochainComplex C ε k k` is `k`-linearly equivalent to
`H^n(C; k)`. -/
def regularPosetCohomologyEquivSingular (k : Type w) [Field k] (n : ℕ) :
    (regularPosetCochainComplex C ε k k).homology n ≃ₗ[k]
      (TopCat.of C).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℕ) n).mapIso
    (regularPosetCochainComplexIsoDual C ε k)).toLinearEquiv ≪≫ₗ
    dualHomComplexHomologyEquiv k (regularPosetChainComplex C ε k) n ≪≫ₗ
    (regularPosetHomologyIsoSingular C ε k n).symm.toLinearEquiv.dualMap ≪≫ₗ
    ((TopCat.of C).singularCohomologyDualEquiv (k := k) n).symm

end TopologicalComparison

/-! ### 4. Domain-Authentic `[Nontrivial]` Witnesses and Sharpness -/

section Witnesses

/-- **Positive `[Nontrivial]` witness on `[0, 1]`**: the two-vertex, one-edge CW structure on
`Icc (0 : ℝ) 1` is nontrivial, regular, and realizes `IsRegularIncidenceSign` with opposite
endpoint signs summing to `0`. -/
theorem unitInterval_isRegularIncidenceSign :
    let _ : CWComplex (Icc (0 : ℝ) 1) := Topology.CWComplex.unitIntervalCWComplex
    Nontrivial (Icc (0 : ℝ) 1) ∧
      CWComplex.IsRegular (Icc (0 : ℝ) 1) ∧
      IsRegularIncidenceSign (Icc (0 : ℝ) 1) (integralCellularIncidence (Icc (0 : ℝ) 1)) ∧
      ∀ j : cell (Icc (0 : ℝ) 1) 1,
        ∑ᶠ i : cell (Icc (0 : ℝ) 1) 0, integralCellularIncidence (Icc (0 : ℝ) 1) 0 i j = 0 := by
  let _ : CWComplex (Icc (0 : ℝ) 1) := Topology.CWComplex.unitIntervalCWComplex
  obtain ⟨hnt, hreg, _⟩ := Topology.CWComplex.isRegular_unitInterval
  have _ : CWComplex.IsRegular (Icc (0 : ℝ) 1) := hreg
  exact ⟨hnt, hreg, inferInstance, finsum_integralCellularIncidence_zero (Icc (0 : ℝ) 1)⟩

private def hollowTriangle : AbstractSimplicialComplex (Fin 3) where
  faces := {s : Finset (Fin 3) | s.Nonempty ∧ s.card ≤ 2}
  isRelLowerSet_faces _ ha :=
    ⟨ha.1, fun _ hba hb ↦ ⟨hb, (Finset.card_le_card hba).trans ha.2⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp⟩

/-- **Sharpness of the degree-`0` augmentation axiom**: there exists a finite `1`-dimensional
abstract simplicial complex `K` on `Fin 3` (the hollow triangle `∂Δ²`) whose `[Nontrivial]` regular
CW realization `C = |K|` admits a sign assignment `ε_bad` satisfying strict-face support, `±1`
values on `<`, and `d² = 0` (`finsum_mul_eq_zero`), yet failing the degree-`0` augmentation
condition and **not** `{±1}`-gauge equivalent to `integralCellularIncidence C`. -/
theorem exists_regular_circle_not_gaugeEquivalent_without_augmentation :
    ∃ K : AbstractSimplicialComplex (Fin 3),
      let _ : CWComplex (univ : Set K.Realization) :=
        AbstractSimplicialComplex.realizationCWComplex K
      let C := (univ : Set K.Realization)
      Nontrivial K.Realization ∧
        CWComplex.IsRegular C ∧
        ∃ ε_bad : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ,
          (∀ {n : ℕ} {i : cell C n} {j : cell C (n + 1)},
            ¬ ((⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩) → ε_bad n i j = 0) ∧
          (∀ {n : ℕ} {i : cell C n} {j : cell C (n + 1)},
            (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩ → ε_bad n i j = 1 ∨ ε_bad n i j = -1) ∧
          (∀ (n : ℕ) (k : cell C n) (j : cell C (n + 2)),
            ∑ᶠ i : cell C (n + 1), ε_bad (n + 1) i j * ε_bad n k i = 0) ∧
          ¬ AreIncidenceSignGaugeEquivalent C (integralCellularIncidence C) ε_bad := by
  refine ⟨hollowTriangle, ?_⟩
  let _ : CWComplex (univ : Set hollowTriangle.Realization) :=
    AbstractSimplicialComplex.realizationCWComplex hollowTriangle
  let C := (univ : Set hollowTriangle.Realization)
  have _ : CWComplex.IsRegular C :=
    PaperLib.AbstractSimplicialComplex.isRegular_realizationCWComplex hollowTriangle
  let v0 : cell C 0 := (AbstractSimplicialComplex.realizationCellEquiv hollowTriangle 0).symm
    ⟨⟨{0}, hollowTriangle.singleton_mem 0⟩, by decide⟩
  let v1 : cell C 0 := (AbstractSimplicialComplex.realizationCellEquiv hollowTriangle 0).symm
    ⟨⟨{1}, hollowTriangle.singleton_mem 1⟩, by decide⟩
  let v2 : cell C 0 := (AbstractSimplicialComplex.realizationCellEquiv hollowTriangle 0).symm
    ⟨⟨{2}, hollowTriangle.singleton_mem 2⟩, by decide⟩
  let e01 : cell C 1 := (AbstractSimplicialComplex.realizationCellEquiv hollowTriangle 1).symm
    ⟨⟨{0, 1}, ⟨by simp, by decide⟩⟩, by decide⟩
  let e12 : cell C 1 := (AbstractSimplicialComplex.realizationCellEquiv hollowTriangle 1).symm
    ⟨⟨{1, 2}, ⟨by simp, by decide⟩⟩, by decide⟩
  let e02 : cell C 1 := (AbstractSimplicialComplex.realizationCellEquiv hollowTriangle 1).symm
    ⟨⟨{0, 2}, ⟨by simp, by decide⟩⟩, by decide⟩
  have hv01_ne : v0 ≠ v1 := fun h ↦ by
    have h' := congrArg
      (fun c ↦ ((AbstractSimplicialComplex.realizationCellEquiv hollowTriangle 0) c).1.1) h
    simp only [v0, v1, Equiv.apply_symm_apply] at h'
    exact absurd (Finset.ext_iff.mp h' 0) (by simp)
  have hv10_ne : v1 ≠ v0 := hv01_ne.symm
  have he12_ne : e12 ≠ e01 := fun h ↦ by
    have h' := congrArg
      (fun c ↦ ((AbstractSimplicialComplex.realizationCellEquiv hollowTriangle 1) c).1.1) h
    simp only [e12, e01, Equiv.apply_symm_apply] at h'
    exact absurd (Finset.ext_iff.mp h' 0) (by simp)
  have he02_ne : e02 ≠ e01 := fun h ↦ by
    have h' := congrArg
      (fun c ↦ ((AbstractSimplicialComplex.realizationCellEquiv hollowTriangle 1) c).1.1) h
    simp only [e02, e01, Equiv.apply_symm_apply] at h'
    exact absurd (Finset.ext_iff.mp h' 1) (by simp)
  have hnt : Nontrivial hollowTriangle.Realization := by
    obtain ⟨x₀, hx₀⟩ := openCell_nonempty (C := C) 0 v0
    obtain ⟨x₁, hx₁⟩ := openCell_nonempty (C := C) 0 v1
    refine ⟨x₀, x₁, fun heq ↦ ?_⟩
    subst heq
    exact (disjoint_openCell_of_ne (C := C) (show (⟨0, v0⟩ : Σ n, cell C n) ≠ ⟨0, v1⟩ from
      fun h ↦ hv01_ne (eq_of_heq (Sigma.mk.inj_iff.mp h).2))).notMem_of_mem_left hx₀ hx₁
  have hlt_sub {s₁ s₂ : Finset (Fin 3)} (hs₁ : s₁ ∈ hollowTriangle) (hc₁ : s₁.card = 1)
      (hs₂ : s₂ ∈ hollowTriangle) (hc₂ : s₂.card = 2) (hsub : s₁ ⊂ s₂) :
      (⟨0, (AbstractSimplicialComplex.realizationCellEquiv hollowTriangle 0).symm
          ⟨⟨s₁, hs₁⟩, hc₁⟩⟩ : FacePoset C) <
        ⟨1, (AbstractSimplicialComplex.realizationCellEquiv hollowTriangle 1).symm
          ⟨⟨s₂, hs₂⟩, hc₂⟩⟩ := by
    rw [FacePoset.lt_iff_ssubset, FacePoset.closedCell_def, FacePoset.closedCell_def,
      AbstractSimplicialComplex.closedCell_realizationCellEquiv_symm,
      AbstractSimplicialComplex.closedCell_realizationCellEquiv_symm]
    refine ssubset_iff_subset_not_subset.mpr ⟨fun x hx ↦ hx.trans hsub.subset, fun hrev ↦ ?_⟩
    obtain ⟨y, hy⟩ := openCell_nonempty (C := C) 1
      ((AbstractSimplicialComplex.realizationCellEquiv hollowTriangle 1).symm ⟨⟨s₂, hs₂⟩, hc₂⟩)
    rw [AbstractSimplicialComplex.openCell_realizationCellEquiv_symm, Set.mem_ofPred_eq] at hy
    have hysub : y.1.support ⊆ s₁ :=
      hrev (show y.1.support ⊆ s₂ from hy ▸ Finset.Subset.rfl)
    rw [hy] at hysub
    exact hsub.not_subset hysub
  have h0_01 : (⟨0, v0⟩ : FacePoset C) < ⟨1, e01⟩ := hlt_sub _ _ _ _ (by decide)
  have h1_01 : (⟨0, v1⟩ : FacePoset C) < ⟨1, e01⟩ := hlt_sub _ _ _ _ (by decide)
  have h1_12 : (⟨0, v1⟩ : FacePoset C) < ⟨1, e12⟩ := hlt_sub _ _ _ _ (by decide)
  have h2_12 : (⟨0, v2⟩ : FacePoset C) < ⟨1, e12⟩ := hlt_sub _ _ _ _ (by decide)
  have h2_02 : (⟨0, v2⟩ : FacePoset C) < ⟨1, e02⟩ := hlt_sub _ _ _ _ (by decide)
  have h0_02 : (⟨0, v0⟩ : FacePoset C) < ⟨1, e02⟩ := hlt_sub _ _ _ _ (by decide)
  classical
  let ε_bad : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ := fun n i j ↦
    match n with
    | 0 => if i = v0 ∧ j = e01 then -integralCellularIncidence C 0 i j
           else integralCellularIncidence C 0 i j
    | m + 1 => integralCellularIncidence C (m + 1) i j
  refine ⟨hnt, inferInstance, ε_bad, ?_, ?_, ?_, ?_⟩
  · intro n i j hnot
    cases n with
    | zero =>
      dsimp only [ε_bad]
      rw [integralCellularIncidence_eq_zero_of_not_lt C hnot]; simp
    | succ m => exact integralCellularIncidence_eq_zero_of_not_lt C hnot
  · intro n i j hlt
    cases n with
    | zero =>
      dsimp only [ε_bad]
      split_ifs
      · rcases integralCellularIncidence_eq_one_or_neg_one_of_lt C hlt with h1 | h1
        · exact Or.inr (by rw [h1])
        · exact Or.inl (by rw [h1, neg_neg])
      · exact integralCellularIncidence_eq_one_or_neg_one_of_lt C hlt
    | succ m => exact integralCellularIncidence_eq_one_or_neg_one_of_lt C hlt
  · intro n k j
    have hj_card := ((AbstractSimplicialComplex.realizationCellEquiv hollowTriangle (n + 2)) j).2
    have hj_le := ((AbstractSimplicialComplex.realizationCellEquiv hollowTriangle (n + 2)) j).1.2.2
    omega
  · rintro ⟨σ, hσ, heq⟩
    have hsq0 (v : cell C 0) : σ 0 v * σ 0 v = 1 := by rcases hσ 0 v with a | a <;> simp [a]
    have hsq1 (e : cell C 1) : σ 1 e * σ 1 e = 1 := by rcases hσ 1 e with a | a <;> simp [a]
    let P (δ : ∀ n : ℕ, cell C n → cell C (n + 1) → ℤ) : ℤ :=
      (δ 0 v0 e01 * δ 0 v1 e01) * (δ 0 v1 e12 * δ 0 v2 e12) * (δ 0 v2 e02 * δ 0 v0 e02)
    have hP_gauge : P ε_bad = P (integralCellularIncidence C) := by
      have hprod : P ε_bad = (σ 0 v0 * σ 0 v0) * (σ 0 v1 * σ 0 v1) * (σ 0 v2 * σ 0 v2) *
          (σ 1 e01 * σ 1 e01) * (σ 1 e12 * σ 1 e12) * (σ 1 e02 * σ 1 e02) *
          P (integralCellularIncidence C) := by
        dsimp only [P]
        rw [heq 0 v0 e01, heq 0 v1 e01, heq 0 v1 e12, heq 0 v2 e12, heq 0 v2 e02, heq 0 v0 e02]
        ring
      rw [hprod, hsq0 v0, hsq0 v1, hsq0 v2, hsq1 e01, hsq1 e12, hsq1 e02]; ring
    have hP_neg : P ε_bad = -P (integralCellularIncidence C) := by
      dsimp only [P, ε_bad]
      simp only [and_self, ↓reduceIte, hv10_ne, he12_ne, he02_ne, false_and, and_false]
      ring
    have hP_nz : P (integralCellularIncidence C) ≠ 0 := by
      dsimp only [P]
      exact mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero ((integralCellularIncidence_ne_zero_iff_lt C).mpr h0_01)
            ((integralCellularIncidence_ne_zero_iff_lt C).mpr h1_01))
          (mul_ne_zero ((integralCellularIncidence_ne_zero_iff_lt C).mpr h1_12)
            ((integralCellularIncidence_ne_zero_iff_lt C).mpr h2_12)))
        (mul_ne_zero ((integralCellularIncidence_ne_zero_iff_lt C).mpr h2_02)
          ((integralCellularIncidence_ne_zero_iff_lt C).mpr h0_02))
    have hP0 : P (integralCellularIncidence C) = 0 := by omega
    exact hP_nz hP0

end Witnesses

end PaperLib.AlgebraicTopology.Cellular
