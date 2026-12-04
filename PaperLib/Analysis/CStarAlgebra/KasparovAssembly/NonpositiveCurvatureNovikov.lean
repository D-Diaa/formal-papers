/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.KasparovAssembly.LocalizationIndex
public import PaperLib.Analysis.CStarAlgebra.KasparovAssembly.StrongNovikov
public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.Coarse.BoundedGeometry
public import PaperLib.Topology.Coarse.Maps
public import TauCeti.Topology.MetricSpace.CATZero

import PaperLib.Topology.Coarse.MetricNet
import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated

/-!
# Strong and Coarse Novikov Theorems for Nonpositive Curvature and CAT(0) Spaces

Canonical published external pillars, unconditional bounded-geometry transfer bridges, and
`@[megatheorem_corollary]` consequences (in
`namespace PaperLib.Analysis.CStarAlgebra.KasparovAssembly`, under standard Lean axioms) for
groups and metric spaces associated with proper `CAT(0)` spaces of bounded geometry
(`TauCeti.IsCATZeroSpace`), alongside internal base-case and sharpness checks:

1. **Unconditional bounded-geometry bridges**:
   `hasBoundedGeometry_of_isUniformlyLocallyFinite_isCoarseEquiv` and
   `hasBoundedGeometry_of_cocompact_isIsometricSMul`.
2. **Published external `megatheorem` pillars**:
   * `kasparovSkandalis_strongNovikov_of_isCATZeroSpace` (Kasparov 1988, *Invent. Math.* 91, §5.3;
     Kasparov--Skandalis 2003, *Ann. of Math. (2)* 158, Thm. 1.1 & §6);
   * `yu_kasparovSkandalis_coarseNovikov_of_isCATZeroSpace` (Yu 1997, *K-Theory* 11, §4;
     Kasparov--Skandalis 2003, *Ann. of Math. (2)* 158, §6; Willett--Yu 2020,
     *Higher Index Theory*, Ch. 12).
3. **Standard `@[megatheorem_corollary]` specializations**:
   `strongNovikovConjecture_of_cocompact_isCATZeroSpace` and
   `coarseNovikovConjecture_of_isCoarseEquiv_isCATZeroSpace`.

## Main results

All public declarations below live in `namespace PaperLib.Analysis.CStarAlgebra.KasparovAssembly`:

* `hasBoundedGeometry_of_isUniformlyLocallyFinite_isCoarseEquiv`
* `hasBoundedGeometry_of_cocompact_isIsometricSMul`
* `kasparovSkandalis_strongNovikov_of_isCATZeroSpace`
* `yu_kasparovSkandalis_coarseNovikov_of_isCATZeroSpace`
* `strongNovikovConjecture_of_cocompact_isCATZeroSpace`
* `coarseNovikovConjecture_of_isCoarseEquiv_isCATZeroSpace`

## References

* G. G. Kasparov (1988), *Equivariant KK-theory and the Novikov conjecture*,
  Invent. Math. **91**(1), 147--201, `doi:10.1007/bf01404917`.
* G. Kasparov and G. Skandalis (2003), *Groups acting properly on "bolic" spaces and the
  Novikov conjecture*, Ann. of Math. (2) **158**(1), 165--206, `doi:10.4007/annals.2003.158.165`.
* G. Yu (1997), *Localization algebras and the coarse Baum--Connes conjecture*,
  K-Theory **11**(4), 307--318, `doi:10.1023/a:1007766031161`.
* R. Willett and G. Yu (2020), *Higher Index Theory*, Cambridge Stud. Adv. Math. **189**,
  Cambridge Univ. Press, `doi:10.1017/9781108867351`.
* B. Blackadar (1986), *K-Theory for Operator Algebras*, Springer New York,
  `doi:10.1007/978-1-4613-9572-0`.
* J. Roe (2003), *Lectures on Coarse Geometry*, Amer. Math. Soc., `doi:10.1090/ulect/031`.
-/

public section

open Filter Metric Set Topology
open PaperLib.Analysis.CStarAlgebra.KasparovAssembly.StrongNovikov
open PaperLib.Analysis.CStarAlgebra.KasparovAssembly.LocalizationIndex
open scoped BoundedContinuousFunction SetRel

namespace PaperLib.Analysis.CStarAlgebra.KasparovAssembly

universe u v

/-! ## Section 1: Unconditional Bounded-Geometry Transfer Bridges -/

section BoundedGeometryBridges

/-- **Coarse-equivalence pushforward of bounded geometry**: if a coarse space `X` is uniformly
locally finite and `f : X → Y` is a coarse equivalence, then `Y` has bounded geometry (witnessed by
`Set.range f`). -/
theorem hasBoundedGeometry_of_isUniformlyLocallyFinite_isCoarseEquiv
    {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    [CoarseSpace.IsUniformlyLocallyFinite X] {f : X → Y}
    (hf : CoarseSpace.IsCoarseEquiv f) :
    CoarseSpace.HasBoundedGeometry Y := by
  classical
  refine ⟨⟨Set.range f, hf.isCoarselyDense_range, fun F hF ↦ ?_⟩⟩
  let F' : SetRel Y Y := F.inv ○ F
  have hF' : CoarseSpace.IsControlled F' := hF.inv.comp hF
  let E : SetRel X X := Prod.map f f ⁻¹' F'
  have hE : CoarseSpace.IsControlled E := hf.isCoarseEmbedding.preimage_isControlled hF'
  obtain ⟨m, hm⟩ := CoarseSpace.IsUniformlyLocallyFinite.exists_hasCapacityLE (X := X) hE
  refine ⟨m, fun y ↦ ?_⟩
  rcases (Set.range f ∩ F.image {y}).eq_empty_or_nonempty with hemp |
      ⟨y₀, ⟨x₀, rfl⟩, w₀, hw₀, hw₀y⟩
  · rw [hemp]; simp
  · have hy₀ : (y, f x₀) ∈ F := Set.mem_singleton_iff.mp hw₀ ▸ hw₀y
    have hex : ∀ z : Y, z ∈ Set.range f ∩ F.image {y} → ∃ x : X, f x = z :=
      fun _ hz ↦ hz.1
    let φ : Y → X := fun z ↦
      if hz : z ∈ Set.range f ∩ F.image {y} then Classical.choose (hex z hz) else x₀
    have hmaps : Set.MapsTo φ (Set.range f ∩ F.image {y}) (Set.univ ∩ E.image {x₀}) := by
      intro z hz
      have hfz : f (φ z) = z := by
        simp only [φ, hz, ↓reduceDIte]
        exact Classical.choose_spec (hex z hz)
      rcases hz.2 with ⟨w, hw, hwz⟩
      have hyz : (y, z) ∈ F := Set.mem_singleton_iff.mp hw ▸ hwz
      refine ⟨Set.mem_univ _, x₀, Set.mem_singleton x₀, ?_⟩
      change (f x₀, f (φ z)) ∈ F.inv ○ F
      exact ⟨y, hy₀, hfz.symm ▸ hyz⟩
    have hinj : Set.InjOn φ (Set.range f ∩ F.image {y}) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have hf1 : f (φ z₁) = z₁ := by
        simp only [φ, hz₁, ↓reduceDIte]
        exact Classical.choose_spec (hex z₁ hz₁)
      have hf2 : f (φ z₂) = z₂ := by
        simp only [φ, hz₂, ↓reduceDIte]
        exact Classical.choose_spec (hex z₂ hz₂)
      rw [← hf1, ← hf2, hEq]
    exact (Set.encard_le_encard_of_injOn hmaps hinj).trans (hm x₀)

/-- **Cocompact isometric-action bounded geometry**: every proper metric space `M` admitting an
isometric group action with a compact fundamental domain `K` (`∀ x : M, ∃ γ : Γ, γ • x ∈ K`) has
coarse bounded geometry under `CoarseSpace.ofPseudoMetricSpace M`. -/
theorem hasBoundedGeometry_of_cocompact_isIsometricSMul
    {Γ M : Type*} [Group Γ] [MetricSpace M] [ProperSpace M]
    [MulAction Γ M] [IsIsometricSMul Γ M] {K : Set M}
    (hK : IsCompact K) (hcov : ∀ x : M, ∃ γ : Γ, γ • x ∈ K) :
    @CoarseSpace.HasBoundedGeometry M (CoarseSpace.ofPseudoMetricSpace M) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨m₀, _⟩
  · have hEmpty : IsEmpty M := ⟨fun x ↦ let ⟨_, h⟩ := hcov x; h⟩
    exact @CoarseSpace.hasBoundedGeometry_of_isBounded_univ M
      (CoarseSpace.ofPseudoMetricSpace M)
      (CoarseSpace.isBounded_ofPseudoMetricSpace_iff.mpr
        (Metric.isBounded_iff.mpr ⟨0, fun x _ _ _ ↦ hEmpty.elim x⟩))
  · obtain ⟨B₀, hKB₀⟩ := (Metric.isBounded_iff_subset_closedBall m₀).mp hK.isBounded
    have hcov_ball : ∀ R ≥ 0, ∀ r > 0, ∃ N : ℕ, ∀ x : M,
        ∃ F : Finset M, F.card ≤ N ∧ Metric.closedBall x R ⊆ ⋃ z ∈ F, Metric.ball z r := by
      intro R _ r hr
      have hcomp : IsCompact (Metric.closedBall m₀ (max B₀ 0 + R)) :=
        isCompact_closedBall _ _
      obtain ⟨F₀, hF₀⟩ := hcomp.elim_finite_subcover
        (fun z : M ↦ Metric.ball z r) (fun _ ↦ Metric.isOpen_ball)
        (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self hr⟩)
      refine ⟨F₀.card, fun x ↦ ?_⟩
      obtain ⟨γ, hγ⟩ := hcov x
      refine ⟨F₀.image (fun z ↦ γ⁻¹ • z), Finset.card_image_le, fun y hy ↦ ?_⟩
      have hgx : dist (γ • x) m₀ ≤ max B₀ 0 :=
        (Metric.mem_closedBall.mp (hKB₀ hγ)).trans (le_max_left _ _)
      have hgy : γ • y ∈ Metric.closedBall m₀ (max B₀ 0 + R) := by
        rw [Metric.mem_closedBall]
        calc dist (γ • y) m₀ ≤ dist (γ • y) (γ • x) + dist (γ • x) m₀ := dist_triangle _ _ _
          _ = dist y x + dist (γ • x) m₀ := by rw [(isometry_smul (X := M) γ).dist_eq]
          _ ≤ R + max B₀ 0 := add_le_add (Metric.mem_closedBall.mp hy) hgx
          _ = max B₀ 0 + R := add_comm _ _
      rcases Set.mem_iUnion₂.mp (hF₀ hgy) with ⟨z, hzF₀, hgyz⟩
      refine Set.mem_iUnion₂.mpr ⟨γ⁻¹ • z, Finset.mem_image_of_mem _ hzF₀, ?_⟩
      rw [Metric.mem_ball] at hgyz ⊢
      simpa [smul_smul] using
        ((isometry_smul (X := M) γ⁻¹).dist_eq (γ • y) z).trans_lt hgyz
    obtain ⟨N, hNsep, hNdisc⟩ := Metric.exists_isDiscreteNet M zero_lt_one
    have hNulf : @CoarseSpace.IsUniformlyLocallyFiniteSet M
        (CoarseSpace.ofPseudoMetricSpace M) N :=
      Metric.IsUniformlySeparated.isUniformlyLocallyFiniteSet_of_forall_ball_cover
        hcov_ball ⟨1, zero_lt_one, hNsep⟩
    exact @CoarseSpace.HasBoundedGeometry.mk M (CoarseSpace.ofPseudoMetricSpace M)
      ⟨N, Metric.isNet_iff_isCoarselyDense.mp hNdisc.isNet, hNulf⟩

end BoundedGeometryBridges

/-! ## Section 2: Published Nonpositive-Curvature / CAT(0) Novikov `megatheorem` Pillars -/

section Megatheorems

/-- **Kasparov / Kasparov--Skandalis Strong Novikov Theorem for Proper CAT(0) Actions**:
every second-countable locally compact Hausdorff group `Γ` acting properly and by isometries on a
nonempty proper `CAT(0)` metric space `M` of bounded geometry satisfies the Strong Novikov
Conjecture `StrongNovikovConjecture Γ`.

References: G. G. Kasparov, *Equivariant $KK$-theory and the Novikov conjecture*, Invent. Math. 91
(1988), no. 1, 147--201 (Section 5.3); G. Kasparov and G. Skandalis, *Groups acting properly on
"bolic" spaces and the Novikov conjecture*, Ann. of Math. (2) 158 (2003), no. 1, 165--206
(Theorem 1.1 and Section 6). -/
megatheorem kasparovSkandalis_strongNovikov_of_isCATZeroSpace
    (Γ : Type u) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]
    [T2Space Γ] [SecondCountableTopology Γ]
    (M : Type v) [Nonempty M] [MetricSpace M] [ProperSpace M] [TauCeti.IsCATZeroSpace M]
    [@CoarseSpace.HasBoundedGeometry M (CoarseSpace.ofPseudoMetricSpace M)]
    [MulAction Γ M] [IsIsometricSMul Γ M] [ProperSMul Γ M] :
    StrongNovikovConjecture Γ

/-- **Yu / Kasparov--Skandalis Coarse Novikov Theorem for Proper CAT(0) Spaces**:
every discrete metric space `X` with uniformly locally finite coarse structure that is coarsely
equivalent to a proper `CAT(0)` metric space `M` of bounded geometry satisfies the Coarse Novikov
Conjecture `CoarseNovikovConjecture X`.

References: G. Yu, *Localization algebras and the coarse Baum--Connes conjecture*, $K$-Theory 11
(1997), no. 4, 307--318 (Theorem 4.1, Section 4); G. Kasparov and G. Skandalis, *Groups acting
properly on "bolic" spaces and the Novikov conjecture*, Ann. of Math. (2) 158 (2003), no. 1,
165--206 (Section 6); R. Willett and G. Yu, *Higher Index Theory*, Cambridge Stud. Adv. Math. 189,
Cambridge Univ. Press, 2020 (Chapter 12). -/
megatheorem yu_kasparovSkandalis_coarseNovikov_of_isCATZeroSpace
    (X : Type u) [MetricSpace X] [DiscreteTopology X]
    (hULF : @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X))
    (M : Type v) [MetricSpace M] [ProperSpace M] [TauCeti.IsCATZeroSpace M]
    (hBGM : @CoarseSpace.HasBoundedGeometry M (CoarseSpace.ofPseudoMetricSpace M))
    (f : X → M)
    (hf : @CoarseSpace.IsCoarseEquiv X M
      (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace M) f) :
    CoarseNovikovConjecture X

end Megatheorems

/-! ## Section 3: Standard `@[megatheorem_corollary]` Consequences -/

section Corollaries

/-- **Cocompact CAT(0) Strong Novikov Corollary**: if a second-countable locally compact Hausdorff
group `Γ` acts properly and by isometries on a proper `CAT(0)` space `M` with a nonempty compact
fundamental domain `K`, then `M` automatically has bounded geometry and `Γ` satisfies
`StrongNovikovConjecture Γ`. -/
@[megatheorem_corollary]
theorem strongNovikovConjecture_of_cocompact_isCATZeroSpace
    (Γ : Type u) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]
    [T2Space Γ] [SecondCountableTopology Γ]
    (M : Type v) [MetricSpace M] [ProperSpace M] [TauCeti.IsCATZeroSpace M]
    [MulAction Γ M] [IsIsometricSMul Γ M] [ProperSMul Γ M]
    {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty) (hcov : ∀ x : M, ∃ γ : Γ, γ • x ∈ K) :
    StrongNovikovConjecture Γ := by
  let _ : Nonempty M := ⟨hKne.some⟩
  let _ : @CoarseSpace.HasBoundedGeometry M (CoarseSpace.ofPseudoMetricSpace M) :=
    hasBoundedGeometry_of_cocompact_isIsometricSMul hK hcov
  exact kasparovSkandalis_strongNovikov_of_isCATZeroSpace Γ M

/-- **Coarse-equivalence CAT(0) Coarse Novikov Corollary**: if a discrete uniformly locally finite
metric space `X` is coarsely equivalent to a proper `CAT(0)` space `M`, then `M` automatically has
bounded geometry and `X` satisfies `CoarseNovikovConjecture X`. -/
@[megatheorem_corollary]
theorem coarseNovikovConjecture_of_isCoarseEquiv_isCATZeroSpace
    {X : Type u} [MetricSpace X] [DiscreteTopology X]
    (hULF : @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X))
    {M : Type v} [MetricSpace M] [ProperSpace M] [TauCeti.IsCATZeroSpace M]
    {f : X → M}
    (hf : @CoarseSpace.IsCoarseEquiv X M
      (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace M) f) :
    CoarseNovikovConjecture X := by
  have hBGM : @CoarseSpace.HasBoundedGeometry M (CoarseSpace.ofPseudoMetricSpace M) :=
    @hasBoundedGeometry_of_isUniformlyLocallyFinite_isCoarseEquiv X M
      (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace M) hULF f hf
  exact yu_kasparovSkandalis_coarseNovikov_of_isCATZeroSpace X hULF M hBGM f hf

end Corollaries

/-! ## Section 4: Unmarked Base Cases and Hypothesis-Sharpness Witnesses under Standard Lean
Axioms -/

section BaseAndSharpnessWitnesses

/-- **Unmarked joint-domain witness (under standard Lean axioms)**: all hypotheses of
`kasparovSkandalis_strongNovikov_of_isCATZeroSpace` and
`strongNovikovConjecture_of_cocompact_isCATZeroSpace` hold jointly for `Γ = Multiplicative ℤ`
acting by translations on `M = ℝ` (with fundamental domain `[0, 1]`), and `EuclideanSpace ℝ (Fin 0)`
is a nonempty proper `CAT(0)` space of bounded geometry. -/
private theorem cocompact_catZero_base_witness_int_real :
    let act : MulAction (Multiplicative ℤ) ℝ :=
      { smul := fun n x ↦ x + ((Multiplicative.toAdd n : ℤ) : ℝ)
        one_smul := fun x ↦ by
          change x + ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) = x; simp
        mul_smul := fun m n x ↦ by
          change x + ((Multiplicative.toAdd (m * n) : ℤ) : ℝ) =
            (x + ((Multiplicative.toAdd n : ℤ) : ℝ)) + ((Multiplicative.toAdd m : ℤ) : ℝ)
          simp only [toAdd_mul, Int.cast_add]; ring }
    let _ : MulAction (Multiplicative ℤ) ℝ := act
    (IsTopologicalGroup (Multiplicative ℤ) ∧ LocallyCompactSpace (Multiplicative ℤ) ∧
      T2Space (Multiplicative ℤ) ∧ SecondCountableTopology (Multiplicative ℤ) ∧
      Nonempty ℝ ∧ ProperSpace ℝ ∧ TauCeti.IsCATZeroSpace ℝ ∧
      @CoarseSpace.HasBoundedGeometry ℝ (CoarseSpace.ofPseudoMetricSpace ℝ) ∧
      @IsIsometricSMul (Multiplicative ℤ) ℝ _ act.toSMul ∧
      @ProperSMul (Multiplicative ℤ) ℝ _ _ _ act ∧
      IsCompact (Set.Icc (0 : ℝ) 1) ∧ (Set.Icc (0 : ℝ) 1).Nonempty ∧
      (∀ x : ℝ, ∃ g : Multiplicative ℤ, g • x ∈ Set.Icc (0 : ℝ) 1)) ∧
    (Nonempty (EuclideanSpace ℝ (Fin 0)) ∧ ProperSpace (EuclideanSpace ℝ (Fin 0)) ∧
      TauCeti.IsCATZeroSpace (EuclideanSpace ℝ (Fin 0)) ∧
      @CoarseSpace.HasBoundedGeometry (EuclideanSpace ℝ (Fin 0))
        (CoarseSpace.ofPseudoMetricSpace (EuclideanSpace ℝ (Fin 0)))) := by
  let act : MulAction (Multiplicative ℤ) ℝ :=
    { smul := fun n x ↦ x + ((Multiplicative.toAdd n : ℤ) : ℝ)
      one_smul := fun x ↦ by
        change x + ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) = x; simp
      mul_smul := fun m n x ↦ by
        change x + ((Multiplicative.toAdd (m * n) : ℤ) : ℝ) =
          (x + ((Multiplicative.toAdd n : ℤ) : ℝ)) + ((Multiplicative.toAdd m : ℤ) : ℝ)
        simp only [toAdd_mul, Int.cast_add]; ring }
  let _ : MulAction (Multiplicative ℤ) ℝ := act
  have hconst : ContinuousConstSMul (Multiplicative ℤ) ℝ :=
    ⟨fun n ↦ (continuous_id.add continuous_const :
      Continuous fun x : ℝ ↦ x + ((Multiplicative.toAdd n : ℤ) : ℝ))⟩
  have hpd : ProperlyDiscontinuousSMul (Multiplicative ℤ) ℝ := ⟨fun {K L} hK hL ↦ by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨s, hs⟩ := hL.isBounded.subset_closedBall 0
    refine (Set.Finite.subset ((Set.finite_Icc (⌈-(r + s)⌉ : ℤ) ⌊r + s⌋).preimage
      Multiplicative.toAdd.injective.injOn) fun n ⟨y, ⟨x, hxK, hnx⟩, hyL⟩ ↦ ?_)
    have hx : |x| ≤ r := by simpa [Metric.mem_closedBall, Real.dist_eq] using hr hxK
    have hy : |y| ≤ s := by simpa [Metric.mem_closedBall, Real.dist_eq] using hs hyL
    have hxy : y = x + ((Multiplicative.toAdd n : ℤ) : ℝ) := hnx.symm
    have hnb : |((Multiplicative.toAdd n : ℤ) : ℝ)| ≤ r + s := by
      rw [show ((Multiplicative.toAdd n : ℤ) : ℝ) = y - x by linarith]
      exact (abs_sub y x).trans (by linarith [abs_nonneg x, abs_nonneg y])
    have ⟨hlo, hhi⟩ := abs_le.mp hnb
    exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩⟩
  refine ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨0⟩, inferInstance, inferInstance, CoarseSpace.hasBoundedGeometry_real,
    @IsIsometricSMul.mk (Multiplicative ℤ) ℝ _ act.toSMul
      (fun g ↦ isometry_add_right ((Multiplicative.toAdd g : ℤ) : ℝ)),
    properlyDiscontinuousSMul_iff_properSMul.mp hpd,
    isCompact_Icc, ⟨0, left_mem_Icc.mpr zero_le_one⟩,
    fun x ↦ ⟨Multiplicative.ofAdd (-⌊x⌋), ?_⟩⟩,
    ⟨0⟩, inferInstance, inferInstance, CoarseSpace.hasBoundedGeometry_euclideanSpace 0⟩
  change x + ((Multiplicative.toAdd (Multiplicative.ofAdd (-⌊x⌋)) : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) 1
  simp only [toAdd_ofAdd, Int.cast_neg]
  exact ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩

/-- **Unmarked coarse base-case witness (under standard Lean axioms)**: all hypotheses of
`yu_kasparovSkandalis_coarseNovikov_of_isCATZeroSpace` and
`coarseNovikovConjecture_of_isCoarseEquiv_isCATZeroSpace` hold jointly for `X = ℤ`, `M = ℝ`, and
`f = (Int.cast : ℤ → ℝ)`. -/
private theorem coarse_catZero_base_witness_int_real :
    DiscreteTopology ℤ ∧
    @CoarseSpace.IsUniformlyLocallyFinite ℤ (CoarseSpace.ofPseudoMetricSpace ℤ) ∧
    ProperSpace ℝ ∧ TauCeti.IsCATZeroSpace ℝ ∧
    @CoarseSpace.HasBoundedGeometry ℝ (CoarseSpace.ofPseudoMetricSpace ℝ) ∧
    @CoarseSpace.IsCoarseEquiv ℤ ℝ
      (CoarseSpace.ofPseudoMetricSpace ℤ) (CoarseSpace.ofPseudoMetricSpace ℝ) Int.cast :=
  ⟨inferInstance, CoarseSpace.isUniformlyLocallyFinite_int, inferInstance, inferInstance,
    CoarseSpace.hasBoundedGeometry_real, CoarseSpace.isCoarseEquiv_intCast_real⟩

/-- **Hypothesis-sharpness counterexample for `[Nonempty M]` (under standard Lean axioms)**:
for EVERY group `G` equipped with a topology (in particular every topological group), `Empty`
carries a proper, bounded-geometry `CAT(0)` metric space structure together with an isometric
proper `G`-action. Thus `[Nonempty M]` is strictly indispensable in
`kasparovSkandalis_strongNovikov_of_isCATZeroSpace`. -/
private theorem sharpness_nonempty_empty_catZero_action (G : Type*) [Group G] [TopologicalSpace G] :
    ∃ (m : MetricSpace Empty) (act : MulAction G Empty),
      @ProperSpace Empty m.toPseudoMetricSpace ∧
      @TauCeti.IsCATZeroSpace Empty m.toPseudoMetricSpace ∧
      @CoarseSpace.HasBoundedGeometry Empty
        (@CoarseSpace.ofPseudoMetricSpace Empty m.toPseudoMetricSpace) ∧
      @IsIsometricSMul G Empty m.toPseudoMetricSpace.toPseudoEMetricSpace act.toSMul ∧
      @ProperSMul G Empty _ m.toUniformSpace.toTopologicalSpace _ act := by
  let m : MetricSpace Empty :=
    @MetricSpace.ofDistTopology Empty instTopologicalSpaceEmpty (fun x _ ↦ Empty.elim x)
      (fun x ↦ Empty.elim x) (fun x _ ↦ Empty.elim x) (fun x _ _ ↦ Empty.elim x)
      (fun s ↦ ⟨fun _ x _ ↦ Empty.elim x,
        fun _ ↦ (@Set.eq_empty_of_forall_notMem Empty s fun x _ ↦ Empty.elim x).symm ▸
          isOpen_empty⟩)
      fun x _ ↦ Empty.elim x
  let act : MulAction G Empty :=
    { smul := fun _ x ↦ x
      one_smul := fun x ↦ x.elim
      mul_smul := fun _ _ x ↦ x.elim }
  let hgeod : @TauCeti.IsGeodesicSpace Empty m.toPseudoMetricSpace :=
    ⟨fun x _ ↦ x.elim⟩
  let hcat : @TauCeti.IsCATZeroSpace Empty m.toPseudoMetricSpace :=
    { toIsGeodesicSpace := hgeod
      dist_sq_le_of_dist_eq_half := fun {x} _ _ _ _ ↦ x.elim }
  let hprop : @ProperSpace Empty m.toPseudoMetricSpace :=
    @ProperSpace.mk Empty m.toPseudoMetricSpace fun x r ↦ by
      have hcb : @Metric.closedBall Empty m.toPseudoMetricSpace x r = ∅ :=
        Set.eq_empty_of_forall_notMem fun y _ ↦ y.elim
      rw [hcb]
      exact isCompact_empty
  have hbdd : @Bornology.IsBounded Empty m.toPseudoMetricSpace.toBornology Set.univ :=
    (@Metric.isBounded_iff Empty m.toPseudoMetricSpace Set.univ).mpr
      ⟨0, fun x _ _ _ ↦ x.elim⟩
  have hbg : @CoarseSpace.HasBoundedGeometry Empty
      (@CoarseSpace.ofPseudoMetricSpace Empty m.toPseudoMetricSpace) :=
    @CoarseSpace.hasBoundedGeometry_of_isBounded_univ Empty
      (@CoarseSpace.ofPseudoMetricSpace Empty m.toPseudoMetricSpace)
      ((@CoarseSpace.isBounded_ofPseudoMetricSpace_iff Empty
        m.toPseudoMetricSpace Set.univ).mpr hbdd)
  let hisom : @IsIsometricSMul G Empty m.toPseudoMetricSpace.toPseudoEMetricSpace act.toSMul :=
    ⟨fun _ ↦ @Isometry.of_dist_eq Empty Empty m.toPseudoMetricSpace
      m.toPseudoMetricSpace _ fun x _ ↦ x.elim⟩
  have hpre : ∀ (f : G × Empty → Empty × Empty) (s : Set (Empty × Empty)), f ⁻¹' s = ∅ :=
    fun f s ↦ @Set.eq_empty_of_forall_notMem (G × Empty) (f ⁻¹' s) fun p _ ↦ Empty.elim p.2
  have hproper : @ProperSMul G Empty _ m.toUniformSpace.toTopologicalSpace _ act :=
    @ProperSMul.mk G Empty _ m.toUniformSpace.toTopologicalSpace _ act
      (@IsProperMap.mk (G × Empty) (Empty × Empty)
        (@instTopologicalSpaceProd G Empty _ m.toUniformSpace.toTopologicalSpace)
        (@instTopologicalSpaceProd Empty Empty m.toUniformSpace.toTopologicalSpace
          m.toUniformSpace.toTopologicalSpace) _
        ((@continuous_def (G × Empty) (Empty × Empty)
          (@instTopologicalSpaceProd G Empty _ m.toUniformSpace.toTopologicalSpace)
          (@instTopologicalSpaceProd Empty Empty m.toUniformSpace.toTopologicalSpace
            m.toUniformSpace.toTopologicalSpace) _).mpr fun s _ ↦ by
          rw [hpre _ s]
          exact @isOpen_empty _
            (@instTopologicalSpaceProd G Empty _ m.toUniformSpace.toTopologicalSpace))
        fun _ y _ ↦ Empty.elim y.2)
  exact ⟨m, act, hprop, hcat, hbg, hisom, hproper⟩

/-- **Hypothesis-sharpness counterexamples under standard Lean axioms**:
1. The trivial isometric action of discrete `Multiplicative ℤ` on `ℝ` fails `ProperSMul`;
2. `Multiplicative (ZMod 2)` with the indiscrete topology acts continuously, properly, and
   isometrically on `EuclideanSpace ℝ (Fin 0)` yet fails `T2Space`;
3. `lp (fun _ : ℕ ↦ ℝ) 2` satisfies `TauCeti.IsCATZeroSpace` yet fails `ProperSpace`;
4. `ℕ →ᵇ ℝ` fails `HasBoundedGeometry`, and `ℝ` fails `IsUniformlyLocallyFinite`. -/
private theorem sharpness_properSMul_topology_and_catZero_failures :
    (let act : MulAction (Multiplicative ℤ) ℝ :=
      { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    @IsIsometricSMul (Multiplicative ℤ) ℝ _ act.toSMul ∧
      ¬ @ProperSMul (Multiplicative ℤ) ℝ _ _ _ act) ∧
    (let tInd : TopologicalSpace (Multiplicative (ZMod 2)) := ⊤
    let act : MulAction (Multiplicative (ZMod 2)) (EuclideanSpace ℝ (Fin 0)) :=
      { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    @IsTopologicalGroup (Multiplicative (ZMod 2)) tInd _ ∧
      @LocallyCompactSpace (Multiplicative (ZMod 2)) tInd ∧
      @IsIsometricSMul (Multiplicative (ZMod 2)) (EuclideanSpace ℝ (Fin 0)) _ act.toSMul ∧
      @ProperSMul (Multiplicative (ZMod 2)) (EuclideanSpace ℝ (Fin 0)) tInd _ _ act ∧
      ¬ @T2Space (Multiplicative (ZMod 2)) tInd) ∧
    (TauCeti.IsCATZeroSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ¬ ProperSpace (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
    (¬ @CoarseSpace.HasBoundedGeometry (ℕ →ᵇ ℝ) (CoarseSpace.ofPseudoMetricSpace (ℕ →ᵇ ℝ)) ∧
      ¬ @CoarseSpace.IsUniformlyLocallyFinite ℝ (CoarseSpace.ofPseudoMetricSpace ℝ)) := by
  refine ⟨?_, ?_, ?_,
    CoarseSpace.not_hasBoundedGeometry_boundedContinuousFunction_nat_real,
    CoarseSpace.not_isUniformlyLocallyFinite_real⟩
  · let act : MulAction (Multiplicative ℤ) ℝ :=
      { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    refine ⟨@IsIsometricSMul.mk (Multiplicative ℤ) ℝ _ act.toSMul (fun _ ↦ isometry_id),
      fun hprop ↦ ?_⟩
    have hcomp : IsCompact {g : Multiplicative ℤ | (({x | ∃ y ∈ ({(0 : ℝ)} : Set ℝ),
        act.smul g y = x} : Set ℝ) ∩ ({(0 : ℝ)} : Set ℝ)).Nonempty} :=
      @ProperSMul.isCompact_setOfPred_inter_nonempty ℝ _ (Multiplicative ℤ) _ act _ hprop
        ({(0 : ℝ)}) ({(0 : ℝ)}) isCompact_singleton isCompact_singleton
    have huniv : {g : Multiplicative ℤ | (({x | ∃ y ∈ ({(0 : ℝ)} : Set ℝ),
        act.smul g y = x} : Set ℝ) ∩ ({(0 : ℝ)} : Set ℝ)).Nonempty} = Set.univ := by
      ext g; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, ⟨0, rfl, rfl⟩, rfl⟩⟩
    rw [huniv] at hcomp
    exact Set.infinite_univ hcomp.finite_of_discrete
  · let G := Multiplicative (ZMod 2)
    let tInd : TopologicalSpace G := ⊤
    let act : MulAction G (EuclideanSpace ℝ (Fin 0)) :=
      { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    let hcontMul : @ContinuousMul G tInd _ := ⟨continuous_top⟩
    let hcontInv : @ContinuousInv G tInd _ := ⟨continuous_top⟩
    let htopGrp : @IsTopologicalGroup G tInd _ := @IsTopologicalGroup.mk G tInd _ hcontMul hcontInv
    let hcomp : @CompactSpace G tInd := @Finite.compactSpace G tInd inferInstance
    let hloc : @LocallyCompactSpace G tInd := @LocallyCompactSpace.mk G tInd fun x n hn ↦ by
      rcases (@mem_nhds_iff G tInd x n).mp hn with ⟨t, ht_sub, ht_open, hxt⟩
      have ht_univ : t = Set.univ :=
        ((TopologicalSpace.isOpen_top_iff t).mp ht_open).resolve_left (fun h ↦ by simp [h] at hxt)
      have hn_univ : n = Set.univ := Set.univ_subset_iff.mp (ht_univ ▸ ht_sub)
      exact ⟨Set.univ, @Filter.univ_mem G (@nhds G tInd x), hn_univ ▸ Subset.rfl,
        @CompactSpace.isCompact_univ G tInd hcomp⟩
    have hcont : @Continuous (G × EuclideanSpace ℝ (Fin 0))
        (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0))
        (@instTopologicalSpaceProd G (EuclideanSpace ℝ (Fin 0)) tInd _) _
        (fun gx ↦ (act.smul gx.1 gx.2, gx.2)) :=
      (@continuous_snd G (EuclideanSpace ℝ (Fin 0)) tInd _).prodMk
        (@continuous_snd G (EuclideanSpace ℝ (Fin 0)) tInd _)
    have hcompProd : @CompactSpace (G × EuclideanSpace ℝ (Fin 0))
        (@instTopologicalSpaceProd G (EuclideanSpace ℝ (Fin 0)) tInd _) :=
      @instCompactSpaceProd G (EuclideanSpace ℝ (Fin 0)) tInd _ hcomp inferInstance
    let hproper : @ProperSMul G (EuclideanSpace ℝ (Fin 0)) tInd _ _ act :=
      @ProperSMul.mk G (EuclideanSpace ℝ (Fin 0)) tInd _ _ act
        (@Continuous.isProperMap _ _
          (@instTopologicalSpaceProd G (EuclideanSpace ℝ (Fin 0)) tInd _) _ _
          hcompProd inferInstance hcont)
    refine ⟨htopGrp, hloc,
      @IsIsometricSMul.mk G (EuclideanSpace ℝ (Fin 0)) _ act.toSMul (fun _ ↦ isometry_id),
      hproper, fun ht2 ↦ ?_⟩
    have h01 : (1 : G) ≠ Multiplicative.ofAdd (1 : ZMod 2) := by
      intro h
      have h' : (0 : ZMod 2) = 1 := by simpa using congrArg Multiplicative.toAdd h
      exact absurd h'.symm (by decide : (1 : ZMod 2) ≠ 0)
    obtain ⟨u, v, hu, hv, h1u, h2v, hdisj⟩ := @T2Space.t2 G tInd ht2 _ _ h01
    have hu_univ : u = Set.univ :=
      ((TopologicalSpace.isOpen_top_iff u).mp hu).resolve_left (fun h ↦ by simp [h] at h1u)
    have hv_univ : v = Set.univ :=
      ((TopologicalSpace.isOpen_top_iff v).mp hv).resolve_left (fun h ↦ by simp [h] at h2v)
    exact hdisj.notMem_of_mem_left (hu_univ ▸ mem_univ (1 : G)) (hv_univ ▸ mem_univ (1 : G))
  · refine ⟨TauCeti.instIsCATZeroSpace, fun hprop ↦ ?_⟩
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    have hloc : LocallyCompactSpace E := @locallyCompact_of_proper E _ hprop
    have hfd : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
    have hsum : ∀ (s : Finset ℕ) (f : ℕ → E) (i : ℕ),
        (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := fun s f i ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]
    have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single (2 : ENNReal) n (1 : ℝ)) :=
      linearIndependent_iff'.mpr fun s c hc i hi ↦ by
        classical
        have h0 := congrArg (fun f : E ↦ f i) hc
        rw [hsum, lp.coeFn_zero, Pi.zero_apply] at h0
        have hsingle : (∑ k ∈ s, (c k • lp.single (2 : ENNReal) k (1 : ℝ)) i) = c i := by
          rw [Finset.sum_eq_single i]
          · simp [lp.single_apply]
          · intro k _ hki
            simp [lp.single_apply, Pi.single_eq_of_ne (Ne.symm hki)]
          · intro hni; exact (hni hi).elim
        exact hsingle.symm.trans h0
    exact Infinite.not_finite hli.finite

end BaseAndSharpnessWitnesses

end PaperLib.Analysis.CStarAlgebra.KasparovAssembly
