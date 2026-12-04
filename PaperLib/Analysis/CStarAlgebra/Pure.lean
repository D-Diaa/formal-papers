module

public import PaperLib.Analysis.KasparovAssembly.GroupCStar
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CuntzSemigroup
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.IdealQuotient
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.CStarAlgebra.Ideal

/-!
# Pure and Nowhere Scattered $C^*$-Algebras, Ideal-Quotient Stability, and Amenable Obstruction

Formalizes pure $C^*$-algebras (`CStarAlgebra.IsPureCStarAlgebra`), elementary $C^*$-algebras
(`CStarAlgebra.IsElementaryCStarAlgebra`), and nowhere scattered $C^*$-algebras
(`CStarAlgebra.IsNowhereScattered`), proves that pureness passes to closed two-sided ideals,
quotients, and arbitrary ideal-quotients (`CStarAlgebra.IsPureCStarAlgebra.hasIdealQuotientEquiv`),
deduces that every pure $C^*$-algebra is nowhere scattered
(`CStarAlgebra.IsPureCStarAlgebra.isNowhereScattered`), and proves that for every discrete
amenable group $G$ the reduced group $C^*$-algebra $C^*_r(G)$ admits quotient $\mathbb{C}$ and is
therefore neither nowhere scattered nor pure.

## Main declarations

- `CStarAlgebra.IsAlmostDivisible.of_surjective_map`,
  `CStarAlgebra.IsAlmostUnperforated.of_ideal`, `CStarAlgebra.IsAlmostDivisible.of_ideal`:
  permanence of almost unperforatedness and almost divisibility under quotients and closed
  two-sided ideals.
- `CStarAlgebra.IsPureCStarAlgebra`, `CStarAlgebra.IsPureCStarAlgebra.of_ideal`,
  `CStarAlgebra.IsPureCStarAlgebra.of_surjective_map`,
  `CStarAlgebra.IsPureCStarAlgebra.hasIdealQuotientEquiv`: pure $C^*$-algebras and closure under
  ideal-quotients.
- `CStarAlgebra.IsElementaryCStarAlgebra`, `CStarAlgebra.IsNowhereScattered`,
  `CStarAlgebra.IsPureCStarAlgebra.isNowhereScattered`,
  `CStarAlgebra.IsPureCStarAlgebra.not_of_hasIdealQuotientEquiv_elementary`,
  `CStarAlgebra.not_isNowhereScattered_of_hasIdealQuotientEquiv_elementary`: elementary obstructions
  and nowhere scatteredness of pure $C^*$-algebras.
- `CStarAlgebra.not_isPureCStarAlgebra_reducedGroupCStar_of_amenable`,
  `CStarAlgebra.not_isNowhereScattered_reducedGroupCStar_of_amenable`: Følner trivial
  representation obstruction for discrete amenable groups.
-/

public section
noncomputable section

open Filter Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace Pointwise

universe u v

namespace CStarAlgebra

section IdealAndQuotientPermanence

private lemma surjective_compactStabilization_map {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) (hφ : Function.Surjective φ) :
    Function.Surjective (CompactStabilization.map φ) := by
  classical
  refine NonUnitalStarAlgHom.surjective_of_denseRange ?_
  rw [denseRange_iff_closure_range]
  refine Set.eq_univ_of_univ_subset
    ((CompactStabilization.denseRange_ofFinMat B).closure_eq.symm ▸ closure_mono ?_)
  rintro _ ⟨Y, rfl⟩
  let g : B → A := fun b ↦ if b = 0 then 0 else Function.surjInv hφ b
  have hφg (b : B) : φ (g b) = b := by
    by_cases hb : b = 0 <;> simp [g, hb, Function.surjInv_eq]
  refine ⟨∑ p ∈ Y.toFinsupp.support,
    CompactStabilization.single A p.1 p.2 (g (Y.toFinsupp p)), ?_⟩
  rw [map_sum]
  conv_rhs => rw [FinMat.sum_single Y, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦
    (CompactStabilization.map_single φ p.1 p.2 (g (Y.toFinsupp p))).trans (by rw [hφg]; rfl)

private lemma map_cutDown {C D : Type*} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]
    (ψ : C →⋆ₙₐ[ℂ] D) {a : CompactStabilization C} (ha : 0 ≤ a) {ε : ℝ} (hε : 0 ≤ ε) :
    CompactStabilization.map ψ (cutDown ε a) = cutDown ε (CompactStabilization.map ψ a) := by
  rw [cutDown_def, cutDown_def]
  exact (CompactStabilization.map ψ).map_cfcₙ (cutFun ε) a (continuous_cutFun ε).continuousOn
    (cutFun_zero_of_nonneg hε) (map_continuous _) ha.isSelfAdjoint (map_nonneg _ ha).isSelfAdjoint

private lemma lift_cuntzSemigroup_of_surjective {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) (hφ : Function.Surjective φ)
    (z : CuntzSemigroup B) : ∃ zt : CuntzSemigroup A, CuntzSemigroup.map φ zt = z := by
  have hψ_surj : Function.Surjective (CompactStabilization.map φ) :=
    surjective_compactStabilization_map φ hφ
  induction z with | h c hc =>
  obtain ⟨r, hr⟩ := hψ_surj (CFC.sqrt c)
  refine ⟨CuntzSemigroup.of (star r * r) (star_mul_self_nonneg r), ?_⟩
  rw [CuntzSemigroup.map_of, CuntzSemigroup.of_eq_of_iff,
    show CompactStabilization.map φ (star r * r) = c by
      rw [map_mul, map_star, hr, (CFC.sqrt_nonneg c).isSelfAdjoint.star_eq,
        CFC.sqrt_mul_sqrt_self c hc]]
  exact CuntzEquiv.refl hc

/-- Surjective non-unital $*$-homomorphisms preserve almost divisibility. -/
theorem IsAlmostDivisible.of_surjective_map {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (hA : IsAlmostDivisible A) (φ : A →⋆ₙₐ[ℂ] B)
    (hφ : Function.Surjective φ) : IsAlmostDivisible B := by
  intro x' x hx'x n hn
  obtain ⟨xtilde, rfl⟩ := lift_cuntzSemigroup_of_surjective φ hφ x
  induction xtilde with | h a ha =>
  obtain ⟨ε, hε, hx'le⟩ := (CuntzSemigroup.wayBelow_iff_exists_cutDown
    (map_nonneg (CompactStabilization.map φ) ha)).mp (by simpa [CuntzSemigroup.map_of] using hx'x)
  obtain ⟨yA, hny, hcut⟩ := hA _ _ (CuntzSemigroup.wayBelow_cutDown a ha hε) n hn
  refine ⟨CuntzSemigroup.map φ yA, ?_, ?_⟩
  · simpa only [map_nsmul] using CuntzSemigroup.map_mono φ hny
  · refine hx'le.trans ?_
    simpa only [CuntzSemigroup.map_of, map_cutDown φ ha hε.le, map_nsmul] using
      CuntzSemigroup.map_mono φ hcut

private def idealMatMap {A : Type*} [NonUnitalCStarAlgebra A] (I : TwoSidedIdeal A)
    [IsClosed (I : Set A)] (N : ℕ) :
    CStarMatrix (Fin N) (Fin N) I →⋆ₙₐ[ℂ] CStarMatrix (Fin N) (Fin N) A where
  toFun M := M.map Subtype.val
  map_zero' := by ext i j; rfl
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  map_star' _ := by ext i j; simp [CStarMatrix.star_apply, TwoSidedIdeal.coe_star]
  map_mul' _ _ := by ext i j; simp [CStarMatrix.mul_apply]

private lemma isometry_compactStabilization_map_ideal {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] :
    Isometry (CompactStabilization.map I.starAlgHom) := by
  refine AddMonoidHomClass.isometry_of_norm (CompactStabilization.map I.starAlgHom) fun x ↦ ?_
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_norm.comp (map_continuous _)) continuous_norm
  | ih X =>
    let N := X.bound
    let Y : FinMat A := FinMat.ofMatrix N (idealMatMap I N (X.toMatrix N))
    have hX : CompactStabilization.ofFinMat I X = ∑ p ∈ X.toFinsupp.support,
        CompactStabilization.single I p.1 p.2 (X.toFinsupp p) := by
      conv_lhs => rw [FinMat.sum_single X]
      rw [map_sum]; rfl
    have hfin : (∑ p ∈ X.toFinsupp.support,
        FinMat.single p.1 p.2 ((X.toFinsupp p : I) : A)) = Y := by
      ext i j
      have hsum : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → FinMat A),
          (∑ p ∈ s, f p).toFinsupp (i, j) = ∑ p ∈ s, (f p).toFinsupp (i, j) := fun s f ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a t _ ih => rw [Finset.sum_cons, Finset.sum_cons, FinMat.add_toFinsupp,
            Finsupp.add_apply, ih]
      rw [hsum]
      change (∑ p ∈ X.toFinsupp.support,
        Finsupp.single (p.1, p.2) ((X.toFinsupp p : I) : A) (i, j)) = _
      by_cases hmem : (i, j) ∈ X.toFinsupp.support
      · have hlt := FinMat.lt_bound_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
        rw [Finset.sum_eq_single (i, j)]
        · simp [Y, N, hlt.1, hlt.2, idealMatMap]
        · intro p _ hp
          have hne : (p.1, p.2) ≠ (i, j) := hp
          simp [hne]
        · intro h; exact (h hmem).elim
      · have h0 : X.toFinsupp (i, j) = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [Finset.sum_eq_zero fun p hp ↦ by
          have hne : (p.1, p.2) ≠ (i, j) := fun heq ↦ hmem (heq ▸ hp)
          simp [hne]]
        symm
        simp only [Y, FinMat.ofMatrix_apply]
        split_ifs <;> simp [idealMatMap, h0]
    have heq : CompactStabilization.map I.starAlgHom (CompactStabilization.ofFinMat I X) =
        CompactStabilization.cornerMat A N (idealMatMap I N (X.toMatrix N)) := by
      rw [hX, map_sum]
      change (∑ p ∈ X.toFinsupp.support,
        CompactStabilization.map I.starAlgHom
          (CompactStabilization.single I p.1 p.2 (X.toFinsupp p))) =
        CompactStabilization.ofFinMat A Y
      simp_rw [CompactStabilization.map_single, TwoSidedIdeal.starAlgHom_apply]
      rw [← hfin, map_sum]
      rfl
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    let _ : PartialOrder ↥I := CStarAlgebra.spectralOrder ↥I
    let _ : StarOrderedRing ↥I := CStarAlgebra.spectralOrderedRing ↥I
    calc ‖CompactStabilization.map I.starAlgHom (CompactStabilization.ofFinMat I X)‖
        = ‖CompactStabilization.cornerMat A N (idealMatMap I N (X.toMatrix N))‖ :=
          congrArg norm heq
      _ = ‖idealMatMap I N (X.toMatrix N)‖ := by
          simpa [dist_zero_right] using
            (CompactStabilization.cornerMat_isometry A N).dist_eq
              (idealMatMap I N (X.toMatrix N)) 0
      _ = ‖X.toMatrix N‖ :=
          NonUnitalStarAlgHom.norm_map (idealMatMap I N)
            (fun _ _ h ↦ CStarMatrix.map_injective Subtype.val_injective h) _
      _ = ‖CompactStabilization.cornerMat I N (X.toMatrix N)‖ := by
          simpa [dist_zero_right] using
            ((CompactStabilization.cornerMat_isometry I N).dist_eq (X.toMatrix N) 0).symm
      _ = ‖CompactStabilization.ofFinMat I X‖ := by
          change ‖CompactStabilization.ofFinMat I (FinMat.ofMatrix N (X.toMatrix N))‖ = _
          rw [FinMat.ofMatrix_toMatrix le_rfl]

private lemma mul_single_ideal_mem_range {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] (a : CompactStabilization A) (k l : ℕ) (d : I) :
    a * CompactStabilization.single A k l (d : A) ∈
      Set.range (CompactStabilization.map I.starAlgHom) := by
  have hcl : IsClosed (Set.range (CompactStabilization.map I.starAlgHom)) :=
    (isometry_compactStabilization_map_ideal I).isClosedEmbedding.isClosed_range
  induction a using UniformSpace.Completion.induction_on with
  | hp => exact hcl.preimage (continuous_mul_const _)
  | ih X =>
    let Y : CompactStabilization I := ∑ p ∈ X.toFinsupp.support,
      if p.2 = k then CompactStabilization.single I p.1 l
        ⟨X.toFinsupp p * d.1, I.mul_mem_left _ d.1 d.2⟩
      else 0
    refine ⟨Y, ?_⟩
    have hX : CompactStabilization.ofFinMat A X = ∑ p ∈ X.toFinsupp.support,
        CompactStabilization.single A p.1 p.2 (X.toFinsupp p) := by
      conv_lhs => rw [FinMat.sum_single X]
      rw [map_sum]; rfl
    change CompactStabilization.map I.starAlgHom Y =
      CompactStabilization.ofFinMat A X * CompactStabilization.single A k l (d : A)
    rw [hX, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [CompactStabilization.single_mul_single]
    split_ifs <;> simp [TwoSidedIdeal.starAlgHom_apply]

private lemma mul_mem_range_map_ideal_left {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] (a : CompactStabilization A)
    {y : CompactStabilization A} (hy : y ∈ Set.range (CompactStabilization.map I.starAlgHom)) :
    a * y ∈ Set.range (CompactStabilization.map I.starAlgHom) := by
  have hcl : IsClosed (Set.range (CompactStabilization.map I.starAlgHom)) :=
    (isometry_compactStabilization_map_ideal I).isClosedEmbedding.isClosed_range
  rcases hy with ⟨z, rfl⟩
  induction z using UniformSpace.Completion.induction_on with
  | hp => exact hcl.preimage ((continuous_const_mul a).comp (map_continuous _))
  | ih Y =>
    have hY : CompactStabilization.ofFinMat I Y = ∑ p ∈ Y.toFinsupp.support,
        CompactStabilization.single I p.1 p.2 (Y.toFinsupp p) := by
      conv_lhs => rw [FinMat.sum_single Y]
      rw [map_sum]; rfl
    change a * CompactStabilization.map I.starAlgHom (CompactStabilization.ofFinMat I Y) ∈ _
    rw [hY, map_sum, Finset.mul_sum]
    refine (NonUnitalStarAlgHom.range (CompactStabilization.map I.starAlgHom)).toSubmodule.sum_mem
      fun p _ ↦ ?_
    rw [CompactStabilization.map_single, TwoSidedIdeal.starAlgHom_apply]
    exact mul_single_ideal_mem_range I a p.1 p.2 (Y.toFinsupp p)

private lemma mul_mem_range_map_ideal_right {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] {x : CompactStabilization A}
    (hx : x ∈ Set.range (CompactStabilization.map I.starAlgHom)) (b : CompactStabilization A) :
    x * b ∈ Set.range (CompactStabilization.map I.starAlgHom) := by
  rcases hx with ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := mul_mem_range_map_ideal_left I (star b) ⟨star z, map_star _ z⟩
  refine ⟨star w, ?_⟩
  rw [map_star, hw, star_mul, star_star, star_star]

private def compactStabilizationIdeal {A : Type*} [NonUnitalCStarAlgebra A] (I : TwoSidedIdeal A)
    [IsClosed (I : Set A)] : TwoSidedIdeal (CompactStabilization A) :=
  let φ := CompactStabilization.map I.starAlgHom
  TwoSidedIdeal.mk' (Set.range φ) ⟨0, map_zero φ⟩
    (fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u + v, hu ▸ hv ▸ map_add φ u v⟩)
    (fun ⟨u, hu⟩ ↦ ⟨-u, hu ▸ map_neg φ u⟩)
    (fun a {_} hy ↦ mul_mem_range_map_ideal_left I a hy)
    (fun {_} b hx ↦ mul_mem_range_map_ideal_right I hx b)

private lemma mem_compactStabilizationIdeal_iff {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] {x : CompactStabilization A} :
    x ∈ compactStabilizationIdeal I ↔ x ∈ Set.range (CompactStabilization.map I.starAlgHom) := by
  rw [compactStabilizationIdeal]
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

private lemma isClosed_compactStabilizationIdeal {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] :
    IsClosed ((compactStabilizationIdeal I : TwoSidedIdeal (CompactStabilization A)) :
      Set (CompactStabilization A)) := by
  rw [show ((compactStabilizationIdeal I : TwoSidedIdeal (CompactStabilization A)) :
      Set (CompactStabilization A)) = Set.range (CompactStabilization.map I.starAlgHom) from
    Set.ext fun _ ↦ mem_compactStabilizationIdeal_iff I]
  exact (isometry_compactStabilization_map_ideal I).isClosedEmbedding.isClosed_range

private def compactStabilizationIdealEquiv {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    [IsClosed ((compactStabilizationIdeal I : TwoSidedIdeal (CompactStabilization A)) :
      Set (CompactStabilization A))] :
    CompactStabilization I ≃⋆ₐ[ℂ] ↥(compactStabilizationIdeal I) :=
  let φ := CompactStabilization.map I.starAlgHom
  { __ := Equiv.ofBijective
      (fun z ↦ (⟨φ z, (mem_compactStabilizationIdeal_iff I).mpr ⟨z, rfl⟩⟩ :
        ↥(compactStabilizationIdeal I)))
      ⟨fun _ _ h ↦ (isometry_compactStabilization_map_ideal I).injective (congrArg Subtype.val h),
       fun ⟨_, hy⟩ ↦ by
         obtain ⟨z, rfl⟩ := (mem_compactStabilizationIdeal_iff I).mp hy
         exact ⟨z, rfl⟩⟩
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul φ _ _)
    map_add' := fun _ _ ↦ Subtype.ext (map_add φ _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul φ _ _)
    map_star' := fun _ ↦ Subtype.ext (map_star φ _) }

private lemma coe_compactStabilizationIdealEquiv_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    [IsClosed ((compactStabilizationIdeal I : TwoSidedIdeal (CompactStabilization A)) :
      Set (CompactStabilization A))] (z : CompactStabilization I) :
    (compactStabilizationIdealEquiv I z : CompactStabilization A) =
      CompactStabilization.map I.starAlgHom z := rfl

private lemma cuntzSemigroup_map_le_iff_of_ideal {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] {x y : CuntzSemigroup I} :
    CuntzSemigroup.map I.starAlgHom x ≤ CuntzSemigroup.map I.starAlgHom y ↔ x ≤ y := by
  have _ : IsClosed ((compactStabilizationIdeal I : TwoSidedIdeal (CompactStabilization A)) :
      Set (CompactStabilization A)) := isClosed_compactStabilizationIdeal I
  induction x with | h a ha => induction y with | h b hb =>
  rw [CuntzSemigroup.map_of, CuntzSemigroup.map_of, CuntzSemigroup.le_of_iff,
    CuntzSemigroup.le_of_iff]
  let e := compactStabilizationIdealEquiv I
  have heb : (0 : ↥(compactStabilizationIdeal I)) ≤ e b :=
    Subtype.coe_le_coe.mp (by
      change (0 : CompactStabilization A) ≤ (e b : CompactStabilization A)
      rw [coe_compactStabilizationIdealEquiv_apply]
      exact map_nonneg (CompactStabilization.map I.starAlgHom) hb)
  rw [← coe_compactStabilizationIdealEquiv_apply I a,
    ← coe_compactStabilizationIdealEquiv_apply I b,
    cuntzSubequiv_coe_ideal_iff (compactStabilizationIdeal I) heb,
    cuntzSubequiv_map_equiv_iff e]

private lemma exists_eq_cuntzSemigroup_map_of_le_ideal {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] {yA : CuntzSemigroup A} {x : CuntzSemigroup I}
    (h : yA ≤ CuntzSemigroup.map I.starAlgHom x) :
    ∃ yI : CuntzSemigroup I, CuntzSemigroup.map I.starAlgHom yI = yA := by
  induction yA with | h s hs => induction x with | h b hb =>
  rw [CuntzSemigroup.map_of, CuntzSemigroup.le_of_iff] at h
  have hsK : s ∈ compactStabilizationIdeal I :=
    @mem_ideal_of_cuntzSubequiv (CompactStabilization A) _ (compactStabilizationIdeal I)
      (isClosed_compactStabilizationIdeal I) s (CompactStabilization.map I.starAlgHom b)
      ((mem_compactStabilizationIdeal_iff I).mpr ⟨b, rfl⟩) h
  obtain ⟨s₀, rfl⟩ := (mem_compactStabilizationIdeal_iff I).mp hsK
  have hs₀_nn : 0 ≤ s₀ :=
    (NonUnitalStarAlgHom.map_le_map_iff (CompactStabilization.map I.starAlgHom)
      (isometry_compactStabilization_map_ideal I).injective).mp (by simpa [map_zero] using hs)
  exact ⟨CuntzSemigroup.of s₀ hs₀_nn, (CuntzSemigroup.map_of I.starAlgHom s₀ hs₀_nn)⟩

/-- Every closed two-sided ideal of an almost unperforated $C^*$-algebra is almost unperforated.
-/
theorem IsAlmostUnperforated.of_ideal {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] (hA : IsAlmostUnperforated A) :
    IsAlmostUnperforated I := by
  intro k n hnk x y hxy
  rw [← cuntzSemigroup_map_le_iff_of_ideal I]
  refine hA k n hnk _ _ ?_
  simpa only [← map_nsmul] using CuntzSemigroup.map_mono I.starAlgHom hxy

/-- Every closed two-sided ideal of an almost divisible $C^*$-algebra is almost divisible. -/
theorem IsAlmostDivisible.of_ideal {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] (hA : IsAlmostDivisible A) :
    IsAlmostDivisible I := by
  intro x' x hx'x n hn
  obtain ⟨yA, hny, hx'y⟩ := hA _ _ (CuntzSemigroup.map_wayBelow I.starAlgHom hx'x) n hn
  have hy_le : yA ≤ CuntzSemigroup.map I.starAlgHom x := by
    have h1 : yA ≤ n • yA := by
      simpa only [one_nsmul] using CuntzSemigroup.nsmul_le_nsmul hn le_rfl
    exact h1.trans hny
  obtain ⟨yI, rfl⟩ := exists_eq_cuntzSemigroup_map_of_le_ideal I hy_le
  refine ⟨yI, ?_, ?_⟩
  · rw [← cuntzSemigroup_map_le_iff_of_ideal I, map_nsmul]; exact hny
  · rw [← cuntzSemigroup_map_le_iff_of_ideal I, map_nsmul]; exact hx'y

end IdealAndQuotientPermanence

section PureAndElementary

/-- A complex $C^*$-algebra $A$ is *pure* if its Cuntz semigroup $\mathrm{Cu}(A)$ is both almost
unperforated and almost divisible. -/
@[expose] def IsPureCStarAlgebra (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  IsAlmostUnperforated A ∧ IsAlmostDivisible A

/-- Definitional unfolding of `CStarAlgebra.IsPureCStarAlgebra`. -/
lemma isPureCStarAlgebra_def (A : Type*) [NonUnitalCStarAlgebra A] :
    IsPureCStarAlgebra A = (IsAlmostUnperforated A ∧ IsAlmostDivisible A) := rfl

/-- Characterization of `CStarAlgebra.IsPureCStarAlgebra`. -/
@[grind =] lemma isPureCStarAlgebra_iff (A : Type*) [NonUnitalCStarAlgebra A] :
    IsPureCStarAlgebra A ↔ IsAlmostUnperforated A ∧ IsAlmostDivisible A := Iff.rfl

/-- Invariance of pureness under $*$-isomorphisms. -/
theorem isPureCStarAlgebra_iff_of_starAlgEquiv {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    IsPureCStarAlgebra A ↔ IsPureCStarAlgebra B :=
  and_congr (isAlmostUnperforated_iff_of_starAlgEquiv e) (isAlmostDivisible_iff_of_starAlgEquiv e)

/-- Pureness passes to closed two-sided ideals. -/
theorem IsPureCStarAlgebra.of_ideal {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] (hA : IsPureCStarAlgebra A) :
    IsPureCStarAlgebra I :=
  ⟨hA.1.of_ideal I, hA.2.of_ideal I⟩

/-- Pureness passes to quotients / surjective $*$-homomorphic images. -/
theorem IsPureCStarAlgebra.of_surjective_map {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (hA : IsPureCStarAlgebra A) (φ : A →⋆ₙₐ[ℂ] B)
    (hφ : Function.Surjective φ) : IsPureCStarAlgebra B :=
  ⟨hA.1.of_surjective_map φ hφ, hA.2.of_surjective_map φ hφ⟩

/-- Pureness passes to arbitrary ideal-quotients $I / J$. -/
theorem IsPureCStarAlgebra.hasIdealQuotientEquiv {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (hA : IsPureCStarAlgebra A) (h : HasIdealQuotientEquiv A B) :
    IsPureCStarAlgebra B := by
  rcases h with ⟨I, J, hI, hJ, -, ⟨iso⟩⟩
  have _ : IsClosed ((J.comap I.starAlgHom : TwoSidedIdeal I) : Set I) :=
    @TwoSidedIdeal.isClosed_comap_starAlgHom A _ I J hI hJ
  have hI_pure : IsPureCStarAlgebra I := hA.of_ideal I
  have hQ_pure : IsPureCStarAlgebra (I ⧸ J.comap I.starAlgHom) :=
    hI_pure.of_surjective_map (TwoSidedIdeal.Quotient.mkStarAlgHom _)
      (TwoSidedIdeal.Quotient.mkStarAlgHom_surjective _)
  exact (isPureCStarAlgebra_iff_of_starAlgEquiv iso).mp hQ_pure

/-- A complex $C^*$-algebra $A$ is *elementary* if it is $*$-isomorphic to $\mathcal{K}(H)$ for a
complex Hilbert space $H$. -/
@[expose] def IsElementaryCStarAlgebra (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
    Nonempty (A ≃⋆ₐ[ℂ] ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ H))

/-- Definitional unfolding of `CStarAlgebra.IsElementaryCStarAlgebra`. -/
lemma isElementaryCStarAlgebra_def (A : Type u) [NonUnitalCStarAlgebra A] :
    IsElementaryCStarAlgebra A =
      (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
        Nonempty (A ≃⋆ₐ[ℂ] ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ H))) := rfl

/-- Characterization of `CStarAlgebra.IsElementaryCStarAlgebra`. -/
lemma isElementaryCStarAlgebra_iff (A : Type u) [NonUnitalCStarAlgebra A] :
    IsElementaryCStarAlgebra A ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
        Nonempty (A ≃⋆ₐ[ℂ] ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ H)) := Iff.rfl

/-- Elementariness is preserved by $*$-isomorphisms. -/
theorem IsElementaryCStarAlgebra.of_starAlgEquiv {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) (hA : IsElementaryCStarAlgebra A) :
    IsElementaryCStarAlgebra B := by
  rcases hA with ⟨H, _, _, _, ⟨iso⟩⟩
  exact ⟨H, inferInstance, inferInstance, inferInstance, ⟨e.symm.trans iso⟩⟩

/-- Every compact operator algebra $\mathcal{K}(H)$ is elementary. -/
theorem isElementaryCStarAlgebra_compactTwoSidedIdeal (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    IsElementaryCStarAlgebra ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ H) :=
  ⟨H, inferInstance, inferInstance, inferInstance, ⟨StarAlgEquiv.refl ℂ _⟩⟩

private lemma hasFiniteRange_rankOne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u v : H) :
    ((InnerProductSpace.rankOne ℂ u v : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  have hfactor : ((InnerProductSpace.rankOne ℂ u v : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      (ContinuousLinearMap.toSpanSingleton ℂ u).toLinearMap ∘ₗ
        (innerSL ℂ v).toLinearMap := rfl
  rw [hfactor]
  exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _

private def complexEquivCompactPUnit :
    ℂ ≃⋆ₐ[ℂ] ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ
      (lp (fun _ : PUnit.{u + 1} ↦ ℂ) 2)) := by
  let H := lp (fun _ : PUnit.{u + 1} ↦ ℂ) 2
  let e : H := PaperLib.ell2Basis PUnit.{u + 1} PUnit.unit
  have he_norm : ‖e‖ = 1 := PaperLib.norm_ell2Basis PUnit.unit
  have he_proj : IsStarProjection (InnerProductSpace.rankOne ℂ e e) :=
    InnerProductSpace.isStarProjection_rankOne_self he_norm
  have hrank_mem (c : ℂ) :
      c • InnerProductSpace.rankOne ℂ e e ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H :=
    TwoSidedIdeal.smul_mem_of_isClosed _ c
      (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr
        (hasFiniteRange_rankOne e e).isCompactOperator)
  have hvec (v : H) : v = v PUnit.unit • e := by
    ext x
    rcases x with ⟨⟩
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, PaperLib.ell2Basis_apply_self, mul_one]
  have hT_eq (T : H →L[ℂ] H) : T = (T e PUnit.unit) • InnerProductSpace.rankOne ℂ e e := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    conv_lhs => rw [hvec v]
    rw [map_smul]
    conv_lhs => rw [hvec (T e)]
    rw [smul_apply, InnerProductSpace.rankOne_apply]
    have hin : ⟪e, v⟫_ℂ = v PUnit.unit := PaperLib.inner_ell2Basis_left PUnit.unit v
    rw [hin, smul_smul, smul_smul, mul_comm]
  refine
    { toFun := fun c ↦ ⟨c • InnerProductSpace.rankOne ℂ e e, hrank_mem c⟩
      invFun := fun K ↦ (K : H →L[ℂ] H) e PUnit.unit
      left_inv := fun c ↦ by
        change (c • InnerProductSpace.rankOne ℂ e e) e PUnit.unit = c
        rw [smul_apply, InnerProductSpace.rankOne_apply,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e, he_norm]
        have h1 : ((1 : ℝ) : ℂ) ^ 2 = (1 : ℂ) := by norm_num
        change (c • (((1 : ℝ) : ℂ) ^ 2 • e)) PUnit.unit = c
        rw [h1, one_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        dsimp only [e]
        rw [PaperLib.ell2Basis_apply_self, mul_one]
      right_inv := fun K ↦ Subtype.ext (hT_eq K.1).symm
      map_mul' := fun a b ↦ Subtype.ext <| by
        change (a * b) • InnerProductSpace.rankOne ℂ e e =
          (a • InnerProductSpace.rankOne ℂ e e) * (b • InnerProductSpace.rankOne ℂ e e)
        rw [smul_mul_smul_comm, he_proj.isIdempotentElem.eq]
      map_add' := fun a b ↦ Subtype.ext <| by simp [add_smul]
      map_smul' := fun c a ↦ Subtype.ext <| by
        change (c • a) • InnerProductSpace.rankOne ℂ e e =
          c • (a • InnerProductSpace.rankOne ℂ e e)
        exact smul_assoc c a _
      map_star' := fun c ↦ Subtype.ext <| by
        change star c • InnerProductSpace.rankOne ℂ e e =
          star (c • InnerProductSpace.rankOne ℂ e e)
        rw [star_smul, he_proj.isSelfAdjoint.star_eq] }

/-- $\mathbb{C}$ is an elementary $C^*$-algebra ($\mathbb{C} \simeq_* \mathcal{K}(\mathbb{C})$). -/
theorem isElementaryCStarAlgebra_complex : IsElementaryCStarAlgebra ℂ :=
  (isElementaryCStarAlgebra_compactTwoSidedIdeal (lp (fun _ : PUnit.{1} ↦ ℂ) 2)).of_starAlgEquiv
    complexEquivCompactPUnit.{0}.symm

/-- A complex $C^*$-algebra $A$ is *nowhere scattered* if none of its nonzero ideal-quotients is
elementary. -/
@[expose] def IsNowhereScattered (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ (B : Type u) [NonUnitalCStarAlgebra B],
    HasIdealQuotientEquiv A B → IsElementaryCStarAlgebra B → Subsingleton B

/-- Definitional unfolding of `CStarAlgebra.IsNowhereScattered`. -/
lemma isNowhereScattered_def (A : Type u) [NonUnitalCStarAlgebra A] :
    IsNowhereScattered A =
      (∀ (B : Type u) [NonUnitalCStarAlgebra B],
        HasIdealQuotientEquiv A B → IsElementaryCStarAlgebra B → Subsingleton B) := rfl

/-- Characterization of `CStarAlgebra.IsNowhereScattered`. -/
lemma isNowhereScattered_iff (A : Type u) [NonUnitalCStarAlgebra A] :
    IsNowhereScattered A ↔
      ∀ (B : Type u) [NonUnitalCStarAlgebra B],
        HasIdealQuotientEquiv A B → IsElementaryCStarAlgebra B → Subsingleton B := Iff.rfl

/-- Nowhere scatteredness is invariant under $*$-isomorphisms. -/
theorem isNowhereScattered_iff_of_starAlgEquiv {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    IsNowhereScattered A ↔ IsNowhereScattered B :=
  ⟨fun hA C _ hBC hC ↦ hA C (hBC.congr_left e.symm) hC,
   fun hB C _ hAC hC ↦ hB C (hAC.congr_left e) hC⟩

/-- No nonzero elementary $C^*$-algebra is almost divisible. -/
theorem IsElementaryCStarAlgebra.not_isAlmostDivisible {A : Type u} [NonUnitalCStarAlgebra A]
    [Nontrivial A] (hA : IsElementaryCStarAlgebra A) : ¬ IsAlmostDivisible A := by
  rcases hA with ⟨H, _, _, _, ⟨e⟩⟩
  have _ : Nontrivial ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ H) :=
    let ⟨x, y, hxy⟩ := exists_pair_ne A
    ⟨⟨e x, e y, e.injective.ne hxy⟩⟩
  have _ : Nontrivial H := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact false_of_nontrivial_of_subsingleton ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ H)
  rw [isAlmostDivisible_iff_of_starAlgEquiv e]
  exact not_isAlmostDivisible_compactTwoSidedIdeal H

/-- No nonzero elementary $C^*$-algebra is pure. -/
theorem IsElementaryCStarAlgebra.not_isPureCStarAlgebra {A : Type u} [NonUnitalCStarAlgebra A]
    [Nontrivial A] (hA : IsElementaryCStarAlgebra A) : ¬ IsPureCStarAlgebra A :=
  fun hp ↦ hA.not_isAlmostDivisible hp.2

/-- $\mathbb{C}$ is not a pure $C^*$-algebra. -/
theorem not_isPureCStarAlgebra_complex : ¬ IsPureCStarAlgebra ℂ :=
  isElementaryCStarAlgebra_complex.not_isPureCStarAlgebra

/-- Every pure $C^*$-algebra is nowhere scattered. -/
theorem IsPureCStarAlgebra.isNowhereScattered {A : Type u} [NonUnitalCStarAlgebra A]
    (hA : IsPureCStarAlgebra A) : IsNowhereScattered A := by
  intro B _ hIQ hElem
  by_contra hsub
  rw [not_subsingleton_iff_nontrivial] at hsub
  exact hElem.not_isPureCStarAlgebra (hA.hasIdealQuotientEquiv hIQ)

/-- Existence of a nonzero elementary ideal-quotient prevents pureness (cross-universe). -/
theorem IsPureCStarAlgebra.not_of_hasIdealQuotientEquiv_elementary {A : Type u} {B : Type v}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [Nontrivial B]
    (hIQ : HasIdealQuotientEquiv A B) (hElem : IsElementaryCStarAlgebra B) :
    ¬ IsPureCStarAlgebra A :=
  fun hA ↦ hElem.not_isPureCStarAlgebra (hA.hasIdealQuotientEquiv hIQ)

/-- Existence of a nonzero elementary ideal-quotient witnesses failure of nowhere scatteredness. -/
theorem not_isNowhereScattered_of_hasIdealQuotientEquiv_elementary {A B : Type u}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [Nontrivial B]
    (hIQ : HasIdealQuotientEquiv A B) (hElem : IsElementaryCStarAlgebra B) :
    ¬ IsNowhereScattered A := by
  intro hNS
  have _ : Subsingleton B := hNS B hIQ hElem
  exact false_of_nontrivial_of_subsingleton B

end PureAndElementary

section AmenableReducedObstruction

private def trivGroupAlg (G : Type*) [Group G] : MonoidAlgebra ℂ G →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ G 1

@[simp] private lemma trivGroupAlg_single {G : Type*} [Group G] (g : G) (c : ℂ) :
    trivGroupAlg G (MonoidAlgebra.single g c) = c := by
  simp [trivGroupAlg]

private lemma trivGroupAlg_apply {G : Type*} [Group G] (x : MonoidAlgebra ℂ G) :
    trivGroupAlg G x = ∑ g ∈ x.coeff.support, x.coeff g := by
  classical
  have hx : x = ∑ g ∈ x.coeff.support, MonoidAlgebra.single g (x.coeff g) := by
    simpa [Finsupp.sum] using (MonoidAlgebra.sum_coeff_single x).symm
  conv_lhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun g _ ↦ trivGroupAlg_single g (x.coeff g)

private lemma ell2FinsetIndicator_norm_sq {G : Type*} (F : Finset G) :
    let ξ : lp (fun _ : G ↦ ℂ) 2 := ∑ h ∈ F, PaperLib.ell2Basis G h
    ‖ξ‖ ^ 2 = (F.card : ℝ) := by
  classical
  intro ξ
  have hin : ⟪ξ, ξ⟫_ℂ = (F.card : ℂ) := by
    dsimp only [ξ]
    rw [sum_inner]
    trans ∑ _ ∈ F, (1 : ℂ)
    · refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [PaperLib.inner_ell2Basis_left, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single h]
      · simp
      · intro k _ hkh; simp [PaperLib.ell2Basis_apply_of_ne (Ne.symm hkh)]
      · intro hc; exact (hc hh).elim
    · simp
  have hC : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ((F.card : ℝ) : ℂ) := by
    calc ((‖ξ‖ ^ 2 : ℝ) : ℂ) = (‖ξ‖ : ℂ) ^ 2 := by push_cast; rfl
      _ = ⟪ξ, ξ⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ξ).symm
      _ = ((F.card : ℝ) : ℂ) := by rw [hin]; push_cast; rfl
  exact Complex.ofReal_injective hC

private lemma leftRegular_ell2FinsetIndicator_sub_norm_sq {G : Type*} [Group G] [DecidableEq G]
    (F : Finset G) (g : G) :
    let ξ : lp (fun _ : G ↦ ℂ) 2 := ∑ h ∈ F, PaperLib.ell2Basis G h
    ‖PaperLib.leftRegularCLM G g ξ - ξ‖ ^ 2 ≤ ((symmDiff (g • F) F).card : ℝ) := by
  intro ξ
  let δ := PaperLib.leftRegularCLM G g ξ - ξ
  have hξ (x : G) : ξ x = if x ∈ F then 1 else 0 := by
    dsimp only [ξ]
    rw [lp.coeFn_sum, Finset.sum_apply]
    by_cases hx : x ∈ F
    · simp only [hx, ↓reduceIte]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [PaperLib.ell2Basis_apply_of_ne (Ne.symm hyx)]
      · intro hc; exact (hc hx).elim
    · simp only [hx, ↓reduceIte]
      exact Finset.sum_eq_zero fun y hy ↦ by
        have hne : x ≠ y := fun h ↦ hx (h ▸ hy)
        simp [PaperLib.ell2Basis_apply_of_ne hne]
  have hδ (x : G) : δ x = (if x ∈ g • F then (1 : ℂ) else 0) - (if x ∈ F then 1 else 0) := by
    change PaperLib.leftRegularCLM G g ξ x - ξ x = _
    rw [PaperLib.leftRegularCLM_apply, hξ, hξ]
    have hmem : g⁻¹ * x ∈ F ↔ x ∈ g • F :=
      ⟨fun h ↦ Finset.mem_smul_finset.mpr ⟨_, h, by simp⟩,
       fun h ↦ by rcases Finset.mem_smul_finset.mp h with ⟨y, hy, rfl⟩; simpa using hy⟩
    simp only [hmem]
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  have hnorm : ‖δ‖ ^ 2 = ∑' x : G, ‖δ x‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_two ‖δ‖]; simpa [h2] using lp.norm_rpow_eq_tsum hp δ
  have hzero : ∀ x : G, x ∉ symmDiff (g • F) F → ‖δ x‖ ^ (2 : ℝ) = 0 := by
    intro x hx
    rw [Finset.mem_symmDiff] at hx
    have h0 : δ x = 0 := by
      rw [hδ]
      by_cases h1 : x ∈ g • F <;> by_cases h2 : x ∈ F <;> simp_all
    simp [h0]
  rw [hnorm, tsum_eq_sum hzero]
  trans ∑ _ ∈ symmDiff (g • F) F, (1 : ℝ)
  · refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [hδ]
    have hle : ‖(if x ∈ g • F then (1 : ℂ) else 0) - (if x ∈ F then 1 else 0)‖ ≤ 1 := by
      split_ifs <;> norm_num
    simpa [Real.rpow_two] using (sq_le_one_iff₀ (norm_nonneg _)).mpr hle
  · simp

private lemma norm_trivGroupAlg_le_of_amenable {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [TauCeti.Amenable G] (x : MonoidAlgebra ℂ G) :
    ‖trivGroupAlg G x‖ ≤ ‖PaperLib.groupAlgebraToReducedGroupCStar G x‖ := by
  classical
  let K := x.coeff.support
  let M : ℝ := ∑ g ∈ K, ‖x.coeff g‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let δ : ℝ := (ε / (2 * (M + 1))) ^ 2
  have hδ : 0 < δ := by positivity
  obtain ⟨F, hFne, hF⟩ := (TauCeti.amenable_iff_exists_finset.mp inferInstance) K δ hδ
  have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
  let ξ : lp (fun _ : G ↦ ℂ) 2 := ∑ h ∈ F, PaperLib.ell2Basis G h
  have hξ_norm_sq : ‖ξ‖ ^ 2 = (F.card : ℝ) := ell2FinsetIndicator_norm_sq F
  have hξ_norm : ‖ξ‖ = Real.sqrt F.card := by
    rw [← hξ_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hin_self : ⟪ξ, ξ⟫_ℂ = (F.card : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ξ]
    calc ((‖ξ‖ : ℂ) ^ 2) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = (F.card : ℂ) := by rw [hξ_norm_sq]; push_cast; rfl
  let T := PaperLib.groupAlgebraToLeftRegular G x
  have hdiff : trivGroupAlg G x * (F.card : ℂ) - ⟪ξ, T ξ⟫_ℂ =
      ∑ g ∈ K, x.coeff g * ⟪ξ, ξ - PaperLib.leftRegularCLM G g ξ⟫_ℂ := by
    rw [trivGroupAlg_apply, Finset.sum_mul]
    have hx : x = ∑ g ∈ K, MonoidAlgebra.single g (x.coeff g) := by
      simpa [K, Finsupp.sum] using (MonoidAlgebra.sum_coeff_single x).symm
    have hT_map : T = ∑ g ∈ K,
        PaperLib.groupAlgebraToLeftRegular G (MonoidAlgebra.single g (x.coeff g)) := by
      dsimp only [T]
      conv_lhs => rw [hx, map_sum]
    have hTξ : T ξ = ∑ g ∈ K, x.coeff g • PaperLib.leftRegularCLM G g ξ := by
      rw [hT_map, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [PaperLib.groupAlgebraToLeftRegular_single, smul_apply]
    rw [hTξ, inner_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [inner_smul_right, inner_sub_right, hin_self]
    ring
  have hdiff_norm : ‖trivGroupAlg G x * (F.card : ℂ) - ⟪ξ, T ξ⟫_ℂ‖ ≤
      M * Real.sqrt δ * (F.card : ℝ) := by
    rw [hdiff]
    calc ‖∑ g ∈ K, x.coeff g * ⟪ξ, ξ - PaperLib.leftRegularCLM G g ξ⟫_ℂ‖
        ≤ ∑ g ∈ K, ‖x.coeff g * ⟪ξ, ξ - PaperLib.leftRegularCLM G g ξ⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ g ∈ K, ‖x.coeff g‖ * (Real.sqrt δ * (F.card : ℝ)) := by
          refine Finset.sum_le_sum fun g hg ↦ ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hcs := norm_inner_le_norm (𝕜 := ℂ) ξ (ξ - PaperLib.leftRegularCLM G g ξ)
          have hfg : ‖ξ - PaperLib.leftRegularCLM G g ξ‖ ^ 2 ≤ δ * (F.card : ℝ) := by
            rw [norm_sub_rev]
            exact (leftRegular_ell2FinsetIndicator_sub_norm_sq F g).trans (hF g hg).le
          have hfg' : ‖ξ - PaperLib.leftRegularCLM G g ξ‖ ≤
              Real.sqrt δ * Real.sqrt (F.card : ℝ) := by
            rw [← Real.sqrt_mul hδ.le]
            exact Real.le_sqrt_of_sq_le hfg
          calc ‖⟪ξ, ξ - PaperLib.leftRegularCLM G g ξ⟫_ℂ‖
              ≤ ‖ξ‖ * ‖ξ - PaperLib.leftRegularCLM G g ξ‖ := hcs
            _ ≤ Real.sqrt (F.card : ℝ) * (Real.sqrt δ * Real.sqrt (F.card : ℝ)) := by
                rw [hξ_norm]
                exact mul_le_mul_of_nonneg_left hfg' (Real.sqrt_nonneg _)
            _ = Real.sqrt δ * (F.card : ℝ) := by
                rw [mul_left_comm, Real.mul_self_sqrt hFpos.le]
      _ = M * Real.sqrt δ * (F.card : ℝ) := by rw [← Finset.sum_mul, mul_assoc]
  have hT_bound : ‖⟪ξ, T ξ⟫_ℂ‖ ≤ ‖T‖ * (F.card : ℝ) := by
    calc ‖⟪ξ, T ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖T ξ‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ‖ξ‖ * (‖T‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left (T.le_opNorm ξ) (norm_nonneg _)
      _ = ‖T‖ * ‖ξ‖ ^ 2 := by ring
      _ = ‖T‖ * (F.card : ℝ) := by rw [hξ_norm_sq]
  have hprod : ‖trivGroupAlg G x‖ * (F.card : ℝ) ≤ (‖T‖ + M * Real.sqrt δ) * (F.card : ℝ) := by
    calc ‖trivGroupAlg G x‖ * (F.card : ℝ)
        = ‖trivGroupAlg G x * (F.card : ℂ)‖ := by
          rw [norm_mul, Complex.norm_natCast]
      _ = ‖(trivGroupAlg G x * (F.card : ℂ) - ⟪ξ, T ξ⟫_ℂ) + ⟪ξ, T ξ⟫_ℂ‖ := by
          congr 1; ring
      _ ≤ ‖trivGroupAlg G x * (F.card : ℂ) - ⟪ξ, T ξ⟫_ℂ‖ + ‖⟪ξ, T ξ⟫_ℂ‖ := norm_add_le _ _
      _ ≤ M * Real.sqrt δ * (F.card : ℝ) + ‖T‖ * (F.card : ℝ) := add_le_add hdiff_norm hT_bound
      _ = (‖T‖ + M * Real.sqrt δ) * (F.card : ℝ) := by ring
  have h1 : ‖trivGroupAlg G x‖ ≤ ‖T‖ + M * Real.sqrt δ :=
    (mul_le_mul_iff_left₀ hFpos).mp hprod
  have hT_eq : ‖T‖ = ‖PaperLib.groupAlgebraToReducedGroupCStar G x‖ := by
    change ‖PaperLib.groupAlgebraToLeftRegular G x‖ = _
    rw [← PaperLib.coe_groupAlgebraToReducedGroupCStar x]
    rfl
  have hMδ : M * Real.sqrt δ < ε := by
    rw [Real.sqrt_sq (by positivity)]
    calc M * (ε / (2 * (M + 1))) ≤ (M + 1) * (ε / (2 * (M + 1))) := by
          gcongr; linarith
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  linarith [hT_eq]

private lemma denseRange_groupAlgebraToReducedGroupCStar (G : Type*) [Group G] :
    DenseRange (PaperLib.groupAlgebraToReducedGroupCStar G) := by
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_iff_forall.mpr
  intro y
  let adj := StarAlgebra.adjoin ℂ (Set.range (PaperLib.leftRegularCLM G))
  have hy_cl : y.1 ∈ closure (adj : Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :=
    y.2
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨T, hT_adj, hTy⟩ := Metric.mem_closure_iff.mp hy_cl ε hε
  have hT_range : ∃ x : MonoidAlgebra ℂ G,
      (PaperLib.groupAlgebraToReducedGroupCStar G x :
        lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) = T := by
    let S : StarSubalgebra ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
      { carrier := Set.range (PaperLib.groupAlgebraToLeftRegular G)
        mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, by rw [map_mul, ha, hb]⟩
        one_mem' := ⟨1, map_one _⟩
        add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb]⟩
        zero_mem' := ⟨0, map_zero _⟩
        algebraMap_mem' := fun c ↦ ⟨algebraMap ℂ _ c, AlgHom.commutes _ c⟩
        star_mem' := by
          rintro _ ⟨a, rfl⟩
          classical
          let aStar : MonoidAlgebra ℂ G := ∑ g ∈ a.coeff.support,
            MonoidAlgebra.single g⁻¹ (star (a.coeff g))
          refine ⟨aStar, ?_⟩
          have ha : a = ∑ g ∈ a.coeff.support, MonoidAlgebra.single g (a.coeff g) := by
            simpa [Finsupp.sum] using (MonoidAlgebra.sum_coeff_single a).symm
          conv_lhs => rw [map_sum]
          conv_rhs => rw [ha, map_sum, star_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [PaperLib.groupAlgebraToLeftRegular_single, PaperLib.groupAlgebraToLeftRegular_single,
            star_smul, PaperLib.star_leftRegularCLM] }
    have hadj : adj ≤ S := StarAlgebra.adjoin_le fun _ ⟨g, hg⟩ ↦
      ⟨MonoidAlgebra.single g 1, by simpa using hg⟩
    obtain ⟨x, hx⟩ := hadj hT_adj
    exact ⟨x, by rw [PaperLib.coe_groupAlgebraToReducedGroupCStar, hx]⟩
  obtain ⟨x, hx⟩ := hT_range
  refine ⟨_, ⟨x, rfl⟩, ?_⟩
  change dist y.1 T < ε at hTy
  rwa [Subtype.dist_eq, hx]

private def trivReducedGroupCStarHom (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [TauCeti.Amenable G] :
    PaperLib.ReducedGroupCStar G →⋆ₐ[ℂ] ℂ := by
  let L := LinearMap.extendOfNorm (trivGroupAlg G).toLinearMap
    (PaperLib.groupAlgebraToReducedGroupCStar G).toLinearMap
  have hL_eq (x : MonoidAlgebra ℂ G) :
      L (PaperLib.groupAlgebraToReducedGroupCStar G x) = trivGroupAlg G x :=
    LinearMap.extendOfNorm_eq (denseRange_groupAlgebraToReducedGroupCStar G)
      ⟨1, fun y ↦ by
        change ‖trivGroupAlg G y‖ ≤ 1 * ‖PaperLib.groupAlgebraToReducedGroupCStar G y‖
        rw [one_mul]
        exact norm_trivGroupAlg_le_of_amenable y⟩ x
  have hclosed_mul (x : MonoidAlgebra ℂ G) :
      IsClosed {y : PaperLib.ReducedGroupCStar G |
        L (PaperLib.groupAlgebraToReducedGroupCStar G x * y) =
          L (PaperLib.groupAlgebraToReducedGroupCStar G x) * L y} :=
    isClosed_eq (L.continuous.comp (continuous_const_mul _)) (continuous_const.mul L.continuous)
  have hmul_alg (x : MonoidAlgebra ℂ G) (y : PaperLib.ReducedGroupCStar G) :
      L (PaperLib.groupAlgebraToReducedGroupCStar G x * y) =
        L (PaperLib.groupAlgebraToReducedGroupCStar G x) * L y :=
    (denseRange_groupAlgebraToReducedGroupCStar G).induction_on y (hclosed_mul x) fun z ↦ by
      rw [← map_mul, hL_eq, hL_eq, hL_eq, map_mul]
  have hclosed_star :
      IsClosed {x : PaperLib.ReducedGroupCStar G | L (star x) = star (L x)} :=
    isClosed_eq (L.continuous.comp continuous_star) (continuous_star.comp L.continuous)
  exact
    { toFun := L
      map_one' := by
        rw [← map_one (PaperLib.groupAlgebraToReducedGroupCStar G), hL_eq, map_one]
      map_mul' := fun x y ↦
        (denseRange_groupAlgebraToReducedGroupCStar G).induction_on x
          (isClosed_eq (L.continuous.comp (continuous_mul_const _))
            (L.continuous.mul continuous_const))
          (fun a ↦ hmul_alg a y)
      map_zero' := L.map_zero
      map_add' := L.map_add
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, L.map_smul,
          ← map_one (PaperLib.groupAlgebraToReducedGroupCStar G), hL_eq, map_one,
          smul_eq_mul, mul_one]
      map_star' := fun x ↦ by
        refine (denseRange_groupAlgebraToReducedGroupCStar G).induction_on x hclosed_star
          fun a ↦ ?_
        classical
        let aStar : MonoidAlgebra ℂ G := ∑ g ∈ a.coeff.support,
          MonoidAlgebra.single g⁻¹ (star (a.coeff g))
        have ha : a = ∑ g ∈ a.coeff.support, MonoidAlgebra.single g (a.coeff g) := by
          simpa [Finsupp.sum] using (MonoidAlgebra.sum_coeff_single a).symm
        have hstar_a : star (PaperLib.groupAlgebraToReducedGroupCStar G a) =
            PaperLib.groupAlgebraToReducedGroupCStar G aStar := by
          apply Subtype.ext
          change star (PaperLib.groupAlgebraToReducedGroupCStar G a :
              lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) = _
          rw [PaperLib.coe_groupAlgebraToReducedGroupCStar,
            PaperLib.coe_groupAlgebraToReducedGroupCStar]
          conv_lhs => rw [ha, map_sum, star_sum]
          conv_rhs => rw [map_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [PaperLib.groupAlgebraToLeftRegular_single, PaperLib.groupAlgebraToLeftRegular_single,
            star_smul, PaperLib.star_leftRegularCLM]
        rw [hstar_a, hL_eq, hL_eq]
        conv_lhs => rw [map_sum]
        conv_rhs => rw [ha, map_sum, star_sum]
        refine Finset.sum_congr rfl fun g _ ↦ by simp }

private lemma surjective_trivReducedGroupCStarHom (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [TauCeti.Amenable G] :
    Function.Surjective (trivReducedGroupCStarHom G) := fun c ↦
  ⟨algebraMap ℂ _ c, by simpa using AlgHomClass.commutes (trivReducedGroupCStarHom G) c⟩

/-- If a discrete group $G$ is amenable, then its reduced group $C^*$-algebra $C^*_r(G)$ admits a
quotient isomorphic to $\mathbb{C}$ and is therefore not pure. -/
theorem not_isPureCStarAlgebra_reducedGroupCStar_of_amenable (G : Type*) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] :
    ¬ IsPureCStarAlgebra (PaperLib.ReducedGroupCStar G) :=
  IsPureCStarAlgebra.not_of_hasIdealQuotientEquiv_elementary
    (HasIdealQuotientEquiv.of_surjective
      (trivReducedGroupCStarHom G).toNonUnitalStarAlgHom
      (surjective_trivReducedGroupCStarHom G))
    isElementaryCStarAlgebra_complex

/-- If a discrete group $G$ is amenable, then its reduced group $C^*$-algebra $C^*_r(G)$ admits a
nonzero elementary quotient and is therefore not nowhere scattered. -/
theorem not_isNowhereScattered_reducedGroupCStar_of_amenable (G : Type u) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] :
    ¬ IsNowhereScattered (PaperLib.ReducedGroupCStar G) := by
  let H₀ := lp (fun _ : PUnit.{u + 1} ↦ ℂ) 2
  let K₀ := ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ H₀)
  let π : PaperLib.ReducedGroupCStar G →⋆ₙₐ[ℂ] K₀ :=
    complexEquivCompactPUnit.{u}.toNonUnitalStarAlgHom.comp
      (trivReducedGroupCStarHom G).toNonUnitalStarAlgHom
  have hπ : Function.Surjective π :=
    complexEquivCompactPUnit.{u}.surjective.comp (surjective_trivReducedGroupCStarHom G)
  have _ : Nontrivial K₀ :=
    let e := complexEquivCompactPUnit.{u}
    ⟨⟨e 0, e 1, e.injective.ne zero_ne_one⟩⟩
  exact not_isNowhereScattered_of_hasIdealQuotientEquiv_elementary
    (HasIdealQuotientEquiv.of_surjective π hπ)
    (isElementaryCStarAlgebra_compactTwoSidedIdeal H₀)

end AmenableReducedObstruction

end CStarAlgebra
