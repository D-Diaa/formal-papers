/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.KoopmanFormBridge

import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.MeasureTheory.Group.FundamentalDomainMultiplicity

/-!
# Product Haar Measure, Local `L¹` Multiplicity Bound, and Pointwise Gårding Representatives

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`KoopmanFormBridge` and `FundamentalDomainMultiplicity`, the pointwise measure-theoretic
foundation for lifting Gårding smooth `L²` forms to real-valued smooth differential forms on
`ArchPosCone F₀ N`:

1. **Product Haar Measure & Noncompact-Safe Local `L¹` Multiplicity Bound**:
   constructs the product Borel left Haar measure `archProdHaar μR μC` on `ArchProd F₀ N`, the
   left-`congElem`-invariant extension `fundExt`, and specializes the general topological-group
   results of `FundamentalDomainMultiplicity` to prove the uniform fiber-multiplicity bound
   `finite_congElem_inter_compact`, the noncompact-safe local `L¹` bound
   `lintegral_compact_le_card_fundDom`, and local `L¹` integrability
   `integrableOn_fundExt_compact` under the finite-volume hypothesis `μ C.fundDom < ⊤`.
2. **Canonical Continuous Left-`congElem`-Invariant Gårding Representatives (`gardingRep`)**:
   proves for `5 ≤ N` and finite-volume `C.fundDom` that every vector
   `u ∈ gardingProdSub μR μC (fundKoopman hN μ C)` admits a unique continuous
   left-`congElem`-invariant representative `gardingRep hN μR μC C hfin u : ArchProd F₀ N → ℝ`
   agreeing a.e. with `u` on `C.fundDom`, compatible with linear combinations and right Koopman
   translations `gardingRep ... (fundKoopman hN μ C h u) x = gardingRep ... u (x * h)`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics, Vol. 140,
  Birkhäuser, Boston (2002), Chapters I and VI, ISBN 978-0-8176-4259-4.
* A. Borel, *Stable real cohomology of arithmetic groups*, Ann. Sci. Éc. Norm. Supér. (4) **7**
  (1974), 235–272, doi:10.24033/asens.1269.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory Metric Module NumberField Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.KoopmanFormBridge
open PaperLib.Algebra.KTheory.BorelRegulator.KoopmanFrameEval
open PaperLib.Algebra.KTheory.BorelRegulator.ProductGardingMollifier
open PaperLib.Algebra.KTheory.BorelRegulator.ProductSpectralGap
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.ArithmeticFiniteGen
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.GarlandSiegel.CuspCocycleModerate
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelKoopmanShapiro
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.MeasureTheory.Group.FundamentalDomainMultiplicity
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixGroups Matrix.Norms.L2Operator
  NNReal NumberField Pointwise symmDiff
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace PaperLib.Algebra.KTheory.BorelRegulator.GardingRep

/-! ### 1. Product Haar Measure & Noncompact-Safe Local `L¹` Multiplicity Bound -/

section LocalL1Bound

private theorem pi_isHaarMeasure {ι G : Type*} [Fintype ι] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] (μ : Measure G) [μ.IsHaarMeasure] :
    (Measure.pi fun _ : ι ↦ μ).IsHaarMeasure := by
  have hleft : (Measure.pi fun _ : ι ↦ μ).IsMulLeftInvariant := by
    refine ⟨fun g ↦ (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply (measurable_const_mul g) (MeasurableSet.univ_pi hs)]
    have hpre : (fun x : ι → G ↦ g * x) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i ↦ (fun y : G ↦ g i * y) ⁻¹' s i := by
      ext x; simp [Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ measure_preimage_mul μ (g i) (s i)
  have hfin : IsFiniteMeasureOnCompacts (Measure.pi fun _ : ι ↦ μ) := by
    refine ⟨fun K hK ↦ ?_⟩
    let Ki : ι → Set G := fun i ↦ (fun x : ι → G ↦ x i) '' K
    have hKi_c : ∀ i, IsCompact (Ki i) := fun i ↦ hK.image (continuous_apply i)
    have hsub : K ⊆ Set.univ.pi Ki := fun x hx i _ ↦ ⟨x, hx, rfl⟩
    calc (Measure.pi fun _ : ι ↦ μ) K
        ≤ (Measure.pi fun _ : ι ↦ μ) (Set.univ.pi Ki) := measure_mono hsub
      _ = ∏ i : ι, μ (Ki i) := Measure.pi_pi _ _
      _ < ⊤ := ENNReal.prod_lt_top fun i _ ↦ (hKi_c i).measure_lt_top
  exact { lt_top_of_isCompact := hfin.lt_top_of_isCompact
          map_mul_left_eq_self := hleft.map_mul_left_eq_self
          open_pos := (inferInstance : (Measure.pi fun _ : ι ↦ μ).IsOpenPosMeasure).open_pos }

/-- Product measurable space on `ArchProd F₀ N` induced by factor measurable spaces
(`\label{def:br-grp-haar}`). -/
scoped instance instMeasurableSpaceArchProd (F₀ : Type*) [Field F₀] (N : ℕ)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)] :
    MeasurableSpace (ArchProd F₀ N) :=
  inferInstanceAs (MeasurableSpace ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
    (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)))

private theorem countable_cong_elem_grp (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    Countable (congElem F₀ N) := by
  have _ : Countable F₀ :=
    Function.Injective.countable (Module.Basis.ofVectorSpace ℚ F₀).equivFun.injective
  have _ : Countable (𝓞 F₀) :=
    Function.Injective.countable (IsFractionRing.injective (𝓞 F₀) F₀)
  have _ : Countable (Matrix (Fin N) (Fin N) (𝓞 F₀)) :=
    Function.Injective.countable
      (f := fun (A : Matrix (Fin N) (Fin N) (𝓞 F₀)) (i j : Fin N) ↦ A i j)
      fun _ _ h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h i) j
  have _ : Countable (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) := Subtype.countable
  have _ : Countable (elemSubgroup N (𝓞 F₀)) := Subtype.countable
  exact Subtype.countable

private noncomputable def congRangeEquiv (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    congElem F₀ N ≃* (congEmbed F₀ N).range :=
  MulEquiv.ofBijective (congEmbed F₀ N).rangeRestrict
    ⟨fun _ _ h ↦ congEmbed_inj F₀ N (congrArg Subtype.val h), fun ⟨_, γ, hy⟩ ↦ ⟨γ, Subtype.ext hy⟩⟩

private theorem discrete_congRange (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    DiscreteTopology (congEmbed F₀ N).range := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro γ
  obtain ⟨U, hU_open, h1U, hU_only⟩ := discrete_cong F₀ N
  have hpre : (Subtype.val ⁻¹' ((fun y : ArchProd F₀ N ↦ (γ : ArchProd F₀ N)⁻¹ * y) ⁻¹' U) :
      Set (congEmbed F₀ N).range) = {γ} := by
    ext δ
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hmem
      obtain ⟨gγ, hgγ⟩ := γ.2; obtain ⟨gδ, hgδ⟩ := δ.2
      have hmul : congEmbed F₀ N (gγ⁻¹ * gδ) ∈ U := by
        simpa [map_mul, map_inv, hgγ, hgδ] using hmem
      exact (Subtype.ext (by rw [← hgγ, ← hgδ, eq_of_inv_mul_eq_one (hU_only _ hmul)])).symm
    · rintro rfl; simpa using h1U
  rw [← hpre]
  exact ((hU_open.preimage (continuous_const.mul continuous_id)).preimage continuous_subtype_val)

private theorem countable_congRange (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    Countable (congEmbed F₀ N).range :=
  have _ : Countable (congElem F₀ N) := countable_cong_elem_grp F₀ N
  Function.Injective.countable (congRangeEquiv F₀ N).symm.injective

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Product Borel left Haar measure on `ArchProd F₀ N` built from factor Haar measures `μR, μC`
(`\label{def:br-grp-haar}`). -/
@[expose]
def archProdHaar
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ))
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) : Measure (ArchProd F₀ N) :=
  (Measure.pi fun _ : RealPlace F₀ ↦ μR).prod (Measure.pi fun _ : ComplexPlace F₀ ↦ μC)

/-- `BorelSpace (ArchProd F₀ N)` induced by Borel structures on the real and complex factors
(`\label{prop:br-grp-haar}`). -/
scoped instance borelSpace_archProd
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)] :
    BorelSpace (ArchProd F₀ N) := by
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℝ) := secCount_sl ℝ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℂ) := secCount_sl ℂ N
  have _ : BorelSpace (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) := Pi.borelSpace
  have _ : BorelSpace (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) := Pi.borelSpace
  exact inferInstanceAs (BorelSpace ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
    (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)))

/-- `archProdHaar μR μC` is a Borel left Haar measure on `ArchProd F₀ N`
(`\label{prop:br-grp-haar}`). -/
scoped instance isHaarMeasure_archProdHaar
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure] :
    (archProdHaar (F₀ := F₀) (N := N) μR μC).IsHaarMeasure := by
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := locCompact_sl ℝ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℝ) := secCount_sl ℝ N
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) := locCompact_sl ℂ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℂ) := secCount_sl ℂ N
  have _ : (Measure.pi fun _ : RealPlace F₀ ↦ μR).IsHaarMeasure := pi_isHaarMeasure μR
  have _ : (Measure.pi fun _ : ComplexPlace F₀ ↦ μC).IsHaarMeasure := pi_isHaarMeasure μC
  exact inferInstanceAs
    (((Measure.pi fun _ : RealPlace F₀ ↦ μR).prod
      (Measure.pi fun _ : ComplexPlace F₀ ↦ μC)).IsHaarMeasure)

/-- Left `congElem F₀ N`-invariant extension of a function on `C.fundDom` to `ArchProd F₀ N`
(`\label{def:br-grp-ext}`). -/
@[expose]
def fundExt (C : CongCover F₀ N) (f : ArchProd F₀ N → ℝ) (x : ArchProd F₀ N) : ℝ :=
  f (actDom C 1 x)

@[simp]
theorem fundExt_cong_inv (C : CongCover F₀ N) (f : ArchProd F₀ N → ℝ)
    (γ : congElem F₀ N) (x : ArchProd F₀ N) :
    fundExt C f (congEmbed F₀ N γ * x) = fundExt C f x := by
  unfold fundExt
  have h1 : actDom C 1 (congEmbed F₀ N γ * x) = actDom C 1 x := by
    change congEmbed F₀ N (retElem C 1 (congEmbed F₀ N γ * x)) * (1 * (congEmbed F₀ N γ * x)) =
      congEmbed F₀ N (retElem C 1 x) * (1 * x)
    rw [one_mul, one_mul, ← mul_assoc, ← map_mul]
    have hmem1 : congEmbed F₀ N (retElem C 1 (congEmbed F₀ N γ * x) * γ) * x ∈ C.fundDom := by
      rw [map_mul, mul_assoc]
      have hm := actDom_mem C 1 (congEmbed F₀ N γ * x)
      change congEmbed F₀ N (retElem C 1 (congEmbed F₀ N γ * x)) *
        (1 * (congEmbed F₀ N γ * x)) ∈ C.fundDom at hm
      rwa [one_mul] at hm
    have hmem2 : congEmbed F₀ N (retElem C 1 x) * x ∈ C.fundDom := by
      have hm := actDom_mem C 1 x
      change congEmbed F₀ N (retElem C 1 x) * (1 * x) ∈ C.fundDom at hm
      rwa [one_mul] at hm
    have heq : retElem C 1 (congEmbed F₀ N γ * x) * γ = retElem C 1 x :=
      (C.orbitUnique x).unique hmem1 hmem2
    rw [heq]
  rw [h1]

theorem fundExt_eq_of_mem (C : CongCover F₀ N) (f : ArchProd F₀ N → ℝ)
    {x : ArchProd F₀ N} (hx : x ∈ C.fundDom) :
    fundExt C f x = f x := by
  unfold fundExt
  have hret : retElem C 1 x = 1 := by
    rw [retElem_eq_iff, map_one, one_mul, one_mul]; exact hx
  have hact : actDom C 1 x = x := by
    change congEmbed F₀ N (retElem C 1 x) * (1 * x) = x
    rw [hret, map_one, one_mul, one_mul]
  rw [hact]

theorem fundExt_actDom (C : CongCover F₀ N) (f : ArchProd F₀ N → ℝ) (q g : ArchProd F₀ N) :
    fundExt C f (q * g) = f (actDom C q g) := by
  rw [← fundExt_cong_inv C f (retElem C q g) (q * g)]
  exact fundExt_eq_of_mem C f (actDom_mem C q g)

theorem measurable_fundExt [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (C : CongCover F₀ N) {f : ArchProd F₀ N → ℝ} (hf : Measurable f) :
    Measurable (fundExt C f) := by
  have heq : fundExt C f = f ∘ (fun p : ArchProd F₀ N × ArchProd F₀ N ↦ actDom C p.1 p.2) ∘
      (fun x : ArchProd F₀ N ↦ ((1 : ArchProd F₀ N), x)) := rfl
  rw [heq]
  exact hf.comp ((measurable_actDom C).comp (measurable_const.prodMk measurable_id))

private theorem orbitUnique_congRange (C : CongCover F₀ N) :
    ∀ x : ArchProd F₀ N, ∃! γ : (congEmbed F₀ N).range, (γ : ArchProd F₀ N) * x ∈ C.fundDom :=
  fun x ↦
    ⟨⟨congEmbed F₀ N (C.orbitUnique x).choose, ⟨(C.orbitUnique x).choose, rfl⟩⟩,
      (C.orbitUnique x).choose_spec.1,
      fun ⟨_, γ, rfl⟩ hγ ↦ Subtype.ext <| congrArg (congEmbed F₀ N) <|
        (C.orbitUnique x).choose_spec.2 γ hγ⟩

private theorem fundExt_eq_fundDomExt (C : CongCover F₀ N) (f : ArchProd F₀ N → ℝ) :
    fundExt C f = fundDomExt (orbitUnique_congRange C) f := by
  funext x
  have hret : ((fundDomReturn (orbitUnique_congRange C) x : (congEmbed F₀ N).range) :
      ArchProd F₀ N) = congEmbed F₀ N (retElem C 1 x) := by
    obtain ⟨γ, hγ⟩ := (fundDomReturn (orbitUnique_congRange C) x).2
    have hmem : congEmbed F₀ N γ * x ∈ C.fundDom := by
      have hm := fundDomReturn_mul_mem (orbitUnique_congRange C) x
      rwa [← hγ] at hm
    have hret_eq : retElem C 1 x = γ := (retElem_eq_iff C 1 x γ).mpr (by simpa using hmem)
    rw [← hγ, hret_eq]
  change f (congEmbed F₀ N (retElem C 1 x) * (1 * x)) = _
  rw [one_mul, ← hret]
  rfl

/-- Uniform fiber-finiteness bound: for every compact `K ⊆ ArchProd F₀ N`, the set
`{δ : congElem F₀ N | congEmbed δ ∈ K * K⁻¹}` is finite and bounds the fiber cardinality
`#{γ | congEmbed γ⁻¹ * q ∈ K}` uniformly in `q : ArchProd F₀ N`
(`\label{lem:br-grp-fiber}`). -/
theorem finite_congElem_inter_compact (K : Set (ArchProd F₀ N)) (hK : IsCompact K) :
    ∃ M : ℕ, ∀ q : ArchProd F₀ N,
      (∑' γ : congElem F₀ N,
        K.indicator (1 : ArchProd F₀ N → ℝ≥0∞) (congEmbed F₀ N γ⁻¹ * q)) ≤ (M : ℝ≥0∞) := by
  have _ : DiscreteTopology (congEmbed F₀ N).range := discrete_congRange F₀ N
  obtain ⟨M, hM⟩ := exists_tsum_indicator_le_of_isCompact (Γ := (congEmbed F₀ N).range) K hK
  refine ⟨M, fun q ↦ ?_⟩
  have htsum := (congRangeEquiv F₀ N).toEquiv.tsum_eq
    (fun γ : (congEmbed F₀ N).range ↦
      K.indicator (1 : ArchProd F₀ N → ℝ≥0∞) (((γ⁻¹ : (congEmbed F₀ N).range) : _) * q))
  have heq : (fun γ : congElem F₀ N ↦
      K.indicator (1 : ArchProd F₀ N → ℝ≥0∞) (congEmbed F₀ N γ⁻¹ * q)) =
      fun γ ↦ K.indicator (1 : ArchProd F₀ N → ℝ≥0∞)
        ((((((congRangeEquiv F₀ N).toEquiv γ)⁻¹ : (congEmbed F₀ N).range) : _) :
          ArchProd F₀ N) * q) := by
    funext γ
    congr 2
    rw [Subgroup.coe_inv, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, map_inv]
    rfl
  rw [heq, htsum]
  exact hM q

/-- **Noncompact-Safe Local `L¹` Multiplicity Bound**: for every compact `K ⊆ ArchProd F₀ N`,
every Borel left Haar measure `μ`, and every measurable left-`congElem`-invariant nonnegative
function `g : ArchProd F₀ N → ℝ≥0∞`, `∫⁻ x in K, g x ∂μ ≤ M * ∫⁻ q in C.fundDom, g q ∂μ`
for a constant `M : ℕ` depending only on `K` (`\label{thm:br-grp-mult}`). -/
theorem lintegral_compact_le_card_fundDom [MeasurableSpace (ArchProd F₀ N)]
    [BorelSpace (ArchProd F₀ N)] (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N) (K : Set (ArchProd F₀ N)) (hK : IsCompact K) :
    ∃ M : ℕ, ∀ (g : ArchProd F₀ N → ℝ≥0∞), Measurable g →
      (∀ (γ : congElem F₀ N) (x : ArchProd F₀ N), g (congEmbed F₀ N γ * x) = g x) →
      ∫⁻ x in K, g x ∂μ ≤ (M : ℝ≥0∞) * ∫⁻ q in C.fundDom, g q ∂μ := by
  have _ : DiscreteTopology (congEmbed F₀ N).range := discrete_congRange F₀ N
  have _ : Countable (congEmbed F₀ N).range := countable_congRange F₀ N
  have hfund : MeasurableSet C.fundDom :=
    (BorelSpace.measurable_eq (α := ArchProd F₀ N)) ▸ C.measFund
  obtain ⟨M, hM⟩ := lintegral_compact_le_card_fundamentalDomain
    (Γ := (congEmbed F₀ N).range) μ hfund (orbitUnique_congRange C) K hK
  refine ⟨M, fun g hg_m hg_inv ↦ hM g hg_m ?_⟩
  rintro ⟨_, γ, rfl⟩ x
  exact hg_inv γ x

/-- Local `L¹` integrability of `h ↦ fundExt C z (g * h)` on compact subsets of `ArchProd F₀ N`
for every `z : Lp ℝ 2 (μ.restrict C.fundDom)` when `μ C.fundDom < ⊤`
(`\label{prop:br-grp-locl1}`). -/
theorem integrableOn_fundExt_compact
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] (C : CongCover F₀ N)
    (hfin : μ C.fundDom < ⊤)
    (z : Lp ℝ 2 (μ.restrict C.fundDom)) (g : ArchProd F₀ N)
    (K : Set (ArchProd F₀ N)) (hK : IsCompact K) :
    IntegrableOn (fun h : ArchProd F₀ N ↦ fundExt C z (g * h)) K μ := by
  have _ : DiscreteTopology (congEmbed F₀ N).range := discrete_congRange F₀ N
  have _ : Countable (congEmbed F₀ N).range := countable_congRange F₀ N
  have hfund : MeasurableSet C.fundDom :=
    (BorelSpace.measurable_eq (α := ArchProd F₀ N)) ▸ C.measFund
  simp_rw [fundExt_eq_fundDomExt C (z : ArchProd F₀ N → ℝ)]
  exact integrableOn_fundDomExt_compact (Γ := (congEmbed F₀ N).range) μ hfund
    (orbitUnique_congRange C) hfin z g K hK

end LocalL1Bound

/-! ### 2. Canonical Continuous Left-`congElem`-Invariant Gårding Representatives -/

section GardingRepresentatives

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Factorwise smooth compactly supported product kernel on `ArchProd F₀ N`
(`\label{def:br-grp-convfun}`). -/
@[expose]
def prodKernel (fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
    (fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ) (h : ArchProd F₀ N) : ℝ :=
  (∏ w : RealPlace F₀, fR w (h.1 w).1) * (∏ w : ComplexPlace F₀, fC w (h.2 w).1)

/-- Single-integral pointwise convolution representative on `ArchProd F₀ N`
(`\label{def:br-grp-convfun}`). -/
@[expose]
def convFun
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ))
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ))
    (C : CongCover F₀ N)
    (fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
    (fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ)
    (z : Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom))
    (x : ArchProd F₀ N) : ℝ :=
  ∫ h : ArchProd F₀ N, prodKernel fR fC h * fundExt C z (x * h) ∂(archProdHaar μR μC)

theorem continuous_prodKernel
    {fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ}
    {fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hfR : ∀ w, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1))
    (hfC : ∀ w, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1)) :
    Continuous (prodKernel fR fC) :=
  (continuous_multiset_prod _ fun w _ ↦
      (hfR w).comp ((continuous_apply w).comp continuous_fst)).mul
    (continuous_multiset_prod _ fun w _ ↦
      (hfC w).comp ((continuous_apply w).comp continuous_snd))

theorem hasCompactSupport_prodKernel
    {fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ}
    {fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hfR : ∀ w, HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1))
    (hfC : ∀ w, HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1)) :
    HasCompactSupport (prodKernel fR fC) := by
  let KR : Set (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) :=
    Set.univ.pi fun w ↦ tsupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1)
  let KC : Set (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) :=
    Set.univ.pi fun w ↦ tsupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1)
  have hK_c : IsCompact (KR ×ˢ KC) :=
    (isCompact_univ_pi fun w ↦ hfR w).prod (isCompact_univ_pi fun w ↦ hfC w)
  refine HasCompactSupport.of_support_subset_isCompact hK_c fun h hh ↦ ?_
  rw [Function.mem_support, prodKernel] at hh
  refine ⟨fun w _ ↦ subset_tsupport _ ?_, fun w _ ↦ subset_tsupport _ ?_⟩
  · intro h0; apply hh
    rw [Finset.prod_eq_zero (Finset.mem_univ w) h0, zero_mul]
  · intro h0; apply hh
    rw [Finset.prod_eq_zero (Finset.mem_univ w) h0, mul_zero]

theorem convFun_cong_inv
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ))
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ))
    (C : CongCover F₀ N)
    (fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
    (fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ)
    (z : Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom))
    (γ : congElem F₀ N) (x : ArchProd F₀ N) :
    convFun μR μC C fR fC z (congEmbed F₀ N γ * x) = convFun μR μC C fR fC z x := by
  unfold convFun
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  dsimp only
  rw [mul_assoc, fundExt_cong_inv]

theorem continuous_convFun
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    (hfin : (archProdHaar (F₀ := F₀) (N := N) μR μC) C.fundDom < ⊤)
    {fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ}
    {fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hfR : ∀ w, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1))
    (hfC : ∀ w, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1))
    (z : Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) :
    Continuous (convFun μR μC C fR fC z) := by
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
  have _ : μ.IsHaarMeasure := isHaarMeasure_archProdHaar μR μC
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := locCompact_sl ℝ N
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) := locCompact_sl ℂ N
  have hF_c : Continuous (prodKernel fR fC) :=
    continuous_prodKernel (fun w ↦ (hfR w).1) (fun w ↦ (hfC w).1)
  have hF_cs : HasCompactSupport (prodKernel fR fC) :=
    hasCompactSupport_prodKernel (fun w ↦ (hfR w).2) (fun w ↦ (hfC w).2)
  have hshift : ∀ x : ArchProd F₀ N,
      convFun μR μC C fR fC z x =
        ∫ h' : ArchProd F₀ N, prodKernel fR fC (x⁻¹ * h') * fundExt C z h' ∂μ := fun x ↦ by
    unfold convFun
    have hmp := measurePreserving_mul_left μ x
    rw [← hmp.integral_comp (measurableEmbedding_mulLeft x)
      (fun h' ↦ prodKernel fR fC (x⁻¹ * h') * fundExt C z h')]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    simp only [inv_mul_cancel_left]
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨B, hB_c, hB_nhds⟩ := exists_compact_mem_nhds x₀
  let K₀ := tsupport (prodKernel fR fC)
  let K₁ : Set (ArchProd F₀ N) := B * K₀
  have hK₁_c : IsCompact K₁ := hB_c.mul hF_cs
  have hK₁_m : MeasurableSet K₁ := hK₁_c.isClosed.measurableSet
  obtain ⟨MF, hMF⟩ := hF_cs.exists_bound_of_continuous hF_c
  let M : ℝ := max MF 0
  have hM : ∀ y, |prodKernel fR fC y| ≤ M := fun y ↦ (hMF y).trans (le_max_left _ _)
  have hint_K₁ : IntegrableOn (fundExt C z) K₁ μ := by
    have h := integrableOn_fundExt_compact μ C hfin z 1 K₁ hK₁_c
    simpa only [one_mul] using h
  let bound : ArchProd F₀ N → ℝ := K₁.indicator (fun h' ↦ M * |fundExt C z h'|)
  have hbound_int : Integrable bound μ :=
    (integrable_indicator_iff hK₁_m).mpr (hint_K₁.norm.const_mul M)
  have hfz_m : Measurable (fundExt C z) := measurable_fundExt C (Lp.stronglyMeasurable z).measurable
  have hcont_at : ContinuousAt
      (fun x : ArchProd F₀ N ↦ ∫ h' : ArchProd F₀ N,
        prodKernel fR fC (x⁻¹ * h') * fundExt C z h' ∂μ) x₀ := by
    refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · exact Filter.Eventually.of_forall fun x ↦
        ((hF_c.comp (continuous_const.mul continuous_id)).measurable.mul hfz_m).aestronglyMeasurable
    · refine Filter.eventually_of_mem hB_nhds fun x hx ↦ Filter.Eventually.of_forall fun h' ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      dsimp only [bound]
      by_cases hh' : h' ∈ K₁
      · rw [Set.indicator_of_mem hh']
        exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hh']
        have hnotK₀ : x⁻¹ * h' ∉ K₀ := fun hm ↦ hh' (by
          have heq : h' = x * (x⁻¹ * h') := (mul_inv_cancel_left x h').symm
          rw [heq]; exact Set.mul_mem_mul hx hm)
        rw [image_eq_zero_of_notMem_tsupport hnotK₀, abs_zero, zero_mul]
    · exact Filter.Eventually.of_forall fun h' ↦
        ((hF_c.comp (continuous_inv.mul continuous_const)).mul continuous_const).continuousAt
  exact hcont_at.congr (Filter.Eventually.of_forall fun x ↦ (hshift x).symm)

private def iterInt
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ))
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ))
    (fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
    (fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ) :
    List (ProdPlace F₀) → (ArchProd F₀ N → ℝ) → ℝ
  | [], Φ => Φ 1
  | Sum.inl w :: ps, Φ =>
      ∫ g : Matrix.SpecialLinearGroup (Fin N) ℝ,
        fR w g.1 * iterInt μR μC fR fC ps (fun h ↦ Φ (realFactorHom F₀ N w g * h)) ∂μR
  | Sum.inr w :: ps, Φ =>
      ∫ g : Matrix.SpecialLinearGroup (Fin N) ℂ,
        fC w g.1 * iterInt μR μC fR fC ps (fun h ↦ Φ (cpxFactorHom F₀ N w g * h)) ∂μC

omit [NumberField F₀] in
private theorem inner_convList_eq_iterInt
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ}
    {fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hfR : ∀ w, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1))
    (hfC : ∀ w, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1))
    (ps : List (ProdPlace F₀)) (φ z : W) :
    inner ℝ φ (convList μR μC ρ fR fC ps z) =
      iterInt μR μC fR fC ps (fun h ↦ inner ℝ φ (ρ h z)) := by
  induction ps generalizing φ with
  | nil => simp [iterInt]
  | cons p ps ih =>
      rcases p with w | w
      · change inner ℝ φ (convOp μR (ρReal ρ w) (fR w) (convList μR μC ρ fR fC ps z)) = _
        rw [convOp_def]
        have hint := integrable_conv μR (hsc.restrict (realFactorHom F₀ N w))
          (hfR w).1 (hfR w).2 (convList μR μC ρ fR fC ps z)
        have hcomm := (innerSL ℝ φ).integral_comp_comm hint
        change (innerSL ℝ φ) (∫ g : Matrix.SpecialLinearGroup (Fin N) ℝ,
          fR w g.1 • (ρ.restrict (realFactorHom F₀ N w) g) (convList μR μC ρ fR fC ps z) ∂μR) = _
        rw [← hcomm]
        unfold iterInt
        refine integral_congr_ae (.of_forall fun g ↦ ?_)
        change inner ℝ φ (fR w g.1 • ρ (realFactorHom F₀ N w g) (convList μR μC ρ fR fC ps z)) = _
        rw [inner_smul_right]; congr 1
        have hadj : inner ℝ φ (ρ (realFactorHom F₀ N w g) (convList μR μC ρ fR fC ps z)) =
            inner ℝ (ρ (realFactorHom F₀ N w g)⁻¹ φ) (convList μR μC ρ fR fC ps z) := by
          nth_rw 2 [← rep_one_apply ρ (convList μR μC ρ fR fC ps z)]
          rw [← inv_mul_cancel (realFactorHom F₀ N w g), rep_mul_apply, hunit.inner_map_map]
        rw [hadj, ih]; congr 1; funext h; dsimp only
        rw [rep_mul_apply]
        nth_rw 1 [← rep_one_apply ρ (ρ h z)]
        rw [← inv_mul_cancel (realFactorHom F₀ N w g), rep_mul_apply, hunit.inner_map_map]
      · change inner ℝ φ (convOp μC (ρCpx ρ w) (fC w) (convList μR μC ρ fR fC ps z)) = _
        rw [convOp_def]
        have hint := integrable_conv μC (hsc.restrict (cpxFactorHom F₀ N w))
          (hfC w).1 (hfC w).2 (convList μR μC ρ fR fC ps z)
        have hcomm := (innerSL ℝ φ).integral_comp_comm hint
        change (innerSL ℝ φ) (∫ g : Matrix.SpecialLinearGroup (Fin N) ℂ,
          fC w g.1 • (ρ.restrict (cpxFactorHom F₀ N w) g) (convList μR μC ρ fR fC ps z) ∂μC) = _
        rw [← hcomm]
        unfold iterInt
        refine integral_congr_ae (.of_forall fun g ↦ ?_)
        change inner ℝ φ (fC w g.1 • ρ (cpxFactorHom F₀ N w g) (convList μR μC ρ fR fC ps z)) = _
        rw [inner_smul_right]; congr 1
        have hadj : inner ℝ φ (ρ (cpxFactorHom F₀ N w g) (convList μR μC ρ fR fC ps z)) =
            inner ℝ (ρ (cpxFactorHom F₀ N w g)⁻¹ φ) (convList μR μC ρ fR fC ps z) := by
          nth_rw 2 [← rep_one_apply ρ (convList μR μC ρ fR fC ps z)]
          rw [← inv_mul_cancel (cpxFactorHom F₀ N w g), rep_mul_apply, hunit.inner_map_map]
        rw [hadj, ih]; congr 1; funext h; dsimp only
        rw [rep_mul_apply]
        nth_rw 1 [← rep_one_apply ρ (ρ h z)]
        rw [← inv_mul_cancel (cpxFactorHom F₀ N w g), rep_mul_apply, hunit.inner_map_map]

private def piInsertMeasEquiv {α G : Type*} [DecidableEq α] [MeasurableSpace G]
    (s s' : Finset α) (w : α) (hw_mem : w ∈ s') (hw_not : w ∉ s)
    (hs_iff : ∀ v, v ∈ s' ↔ v = w ∨ v ∈ s) :
    ({v // v ∈ s'} → G) ≃ᵐ G × ({v // v ∈ s} → G) :=
  let _ : Unique {x : {v // v ∈ s'} // x.1 = w} :=
    ⟨⟨⟨⟨w, hw_mem⟩, rfl⟩⟩, fun ⟨⟨_, _⟩, hv⟩ ↦ Subtype.ext (Subtype.ext hv)⟩
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {v // v ∈ s'} ↦ G) (fun x ↦ x.1 = w)).trans
    ((MeasurableEquiv.piUnique (fun _ : {x : {v // v ∈ s'} // x.1 = w} ↦ G)).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : {v // v ∈ s} ↦ G)
        { toFun := fun x : {x : {v // v ∈ s'} // x.1 ≠ w} ↦ ⟨x.1.1, by
            rcases (hs_iff x.1.1).mp x.1.2 with h1 | h2
            · exact absurd h1 x.2
            · exact h2⟩
          invFun := fun y : {v // v ∈ s} ↦ ⟨⟨y.1, (hs_iff y.1).mpr (Or.inr y.2)⟩,
            fun h ↦ hw_not (h ▸ y.2)⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }))

private theorem piInsertMeasEquiv_apply {α G : Type*} [DecidableEq α] [MeasurableSpace G]
    (s s' : Finset α) (w : α) (hw_mem : w ∈ s') (hw_not : w ∉ s)
    (hs_iff : ∀ v, v ∈ s' ↔ v = w ∨ v ∈ s) (p : {v // v ∈ s'} → G) :
    piInsertMeasEquiv s s' w hw_mem hw_not hs_iff p =
      (p ⟨w, hw_mem⟩, fun v : {v // v ∈ s} ↦ p ⟨v.1, (hs_iff v.1).mpr (Or.inr v.2)⟩) := rfl

private theorem prodCongr_apply_mk {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (e₁ : α ≃ᵐ β) (e₂ : γ ≃ᵐ δ) (x : α × γ) :
    e₁.prodCongr e₂ x = (e₁ x.1, e₂ x.2) := rfl

private theorem prodAssoc_apply_mk {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (x : (α × β) × γ) :
    MeasurableEquiv.prodAssoc x = (x.1.1, (x.1.2, x.2)) := rfl

private theorem prodComm_apply_mk {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (x : α × β) : MeasurableEquiv.prodComm x = (x.2, x.1) := rfl

private theorem measurePreserving_piInsertMeasEquiv {α G : Type*} [DecidableEq α]
    [MeasurableSpace G] (μ : Measure G) [SigmaFinite μ]
    (s s' : Finset α) (w : α) (hw_mem : w ∈ s') (hw_not : w ∉ s)
    (hs_iff : ∀ v, v ∈ s' ↔ v = w ∨ v ∈ s) :
    MeasurePreserving (piInsertMeasEquiv (G := G) s s' w hw_mem hw_not hs_iff)
      (Measure.pi fun _ : {v // v ∈ s'} ↦ μ) (μ.prod (Measure.pi fun _ : {v // v ∈ s} ↦ μ)) := by
  let _ : Unique {x : {v // v ∈ s'} // x.1 = w} :=
    ⟨⟨⟨⟨w, hw_mem⟩, rfl⟩⟩, fun ⟨⟨_, _⟩, hv⟩ ↦ Subtype.ext (Subtype.ext hv)⟩
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : {v // v ∈ s'} ↦ μ) (fun x ↦ x.1 = w)
  have h2 := measurePreserving_piUnique (fun _ : {x : {v // v ∈ s'} // x.1 = w} ↦ μ)
  have h3 := measurePreserving_piCongrLeft (fun _ : {v // v ∈ s} ↦ μ)
    { toFun := fun x : {x : {v // v ∈ s'} // x.1 ≠ w} ↦ ⟨x.1.1, by
        rcases (hs_iff x.1.1).mp x.1.2 with h1 | h2
        · exact absurd h1 x.2
        · exact h2⟩
      invFun := fun y : {v // v ∈ s} ↦ ⟨⟨y.1, (hs_iff y.1).mpr (Or.inr y.2)⟩,
        fun h ↦ hw_not (h ▸ y.2)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact (h2.prod h3).comp h1

private theorem piInsert_prod_eq {α G : Type*}
    (s s' : Finset α) (w : α) (hw_mem : w ∈ s') (hw_not : w ∉ s)
    (hs_iff : ∀ v, v ∈ s' ↔ v = w ∨ v ∈ s) (f : α → G → ℝ) (p : {v // v ∈ s'} → G) :
    ∏ v : {v // v ∈ s'}, f v.1 (p v) =
      f w (p ⟨w, hw_mem⟩) *
        ∏ v : {v // v ∈ s}, f v.1 (p ⟨v.1, (hs_iff v.1).mpr (Or.inr v.2)⟩) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨w, hw_mem⟩)]
  congr 1
  refine Finset.prod_bij (fun x hx ↦ (⟨x.1, by
      rcases (hs_iff x.1).mp x.2 with h1 | h2
      · exact absurd (Subtype.ext h1) (Finset.mem_erase.mp hx).1
      · exact h2⟩ : {v // v ∈ s}))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ _ x₂ _ h ↦ Subtype.ext (congrArg (Subtype.val : {v // v ∈ s} → α) h))
    (fun y _ ↦ ⟨⟨y.1, (hs_iff y.1).mpr (Or.inr y.2)⟩,
      Finset.mem_erase.mpr ⟨fun h ↦ by
        have hval : y.1 = w := congrArg (Subtype.val : {v // v ∈ s'} → α) h
        exact hw_not (hval ▸ y.2), Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private theorem measure_pi_of_isEmpty {ι G : Type*} [Fintype ι] [IsEmpty ι]
    [MeasurableSpace G] (μ : Measure G) [SigmaFinite μ] :
    (Measure.pi fun _ : ι ↦ μ) = Measure.dirac isEmptyElim := by
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi fun i ↦ isEmptyElim i),
    Set.indicator_of_mem (fun i _ ↦ isEmptyElim i), Pi.one_apply, Fintype.prod_empty]

private theorem iterInt_allPlaces_eq_integral
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ}
    {fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hfR : ∀ w, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1))
    (hfC : ∀ w, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1))
    {Φ : ArchProd F₀ N → ℝ} (hΦ : Continuous Φ) :
    iterInt μR μC fR fC (allPlacesList F₀) Φ =
      ∫ h : ArchProd F₀ N, prodKernel fR fC h * Φ h ∂(archProdHaar μR μC) := by
  classical
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := locCompact_sl ℝ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℝ) := secCount_sl ℝ N
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) := locCompact_sl ℂ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℂ) := secCount_sl ℂ N
  have _ : SigmaFinite μR := inferInstance
  have _ : SigmaFinite μC := inferInstance
  let extFun (sR : Finset (RealPlace F₀)) (sC : Finset (ComplexPlace F₀))
      (q : ({v // v ∈ sR} → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
        ({v // v ∈ sC} → Matrix.SpecialLinearGroup (Fin N) ℂ)) : ArchProd F₀ N :=
    (fun v ↦ if hv : v ∈ sR then q.1 ⟨v, hv⟩ else 1,
     fun v ↦ if hv : v ∈ sC then q.2 ⟨v, hv⟩ else 1)
  have hext_cont : ∀ (sR : Finset (RealPlace F₀)) (sC : Finset (ComplexPlace F₀)),
      Continuous (extFun sR sC) := fun sR sC ↦
    (continuous_pi fun v ↦ by
      by_cases hv : v ∈ sR
      · simp only [hv, ↓reduceDIte]
        exact (continuous_apply (⟨v, hv⟩ : {v // v ∈ sR})).comp continuous_fst
      · simp only [hv, ↓reduceDIte]; exact continuous_const).prodMk
    (continuous_pi fun v ↦ by
      by_cases hv : v ∈ sC
      · simp only [hv, ↓reduceDIte]
        exact (continuous_apply (⟨v, hv⟩ : {v // v ∈ sC})).comp continuous_snd
      · simp only [hv, ↓reduceDIte]; exact continuous_const)
  have hgen : ∀ (ps : List (ProdPlace F₀)), ps.Nodup →
      ∀ (Ψ : ArchProd F₀ N → ℝ), Continuous Ψ →
      let sR : Finset (RealPlace F₀) := Finset.univ.filter fun w ↦ Sum.inl w ∈ ps
      let sC : Finset (ComplexPlace F₀) := Finset.univ.filter fun w ↦ Sum.inr w ∈ ps
      iterInt μR μC fR fC ps Ψ =
        ∫ p : ({w // w ∈ sR} → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
              ({w // w ∈ sC} → Matrix.SpecialLinearGroup (Fin N) ℂ),
          ((∏ w : {w // w ∈ sR}, fR w.1 (p.1 w).1) * (∏ w : {w // w ∈ sC}, fC w.1 (p.2 w).1)) *
            Ψ (extFun sR sC p)
          ∂((Measure.pi fun _ : {w // w ∈ sR} ↦ μR).prod
            (Measure.pi fun _ : {w // w ∈ sC} ↦ μC)) := by
    intro ps
    induction ps with
    | nil =>
        intro _ Ψ _
        dsimp only [iterInt]
        set sR₀ : Finset (RealPlace F₀) := Finset.univ.filter fun w ↦
          (Sum.inl w : ProdPlace F₀) ∈ ([] : List _)
        set sC₀ : Finset (ComplexPlace F₀) := Finset.univ.filter fun w ↦
          (Sum.inr w : ProdPlace F₀) ∈ ([] : List _)
        have hER : IsEmpty {w // w ∈ sR₀} := ⟨fun x ↦ by
          have hx := x.2; simp [sR₀] at hx⟩
        have hEC : IsEmpty {w // w ∈ sC₀} := ⟨fun x ↦ by
          have hx := x.2; simp [sC₀] at hx⟩
        rw [measure_pi_of_isEmpty μR, measure_pi_of_isEmpty μC, Measure.dirac_prod_dirac,
          integral_dirac]
        have h1 : extFun sR₀ sC₀ (isEmptyElim, isEmptyElim) = 1 :=
          Prod.ext (funext fun w ↦ dite_eq_right fun hw ↦ hER.false ⟨w, hw⟩)
            (funext fun w ↦ dite_eq_right fun hw ↦ hEC.false ⟨w, hw⟩)
        change Ψ 1 = ((∏ w : {w // w ∈ sR₀}, _) * (∏ w : {w // w ∈ sC₀}, _)) *
            Ψ (extFun sR₀ sC₀ (isEmptyElim, isEmptyElim))
        rw [h1, Fintype.prod_empty, Fintype.prod_empty, mul_one, one_mul]
    | cons p ps ih =>
        intro hnd Ψ hΨ
        rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_ps⟩
        let sR : Finset (RealPlace F₀) := Finset.univ.filter fun v ↦ Sum.inl v ∈ ps
        let sC : Finset (ComplexPlace F₀) := Finset.univ.filter fun v ↦ Sum.inr v ∈ ps
        have _ : (Measure.pi fun _ : {v // v ∈ sR} ↦ μR).IsHaarMeasure := pi_isHaarMeasure μR
        have _ : (Measure.pi fun _ : {v // v ∈ sC} ↦ μC).IsHaarMeasure := pi_isHaarMeasure μC
        rcases p with w | w
        · let sR' : Finset (RealPlace F₀) := Finset.univ.filter fun v ↦ Sum.inl v ∈ Sum.inl w :: ps
          have hsC_eq : (Finset.univ.filter fun v : ComplexPlace F₀ ↦
              (Sum.inr v : ProdPlace F₀) ∈ Sum.inl w :: ps) = sC := by ext v; simp [sC]
          have hw_mem : w ∈ sR' := by simp [sR']
          have hw_not : w ∉ sR := by simp [sR, hnot]
          have hsR_iff : ∀ v : RealPlace F₀, v ∈ sR' ↔ v = w ∨ v ∈ sR := fun v ↦ by simp [sR', sR]
          let eSplit := piInsertMeasEquiv (G := Matrix.SpecialLinearGroup (Fin N) ℝ)
            sR sR' w hw_mem hw_not hsR_iff
          let eTot := (eSplit.prodCongr
              (MeasurableEquiv.refl ({v // v ∈ sC} → Matrix.SpecialLinearGroup (Fin N) ℂ))).trans
            MeasurableEquiv.prodAssoc
          have hmp_tot : MeasurePreserving eTot
              ((Measure.pi fun _ : {v // v ∈ sR'} ↦ μR).prod
                (Measure.pi fun _ : {v // v ∈ sC} ↦ μC))
              (μR.prod ((Measure.pi fun _ : {v // v ∈ sR} ↦ μR).prod
                (Measure.pi fun _ : {v // v ∈ sC} ↦ μC))) :=
            (MeasureTheory.measurePreserving_prodAssoc _ _ _).comp
              ((measurePreserving_piInsertMeasEquiv μR sR sR' w hw_mem hw_not hsR_iff).prod
                (MeasurePreserving.id _))
          dsimp only [iterInt]
          have hrew : ∀ g : Matrix.SpecialLinearGroup (Fin N) ℝ,
              iterInt μR μC fR fC ps (fun h ↦ Ψ (realFactorHom F₀ N w g * h)) = _ :=
            fun g ↦ ih hnd_ps (fun h ↦ Ψ (realFactorHom F₀ N w g * h))
              (hΨ.comp (continuous_const.mul continuous_id))
          simp_rw [hrew, ← integral_const_mul]
          have hint_tot : Integrable
              (fun x : Matrix.SpecialLinearGroup (Fin N) ℝ ×
                (({v // v ∈ sR} → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
                 ({v // v ∈ sC} → Matrix.SpecialLinearGroup (Fin N) ℂ)) ↦
                fR w x.1.1 *
                  (((∏ v : {v // v ∈ sR}, fR v.1 (x.2.1 v).1) *
                    (∏ v : {v // v ∈ sC}, fC v.1 (x.2.2 v).1)) *
                    Ψ (realFactorHom F₀ N w x.1 * extFun sR sC x.2)))
              (μR.prod ((Measure.pi fun _ : {v // v ∈ sR} ↦ μR).prod
                (Measure.pi fun _ : {v // v ∈ sC} ↦ μC))) := by
            have hcont : Continuous (fun x : Matrix.SpecialLinearGroup (Fin N) ℝ ×
                (({v // v ∈ sR} → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
                 ({v // v ∈ sC} → Matrix.SpecialLinearGroup (Fin N) ℂ)) ↦
                fR w x.1.1 *
                  (((∏ v : {v // v ∈ sR}, fR v.1 (x.2.1 v).1) *
                    (∏ v : {v // v ∈ sC}, fC v.1 (x.2.2 v).1)) *
                    Ψ (realFactorHom F₀ N w x.1 * extFun sR sC x.2))) :=
              ((hfR w).1.comp continuous_fst).mul
                (((continuous_multiset_prod _ fun (v : {v // v ∈ sR}) _ ↦
                    (hfR v.1).1.comp
                      ((continuous_apply v).comp (continuous_fst.comp continuous_snd))).mul
                  (continuous_multiset_prod _ fun (v : {v // v ∈ sC}) _ ↦
                    (hfC v.1).1.comp
                      ((continuous_apply v).comp (continuous_snd.comp continuous_snd)))).mul
                 (hΨ.comp (((realFactorHom F₀ N w).continuous.comp continuous_fst).mul
                   ((hext_cont sR sC).comp continuous_snd))))
            refine hcont.integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact
                ((hfR w).2.isCompact.prod ((isCompact_univ_pi fun v ↦ (hfR v.1).2.isCompact).prod
                  (isCompact_univ_pi fun v ↦ (hfC v.1).2.isCompact))) fun x hx ↦ ?_)
            rw [Function.mem_support] at hx
            exact ⟨subset_tsupport _ (fun h0 ↦ hx (by simp [h0])),
              ⟨fun v _ ↦ subset_tsupport _ (fun h0 ↦ hx (by
                  rw [Finset.prod_eq_zero (Finset.mem_univ v) h0]; simp)),
               fun v _ ↦ subset_tsupport _ (fun h0 ↦ hx (by
                  rw [Finset.prod_eq_zero (Finset.mem_univ v) h0]; simp))⟩⟩
          rw [← integral_prod _ hint_tot, ← hmp_tot.integral_comp']
          revert hsC_eq
          generalize Finset.univ.filter (fun v : ComplexPlace F₀ ↦
            (Sum.inr v : ProdPlace F₀) ∈ Sum.inl w :: ps) = sC'
          rintro rfl
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          have hprod := piInsert_prod_eq sR sR' w hw_mem hw_not hsR_iff
            (fun v (g : Matrix.SpecialLinearGroup (Fin N) ℝ) ↦ fR v g.1) p.1
          have hpt : realFactorHom F₀ N w (p.1 ⟨w, hw_mem⟩) *
              extFun sR sC (fun v ↦ p.1 ⟨v.1, (hsR_iff v.1).mpr (Or.inr v.2)⟩, p.2) =
              extFun sR' sC p := by
            refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ by
              change (1 : Matrix.SpecialLinearGroup (Fin N) ℂ) * _ = _; rw [one_mul])
            change (if v = w then p.1 ⟨w, hw_mem⟩ else 1) *
                (if hv : v ∈ sR then p.1 ⟨v, (hsR_iff v).mpr (Or.inr hv)⟩ else 1) =
              if hv : v ∈ sR' then p.1 ⟨v, hv⟩ else 1
            by_cases hvw : v = w
            · subst hvw; simp [hw_not, hw_mem]
            · have hiff : v ∈ sR' ↔ v ∈ sR := by rw [hsR_iff]; exact or_iff_right hvw
              by_cases hv : v ∈ sR <;> simp [hvw, hv, hiff]
          have heTot : eTot p =
              (p.1 ⟨w, hw_mem⟩, (fun v ↦ p.1 ⟨v.1, (hsR_iff v.1).mpr (Or.inr v.2)⟩, p.2)) := by
            dsimp only [eTot, eSplit]
            rw [MeasurableEquiv.trans_apply, prodCongr_apply_mk, piInsertMeasEquiv_apply,
              MeasurableEquiv.refl_apply, prodAssoc_apply_mk]
          dsimp only [Function.comp_apply]
          rw [heTot, hprod, hpt]; ring
        · let sC' : Finset (ComplexPlace F₀) :=
            Finset.univ.filter fun v ↦ Sum.inr v ∈ Sum.inr w :: ps
          have hsR_eq : (Finset.univ.filter fun v : RealPlace F₀ ↦
              (Sum.inl v : ProdPlace F₀) ∈ Sum.inr w :: ps) = sR := by ext v; simp [sR]
          have hw_mem : w ∈ sC' := by simp [sC']
          have hw_not : w ∉ sC := by simp [sC, hnot]
          have hsC_iff : ∀ v : ComplexPlace F₀, v ∈ sC' ↔ v = w ∨ v ∈ sC :=
            fun v ↦ by simp [sC', sC]
          let eSplit := piInsertMeasEquiv (G := Matrix.SpecialLinearGroup (Fin N) ℂ)
            sC sC' w hw_mem hw_not hsC_iff
          let eTot := ((MeasurableEquiv.refl
              ({v // v ∈ sR} → Matrix.SpecialLinearGroup (Fin N) ℝ)).prodCongr eSplit).trans
            (MeasurableEquiv.prodComm.trans
              (MeasurableEquiv.prodAssoc.trans
                ((MeasurableEquiv.refl (Matrix.SpecialLinearGroup (Fin N) ℂ)).prodCongr
                  MeasurableEquiv.prodComm)))
          have hmp_tot : MeasurePreserving eTot
              ((Measure.pi fun _ : {v // v ∈ sR} ↦ μR).prod
                (Measure.pi fun _ : {v // v ∈ sC'} ↦ μC))
              (μC.prod ((Measure.pi fun _ : {v // v ∈ sR} ↦ μR).prod
                (Measure.pi fun _ : {v // v ∈ sC} ↦ μC))) :=
            ((MeasurePreserving.id _).prod Measure.measurePreserving_swap).comp
              ((MeasureTheory.measurePreserving_prodAssoc _ _ _).comp
                (Measure.measurePreserving_swap.comp
                  ((MeasurePreserving.id _).prod
                    (measurePreserving_piInsertMeasEquiv μC sC sC' w hw_mem hw_not hsC_iff))))
          dsimp only [iterInt]
          have hrew : ∀ g : Matrix.SpecialLinearGroup (Fin N) ℂ,
              iterInt μR μC fR fC ps (fun h ↦ Ψ (cpxFactorHom F₀ N w g * h)) = _ :=
            fun g ↦ ih hnd_ps (fun h ↦ Ψ (cpxFactorHom F₀ N w g * h))
              (hΨ.comp (continuous_const.mul continuous_id))
          simp_rw [hrew, ← integral_const_mul]
          have hint_tot : Integrable
              (fun x : Matrix.SpecialLinearGroup (Fin N) ℂ ×
                (({v // v ∈ sR} → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
                 ({v // v ∈ sC} → Matrix.SpecialLinearGroup (Fin N) ℂ)) ↦
                fC w x.1.1 *
                  (((∏ v : {v // v ∈ sR}, fR v.1 (x.2.1 v).1) *
                    (∏ v : {v // v ∈ sC}, fC v.1 (x.2.2 v).1)) *
                    Ψ (cpxFactorHom F₀ N w x.1 * extFun sR sC x.2)))
              (μC.prod ((Measure.pi fun _ : {v // v ∈ sR} ↦ μR).prod
                (Measure.pi fun _ : {v // v ∈ sC} ↦ μC))) := by
            have hcont : Continuous (fun x : Matrix.SpecialLinearGroup (Fin N) ℂ ×
                (({v // v ∈ sR} → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
                 ({v // v ∈ sC} → Matrix.SpecialLinearGroup (Fin N) ℂ)) ↦
                fC w x.1.1 *
                  (((∏ v : {v // v ∈ sR}, fR v.1 (x.2.1 v).1) *
                    (∏ v : {v // v ∈ sC}, fC v.1 (x.2.2 v).1)) *
                    Ψ (cpxFactorHom F₀ N w x.1 * extFun sR sC x.2))) :=
              ((hfC w).1.comp continuous_fst).mul
                (((continuous_multiset_prod _ fun (v : {v // v ∈ sR}) _ ↦
                    (hfR v.1).1.comp
                      ((continuous_apply v).comp (continuous_fst.comp continuous_snd))).mul
                  (continuous_multiset_prod _ fun (v : {v // v ∈ sC}) _ ↦
                    (hfC v.1).1.comp
                      ((continuous_apply v).comp (continuous_snd.comp continuous_snd)))).mul
                 (hΨ.comp (((cpxFactorHom F₀ N w).continuous.comp continuous_fst).mul
                   ((hext_cont sR sC).comp continuous_snd))))
            refine hcont.integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact
                ((hfC w).2.isCompact.prod ((isCompact_univ_pi fun v ↦ (hfR v.1).2.isCompact).prod
                  (isCompact_univ_pi fun v ↦ (hfC v.1).2.isCompact))) fun x hx ↦ ?_)
            rw [Function.mem_support] at hx
            exact ⟨subset_tsupport _ (fun h0 ↦ hx (by simp [h0])),
              ⟨fun v _ ↦ subset_tsupport _ (fun h0 ↦ hx (by
                  rw [Finset.prod_eq_zero (Finset.mem_univ v) h0]; simp)),
               fun v _ ↦ subset_tsupport _ (fun h0 ↦ hx (by
                  rw [Finset.prod_eq_zero (Finset.mem_univ v) h0]; simp))⟩⟩
          rw [← integral_prod _ hint_tot, ← hmp_tot.integral_comp']
          revert hsR_eq
          generalize Finset.univ.filter (fun v : RealPlace F₀ ↦
            (Sum.inl v : ProdPlace F₀) ∈ Sum.inr w :: ps) = sR'
          rintro rfl
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          have hprod := piInsert_prod_eq sC sC' w hw_mem hw_not hsC_iff
            (fun v (g : Matrix.SpecialLinearGroup (Fin N) ℂ) ↦ fC v g.1) p.2
          have hpt : cpxFactorHom F₀ N w (p.2 ⟨w, hw_mem⟩) *
              extFun sR sC (p.1, fun v ↦ p.2 ⟨v.1, (hsC_iff v.1).mpr (Or.inr v.2)⟩) =
              extFun sR sC' p := by
            refine Prod.ext (funext fun v ↦ by
              change (1 : Matrix.SpecialLinearGroup (Fin N) ℝ) * _ = _; rw [one_mul])
              (funext fun v ↦ ?_)
            change (if v = w then p.2 ⟨w, hw_mem⟩ else 1) *
                (if hv : v ∈ sC then p.2 ⟨v, (hsC_iff v).mpr (Or.inr hv)⟩ else 1) =
              if hv : v ∈ sC' then p.2 ⟨v, hv⟩ else 1
            by_cases hvw : v = w
            · subst hvw; simp [hw_not, hw_mem]
            · have hiff : v ∈ sC' ↔ v ∈ sC := by rw [hsC_iff]; exact or_iff_right hvw
              by_cases hv : v ∈ sC <;> simp [hvw, hv, hiff]
          have heTot : eTot p =
              (p.2 ⟨w, hw_mem⟩, (p.1, fun v ↦ p.2 ⟨v.1, (hsC_iff v.1).mpr (Or.inr v.2)⟩)) := by
            dsimp only [eTot, eSplit]
            rw [MeasurableEquiv.trans_apply, prodCongr_apply_mk, MeasurableEquiv.refl_apply,
              piInsertMeasEquiv_apply, MeasurableEquiv.trans_apply, prodComm_apply_mk,
              MeasurableEquiv.trans_apply, prodAssoc_apply_mk, prodCongr_apply_mk,
              MeasurableEquiv.refl_apply, prodComm_apply_mk]
          dsimp only [Function.comp_apply]
          rw [heTot, hprod, hpt]; ring
  rw [hgen (allPlacesList F₀) (allPlacesList_nodup F₀) Φ hΦ]
  let sR := Finset.univ.filter fun w : RealPlace F₀ ↦ Sum.inl w ∈ allPlacesList F₀
  let sC := Finset.univ.filter fun w : ComplexPlace F₀ ↦ Sum.inr w ∈ allPlacesList F₀
  let eR : {w // w ∈ sR} ≃ RealPlace F₀ :=
    { toFun := Subtype.val, invFun := fun w ↦ ⟨w, by simp [sR, mem_allPlacesList]⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eC : {w // w ∈ sC} ≃ ComplexPlace F₀ :=
    { toFun := Subtype.val, invFun := fun w ↦ ⟨w, by simp [sC, mem_allPlacesList]⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hmp : MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ : RealPlace F₀ ↦ Matrix.SpecialLinearGroup (Fin N) ℝ)
          eR).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : ComplexPlace F₀ ↦ Matrix.SpecialLinearGroup (Fin N) ℂ)
          eC))
      ((Measure.pi fun _ : {w // w ∈ sR} ↦ μR).prod (Measure.pi fun _ : {w // w ∈ sC} ↦ μC))
      ((Measure.pi fun _ : RealPlace F₀ ↦ μR).prod (Measure.pi fun _ : ComplexPlace F₀ ↦ μC)) :=
    (measurePreserving_piCongrLeft (fun _ : RealPlace F₀ ↦ μR) eR).prod
      (measurePreserving_piCongrLeft (fun _ : ComplexPlace F₀ ↦ μC) eC)
  have hcomp := hmp.integral_comp'
    (g := fun y : (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) ↦ prodKernel fR fC y * Φ y)
  refine Eq.trans ?_ hcomp
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  have hR : ∏ w : RealPlace F₀, fR w (p.1 (eR.symm w)).1 = ∏ w : {w // w ∈ sR}, fR w.1 (p.1 w).1 :=
    Fintype.prod_equiv eR.symm _ _ fun _ ↦ rfl
  have hC : ∏ w : ComplexPlace F₀, fC w (p.2 (eC.symm w)).1 =
      ∏ w : {w // w ∈ sC}, fC w.1 (p.2 w).1 :=
    Fintype.prod_equiv eC.symm _ _ fun _ ↦ rfl
  have hpt : (fun w : RealPlace F₀ ↦ p.1 (eR.symm w), fun w : ComplexPlace F₀ ↦ p.2 (eC.symm w)) =
      (fun w : RealPlace F₀ ↦ if hw : w ∈ sR then p.1 ⟨w, hw⟩ else 1,
       fun w : ComplexPlace F₀ ↦ if hw : w ∈ sC then p.2 ⟨w, hw⟩ else 1) :=
    Prod.ext (funext fun w ↦ by simp [eR, sR, mem_allPlacesList])
      (funext fun w ↦ by simp [eC, sC, mem_allPlacesList])
  change ((∏ w : {w // w ∈ sR}, fR w.1 (p.1 w).1) * ∏ w : {w // w ∈ sC}, fC w.1 (p.2 w).1) *
      Φ (fun w ↦ if hw : w ∈ sR then p.1 ⟨w, hw⟩ else 1,
         fun w ↦ if hw : w ∈ sC then p.2 ⟨w, hw⟩ else 1) =
    prodKernel fR fC (fun w ↦ p.1 (eR.symm w), fun w ↦ p.2 (eC.symm w)) *
      Φ (fun w ↦ p.1 (eR.symm w), fun w ↦ p.2 (eC.symm w))
  unfold prodKernel; dsimp only
  rw [hR, hC, hpt]

private theorem actDom_eq_fundDomReturn_mul (C : CongCover F₀ N) (q g : ArchProd F₀ N) :
    actDom C q g =
      (fundDomReturn (orbitUnique_congRange C) (q * g) : ArchProd F₀ N) * (q * g) := by
  obtain ⟨γ, hγ⟩ := (fundDomReturn (orbitUnique_congRange C) (q * g)).2
  have hm := fundDomReturn_mul_mem (orbitUnique_congRange C) (q * g)
  rw [← hγ] at hm
  have hret : retElem C q g = γ := (retElem_eq_iff C q g γ).mpr hm
  change congEmbed F₀ N (retElem C q g) * (q * g) = _
  rw [hret, hγ]

private theorem cont_fundKoopman_of_lt_top (hN : 5 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N) (hfin : μ C.fundDom < ⊤) :
    (fundKoopman hN μ C).IsJointlyContinuous := by
  have _ : μ.IsMulRightInvariant := right_inv_arch hN μ
  have _ : Countable (congEmbed F₀ N).range := countable_congRange F₀ N
  let ν := μ.restrict C.fundDom
  let π := fundKoopman hN μ C
  have hunit := unitary_fundKoopman hN μ C
  have hfund : MeasurableSet C.fundDom :=
    (BorelSpace.measurable_eq (α := ArchProd F₀ N)) ▸ C.measFund
  have hF := orbitUnique_congRange C
  rw [hunit.isJointlyContinuous_iff_forall_continuousAt_one]
  refine Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (motive := fun φ : Lp ℝ 2 ν ↦ ContinuousAt (fun g : ArchProd F₀ N ↦ π g φ) 1) ?_ ?_ ?_
  · intro c s hs hνs
    let A : Set (ArchProd F₀ N) := s ∩ C.fundDom
    have hA : MeasurableSet A := hs.inter hfund
    have hνA : ν A ≠ ∞ := ((measure_mono Set.inter_subset_left).trans_lt hνs).ne
    have hind_eq : (Lp.simpleFunc.indicatorConst 2 hs hνs.ne c : Lp ℝ 2 ν) =
        indicatorConstLp 2 hA hνA c := by
      rw [Lp.simpleFunc.coe_indicatorConst]
      refine Lp.ext_iff.mpr ?_
      filter_upwards
        [indicatorConstLp_coeFn (s := s) (p := 2) (hs := hs) (hμs := hνs.ne) (c := c),
         indicatorConstLp_coeFn (s := A) (p := 2) (hs := hA) (hμs := hνA) (c := c),
         ae_restrict_mem hfund] with q h1 h2 hq
      rw [h1, h2]
      by_cases hqs : q ∈ s
      · have hqA : q ∈ A := ⟨hqs, hq⟩
        rw [Set.indicator_of_mem hqs, Set.indicator_of_mem hqA]
      · have hqA : q ∉ A := fun h ↦ hqs h.1
        rw [Set.indicator_of_notMem hqs, Set.indicator_of_notMem hqA]
    rw [hind_eq, ContinuousAt, map_one, one_apply_eq_self]
    have hstep : (fun g : ArchProd F₀ N ↦ π g (indicatorConstLp 2 hA hνA c)) =
        fun g ↦ indicatorConstLp 2
          (hA.preimage (pres_actDom hN μ C g).measurable)
          (by rwa [(pres_actDom hN μ C g).measure_preimage hA.nullMeasurableSet]) c :=
      funext fun g ↦ Lp.indicatorConstLp_compMeasurePreserving hA hνA c (pres_actDom hN μ C g)
    rw [hstep]
    have htend := tendsto_symmDiff_rightAct_fundamentalDomain
      (Γ := (congEmbed F₀ N).range) μ hfund hF hfin hA Set.inter_subset_right
    have hact : (fun g : ArchProd F₀ N ↦
        ν (((fun q ↦ (fundDomReturn hF (q * g) : ArchProd F₀ N) * (q * g)) ⁻¹' A) ∆ A)) =
        fun g : ArchProd F₀ N ↦ ν (((fun q ↦ actDom C q g) ⁻¹' A) ∆ A) := by
      funext g; congr 3; funext q; exact (actDom_eq_fundDomReturn_mul C q g).symm
    rw [hact] at htend
    exact tendsto_indicatorConstLp_set (by norm_num : (2 : ℝ≥0∞) ≠ ∞) htend
  · intro f₁ f₂ hf₁ hf₂ _ h1 h2
    exact (h1.add h2).congr (.of_forall fun g ↦ ((π g).map_add _ _).symm)
  · rw [isClosed_iff_nhds]
    intro φ hcl
    change ContinuousAt (fun g : ArchProd F₀ N ↦ π g φ) 1
    rw [ContinuousAt, map_one, one_apply_eq_self, Metric.tendsto_nhds]
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    obtain ⟨ψ, hψ_dist, hψ_mem⟩ := hcl (Metric.ball φ (ε / 3)) (Metric.ball_mem_nhds φ hε3)
    have hφψ : ‖φ - ψ‖ < ε / 3 := by simpa [dist_eq_norm'] using hψ_dist
    have hψ_cont : ContinuousAt (fun g : ArchProd F₀ N ↦ π g ψ) 1 := hψ_mem
    rw [ContinuousAt, map_one, one_apply_eq_self, Metric.tendsto_nhds] at hψ_cont
    filter_upwards [hψ_cont (ε / 3) hε3] with g hg_ψ
    rw [dist_eq_norm] at hg_ψ ⊢
    have hsplit : π g φ - φ = π g (φ - ψ) + (π g ψ - ψ) + (ψ - φ) := by rw [map_sub]; abel
    rw [hsplit]
    calc ‖π g (φ - ψ) + (π g ψ - ψ) + (ψ - φ)‖
        ≤ ‖π g (φ - ψ)‖ + ‖π g ψ - ψ‖ + ‖ψ - φ‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = 2 * ‖φ - ψ‖ + ‖π g ψ - ψ‖ := by
          rw [hunit.norm_map g (φ - ψ), norm_sub_rev ψ φ]; ring
      _ < 2 * (ε / 3) + ε / 3 := by linarith
      _ = ε := by ring

theorem convFun_ae_eq_convList (hN : 5 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    (hfin : (archProdHaar (F₀ := F₀) (N := N) μR μC) C.fundDom < ⊤)
    {fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ}
    {fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hfR : ∀ w, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1))
    (hfC : ∀ w, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1))
    (z : Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) :
    convFun μR μC C fR fC z =ᵐ[(archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom]
      ((convList μR μC (fundKoopman hN (archProdHaar μR μC) C) fR fC
        (allPlacesList F₀) z :
          Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) :
        ArchProd F₀ N → ℝ) := by
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
  have _ : μ.IsHaarMeasure := isHaarMeasure_archProdHaar μR μC
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := locCompact_sl ℝ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℝ) := secCount_sl ℝ N
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) := locCompact_sl ℂ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℂ) := secCount_sl ℂ N
  have _ : SigmaFinite μ := inferInstance
  let ν := μ.restrict C.fundDom
  have _ : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  let ρK := fundKoopman hN μ C
  have hunit : ρK.IsUnitary := unitary_fundKoopman hN μ C
  have hsc : ρK.IsJointlyContinuous := cont_fundKoopman_of_lt_top hN μ C hfin
  have hF_c : Continuous (prodKernel fR fC) :=
    continuous_prodKernel (fun w ↦ (hfR w).1) (fun w ↦ (hfC w).1)
  have hF_cs : HasCompactSupport (prodKernel fR fC) :=
    hasCompactSupport_prodKernel (fun w ↦ (hfR w).2) (fun w ↦ (hfC w).2)
  have hF_int : Integrable (fun h ↦ |prodKernel fR fC h|) μ :=
    hF_c.abs.integrable_of_hasCompactSupport (hF_cs.comp_left abs_zero)
  have hcont_cf : Continuous (convFun μR μC C fR fC z) :=
    continuous_convFun μR μC C hfin hfR hfC z
  have hz_m : Measurable (z : ArchProd F₀ N → ℝ) := (Lp.stronglyMeasurable z).measurable
  have hfz_m : Measurable (fundExt C z) := measurable_fundExt C hz_m
  have hmem_cf : MemLp (convFun μR μC C fR fC z) 2 ν := by
    rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2eq : eLpNorm (convFun μR μC C fR fC z) (2 : ℝ≥0) ν ^ ((2 : ℝ≥0) : ℝ) =
        ∫⁻ q, (‖convFun μR μC C fR fC z q‖ₑ) ^ ((2 : ℝ≥0) : ℝ) ∂ν :=
      eLpNorm_nnreal_pow_eq_lintegral (by norm_num) hcont_cf.aestronglyMeasurable
    change eLpNorm (convFun μR μC C fR fC z) (2 : ℝ≥0) ν ^ ((2 : ℝ≥0) : ℝ) < ⊤
    rw [h2eq]
    change ∫⁻ q, (‖convFun μR μC C fR fC z q‖ₑ) ^ (2 : ℝ) ∂ν < ⊤
    let cF : ℝ := ∫ h, |prodKernel fR fC h| ∂μ
    have hpt_sq : ∀ q : ArchProd F₀ N,
        (‖convFun μR μC C fR fC z q‖ₑ) ^ (2 : ℝ) ≤
          ENNReal.ofReal cF * ∫⁻ h, ENNReal.ofReal |prodKernel fR fC h| *
            (‖fundExt C z (q * h)‖ₑ) ^ (2 : ℝ) ∂μ := fun q ↦ by
      have h1 : ‖convFun μR μC C fR fC z q‖ₑ ≤
          ∫⁻ h, ENNReal.ofReal |prodKernel fR fC h| * ‖fundExt C z (q * h)‖ₑ ∂μ := by
        calc ‖∫ h, prodKernel fR fC h * fundExt C z (q * h) ∂μ‖ₑ
            ≤ ∫⁻ h, ‖prodKernel fR fC h * fundExt C z (q * h)‖ₑ ∂μ :=
              eNorm_integral_le_lintegral_eNorm _
          _ = ∫⁻ h, ENNReal.ofReal |prodKernel fR fC h| * ‖fundExt C z (q * h)‖ₑ ∂μ :=
              lintegral_congr fun h ↦ by rw [eNorm_mul, Real.eNorm_eq_ofReal_abs]
      have hcs : (∫⁻ h, ENNReal.ofReal |prodKernel fR fC h| * ‖fundExt C z (q * h)‖ₑ ∂μ) ^ (2 : ℝ) ≤
          (∫⁻ h, ENNReal.ofReal |prodKernel fR fC h| ∂μ) *
            (∫⁻ h, ENNReal.ofReal |prodKernel fR fC h| *
              (‖fundExt C z (q * h)‖ₑ) ^ (2 : ℝ) ∂μ) := by
        have hrew : (fun h ↦ ENNReal.ofReal |prodKernel fR fC h| * ‖fundExt C z (q * h)‖ₑ) =
            fun h ↦ (ENNReal.ofReal |prodKernel fR fC h|) ^ (1 / 2 : ℝ) *
              ((ENNReal.ofReal |prodKernel fR fC h|) ^ (1 / 2 : ℝ) * ‖fundExt C z (q * h)‖ₑ) := by
          funext h; rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
          norm_num
        rw [hrew]
        have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.two_two)
          ((ENNReal.measurable_ofReal.comp hF_c.abs.measurable).pow_const (1 / 2 : ℝ)).aemeasurable
          (((ENNReal.measurable_ofReal.comp hF_c.abs.measurable).pow_const (1 / 2 : ℝ)).mul
            (hfz_m.comp (measurable_const_mul q)).eNorm).aemeasurable
        have hpow := ENNReal.rpow_le_rpow hho (by norm_num : (0 : ℝ) ≤ 2)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
        have h12 : (1 / (2 : ℝ)) * 2 = 1 := by norm_num
        rw [h12, ENNReal.rpow_one, ENNReal.rpow_one] at hpow
        refine hpow.trans_eq ?_
        congr 1
        · exact lintegral_congr fun h ↦ by rw [← ENNReal.rpow_mul]; norm_num
        · exact lintegral_congr fun h ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul]
            norm_num
      rw [← ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall fun _ ↦ abs_nonneg _)] at hcs
      exact (ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)).trans hcs
    have hm_pair : Measurable (fun p : ArchProd F₀ N × ArchProd F₀ N ↦
        ENNReal.ofReal |prodKernel fR fC p.2| * (‖fundExt C z (p.1 * p.2)‖ₑ) ^ (2 : ℝ)) :=
      ((ENNReal.measurable_ofReal.comp hF_c.abs.measurable).comp measurable_snd).mul
        (((hfz_m.comp measurable_mul).eNorm).pow_const (2 : ℝ))
    have hswap : ∫⁻ q, (∫⁻ h, ENNReal.ofReal |prodKernel fR fC h| *
          (‖fundExt C z (q * h)‖ₑ) ^ (2 : ℝ) ∂μ) ∂ν =
        ∫⁻ h, ENNReal.ofReal |prodKernel fR fC h| *
          (∫⁻ q, (‖fundExt C z (q * h)‖ₑ) ^ (2 : ℝ) ∂ν) ∂μ := by
      rw [lintegral_lintegral_swap hm_pair.aemeasurable]
      exact lintegral_congr fun h ↦ lintegral_const_mul _
        (((hfz_m.comp (measurable_mul_const h)).eNorm).pow_const (2 : ℝ))
    have hinner_eq : ∀ h : ArchProd F₀ N,
        ∫⁻ q, (‖fundExt C z (q * h)‖ₑ) ^ (2 : ℝ) ∂ν =
          ∫⁻ q, (‖(z : ArchProd F₀ N → ℝ) q‖ₑ) ^ (2 : ℝ) ∂ν := fun h ↦ by
      refine (lintegral_congr fun q ↦ by rw [fundExt_actDom]).trans ?_
      have h2 := lintegral_map (μ := ν) (hz_m.eNorm.pow_const (2 : ℝ))
        (pres_actDom hN μ C h).measurable
      rw [(pres_actDom hN μ C h).map_eq] at h2
      exact h2.symm
    have hz_sq_lt : ∫⁻ q, (‖(z : ArchProd F₀ N → ℝ) q‖ₑ) ^ (2 : ℝ) ∂ν < ⊤ := by
      have h2 := (Lp.memLp z).eLpNorm_lt_top
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable z)] at h2
      simpa only [ENNReal.toReal_ofNat] using h2
    have hF_lint_lt : ∫⁻ h, ENNReal.ofReal |prodKernel fR fC h| ∂μ < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall fun _ ↦ abs_nonneg _)]
      exact ENNReal.ofReal_lt_top
    calc ∫⁻ q, (‖convFun μR μC C fR fC z q‖ₑ) ^ (2 : ℝ) ∂ν
        ≤ ∫⁻ q, ENNReal.ofReal cF * ∫⁻ h, ENNReal.ofReal |prodKernel fR fC h| *
            (‖fundExt C z (q * h)‖ₑ) ^ (2 : ℝ) ∂μ ∂ν := lintegral_mono hpt_sq
      _ = ENNReal.ofReal cF * ∫⁻ q, (∫⁻ h, ENNReal.ofReal |prodKernel fR fC h| *
            (‖fundExt C z (q * h)‖ₑ) ^ (2 : ℝ) ∂μ) ∂ν :=
          lintegral_const_mul _ (hm_pair.lintegral_prod_right')
      _ = ENNReal.ofReal cF * ∫⁻ h, ENNReal.ofReal |prodKernel fR fC h| *
            (∫⁻ q, (‖(z : ArchProd F₀ N → ℝ) q‖ₑ) ^ (2 : ℝ) ∂ν) ∂μ := by
          rw [hswap]; congr 1; exact lintegral_congr fun h ↦ by rw [hinner_eq h]
      _ = ENNReal.ofReal cF * ((∫⁻ h, ENNReal.ofReal |prodKernel fR fC h| ∂μ) *
            ∫⁻ q, (‖(z : ArchProd F₀ N → ℝ) q‖ₑ) ^ (2 : ℝ) ∂ν) := by
          rw [lintegral_mul_const _ (hF_c.abs.measurable.ennreal_ofReal)]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hF_lint_lt hz_sq_lt)
  have hl2_eq : hmem_cf.toLp (convFun μR μC C fR fC z) =
      convList μR μC ρK fR fC (allPlacesList F₀) z := by
    refine ext_inner_left ℝ fun φ ↦ ?_
    rw [inner_convList_eq_iterInt μR μC hunit hsc hfR hfC]
    have hcont_in : Continuous (fun h : ArchProd F₀ N ↦ inner ℝ φ (ρK h z)) :=
      continuous_const.inner (hsc.continuous_comp continuous_id continuous_const)
    rw [iterInt_allPlaces_eq_integral μR μC hfR hfC hcont_in]
    have hφ_m : Measurable (φ : ArchProd F₀ N → ℝ) := (Lp.stronglyMeasurable φ).measurable
    have hinner_h : ∀ h : ArchProd F₀ N,
        inner ℝ φ (ρK h z) = ∫ q, φ q * fundExt C z (q * h) ∂ν := fun h ↦ by
      rw [L2.inner_def]
      have hcomp : ((ρK h z : ArchProd F₀ N → ℝ)) =ᵐ[ν] fun q ↦ fundExt C z (q * h) := by
        refine (Lp.coeFn_compMeasurePreserving z (pres_actDom hN μ C h)).trans ?_
        filter_upwards [(pres_actDom hN μ C h).quasiMeasurePreserving.ae_eq_comp
          (Filter.EventuallyEq.rfl : (z : ArchProd F₀ N → ℝ) =ᵐ[ν] z)] with q hq
        rw [hq]; simp only [Function.comp_apply, fundExt_actDom]
      refine integral_congr_ae ?_
      filter_upwards [hcomp] with q hq
      rw [hq, RCLike.inner_apply, conj_trivial, mul_comm]
    simp_rw [hinner_h, ← integral_const_mul]
    have hz_h : ∀ h : ArchProd F₀ N, MemLp (fun q ↦ fundExt C z (q * h)) 2 ν := fun h ↦ by
      have hfeq : (fun q ↦ fundExt C z (q * h)) =
          (z : ArchProd F₀ N → ℝ) ∘ fun q ↦ actDom C q h :=
        funext fun q ↦ fundExt_actDom C z q h
      rw [hfeq]
      exact (Lp.memLp z).comp_measurePreserving (pres_actDom hN μ C h)
    have hprod_int : Integrable (Function.uncurry fun (h q : ArchProd F₀ N) ↦
        prodKernel fR fC h * (φ q * fundExt C z (q * h))) (μ.prod ν) := by
      rw [MeasureTheory.integrable_prod_iff]
      · refine ⟨.of_forall fun h ↦
            ((Lp.memLp φ).integrable_mul (hz_h h)).const_mul (prodKernel fR fC h), ?_⟩
        · have hbd : ∀ h : ArchProd F₀ N,
              ∫ q, ‖prodKernel fR fC h * (φ q * fundExt C z (q * h))‖ ∂ν ≤
                |prodKernel fR fC h| * (‖φ‖ * ‖z‖) := fun h ↦ by
            simp_rw [norm_mul, Real.norm_eq_abs (prodKernel fR fC h)]
            rw [integral_const_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hφa : MemLp (fun q ↦ |φ q|) 2 ν := (Lp.memLp φ).abs
            have hza : MemLp (fun q ↦ |fundExt C z (q * h)|) 2 ν := (hz_h h).abs
            have hcs := real_inner_le_norm (hφa.toLp fun q ↦ |φ q|)
              (hza.toLp fun q ↦ |fundExt C z (q * h)|)
            have hL : ∫ q, ‖φ q‖ * ‖fundExt C z (q * h)‖ ∂ν =
                inner ℝ (hφa.toLp fun q ↦ |φ q|)
                  (hza.toLp fun q ↦ |fundExt C z (q * h)|) := by
              rw [L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hφa.coeFn_toLp, hza.coeFn_toLp] with q h1 h2
              rw [h1, h2, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs,
                mul_comm]
            have hn1 : ‖hφa.toLp (fun q ↦ |φ q|)‖ = ‖φ‖ := by
              rw [Lp.norm_toLp, Lp.norm_def]; congr 1
              exact eLpNorm_congr_norm_ae hφa.aestronglyMeasurable (Lp.aestronglyMeasurable φ)
                (.of_forall fun q ↦ by simp)
            have hn2 : ‖hza.toLp (fun q ↦ |fundExt C z (q * h)|)‖ = ‖z‖ := by
              have hnorm_eq : ‖hza.toLp (fun q ↦ |fundExt C z (q * h)|)‖ = ‖ρK h z‖ := by
                rw [Lp.norm_toLp, Lp.norm_def]; congr 1
                refine eLpNorm_congr_norm_ae hza.aestronglyMeasurable
                  (Lp.aestronglyMeasurable (ρK h z)) ?_
                filter_upwards [Lp.coeFn_compMeasurePreserving z (pres_actDom hN μ C h)]
                  with q hq
                change ‖|fundExt C z (q * h)|‖ =
                  ‖((Lp.compMeasurePreserving (fun q ↦ actDom C q h)
                    (pres_actDom hN μ C h) z : ArchProd F₀ N → ℝ) q)‖
                rw [hq, Function.comp_apply, fundExt_actDom, Real.norm_eq_abs, abs_abs,
                  Real.norm_eq_abs]
              rw [hnorm_eq]
              exact (ContRepresentation.isUnitary_iff_norm_map ρK).mp hunit h z
            rw [hL, ← hn1, ← hn2]; exact hcs
          have hm_n : Measurable (fun p : ArchProd F₀ N × ArchProd F₀ N ↦
              ‖prodKernel fR fC p.1 * (φ p.2 * fundExt C z (p.2 * p.1))‖) :=
            ((hF_c.measurable.comp measurable_fst).mul
              ((hφ_m.comp measurable_snd).mul
                (hfz_m.comp (measurable_snd.mul measurable_fst)))).norm
          exact (hF_int.mul_const (‖φ‖ * ‖z‖)).mono'
            hm_n.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
            (.of_forall fun h ↦ by
              rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hbd h)
      · exact ((hF_c.measurable.comp measurable_fst).mul
          ((hφ_m.comp measurable_snd).mul
            (hfz_m.comp (measurable_snd.mul measurable_fst)))).aestronglyMeasurable
    rw [MeasureTheory.integral_integral_swap hprod_int, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem_cf.coeFn_toLp] with q hq
    rw [hq, RCLike.inner_apply, conj_trivial, mul_comm, convFun, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun h ↦ by ring)
  exact hmem_cf.coeFn_toLp.symm.trans (Lp.ext_iff.mp hl2_eq)

/-- Uniqueness of continuous left-`congElem`-invariant representatives on `ArchProd F₀ N`
(`\label{lem:br-grp-uniq}`). -/
theorem eq_of_continuous_cong_inv_ae_eq
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] (C : CongCover F₀ N)
    {f₁ f₂ : ArchProd F₀ N → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (hinv₁ : ∀ (γ : congElem F₀ N) (x : ArchProd F₀ N), f₁ (congEmbed F₀ N γ * x) = f₁ x)
    (hinv₂ : ∀ (γ : congElem F₀ N) (x : ArchProd F₀ N), f₂ (congEmbed F₀ N γ * x) = f₂ x)
    (hae : f₁ =ᵐ[μ.restrict C.fundDom] f₂) :
    f₁ = f₂ := by
  have _ : Countable (congEmbed F₀ N).range := countable_congRange F₀ N
  have hfund : MeasurableSet C.fundDom :=
    (BorelSpace.measurable_eq (α := ArchProd F₀ N)) ▸ C.measFund
  refine eq_of_continuous_leftInv_ae_eq (Γ := (congEmbed F₀ N).range) μ hfund
    (orbitUnique_congRange C) h₁ h₂ ?_ ?_ hae
  · rintro ⟨_, γ, rfl⟩ x; exact hinv₁ γ x
  · rintro ⟨_, γ, rfl⟩ x; exact hinv₂ γ x

private theorem continuous_comp_linearMap_of_contDiff {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (L : E₁ →ₗ[ℝ] E₂) {f : E₂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (f ∘ L) :=
  hf.continuous.comp L.toContinuousLinearMap.continuous

private theorem continuous_of_contDiff_linftyOp {𝕜 : Type} [RCLike 𝕜]
    {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ}
    (hf : @ContDiff ℝ _ (Matrix (Fin N) (Fin N) 𝕜) Matrix.linftyOpNormedAddCommGroup
      Matrix.linftyOpNormedSpace ℝ _ _ (⊤ : ℕ∞) f) :
    Continuous f := by
  have hfd : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) 𝕜) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin N → Fin N → 𝕜))
  exact @continuous_comp_linearMap_of_contDiff
    (Matrix (Fin N) (Fin N) 𝕜) (Matrix (Fin N) (Fin N) 𝕜)
    inferInstance inferInstance hfd
    Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace LinearMap.id f hf

private theorem exists_gardingRep (hN : 5 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    (hfin : (archProdHaar (F₀ := F₀) (N := N) μR μC) C.fundDom < ⊤)
    {u : Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)}
    (hu : u ∈ gardingProdSub μR μC (fundKoopman hN (archProdHaar μR μC) C)) :
    ∃ f : ArchProd F₀ N → ℝ,
      Continuous f ∧
      (∀ (γ : congElem F₀ N) (x : ArchProd F₀ N), f (congEmbed F₀ N γ * x) = f x) ∧
      f =ᵐ[(archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom]
        (u : ArchProd F₀ N → ℝ) := by
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  let ν := μ.restrict C.fundDom
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨fR, fC, z, hfR, hfC, rfl⟩
    have hfR' : ∀ w, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1) ∧
        HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1) := fun w ↦
      ⟨(continuous_of_contDiff_linftyOp (hfR w).1).comp continuous_subtype_val, (hfR w).2⟩
    have hfC' : ∀ w, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1) ∧
        HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1) := fun w ↦
      ⟨(continuous_of_contDiff_linftyOp (hfC w).1).comp continuous_subtype_val, (hfC w).2⟩
    exact ⟨convFun μR μC C fR fC z, continuous_convFun μR μC C hfin hfR' hfC' z,
      convFun_cong_inv μR μC C fR fC z, convFun_ae_eq_convList hN μR μC C hfin hfR' hfC' z⟩
  · exact ⟨0, continuous_const, fun _ _ ↦ rfl, (Lp.coeFn_zero ℝ 2 ν).symm⟩
  · rintro x y _ _ ⟨fx, hfx_c, hfx_inv, hfx_ae⟩ ⟨fy, hfy_c, hfy_inv, hfy_ae⟩
    refine ⟨fx + fy, hfx_c.add hfy_c, fun γ g ↦ by simp only [Pi.add_apply, hfx_inv, hfy_inv], ?_⟩
    filter_upwards [hfx_ae, hfy_ae, Lp.coeFn_add x y] with q h1 h2 h3
    rw [Pi.add_apply, h1, h2, ← Pi.add_apply, ← h3]
  · rintro c x _ ⟨fx, hfx_c, hfx_inv, hfx_ae⟩
    refine ⟨c • fx, hfx_c.const_smul c, fun γ g ↦ by simp only [Pi.smul_apply, hfx_inv], ?_⟩
    filter_upwards [hfx_ae, Lp.coeFn_smul c x] with q h1 h2
    rw [Pi.smul_apply, h1, ← Pi.smul_apply, ← h2]

/-- Canonical continuous left-`congElem`-invariant representative of a Gårding vector
`u ∈ gardingProdSub μR μC (fundKoopman)` (`\label{def:br-grp-rep}`). -/
def gardingRep (hN : 5 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    (hfin : (archProdHaar (F₀ := F₀) (N := N) μR μC) C.fundDom < ⊤)
    (u : Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) :
    ArchProd F₀ N → ℝ := by
  classical
  exact if hu : u ∈ gardingProdSub μR μC (fundKoopman hN (archProdHaar μR μC) C) then
    (exists_gardingRep hN μR μC C hfin hu).choose else 0

theorem gardingRep_spec (hN : 5 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    (hfin : (archProdHaar (F₀ := F₀) (N := N) μR μC) C.fundDom < ⊤)
    {u : Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)}
    (hu : u ∈ gardingProdSub μR μC (fundKoopman hN (archProdHaar μR μC) C)) :
    Continuous (gardingRep hN μR μC C hfin u) ∧
      (∀ (γ : congElem F₀ N) (x : ArchProd F₀ N),
        gardingRep hN μR μC C hfin u (congEmbed F₀ N γ * x) = gardingRep hN μR μC C hfin u x) ∧
      gardingRep hN μR μC C hfin u =ᵐ[(archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom]
        (u : ArchProd F₀ N → ℝ) := by
  classical
  unfold gardingRep; simp only [hu, ↓reduceDIte]
  exact (exists_gardingRep hN μR μC C hfin hu).choose_spec

theorem gardingRep_eq_of_spec (hN : 5 ≤ N)
    [MeasurableSpace SL(N, ℝ)] [BorelSpace SL(N, ℝ)]
    [MeasurableSpace SL(N, ℂ)] [BorelSpace SL(N, ℂ)]
    (μR : Measure SL(N, ℝ)) [μR.IsHaarMeasure] (μC : Measure SL(N, ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    (hfin : (archProdHaar (F₀ := F₀) (N := N) μR μC) C.fundDom < ⊤)
    {u : Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)}
    (hu : u ∈ gardingProdSub μR μC (fundKoopman hN (archProdHaar μR μC) C))
    {f : ArchProd F₀ N → ℝ} (hf_c : Continuous f)
    (hf_inv : ∀ (γ : congElem F₀ N) (x : ArchProd F₀ N), f (congEmbed F₀ N γ * x) = f x)
    (hf_ae : f =ᵐ[(archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom]
      (u : ArchProd F₀ N → ℝ)) :
    gardingRep hN μR μC C hfin u = f := by
  have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
  have _ : (archProdHaar (F₀ := F₀) (N := N) μR μC).IsHaarMeasure :=
    isHaarMeasure_archProdHaar μR μC
  obtain ⟨hc, hinv, hae⟩ := gardingRep_spec hN μR μC C hfin hu
  exact eq_of_continuous_cong_inv_ae_eq (archProdHaar μR μC) C hc hf_c hinv hf_inv
    (hae.trans hf_ae.symm)

theorem gardingRep_zero (hN : 5 ≤ N)
    [MeasurableSpace SL(N, ℝ)] [BorelSpace SL(N, ℝ)]
    [MeasurableSpace SL(N, ℂ)] [BorelSpace SL(N, ℂ)]
    (μR : Measure SL(N, ℝ)) [μR.IsHaarMeasure] (μC : Measure SL(N, ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    (hfin : (archProdHaar (F₀ := F₀) (N := N) μR μC) C.fundDom < ⊤) :
    gardingRep hN μR μC C hfin 0 = 0 :=
  gardingRep_eq_of_spec hN μR μC C hfin (Submodule.zero_mem _) continuous_const (fun _ _ ↦ rfl)
    (Lp.coeFn_zero ℝ 2 _).symm

theorem gardingRep_add (hN : 5 ≤ N)
    [MeasurableSpace SL(N, ℝ)] [BorelSpace SL(N, ℝ)]
    [MeasurableSpace SL(N, ℂ)] [BorelSpace SL(N, ℂ)]
    (μR : Measure SL(N, ℝ)) [μR.IsHaarMeasure] (μC : Measure SL(N, ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    (hfin : (archProdHaar (F₀ := F₀) (N := N) μR μC) C.fundDom < ⊤)
    {u v : Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)}
    (hu : u ∈ gardingProdSub μR μC (fundKoopman hN (archProdHaar μR μC) C))
    (hv : v ∈ gardingProdSub μR μC (fundKoopman hN (archProdHaar μR μC) C)) :
    gardingRep hN μR μC C hfin (u + v) =
      gardingRep hN μR μC C hfin u + gardingRep hN μR μC C hfin v := by
  obtain ⟨huc, huinv, huae⟩ := gardingRep_spec hN μR μC C hfin hu
  obtain ⟨hvc, hvinv, hvae⟩ := gardingRep_spec hN μR μC C hfin hv
  refine gardingRep_eq_of_spec hN μR μC C hfin (Submodule.add_mem _ hu hv) (huc.add hvc)
    (fun γ x ↦ by simp only [Pi.add_apply, huinv, hvinv]) ?_
  filter_upwards [huae, hvae, Lp.coeFn_add u v] with q h1 h2 h3
  rw [Pi.add_apply, h1, h2, ← Pi.add_apply, ← h3]

theorem gardingRep_smul (hN : 5 ≤ N)
    [MeasurableSpace SL(N, ℝ)] [BorelSpace SL(N, ℝ)]
    [MeasurableSpace SL(N, ℂ)] [BorelSpace SL(N, ℂ)]
    (μR : Measure SL(N, ℝ)) [μR.IsHaarMeasure] (μC : Measure SL(N, ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    (hfin : (archProdHaar (F₀ := F₀) (N := N) μR μC) C.fundDom < ⊤)
    (c : ℝ)
    {u : Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)}
    (hu : u ∈ gardingProdSub μR μC (fundKoopman hN (archProdHaar μR μC) C)) :
    gardingRep hN μR μC C hfin (c • u) = c • gardingRep hN μR μC C hfin u := by
  obtain ⟨huc, huinv, huae⟩ := gardingRep_spec hN μR μC C hfin hu
  refine gardingRep_eq_of_spec hN μR μC C hfin (Submodule.smul_mem _ c hu) (huc.const_smul c)
    (fun γ x ↦ by simp only [Pi.smul_apply, huinv]) ?_
  filter_upwards [huae, Lp.coeFn_smul c u] with q h1 h2
  rw [Pi.smul_apply, h1, ← Pi.smul_apply, ← h2]

theorem gardingRep_sum (hN : 5 ≤ N)
    [MeasurableSpace SL(N, ℝ)] [BorelSpace SL(N, ℝ)]
    [MeasurableSpace SL(N, ℂ)] [BorelSpace SL(N, ℂ)]
    (μR : Measure SL(N, ℝ)) [μR.IsHaarMeasure] (μC : Measure SL(N, ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    (hfin : (archProdHaar (F₀ := F₀) (N := N) μR μC) C.fundDom < ⊤)
    {ι : Type*} (s : Finset ι)
    (u : ι → Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom))
    (hu : ∀ i ∈ s, u i ∈ gardingProdSub μR μC (fundKoopman hN (archProdHaar μR μC) C)) :
    gardingRep hN μR μC C hfin (∑ i ∈ s, u i) = ∑ i ∈ s, gardingRep hN μR μC C hfin (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gardingRep_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, gardingRep_add hN μR μC C hfin
        (hu a (Finset.mem_insert_self a s)) (Submodule.sum_mem _ fun i hi ↦
          hu i (Finset.mem_insert_of_mem hi)), ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)]

/-- Right-translation equivariance of `gardingRep` (`\label{prop:br-grp-rep}`). -/
theorem gardingRep_koopman (hN : 5 ≤ N)
    [MeasurableSpace SL(N, ℝ)] [BorelSpace SL(N, ℝ)]
    [MeasurableSpace SL(N, ℂ)] [BorelSpace SL(N, ℂ)]
    (μR : Measure SL(N, ℝ)) [μR.IsHaarMeasure] (μC : Measure SL(N, ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    (hfin : (archProdHaar (F₀ := F₀) (N := N) μR μC) C.fundDom < ⊤)
    (h : ArchProd F₀ N)
    {u : Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)}
    (hu : u ∈ gardingProdSub μR μC (fundKoopman hN (archProdHaar μR μC) C))
    (hhu : fundKoopman hN (archProdHaar μR μC) C h u ∈
      gardingProdSub μR μC (fundKoopman hN (archProdHaar μR μC) C))
    (x : ArchProd F₀ N) :
    gardingRep hN μR μC C hfin (fundKoopman hN (archProdHaar μR μC) C h u) x =
      gardingRep hN μR μC C hfin u (x * h) := by
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
  have _ : μ.IsHaarMeasure := isHaarMeasure_archProdHaar μR μC
  obtain ⟨huc, huinv, huae⟩ := gardingRep_spec hN μR μC C hfin hu
  have hEq : gardingRep hN μR μC C hfin (fundKoopman hN μ C h u) =
      fun y ↦ gardingRep hN μR μC C hfin u (y * h) := by
    refine gardingRep_eq_of_spec hN μR μC C hfin hhu
      (huc.comp (continuous_id.mul continuous_const)) (fun γ y ↦ by rw [mul_assoc, huinv]) ?_
    refine ((Lp.coeFn_compMeasurePreserving u (pres_actDom hN μ C h)).trans ?_).symm
    filter_upwards [(pres_actDom hN μ C h).quasiMeasurePreserving.ae_eq_comp huae.symm] with q hq
    rw [hq]; simp only [Function.comp_apply]
    exact huinv (retElem C q h) (q * h)
  exact congrFun hEq x

end GardingRepresentatives
end PaperLib.Algebra.KTheory.BorelRegulator.GardingRep
end
