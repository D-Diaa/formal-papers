/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Garnir Integrability by Seminorm and the Space $L^1_{\mathrm{loc}}(T; F)$

This module develops Garnir's **integrability by seminorm** for maps `f : ℝ → F` from
`T : Set ℝ` into a locally convex space `F` equipped with `p : SeminormFamily 𝕜 F ι`,
together with the locally convex space `L¹_loc(T; F)`:

1. **Integrability by seminorm (`IsSeminormLocallyIntegrableOn`)**:
   `IntegrableOn (fun t ↦ (p i).toLocalQuotient (f t)) (Icc a b)` for every `i : ι` and
   `Icc a b ⊆ T` (`a ≤ b`), capturing both `p i`-measurability and `∫ t in Icc a b, p i (f t) < ∞`,
   with algebraic closure, compact-subset integrability, continuous/step criteria, and
   metrizable/separable/Fréchet characterizations.
2. **Locally convex space `LocallyIntegrableSeminormSpace p T` (`L¹_loc(T; F)`)**:
   Equivalence classes modulo `p i`-a.e. equality on every `Icc a b ⊆ T`, with `AddCommGroup`,
   `Module 𝕜`, `Module ℝ`, `l1Seminorm`, `WithSeminorms (l1SeminormFamily p T)`,
   `LocallyConvexSpace ℝ`, `T2Space`, `FirstCountableTopology` on intervals with countable `ι`,
   and a.e. function uniqueness when `p` is countable and separating.
3. **Functoriality, Dominated Convergence, and Parameter Dependence**:
   Continuous linear maps `u : F →L[𝕜] G` induce `mapCLM`; pointwise-limit measurability and
   Dominated Convergence hold in `LocallyIntegrableSeminormSpace`; and continuous parameter
   dependence `P → L¹_loc(T; F)` is characterized by local neighborhood `L¹`-bounds.
4. **Concrete witnesses and sharpness**:
   `C(ℝ, ℝ)` with compact-sup seminorms (`compactSupSeminorm`, `withSeminorms_compactSupSeminorm`),
   continuous and step witnesses in `L¹_loc(ℝ; C(ℝ, ℝ))`, and `t ↦ t⁻¹` succeeding on `Ioi 0`
   while failing local integrability on `Icc (-1) 1`.

## Main declarations

- `PaperLib.LocallyConvex.IsSeminormLocallyIntegrableOn`,
  `PaperLib.LocallyConvex.isSeminormLocallyIntegrableOn_def`,
  `PaperLib.LocallyConvex.isSeminormLocallyIntegrableOn_iff`,
  `PaperLib.LocallyConvex.isSeminormLocallyIntegrableOn_of_aestronglyMeasurable`,
  `PaperLib.LocallyConvex.isSeminormLocallyIntegrableOn_of_aemeasurable`,
  `PaperLib.LocallyConvex.isSeminormLocallyIntegrableOn_iff_aestronglyMeasurable_of_countable`,
  `PaperLib.LocallyConvex.isSeminormLocallyIntegrableOn_iff_aemeasurable_of_secondCountable`,
  `PaperLib.LocallyConvex.isSeminormLocallyIntegrableOn_iff_aemeasurable_of_frechet`
- `PaperLib.LocallyConvex.LocallyIntegrableSeminormSpace`,
  `PaperLib.LocallyConvex.LocallyIntegrableSeminormSpace.ofFun`,
  `PaperLib.LocallyConvex.l1Seminorm`, `PaperLib.LocallyConvex.l1Seminorm_ofFun_le_of_le_const`,
  `PaperLib.LocallyConvex.l1SeminormFamily`,
  `PaperLib.LocallyConvex.LocallyIntegrableSeminormSpace.withSeminorms`,
  `PaperLib.LocallyConvex.LocallyIntegrableSeminormSpace.instT2Space`,
  `PaperLib.LocallyConvex.LocallyIntegrableSeminormSpace.firstCountableTopology_of_ordConnected`
- `PaperLib.LocallyConvex.LocallyIntegrableSeminormSpace.mapCLM`,
  `PaperLib.LocallyConvex.LocallyIntegrableSeminormSpace.l1Seminorm_mapCLM_le`,
  `PaperLib.LocallyConvex.isSeminormLocallyIntegrableOn_of_tendsto_ae_dominated`,
  `PaperLib.LocallyConvex.LocallyIntegrableSeminormSpace.tendsto_of_dominated_convergence`,
  `PaperLib.LocallyConvex.LocallyIntegrableSeminormSpace.continuous_iff_forall_integral_lt`
- `PaperLib.LocallyConvex.compactSupSeminorm`,
  `PaperLib.LocallyConvex.withSeminorms_compactSupSeminorm`,
  `PaperLib.LocallyConvex.inv_isSeminormLocallyIntegrableOn_Ioi`,
  `PaperLib.LocallyConvex.not_isSeminormLocallyIntegrableOn_inv_Icc`

## References

- H. G. Garnir, M. De Wilde, and J. Schmets, *Analyse fonctionnelle: Théorie constructive des
  espaces linéaires à semi-normes*, Birkhäuser, Basel, 1972.
- T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*,
  Springer, Cham, 2016, DOI: 10.1007/978-3-319-48520-1.
- D. L. Cohn, *Measure Theory*, Springer, New York, 2013, DOI: 10.1007/978-1-4614-6956-8.
- J. B. Conway, *A Course in Functional Analysis*, Springer, New York, 1985,
  DOI: 10.1007/978-1-4757-3828-5.
- S. Miller, *Differential inequalities and Carathéodory functions*, Bull. Amer. Math. Soc.
  **81** (1975), no. 1, 79–81, DOI: 10.1090/s0002-9904-1975-13643-3.
- W. N. Everitt and D. Race, *On necessary and sufficient conditions for the existence of
  Carathéodory solutions of ordinary differential equations*, Quaestiones Math. **2** (1978),
  no. 4, 507–512, DOI: 10.1080/16073606.1978.9631549.
-/

public section

open Filter MeasureTheory Set Topology UniformSpace
open scoped ENNReal NNReal

namespace PaperLib.LocallyConvex

/-! ### Integrability by seminorm (`IsSeminormLocallyIntegrableOn`) -/

section SeminormLocallyIntegrable

section Definitions

variable {𝕜 F ι : Type*} [NormedField 𝕜] [AddCommGroup F] [Module 𝕜 F]

/-- A map `f : ℝ → F` is **locally integrable by seminorm** on `T : Set ℝ` w.r.t. `p` if
`t ↦ (p i).toLocalQuotient (f t)` is `IntegrableOn` `Icc a b` for every `i : ι` and every
compact interval `Icc a b ⊆ T` (`a ≤ b`). -/
@[expose]
def IsSeminormLocallyIntegrableOn (p : SeminormFamily 𝕜 F ι) (T : Set ℝ) (f : ℝ → F) : Prop :=
  ∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
    IntegrableOn (fun t ↦ (p i).toLocalQuotient (f t)) (Icc a b)

/-- Definitional unfolding of `IsSeminormLocallyIntegrableOn`. -/
theorem isSeminormLocallyIntegrableOn_def (p : SeminormFamily 𝕜 F ι) (T : Set ℝ) (f : ℝ → F) :
    IsSeminormLocallyIntegrableOn p T f =
      (∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
        IntegrableOn (fun t ↦ (p i).toLocalQuotient (f t)) (Icc a b)) := rfl

/-- Characterization of `IsSeminormLocallyIntegrableOn`. -/
@[grind =]
theorem isSeminormLocallyIntegrableOn_iff {p : SeminormFamily 𝕜 F ι} {T : Set ℝ} {f : ℝ → F} :
    IsSeminormLocallyIntegrableOn p T f ↔
      ∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
        IntegrableOn (fun t ↦ (p i).toLocalQuotient (f t)) (Icc a b) := Iff.rfl

/-- Unconditional characterization of `IsSeminormLocallyIntegrableOn` over all `a, b : ℝ` with
`Icc a b ⊆ T`. -/
theorem isSeminormLocallyIntegrableOn_iff_forall_Icc {p : SeminormFamily 𝕜 F ι} {T : Set ℝ}
    {f : ℝ → F} :
    IsSeminormLocallyIntegrableOn p T f ↔
      ∀ (i : ι) (a b : ℝ), Icc a b ⊆ T →
        IntegrableOn (fun t ↦ (p i).toLocalQuotient (f t)) (Icc a b) := by
  refine ⟨fun hf i a b hab ↦ ?_, fun hf i a b _ hab ↦ hf i a b hab⟩
  rcases le_or_gt a b with h | h
  · exact hf i a b h hab
  · simp [Icc_eq_empty h.not_ge]

namespace IsSeminormLocallyIntegrableOn

variable {p : SeminormFamily 𝕜 F ι} {T : Set ℝ} {f g : ℝ → F}

/-- Local integrability in `(p i).LocalQuotient` on any `Icc a b ⊆ T`. -/
theorem integrableOn (hf : IsSeminormLocallyIntegrableOn p T f) (i : ι) {a b : ℝ}
    (hab : Icc a b ⊆ T) : IntegrableOn (fun t ↦ (p i).toLocalQuotient (f t)) (Icc a b) :=
  isSeminormLocallyIntegrableOn_iff_forall_Icc.mp hf i a b hab

/-- Scalar integrability of `t ↦ p i (f t)` on any `Icc a b ⊆ T`. -/
theorem integrableOn_seminorm (hf : IsSeminormLocallyIntegrableOn p T f) (i : ι) {a b : ℝ}
    (hab : Icc a b ⊆ T) : IntegrableOn (fun t ↦ p i (f t)) (Icc a b) := by
  have h := (hf.integrableOn i hab).norm
  simp only [Seminorm.norm_toLocalQuotient] at h; exact h

/-- Almost everywhere strong measurability of `t ↦ (p i).toLocalQuotient (f t)` on `Icc a b`. -/
theorem aestronglyMeasurable_toLocalQuotient (hf : IsSeminormLocallyIntegrableOn p T f)
    (i : ι) {a b : ℝ} (hab : Icc a b ⊆ T) :
    AEStronglyMeasurable (fun t ↦ (p i).toLocalQuotient (f t)) (volume.restrict (Icc a b)) :=
  (hf.integrableOn i hab).aestronglyMeasurable

/-- On an order-connected set `T`, `t ↦ (p i).toLocalQuotient (f t)` is integrable on every
compact subset `K ⊆ T`. -/
theorem integrableOn_isCompact (hf : IsSeminormLocallyIntegrableOn p T f)
    (hT : T.OrdConnected) (i : ι) {K : Set ℝ} (hK : IsCompact K) (hKT : K ⊆ T) :
    IntegrableOn (fun t ↦ (p i).toLocalQuotient (f t)) K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact integrableOn_empty
  · exact (hf.integrableOn i (hT.out (hKT (hK.isClosed.csInf_mem hKne hK.bddBelow))
      (hKT (hK.isClosed.csSup_mem hKne hK.bddAbove)))).mono_set
      fun _ ht ↦ ⟨csInf_le hK.bddBelow ht, le_csSup hK.bddAbove ht⟩

/-- On an order-connected set `T`, `t ↦ p i (f t)` is integrable on every compact `K ⊆ T`. -/
theorem integrableOn_isCompact_seminorm (hf : IsSeminormLocallyIntegrableOn p T f)
    (hT : T.OrdConnected) (i : ι) {K : Set ℝ} (hK : IsCompact K) (hKT : K ⊆ T) :
    IntegrableOn (fun t ↦ p i (f t)) K := by
  have h := (hf.integrableOn_isCompact hT i hK hKT).norm
  simp only [Seminorm.norm_toLocalQuotient] at h; exact h

/-- Restriction of `IsSeminormLocallyIntegrableOn` to a subset `S ⊆ T`. -/
theorem mono_set (hf : IsSeminormLocallyIntegrableOn p T f) {S : Set ℝ} (hST : S ⊆ T) :
    IsSeminormLocallyIntegrableOn p S f := fun i a b h hab ↦ hf i a b h (hab.trans hST)

/-- Congruence under a.e. equality in every `(p i).LocalQuotient` on `Icc a b ⊆ T`. -/
theorem congr_ae (hf : IsSeminormLocallyIntegrableOn p T f)
    (hfg : ∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
      (p i).toLocalQuotient ∘ f =ᵐ[volume.restrict (Icc a b)] (p i).toLocalQuotient ∘ g) :
    IsSeminormLocallyIntegrableOn p T g :=
  fun i a b h hab ↦ (hf i a b h hab).congr_fun_ae (hfg i a b h hab)

/-- Congruence under a.e. equality of functions on `T`. -/
theorem congr_ae_fun (hf : IsSeminormLocallyIntegrableOn p T f)
    (hfg : f =ᵐ[volume.restrict T] g) : IsSeminormLocallyIntegrableOn p T g :=
  hf.congr_ae fun i _ _ _ hab ↦
    EventuallyEq.fun_comp (ae_mono (Measure.restrict_mono hab le_rfl) hfg) (p i).toLocalQuotient

/-- Sum of two functions that are locally integrable by seminorm. -/
theorem add (hf : IsSeminormLocallyIntegrableOn p T f)
    (hg : IsSeminormLocallyIntegrableOn p T g) : IsSeminormLocallyIntegrableOn p T (f + g) :=
  fun i a b h hab ↦ by
    have hadd : IntegrableOn (fun t ↦ (p i).toLocalQuotient (f t) + (p i).toLocalQuotient (g t))
        (Icc a b) := (hf i a b h hab).add (hg i a b h hab)
    simpa only [Pi.add_apply, map_add] using hadd

/-- Negation of a function that is locally integrable by seminorm. -/
theorem neg (hf : IsSeminormLocallyIntegrableOn p T f) :
    IsSeminormLocallyIntegrableOn p T (-f) := fun i a b h hab ↦ by
  have hneg : IntegrableOn (fun t ↦ -(p i).toLocalQuotient (f t)) (Icc a b) :=
    (hf i a b h hab).neg
  simpa only [Pi.neg_apply, map_neg] using hneg

/-- Difference of two functions that are locally integrable by seminorm. -/
theorem sub (hf : IsSeminormLocallyIntegrableOn p T f)
    (hg : IsSeminormLocallyIntegrableOn p T g) : IsSeminormLocallyIntegrableOn p T (f - g) :=
  fun i a b h hab ↦ by
    have hsub : IntegrableOn (fun t ↦ (p i).toLocalQuotient (f t) - (p i).toLocalQuotient (g t))
        (Icc a b) := (hf i a b h hab).sub (hg i a b h hab)
    simpa only [Pi.sub_apply, map_sub] using hsub

/-- Scalar multiple of a function that is locally integrable by seminorm. -/
theorem smul (hf : IsSeminormLocallyIntegrableOn p T f) (c : 𝕜) :
    IsSeminormLocallyIntegrableOn p T (c • f) := fun i a b h hab ↦ by
  have hsmul : IntegrableOn (fun t ↦ c • (p i).toLocalQuotient (f t)) (Icc a b) :=
    (hf i a b h hab).smul c
  simpa only [Pi.smul_apply, map_smul] using hsmul

end IsSeminormLocallyIntegrableOn

/-- The zero function is locally integrable by seminorm on any set `T`. -/
theorem isSeminormLocallyIntegrableOn_zero (p : SeminormFamily 𝕜 F ι) (T : Set ℝ) :
    IsSeminormLocallyIntegrableOn p T 0 := fun _ _ _ _ _ ↦ by
  simp only [Pi.zero_apply, map_zero, integrableOn_zero]

/-- An indicator of a constant vector on a measurable set is locally integrable by seminorm. -/
theorem isSeminormLocallyIntegrableOn_indicator_const (p : SeminormFamily 𝕜 F ι) (T : Set ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) (v : F) :
    IsSeminormLocallyIntegrableOn p T (s.indicator fun _ ↦ v) := by
  intro i a b _ _
  have heq : (fun t ↦ (p i).toLocalQuotient (s.indicator (fun _ ↦ v) t)) =
      s.indicator (fun _ ↦ (p i).toLocalQuotient v) := by
    ext t; by_cases ht : t ∈ s <;> simp [ht]
  rw [heq]
  exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator hs

end Definitions

section TopologicalCriteria

variable {𝕜 F ι : Type*} [NormedField 𝕜] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Every function continuous on `T` into a `WithSeminorms p` space is locally integrable by
seminorm on `T`. -/
theorem isSeminormLocallyIntegrableOn_of_continuousOn {p : SeminormFamily 𝕜 F ι}
    (hp : WithSeminorms p) {T : Set ℝ} {f : ℝ → F} (hf : ContinuousOn f T) :
    IsSeminormLocallyIntegrableOn p T f := by
  have := hp.isTopologicalAddGroup
  intro i a b _ hab
  exact ((Seminorm.continuous_toLocalQuotient (hp.continuous_seminorm i)).comp_continuousOn
    (hf.mono hab)).integrableOn_Icc

/-- Every continuous function into a `WithSeminorms p` space is locally integrable by seminorm on
any set `T`. -/
theorem isSeminormLocallyIntegrableOn_of_continuous {p : SeminormFamily 𝕜 F ι}
    (hp : WithSeminorms p) (T : Set ℝ) {f : ℝ → F} (hf : Continuous f) :
    IsSeminormLocallyIntegrableOn p T f :=
  isSeminormLocallyIntegrableOn_of_continuousOn hp hf.continuousOn

/-- An `AEStronglyMeasurable` map into a `WithSeminorms p` space whose seminorms `t ↦ p i (f t)`
are integrable on every `Icc a b ⊆ T` is locally integrable by seminorm. -/
theorem isSeminormLocallyIntegrableOn_of_aestronglyMeasurable {p : SeminormFamily 𝕜 F ι}
    (hp : WithSeminorms p) {T : Set ℝ} {f : ℝ → F}
    (hmeas : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T →
      AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hint : ∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
      IntegrableOn (fun t ↦ p i (f t)) (Icc a b)) :
    IsSeminormLocallyIntegrableOn p T f := by
  have := hp.isTopologicalAddGroup
  intro i a b h hab
  have hq_meas : AEStronglyMeasurable (fun t ↦ (p i).toLocalQuotient (f t))
      (volume.restrict (Icc a b)) :=
    (Seminorm.continuous_toLocalQuotient (hp.continuous_seminorm i)).comp_aestronglyMeasurable
      (hmeas a b h hab)
  refine (hint i a b h hab).mono' hq_meas (Eventually.of_forall fun t ↦ ?_)
  rw [Seminorm.norm_toLocalQuotient]

/-- In a second-countable pseudometrizable locally convex space with `WithSeminorms p`, any
Borel `AEMeasurable` map with locally integrable seminorms `p i ∘ f` is locally integrable by
seminorm. -/
theorem isSeminormLocallyIntegrableOn_of_aemeasurable [MeasurableSpace F] [OpensMeasurableSpace F]
    [TopologicalSpace.PseudoMetrizableSpace F] [SecondCountableTopology F]
    {p : SeminormFamily 𝕜 F ι} (hp : WithSeminorms p) {T : Set ℝ} {f : ℝ → F}
    (hmeas : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → AEMeasurable f (volume.restrict (Icc a b)))
    (hint : ∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
      IntegrableOn (fun t ↦ p i (f t)) (Icc a b)) :
    IsSeminormLocallyIntegrableOn p T f :=
  isSeminormLocallyIntegrableOn_of_aestronglyMeasurable hp
    (fun a b h hab ↦ (hmeas a b h hab).aestronglyMeasurable) hint

private lemma isEmbedding_pi_toLocalQuotient [T1Space F] {p : SeminormFamily 𝕜 F ι}
    (hp : WithSeminorms p) :
    IsEmbedding (fun (x : F) (i : ι) ↦ (p i).toLocalQuotient x) := by
  have := hp.isTopologicalAddGroup
  let Φ : F → Π i : ι, (p i).LocalQuotient := fun x i ↦ (p i).toLocalQuotient x
  have hinj : Function.Injective Φ := fun x y hxy ↦ by
    by_contra hne
    obtain ⟨i, hi⟩ := hp.separating_of_T1 (x - y) (sub_ne_zero.mpr hne)
    exact hi ((p i).toLocalQuotient_eq_zero_iff.mp
      (by rw [map_sub, sub_eq_zero]; exact congr_fun hxy i))
  have hind : IsInducing Φ := by
    refine (isInducing_iff Φ).mpr ?_
    rw [hp.topologicalSpace_eq_iInf, Pi.topologicalSpace, induced_iInf]
    refine iInf_congr fun i ↦ ?_
    have hcomp : (fun f : Π i : ι, (p i).LocalQuotient ↦ f i) ∘ Φ = (p i).toLocalQuotient := rfl
    rw [induced_compose, hcomp]
    let _ : SeminormedAddCommGroup F := (p i).toSeminormedAddCommGroup
    refine IsTopologicalAddGroup.ext inferInstance
      (isTopologicalAddGroup_induced ((p i).toLocalQuotient.toAddMonoidHom)) ?_
    rw [nhds_induced, map_zero]
    change @nhds F (p i).toSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace 0 =
      comap (p i).toLocalQuotient (𝓝 0)
    rw [← @comap_norm_nhds_zero _ (p i).toSeminormedAddCommGroup.toSeminormedAddGroup,
      ← comap_norm_nhds_zero (E := (p i).LocalQuotient), Filter.comap_comap]
    have hnorm_eq : @norm F (p i).toSeminormedAddCommGroup.toSeminormedAddGroup.toNorm =
        norm ∘ (p i).toLocalQuotient := funext fun x ↦ ((p i).norm_toLocalQuotient x).symm
    rw [hnorm_eq]
  exact ⟨hind, hinj⟩

/-- For a countable family `p` generating a `T1Space` topology (`WithSeminorms p`), any map
that is locally integrable by seminorm is `AEStronglyMeasurable` into `F` on every `Icc a b ⊆ T`. -/
theorem IsSeminormLocallyIntegrableOn.aestronglyMeasurable_of_countable [Countable ι] [T1Space F]
    {p : SeminormFamily 𝕜 F ι} (hp : WithSeminorms p) {T : Set ℝ} {f : ℝ → F}
    (hf : IsSeminormLocallyIntegrableOn p T f) {a b : ℝ} (hab : Icc a b ⊆ T) :
    AEStronglyMeasurable f (volume.restrict (Icc a b)) := by
  classical
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let Φ : F → Π i : ι, (p i).LocalQuotient := fun x i ↦ (p i).toLocalQuotient x
  have hΦ : IsEmbedding Φ := isEmbedding_pi_toLocalQuotient hp
  have _ : TopologicalSpace.PseudoMetrizableSpace F := hΦ.toIsInducing.pseudoMetrizableSpace
  rw [← hΦ.aestronglyMeasurable_comp_iff]
  have hsep : ∀ i : ι, ∃ S : Set (p i).LocalQuotient,
      TopologicalSpace.IsSeparable S ∧ (0 : (p i).LocalQuotient) ∈ S ∧
        ∀ᵐ t ∂μ, (p i).toLocalQuotient (f t) ∈ S := fun i ↦ by
    obtain ⟨S₀, hS₀_sep, hS₀_ae⟩ :=
      (hf.aestronglyMeasurable_toLocalQuotient i hab).isSeparable_ae_range
    exact ⟨S₀ ∪ {0}, hS₀_sep.union (Set.countable_singleton _).isSeparable,
      Or.inr rfl, hS₀_ae.mono fun _ ht ↦ Or.inl ht⟩
  choose S hS_sep hS_zero hS_ae using hsep
  have hS_sc : ∀ i : ι, SecondCountableTopology (S i) := fun i ↦ (hS_sep i).secondCountableTopology
  let _ : ∀ i : ι, MeasurableSpace ((p i).LocalQuotient) := fun _ ↦ borel _
  have _ : ∀ i : ι, BorelSpace ((p i).LocalQuotient) := fun _ ↦ ⟨rfl⟩
  let P := Π i : ι, S i
  let g : ℝ → P := fun t i ↦
    if h : (p i).toLocalQuotient (f t) ∈ S i then ⟨_, h⟩ else ⟨0, hS_zero i⟩
  have hg_ae : ∀ i : ι, (fun t ↦ (g t i : (p i).LocalQuotient)) =ᵐ[μ]
      fun t ↦ (p i).toLocalQuotient (f t) :=
    fun i ↦ (hS_ae i).mono fun t ht ↦ by simp [g, ht]
  have hg_meas : AEMeasurable g μ := aemeasurable_pi_iff.mpr fun i ↦ AEMeasurable.subtype_mk
    (((hf.aestronglyMeasurable_toLocalQuotient i hab).aemeasurable).congr (hg_ae i).symm)
  have hιP_cont : Continuous (fun v : P ↦ fun i ↦ (v i).1) :=
    continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)
  refine (hιP_cont.comp_aestronglyMeasurable hg_meas.aestronglyMeasurable).congr ?_
  filter_upwards [ae_all_iff.mpr hg_ae] with t ht
  exact funext ht

/-- Garnir equivalence for countable generating families on a `T1Space` locally convex space. -/
theorem isSeminormLocallyIntegrableOn_iff_aestronglyMeasurable_of_countable [Countable ι]
    [T1Space F] {p : SeminormFamily 𝕜 F ι} (hp : WithSeminorms p) {T : Set ℝ} {f : ℝ → F} :
    IsSeminormLocallyIntegrableOn p T f ↔
      (∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → AEStronglyMeasurable f (volume.restrict (Icc a b))) ∧
      (∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T → IntegrableOn (fun t ↦ p i (f t)) (Icc a b)) :=
  ⟨fun hf ↦ ⟨fun _ _ _ hab ↦ hf.aestronglyMeasurable_of_countable hp hab,
      fun i _ _ _ hab ↦ hf.integrableOn_seminorm i hab⟩,
    fun ⟨hm, hi⟩ ↦ isSeminormLocallyIntegrableOn_of_aestronglyMeasurable hp hm hi⟩

/-- In a first-countable `T1Space` with `WithSeminorms p`, any `IsSeminormLocallyIntegrableOn`
map is `AEStronglyMeasurable` on every `Icc a b ⊆ T`. -/
theorem IsSeminormLocallyIntegrableOn.aestronglyMeasurable_of_firstCountable
    [FirstCountableTopology F] [T1Space F] {p : SeminormFamily 𝕜 F ι} (hp : WithSeminorms p)
    {T : Set ℝ} {f : ℝ → F} (hf : IsSeminormLocallyIntegrableOn p T f) {a b : ℝ}
    (hab : Icc a b ⊆ T) : AEStronglyMeasurable f (volume.restrict (Icc a b)) := by
  have := hp.isTopologicalAddGroup
  obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 (0 : F))
  have hchoose : ∀ n : ℕ, ∃ (s : Finset ι) (r : ℝ), 0 < r ∧ (s.sup p).ball 0 r ⊆ U n := fun n ↦ by
    obtain ⟨⟨s, r⟩, hr, hsub⟩ := hp.hasBasis_zero_ball.mem_iff.mp (hU.mem n)
    exact ⟨s, r, hr, hsub⟩
  choose s r hr hsr using hchoose
  let J : Set ι := ⋃ n : ℕ, (s n : Set ι)
  have _ : Countable J := (Set.countable_iUnion fun n ↦ (s n).countable_toSet).to_subtype
  let pJ : SeminormFamily 𝕜 F J := fun j ↦ p j.1
  have hpJ : WithSeminorms pJ := by
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
    refine le_antisymm (le_iInf fun j ↦ ?_) fun V hV ↦ ?_
    · rw [← Filter.tendsto_iff_comap]; exact (hp.continuous_seminorm j.1).tendsto' 0 0 (map_zero _)
    · obtain ⟨n, hn⟩ := hU.mem_iff.mp hV
      let s' : Finset J := (s n).attach.map
        ⟨fun i ↦ ⟨i.1, Set.mem_iUnion.mpr ⟨n, i.2⟩⟩,
          fun _ _ h ↦ by simpa only [Subtype.ext_iff, Subtype.mk.injEq] using h⟩
      have hsup : s'.sup pJ = (s n).sup p := by
        refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) (Finset.sup_le fun i hi ↦ ?_)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj; exact Finset.le_sup i.2
        · change pJ ⟨i, Set.mem_iUnion.mpr ⟨n, hi⟩⟩ ≤ s'.sup pJ
          exact Finset.le_sup (Finset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
      have hmem : (s'.sup pJ).ball 0 (r n) ∈ ⨅ j : J, (𝓝 0).comap (pJ j) := by
        rw [← pJ.filter_eq_iInf]
        exact pJ.moduleFilterBasis.toFilterBasis.mem_filter_of_mem (pJ.basisSets_mem s' (hr n))
      refine Filter.mem_of_superset hmem ?_; rw [hsup]; exact (hsr n).trans hn
  exact (show IsSeminormLocallyIntegrableOn pJ T f from
    fun j a' b' h hab' ↦ hf j.1 a' b' h hab').aestronglyMeasurable_of_countable hpJ hab

/-- In a second-countable, first-countable `T1Space` with `WithSeminorms p`, Garnir integrability
by seminorm is equivalent to Borel `AEMeasurable`ness plus local integrability of `p i ∘ f`. -/
theorem isSeminormLocallyIntegrableOn_iff_aemeasurable_of_secondCountable
    [MeasurableSpace F] [BorelSpace F] [FirstCountableTopology F] [SecondCountableTopology F]
    [T1Space F] {p : SeminormFamily 𝕜 F ι} (hp : WithSeminorms p) {T : Set ℝ} {f : ℝ → F} :
    IsSeminormLocallyIntegrableOn p T f ↔
      (∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → AEMeasurable f (volume.restrict (Icc a b))) ∧
      (∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T → IntegrableOn (fun t ↦ p i (f t)) (Icc a b)) := by
  have _ : TopologicalSpace.PseudoMetrizableSpace F := by
    have := hp.isTopologicalAddGroup
    let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
    have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
    have : (𝓝 (0 : F)).IsCountablyGenerated := FirstCountableTopology.nhds_generated_countable 0
    have : (uniformity F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
    infer_instance
  refine ⟨fun hf ↦ ⟨fun _ _ _ hab ↦ (hf.aestronglyMeasurable_of_firstCountable hp hab).aemeasurable,
      fun i _ _ _ hab ↦ hf.integrableOn_seminorm i hab⟩,
    fun ⟨hm, hi⟩ ↦ isSeminormLocallyIntegrableOn_of_aemeasurable hp hm hi⟩

end TopologicalCriteria

section FrechetCriteria

/-- Separable Fréchet specialization: in a second-countable Fréchet space `[IsFrechetSpace 𝕜 F]`
with `WithSeminorms p`, Garnir integrability by seminorm is equivalent to Borel `AEMeasurable`ness
together with local integrability of `p i ∘ f` for every `i`. -/
theorem isSeminormLocallyIntegrableOn_iff_aemeasurable_of_frechet
    {𝕜 F ι : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup F] [Module 𝕜 F]
    [UniformSpace F] [hF : IsFrechetSpace 𝕜 F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {p : SeminormFamily 𝕜 F ι} (hp : WithSeminorms p)
    {T : Set ℝ} {f : ℝ → F} :
    IsSeminormLocallyIntegrableOn p T f ↔
      (∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → AEMeasurable f (volume.restrict (Icc a b))) ∧
      (∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T → IntegrableOn (fun t ↦ p i (f t)) (Icc a b)) := by
  have := hF.firstCountableTopology; have := hF.t2Space
  exact isSeminormLocallyIntegrableOn_iff_aemeasurable_of_secondCountable hp

end FrechetCriteria

end SeminormLocallyIntegrable

/-! ### The locally convex space `LocallyIntegrableSeminormSpace p T` -/

section LocallyIntegrableSpace

section AlgebraicStructure

variable {𝕜 F ι : Type*} [NormedField 𝕜] [AddCommGroup F] [Module 𝕜 F]

/-- Equivalence relation identifying two `p`-locally integrable functions on `T` when they agree
almost everywhere in `(p i).LocalQuotient` on every compact subinterval `Icc a b ⊆ T`. -/
@[expose]
def seminormAEEqSetoid (p : SeminormFamily 𝕜 F ι) (T : Set ℝ) :
    Setoid { f : ℝ → F // IsSeminormLocallyIntegrableOn p T f } where
  r f g := ∀ (i : ι) (a b : ℝ), Icc a b ⊆ T →
    (p i).toLocalQuotient ∘ f.1 =ᵐ[volume.restrict (Icc a b)] (p i).toLocalQuotient ∘ g.1
  iseqv :=
    { refl := fun _ _ _ _ _ ↦ EventuallyEq.rfl
      symm := fun h i a b hab ↦ (h i a b hab).symm
      trans := fun h₁ h₂ i a b hab ↦ (h₁ i a b hab).trans (h₂ i a b hab) }

/-- The locally convex space `L¹_loc(T; F)` of equivalence classes of functions `ℝ → F` that are
locally integrable by seminorm on `T` with respect to `p`. -/
structure LocallyIntegrableSeminormSpace (p : SeminormFamily 𝕜 F ι) (T : Set ℝ) where
  /-- The underlying equivalence class in `Quotient (seminormAEEqSetoid p T)`. -/
  toQuotient : Quotient (seminormAEEqSetoid p T)

namespace LocallyIntegrableSeminormSpace

section BasicAPI

variable (p : SeminormFamily 𝕜 F ι) (T : Set ℝ)

/-- Canonical quotient projection into `LocallyIntegrableSeminormSpace p T`. -/
@[expose]
def ofFun (f : ℝ → F) (hf : IsSeminormLocallyIntegrableOn p T f) :
    LocallyIntegrableSeminormSpace p T := ⟨Quotient.mk _ ⟨f, hf⟩⟩

variable {p T}

/-- Definitional unfolding of `LocallyIntegrableSeminormSpace.ofFun`. -/
theorem ofFun_def (f : ℝ → F) (hf : IsSeminormLocallyIntegrableOn p T f) :
    ofFun p T f hf = ⟨Quotient.mk _ ⟨f, hf⟩⟩ := rfl

/-- Induction principle on `LocallyIntegrableSeminormSpace p T` via representatives `ofFun`. -/
@[elab_as_elim]
theorem inductionOn {motive : LocallyIntegrableSeminormSpace p T → Prop}
    (x : LocallyIntegrableSeminormSpace p T)
    (ih : ∀ (f : ℝ → F) (hf : IsSeminormLocallyIntegrableOn p T f), motive (ofFun p T f hf)) :
    motive x := by
  rcases x with ⟨q⟩; induction q using Quotient.inductionOn with | h f => exact ih f.1 f.2

/-- Binary induction principle on `LocallyIntegrableSeminormSpace p T`. -/
@[elab_as_elim]
theorem inductionOn₂ {motive : LocallyIntegrableSeminormSpace p T →
    LocallyIntegrableSeminormSpace p T → Prop}
    (x y : LocallyIntegrableSeminormSpace p T)
    (ih : ∀ (f : ℝ → F) (hf : IsSeminormLocallyIntegrableOn p T f)
      (g : ℝ → F) (hg : IsSeminormLocallyIntegrableOn p T g),
      motive (ofFun p T f hf) (ofFun p T g hg)) : motive x y := by
  induction x using inductionOn with | ih f hf =>
  induction y using inductionOn with | ih g hg => exact ih f hf g hg

/-- Characterization of equality of representatives in `LocallyIntegrableSeminormSpace p T`. -/
@[grind =]
theorem ofFun_eq_ofFun_iff {f g : ℝ → F} {hf : IsSeminormLocallyIntegrableOn p T f}
    {hg : IsSeminormLocallyIntegrableOn p T g} :
    ofFun p T f hf = ofFun p T g hg ↔
      ∀ (i : ι) (a b : ℝ), Icc a b ⊆ T →
        (p i).toLocalQuotient ∘ f =ᵐ[volume.restrict (Icc a b)] (p i).toLocalQuotient ∘ g :=
  ⟨fun h ↦ Quotient.exact (congrArg toQuotient h), fun h ↦ congrArg mk (Quotient.sound h)⟩

/-- Seminorm characterization of equality in `LocallyIntegrableSeminormSpace p T`. -/
theorem ofFun_eq_ofFun_iff_seminorm {f g : ℝ → F} {hf : IsSeminormLocallyIntegrableOn p T f}
    {hg : IsSeminormLocallyIntegrableOn p T g} :
    ofFun p T f hf = ofFun p T g hg ↔
      ∀ (i : ι) (a b : ℝ), Icc a b ⊆ T →
        ∀ᵐ t ∂(volume.restrict (Icc a b)), p i (f t - g t) = 0 := by
  rw [ofFun_eq_ofFun_iff]
  refine forall₃_congr fun i a b ↦ imp_congr_right fun _ ↦
    ⟨fun h ↦ h.mono fun t ht ↦
        (p i).toLocalQuotient_eq_zero_iff.mp (by rw [map_sub, sub_eq_zero]; exact ht),
      fun h ↦ h.mono fun t ht ↦ by
        simpa only [Function.comp_apply, map_sub, sub_eq_zero] using
          (p i).toLocalQuotient_eq_zero_iff.mpr ht⟩

/-- Functions agreeing a.e. on every `Icc a b ⊆ T` define the same class. -/
theorem ofFun_eq_of_ae_eq_on_Icc {f g : ℝ → F} {hf : IsSeminormLocallyIntegrableOn p T f}
    {hg : IsSeminormLocallyIntegrableOn p T g}
    (hfg : ∀ a b : ℝ, Icc a b ⊆ T → f =ᵐ[volume.restrict (Icc a b)] g) :
    ofFun p T f hf = ofFun p T g hg :=
  ofFun_eq_ofFun_iff.mpr fun i a b hab ↦ (hfg a b hab).fun_comp (p i).toLocalQuotient

/-- Functions agreeing a.e. on `T` define the same class. -/
theorem ofFun_eq_of_ae_eq {f g : ℝ → F} {hf : IsSeminormLocallyIntegrableOn p T f}
    {hg : IsSeminormLocallyIntegrableOn p T g} (hfg : f =ᵐ[volume.restrict T] g) :
    ofFun p T f hf = ofFun p T g hg :=
  ofFun_eq_of_ae_eq_on_Icc fun _ _ hab ↦ ae_mono (Measure.restrict_mono hab le_rfl) hfg

/-- Zero element of `LocallyIntegrableSeminormSpace p T`. -/
instance instZero : Zero (LocallyIntegrableSeminormSpace p T) :=
  ⟨ofFun p T 0 (isSeminormLocallyIntegrableOn_zero p T)⟩

/-- Addition on `LocallyIntegrableSeminormSpace p T`. -/
instance instAdd : Add (LocallyIntegrableSeminormSpace p T) where
  add x y := ⟨Quotient.map₂ (fun f g ↦ ⟨f.1 + g.1, f.2.add g.2⟩)
    (fun _ _ h₁ _ _ h₂ i a b hab ↦ by
      filter_upwards [h₁ i a b hab, h₂ i a b hab] with t ht₁ ht₂
      simp only [Function.comp_apply, Pi.add_apply, map_add] at ht₁ ht₂ ⊢; rw [ht₁, ht₂])
    x.toQuotient y.toQuotient⟩

/-- Negation on `LocallyIntegrableSeminormSpace p T`. -/
instance instNeg : Neg (LocallyIntegrableSeminormSpace p T) where
  neg x := ⟨Quotient.map' (fun f ↦ ⟨-f.1, f.2.neg⟩)
    (fun _ _ h i a b hab ↦ by
      filter_upwards [h i a b hab] with t ht
      simp only [Function.comp_apply, Pi.neg_apply, map_neg] at ht ⊢; rw [ht])
    x.toQuotient⟩

/-- Subtraction on `LocallyIntegrableSeminormSpace p T`. -/
instance instSub : Sub (LocallyIntegrableSeminormSpace p T) where
  sub x y := ⟨Quotient.map₂ (fun f g ↦ ⟨f.1 - g.1, f.2.sub g.2⟩)
    (fun _ _ h₁ _ _ h₂ i a b hab ↦ by
      filter_upwards [h₁ i a b hab, h₂ i a b hab] with t ht₁ ht₂
      simp only [Function.comp_apply, Pi.sub_apply, map_sub] at ht₁ ht₂ ⊢; rw [ht₁, ht₂])
    x.toQuotient y.toQuotient⟩

@[simp] theorem ofFun_zero : ofFun p T 0 (isSeminormLocallyIntegrableOn_zero p T) = 0 := rfl

@[simp] theorem ofFun_add {f g : ℝ → F} (hf : IsSeminormLocallyIntegrableOn p T f)
    (hg : IsSeminormLocallyIntegrableOn p T g) :
    ofFun p T f hf + ofFun p T g hg = ofFun p T (f + g) (hf.add hg) := rfl

@[simp] theorem ofFun_neg {f : ℝ → F} (hf : IsSeminormLocallyIntegrableOn p T f) :
    -ofFun p T f hf = ofFun p T (-f) hf.neg := rfl

@[simp] theorem ofFun_sub {f g : ℝ → F} (hf : IsSeminormLocallyIntegrableOn p T f)
    (hg : IsSeminormLocallyIntegrableOn p T g) :
    ofFun p T f hf - ofFun p T g hg = ofFun p T (f - g) (hf.sub hg) := rfl

/-- Additive commutative group structure on `LocallyIntegrableSeminormSpace p T`. -/
instance instAddCommGroup : AddCommGroup (LocallyIntegrableSeminormSpace p T) where
  add_assoc x y z := by
    induction x using inductionOn with | ih _ _ =>
    induction y using inductionOn with | ih _ _ =>
    induction z using inductionOn with | ih _ _ =>
    exact congrArg mk (Quotient.sound fun _ _ _ _ ↦ by simp only [add_assoc, EventuallyEq.rfl])
  zero_add x := by
    induction x using inductionOn with | ih _ _ =>
    exact congrArg mk (Quotient.sound fun _ _ _ _ ↦ by simp only [zero_add, EventuallyEq.rfl])
  add_zero x := by
    induction x using inductionOn with | ih _ _ =>
    exact congrArg mk (Quotient.sound fun _ _ _ _ ↦ by simp only [add_zero, EventuallyEq.rfl])
  sub_eq_add_neg x y := by
    induction x, y using inductionOn₂ with | ih _ _ _ _ =>
    exact congrArg mk (Quotient.sound fun _ _ _ _ ↦ by simp only [sub_eq_add_neg, EventuallyEq.rfl])
  neg_add_cancel x := by
    induction x using inductionOn with | ih _ _ =>
    exact congrArg mk (Quotient.sound fun _ _ _ _ ↦ by simp only [neg_add_cancel, EventuallyEq.rfl])
  add_comm x y := by
    induction x, y using inductionOn₂ with | ih _ _ _ _ =>
    exact congrArg mk (Quotient.sound fun _ _ _ _ ↦ by simp only [add_comm, EventuallyEq.rfl])
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Scalar multiplication by `𝕜` on `LocallyIntegrableSeminormSpace p T`. -/
instance instSMul : SMul 𝕜 (LocallyIntegrableSeminormSpace p T) where
  smul c x := ⟨Quotient.map' (fun f ↦ ⟨c • f.1, f.2.smul c⟩)
    (fun _ _ h i a b hab ↦ by
      filter_upwards [h i a b hab] with t ht
      simp only [Function.comp_apply, Pi.smul_apply, map_smul] at ht ⊢; rw [ht])
    x.toQuotient⟩

@[simp] theorem ofFun_smul (c : 𝕜) {f : ℝ → F} (hf : IsSeminormLocallyIntegrableOn p T f) :
    c • ofFun p T f hf = ofFun p T (c • f) (hf.smul c) := rfl

/-- `𝕜`-module structure on `LocallyIntegrableSeminormSpace p T`. -/
instance instModule : Module 𝕜 (LocallyIntegrableSeminormSpace p T) where
  one_smul x := by
    induction x using inductionOn with | ih _ _ =>
    exact congrArg mk (Quotient.sound fun _ _ _ _ ↦ by simp only [one_smul, EventuallyEq.rfl])
  mul_smul c₁ c₂ x := by
    induction x using inductionOn with | ih _ _ =>
    exact congrArg mk (Quotient.sound fun _ _ _ _ ↦ by simp only [mul_smul, EventuallyEq.rfl])
  smul_zero _ :=
    congrArg mk (Quotient.sound fun _ _ _ _ ↦ by simp only [smul_zero, EventuallyEq.rfl])
  smul_add _ x y := by
    induction x, y using inductionOn₂ with | ih _ _ _ _ =>
    exact congrArg mk (Quotient.sound fun _ _ _ _ ↦ by simp only [smul_add, EventuallyEq.rfl])
  add_smul _ _ x := by
    induction x using inductionOn with | ih _ _ =>
    exact congrArg mk (Quotient.sound fun _ _ _ _ ↦ by simp only [add_smul, EventuallyEq.rfl])
  zero_smul x := by
    induction x using inductionOn with | ih _ _ =>
    exact congrArg mk (Quotient.sound fun _ _ _ _ ↦ by simp only [zero_smul, EventuallyEq.rfl])

/-- Real module structure on `LocallyIntegrableSeminormSpace p T` when `𝕜` is a normed
`ℝ`-algebra. -/
instance instModuleReal [NormedAlgebra ℝ 𝕜] : Module ℝ (LocallyIntegrableSeminormSpace p T) :=
  Module.compHom (LocallyIntegrableSeminormSpace p T) (algebraMap ℝ 𝕜)

/-- Scalar tower `ℝ → 𝕜 → LocallyIntegrableSeminormSpace p T`. -/
@[expose]
instance instIsScalarTowerReal [NormedAlgebra ℝ 𝕜] :
    IsScalarTower ℝ 𝕜 (LocallyIntegrableSeminormSpace p T) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

end BasicAPI

end LocallyIntegrableSeminormSpace

end AlgebraicStructure

/-! ### `L¹_loc` seminorms and the `WithSeminorms` topology -/

section SeminormsAndTopology

variable {𝕜 F ι : Type*} [NormedField 𝕜] [AddCommGroup F] [Module 𝕜 F]

private lemma integrableOn_seminorm_sub_add_le {p : SeminormFamily 𝕜 F ι} {T : Set ℝ}
    {f g : ℝ → F} (hf : IsSeminormLocallyIntegrableOn p T f)
    (hg : IsSeminormLocallyIntegrableOn p T g) (i : ι) {a b : ℝ} (hab : Icc a b ⊆ T) :
    ∫ t in Icc a b, p i (f t + g t) ≤
      (∫ t in Icc a b, p i (f t)) + ∫ t in Icc a b, p i (g t) := by
  have hfi := hf.integrableOn_seminorm i hab
  have hgi := hg.integrableOn_seminorm i hab
  exact (integral_mono ((hf.add hg).integrableOn_seminorm i hab) (hfi.add hgi)
    fun t ↦ map_add_le_add (p i) (f t) (g t)).trans_eq (integral_add hfi hgi)

/-- The `L¹_loc` seminorm on `LocallyIntegrableSeminormSpace p T` sending `[f]` to
`∫ t in Icc a b, p i (f t)`. -/
@[expose]
noncomputable def l1Seminorm (p : SeminormFamily 𝕜 F ι) (T : Set ℝ)
    (i : ι) (a b : ℝ) (hab : Icc a b ⊆ T) :
    Seminorm 𝕜 (LocallyIntegrableSeminormSpace p T) where
  toFun x := Quotient.liftOn x.toQuotient (fun f ↦ ∫ t in Icc a b, p i (f.1 t))
    (fun f g hfg ↦ integral_congr_ae <| by
      filter_upwards [hfg i a b hab] with t ht
      change (p i).toLocalQuotient (f.1 t) = (p i).toLocalQuotient (g.1 t) at ht
      rw [← (p i).norm_toLocalQuotient (f.1 t), ← (p i).norm_toLocalQuotient (g.1 t), ht])
  map_zero' := by
    rw [← LocallyIntegrableSeminormSpace.ofFun_zero]
    simp [LocallyIntegrableSeminormSpace.ofFun_def]
  add_le' x y := by
    induction x, y using LocallyIntegrableSeminormSpace.inductionOn₂ with | ih f hf g hg =>
    rw [LocallyIntegrableSeminormSpace.ofFun_add]
    exact integrableOn_seminorm_sub_add_le hf hg i hab
  neg' x := by
    induction x using LocallyIntegrableSeminormSpace.inductionOn with | ih f _ =>
    rw [LocallyIntegrableSeminormSpace.ofFun_neg]
    change ∫ t in Icc a b, p i (-f t) = ∫ t in Icc a b, p i (f t)
    simp only [map_neg_eq_map]
  smul' c x := by
    induction x using LocallyIntegrableSeminormSpace.inductionOn with | ih f _ =>
    rw [LocallyIntegrableSeminormSpace.ofFun_smul]
    change ∫ t in Icc a b, p i (c • f t) = ‖c‖ * ∫ t in Icc a b, p i (f t)
    simp only [map_smul_eq_mul, integral_const_mul]

/-- Definitional formula for `l1Seminorm` via `Quotient.liftOn`. -/
theorem l1Seminorm_def (p : SeminormFamily 𝕜 F ι) (T : Set ℝ)
    (i : ι) (a b : ℝ) (hab : Icc a b ⊆ T) (x : LocallyIntegrableSeminormSpace p T) :
    l1Seminorm p T i a b hab x =
      Quotient.liftOn x.toQuotient (fun f ↦ ∫ t in Icc a b, p i (f.1 t))
        (fun f g hfg ↦ integral_congr_ae <| by
          filter_upwards [hfg i a b hab] with t ht
          change (p i).toLocalQuotient (f.1 t) = (p i).toLocalQuotient (g.1 t) at ht
          rw [← (p i).norm_toLocalQuotient (f.1 t), ← (p i).norm_toLocalQuotient (g.1 t), ht]) :=
  rfl

/-- Evaluation of `l1Seminorm` on a representative `ofFun p T f hf`. -/
@[simp, grind =]
theorem l1Seminorm_ofFun (p : SeminormFamily 𝕜 F ι) (T : Set ℝ)
    (i : ι) {a b : ℝ} (hab : Icc a b ⊆ T) {f : ℝ → F}
    (hf : IsSeminormLocallyIntegrableOn p T f) :
    l1Seminorm p T i a b hab (LocallyIntegrableSeminormSpace.ofFun p T f hf) =
      ∫ t in Icc a b, p i (f t) := rfl

/-- Monotonicity of `l1Seminorm` under inclusion of compact subintervals. -/
theorem l1Seminorm_mono_interval {p : SeminormFamily 𝕜 F ι} {T : Set ℝ} {i : ι}
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : Icc a₁ b₁ ⊆ T) (h₂ : Icc a₂ b₂ ⊆ T)
    (hsub : Icc a₁ b₁ ⊆ Icc a₂ b₂) :
    l1Seminorm p T i a₁ b₁ h₁ ≤ l1Seminorm p T i a₂ b₂ h₂ := fun x ↦ by
  induction x using LocallyIntegrableSeminormSpace.inductionOn with | ih f hf =>
  rw [l1Seminorm_ofFun, l1Seminorm_ofFun]
  exact setIntegral_mono_set (hf.integrableOn_seminorm i h₂)
    (Eventually.of_forall fun t ↦ apply_nonneg (p i) (f t)) hsub.eventuallySubset

/-- Domination of `l1Seminorm` from pointwise seminorm domination `p i ≤ C • p j`. -/
theorem l1Seminorm_le_of_seminorm_le {p : SeminormFamily 𝕜 F ι} {T : Set ℝ} {i j : ι}
    {C : ℝ≥0} (hij : p i ≤ C • p j) {a b : ℝ} (hab : Icc a b ⊆ T) :
    l1Seminorm p T i a b hab ≤ C • l1Seminorm p T j a b hab := fun x ↦ by
  induction x using LocallyIntegrableSeminormSpace.inductionOn with | ih f hf =>
  rw [l1Seminorm_ofFun, smul_apply, NNReal.smul_def, smul_eq_mul, l1Seminorm_ofFun]
  exact (integral_mono (hf.integrableOn_seminorm i hab)
    ((hf.integrableOn_seminorm j hab).const_mul (C : ℝ)) fun t ↦ hij (f t)).trans_eq
    (integral_const_mul _ _)

/-- Pointwise bound `∀ t ∈ Icc a b, p i (f t) ≤ M` (`a ≤ b`) yields
`l1Seminorm p T i a b hab (ofFun p T f hf) ≤ M * (b - a)`. -/
theorem l1Seminorm_ofFun_le_of_le_const {p : SeminormFamily 𝕜 F ι} {T : Set ℝ}
    (i : ι) {a b : ℝ} (hle : a ≤ b) (hab : Icc a b ⊆ T) {f : ℝ → F}
    (hf : IsSeminormLocallyIntegrableOn p T f) {M : ℝ}
    (hM : ∀ t ∈ Icc a b, p i (f t) ≤ M) :
    l1Seminorm p T i a b hab (LocallyIntegrableSeminormSpace.ofFun p T f hf) ≤ M * (b - a) := by
  rw [l1Seminorm_ofFun]
  exact (integral_mono_of_nonneg (Eventually.of_forall fun t ↦ apply_nonneg (p i) (f t))
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (ae_restrict_of_forall_mem measurableSet_Icc hM)).trans_eq (by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
        max_eq_left (sub_nonneg.mpr hle), mul_comm])

/-- The generating family of `L¹_loc` seminorms on `LocallyIntegrableSeminormSpace p T`. -/
@[expose]
noncomputable def l1SeminormFamily (p : SeminormFamily 𝕜 F ι) (T : Set ℝ) :
    SeminormFamily 𝕜 (LocallyIntegrableSeminormSpace p T)
      { idx : ι × ℝ × ℝ // Icc idx.2.1 idx.2.2 ⊆ T } :=
  fun idx ↦ l1Seminorm p T idx.1.1 idx.1.2.1 idx.1.2.2 idx.2

/-- Definitional evaluation of `l1SeminormFamily`. -/
@[simp, grind =]
theorem l1SeminormFamily_apply (p : SeminormFamily 𝕜 F ι) (T : Set ℝ)
    (idx : { idx : ι × ℝ × ℝ // Icc idx.2.1 idx.2.2 ⊆ T }) :
    l1SeminormFamily p T idx = l1Seminorm p T idx.1.1 idx.1.2.1 idx.1.2.2 idx.2 := rfl

namespace LocallyIntegrableSeminormSpace

variable (p : SeminormFamily 𝕜 F ι) (T : Set ℝ)

/-- Locally convex topology on `LocallyIntegrableSeminormSpace p T`. -/
noncomputable instance instTopologicalSpace :
    TopologicalSpace (LocallyIntegrableSeminormSpace p T) :=
  (l1SeminormFamily p T).moduleFilterBasis.topology

/-- `LocallyIntegrableSeminormSpace p T` carries `WithSeminorms (l1SeminormFamily p T)`. -/
theorem withSeminorms : WithSeminorms (l1SeminormFamily p T) := ⟨rfl⟩

/-- `LocallyIntegrableSeminormSpace p T` is a topological additive group. -/
@[expose]
noncomputable instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (LocallyIntegrableSeminormSpace p T) :=
  (withSeminorms p T).isTopologicalAddGroup

/-- Canonical translation-invariant uniformity on `LocallyIntegrableSeminormSpace p T`. -/
noncomputable instance instUniformSpace :
    UniformSpace (LocallyIntegrableSeminormSpace p T) :=
  IsTopologicalAddGroup.rightUniformSpace (LocallyIntegrableSeminormSpace p T)

/-- `LocallyIntegrableSeminormSpace p T` is a uniform additive group. -/
@[expose]
noncomputable instance instIsUniformAddGroup :
    IsUniformAddGroup (LocallyIntegrableSeminormSpace p T) :=
  isUniformAddGroup_of_addCommGroup

/-- Scalar multiplication on `LocallyIntegrableSeminormSpace p T` is jointly continuous. -/
@[expose]
noncomputable instance instContinuousSMul :
    ContinuousSMul 𝕜 (LocallyIntegrableSeminormSpace p T) :=
  (withSeminorms p T).continuousSMul

/-- `LocallyIntegrableSeminormSpace p T` is polynormable over `𝕜`. -/
@[expose]
noncomputable instance instPolynormableSpace :
    PolynormableSpace 𝕜 (LocallyIntegrableSeminormSpace p T) :=
  (withSeminorms p T).toPolynormableSpace

/-- `LocallyIntegrableSeminormSpace p T` is locally convex over `ℝ` when `𝕜` is a normed
`ℝ`-algebra. -/
@[expose]
noncomputable instance instLocallyConvexSpace [NormedAlgebra ℝ 𝕜] :
    LocallyConvexSpace ℝ (LocallyIntegrableSeminormSpace p T) :=
  (withSeminorms p T).toLocallyConvexSpace

variable {p T}

/-- Continuity of each `l1Seminorm p T i a b hab`. -/
@[fun_prop]
theorem continuous_l1Seminorm (i : ι) {a b : ℝ} (hab : Icc a b ⊆ T) :
    Continuous (l1Seminorm p T i a b hab) :=
  (withSeminorms p T).continuous_seminorm ⟨(i, a, b), hab⟩

/-- `l1SeminormFamily p T` separates points of `LocallyIntegrableSeminormSpace p T`. -/
theorem separating_l1SeminormFamily :
    ∀ x : LocallyIntegrableSeminormSpace p T, x ≠ 0 → ∃ idx, l1SeminormFamily p T idx x ≠ 0 := by
  intro x hx; by_contra! hzero; apply hx
  induction x using inductionOn with | ih f hf =>
  rw [← ofFun_zero, ofFun_eq_ofFun_iff_seminorm]
  intro i a b hab
  have hint0 : ∫ t in Icc a b, p i (f t) = 0 := by
    simpa only [l1SeminormFamily_apply, l1Seminorm_ofFun] using hzero ⟨(i, a, b), hab⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun t ↦ apply_nonneg (p i) (f t))
    (hf.integrableOn_seminorm i hab)).mp hint0] with t ht
  simpa only [Pi.zero_apply, sub_zero] using ht

/-- `LocallyIntegrableSeminormSpace p T` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (LocallyIntegrableSeminormSpace p T) := by
  have : T1Space (LocallyIntegrableSeminormSpace p T) :=
    (withSeminorms p T).T1_of_separating separating_l1SeminormFamily
  infer_instance

/-- When `p` is countable and separates points of `F`, equality in
`LocallyIntegrableSeminormSpace p T` implies a.e. equality on every `Icc a b ⊆ T`. -/
theorem ae_eq_on_Icc_of_ofFun_eq [Countable ι] (hsep : ∀ x : F, x ≠ 0 → ∃ i, p i x ≠ 0)
    {f g : ℝ → F} {hf : IsSeminormLocallyIntegrableOn p T f}
    {hg : IsSeminormLocallyIntegrableOn p T g}
    (heq : ofFun p T f hf = ofFun p T g hg) {a b : ℝ} (hab : Icc a b ⊆ T) :
    f =ᵐ[volume.restrict (Icc a b)] g := by
  filter_upwards [ae_all_iff.mpr fun i ↦ (ofFun_eq_ofFun_iff_seminorm.mp heq) i a b hab] with t ht
  by_contra hne
  obtain ⟨i, hi⟩ := hsep (f t - g t) (sub_ne_zero.mpr hne)
  exact hi (ht i)

/-- When `p` is countable, `WithSeminorms p`, and `T1Space F`, equality in
`LocallyIntegrableSeminormSpace p T` implies a.e. equality on every `Icc a b ⊆ T`. -/
theorem ae_eq_on_Icc_of_ofFun_eq_of_t1Space [Countable ι] [TopologicalSpace F] [T1Space F]
    (hp : WithSeminorms p) {f g : ℝ → F} {hf : IsSeminormLocallyIntegrableOn p T f}
    {hg : IsSeminormLocallyIntegrableOn p T g}
    (heq : ofFun p T f hf = ofFun p T g hg) {a b : ℝ} (hab : Icc a b ⊆ T) :
    f =ᵐ[volume.restrict (Icc a b)] g :=
  ae_eq_on_Icc_of_ofFun_eq hp.separating_of_T1 heq hab

private lemma countable_diff_interior_of_ordConnected {T : Set ℝ} (hT : T.OrdConnected) :
    (T \ interior T).Countable := by
  have hsub : T \ interior T ⊆ { x ∈ T | ∀ y ∈ T, x ≤ y } ∪ { x ∈ T | ∀ y ∈ T, y ≤ x } := by
    intro x ⟨hxT, hxn⟩; by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_forall, not_le] at hnot
    obtain ⟨y₁, hy₁T, hy₁x⟩ := hnot.1 hxT
    obtain ⟨y₂, hy₂T, hxy₂⟩ := hnot.2 hxT
    exact hxn (isOpen_Ioo.subset_interior_iff.mpr
      (Ioo_subset_Icc_self.trans (hT.out hy₁T hy₂T)) ⟨hy₁x, hxy₂⟩)
  have h1 : ({ x ∈ T | ∀ y ∈ T, x ≤ y }).Subsingleton :=
    fun _ hx₁ _ hx₂ ↦ le_antisymm (hx₁.2 _ hx₂.1) (hx₂.2 _ hx₁.1)
  have h2 : ({ x ∈ T | ∀ y ∈ T, y ≤ x }).Subsingleton :=
    fun _ hx₁ _ hx₂ ↦ le_antisymm (hx₂.2 _ hx₁.1) (hx₁.2 _ hx₂.1)
  exact (h1.countable.union h2.countable).mono hsub

/-- When `p` is countable and separates points of `F` and `T` is an interval (`T.OrdConnected`),
equality in `LocallyIntegrableSeminormSpace p T` is equivalent to `f =ᵐ[volume.restrict T] g`. -/
theorem ofFun_eq_ofFun_iff_ae_eq_of_ordConnected [Countable ι]
    (hsep : ∀ x : F, x ≠ 0 → ∃ i, p i x ≠ 0) (hT : T.OrdConnected) {f g : ℝ → F}
    {hf : IsSeminormLocallyIntegrableOn p T f} {hg : IsSeminormLocallyIntegrableOn p T g} :
    ofFun p T f hf = ofFun p T g hg ↔ f =ᵐ[volume.restrict T] g := by
  refine ⟨fun heq ↦ ?_, ofFun_eq_of_ae_eq⟩
  have hcov : interior T ⊆ ⋃ q : { pq : ℚ × ℚ // Icc (pq.1 : ℝ) pq.2 ⊆ T },
      Icc (q.1.1 : ℝ) q.1.2 := fun x hx ↦ by
    obtain ⟨r, _, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨q₁, _, hq₁b⟩ := exists_rat_btwn (show x - r < x by linarith)
    obtain ⟨q₂, hq₂a, _⟩ := exists_rat_btwn (show x < x + r by linarith)
    refine mem_iUnion.mpr ⟨⟨(q₁, q₂), fun y hy ↦ hr_sub ?_⟩, hq₁b.le, hq₂a.le⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have hae_inter : f =ᵐ[volume.restrict (interior T)] g :=
    ae_mono (Measure.restrict_mono hcov le_rfl)
      ((ae_restrict_iUnion_iff _ _).mpr fun q ↦ ae_eq_on_Icc_of_ofFun_eq hsep heq q.2)
  have hrest_eq : volume.restrict T = volume.restrict (interior T) := by
    refine Measure.restrict_congr_set (ae_iff.mpr (measure_mono_null (fun a ha ↦ ?_)
      ((countable_diff_interior_of_ordConnected hT).measure_zero volume)))
    by_cases haT : a ∈ T
    · exact ⟨haT, fun hain ↦ ha ⟨fun _ ↦ hain, fun _ ↦ haT⟩⟩
    · exfalso; exact ha ⟨fun h ↦ absurd h haT, fun h ↦ absurd (interior_subset h) haT⟩
  rwa [hrest_eq]

end LocallyIntegrableSeminormSpace

end SeminormsAndTopology

section FirstCountableOrdConnected

variable {𝕜 F ι : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup F] [Module 𝕜 F]

/-- When `p` is countable, `𝕜` is nontrivially normed, and `T` is an interval (`T.OrdConnected`),
`LocallyIntegrableSeminormSpace p T` is first-countable. -/
theorem LocallyIntegrableSeminormSpace.firstCountableTopology_of_ordConnected
    {p : SeminormFamily 𝕜 F ι} {T : Set ℝ} [Countable ι] (hT : T.OrdConnected) :
    FirstCountableTopology (LocallyIntegrableSeminormSpace p T) := by
  classical
  let E_left : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∪ { x ∈ T | ∀ y ∈ T, x ≤ y }
  let E_right : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∪ { x ∈ T | ∀ y ∈ T, y ≤ x }
  have h1 : ({ x ∈ T | ∀ y ∈ T, x ≤ y }).Subsingleton :=
    fun _ hx₁ _ hx₂ ↦ le_antisymm (hx₁.2 _ hx₂.1) (hx₂.2 _ hx₁.1)
  have h2 : ({ x ∈ T | ∀ y ∈ T, y ≤ x }).Subsingleton :=
    fun _ hx₁ _ hx₂ ↦ le_antisymm (hx₂.2 _ hx₁.1) (hx₁.2 _ hx₂.1)
  have _ : Countable E_left := ((Set.countable_range _).union h1.countable).to_subtype
  have _ : Countable E_right := ((Set.countable_range _).union h2.countable).to_subtype
  let J := { idx : ι × E_left × E_right // Icc idx.2.1.1 idx.2.2.1 ⊆ T }
  have _ : Countable J := Subtype.countable
  let q : SeminormFamily 𝕜 (LocallyIntegrableSeminormSpace p T) J :=
    fun idx ↦ l1Seminorm p T idx.1.1 idx.1.2.1.1 idx.1.2.2.1 idx.2
  have hq : WithSeminorms q := by
    refine (LocallyIntegrableSeminormSpace.withSeminorms p T).congr ?_ ?_
    · intro idx; refine ⟨{⟨(idx.1.1, idx.1.2.1.1, idx.1.2.2.1), idx.2⟩}, 1, fun x ↦ ?_⟩; simp [q]
    · rintro ⟨⟨i, a, b⟩, hab⟩
      rcases le_or_gt a b with hle | hgt
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · refine ⟨∅, 1, fun x ↦ ?_⟩
          induction x using LocallyIntegrableSeminormSpace.inductionOn with | ih _ _ =>
          simp [Seminorm.bot_eq_zero, Icc_self]
        · obtain ⟨a', haE, ha'a, ha'T⟩ : ∃ a' ∈ E_left, a' ≤ a ∧ a' ∈ T := by
            by_cases hmin : ∀ y ∈ T, a ≤ y
            · exact ⟨a, Or.inr ⟨hab ⟨le_rfl, hlt.le⟩, hmin⟩, le_rfl, hab ⟨le_rfl, hlt.le⟩⟩
            · push Not at hmin; obtain ⟨y, hyT, hya⟩ := hmin
              obtain ⟨r, hry, hra⟩ := exists_rat_btwn hya
              exact ⟨r, Or.inl ⟨r, rfl⟩, hra.le,
                hT.out hyT (hab ⟨le_rfl, hlt.le⟩) ⟨hry.le, hra.le⟩⟩
          obtain ⟨b', hbE, hbb', hb'T⟩ : ∃ b' ∈ E_right, b ≤ b' ∧ b' ∈ T := by
            by_cases hmax : ∀ y ∈ T, y ≤ b
            · exact ⟨b, Or.inr ⟨hab ⟨hlt.le, le_rfl⟩, hmax⟩, le_rfl, hab ⟨hlt.le, le_rfl⟩⟩
            · push Not at hmax; obtain ⟨y, hyT, hby⟩ := hmax
              obtain ⟨r, hbr, hry⟩ := exists_rat_btwn hby
              exact ⟨r, Or.inl ⟨r, rfl⟩, hbr.le,
                hT.out (hab ⟨hlt.le, le_rfl⟩) hyT ⟨hbr.le, hry.le⟩⟩
          refine ⟨{⟨(i, ⟨a', haE⟩, ⟨b', hbE⟩), hT.out ha'T hb'T⟩}, 1, fun x ↦ ?_⟩
          simpa only [Seminorm.comp_apply, LinearMap.id_apply, Finset.sup_singleton, one_smul,
            l1SeminormFamily_apply, q]
            using l1Seminorm_mono_interval hab (hT.out ha'T hb'T) (Icc_subset_Icc ha'a hbb') x
      · refine ⟨∅, 1, fun x ↦ ?_⟩
        induction x using LocallyIntegrableSeminormSpace.inductionOn with | ih _ _ =>
        simp [Seminorm.bot_eq_zero, Icc_eq_empty hgt.not_ge]
  exact hq.firstCountableTopology

end FirstCountableOrdConnected

end LocallyIntegrableSpace

/-! ### Continuous linear map functoriality -/

section ContinuousLinearMapFunctoriality

variable {𝕜 F G ι κ : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]

omit [TopologicalSpace F] in
private lemma seminorm_sum_apply {p : ι → Seminorm 𝕜 F} (s : Finset ι) (x : F) :
    (∑ i ∈ s, p i) x = ∑ i ∈ s, p i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

private lemma toLocalQuotient_comp_eq_of_sum_eq {p : SeminormFamily 𝕜 F ι} {q : Seminorm 𝕜 G}
    {s : Finset ι} {C : ℝ≥0} {u : F →L[𝕜] G}
    (hbound : q.comp u.toLinearMap ≤ C • ∑ i ∈ s, p i) {x y : F}
    (hxy : ∀ i ∈ s, (p i).toLocalQuotient x = (p i).toLocalQuotient y) :
    q.toLocalQuotient (u x) = q.toLocalQuotient (u y) := by
  apply eq_of_sub_eq_zero
  rw [← map_sub, ← map_sub, q.toLocalQuotient_eq_zero_iff]
  have hsum0 : ∑ i ∈ s, p i (x - y) = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have hi0 : (p i).toLocalQuotient (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy i hi
    exact (p i).toLocalQuotient_eq_zero_iff.mp hi0
  have hle : q (u (x - y)) ≤ (C : ℝ) * ∑ i ∈ s, p i (x - y) := by
    have hb := hbound (x - y)
    simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, smul_apply, NNReal.smul_def,
      smul_eq_mul, seminorm_sum_apply] at hb; exact hb
  rw [hsum0, mul_zero] at hle; exact le_antisymm hle (apply_nonneg _ _)

/-- Postcomposition by a continuous linear map `u : F →L[𝕜] G` preserves local integrability by
seminorm when `WithSeminorms p` and `WithSeminorms q`. -/
theorem IsSeminormLocallyIntegrableOn.comp_continuousLinearMap
    {p : SeminormFamily 𝕜 F ι} {q : SeminormFamily 𝕜 G κ}
    (hp : WithSeminorms p) (hq : WithSeminorms q) (u : F →L[𝕜] G)
    {T : Set ℝ} {f : ℝ → F} (hf : IsSeminormLocallyIntegrableOn p T f) :
    IsSeminormLocallyIntegrableOn q T (u ∘ f) := by
  intro j a b _ hab
  obtain ⟨s, C, _, hbound⟩ := Seminorm.bound_sum_of_continuous hp ((q j).comp u.toLinearMap)
    ((hq.continuous_seminorm j).comp u.continuous)
  let Ψ : F →ₗ[𝕜] Π i : s, (p i.1).LocalQuotient :=
    { toFun := fun x i ↦ (p i.1).toLocalQuotient x
      map_add' := fun x y ↦ by ext i; exact map_add _ x y
      map_smul' := fun c x ↦ by ext i; exact map_smul _ c x }
  let R := LinearMap.range Ψ
  have hΨ_int : IntegrableOn (fun t ↦ Ψ (f t)) (Icc a b) :=
    integrable_pi_iff.mpr fun i ↦ hf.integrableOn i.1 hab
  have hΨ_sub : IntegrableOn (fun t ↦ (⟨Ψ (f t), LinearMap.mem_range_self Ψ (f t)⟩ : R))
      (Icc a b) :=
    ⟨(Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff).mp hΨ_int.aestronglyMeasurable,
      hΨ_int.hasFiniteIntegral⟩
  have hker : ∀ x y : F, Ψ x = Ψ y → (q j).toLocalQuotient (u x) = (q j).toLocalQuotient (u y) :=
    fun x y hxy ↦ toLocalQuotient_comp_eq_of_sum_eq hbound fun i hi ↦ congr_fun hxy ⟨i, hi⟩
  let L₀ : R →ₗ[𝕜] (q j).LocalQuotient :=
    { toFun := fun v ↦ (q j).toLocalQuotient (u v.2.choose)
      map_add' := fun v₁ v₂ ↦ by
        have hv₁ : Ψ v₁.2.choose = v₁ := v₁.2.choose_spec
        have hv₂ : Ψ v₂.2.choose = v₂ := v₂.2.choose_spec
        have hv₁₂ : Ψ (v₁ + v₂).2.choose = v₁ + v₂ := (v₁ + v₂).2.choose_spec
        have h12 : Ψ (v₁.2.choose + v₂.2.choose) = Ψ ((v₁ + v₂).2.choose) := by
          rw [map_add, hv₁, hv₂, hv₁₂]
        simpa only [map_add] using (hker _ _ h12).symm
      map_smul' := fun c v ↦ by
        have hv : Ψ v.2.choose = v := v.2.choose_spec
        have hcv' : Ψ (c • v).2.choose = c • v := (c • v).2.choose_spec
        have hcv : Ψ (c • v.2.choose) = Ψ ((c • v).2.choose) := by
          rw [map_smul, hv, hcv']
        simpa only [RingHom.id_apply, map_smul] using (hker _ _ hcv).symm }
  have hL₀_bound : ∀ v : R, ‖L₀ v‖ ≤ ((C : ℝ) * (s.card : ℝ)) * ‖v‖ := fun v ↦ by
    have hv := v.2.choose_spec
    have hbv : q j (u v.2.choose) ≤ (C : ℝ) * ∑ i ∈ s, p i v.2.choose := by
      have hb := hbound v.2.choose
      simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, smul_apply, NNReal.smul_def,
        smul_eq_mul, seminorm_sum_apply] at hb; exact hb
    calc ‖L₀ v‖ = q j (u v.2.choose) := (q j).norm_toLocalQuotient _
      _ ≤ (C : ℝ) * ∑ i ∈ s, p i v.2.choose := hbv
      _ ≤ (C : ℝ) * ∑ _i ∈ s, ‖v‖ := by
        gcongr with i hi
        have hnorm : p i v.2.choose = ‖(v : Π i : s, (p i.1).LocalQuotient) ⟨i, hi⟩‖ := by
          calc p i v.2.choose = ‖(p i).toLocalQuotient v.2.choose‖ :=
                ((p i).norm_toLocalQuotient _).symm
            _ = ‖Ψ v.2.choose ⟨i, hi⟩‖ := rfl
            _ = ‖(v : Π i : s, (p i.1).LocalQuotient) ⟨i, hi⟩‖ := by rw [hv]
        rw [hnorm]; exact norm_le_pi_norm (v : Π i : s, (p i.1).LocalQuotient) ⟨i, hi⟩
      _ = ((C : ℝ) * (s.card : ℝ)) * ‖v‖ := by simp [Finset.sum_const, mul_assoc]
  let L : R →L[𝕜] (q j).LocalQuotient := L₀.mkContinuous ((C : ℝ) * (s.card : ℝ)) hL₀_bound
  have hcomp : (fun t ↦ (q j).toLocalQuotient ((u ∘ f) t)) =
      fun t ↦ L ⟨Ψ (f t), LinearMap.mem_range_self Ψ (f t)⟩ := by
    ext t; exact hker (f t) _ (LinearMap.mem_range_self Ψ (f t)).choose_spec.symm
  rw [hcomp]; exact L.integrable_comp hΨ_sub

namespace LocallyIntegrableSeminormSpace

private lemma integral_seminorm_comp_le {p : SeminormFamily 𝕜 F ι} {q : SeminormFamily 𝕜 G κ}
    (hp : WithSeminorms p) (hq : WithSeminorms q) (T : Set ℝ) (u : F →L[𝕜] G)
    {j : κ} {s : Finset ι} {C : ℝ≥0} (hbound : (q j).comp u.toLinearMap ≤ C • ∑ i ∈ s, p i)
    {a b : ℝ} (hab : Icc a b ⊆ T) {f : ℝ → F} (hf : IsSeminormLocallyIntegrableOn p T f) :
    l1Seminorm q T j a b hab (ofFun q T (u ∘ f) (hf.comp_continuousLinearMap hp hq u)) ≤
      (C : ℝ) * ∑ i ∈ s, l1Seminorm p T i a b hab (ofFun p T f hf) := by
  rw [l1Seminorm_ofFun]; simp_rw [l1Seminorm_ofFun]
  calc ∫ t in Icc a b, q j ((u ∘ f) t)
      ≤ ∫ t in Icc a b, (C : ℝ) * ∑ i ∈ s, p i (f t) :=
        integral_mono ((hf.comp_continuousLinearMap hp hq u).integrableOn_seminorm j hab)
          ((integrable_finsetSum s fun i _ ↦ hf.integrableOn_seminorm i hab).const_mul (C : ℝ))
          fun t ↦ by
            have hb := hbound (f t)
            simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, smul_apply,
              NNReal.smul_def, smul_eq_mul, seminorm_sum_apply] at hb; exact hb
    _ = (C : ℝ) * ∑ i ∈ s, ∫ t in Icc a b, p i (f t) := by
        rw [integral_const_mul, integral_finsetSum s fun i _ ↦ hf.integrableOn_seminorm i hab]

/-- Continuous linear map `L¹_loc(T; F) →L[𝕜] L¹_loc(T; G)` induced by a continuous linear map
`u : F →L[𝕜] G` between spaces with `WithSeminorms p` and `WithSeminorms q`. -/
@[expose]
noncomputable def mapCLM {p : SeminormFamily 𝕜 F ι} {q : SeminormFamily 𝕜 G κ}
    (hp : WithSeminorms p) (hq : WithSeminorms q) (T : Set ℝ) (u : F →L[𝕜] G) :
    LocallyIntegrableSeminormSpace p T →L[𝕜] LocallyIntegrableSeminormSpace q T :=
  let f₀ : LocallyIntegrableSeminormSpace p T →ₗ[𝕜] LocallyIntegrableSeminormSpace q T :=
    { toFun := fun x ↦ ⟨Quotient.map'
        (fun f ↦ ⟨u ∘ f.1, f.2.comp_continuousLinearMap hp hq u⟩)
        (fun f g hfg j a b hab ↦ by
          obtain ⟨s, C, _, hbound⟩ := Seminorm.bound_sum_of_continuous hp ((q j).comp u.toLinearMap)
            ((hq.continuous_seminorm j).comp u.continuous)
          filter_upwards [(ae_ball_iff s.countable_toSet).mpr fun i _ ↦ hfg i a b hab] with t ht
          simp only [Function.comp_apply]
          apply eq_of_sub_eq_zero; rw [← map_sub, ← map_sub, (q j).toLocalQuotient_eq_zero_iff]
          have hsum0 : ∑ i ∈ s, p i (f.1 t - g.1 t) = 0 := Finset.sum_eq_zero fun i hi ↦
            (p i).toLocalQuotient_eq_zero_iff.mp (by rw [map_sub, sub_eq_zero]; exact ht i hi)
          have hle : q j (u (f.1 t - g.1 t)) ≤ (C : ℝ) * ∑ i ∈ s, p i (f.1 t - g.1 t) := by
            have hb := hbound (f.1 t - g.1 t)
            simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, smul_apply,
              NNReal.smul_def, smul_eq_mul, seminorm_sum_apply] at hb; exact hb
          rw [hsum0, mul_zero] at hle; exact le_antisymm hle (apply_nonneg _ _))
        x.toQuotient⟩
      map_add' := fun x y ↦ by
        induction x, y using inductionOn₂ with | ih f hf g hg =>
        exact congrArg mk (Quotient.sound fun j a b _ ↦ by simp [Function.comp_def, map_add])
      map_smul' := fun c x ↦ by
        induction x using inductionOn with | ih f hf =>
        exact congrArg mk (Quotient.sound fun j a b _ ↦ by
          simp [Function.comp_def, map_smul, RingHom.id_apply]) }
  ⟨f₀, by
    refine WithSeminorms.continuous_of_isBounded (withSeminorms p T) (withSeminorms q T) f₀ ?_
    rintro ⟨⟨j, a, b⟩, hab⟩
    obtain ⟨s, C, _, hbound⟩ := Seminorm.bound_sum_of_continuous hp ((q j).comp u.toLinearMap)
      ((hq.continuous_seminorm j).comp u.continuous)
    classical
    let s' : Finset { idx : ι × ℝ × ℝ // Icc idx.2.1 idx.2.2 ⊆ T } :=
      s.attach.image fun i ↦ ⟨(i.1, a, b), hab⟩
    refine ⟨s', s.card • C, fun x ↦ ?_⟩
    induction x using inductionOn with | ih f hf =>
    have hsum : ∑ i ∈ s, l1Seminorm p T i a b hab (ofFun p T f hf) ≤
        (s.card : ℝ) * (s'.sup (l1SeminormFamily p T)) (ofFun p T f hf) := by
      calc ∑ i ∈ s, l1Seminorm p T i a b hab (ofFun p T f hf)
          ≤ ∑ _i ∈ s, (s'.sup (l1SeminormFamily p T)) (ofFun p T f hf) :=
            Finset.sum_le_sum fun i hi ↦ by
              change l1SeminormFamily p T ⟨(i, a, b), hab⟩ (ofFun p T f hf) ≤ _
              exact Finset.le_sup (f := l1SeminormFamily p T) (s := s')
                (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩) (ofFun p T f hf)
        _ = (s.card : ℝ) * (s'.sup (l1SeminormFamily p T)) (ofFun p T f hf) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc l1Seminorm q T j a b hab (f₀ (ofFun p T f hf))
        ≤ (C : ℝ) * ∑ i ∈ s, l1Seminorm p T i a b hab (ofFun p T f hf) :=
          integral_seminorm_comp_le hp hq T u hbound hab hf
      _ ≤ (C : ℝ) * ((s.card : ℝ) * (s'.sup (l1SeminormFamily p T)) (ofFun p T f hf)) :=
          mul_le_mul_of_nonneg_left hsum C.coe_nonneg
      _ = ((s.card • C) • s'.sup (l1SeminormFamily p T)) (ofFun p T f hf) := by
          rw [smul_apply, NNReal.smul_def, smul_eq_mul]; simp [nsmul_eq_mul, mul_comm, mul_assoc]⟩

@[simp, grind =]
theorem mapCLM_ofFun {p : SeminormFamily 𝕜 F ι} {q : SeminormFamily 𝕜 G κ}
    (hp : WithSeminorms p) (hq : WithSeminorms q) (T : Set ℝ) (u : F →L[𝕜] G)
    {f : ℝ → F} (hf : IsSeminormLocallyIntegrableOn p T f) :
    mapCLM hp hq T u (ofFun p T f hf) =
      ofFun q T (u ∘ f) (hf.comp_continuousLinearMap hp hq u) := rfl

@[simp]
theorem mapCLM_id {p : SeminormFamily 𝕜 F ι} (hp : WithSeminorms p) (T : Set ℝ) :
    mapCLM hp hp T (ContinuousLinearMap.id 𝕜 F) =
      ContinuousLinearMap.id 𝕜 (LocallyIntegrableSeminormSpace p T) := by
  ext x; induction x using inductionOn with | ih _ _ => rfl

/-- Functoriality of `mapCLM` under composition of continuous linear maps. -/
theorem mapCLM_comp {H ι'' : Type*} [AddCommGroup H] [Module 𝕜 H] [TopologicalSpace H]
    {p : SeminormFamily 𝕜 F ι} {q : SeminormFamily 𝕜 G κ} {r : SeminormFamily 𝕜 H ι''}
    (hp : WithSeminorms p) (hq : WithSeminorms q) (hr : WithSeminorms r)
    (T : Set ℝ) (v : G →L[𝕜] H) (u : F →L[𝕜] G) :
    mapCLM hp hr T (v.comp u) = (mapCLM hq hr T v).comp (mapCLM hp hq T u) := by
  ext x; induction x using inductionOn with | ih _ _ => rfl

/-- Seminorm bound for `mapCLM`: if `(q j).comp u ≤ C • ∑ i ∈ s, p i`, then
`l1Seminorm q T j a b hab (mapCLM hp hq T u x) ≤ C * ∑ i ∈ s, l1Seminorm p T i a b hab x`. -/
theorem l1Seminorm_mapCLM_le {p : SeminormFamily 𝕜 F ι} {q : SeminormFamily 𝕜 G κ}
    (hp : WithSeminorms p) (hq : WithSeminorms q) (T : Set ℝ) (u : F →L[𝕜] G)
    {j : κ} {s : Finset ι} {C : ℝ≥0} (hbound : (q j).comp u.toLinearMap ≤ C • ∑ i ∈ s, p i)
    {a b : ℝ} (hab : Icc a b ⊆ T) (x : LocallyIntegrableSeminormSpace p T) :
    l1Seminorm q T j a b hab (mapCLM hp hq T u x) ≤
      (C : ℝ) * ∑ i ∈ s, l1Seminorm p T i a b hab x := by
  induction x using inductionOn with | ih f hf =>
  exact integral_seminorm_comp_le hp hq T u hbound hab hf

end LocallyIntegrableSeminormSpace

end ContinuousLinearMapFunctoriality

/-! ### Pointwise-limit measurability, Dominated Convergence, and parameter dependence -/

section DominatedConvergenceAndParameters

variable {𝕜 F ι : Type*} [NormedField 𝕜] [AddCommGroup F] [Module 𝕜 F]

/-- Pointwise a.e. limit measurability by seminorm along any countably generated filter `l` with
`l.NeBot`. -/
theorem aestronglyMeasurable_toLocalQuotient_of_tendsto_ae
    {α : Type*} {l : Filter α} [l.NeBot] [l.IsCountablyGenerated]
    {p : SeminormFamily 𝕜 F ι} {T : Set ℝ} {u : α → ℝ → F} {v : ℝ → F}
    (hu_meas : ∀ n, ∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
      AEStronglyMeasurable (fun t ↦ (p i).toLocalQuotient (u n t)) (volume.restrict (Icc a b)))
    (hlim : ∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
      ∀ᵐ t ∂(volume.restrict (Icc a b)), Tendsto (fun n ↦ p i (u n t - v t)) l (𝓝 0))
    (i : ι) {a b : ℝ} (hle : a ≤ b) (hab : Icc a b ⊆ T) :
    AEStronglyMeasurable (fun t ↦ (p i).toLocalQuotient (v t)) (volume.restrict (Icc a b)) := by
  refine aestronglyMeasurable_of_tendsto_ae l (fun n ↦ hu_meas n i a b hle hab) ?_
  filter_upwards [hlim i a b hle hab] with t ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact ht.congr fun n ↦ by rw [← map_sub, (p i).norm_toLocalQuotient]

/-- Pointwise-limit measurability and integrability by seminorm under dominated convergence. -/
theorem isSeminormLocallyIntegrableOn_of_tendsto_ae_dominated
    {p : SeminormFamily 𝕜 F ι} {T : Set ℝ} {u : ℕ → ℝ → F} {v : ℝ → F}
    (hu_meas : ∀ n, ∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
      AEStronglyMeasurable (fun t ↦ (p i).toLocalQuotient (u n t)) (volume.restrict (Icc a b)))
    (hlim : ∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
      ∀ᵐ t ∂(volume.restrict (Icc a b)), Tendsto (fun n ↦ p i (u n t - v t)) atTop (𝓝 0))
    (hdom : ∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
      ∃ h : ℝ → ℝ, IntegrableOn h (Icc a b) ∧
        ∀ n, ∀ᵐ t ∂(volume.restrict (Icc a b)), p i (u n t) ≤ h t) :
    IsSeminormLocallyIntegrableOn p T v := by
  intro i a b hle hab
  have hv_meas := aestronglyMeasurable_toLocalQuotient_of_tendsto_ae hu_meas hlim i hle hab
  obtain ⟨h, hh_int, hh_dom⟩ := hdom i a b hle hab
  refine hh_int.mono' hv_meas ?_
  filter_upwards [ae_all_iff.mpr hh_dom, hlim i a b hle hab] with t htn ht_lim
  rw [(p i).norm_toLocalQuotient]
  have hle : ∀ n : ℕ, p i (v t) ≤ h t + p i (u n t - v t) := fun n ↦ by
    have htri : p i (v t) ≤ p i (u n t) + p i (u n t - v t) := by
      simpa only [sub_sub_cancel] using map_sub_le_add (p i) (u n t) (u n t - v t)
    linarith [htn n]
  simpa only [add_zero] using
    le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.add ht_lim)
      (Eventually.of_forall hle)

namespace LocallyIntegrableSeminormSpace

/-- Filter version of the Dominated Convergence Theorem in `LocallyIntegrableSeminormSpace p T`
along any countably generated filter `l`. -/
theorem tendsto_of_dominated_convergence_filter
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {p : SeminormFamily 𝕜 F ι} {T : Set ℝ} {u : α → ℝ → F} {v : ℝ → F}
    (hu : ∀ n, IsSeminormLocallyIntegrableOn p T (u n))
    (hv : IsSeminormLocallyIntegrableOn p T v)
    (hlim : ∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
      ∀ᵐ t ∂(volume.restrict (Icc a b)), Tendsto (fun n ↦ p i (u n t - v t)) l (𝓝 0))
    (hdom : ∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
      ∃ h : ℝ → ℝ, IntegrableOn h (Icc a b) ∧
        ∀ᶠ n in l, ∀ᵐ t ∂(volume.restrict (Icc a b)), p i (u n t) ≤ h t) :
    Tendsto (fun n ↦ ofFun p T (u n) (hu n)) l (𝓝 (ofFun p T v hv)) := by
  refine ((withSeminorms p T).tendsto_nhds _ _).2 fun ⟨⟨i, a, b⟩, hab⟩ ε hε ↦ ?_
  rcases le_or_gt a b with hle | hgt
  · obtain ⟨h, hh_int, hh_dom⟩ := hdom i a b hle hab
    have hnorm_lim : Tendsto (fun n ↦ ∫ t in Icc a b, p i (u n t - v t)) l (𝓝 0) := by
      have hint0 : ∫ _t in Icc a b, (0 : ℝ) = 0 := by simp
      rw [← hint0]
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ h t + p i (v t))
        (Eventually.of_forall fun n ↦
          ((hu n).sub hv).integrableOn_seminorm i hab |>.aestronglyMeasurable)
        ?_ (hh_int.add (hv.integrableOn_seminorm i hab)) (hlim i a b hle hab)
      filter_upwards [hh_dom] with n htn
      filter_upwards [htn] with t ht
      rw [Real.norm_of_nonneg (apply_nonneg _ _)]
      exact (map_sub_le_add (p i) (u n t) (v t)).trans (add_le_add ht le_rfl)
    filter_upwards [hnorm_lim.eventually_lt_const hε] with n hn
    simpa only [l1SeminormFamily_apply, ofFun_sub, l1Seminorm_ofFun, Pi.sub_apply] using hn
  · refine Eventually.of_forall fun _ ↦ ?_
    simpa only [l1SeminormFamily_apply, ofFun_sub, l1Seminorm_ofFun, Icc_eq_empty hgt.not_ge,
      Measure.restrict_empty, integral_zero_measure] using hε

/-- **Dominated Convergence Theorem in `LocallyIntegrableSeminormSpace p T`**:
if `(u n)` converges pointwise a.e. in every `p i` on every `Icc a b ⊆ T` to `v`, and is
locally dominated in `L¹(Icc a b)`, then `v` is locally integrable by seminorm (`hv`) and
`ofFun p T (u n) (hu n) → ofFun p T v hv`. -/
theorem tendsto_of_dominated_convergence
    {p : SeminormFamily 𝕜 F ι} {T : Set ℝ} {u : ℕ → ℝ → F} {v : ℝ → F}
    (hu : ∀ n : ℕ, IsSeminormLocallyIntegrableOn p T (u n))
    (hlim : ∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
      ∀ᵐ t ∂(volume.restrict (Icc a b)), Tendsto (fun n ↦ p i (u n t - v t)) atTop (𝓝 0))
    (hdom : ∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
      ∃ h : ℝ → ℝ, IntegrableOn h (Icc a b) ∧
        ∀ n, ∀ᵐ t ∂(volume.restrict (Icc a b)), p i (u n t) ≤ h t) :
    ∃ hv : IsSeminormLocallyIntegrableOn p T v,
      Tendsto (fun n ↦ ofFun p T (u n) (hu n)) atTop (𝓝 (ofFun p T v hv)) := by
  have hv : IsSeminormLocallyIntegrableOn p T v :=
    isSeminormLocallyIntegrableOn_of_tendsto_ae_dominated
      (fun n i a b _ hab ↦ (hu n).aestronglyMeasurable_toLocalQuotient i hab) hlim hdom
  refine ⟨hv, tendsto_of_dominated_convergence_filter hu hv hlim fun i a b hle hab ↦ ?_⟩
  obtain ⟨h, hh_int, hh_dom⟩ := hdom i a b hle hab
  exact ⟨h, hh_int, Eventually.of_forall hh_dom⟩

section ContinuousParameterDependence

variable {P : Type*} [TopologicalSpace P]

/-- Characterization of continuity at `q₀ : P` for `X : P → LocallyIntegrableSeminormSpace p T`. -/
theorem continuousAt_iff_forall_l1Seminorm_lt
    {p : SeminormFamily 𝕜 F ι} {T : Set ℝ} (X : P → LocallyIntegrableSeminormSpace p T) (q₀ : P) :
    ContinuousAt X q₀ ↔
      ∀ (i : ι) (a b : ℝ) (hab : Icc a b ⊆ T) (ε : ℝ), 0 < ε →
        ∃ O ∈ 𝓝 q₀, ∀ q ∈ O, l1Seminorm p T i a b hab (X q - X q₀) < ε := by
  rw [ContinuousAt, (withSeminorms p T).tendsto_nhds]
  refine ⟨fun h i a b hab ε hε ↦ ⟨_, h ⟨(i, a, b), hab⟩ ε hε, fun _ hq ↦ hq⟩,
    fun h ⟨⟨i, a, b⟩, hab⟩ ε hε ↦ ?_⟩
  obtain ⟨O, hO, hO_lt⟩ := h i a b hab ε hε
  exact Filter.mem_of_superset hO hO_lt

/-- Explicit integral characterization of continuous parameter dependence `P → L¹_loc(T; F)`. -/
theorem continuous_iff_forall_integral_lt
    {p : SeminormFamily 𝕜 F ι} {T : Set ℝ} (X : P → ℝ → F)
    (hX : ∀ q : P, IsSeminormLocallyIntegrableOn p T (X q)) :
    Continuous (fun q ↦ ofFun p T (X q) (hX q)) ↔
      ∀ (q₀ : P) (i : ι) (a b : ℝ), Icc a b ⊆ T → ∀ ε : ℝ, 0 < ε →
        ∃ O ∈ 𝓝 q₀, ∀ q ∈ O, ∫ t in Icc a b, p i (X q t - X q₀ t) < ε := by
  rw [continuous_iff_continuousAt]
  refine forall_congr' fun q₀ ↦ ?_
  rw [continuousAt_iff_forall_l1Seminorm_lt]
  simp only [ofFun_sub, l1Seminorm_ofFun, Pi.sub_apply]

/-- Dominated convergence criterion for continuous parameter dependence at `q₀ : P` when `P` is
first-countable. -/
theorem continuousAt_of_dominated_convergence [FirstCountableTopology P]
    {p : SeminormFamily 𝕜 F ι} {T : Set ℝ} (X : P → ℝ → F)
    (hX : ∀ q : P, IsSeminormLocallyIntegrableOn p T (X q)) (q₀ : P)
    (hcont : ∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
      ∀ᵐ t ∂(volume.restrict (Icc a b)), Tendsto (fun q ↦ p i (X q t - X q₀ t)) (𝓝 q₀) (𝓝 0))
    (hdom : ∀ (i : ι) (a b : ℝ), a ≤ b → Icc a b ⊆ T →
      ∃ h : ℝ → ℝ, IntegrableOn h (Icc a b) ∧
        ∀ᶠ q in 𝓝 q₀, ∀ᵐ t ∂(volume.restrict (Icc a b)), p i (X q t) ≤ h t) :
    ContinuousAt (fun q ↦ ofFun p T (X q) (hX q)) q₀ :=
  tendsto_of_dominated_convergence_filter hX (hX q₀) hcont hdom

end ContinuousParameterDependence

end LocallyIntegrableSeminormSpace

end DominatedConvergenceAndParameters

/-! ### Concrete witnesses and sharpness counterexample -/

section Witnesses

/-- Compact-sup seminorm `f ↦ ‖f.restrict K‖` on `C(ℝ, ℝ)` for `K : TopologicalSpace.Compacts ℝ`. -/
@[expose]
noncomputable def compactSupSeminorm (K : TopologicalSpace.Compacts ℝ) : Seminorm ℝ C(ℝ, ℝ) :=
  (normSeminorm ℝ C(K, ℝ)).comp
    ({ toFun := fun f ↦ f.restrict (K : Set ℝ)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : C(ℝ, ℝ) →ₗ[ℝ] C(K, ℝ))

/-- Definitional evaluation of `compactSupSeminorm`. -/
@[simp, grind =]
theorem compactSupSeminorm_apply (K : TopologicalSpace.Compacts ℝ) (f : C(ℝ, ℝ)) :
    compactSupSeminorm K f = ‖f.restrict (K : Set ℝ)‖ := rfl

/-- Pointwise bound `|f x| ≤ compactSupSeminorm K f` for `x ∈ K`. -/
theorem abs_apply_le_compactSupSeminorm (K : TopologicalSpace.Compacts ℝ) (f : C(ℝ, ℝ))
    {x : ℝ} (hx : x ∈ (K : Set ℝ)) : |f x| ≤ compactSupSeminorm K f :=
  ContinuousMap.norm_coe_le_norm (f.restrict (K : Set ℝ)) ⟨x, hx⟩

/-- The compact-sup seminorms `compactSupSeminorm` generate the compact-open topology on
`C(ℝ, ℝ)`. -/
theorem withSeminorms_compactSupSeminorm :
    WithSeminorms (fun K : TopologicalSpace.Compacts ℝ ↦ compactSupSeminorm K) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun K ↦ ?_) fun U hU ↦ ?_
  · rw [← Filter.tendsto_iff_comap]
    have hcont : Continuous (compactSupSeminorm K) := by
      refine Seminorm.continuous (r := 1) ?_
      obtain ⟨U, hU_mem, hU_sub⟩ : ∃ U ∈ 𝓝 (0 : C(ℝ, ℝ)), U ⊆ (compactSupSeminorm K).ball 0 1 := by
        have hbasis := nhds_basis_uniformity (x := (0 : C(ℝ, ℝ)))
          (Filter.HasBasis.compactConvergenceUniformity (α := ℝ)
            (Metric.uniformity_basis_dist (α := ℝ)))
        refine ⟨{ f | ∀ x ∈ (K : Set ℝ), dist (f x) 0 < 1 / 2 },
          hbasis.mem_iff.mpr ⟨((K : Set ℝ), 1 / 2), ⟨K.isCompact, by norm_num⟩,
            fun f hf x hx ↦ hf x hx⟩, fun f hf ↦ ?_⟩
        rw [Seminorm.mem_ball_zero, compactSupSeminorm_apply]
        exact (ContinuousMap.norm_lt_iff _ zero_lt_one).mpr fun x ↦ by
          change ‖f x.1‖ < 1; rw [← dist_zero_right]
          exact (hf x.1 x.2).trans (by norm_num : (1 / 2 : ℝ) < 1)
      exact Filter.mem_of_superset hU_mem hU_sub
    exact hcont.tendsto' 0 0 (map_zero _)
  · obtain ⟨⟨K, ε⟩, ⟨hK, hε⟩, hVU⟩ := (nhds_basis_uniformity
      (Metric.uniformity_basis_dist (α := ℝ)).compactConvergenceUniformity).mem_iff.mp hU
    let Kc : TopologicalSpace.Compacts ℝ := ⟨K, hK⟩
    refine Filter.mem_of_superset (Filter.mem_iInf_of_mem Kc
      ⟨Metric.ball 0 (ε / 2), Metric.ball_mem_nhds 0 (half_pos hε),
        ((compactSupSeminorm Kc).ball_zero_eq_preimage_ball (r := ε / 2)).symm.subset⟩) ?_
    intro f hf; apply hVU
    rw [Seminorm.mem_ball_zero, compactSupSeminorm_apply] at hf
    intro x hx; change dist (f x) 0 < ε; rw [dist_zero_right]
    exact (abs_apply_le_compactSupSeminorm Kc f hx).trans_lt (hf.trans (half_lt_self hε))

/-- Positive nontrivial witness in `L¹_loc(ℝ; C(ℝ, ℝ))`: `t ↦ const ℝ t` is locally integrable
by seminorm on `Set.univ` and nonzero in `LocallyIntegrableSeminormSpace`. -/
private theorem continuous_in_l1Loc_continuousMap_witness :
    let p : SeminormFamily ℝ C(ℝ, ℝ) (TopologicalSpace.Compacts ℝ) := compactSupSeminorm
    let f : ℝ → C(ℝ, ℝ) := fun t ↦ ContinuousMap.const ℝ t
    ∃ hf : IsSeminormLocallyIntegrableOn p Set.univ f,
      LocallyIntegrableSeminormSpace.ofFun p Set.univ f hf ≠ 0 := by
  intro p f
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]; intro t₀
    rw [ContinuousAt, withSeminorms_compactSupSeminorm.tendsto_nhds]; intro K ε hε
    filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    change compactSupSeminorm K (f t - f t₀) < ε; rw [compactSupSeminorm_apply]
    exact ((ContinuousMap.norm_le _ (abs_nonneg _)).2 fun x ↦ by
      change |(f t - f t₀) x.1| ≤ |t - t₀|; simp [f]).trans_lt ht
  have hf := isSeminormLocallyIntegrableOn_of_continuous withSeminorms_compactSupSeminorm
    Set.univ hf_cont
  refine ⟨hf, fun hzero ↦ ?_⟩
  let K₀ : TopologicalSpace.Compacts ℝ := ⟨Icc 0 1, isCompact_Icc⟩
  have hl1 := congr_arg (l1Seminorm p Set.univ K₀ 0 1 (subset_univ _)) hzero
  simp only [map_zero, l1Seminorm_ofFun] at hl1
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, p K₀ (f t) = t := fun t ht ↦ by
    have _ : Nonempty K₀ := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
    simp only [p, compactSupSeminorm_apply, f]; rw [ContinuousMap.norm_eq_iSup_norm]
    have hc : ∀ x : K₀, ‖((ContinuousMap.const ℝ t).restrict (K₀ : Set ℝ)) x‖ = t :=
      fun _ ↦ by change |t| = t; exact abs_of_nonneg ht.1
    simp_rw [hc, ciSup_const]
  rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id] at hl1
  norm_num at hl1

/-- Discontinuous step-function witness in `L¹_loc(ℝ; C(ℝ, ℝ))`:
`t ↦ (Ici 0).indicator (fun _ ↦ 1) t` is locally integrable and nonzero. -/
private theorem step_in_l1Loc_continuousMap_witness :
    let p : SeminormFamily ℝ C(ℝ, ℝ) (TopologicalSpace.Compacts ℝ) := compactSupSeminorm
    let g : ℝ → C(ℝ, ℝ) := (Ici (0 : ℝ)).indicator fun _ ↦ (1 : C(ℝ, ℝ))
    ∃ hg : IsSeminormLocallyIntegrableOn p Set.univ g,
      LocallyIntegrableSeminormSpace.ofFun p Set.univ g hg ≠ 0 := by
  intro p g
  have hg : IsSeminormLocallyIntegrableOn p Set.univ g :=
    isSeminormLocallyIntegrableOn_indicator_const p Set.univ measurableSet_Ici (1 : C(ℝ, ℝ))
  refine ⟨hg, fun hzero ↦ ?_⟩
  let K₀ : TopologicalSpace.Compacts ℝ := ⟨Icc 0 1, isCompact_Icc⟩
  have hl1 := congr_arg (l1Seminorm p Set.univ K₀ 0 1 (subset_univ _)) hzero
  simp only [map_zero, l1Seminorm_ofFun] at hl1
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, p K₀ (g t) = 1 := fun t ht ↦ by
    have _ : Nonempty K₀ := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
    simp only [p, compactSupSeminorm_apply, g, Set.indicator_of_mem (Set.mem_Ici.mpr ht.1)]
    rw [ContinuousMap.norm_eq_iSup_norm]
    have hc : ∀ x : K₀, ‖((1 : C(ℝ, ℝ)).restrict (K₀ : Set ℝ)) x‖ = 1 :=
      fun _ ↦ by change |(1 : ℝ)| = 1; norm_num
    simp_rw [hc, ciSup_const]
  rw [setIntegral_congr_fun measurableSet_Icc hpt, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, mul_one] at hl1
  norm_num at hl1

/-- Positive domain witness for `t ↦ t⁻¹`: on `Ioi (0 : ℝ)`, `t ↦ t⁻¹` is locally integrable by
seminorm. -/
theorem inv_isSeminormLocallyIntegrableOn_Ioi :
    IsSeminormLocallyIntegrableOn (fun _ : Unit ↦ normSeminorm ℝ ℝ) (Ioi (0 : ℝ))
      (fun t : ℝ ↦ t⁻¹) :=
  isSeminormLocallyIntegrableOn_of_continuousOn (norm_withSeminorms ℝ ℝ)
    (continuousOn_inv₀.mono fun _ ht ↦ ne_of_gt ht)

/-- Sharpness counterexample: `t ↦ t⁻¹` fails `IsSeminormLocallyIntegrableOn` on `Icc (-1) 1`
because `0 ∈ [-1, 1]` makes `∫ t in Icc (-1) 1, |t⁻¹|` infinite. -/
theorem not_isSeminormLocallyIntegrableOn_inv_Icc :
    ¬ IsSeminormLocallyIntegrableOn (fun _ : Unit ↦ normSeminorm ℝ ℝ) (Icc (-1 : ℝ) 1)
        (fun t : ℝ ↦ t⁻¹) := by
  intro h
  have hint : IntegrableOn (fun t : ℝ ↦ (normSeminorm ℝ ℝ).toLocalQuotient t⁻¹) (Icc (-1) 1) :=
    h () (-1) 1 (by norm_num) Subset.rfl
  have hnorm : IntegrableOn (fun t : ℝ ↦ ‖t⁻¹‖) (Icc (-1) 1) := by
    have hn := hint.norm; simp only [Seminorm.norm_toLocalQuotient, coe_normSeminorm] at hn
    exact hn
  have hIoc : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc (-1) 1) :=
    (integrable_norm_iff (by fun_prop : AEStronglyMeasurable (fun t : ℝ ↦ t⁻¹) _)).mp
      (hnorm.mono_set Ioc_subset_Icc_self)
  have hiv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hIoc
  rw [intervalIntegrable_inv_iff] at hiv
  rcases hiv with h_eq | h_notMem
  · norm_num at h_eq
  · exact h_notMem (Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩))

end Witnesses

end PaperLib.LocallyConvex
