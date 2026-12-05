/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Group.TranslationBoundedMeasure

import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Vague Compactness of Translation-Bounded Balls, Measure Hulls, and Besicovitch Almost Periodicity

Establishes the topological dynamics of translation-bounded locally finite complex Radon measures on
a locally compact Hausdorff commutative topological group `G` equipped with its Borel
$\sigma$-algebra:

1. **Translation-bounded balls** `MeasureTheory.translationBoundedBall U C`: vague closedness,
   vague compactness via Tychonoff's theorem, translation invariance, and joint continuity of the
   translation action.
2. **Vague measure hulls** `MeasureTheory.measureHullSet μ` and `MeasureTheory.MeasureHull μ`:
   compact Hausdorff Borel topological spaces carrying a jointly continuous $G$-action with dense
   basepoint orbit `MeasureTheory.hullBasepoint μ` whenever `IsTranslationBounded μ`.
3. **Besicovitch almost periodic measures** `MeasureTheory.IsBesicovitchAlmostPeriodicMeasure`:
   Stone–Weierstrass characterization via continuous observables `F : C(MeasureHull μ, ℂ)`.
4. **Concrete domain witnesses** on `Multiplicative ℤ` for `RadonComplexMeasure.dirac 1`.

## Main definitions

* `MeasureTheory.translationBoundedBall`: the set of complex Radon measures with translation bound
  along `U` at most `C`.
* `MeasureTheory.measureHullSet`: the vague orbit closure `closure (MulAction.orbit G μ)`.
* `MeasureTheory.MeasureHull`: the vague dynamical hull endowed with the induced vague topology,
  Borel measurable structure, and group translation action.
* `MeasureTheory.hullBasepoint`: the canonical basepoint `μ` in `MeasureHull μ`.
* `MeasureTheory.IsBesicovitchAlmostPeriodicMeasure`: Besicovitch almost periodicity of a complex
  Radon measure along `(m, A)` via compactly supported convolutions.

## Main results

* `MeasureTheory.isClosed_translationBoundedBall`,
  `MeasureTheory.isCompact_translationBoundedBall`,
  `MeasureTheory.continuousSMul_translationBoundedBall`: vague closedness, vague compactness, and
  joint translation continuity of `translationBoundedBall U C`.
* `MeasureTheory.isCompact_measureHullSet`, `MeasureTheory.compactSpace_measureHull`,
  `MeasureTheory.continuousSMul_measureHull`, `MeasureTheory.MeasureHull.dense_orbit_hullBasepoint`:
  compact Hausdorff jointly continuous $G$-dynamical system structure on `MeasureHull μ`.
* `MeasureTheory.isBesicovitchAlmostPeriodicMeasure_iff_hull`: Stone–Weierstrass hull
  characterization of Besicovitch almost periodic translation-bounded measures.
* `MeasureTheory.isTranslationBounded_dirac`, `MeasureTheory.isTranslationBounded_dirac_int`,
  `MeasureTheory.compactSpace_measureHull_dirac_int`,
  `MeasureTheory.exists_ne_in_measureHull_dirac_int`,
  `MeasureTheory.isBesicovitchAlmostPeriodicMeasure_dirac_int`: Dirac measure witnesses on `G` and
  `Multiplicative ℤ`.

## References

* L. Argabright and J. Gil de Lamadrid (1974), *Fourier Analysis of Unbounded Measures on Locally
  Compact Abelian Groups*, Memoirs of the American Mathematical Society **145**,
  doi:10.1090/memo/0145.
* M. Baake and U. Grimm (2013), *Aperiodic Order. Vol. 1: A Mathematical Invitation*,
  Cambridge University Press, doi:10.1017/cbo9781139025256.
* M. Baake and D. Lenz (2004), *Dynamical systems on translation bounded measures: pure point
  dynamical and diffraction spectra*, Ergodic Theory and Dynamical Systems **24**, no. 6,
  1867–1893, doi:10.1017/s0143385704000318.
* D. Lenz, T. Spindeler, and N. Strungaru (2023), *Pure point spectrum for dynamical systems and
  mean, Besicovitch and Weyl almost periodicity*, Ergodic Theory and Dynamical Systems **43**,
  no. 12, 4127–4185, doi:10.1017/etds.2023.14.
-/

public section

noncomputable section

open CompactlySupportedContinuousMap Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### 1. Translation-bounded balls: closedness, compactness, and joint continuity -/

section TranslationBoundedBall

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The ball of complex Radon measures whose uniform translation variation bound along `U` is at
most `C`. -/
def translationBoundedBall (U : Set G) (C : ℝ≥0) : Set (RadonComplexMeasure G) :=
  { μ | translationBound μ U ≤ C }

omit [IsTopologicalGroup G] in
/-- Unapplied unfolding lemma for `MeasureTheory.translationBoundedBall`. -/
theorem translationBoundedBall_def (U : Set G) (C : ℝ≥0) :
    translationBoundedBall U C = { μ | translationBound μ U ≤ C } := by
  dsimp [translationBoundedBall]

omit [IsTopologicalGroup G] in
/-- Membership characterization for `MeasureTheory.translationBoundedBall`. -/
@[simp, grind =]
theorem mem_translationBoundedBall_iff {U : Set G} {C : ℝ≥0} {μ : RadonComplexMeasure G} :
    μ ∈ translationBoundedBall U C ↔ translationBound μ U ≤ C := Iff.rfl

/-- For every open set `U ⊆ G` and `C : ℝ≥0`, the translation-bounded ball
`translationBoundedBall U C` is vaguely closed. -/
theorem isClosed_translationBoundedBall {U : Set G} (hU : IsOpen U) (C : ℝ≥0) :
    IsClosed (translationBoundedBall U C) := by
  have heq : translationBoundedBall U C =
      ⋂ t : G, ⋂ g : { g : C_c(G, ℂ) //
        tsupport (g : G → ℂ) ⊆ (t * ·) '' U ∧ ∀ x, ‖g x‖ ≤ 1 },
        { μ : RadonComplexMeasure G | ‖μ.integralC g.1‖ ≤ C } := by
    ext μ
    simp only [mem_translationBoundedBall_iff, translationBound_def, iSup_le_iff, mem_iInter,
      mem_ofPred_eq, Subtype.forall, and_imp]
    refine forall_congr' fun t ↦ ?_
    exact RadonComplexMeasure.totalVariation_measure_isOpen_le_iff μ
      ((Homeomorph.mulLeft t).isOpenMap U hU) C
  rw [heq]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun g ↦
    isClosed_le (RadonComplexMeasure.continuous_integralC g.1).norm continuous_const

/-- Translation invariance of `MeasureTheory.translationBoundedBall`. -/
theorem smul_mem_translationBoundedBall {U : Set G} {C : ℝ≥0} (t : G)
    {μ : RadonComplexMeasure G} (hμ : μ ∈ translationBoundedBall U C) :
    t • μ ∈ translationBoundedBall U C := by
  rw [mem_translationBoundedBall_iff, translationBound_smul]
  exact hμ

/-- Group translation action on `MeasureTheory.translationBoundedBall U C`. -/
instance instMulActionTranslationBoundedBall (U : Set G) (C : ℝ≥0) :
    MulAction G (translationBoundedBall U C) where
  smul t μ := ⟨t • μ.1, smul_mem_translationBoundedBall t μ.2⟩
  one_smul μ := Subtype.ext (one_smul G μ.1)
  mul_smul t₁ t₂ μ := Subtype.ext (mul_smul t₁ t₂ μ.1)

/-- For every nonempty open set `U ⊆ G` and `C : ℝ≥0`, the translation-bounded ball
`translationBoundedBall U C` is vaguely compact. -/
theorem isCompact_translationBoundedBall {U : Set G} (hU : IsOpen U) (hUne : U.Nonempty)
    (C : ℝ≥0) : IsCompact (translationBoundedBall U C) := by
  -- Step 1: embed `translationBoundedBall U C` into a compact Tychonoff product of closed balls.
  let ι : RadonComplexMeasure G → (C_c(G, ℝ) → ℂ) := fun μ f ↦ μ.toFun f
  have hInd : Topology.IsInducing ι := Topology.IsInducing.induced ι
  rw [hInd.isCompact_iff]
  let S : Set (C_c(G, ℝ) → ℂ) := ι '' translationBoundedBall U C
  let Mf : C_c(G, ℝ) → ℝ := fun f ↦
    Classical.choose (RadonComplexMeasure.exists_bound_toFun_of_translationBound
      hU hUne f.hasCompactSupport C)
  have hMf : ∀ f : C_c(G, ℝ), 0 ≤ Mf f ∧ ∀ (μ : RadonComplexMeasure G),
      translationBound μ U ≤ C → ∀ (t : G) (g : C_c(G, ℝ)),
        tsupport (g : G → ℝ) ⊆ tsupport (f : G → ℝ) →
          ‖(t • μ).toFun g‖ ≤ Mf f * ‖g.toBoundedContinuousFunction‖ := fun f ↦
    Classical.choose_spec (RadonComplexMeasure.exists_bound_toFun_of_translationBound
      hU hUne f.hasCompactSupport C)
  let R : C_c(G, ℝ) → ℝ := fun f ↦ Mf f * ‖f.toBoundedContinuousFunction‖
  let P : Set (C_c(G, ℝ) → ℂ) := Set.univ.pi fun f ↦ Metric.closedBall (0 : ℂ) (R f)
  have hP_comp : IsCompact P := isCompact_univ_pi fun f ↦ isCompact_closedBall 0 (R f)
  have hSP : S ⊆ P := by
    rintro _ ⟨μ, hμ, rfl⟩ f _
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := (hMf f).2 μ hμ 1 f Subset.rfl
    simpa [ι] using h1
  -- Step 2: show `S` is closed in `C_c(G, ℝ) → ℂ` by reconstructing a Radon measure from a limit.
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro Φ hΦ
    have hadd : ∀ f₁ f₂ : C_c(G, ℝ), Φ (f₁ + f₂) = Φ f₁ + Φ f₂ := fun f₁ f₂ ↦ by
      have hcl : IsClosed { Ψ : C_c(G, ℝ) → ℂ | Ψ (f₁ + f₂) = Ψ f₁ + Ψ f₂ } :=
        isClosed_eq (continuous_apply (f₁ + f₂)) ((continuous_apply f₁).add (continuous_apply f₂))
      have hsub : S ⊆ { Ψ : C_c(G, ℝ) → ℂ | Ψ (f₁ + f₂) = Ψ f₁ + Ψ f₂ } := by
        rintro _ ⟨μ, _, rfl⟩; exact μ.toFun.map_add f₁ f₂
      exact closure_minimal hsub hcl hΦ
    have hsmul : ∀ (r : ℝ) (f : C_c(G, ℝ)), Φ (r • f) = r • Φ f := fun r f ↦ by
      have hcl : IsClosed { Ψ : C_c(G, ℝ) → ℂ | Ψ (r • f) = r • Ψ f } :=
        isClosed_eq (continuous_apply (r • f)) ((continuous_apply f).const_smul r)
      have hsub : S ⊆ { Ψ : C_c(G, ℝ) → ℂ | Ψ (r • f) = r • Ψ f } := by
        rintro _ ⟨μ, _, rfl⟩; exact μ.toFun.map_smul r f
      exact closure_minimal hsub hcl hΦ
    let Λ : C_c(G, ℝ) →ₗ[ℝ] ℂ :=
      { toFun := Φ
        map_add' := hadd
        map_smul' := hsmul }
    have hΛ : ∀ K : Set G, IsCompact K → ∃ B : ℝ, ∀ f : C_c(G, ℝ),
        tsupport (f : G → ℝ) ⊆ K → (∀ x, |f x| ≤ 1) → ‖Λ f‖ ≤ B := fun K hK ↦ by
      obtain ⟨M, hMnn, hM⟩ :=
        RadonComplexMeasure.exists_bound_toFun_of_translationBound hU hUne hK C
      refine ⟨M, fun f hfK hfnorm ↦ ?_⟩
      have hfnorm_le : ‖f.toBoundedContinuousFunction‖ ≤ 1 :=
        (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ by
          simpa [Real.norm_eq_abs] using hfnorm x
      have hcl : IsClosed { Ψ : C_c(G, ℝ) → ℂ | ‖Ψ f‖ ≤ M } :=
        isClosed_le (continuous_apply f).norm continuous_const
      have hsub : S ⊆ { Ψ : C_c(G, ℝ) → ℂ | ‖Ψ f‖ ≤ M } := by
        rintro _ ⟨μ, hμ, rfl⟩
        have h1 := hM μ hμ 1 f hfK
        rw [one_smul] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left hfnorm_le hMnn).trans_eq (mul_one M))
      exact closure_minimal hsub hcl hΦ
    let μ : RadonComplexMeasure G := RadonComplexMeasure.mkOfCompactBound Λ hΛ
    have hιμ : ι μ = Φ := by
      ext f
      exact LinearMap.congr_fun (RadonComplexMeasure.mkOfCompactBound_toFun Λ hΛ) f
    have hμ_cl : μ ∈ closure (translationBoundedBall U C) := by
      rw [mem_closure_iff]
      intro W hW hμW
      obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.mp hW
      have hΦW' : Φ ∈ W' := hιμ ▸ hμW
      obtain ⟨_, hW'y, ν, hν, rfl⟩ := mem_closure_iff.mp hΦ W' hW' hΦW'
      exact ⟨ν, hW'y, hν⟩
    rw [(isClosed_translationBoundedBall hU C).closure_eq] at hμ_cl
    exact ⟨μ, hμ_cl, hιμ⟩
  exact hP_comp.of_isClosed_subset hS_closed hSP

/-- Joint continuity of the group translation action on `translationBoundedBall U C` when `U` is
open and nonempty. -/
theorem continuousSMul_translationBoundedBall {U : Set G} (hU : IsOpen U) (hUne : U.Nonempty)
    (C : ℝ≥0) : ContinuousSMul G (translationBoundedBall U C) where
  continuous_smul := by
    refine continuous_induced_rng.mpr ((RadonComplexMeasure.continuous_iff_vague _).mpr fun f ↦ ?_)
    refine continuous_iff_continuousAt.mpr fun ⟨t₀, μ₀⟩ ↦ ?_
    change ContinuousAt (fun p : G × translationBoundedBall U C ↦ (p.1 • p.2.1).toFun f) (t₀, μ₀)
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    -- Step 1: build a compact envelope `K = L · tsupport f` and uniform bound `M` on `K`.
    obtain ⟨L, hL_comp, hL_nhds⟩ := exists_compact_mem_nhds t₀
    have ht₀L : t₀ ∈ L := mem_of_mem_nhds hL_nhds
    let K₀ : Set G := tsupport (f : G → ℝ)
    have hK₀_comp : IsCompact K₀ := f.hasCompactSupport
    let K : Set G := (fun p : G × G ↦ p.1 * p.2) '' (L ×ˢ K₀)
    have hK_comp : IsCompact K := (hL_comp.prod hK₀_comp).image continuous_mul
    have hsupp_L : ∀ t ∈ L, tsupport (leftShiftCc t f : G → ℝ) ⊆ K := fun t ht ↦
      closure_minimal (Function.support_subset_iff.mpr fun s hs ↦
        ⟨(t, t⁻¹ * s), ⟨ht, subset_closure (by simpa using hs)⟩, by simp⟩) hK_comp.isClosed
    have hzero_outside : ∀ t ∈ L, ∀ s ∉ K, leftShiftCc t f s = 0 := fun t ht s hsK ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hsK (hsupp_L t ht h)
    obtain ⟨M, hMnn, hM⟩ :=
      RadonComplexMeasure.exists_bound_toFun_of_translationBound hU hUne hK_comp C
    -- Step 2: apply the generalized tube lemma to control `‖leftShiftCc t f - leftShiftCc t₀ f‖`.
    let δ : ℝ := ε / (2 * (M + 1))
    have hδ_pos : 0 < δ := by positivity
    let F : G × G → ℝ := fun p ↦ |f (p.1⁻¹ * p.2) - f (t₀⁻¹ * p.2)|
    have hF_cont : Continuous F :=
      (((map_continuous f).comp ((continuous_inv.comp continuous_fst).mul continuous_snd)).sub
        ((map_continuous f).comp (continuous_const.mul continuous_snd))).abs
    let O : Set (G × G) := F ⁻¹' Set.Iio δ
    have hO_open : IsOpen O := isOpen_Iio.preimage hF_cont
    have hsub_O : ({t₀} : Set G) ×ˢ K ⊆ O := by
      rintro ⟨t, s⟩ ⟨ht, _⟩
      rw [mem_singleton_iff] at ht
      subst ht
      simp [O, F, hδ_pos]
    obtain ⟨W₁, W₂, hW₁_open, _, ht₀W₁, hKW₂, htube⟩ :=
      generalized_tube_lemma isCompact_singleton hK_comp hO_open hsub_O
    have hW_nhds : W₁ ∩ L ∈ 𝓝 t₀ :=
      inter_mem (hW₁_open.mem_nhds (ht₀W₁ (mem_singleton t₀))) hL_nhds
    have heval_cont : Continuous (fun μ : translationBoundedBall U C ↦
        μ.1.toFun (leftShiftCc t₀ f)) :=
      ((RadonComplexMeasure.continuous_iff_vague id).mp continuous_id (leftShiftCc t₀ f)).comp
        continuous_subtype_val
    have hV_nhds : { μ : translationBoundedBall U C |
        dist (μ.1.toFun (leftShiftCc t₀ f)) (μ₀.1.toFun (leftShiftCc t₀ f)) < ε / 2 } ∈ 𝓝 μ₀ :=
      Metric.tendsto_nhds.mp heval_cont.continuousAt (ε / 2) (half_pos hε)
    have hprod_nhds : (W₁ ∩ L) ×ˢ { μ : translationBoundedBall U C |
        dist (μ.1.toFun (leftShiftCc t₀ f)) (μ₀.1.toFun (leftShiftCc t₀ f)) < ε / 2 } ∈
        𝓝 (t₀, μ₀) := by
      rw [nhds_prod_eq]; exact prod_mem_prod hW_nhds hV_nhds
    -- Step 3: combine the shift-difference estimate and the vague neighborhood bound.
    filter_upwards [hprod_nhds] with ⟨t, μ⟩ ⟨⟨htW₁, htL⟩, hμV⟩
    change dist ((t • μ.1).toFun f) ((t₀ • μ₀.1).toFun f) < ε
    rw [RadonComplexMeasure.smul_toFun, RadonComplexMeasure.smul_toFun]
    have hdiff_supp : tsupport ((leftShiftCc t f - leftShiftCc t₀ f : C_c(G, ℝ)) : G → ℝ) ⊆ K :=
      closure_minimal (Function.support_subset_iff.mpr fun s hs ↦ by
        by_contra hsK
        exact hs (by simp [hzero_outside t htL s hsK, hzero_outside t₀ ht₀L s hsK]))
        hK_comp.isClosed
    have hdiff_norm : ‖(leftShiftCc t f - leftShiftCc t₀ f).toBoundedContinuousFunction‖ ≤ δ :=
      (BoundedContinuousFunction.norm_le hδ_pos.le).mpr fun s ↦ by
        rw [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
          CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply, leftShiftCc_apply,
          leftShiftCc_apply, Real.norm_eq_abs]
        by_cases hsK : s ∈ K
        · exact (htube (Set.mk_mem_prod htW₁ (hKW₂ hsK))).le
        · have h1 : f (t⁻¹ * s) = 0 := by simpa [leftShiftCc_apply] using hzero_outside t htL s hsK
          have h2 : f (t₀⁻¹ * s) = 0 := by
            simpa [leftShiftCc_apply] using hzero_outside t₀ ht₀L s hsK
          simp [h1, h2, hδ_pos.le]
    have hterm1 : dist (μ.1.toFun (leftShiftCc t f)) (μ.1.toFun (leftShiftCc t₀ f)) < ε / 2 := by
      rw [dist_eq_norm, ← μ.1.toFun.map_sub]
      have h1 := hM μ.1 μ.2 1 (leftShiftCc t f - leftShiftCc t₀ f) hdiff_supp
      rw [one_smul] at h1
      calc ‖μ.1.toFun (leftShiftCc t f - leftShiftCc t₀ f)‖
          ≤ M * ‖(leftShiftCc t f - leftShiftCc t₀ f).toBoundedContinuousFunction‖ := h1
        _ ≤ M * δ := mul_le_mul_of_nonneg_left hdiff_norm hMnn
        _ < ε / 2 := by
          dsimp [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
    have hμV' : dist (μ.1.toFun (leftShiftCc t₀ f)) (μ₀.1.toFun (leftShiftCc t₀ f)) < ε / 2 := hμV
    exact (dist_triangle _ (μ.1.toFun (leftShiftCc t₀ f)) _).trans_lt (by linarith)

end TranslationBoundedBall

/-! ### 2. Vague measure hull and its topological dynamical system -/

section MeasureHull

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The vague orbit closure `closure (MulAction.orbit G μ)` of a complex Radon measure `μ`. -/
def measureHullSet (μ : RadonComplexMeasure G) : Set (RadonComplexMeasure G) :=
  closure (MulAction.orbit G μ)

/-- Unapplied unfolding lemma for `MeasureTheory.measureHullSet`. -/
theorem measureHullSet_def (μ : RadonComplexMeasure G) :
    measureHullSet μ = closure (MulAction.orbit G μ) := by
  dsimp [measureHullSet]

/-- Membership characterization for `MeasureTheory.measureHullSet`. -/
@[simp, grind =]
theorem mem_measureHullSet_iff {μ ν : RadonComplexMeasure G} :
    ν ∈ measureHullSet μ ↔ ν ∈ closure (MulAction.orbit G μ) := Iff.rfl

/-- Every complex Radon measure belongs to its own vague hull. -/
theorem mem_measureHullSet_self (μ : RadonComplexMeasure G) : μ ∈ measureHullSet μ :=
  subset_closure (MulAction.mem_orbit_self μ)

/-- Translation invariance of `MeasureTheory.measureHullSet`. -/
theorem smul_mem_measureHullSet (t : G) {μ ν : RadonComplexMeasure G}
    (hν : ν ∈ measureHullSet μ) : t • ν ∈ measureHullSet μ := by
  have himg : (t • ·) '' closure (MulAction.orbit G μ) ⊆
      closure ((t • ·) '' MulAction.orbit G μ) :=
    image_closure_subset_closure_image (continuous_const_smul t)
  have horb : (t • ·) '' MulAction.orbit G μ ⊆ MulAction.orbit G μ := by
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨t * s, by dsimp only; rw [mul_smul]⟩
  exact (closure_mono horb) (himg ⟨ν, hν, rfl⟩)

/-- If `μ` lies in a translation-bounded ball `translationBoundedBall U C` with `U` open, then its
entire vague hull lies in `translationBoundedBall U C`. -/
theorem measureHullSet_subset_translationBoundedBall [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {U : Set G} (hU : IsOpen U) {C : ℝ≥0}
    {μ : RadonComplexMeasure G} (hμ : μ ∈ translationBoundedBall U C) :
    measureHullSet μ ⊆ translationBoundedBall U C := by
  refine closure_minimal ?_ (isClosed_translationBoundedBall hU C)
  rintro _ ⟨t, rfl⟩
  exact smul_mem_translationBoundedBall t hμ

/-- The vague hull set of a translation-bounded complex Radon measure is compact. -/
theorem isCompact_measureHullSet [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : RadonComplexMeasure G}
    (hμ : IsTranslationBounded μ) : IsCompact (measureHullSet μ) := by
  obtain ⟨U, hU, hUne, hbd⟩ :=
    (isTranslationBounded_iff_exists_open_translationBound_lt_top μ).mp hμ
  let C : ℝ≥0 := (translationBound μ U).toNNReal
  have hμC : μ ∈ translationBoundedBall U C := by
    rw [mem_translationBoundedBall_iff, ENNReal.coe_toNNReal hbd.ne]
  exact (isCompact_translationBoundedBall hU hUne C).of_isClosed_subset isClosed_closure
    (measureHullSet_subset_translationBoundedBall hU hμC)

/-- The vague dynamical hull of a complex Radon measure `μ`, endowed with the induced vague
topology, Borel measurable structure, and group translation action. -/
@[ext]
structure MeasureHull (μ : RadonComplexMeasure G) where
  /-- The underlying complex Radon measure. -/
  val : RadonComplexMeasure G
  /-- Membership in the vague orbit closure `measureHullSet μ`. -/
  property : val ∈ measureHullSet μ

/-- The basepoint `μ` inside its vague hull `MeasureHull μ`. -/
def hullBasepoint (μ : RadonComplexMeasure G) : MeasureHull μ :=
  ⟨μ, mem_measureHullSet_self μ⟩

/-- Unapplied unfolding lemma for `MeasureTheory.hullBasepoint`. -/
theorem hullBasepoint_def (μ : RadonComplexMeasure G) :
    hullBasepoint μ = ⟨μ, mem_measureHullSet_self μ⟩ := by
  dsimp [hullBasepoint]

/-- Underlying measure of `MeasureTheory.hullBasepoint`. -/
@[simp, grind =]
theorem hullBasepoint_val (μ : RadonComplexMeasure G) :
    (hullBasepoint μ).val = μ := by
  dsimp [hullBasepoint]

/-- Induced vague topology on `MeasureHull μ`. -/
instance MeasureHull.instTopologicalSpace (μ : RadonComplexMeasure G) :
    TopologicalSpace (MeasureHull μ) :=
  TopologicalSpace.induced MeasureHull.val inferInstance

/-- The canonical projection `MeasureHull.val` is topologically inducing. -/
theorem MeasureHull.isInducing_val (μ : RadonComplexMeasure G) :
    Topology.IsInducing (MeasureHull.val (μ := μ)) :=
  Topology.IsInducing.induced _

/-- The canonical projection `MeasureHull.val` is a topological embedding. -/
theorem MeasureHull.isEmbedding_val (μ : RadonComplexMeasure G) :
    Topology.IsEmbedding (MeasureHull.val (μ := μ)) :=
  ⟨MeasureHull.isInducing_val μ, fun _ _ h ↦ MeasureHull.ext h⟩

/-- Continuity of `MeasureHull.val`. -/
theorem MeasureHull.continuous_val (μ : RadonComplexMeasure G) :
    Continuous (MeasureHull.val (μ := μ)) :=
  (MeasureHull.isInducing_val μ).continuous

/-- `MeasureHull μ` is Hausdorff in the induced vague topology. -/
instance MeasureHull.instT2Space (μ : RadonComplexMeasure G) :
    T2Space (MeasureHull μ) :=
  (MeasureHull.isEmbedding_val μ).t2Space

/-- Group translation action on `MeasureHull μ`. -/
instance MeasureHull.instMulActionGroup (μ : RadonComplexMeasure G) :
    MulAction G (MeasureHull μ) where
  smul t ν := ⟨t • ν.val, smul_mem_measureHullSet t ν.property⟩
  one_smul ν := MeasureHull.ext (one_smul G ν.val)
  mul_smul t₁ t₂ ν := MeasureHull.ext (mul_smul t₁ t₂ ν.val)

/-- Underlying measure of a translate in `MeasureHull μ`. -/
@[simp, grind =]
theorem MeasureHull.val_smul {μ : RadonComplexMeasure G} (t : G) (ν : MeasureHull μ) :
    (t • ν).val = t • ν.val := rfl

/-- Separately continuous group translation on `MeasureHull μ`. -/
instance MeasureHull.instContinuousConstSMulGroup (μ : RadonComplexMeasure G) :
    ContinuousConstSMul G (MeasureHull μ) where
  continuous_const_smul t :=
    continuous_induced_rng.mpr ((continuous_const_smul t).comp (MeasureHull.continuous_val μ))

/-- Borel measurable space on `MeasureHull μ`. -/
instance MeasureHull.instMeasurableSpace (μ : RadonComplexMeasure G) :
    MeasurableSpace (MeasureHull μ) :=
  borel (MeasureHull μ)

/-- `MeasureHull μ` is a Borel space. -/
instance MeasureHull.instBorelSpace (μ : RadonComplexMeasure G) :
    BorelSpace (MeasureHull μ) := ⟨rfl⟩

/-- The `G`-orbit of `hullBasepoint μ` is dense in `MeasureHull μ`. -/
theorem MeasureHull.dense_orbit_hullBasepoint (μ : RadonComplexMeasure G) :
    Dense (MulAction.orbit G (hullBasepoint μ)) := by
  intro ν
  rw [mem_closure_iff]
  intro W hW hνW
  obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.mp hW
  obtain ⟨_, hW'y, t, rfl⟩ := mem_closure_iff.mp ν.property W' hW' hνW
  exact ⟨t • hullBasepoint μ, hW'y, ⟨t, rfl⟩⟩

/-- Compactness of `MeasureHull μ` for every translation-bounded complex Radon measure `μ`. -/
theorem compactSpace_measureHull [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : RadonComplexMeasure G}
    (hμ : IsTranslationBounded μ) : CompactSpace (MeasureHull μ) := by
  rw [← isCompact_univ_iff, (MeasureHull.isInducing_val μ).isCompact_iff]
  have himg : MeasureHull.val '' (Set.univ : Set (MeasureHull μ)) = measureHullSet μ := by
    ext ν
    exact ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ x.property, fun hν ↦ ⟨⟨ν, hν⟩, mem_univ _, rfl⟩⟩
  rw [himg]
  exact isCompact_measureHullSet hμ

/-- `CompactSpace` instance on `MeasureHull μ` given `[Fact (IsTranslationBounded μ)]`. -/
instance MeasureHull.instCompactSpace [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : RadonComplexMeasure G)
    [hμ : Fact (IsTranslationBounded μ)] : CompactSpace (MeasureHull μ) :=
  compactSpace_measureHull hμ.out

/-- Joint continuity of the group translation action on `MeasureHull μ` for every
translation-bounded complex Radon measure `μ`. -/
theorem continuousSMul_measureHull [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : RadonComplexMeasure G}
    (hμ : IsTranslationBounded μ) : ContinuousSMul G (MeasureHull μ) := by
  obtain ⟨U, hU, hUne, hbd⟩ :=
    (isTranslationBounded_iff_exists_open_translationBound_lt_top μ).mp hμ
  let C : ℝ≥0 := (translationBound μ U).toNNReal
  have hμC : μ ∈ translationBoundedBall U C := by
    rw [mem_translationBoundedBall_iff, ENNReal.coe_toNNReal hbd.ne]
  have _ : ContinuousSMul G (translationBoundedBall U C) :=
    continuousSMul_translationBoundedBall hU hUne C
  let j : MeasureHull μ → translationBoundedBall U C :=
    fun ν ↦ ⟨ν.val, measureHullSet_subset_translationBoundedBall hU hμC ν.property⟩
  have hj_ind : Topology.IsInducing j :=
    Topology.IsInducing.of_comp (continuous_induced_rng.mpr (MeasureHull.continuous_val μ))
      continuous_subtype_val (MeasureHull.isInducing_val μ)
  exact hj_ind.continuousSMul continuous_id (fun {_ _} ↦ rfl)

/-- `ContinuousSMul` instance on `MeasureHull μ` given `[Fact (IsTranslationBounded μ)]`. -/
instance MeasureHull.instContinuousSMul [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : RadonComplexMeasure G)
    [hμ : Fact (IsTranslationBounded μ)] : ContinuousSMul G (MeasureHull μ) :=
  continuousSMul_measureHull hμ.out

end MeasureHull

/-! ### 3. Besicovitch almost periodic measures and Stone–Weierstrass on the hull -/

section BesicovitchAlmostPeriodicMeasure

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G]

/-- A complex Radon measure `μ` is **Besicovitch almost periodic** with respect to `(m, A)` if
every convolution `measureConvolution μ φ` (`φ : C_c(G, ℂ)`) is Besicovitch almost periodic. -/
def IsBesicovitchAlmostPeriodicMeasure (m : Measure G) (A : ℕ → Set G)
    (μ : RadonComplexMeasure G) : Prop :=
  ∀ φ : C_c(G, ℂ), IsBesicovitchAlmostPeriodic m A (measureConvolution μ φ)

/-- Unapplied unfolding lemma for `MeasureTheory.IsBesicovitchAlmostPeriodicMeasure`. -/
theorem isBesicovitchAlmostPeriodicMeasure_def (m : Measure G) (A : ℕ → Set G)
    (μ : RadonComplexMeasure G) :
    IsBesicovitchAlmostPeriodicMeasure m A μ =
      (∀ φ : C_c(G, ℂ), IsBesicovitchAlmostPeriodic m A (measureConvolution μ φ)) := by
  dsimp [IsBesicovitchAlmostPeriodicMeasure]

/-- Characterization lemma for `MeasureTheory.IsBesicovitchAlmostPeriodicMeasure`. -/
theorem isBesicovitchAlmostPeriodicMeasure_iff (m : Measure G) (A : ℕ → Set G)
    (μ : RadonComplexMeasure G) :
    IsBesicovitchAlmostPeriodicMeasure m A μ ↔
      ∀ φ : C_c(G, ℂ), IsBesicovitchAlmostPeriodic m A (measureConvolution μ φ) := Iff.rfl

private def hullEvalConv (μ : RadonComplexMeasure G) (φ : C_c(G, ℂ)) : C(MeasureHull μ, ℂ) where
  toFun ν := evalConv φ ν.val
  continuous_toFun := (continuous_evalConv φ).comp (MeasureHull.continuous_val μ)

omit [MeasurableSpace G] in
private lemma hullEvalConv_smul_basepoint (μ : RadonComplexMeasure G) (φ : C_c(G, ℂ)) (t : G) :
    hullEvalConv μ φ (t • hullBasepoint μ) = measureConvolution μ φ t := by
  change evalConv φ (t • μ) = measureConvolution μ φ t
  exact evalConv_smul φ t μ

omit [MeasurableSpace G] in
private lemma reflectCc_reflectCc {E : Type*} [TopologicalSpace E] [Zero E] (f : C_c(G, E)) :
    reflectCc (reflectCc f) = f := by
  ext s; simp

/-- A translation-bounded complex Radon measure `μ` is Besicovitch almost periodic along `(m, A)`
if and only if for every continuous function `F : C(MeasureHull μ, ℂ)` on its vague hull, the orbit
function `t ↦ F (t • hullBasepoint μ)` is Besicovitch almost periodic along `(m, A)`. -/
theorem isBesicovitchAlmostPeriodicMeasure_iff_hull [T2Space G] [LocallyCompactSpace G]
    [BorelSpace G] {μ : RadonComplexMeasure G} (hμ : IsTranslationBounded μ)
    (m : Measure G) (A : ℕ → Set G) :
    IsBesicovitchAlmostPeriodicMeasure m A μ ↔
      ∀ F : C(MeasureHull μ, ℂ),
        IsBesicovitchAlmostPeriodic m A (fun t ↦ F (t • hullBasepoint μ)) := by
  have _ : CompactSpace (MeasureHull μ) := compactSpace_measureHull hμ
  have _ : ContinuousSMul G (MeasureHull μ) := continuousSMul_measureHull hμ
  constructor
  · intro hμ_bap F
    -- Step 1: the star-subalgebra generated by convolution evaluations separates points.
    let 𝒜 : StarSubalgebra ℂ C(MeasureHull μ, ℂ) :=
      StarAlgebra.adjoin ℂ (Set.range (hullEvalConv μ))
    have hsep : 𝒜.SeparatesPoints := by
      intro ν₁ ν₂ hne
      have hval : ν₁.val ≠ ν₂.val := fun h ↦ hne (MeasureHull.ext h)
      have hfun : ∃ f : C_c(G, ℝ), ν₁.val.toFun f ≠ ν₂.val.toFun f := by
        by_contra hall
        push Not at hall
        exact hval (RadonComplexMeasure.ext (LinearMap.ext hall))
      obtain ⟨f, hf⟩ := hfun
      let φ : C_c(G, ℂ) := reflectCc (ofRealCc f)
      refine ⟨hullEvalConv μ φ, ⟨hullEvalConv μ φ,
        StarAlgebra.subset_adjoin ℂ (Set.range (hullEvalConv μ)) ⟨φ, rfl⟩, rfl⟩, ?_⟩
      change evalConv φ ν₁.val ≠ evalConv φ ν₂.val
      simpa [evalConv_def, φ, reflectCc_reflectCc] using hf
    have hdense : 𝒜.topologicalClosure = ⊤ :=
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints 𝒜 hsep
    -- Step 2: every observable in `𝒜` has a Besicovitch almost periodic basepoint orbit.
    have h𝒜_bap : ∀ H ∈ 𝒜,
        IsBesicovitchAlmostPeriodic m A (fun t ↦ H (t • hullBasepoint μ)) := by
      intro H hH
      refine StarAlgebra.adjoin_induction (p := fun H _ ↦
        IsBesicovitchAlmostPeriodic m A (fun t ↦ H (t • hullBasepoint μ)))
        ?_ ?_ ?_ ?_ ?_ hH
      · rintro _ ⟨φ, rfl⟩
        rw [show (fun t ↦ hullEvalConv μ φ (t • hullBasepoint μ)) = measureConvolution μ φ from
          funext (hullEvalConv_smul_basepoint μ φ)]
        exact hμ_bap φ
      · intro r
        have heq : (fun t : G ↦ (algebraMap ℂ C(MeasureHull μ, ℂ) r) (t • hullBasepoint μ)) =
            r • (1 : G → ℂ) := by
          ext t; simp
        rw [heq]
        exact (isBesicovitchAlmostPeriodic_one m A).smul r
      · intro H₁ H₂ _ _ ih₁ ih₂
        exact ih₁.add ih₂
      · intro H₁ H₂ _ _ ih₁ ih₂
        exact ih₁.mul ih₂
      · intro H₁ _ ih
        exact ih.conj
    -- Step 3: approximate `F` uniformly by a sequence in `𝒜` via Stone–Weierstrass.
    have hF_cl : F ∈ closure (𝒜 : Set C(MeasureHull μ, ℂ)) := by
      change F ∈ (𝒜.topologicalClosure : Set C(MeasureHull μ, ℂ))
      rw [hdense]; trivial
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hF_cl
    have hu_unif : TendstoUniformly (fun k ν ↦ u k ν) (fun ν ↦ F ν) atTop :=
      ContinuousMap.tendsto_iff_tendstoUniformly.mp hu_tend
    have horb_unif : TendstoUniformly (fun k (t : G) ↦ u k (t • hullBasepoint μ))
        (fun t : G ↦ F (t • hullBasepoint μ)) atTop :=
      hu_unif.comp (fun t : G ↦ t • hullBasepoint μ)
    have hF_cont : Continuous (fun t : G ↦ F (t • hullBasepoint μ)) :=
      F.continuous.comp (continuous_id.smul continuous_const)
    exact isBesicovitchAlmostPeriodic_of_tendstoUniformly m A hF_cont.aestronglyMeasurable
      horb_unif fun k ↦ h𝒜_bap (u k) (hu_mem k)
  · intro hF φ
    have heq : (fun t : G ↦ hullEvalConv μ φ (t • hullBasepoint μ)) = measureConvolution μ φ :=
      funext (hullEvalConv_smul_basepoint μ φ)
    simpa [heq] using hF (hullEvalConv μ φ)

end BesicovitchAlmostPeriodicMeasure

/-! ### 4. Concrete non-degenerate domain witnesses -/

section Witnesses

/-- Every Dirac complex Radon measure on a topological commutative group is translation bounded. -/
theorem isTranslationBounded_dirac {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (x : G) :
    IsTranslationBounded (RadonComplexMeasure.dirac x) := by
  rw [isTranslationBounded_def]
  intro φ
  refine ⟨‖φ.toBoundedContinuousFunction‖, fun t ↦ ?_⟩
  rw [measureConvolution_apply, RadonComplexMeasure.integralC_dirac, leftShiftCc_apply,
    reflectCc_apply]
  exact φ.toBoundedContinuousFunction.norm_coe_le_norm (t⁻¹ * x)⁻¹

section IntWitnesses

/-- Discrete measurable space on `Multiplicative ℤ` for section-local witnesses. -/
local instance instMeasurableSpaceMultiplicativeIntHull : MeasurableSpace (Multiplicative ℤ) := ⊤

/-- Discrete measurable space witness instance on `Multiplicative ℤ`. -/
local instance instDiscreteMeasurableSpaceMultiplicativeIntHull :
    DiscreteMeasurableSpace (Multiplicative ℤ) := ⟨fun _ ↦ trivial⟩

/-- Borel space instance on discrete `Multiplicative ℤ`. -/
local instance instBorelSpaceMultiplicativeIntHull : BorelSpace (Multiplicative ℤ) :=
  ⟨(eq_top_iff.mpr fun s _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)).symm⟩

/-- The Dirac measure at `1 : Multiplicative ℤ` is translation bounded. -/
theorem isTranslationBounded_dirac_int :
    IsTranslationBounded (RadonComplexMeasure.dirac (1 : Multiplicative ℤ)) :=
  isTranslationBounded_dirac 1

/-- The vague hull of `RadonComplexMeasure.dirac (1 : Multiplicative ℤ)` is compact. -/
theorem compactSpace_measureHull_dirac_int :
    CompactSpace (MeasureHull (RadonComplexMeasure.dirac (1 : Multiplicative ℤ))) :=
  compactSpace_measureHull isTranslationBounded_dirac_int

/-- The vague hull of `RadonComplexMeasure.dirac (1 : Multiplicative ℤ)` is non-degenerate:
it contains distinct translates of the basepoint. -/
theorem exists_ne_in_measureHull_dirac_int :
    ∃ ν₁ ν₂ : MeasureHull (RadonComplexMeasure.dirac (1 : Multiplicative ℤ)), ν₁ ≠ ν₂ := by
  refine ⟨hullBasepoint _, Multiplicative.ofAdd (1 : ℤ) • hullBasepoint _, fun h ↦ ?_⟩
  have hval := congrArg MeasureHull.val h
  rw [hullBasepoint_val, MeasureHull.val_smul, hullBasepoint_val,
    RadonComplexMeasure.smul_dirac, mul_one] at hval
  let f : C_c(Multiplicative ℤ, ℝ) :=
    { toFun := fun x ↦ if x = 1 then 1 else 0
      continuous_toFun := continuous_of_discreteTopology
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
        (isCompact_singleton (x := (1 : Multiplicative ℤ)))
        fun x hx ↦ mem_singleton_iff.mpr (by_contra fun hx1 ↦ hx (ite_eq_right hx1)) }
  have h1 := congrArg (fun ν : RadonComplexMeasure (Multiplicative ℤ) ↦ ν.toFun f) hval
  rw [RadonComplexMeasure.dirac_apply, RadonComplexMeasure.dirac_apply] at h1
  have hne : (Multiplicative.ofAdd (1 : ℤ))⁻¹ ≠ (1 : Multiplicative ℤ) := fun heq ↦ by
    have := congrArg Multiplicative.toAdd heq
    simp at this
  change (((if (1 : Multiplicative ℤ) = 1 then (1 : ℝ) else 0) : ℝ) : ℂ) =
    (((if (Multiplicative.ofAdd (1 : ℤ))⁻¹ = 1 then (1 : ℝ) else 0) : ℝ) : ℂ) at h1
  rw [ite_eq_left rfl, ite_eq_right hne] at h1
  exact one_ne_zero (Complex.ofReal_inj.mp h1)

private lemma tendsto_inv_count_intSymmIccSeq :
    Tendsto (fun n : ℕ ↦ (Measure.count (intSymmIccSeq n))⁻¹) atTop (𝓝 0) := by
  classical
  have hF := isFoelner_intSymmIccSeq
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hF.tendsto_meas_smul_symmDiff g₁) (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hF.eventually_meas_ne_zero, hF.eventually_meas_ne_top] with n hnz hntop
  have hfin_An : (intSymmIccSeq n).Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    exact hntop (Measure.count_apply_infinite hinf)
  have hne_An : (intSymmIccSeq n).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hnz (by rw [hemp, measure_empty])
  let Z : Finset ℤ := hfin_An.toFinset.image Multiplicative.toAdd
  obtain ⟨z₀, hz₀⟩ := hne_An
  have hZne : Z.Nonempty :=
    ⟨Multiplicative.toAdd z₀, Finset.mem_image_of_mem _ (hfin_An.mem_toFinset.mpr hz₀)⟩
  let M : ℤ := Z.max' hZne
  have hM_mem : Multiplicative.ofAdd M ∈ intSymmIccSeq n := by
    obtain ⟨z, hz, hzM⟩ := Finset.mem_image.mp (Z.max'_mem hZne)
    dsimp only [M]
    rw [← hzM]
    exact (show Multiplicative.ofAdd (Multiplicative.toAdd z) = z from rfl) ▸
      hfin_An.mem_toFinset.mp hz
  let x₁ : Multiplicative ℤ := Multiplicative.ofAdd (M + 1)
  have hx₁_not : x₁ ∉ intSymmIccSeq n := fun hmem ↦ by
    have hM1 : M + 1 ∈ Z := Finset.mem_image.mpr ⟨x₁, hfin_An.mem_toFinset.mpr hmem, rfl⟩
    have hle := Finset.le_max' Z (M + 1) hM1
    omega
  have hx₁_smul : x₁ ∈ g₁ • intSymmIccSeq n := by
    refine Set.mem_smul_set_iff_inv_smul_mem.mpr ?_
    have heq : g₁⁻¹ • x₁ = Multiplicative.ofAdd M := by
      apply Multiplicative.toAdd.injective
      simp [g₁, x₁]
    rw [heq]
    exact hM_mem
  have hx₁_sd : x₁ ∈ symmDiff (g₁ • intSymmIccSeq n) (intSymmIccSeq n) :=
    Or.inl ⟨hx₁_smul, hx₁_not⟩
  have h1_le :
      (1 : ℝ≥0∞) ≤ Measure.count (symmDiff (g₁ • intSymmIccSeq n) (intSymmIccSeq n)) := by
    calc (1 : ℝ≥0∞) = Measure.count ({x₁} : Set (Multiplicative ℤ)) := by simp
      _ ≤ Measure.count (symmDiff (g₁ • intSymmIccSeq n) (intSymmIccSeq n)) :=
          measure_mono (Set.singleton_subset_iff.mpr hx₁_sd)
  rw [div_eq_mul_inv]
  calc (Measure.count (intSymmIccSeq n))⁻¹
      = 1 * (Measure.count (intSymmIccSeq n))⁻¹ := (one_mul _).symm
    _ ≤ Measure.count (symmDiff (g₁ • intSymmIccSeq n) (intSymmIccSeq n)) *
          (Measure.count (intSymmIccSeq n))⁻¹ :=
        mul_le_mul h1_le le_rfl bot_le bot_le

/-- `RadonComplexMeasure.dirac (1 : Multiplicative ℤ)` is Besicovitch almost periodic along
the symmetric Følner sequence `intSymmIccSeq`. -/
theorem isBesicovitchAlmostPeriodicMeasure_dirac_int :
    IsBesicovitchAlmostPeriodicMeasure Measure.count intSymmIccSeq
      (RadonComplexMeasure.dirac (1 : Multiplicative ℤ)) := by
  classical
  rw [isBesicovitchAlmostPeriodicMeasure_iff]
  intro φ
  have hconv : measureConvolution (RadonComplexMeasure.dirac (1 : Multiplicative ℤ)) φ =
      fun t ↦ φ t := by
    ext t
    rw [measureConvolution_apply, RadonComplexMeasure.integralC_dirac, leftShiftCc_apply,
      reflectCc_apply, mul_one, inv_inv]
  rw [hconv, isBesicovitchAlmostPeriodic_iff]
  refine ⟨φ.continuous.aestronglyMeasurable,
    ⟨‖φ.toBoundedContinuousFunction‖, fun t ↦ φ.toBoundedContinuousFunction.norm_coe_le_norm t⟩,
    fun ε hε ↦ ⟨0, zero_mem (PontryaginDual.trigPolySubalg (Multiplicative ℤ)), ?_⟩⟩
  rw [sub_zero]
  have hfin : (tsupport (φ : Multiplicative ℤ → ℂ)).Finite :=
    φ.hasCompactSupport.finite_of_discrete
  let S : Finset (Multiplicative ℤ) := hfin.toFinset
  have hS_int : IntegrableOn (fun t ↦ ‖φ t‖ ^ 2) (S : Set (Multiplicative ℤ)) Measure.count := by
    have _ : Fact (Measure.count (S : Set (Multiplicative ℤ)) < ⊤) := ⟨by simp⟩
    refine Integrable.of_bound (φ.continuous.norm.pow 2).aestronglyMeasurable
      (‖φ.toBoundedContinuousFunction‖ ^ 2) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (φ.toBoundedContinuousFunction.norm_coe_le_norm t) 2
  have hSc_int : IntegrableOn (fun t ↦ ‖φ t‖ ^ 2) (S : Set (Multiplicative ℤ))ᶜ
      Measure.count := by
    refine (integrableOn_zero (μ := Measure.count) (s := (S : Set (Multiplicative ℤ))ᶜ)).congr_fun
      (fun t ht ↦ ?_) (MeasurableSet.compl trivial)
    have ht_not : t ∉ tsupport (φ : Multiplicative ℤ → ℂ) := by simpa [S] using ht
    simp [image_eq_zero_of_notMem_tsupport ht_not]
  have hint_all : Integrable (fun t ↦ ‖φ t‖ ^ 2) Measure.count :=
    integrableOn_univ.mp ((union_compl_self (S : Set (Multiplicative ℤ))) ▸ hS_int.union hSc_int)
  let B : ℝ := ∫ t, ‖φ t‖ ^ 2 ∂Measure.count
  have hint_le : ∀ n : ℕ, ∫ t in intSymmIccSeq n, ‖φ t‖ ^ 2 ∂Measure.count ≤ B := fun n ↦
    setIntegral_le_integral hint_all (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hinv_real : Tendsto (fun n : ℕ ↦ (Measure.count (intSymmIccSeq n)).toReal⁻¹)
      atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp tendsto_inv_count_intSymmIccSeq
    simp only [Function.comp_def, ENNReal.toReal_zero, ENNReal.toReal_inv] at h
    exact h
  have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt
      ((Measure.count (intSymmIccSeq n)).toReal⁻¹ *
        ∫ t in intSymmIccSeq n, ‖φ t‖ ^ 2 ∂Measure.count)) atTop (𝓝 0) := by
    have hlim_B : Tendsto (fun n : ℕ ↦ Real.sqrt
        ((Measure.count (intSymmIccSeq n)).toReal⁻¹ * B)) atTop (𝓝 0) := by
      have hmul := hinv_real.mul_const B
      rw [zero_mul] at hmul
      have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hmul
      rw [Real.sqrt_zero] at hsq
      exact hsq
    refine squeeze_zero (fun _ ↦ Real.sqrt_nonneg _) (fun n ↦ ?_) hlim_B
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hint_le n)
      (inv_nonneg.mpr ENNReal.toReal_nonneg))
  rw [besicovitchSeminorm_of_bdd Measure.count intSymmIccSeq (h := fun t ↦ φ t)
      ⟨‖φ.toBoundedContinuousFunction‖, fun t ↦ φ.toBoundedContinuousFunction.norm_coe_le_norm t⟩,
    hlim.limsup_eq]
  exact hε.le

end IntWitnesses

end Witnesses

end MeasureTheory
