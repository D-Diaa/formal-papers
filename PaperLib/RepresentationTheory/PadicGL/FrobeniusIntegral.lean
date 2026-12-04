/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.PadicGL.FrobeniusReciprocity

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Connected.Clopen

/-!
# Unimodular Frobenius Reciprocity Quotient-Measure Integral Formula

This module proves the (under standard Lean axioms) quotient-measure integration formula for compact
smooth induction
$\mathrm{c\text{-}Ind}_K^S(\tau)$ on closed unimodular subgroups $K \le S \le \mathrm{GL}_r(F)$
over a non-Archimedean local field $F$:

* `PadicGL.integrable_frobeniusQuotientIntegrand`: integrability of
  `PadicGL.frobeniusQuotientIntegrand K lam f` against any locally finite Borel measure on
  $K \backslash S$.
* `PadicGL.frobeniusQuotientIntertwining`: the $S$-invariant linear form obtained by integrating
  `frobeniusQuotientIntegrand` against a right-$S$-invariant Borel quotient measure $\nu$.
* `PadicGL.unimodular_frobenius_integral_formula`: Riesz--Markov--Kakutani existence of a
  right-$S$-invariant Borel quotient measure $\nu$ on $K \backslash S$ and proof that integration
  against any such $\nu$ defines a $\mathbb{C}$-linear isomorphism
  $\mathrm{Hom}_K(\tau, \mathbf{1}) \simeq_{\mathbb{C}}
  \mathrm{Hom}_S(\mathrm{c\text{-}Ind}_K^S(\tau), \mathbf{1})$.
-/

@[expose] public section

open MeasureTheory Filter Topology ValuativeRel
open scoped NNReal ENNReal Pointwise CompactlySupported

namespace PadicGL

open scoped PaperLib.ZelevinskyLanglands

universe u v

/-! ### Section 4: Unimodular Frobenius reciprocity integral formula -/

section UnimodularQuotientIntegral

/-- Integrability of `frobeniusQuotientIntegrand K lam f` against any locally finite Borel measure
on the right-coset space $K \backslash S$ (for a closed subgroup $K \le S$). -/
lemma integrable_frobeniusQuotientIntegrand {S W : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [AddCommGroup W] [Module ℂ W] {K : Subgroup S}
    (hK : IsClosed (K : Set S))
    [MeasurableSpace (Quotient (QuotientGroup.rightRel K))]
    [BorelSpace (Quotient (QuotientGroup.rightRel K))]
    {τ : Representation ℂ K W} (lam : Representation.IntertwiningMap τ (charRep (1 : K →* ℂ)))
    (f : Representation.compactSmoothIndSubmodule K τ)
    (ν : Measure (Quotient (QuotientGroup.rightRel K))) [IsLocallyFiniteMeasure ν] :
    Integrable (frobeniusQuotientIntegrand K lam f) ν := by
  have _ : T2Space (Quotient (QuotientGroup.rightRel K)) := t2Space_rightRel hK
  let π : S → Quotient (QuotientGroup.rightRel K) := Quotient.mk (QuotientGroup.rightRel K)
  have hπ_open : IsOpenMap π := isOpenMap_rightRel_mk K
  obtain ⟨⟨_, Uf, hRf⟩, C, hC, hsupp⟩ := Representation.mem_compactSmoothIndSubmodule_iff.mp f.2
  have hcont : Continuous (frobeniusQuotientIntegrand K lam f) := by
    rw [continuous_iff_continuousAt]; intro q
    induction q using Quotient.inductionOn with | h s =>
    have hnhds : π '' ((fun u : S ↦ s * u) '' (Uf : Set S)) ∈ 𝓝 (π s) :=
      (hπ_open _ ((Homeomorph.mulLeft s).isOpenMap _ Uf.isOpen)).mem_nhds
        ⟨s, ⟨1, Uf.one_mem, mul_one s⟩, rfl⟩
    refine (continuousAt_const (y := lam ((f : S → W) s))).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun q' hq' ↦ ?_)
    rcases hq' with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    change lam ((f : S → W) (s * u)) = lam ((f : S → W) s)
    rw [hRf u hu s]
  have hcsupp : HasCompactSupport (frobeniusQuotientIntegrand K lam f) :=
    HasCompactSupport.of_support_subset_isCompact (hC.image continuous_quotient_mk') fun q hq ↦ by
      induction q using Quotient.inductionOn with | h s =>
      have hsf : s ∈ Function.support (f : S → W) := fun h0 ↦ hq (by
        change lam ((f : S → W) s) = 0; rw [h0, map_zero])
      rcases Set.mem_mul.mp (hsupp hsf) with ⟨k, hk, c, hc, rfl⟩
      exact ⟨c, hc, Quotient.sound (QuotientGroup.rightRel_apply.mpr <| by
        rw [show k * c * c⁻¹ = k by group]; exact hk)⟩
  exact hcont.integrable_of_hasCompactSupport hcsupp

/-- Integration of `frobeniusQuotientIntegrand K lam f` against a right-$S$-invariant Borel
quotient measure $\nu$ on $K \backslash S$, viewed as an $S$-intertwining map
$\mathrm{c\text{-}Ind}_K^S(\tau) \to \mathbf{1}$. -/
noncomputable def frobeniusQuotientIntertwining {S W : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [AddCommGroup W] [Module ℂ W] (K : Subgroup S)
    (hK : IsClosed (K : Set S))
    [MeasurableSpace (Quotient (QuotientGroup.rightRel K))]
    [BorelSpace (Quotient (QuotientGroup.rightRel K))]
    (ν : Measure (Quotient (QuotientGroup.rightRel K))) [IsLocallyFiniteMeasure ν]
    (hν_right : ∀ g : S, Measure.map (ContRepresentation.rightCosetMul K g) ν = ν)
    {τ : Representation ℂ K W} (lam : Representation.IntertwiningMap τ (charRep (1 : K →* ℂ))) :
    Representation.IntertwiningMap (Representation.compactSmoothInd K τ) (charRep (1 : S →* ℂ)) :=
  { toLinearMap :=
      { toFun f := ∫ q, frobeniusQuotientIntegrand K lam f q ∂ν
        map_add' f₁ f₂ := by
          have hrew : frobeniusQuotientIntegrand K lam (f₁ + f₂) =
              fun q ↦ frobeniusQuotientIntegrand K lam f₁ q +
                frobeniusQuotientIntegrand K lam f₂ q := by
            funext q; induction q using Quotient.inductionOn with | h s =>
            change lam ((f₁ : S → W) s + (f₂ : S → W) s) = _
            rw [map_add]; rfl
          rw [hrew, integral_add (integrable_frobeniusQuotientIntegrand hK lam f₁ ν)
            (integrable_frobeniusQuotientIntegrand hK lam f₂ ν)]
        map_smul' c f := by
          have hrew : frobeniusQuotientIntegrand K lam (c • f) =
              fun q ↦ c * frobeniusQuotientIntegrand K lam f q := by
            funext q; induction q using Quotient.inductionOn with | h s =>
            change lam (c • (f : S → W) s) = c * lam ((f : S → W) s)
            rw [map_smul, smul_eq_mul]
          rw [hrew, integral_const_mul]; rfl }
    isIntertwining' g := LinearMap.ext fun f ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, charRep_apply,
        MonoidHom.one_apply, one_mul]
      have hrew : frobeniusQuotientIntegrand K lam (Representation.compactSmoothInd K τ g f) =
          fun q ↦ frobeniusQuotientIntegrand K lam f (ContRepresentation.rightCosetMul K g q) := by
        funext q; induction q using Quotient.inductionOn with | h s => rfl
      have hmeas : Measurable (ContRepresentation.rightCosetMul K g) :=
        (ContRepresentation.rightCosetHomeomorph K g).continuous.measurable
      rw [hrew, ← integral_map hmeas.aemeasurable
        (by
          rw [hν_right g]
          exact (integrable_frobeniusQuotientIntegrand hK lam f ν).aestronglyMeasurable),
        hν_right g] }

/-- Evaluating `frobeniusQuotientIntertwining` on an elementary section at $1$. -/
private lemma frobeniusQuotientIntertwining_elemSection {S W : Type*} [Group S]
    [TopologicalSpace S] [IsTopologicalGroup S] [AddCommGroup W] [Module ℂ W] (K : Subgroup S)
    (hK : IsClosed (K : Set S))
    [MeasurableSpace (Quotient (QuotientGroup.rightRel K))]
    [BorelSpace (Quotient (QuotientGroup.rightRel K))]
    (ν : Measure (Quotient (QuotientGroup.rightRel K))) [IsLocallyFiniteMeasure ν]
    (hν_right : ∀ g : S, Measure.map (ContRepresentation.rightCosetMul K g) ν = ν)
    {τ : Representation ℂ K W} (lam : Representation.IntertwiningMap τ (charRep (1 : K →* ℂ)))
    (U : OpenSubgroup S) (hU_comp : IsCompact (U : Set S)) (w : W)
    (hw : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) → τ k w = w) :
    frobeniusQuotientIntertwining K hK ν hν_right lam (elemSection K τ 1 U hU_comp w hw) =
      (ν.real ((Quotient.mk (QuotientGroup.rightRel K)) '' (U : Set S)) : ℂ) * lam w := by
  let π : S → Quotient (QuotientGroup.rightRel K) := Quotient.mk (QuotientGroup.rightRel K)
  change ∫ q, frobeniusQuotientIntegrand K lam (elemSection K τ 1 U hU_comp w hw) q ∂ν = _
  have hrew : frobeniusQuotientIntegrand K lam (elemSection K τ 1 U hU_comp w hw) =
      (π '' (U : Set S)).indicator (fun _ ↦ lam w) := by
    funext q; induction q using Quotient.inductionOn with | h s =>
    by_cases hq : π s ∈ π '' (U : Set S)
    · rw [Set.indicator_of_mem hq]
      rcases hq with ⟨u, huU, hπu⟩
      have hrel : s * u⁻¹ ∈ K := QuotientGroup.rightRel_apply.mp (Quotient.exact hπu)
      let k : K := ⟨s * u⁻¹, hrel⟩
      have hs_eq : s = (k : S) * (1 : S) * (⟨u, huU⟩ : U).1 := by
        change s = (s * u⁻¹) * 1 * u; group
      change lam ((elemSection K τ 1 U hU_comp w hw : S → W) s) = lam w
      rw [hs_eq, elemSection_apply_mul]
      have hlam := Representation.IntertwiningMap.isIntertwining
        τ (charRep (1 : K →* ℂ)) lam k w
      simpa using hlam
    · rw [Set.indicator_of_notMem hq]
      change lam ((elemSection K τ 1 U hU_comp w hw : S → W) s) = 0
      have hnot : ¬ ∃ (k : K) (u : U), (k : S) * (1 : S) * (u : S) = s := by
        rintro ⟨k, u, rfl⟩
        refine hq ⟨u.1, u.2, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
        rw [show (k : S) * 1 * (u : S) * (u : S)⁻¹ = (k : S) by group]; exact k.2
      rw [elemSection_apply_of_notMem _ _ _ _ _ _ _ hnot, map_zero]
  rw [hrew, integral_indicator ((isOpenMap_rightRel_mk K) _ U.isOpen).measurableSet,
    setIntegral_const, Complex.real_smul]

/-- **Unimodular Frobenius reciprocity integral formula**: for closed unimodular subgroups
$K \le S \le \mathrm{GL}_r(F)$ and a smooth representation $\tau$ of $K$, there exists a
right-$S$-invariant Borel quotient measure on $K \backslash S$, and for every such measure $\nu$,
integration against $\nu$ realizes
$\mathrm{Hom}_K(\tau, \mathbf{1}) \simeq_{\mathbb{C}}
\mathrm{Hom}_S(\mathrm{c\text{-}Ind}_K^S(\tau), \mathbf{1})$. -/
theorem unimodular_frobenius_integral_formula {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {r : ℕ}
    (S : Subgroup (GL (Fin r) F)) (hS_closed : IsClosed (S : Set (GL (Fin r) F)))
    (hS_uni : let _ : LocallyCompactSpace S := hS_closed.locallyCompactSpace
      MeasureTheory.IsUnimodularGroup S)
    (K : Subgroup S) (hK_closed : IsClosed (K : Set S))
    (hK_uni : let _ : LocallyCompactSpace S := hS_closed.locallyCompactSpace
      let _ : LocallyCompactSpace K := hK_closed.locallyCompactSpace
      MeasureTheory.IsUnimodularGroup K)
    [MeasurableSpace (Quotient (QuotientGroup.rightRel K))]
    [BorelSpace (Quotient (QuotientGroup.rightRel K))]
    {W : Type v} [AddCommGroup W] [Module ℂ W] {τ : Representation ℂ K W} (hτ : τ.IsSmooth) :
    (∃ ν : Measure (Quotient (QuotientGroup.rightRel K)),
      ContRepresentation.HasRightInvariantQuotientMeasure K ν) ∧
    ∀ (ν : Measure (Quotient (QuotientGroup.rightRel K))),
      ContRepresentation.HasRightInvariantQuotientMeasure K ν →
      (∀ (lam : Representation.IntertwiningMap τ (charRep (1 : K →* ℂ)))
        (f : Representation.compactSmoothIndSubmodule K τ),
        Integrable (frobeniusQuotientIntegrand K lam f) ν) ∧
      ∃ Φ : Representation.IntertwiningMap τ (charRep (1 : K →* ℂ)) ≃ₗ[ℂ]
        Representation.IntertwiningMap (Representation.compactSmoothInd K τ)
          (charRep (1 : S →* ℂ)),
        ∀ (lam : Representation.IntertwiningMap τ (charRep (1 : K →* ℂ)))
          (f : Representation.compactSmoothIndSubmodule K τ),
          Φ lam f = ∫ q, frobeniusQuotientIntegrand K lam f q ∂ν := by
  classical
  have _ : LocallyCompactSpace S := hS_closed.locallyCompactSpace
  have _ : SecondCountableTopology S := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : LocallyCompactSpace K := hK_closed.locallyCompactSpace
  have _ : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let Q := Quotient (QuotientGroup.rightRel K)
  let π : S → Q := Quotient.mk (QuotientGroup.rightRel K)
  have hπ_open : IsOpenMap π := isOpenMap_rightRel_mk K
  have _ : T2Space Q := t2Space_rightRel hK_closed
  have _ : LocallyCompactSpace Q :=
    IsOpenQuotientMap.locallyCompactSpace ⟨Quotient.mk_surjective, continuous_quotient_mk', hπ_open⟩
  have _ : TotallyDisconnectedSpace S := inferInstance
  have hex_ν : ∃ ν : Measure Q, ContRepresentation.HasRightInvariantQuotientMeasure K ν := by
    let _ : MeasurableSpace S := borel S; let _ : MeasurableSpace K := borel K
    have _ : BorelSpace S := ⟨rfl⟩; have _ : BorelSpace K := ⟨rfl⟩
    let μS : Measure S := Measure.haar; let μK : Measure K := Measure.haar
    have _ : μS.IsHaarMeasure := inferInstance; have _ : μS.Regular := inferInstance
    have _ : μK.IsHaarMeasure := inferInstance; have _ : μK.Regular := inferInstance
    have _ : SFinite μS := inferInstance; have _ : SFinite μK := inferInstance
    have hμS_right : ∀ (f : S → ℝ) (g : S),
        ∫ x : S, f (x * g) ∂μS = ∫ x : S, f x ∂μS := fun f g ↦ by
      rw [TauCeti.integral_mul_right_eq_modularCharacter_smul_of_regular (μ := μS) f g, hS_uni g]
      simp
    have hμK_right : ∀ (f : K → ℝ) (k : K),
        ∫ x : K, f (x * k) ∂μK = ∫ x : K, f x ∂μK := fun f k ↦ by
      rw [TauCeti.integral_mul_right_eq_modularCharacter_smul_of_regular (μ := μK) f k, hK_uni k]
      simp
    have hex_qcutoff : ∀ (Cq : Set Q), IsCompact Cq →
        ∃ (β : S → ℝ), Continuous β ∧ HasCompactSupport β ∧ (∀ s, 0 ≤ β s) ∧
          ∀ s : S, π s ∈ Cq → ∫ k : K, β ((k : S) * s) ∂μK = 1 := by
      intro Cq hCq
      obtain ⟨U₀, hU₀_cs, _⟩ :=
        TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
          (G := S) Filter.univ_mem
      have hU₀_comp : IsCompact (U₀ : Set S) := isCompact_iff_compactSpace.mpr hU₀_cs
      obtain ⟨t, ht⟩ := hCq.elim_finite_subcover
        (fun x : S ↦ π '' ((fun u : S ↦ x * u) '' (U₀ : Set S)))
        (fun x ↦ hπ_open _ ((Homeomorph.mulLeft x).isOpenMap _ U₀.isOpen))
        fun q _ ↦ Quotient.inductionOn q fun x ↦
          Set.mem_iUnion.mpr ⟨x, x, ⟨1, U₀.one_mem, mul_one x⟩, rfl⟩
      let C : Set S := ⋃ x ∈ t, (fun u : S ↦ x * u) '' (U₀ : Set S)
      have hC_comp : IsCompact C :=
        t.isCompact_biUnion fun x _ ↦ hU₀_comp.image (continuous_const_mul x)
      obtain ⟨β, hβ_c, hβ_s, hβ_nn, hβ_one⟩ := exists_modular_bruhat_cutoff hK_closed hC_comp
      refine ⟨β, hβ_c, hβ_s, hβ_nn, fun s hsCq ↦ ?_⟩
      rcases Set.mem_iUnion₂.mp (ht hsCq) with ⟨x, hxt, y, hy, hπy⟩
      have hrel : s * y⁻¹ ∈ K := QuotientGroup.rightRel_apply.mp (Quotient.exact hπy)
      have hsKC : s ∈ (K : Set S) * C :=
        Set.mem_mul.mpr ⟨s * y⁻¹, hrel, y, Set.mem_iUnion₂.mpr ⟨x, hxt, hy⟩,
          inv_mul_cancel_right s y⟩
      exact (integral_congr_ae (Filter.Eventually.of_forall fun k ↦ by
        rw [hK_uni k]; simp)).symm.trans (hβ_one s hsKC)
    have hq_vanish : ∀ (h : S → ℝ) (hh_cont : Continuous h) (hh_supp : HasCompactSupport h)
        (φ : C_c(Q, ℝ)),
        (∀ s : S, π s ∈ Function.support φ → ∫ k : K, h ((k : S) * s) ∂μK = 0) →
        ∫ s : S, h s * φ (π s) ∂μS = 0 := by
      intro h hh_cont hh_supp φ hzero
      have hc0 : ∫ s : S, (h s : ℂ) * (φ (π s) : ℂ) ∂μS = 0 := by
        refine modular_bruhat_integral_eq_zero hK_closed hh_cont hh_supp
          (Complex.continuous_ofReal.comp (φ.continuous.comp continuous_quotient_mk'))
          (fun k s ↦ ?_) (fun s hs ↦ ?_)
        · rw [hK_uni k, NNReal.coe_one, Complex.ofReal_one, one_mul]
          have hπeq : π ((k : S) * s) = π s :=
            Quotient.sound (QuotientGroup.rightRel_apply.mpr <| by
            rw [show s * ((k : S) * s)⁻¹ = (k : S)⁻¹ by group]; exact K.inv_mem k.2)
          rw [hπeq]
        · have hs' : π s ∈ Function.support φ := fun h0 ↦ hs (by simp [h0])
          exact (integral_congr_ae (Filter.Eventually.of_forall fun k ↦ by
            rw [hK_uni k]; simp)).trans (hzero s hs')
      have hcast : ∫ s : S, (h s : ℂ) * (φ (π s) : ℂ) ∂μS =
          ((∫ s : S, h s * φ (π s) ∂μS : ℝ) : ℂ) := by
        have hrw : (fun s : S ↦ (h s : ℂ) * (φ (π s) : ℂ)) =
            (fun s : S ↦ ((h s * φ (π s) : ℝ) : ℂ)) := funext fun _ ↦ (Complex.ofReal_mul _ _).symm
        rw [hrw, integral_complex_ofReal]
      exact Complex.ofReal_eq_zero.mp (hcast ▸ hc0)
    let Λfun (φ : C_c(Q, ℝ)) : ℝ :=
      let h := hex_qcutoff (tsupport φ) φ.hasCompactSupport
      ∫ s : S, h.choose s * φ (π s) ∂μS
    have hΛ_eval : ∀ (φ : C_c(Q, ℝ)) (h : S → ℝ) (hh_cont : Continuous h)
        (hh_supp : HasCompactSupport h),
        (∀ s : S, π s ∈ Function.support φ → ∫ k : K, h ((k : S) * s) ∂μK = 1) →
        Λfun φ = ∫ s : S, h s * φ (π s) ∂μS := by
      intro φ h hh_cont hh_supp hone
      let hc := hex_qcutoff (tsupport φ) φ.hasCompactSupport
      let h₀ := hc.choose
      have hh₀_cont := hc.choose_spec.1
      have hh₀_supp := hc.choose_spec.2.1
      have hh₀_one := hc.choose_spec.2.2.2
      have hint : ∀ g : S → ℝ, Continuous g → HasCompactSupport g →
          Integrable (fun s : S ↦ g s * φ (π s)) μS := fun g hgc hgs ↦
        (hgc.mul (φ.continuous.comp continuous_quotient_mk')).integrable_of_hasCompactSupport
          hgs.mul_right
      have hdiff0 : ∫ s : S, (h₀ - h) s * φ (π s) ∂μS = 0 := by
        refine hq_vanish (h₀ - h) (hh₀_cont.sub hh_cont) (hh₀_supp.sub hh_supp) φ fun s hs ↦ ?_
        have hintk : ∀ g : S → ℝ, Continuous g → HasCompactSupport g →
            Integrable (fun k : K ↦ g ((k : S) * s)) μK := fun g hgc hgs ↦
          (hgc.comp
            (continuous_subtype_val.mul continuous_const)).integrable_of_hasCompactSupport <|
            HasCompactSupport.of_support_subset_isCompact
              (hK_closed.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
                ((Homeomorph.mulRight s).isCompact_preimage.mpr hgs)) fun k hk ↦
              subset_tsupport g hk
        have hsub_eq : (fun k : K ↦ (h₀ - h) ((k : S) * s)) =
            (fun k : K ↦ h₀ ((k : S) * s) - h ((k : S) * s)) := funext fun _ ↦ rfl
        rw [hsub_eq, integral_sub (hintk h₀ hh₀_cont hh₀_supp) (hintk h hh_cont hh_supp),
          hh₀_one s (subset_tsupport _ hs), hone s hs, sub_self]
      have hsub_s : (fun s : S ↦ (h₀ - h) s * φ (π s)) =
          (fun s : S ↦ h₀ s * φ (π s) - h s * φ (π s)) := funext fun _ ↦ by simp [sub_mul]
      rw [hsub_s, integral_sub (hint h₀ hh₀_cont hh₀_supp) (hint h hh_cont hh_supp)] at hdiff0
      exact sub_eq_zero.mp hdiff0
    let Λ : C_c(Q, ℝ) →ₚ[ℝ] ℝ :=
      { toFun := Λfun
        map_add' φ₁ φ₂ := by
          obtain ⟨h, hhc, hhs, _, hone⟩ := hex_qcutoff (tsupport φ₁ ∪ tsupport φ₂)
            (φ₁.hasCompactSupport.union φ₂.hasCompactSupport)
          have h1 : ∀ s, π s ∈ Function.support φ₁ → ∫ k : K, h ((k : S) * s) ∂μK = 1 :=
            fun s hs ↦ hone s (Or.inl (subset_tsupport _ hs))
          have h2 : ∀ s, π s ∈ Function.support φ₂ → ∫ k : K, h ((k : S) * s) ∂μK = 1 :=
            fun s hs ↦ hone s (Or.inr (subset_tsupport _ hs))
          have h12 : ∀ s, π s ∈ Function.support (φ₁ + φ₂) → ∫ k : K, h ((k : S) * s) ∂μK = 1 :=
            fun s hs ↦ (Function.support_add _ _ hs).elim (h1 s) (h2 s)
          rw [hΛ_eval (φ₁ + φ₂) h hhc hhs h12, hΛ_eval φ₁ h hhc hhs h1, hΛ_eval φ₂ h hhc hhs h2]
          have hint : ∀ φ : C_c(Q, ℝ), Integrable (fun s : S ↦ h s * φ (π s)) μS := fun φ ↦
            (hhc.mul (φ.continuous.comp continuous_quotient_mk')).integrable_of_hasCompactSupport
              hhs.mul_right
          have hrew : (fun s : S ↦ h s * (φ₁ + φ₂) (π s)) =
              (fun s : S ↦ h s * φ₁ (π s) + h s * φ₂ (π s)) := funext fun s ↦ by
            change h s * (φ₁ (π s) + φ₂ (π s)) = _; ring
          rw [hrew, integral_add (hint φ₁) (hint φ₂)]
        map_smul' c φ := by
          obtain ⟨h, hhc, hhs, _, hone⟩ := hex_qcutoff (tsupport φ) φ.hasCompactSupport
          have h1 : ∀ s, π s ∈ Function.support φ → ∫ k : K, h ((k : S) * s) ∂μK = 1 :=
            fun s hs ↦ hone s (subset_tsupport _ hs)
          have hc : ∀ s, π s ∈ Function.support (c • φ) → ∫ k : K, h ((k : S) * s) ∂μK = 1 :=
            fun s hs ↦ h1 s fun h0 ↦ hs (by change c * φ (π s) = 0; rw [h0, mul_zero])
          rw [hΛ_eval (c • φ) h hhc hhs hc, hΛ_eval φ h hhc hhs h1, RingHom.id_apply, smul_eq_mul,
            ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
          change h s * (c * φ (π s)) = c * (h s * φ (π s)); ring
        monotone' φ₁ φ₂ hle := by
          obtain ⟨h, hhc, hhs, hnn, hone⟩ := hex_qcutoff (tsupport φ₁ ∪ tsupport φ₂)
            (φ₁.hasCompactSupport.union φ₂.hasCompactSupport)
          rw [hΛ_eval φ₁ h hhc hhs (fun s hs ↦ hone s (Or.inl (subset_tsupport _ hs))),
            hΛ_eval φ₂ h hhc hhs (fun s hs ↦ hone s (Or.inr (subset_tsupport _ hs)))]
          have hint : ∀ φ : C_c(Q, ℝ), Integrable (fun s : S ↦ h s * φ (π s)) μS := fun φ ↦
            (hhc.mul (φ.continuous.comp continuous_quotient_mk')).integrable_of_hasCompactSupport
              hhs.mul_right
          exact integral_mono (hint φ₁) (hint φ₂) fun s ↦
            mul_le_mul_of_nonneg_left (hle (π s)) (hnn s) }
    let ν : Measure Q := RealRMK.rieszMeasure Λ
    have _ : ν.Regular := RealRMK.regular_rieszMeasure Λ
    refine ⟨ν, ?_, inferInstance, fun g ↦ ?_⟩
    · obtain ⟨U₀, hU₀_cs, _⟩ :=
        TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
          (G := S) Filter.univ_mem
      have hU₀_comp : IsCompact (U₀ : Set S) := isCompact_iff_compactSpace.mpr hU₀_cs
      let Q₀ : Set Q := π '' (U₀ : Set S)
      have hQ₀_open : IsOpen Q₀ := hπ_open _ U₀.isOpen
      have hQ₀_comp : IsCompact Q₀ := hU₀_comp.image continuous_quotient_mk'
      let φ₀ : C_c(Q, ℝ) :=
        ⟨⟨Q₀.indicator (fun _ ↦ (1 : ℝ)),
          continuous_indicator_const_of_isClopen ⟨hQ₀_comp.isClosed, hQ₀_open⟩ (1 : ℝ)⟩,
          HasCompactSupport.of_support_subset_isCompact hQ₀_comp fun q hq ↦ by
            by_contra hnot; exact hq (by
              change Q₀.indicator (fun _ ↦ (1 : ℝ)) q = 0
              exact Set.indicator_of_notMem hnot _)⟩
      intro hν0
      have hint0 : ∫ q, φ₀ q ∂ν = 0 := by rw [hν0]; simp
      rw [RealRMK.integral_rieszMeasure] at hint0
      have hKU₀_info := subgroup_inter_open_compact_measure hK_closed U₀ hU₀_comp
      let c₀ : ℝ := (μK.real ((Subtype.val : K → S) ⁻¹' (U₀ : Set S)))⁻¹
      let h₀ : S → ℝ := (U₀ : Set S).indicator (fun _ ↦ c₀)
      have hh₀_cont : Continuous h₀ :=
        continuous_indicator_const_of_isClopen ⟨hU₀_comp.isClosed, U₀.isOpen⟩ c₀
      have hh₀_supp : HasCompactSupport h₀ :=
        HasCompactSupport.of_support_subset_isCompact hU₀_comp fun s hs ↦ by
          by_contra hnot; exact hs (Set.indicator_of_notMem hnot _)
      have hh₀_one : ∀ s : S, π s ∈ Function.support φ₀ → ∫ k : K, h₀ ((k : S) * s) ∂μK = 1 := by
        intro s hs
        have hπs : π s ∈ Q₀ := by
          by_contra hnot
          have h0 : φ₀ (π s) = 0 := by
            change Q₀.indicator (fun _ ↦ (1 : ℝ)) (π s) = 0
            exact Set.indicator_of_notMem hnot _
          exact hs h0
        rcases hπs with ⟨u, huU₀, hπu⟩
        have hrel : s * u⁻¹ ∈ K := QuotientGroup.rightRel_apply.mp (Quotient.exact hπu)
        let k₀ : K := ⟨s * u⁻¹, hrel⟩
        rw [← hμK_right (fun k : K ↦ h₀ ((k : S) * s)) k₀⁻¹]
        have hrew : ∀ k : K, h₀ (((k * k₀⁻¹ : K) : S) * s) =
            ((Subtype.val : K → S) ⁻¹' (U₀ : Set S)).indicator (fun _ ↦ c₀) k := fun k ↦ by
          have hmul : ((k * k₀⁻¹ : K) : S) * s = (k : S) * u := by
            change ((k : S) * (s * u⁻¹)⁻¹) * s = (k : S) * u; group
          rw [hmul]
          have hiff : (k : S) * u ∈ (U₀ : Set S) ↔ (k : S) ∈ (U₀ : Set S) :=
            ⟨fun h ↦ by simpa using U₀.mul_mem h (U₀.inv_mem huU₀), fun h ↦ U₀.mul_mem h huU₀⟩
          by_cases hk : (k : S) ∈ (U₀ : Set S)
          · have hk' : k ∈ (Subtype.val : K → S) ⁻¹' (U₀ : Set S) := hk
            rw [show h₀ ((k : S) * u) = c₀ from Set.indicator_of_mem (hiff.mpr hk) _,
              Set.indicator_of_mem hk']
          · have hk' : k ∉ (Subtype.val : K → S) ⁻¹' (U₀ : Set S) := hk
            rw [show h₀ ((k : S) * u) = 0 from Set.indicator_of_notMem (mt hiff.mp hk) _,
              Set.indicator_of_notMem hk']
        simp_rw [hrew, integral_indicator hKU₀_info.1.measurableSet, setIntegral_const, smul_eq_mul]
        exact mul_inv_cancel₀ hKU₀_info.2.2.ne'
      change Λfun φ₀ = 0 at hint0
      rw [hΛ_eval φ₀ h₀ hh₀_cont hh₀_supp hh₀_one] at hint0
      have hrew : ∀ s : S, h₀ s * φ₀ (π s) = (U₀ : Set S).indicator (fun _ ↦ c₀) s := fun s ↦ by
        by_cases hs : s ∈ (U₀ : Set S)
        · have hπs : π s ∈ Q₀ := ⟨s, hs, rfl⟩
          have h1 : φ₀ (π s) = 1 := by
            change Q₀.indicator (fun _ ↦ (1 : ℝ)) (π s) = 1
            exact Set.indicator_of_mem hπs _
          have h2 : h₀ s = c₀ := Set.indicator_of_mem hs _
          rw [h1, h2, mul_one, Set.indicator_of_mem hs]
        · have h2 : h₀ s = 0 := Set.indicator_of_notMem hs _
          rw [h2, zero_mul, Set.indicator_of_notMem hs]
      simp_rw [hrew, integral_indicator U₀.isOpen.measurableSet, setIntegral_const,
        smul_eq_mul] at hint0
      have hU₀_pos : (0 : ℝ) < μS.real (U₀ : Set S) :=
        ENNReal.toReal_pos (U₀.isOpen.measure_pos μS ⟨1, U₀.one_mem⟩).ne' hU₀_comp.measure_lt_top.ne
      exact (mul_pos hU₀_pos (inv_pos.mpr hKU₀_info.2.2)).ne' hint0
    · have _ : (Measure.map (ContRepresentation.rightCosetMul K g) ν).Regular :=
        Measure.Regular.map (ContRepresentation.rightCosetHomeomorph K g)
      have hmeas : Measurable (ContRepresentation.rightCosetMul K g) :=
        (ContRepresentation.rightCosetHomeomorph K g).continuous.measurable
      refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
      have hmap := integral_map (μ := ν) (f := fun q ↦ φ q) hmeas.aemeasurable
        φ.continuous.aestronglyMeasurable
      rw [hmap]
      let φg : C_c(Q, ℝ) :=
        ⟨⟨fun q ↦ φ (ContRepresentation.rightCosetMul K g q),
          φ.continuous.comp (ContRepresentation.rightCosetHomeomorph K g).continuous⟩,
          φ.hasCompactSupport.comp_homeomorph (ContRepresentation.rightCosetHomeomorph K g)⟩
      change ∫ q, φg q ∂ν = ∫ q, φ q ∂ν
      rw [RealRMK.integral_rieszMeasure, RealRMK.integral_rieszMeasure]
      obtain ⟨h, hhc, hhs, _, hone⟩ := hex_qcutoff (tsupport φ) φ.hasCompactSupport
      let hg : S → ℝ := fun s ↦ h (s * g)
      have hhgc : Continuous hg := hhc.comp (continuous_mul_const g)
      have hhgs : HasCompactSupport hg := hhs.comp_homeomorph (Homeomorph.mulRight g)
      have hone_g : ∀ s : S, π s ∈ Function.support φg → ∫ k : K, hg ((k : S) * s) ∂μK = 1 :=
        fun s hs ↦ by simpa only [hg, mul_assoc] using hone (s * g) (subset_tsupport φ hs)
      change Λfun φg = Λfun φ
      rw [hΛ_eval φg hg hhgc hhgs hone_g,
        hΛ_eval φ h hhc hhs (fun s hs ↦ hone s (subset_tsupport _ hs))]
      exact hμS_right (fun s : S ↦ h s * φ (π s)) g
  -- Step 2: For any right-S-invariant quotient measure ν, prove integrability + isomorphism
  refine ⟨hex_ν, fun ν hν ↦ ?_⟩
  rcases hν with ⟨hν_ne, hν_fin, hν_right⟩
  have hQ_int : ∀ (lam : Representation.IntertwiningMap τ (charRep (1 : K →* ℂ)))
      (f : Representation.compactSmoothIndSubmodule K τ),
      Integrable (frobeniusQuotientIntegrand K lam f) ν :=
    fun lam f ↦ integrable_frobeniusQuotientIntegrand hK_closed lam f ν
  refine ⟨hQ_int, ?_⟩
  have hν_U_pos : ∀ (U : OpenSubgroup S), IsCompact (U : Set S) →
      (0 : ℝ) < ν.real (π '' (U : Set S)) := by
    intro U hU_comp
    have hcomp : IsCompact (π '' (U : Set S)) := hU_comp.image continuous_quotient_mk'
    have hlt : ν (π '' (U : Set S)) < ⊤ := hcomp.measure_lt_top
    have hpos : (0 : ℝ≥0∞) < ν (π '' (U : Set S)) := by
      by_contra hnot
      have h0 : ν (π '' (U : Set S)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
      obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense S
      have _ : Countable D := hD_count.to_subtype
      have hcov : (Set.univ : Set Q) ⊆
          ⋃ d ∈ D, (ContRepresentation.rightCosetMul K d) ⁻¹' (π '' (U : Set S)) := by
        intro q _
        induction q using Quotient.inductionOn with | h s =>
        have hopen : IsOpen ((fun u : S ↦ s⁻¹ * u) '' (U : Set S)) :=
          (Homeomorph.mulLeft s⁻¹).isOpenMap _ U.isOpen
        have hne : ((fun u : S ↦ s⁻¹ * u) '' (U : Set S)).Nonempty :=
          ⟨s⁻¹, 1, U.one_mem, mul_one _⟩
        obtain ⟨d, ⟨u, huU, hdu⟩, hdD⟩ := hD_dense.inter_open_nonempty _ hopen hne
        refine Set.mem_iUnion₂.mpr ⟨d, hdD, ?_⟩
        change π (s * d) ∈ π '' (U : Set S)
        have hsd : s * d = u := by rw [← hdu]; group
        exact ⟨u, huU, by rw [hsd]⟩
      have huniv0 : ν Set.univ = 0 := by
        refine le_antisymm ?_ bot_le
        calc ν Set.univ
            ≤ ν (⋃ d ∈ D, (ContRepresentation.rightCosetMul K d) ⁻¹' (π '' (U : Set S))) :=
              measure_mono hcov
          _ ≤ ∑' d : D, ν ((ContRepresentation.rightCosetMul K d.1) ⁻¹' (π '' (U : Set S))) := by
              rw [Set.biUnion_eq_iUnion]; exact measure_iUnion_le _
          _ = 0 := by
              refine tsum_eq_zero_iff.mpr fun d ↦ ?_
              have hmeas : Measurable (ContRepresentation.rightCosetMul K d.1) :=
                (ContRepresentation.rightCosetHomeomorph K d.1).continuous.measurable
              rw [← Measure.map_apply hmeas (hπ_open _ U.isOpen).measurableSet, hν_right d.1, h0]
      exact hν_ne (Measure.measure_univ_eq_zero.mp huniv0)
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  let Φ_lin : Representation.IntertwiningMap τ (charRep (1 : K →* ℂ)) →ₗ[ℂ]
      Representation.IntertwiningMap (Representation.compactSmoothInd K τ) (charRep (1 : S →* ℂ)) :=
    { toFun := frobeniusQuotientIntertwining K hK_closed ν hν_right
      map_add' lam₁ lam₂ := Representation.IntertwiningMap.ext (LinearMap.ext fun f ↦ by
        have hrew : frobeniusQuotientIntegrand K (lam₁ + lam₂) f =
            fun q ↦ frobeniusQuotientIntegrand K lam₁ f q +
              frobeniusQuotientIntegrand K lam₂ f q := by
          funext q; induction q using Quotient.inductionOn with | h s => rfl
        change ∫ q, frobeniusQuotientIntegrand K (lam₁ + lam₂) f q ∂ν = _
        rw [hrew, integral_add (hQ_int lam₁ f) (hQ_int lam₂ f)]; rfl)
      map_smul' c lam := Representation.IntertwiningMap.ext (LinearMap.ext fun f ↦ by
        have hrew : frobeniusQuotientIntegrand K (c • lam) f =
            fun q ↦ c * frobeniusQuotientIntegrand K lam f q := by
          funext q; induction q using Quotient.inductionOn with | h s => rfl
        change ∫ q, frobeniusQuotientIntegrand K (c • lam) f q ∂ν = _
        rw [hrew, integral_const_mul]; rfl) }
  have hexU := fun w : W ↦ exists_compactOpenSubgroup_fixing_vector (K := K) hτ w
  have hν_refine : ∀ {U U' : OpenSubgroup S} (hsub : (U' : Set S) ⊆ (U : Set S))
      (hU : IsCompact (U : Set S)) (hU' : IsCompact (U' : Set S))
      (L : Representation.IntertwiningMap (Representation.compactSmoothInd K τ)
        (charRep (1 : S →* ℂ)))
      (w : W)
      (hw : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) → τ k w = w)
      (hw' : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U' : Set S) → τ k w = w),
      (ν.real (π '' (U' : Set S)) : ℂ)⁻¹ * L (elemSection K τ 1 U' hU' w hw') =
        (ν.real (π '' (U : Set S)) : ℂ)⁻¹ * L (elemSection K τ 1 U hU w hw) := by
    intro U U' hsub hU hU' L w hw hw'
    obtain ⟨m, n, r, hμS_eq, hμK_eq, hsum⟩ := elemSection_refine_sum hK_closed hsub hU hU' w hw
    have htriv_hw : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) →
        charRep (1 : K →* ℂ) k (1 : ℂ) = 1 := fun _ _ ↦ by simp
    have htriv_hw' : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U' : Set S) →
        charRep (1 : K →* ℂ) k (1 : ℂ) = 1 := fun _ _ ↦ by simp
    obtain ⟨m', n', r', hμS_eq', hμK_eq', hsum'⟩ :=
      elemSection_refine_sum hK_closed (τ := charRep (1 : K →* ℂ)) hsub hU hU' (1 : ℂ) htriv_hw
    let lam1 : Representation.IntertwiningMap (charRep (1 : K →* ℂ)) (charRep (1 : K →* ℂ)) :=
      { toLinearMap := LinearMap.id, isIntertwining' _ := rfl }
    have hL_inv : ∀ (g : S) (φ : Representation.compactSmoothIndSubmodule K τ),
        L (Representation.compactSmoothInd K τ g φ) = L φ := fun g φ ↦ by
      have h := Representation.IntertwiningMap.isIntertwining
        (Representation.compactSmoothInd K τ) (charRep (1 : S →* ℂ)) L g φ
      simp only [charRep_apply, MonoidHom.one_apply, one_mul] at h
      exact h
    have hLsum : (m : ℂ) * L (elemSection K τ 1 U' hU' w hw') =
        (n : ℂ) * L (elemSection K τ 1 U hU w hw) := by
      have h1 := congrArg L hsum
      rw [map_sum, map_smul, smul_eq_mul] at h1
      simp_rw [hL_inv] at h1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    have hν_mn : (m : ℂ) * (ν.real (π '' (U' : Set S)) : ℂ) =
        (n : ℂ) * (ν.real (π '' (U : Set S)) : ℂ) := by
      let _ : MeasurableSpace S := borel S
      let _ : MeasurableSpace K := borel K
      have _ : BorelSpace S := ⟨rfl⟩
      have _ : BorelSpace K := ⟨rfl⟩
      have hU'_pos : (0 : ℝ) < (Measure.haar : Measure S).real (U' : Set S) :=
        ENNReal.toReal_pos (U'.isOpen.measure_pos Measure.haar ⟨1, U'.one_mem⟩).ne'
          hU'.measure_lt_top.ne
      have hKU'_pos := (subgroup_inter_open_compact_measure hK_closed U' hU').2.2
      have hm_eq : m = m' := by
        exact_mod_cast mul_right_cancel₀ hU'_pos.ne' (hμS_eq.symm.trans hμS_eq')
      have hn_eq : n = n' := by
        exact_mod_cast mul_right_cancel₀ hKU'_pos.ne' (hμK_eq.symm.trans hμK_eq')
      let L1 := frobeniusQuotientIntertwining K hK_closed ν hν_right lam1
      have hL1_inv : ∀ (g : S)
          (φ : Representation.compactSmoothIndSubmodule K (charRep (1 : K →* ℂ))),
          L1 (Representation.compactSmoothInd K (charRep (1 : K →* ℂ)) g φ) = L1 φ := fun g φ ↦ by
        have h := Representation.IntertwiningMap.isIntertwining
          (Representation.compactSmoothInd K (charRep (1 : K →* ℂ))) (charRep (1 : S →* ℂ)) L1 g φ
        simp only [charRep_apply, MonoidHom.one_apply, one_mul] at h
        exact h
      have h1 := congrArg L1 hsum'
      rw [map_sum, map_smul, smul_eq_mul] at h1
      simp_rw [hL1_inv] at h1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hL1U' :=
        frobeniusQuotientIntertwining_elemSection K hK_closed ν hν_right lam1 U' hU' 1 htriv_hw'
      have hL1U :=
        frobeniusQuotientIntertwining_elemSection K hK_closed ν hν_right lam1 U hU 1 htriv_hw
      change L1 (elemSection K (charRep (1 : K →* ℂ)) 1 U' hU' 1 htriv_hw') = _ at hL1U'
      change L1 (elemSection K (charRep (1 : K →* ℂ)) 1 U hU 1 htriv_hw) = _ at hL1U
      rw [hL1U', hL1U] at h1
      have hlam1_one : lam1 (1 : ℂ) = 1 := rfl
      rw [hlam1_one, mul_one, mul_one, ← hm_eq, ← hn_eq] at h1
      exact h1
    have hνU_ne : (ν.real (π '' (U : Set S)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hν_U_pos U hU).ne'
    have hνU'_ne : (ν.real (π '' (U' : Set S)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hν_U_pos U' hU').ne'
    have hm_ne : (m : ℂ) ≠ 0 := by
      let _ : MeasurableSpace S := borel S; have _ : BorelSpace S := ⟨rfl⟩
      have hU_pos : (0 : ℝ) < (Measure.haar : Measure S).real (U : Set S) :=
        ENNReal.toReal_pos (U.isOpen.measure_pos Measure.haar ⟨1, U.one_mem⟩).ne'
          hU.measure_lt_top.ne
      have : (m : ℝ) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hμS_eq; linarith
      exact_mod_cast this
    have hmul : (m : ℂ) *
        ((ν.real (π '' (U' : Set S)) : ℂ)⁻¹ * L (elemSection K τ 1 U' hU' w hw')) =
        (m : ℂ) * ((ν.real (π '' (U : Set S)) : ℂ)⁻¹ * L (elemSection K τ 1 U hU w hw)) := by
      have h1 : (ν.real (π '' (U' : Set S)) : ℂ) * ((ν.real (π '' (U : Set S)) : ℂ) *
          ((m : ℂ) * ((ν.real (π '' (U' : Set S)) : ℂ)⁻¹ * L (elemSection K τ 1 U' hU' w hw')))) =
          (ν.real (π '' (U' : Set S)) : ℂ) * ((ν.real (π '' (U : Set S)) : ℂ) *
          ((m : ℂ) * ((ν.real (π '' (U : Set S)) : ℂ)⁻¹ * L (elemSection K τ 1 U hU w hw)))) := by
        have hLHS : (ν.real (π '' (U' : Set S)) : ℂ) * ((ν.real (π '' (U : Set S)) : ℂ) *
            ((m : ℂ) * ((ν.real (π '' (U' : Set S)) : ℂ)⁻¹ * L (elemSection K τ 1 U' hU' w hw')))) =
            (ν.real (π '' (U : Set S)) : ℂ) * ((m : ℂ) * L (elemSection K τ 1 U' hU' w hw')) := by
          field_simp [hνU'_ne]
        have hRHS : (ν.real (π '' (U' : Set S)) : ℂ) * ((ν.real (π '' (U : Set S)) : ℂ) *
            ((m : ℂ) * ((ν.real (π '' (U : Set S)) : ℂ)⁻¹ * L (elemSection K τ 1 U hU w hw)))) =
            (ν.real (π '' (U' : Set S)) : ℂ) * ((m : ℂ) * L (elemSection K τ 1 U hU w hw)) := by
          field_simp [hνU_ne]
        rw [hLHS, hRHS, hLsum]
        calc (ν.real (π '' (U : Set S)) : ℂ) * ((n : ℂ) * L (elemSection K τ 1 U hU w hw))
            = ((n : ℂ) * (ν.real (π '' (U : Set S)) : ℂ)) *
                L (elemSection K τ 1 U hU w hw) := by ring
          _ = ((m : ℂ) * (ν.real (π '' (U' : Set S)) : ℂ)) * L (elemSection K τ 1 U hU w hw) := by
              rw [← hν_mn]
          _ = (ν.real (π '' (U' : Set S)) : ℂ) *
              ((m : ℂ) * L (elemSection K τ 1 U hU w hw)) := by ring
      exact mul_left_cancel₀ hνU_ne (mul_left_cancel₀ hνU'_ne h1)
    exact mul_left_cancel₀ hm_ne hmul
  have hΦ_bij : Function.Bijective Φ_lin := by
    refine ⟨fun lam₁ lam₂ hEq ↦ ?_, fun L ↦ ?_⟩
    · apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro w
      obtain ⟨U, hU, hw⟩ := hexU w
      have h := DFunLike.congr_fun hEq (elemSection K τ 1 U hU w hw)
      change frobeniusQuotientIntertwining K hK_closed ν hν_right lam₁
          (elemSection K τ 1 U hU w hw) =
        frobeniusQuotientIntertwining K hK_closed ν hν_right lam₂
          (elemSection K τ 1 U hU w hw) at h
      rw [frobeniusQuotientIntertwining_elemSection K hK_closed ν hν_right lam₁ U hU w hw,
        frobeniusQuotientIntertwining_elemSection K hK_closed ν hν_right lam₂ U hU w hw] at h
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hν_U_pos U hU).ne') h
    · let Ψ_fun (w : W) : ℂ :=
        let h := hexU w
        (ν.real (π '' (h.choose : Set S)) : ℂ)⁻¹ *
          L (elemSection K τ 1 h.choose h.choose_spec.1 w h.choose_spec.2)
      have hΨ_eval : ∀ w (U : OpenSubgroup S) (hU : IsCompact (U : Set S))
          (hw : ∀ k : K,
            (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) → τ k w = w),
          Ψ_fun w = (ν.real (π '' (U : Set S)) : ℂ)⁻¹ * L (elemSection K τ 1 U hU w hw) := by
        intro w U hU hw
        let h := hexU w
        let U₁ := h.choose; let hU₁ := h.choose_spec.1; let hw₁ := h.choose_spec.2
        let U₃ : OpenSubgroup S := U₁ ⊓ U
        have hU₃ : IsCompact (U₃ : Set S) := hU₁.of_isClosed_subset U₃.isClosed fun _ x ↦ x.1
        have hw₃ : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U₃ : Set S) →
            τ k w = w := fun k ⟨u, hu, hku⟩ ↦ hw₁ k ⟨u, hu.1, hku⟩
        exact (hν_refine (U := U₁) (U' := U₃) (fun _ x ↦ x.1) hU₁ hU₃ L w hw₁ hw₃).symm.trans
          (hν_refine (U := U) (U' := U₃) (fun _ x ↦ x.2) hU hU₃ L w hw hw₃)
      let lam : Representation.IntertwiningMap τ (charRep (1 : K →* ℂ)) :=
        { toLinearMap :=
            { toFun := Ψ_fun
              map_add' w₁ w₂ := by
                obtain ⟨U₁, hU₁, hw₁⟩ := hexU w₁
                obtain ⟨U₂, hU₂, hw₂⟩ := hexU w₂
                let U := U₁ ⊓ U₂
                have hU : IsCompact (U : Set S) := hU₁.of_isClosed_subset U.isClosed fun _ x ↦ x.1
                have hw₁' : ∀ k : K,
                    (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) →
                    τ k w₁ = w₁ := fun k ⟨u, hu, hku⟩ ↦ hw₁ k ⟨u, hu.1, hku⟩
                have hw₂' : ∀ k : K,
                    (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) →
                    τ k w₂ = w₂ := fun k ⟨u, hu, hku⟩ ↦ hw₂ k ⟨u, hu.2, hku⟩
                have hw12 : ∀ k : K,
                    (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) →
                    τ k (w₁ + w₂) = w₁ + w₂ := fun k hk ↦ by rw [map_add, hw₁' k hk, hw₂' k hk]
                rw [hΨ_eval (w₁ + w₂) U hU hw12, hΨ_eval w₁ U hU hw₁', hΨ_eval w₂ U hU hw₂',
                  ← mul_add, ← map_add]
                congr 2; apply Subtype.ext; funext g
                change (elemSection K τ 1 U hU (w₁ + w₂) hw12 : S → W) g =
                  (elemSection K τ 1 U hU w₁ hw₁' : S → W) g +
                  (elemSection K τ 1 U hU w₂ hw₂' : S → W) g
                by_cases hex : ∃ (k : K) (u : U), (k : S) * (1 : S) * (u : S) = g
                · obtain ⟨k, u, rfl⟩ := hex; simp only [elemSection_apply_mul, map_add]
                · simp only [elemSection_apply_of_notMem _ _ _ _ _ _ _ hex, add_zero]
              map_smul' c w := by
                obtain ⟨U, hU, hw⟩ := hexU w
                have hcw : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) →
                    τ k (c • w) = c • w := fun k hk ↦ by rw [map_smul, hw k hk]
                rw [hΨ_eval (c • w) U hU hcw, hΨ_eval w U hU hw, RingHom.id_apply, smul_eq_mul]
                have hsec :
                    elemSection K τ 1 U hU (c • w) hcw = c • elemSection K τ 1 U hU w hw := by
                  apply Subtype.ext; funext g
                  change (elemSection K τ 1 U hU (c • w) hcw : S → W) g =
                    c • (elemSection K τ 1 U hU w hw : S → W) g
                  by_cases hex : ∃ (k : K) (u : U), (k : S) * (1 : S) * (u : S) = g
                  · obtain ⟨k, u, rfl⟩ := hex; simp only [elemSection_apply_mul, map_smul]
                  · simp only [elemSection_apply_of_notMem _ _ _ _ _ _ _ hex, smul_zero]
                rw [hsec, map_smul, smul_eq_mul]; ring }
          isIntertwining' k₀ := LinearMap.ext fun w ↦ by
            simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, charRep_apply,
              MonoidHom.one_apply, one_mul]
            obtain ⟨U, hU, hw⟩ := hexU w
            let U' := ContRepresentation.conjOpenSubgroup (k₀ : S) U
            have hU'_comp : IsCompact (U' : Set S) :=
              ContRepresentation.isCompact_conjOpenSubgroup (k₀ : S) hU
            have hsec := elemSection_one_conj_of_mem_subgroup K τ k₀ U hU w hw
            have hw' : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U' : Set S) →
                τ k (τ k₀ w) = τ k₀ w := by
              rintro k ⟨u, huU', hku⟩
              have hku' : u = (k : S) := by simpa using hku
              have hkU' : (k : S) ∈ U' := hku' ▸ huU'
              have hconj : (k₀ : S)⁻¹ * (k : S) * (k₀ : S) ∈ U :=
                (ContRepresentation.mem_conjOpenSubgroup_iff (k₀ : S) U (k : S)).mp hkU'
              have hfix := hw (k₀⁻¹ * k * k₀) ⟨(k₀ : S)⁻¹ * (k : S) * (k₀ : S), hconj, by simp⟩
              calc τ k (τ k₀ w) = τ (k * k₀) w := by rw [← mul_apply_eq_comp, ← map_mul]
                _ = τ (k₀ * (k₀⁻¹ * k * k₀)) w := by congr 1; group
                _ = τ k₀ (τ (k₀⁻¹ * k * k₀) w) := by rw [map_mul, mul_apply_eq_comp]
                _ = τ k₀ w := by rw [hfix]
            rw [hΨ_eval (τ k₀ w) U' hU'_comp hw', hΨ_eval w U hU hw]
            have hL_eq : L (elemSection K τ 1 U' hU'_comp (τ k₀ w) hw') =
                L (elemSection K τ 1 U hU w hw) := by
              rw [hsec]
              simpa only [charRep_apply, MonoidHom.one_apply, one_mul] using
                Representation.IntertwiningMap.isIntertwining (Representation.compactSmoothInd K τ)
                  (charRep (1 : S →* ℂ)) L (k₀ : S) (elemSection K τ 1 U hU w hw)
            have hν_eq : ν.real (π '' (U' : Set S)) = ν.real (π '' (U : Set S)) := by
              have hpre : π '' (U' : Set S) =
                  (ContRepresentation.rightCosetMul K (k₀ : S)) ⁻¹' (π '' (U : Set S)) := by
                ext q; induction q using Quotient.inductionOn with | h s =>
                constructor
                · rintro ⟨x, hxU', hπx⟩
                  have hrel : s * x⁻¹ ∈ K := QuotientGroup.rightRel_apply.mp (Quotient.exact hπx)
                  have hxU : (k₀ : S)⁻¹ * x * (k₀ : S) ∈ U :=
                    (ContRepresentation.mem_conjOpenSubgroup_iff _ _ _).mp hxU'
                  refine ⟨(k₀ : S)⁻¹ * x * (k₀ : S), hxU,
                    Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
                  rw [show (s * (k₀ : S)) * ((k₀ : S)⁻¹ * x * (k₀ : S))⁻¹ =
                    (s * x⁻¹) * (k₀ : S) by group]; exact K.mul_mem hrel k₀.2
                · rintro ⟨u, huU, hπu⟩
                  have hrel : (s * (k₀ : S)) * u⁻¹ ∈ K :=
                    QuotientGroup.rightRel_apply.mp (Quotient.exact hπu)
                  have hxU' : (k₀ : S) * u * (k₀ : S)⁻¹ ∈ U' :=
                    (ContRepresentation.mem_conjOpenSubgroup_iff (k₀ : S) U
                      ((k₀ : S) * u * (k₀ : S)⁻¹)).mpr
                      (by
                        rwa [show (k₀ : S)⁻¹ * ((k₀ : S) * u * (k₀ : S)⁻¹) * (k₀ : S) = u by group])
                  refine ⟨(k₀ : S) * u * (k₀ : S)⁻¹, hxU',
                    Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
                  rw [show s * ((k₀ : S) * u * (k₀ : S)⁻¹)⁻¹ =
                    ((s * (k₀ : S)) * u⁻¹) * (k₀ : S)⁻¹ by group]
                  exact K.mul_mem hrel (K.inv_mem k₀.2)
              have hmeas : Measurable (ContRepresentation.rightCosetMul K (k₀ : S)) :=
                (ContRepresentation.rightCosetHomeomorph K (k₀ : S)).continuous.measurable
              rw [Measure.real, Measure.real, hpre,
                ← Measure.map_apply hmeas (hπ_open _ U.isOpen).measurableSet, hν_right (k₀ : S)]
            rw [hL_eq, hν_eq] }
      refine ⟨lam, Representation.IntertwiningMap.ext (LinearMap.ext fun f ↦ ?_)⟩
      obtain ⟨U, hU_comp, m, s, w, hw, rfl⟩ := exists_finset_elemSection_sum K f
      rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change frobeniusQuotientIntertwining K hK_closed ν hν_right lam
          (elemSection K τ (s i) U hU_comp (w i) (hw i)) =
        L (elemSection K τ (s i) U hU_comp (w i) (hw i))
      rw [intertwiningMap_triv_elemSection_eq_one
            (frobeniusQuotientIntertwining K hK_closed ν hν_right lam) (s i) U hU_comp (w i) (hw i),
        intertwiningMap_triv_elemSection_eq_one L (s i) U hU_comp (w i) (hw i)]
      let U' := ContRepresentation.conjOpenSubgroup (s i) U
      have hU'_comp : IsCompact (U' : Set S) :=
        ContRepresentation.isCompact_conjOpenSubgroup (s i) hU_comp
      have hw' : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U' : Set S) →
          τ k (w i) = w i := fun k ⟨u, huU', hku⟩ ↦ by
        have hkU' : (k : S) ∈ U' := (show u = (k : S) by simpa using hku) ▸ huU'
        exact hw i k ⟨(s i)⁻¹ * (k : S) * s i,
          (ContRepresentation.mem_conjOpenSubgroup_iff (s i) U (k : S)).mp hkU', by group⟩
      rw [frobeniusQuotientIntertwining_elemSection K hK_closed ν hν_right lam
        U' hU'_comp (w i) hw']
      change (ν.real (π '' (U' : Set S)) : ℂ) * Ψ_fun (w i) = _
      rw [hΨ_eval (w i) U' hU'_comp hw', ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hν_U_pos U' hU'_comp).ne'), one_mul]
  exact ⟨LinearEquiv.ofBijective Φ_lin hΦ_bij, fun _ _ ↦ rfl⟩

end UnimodularQuotientIntegral

end PadicGL
