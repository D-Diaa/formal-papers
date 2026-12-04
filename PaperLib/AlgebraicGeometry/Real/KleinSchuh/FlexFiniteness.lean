module

public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.LocalBranches

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Crunode Nonvanishing and Finiteness of Real Inflection Points

Building on the real-analytic smooth and node-branch immersions from `LocalBranches.lean`, this
module proves reality of derivatives along conjugate-symmetric local branches, shows that the
Wronskian `det3C (L.γ 0) (deriv L.γ 0) (deriv^[2] L.γ 0)` is nonzero at every uninflected real
crunode branch, and deduces finiteness of the real inflection locus `realFlexSet C.F`.

## Main declarations

* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.real_val_and_deriv_of_conj_symm`: value and first
  derivative of a conjugate-symmetric holomorphic function at `0` are real.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodalPlaneCurve.crunode_wronskian_ne_zero`:
  nonvanishing of the Wronskian at an uninflected real crunode branch.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodalPlaneCurve.finite_realFlexSet`: finiteness of
  `realFlexSet C.F` under simple real flexes and uninflected real node branches.
-/

public section

noncomputable section

open Complex Filter Metric MvPolynomial Set Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization ComplexConjugate

namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

/-! ### Reality of derivatives, crunode Wronskian, and finiteness of `realFlexSet` -/

/-- If `f : ℂ → ℂ` satisfies `f (conj z) = conj (f z)` near `0` and is differentiable at `0`,
then both `f 0` and `deriv f 0` are real. -/
theorem real_val_and_deriv_of_conj_symm {f : ℂ → ℂ}
    (hf : DifferentiableAt ℂ f 0) (hconj : ∀ᶠ z in 𝓝 (0 : ℂ), f (conj z) = conj (f z)) :
    (f 0).im = 0 ∧ (deriv f 0).im = 0 := by
  have hf0 : (f 0).im = 0 := by
    have h0 := hconj.self_of_nhds
    rw [map_zero] at h0
    exact Complex.conj_eq_iff_im.mp h0.symm
  refine ⟨hf0, ?_⟩
  have hd : HasDerivAt f (deriv f 0) 0 := hf.hasDerivAt
  have htend : Tendsto (fun t : ℝ ↦ (f (t : ℂ) - f 0) / (t : ℂ)) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv f 0)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hd
    have h2 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht ↦ Complex.ofReal_ne_zero.mpr ht)
    exact (h1.comp h2).congr fun t ↦ by simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  have hreal_ev : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ((f (t : ℂ) - f 0) / (t : ℂ)).im = 0 := by
    have hpull : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), f (t : ℂ) = conj (f (t : ℂ)) := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
        (by simpa using hconj)] with t ht
      simpa using ht
    filter_upwards [nhdsWithin_le_nhds hpull] with t ht
    have hft : (f (t : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp ht.symm
    have hsub : (f (t : ℂ) - f 0).im = 0 := by simp [hft, hf0]
    rw [Complex.div_ofReal_im, hsub, zero_div]
  have him_tend : Tendsto (fun t : ℝ ↦ ((f (t : ℂ) - f 0) / (t : ℂ)).im) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv f 0).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp htend
  exact tendsto_nhds_unique (him_tend.congr' (hreal_ev.mono fun _ h ↦ h)) tendsto_const_nhds

/-- For a real-analytic local immersion `L`, `γ 0` and `deriv γ 0` are real and `ℝ`-linearly
independent. -/
private theorem real_pair_of_conj_symm {C : NodalPlaneCurve} {y : C.Normalization}
    (L : C.LocalImmersion y)
    (hconj : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, L.γ (conj z) k = conj (L.γ z k)) :
    let vR : Fin 3 → ℝ := fun k ↦ (L.γ 0 k).re
    let wR : Fin 3 → ℝ := fun k ↦ (deriv L.γ 0 k).re
    Complex.ofRealHom ∘ vR = L.γ 0 ∧ Complex.ofRealHom ∘ wR = deriv L.γ 0 ∧
      LinearIndependent ℝ ![vR, wR] := by
  intro vR wR
  have hdiff : ∀ k : Fin 3, DifferentiableAt ℂ (fun w ↦ L.γ w k) 0 :=
    fun k ↦ (L.hγ_anal k).differentiableAt
  have hreal : ∀ k : Fin 3, (L.γ 0 k).im = 0 ∧ (deriv L.γ 0 k).im = 0 := fun k ↦ by
    rw [deriv_pi_apply hdiff]
    exact real_val_and_deriv_of_conj_symm (hdiff k) (hconj.mono fun z hz ↦ hz k)
  have hv : Complex.ofRealHom ∘ vR = L.γ 0 := by
    ext k; exact Complex.ext rfl (by simp [(hreal k).1])
  have hw : Complex.ofRealHom ∘ wR = deriv L.γ 0 := by
    ext k; exact Complex.ext rfl (by simp [(hreal k).2])
  refine ⟨hv, hw, Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_⟩
  have hcC : ∑ j : Fin 2, ((c j : ℂ)) • (![L.γ 0, deriv L.γ 0] j) = 0 := by
    ext k
    have hk := congr_fun hc k
    have hck := congrArg ((↑) : ℝ → ℂ) hk
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_zero] at hck ⊢
    rw [← hv, ← hw]
    exact hck
  have h := Fintype.linearIndependent_iff.mp L.hγ_li (fun j ↦ (c j : ℂ)) hcC m
  exact Complex.ofReal_eq_zero.mp h

/-- At an uninflected real crunode branch, the Wronskian `det3C (γ 0) (γ' 0) (γ'' 0)` is
nonzero. -/
theorem NodalPlaneCurve.crunode_wronskian_ne_zero (C : NodalPlaneCurve)
    {i : C.BranchIdx} (L : C.LocalImmersion (TauCeti.PunctureFilling.center C.branchMap i))
    (hhess : hessianQuad C.FC (L.γ 0) (deriv L.γ 0) = 0)
    (hconj : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, L.γ (conj z) k = conj (L.γ z k))
    (hnode_uninflected : ∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      IsSingularPoint C.F v → hessianQuad C.F v w = 0 → cubicDirDeriv C.F v w ≠ 0) :
    det3C (L.γ 0) (deriv L.γ 0) (deriv (deriv L.γ) 0) ≠ 0 := by
  intro hdet
  obtain ⟨α, β, hγ2⟩ := (det3C_eq_zero_iff_mem_span L.hγ_li).mp hdet
  have hzero_ev : ∀ᶠ z in 𝓝 (0 : ℂ), eval (L.γ z) C.FC = 0 := by
    filter_upwards [L.hγ_ev] with z ⟨_, hne, hres⟩
    exact (C.mem_complexCurveSet_mk (L.γ z) hne).mp (hres ▸ C.resolve_mem_complexCurveSet _)
  have ⟨_, _, h3⟩ := curve_deriv_identities L.hγ_anal hzero_ev
  have hsingC : IsSingularPoint C.FC (L.γ 0) := by
    rw [NodalPlaneCurve.FC_eq]
    exact (_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF (L.γ 0) L.hγ0_ne).mp
      (L.hγ0_eq.trans (C.resolve_center i) ▸ i.1.2)
  have hp3 : eval (L.γ 0) (firstPolar (deriv (deriv (deriv L.γ)) 0) C.FC) = 0 :=
    hsingC.eval_firstPolar_eq_zero _
  have hbil : hessianBilin C.FC (L.γ 0) (deriv L.γ 0) (deriv (deriv L.γ) 0) = 0 := by
    rw [hγ2]
    have hlin : hessianBilin C.FC (L.γ 0) (deriv L.γ 0) (α • L.γ 0 + β • deriv L.γ 0) =
        α * hessianBilin C.FC (L.γ 0) (deriv L.γ 0) (L.γ 0) +
          β * hessianQuad C.FC (L.γ 0) (deriv L.γ 0) := by
      simp only [hessianQuad_def, hessianBilin_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hlin, hhess, mul_zero, add_zero, hessianBilin_symm, hessianBilin_self_left C.hFC,
      hsingC.eval_firstPolar_eq_zero, smul_zero, mul_zero]
  have hcubC : cubicDirDeriv C.FC (L.γ 0) (deriv L.γ 0) = 0 := by
    linear_combination h3 - hp3 - 3 * hbil
  obtain ⟨hv, hw, hliR⟩ := real_pair_of_conj_symm L hconj
  set vR : Fin 3 → ℝ := fun k ↦ (L.γ 0 k).re
  set wR : Fin 3 → ℝ := fun k ↦ (deriv L.γ 0 k).re
  have hsingR : IsSingularPoint C.F vR := by
    refine ⟨Complex.ofReal_eq_zero.mp ?_, fun k ↦ Complex.ofReal_eq_zero.mp ?_⟩
    · rw [← eval_map_ofReal_comp, ← NodalPlaneCurve.FC_eq, hv]; exact hsingC.1
    · rw [← eval_map_ofReal_comp, ← pderiv_map, ← NodalPlaneCurve.FC_eq, hv]; exact hsingC.2 k
  have hcoe : (algebraMap ℝ ℂ : ℝ →+* ℂ) = Complex.ofRealHom := rfl
  have hhessR : hessianQuad C.F vR wR = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [hessianQuad_def, hessianBilin_def, ← eval_map_ofReal_comp, map_firstPolar, map_firstPolar,
      ← NodalPlaneCurve.FC_eq, hcoe, hv, hw]
    exact hhess
  have hcubR : cubicDirDeriv C.F vR wR = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [cubicDirDeriv_def, ← eval_map_ofReal_comp, map_firstPolar, map_firstPolar, map_firstPolar,
      ← NodalPlaneCurve.FC_eq, hcoe, hv, hw]
    exact hcubC
  exact hnode_uninflected vR wR hliR hsingR hhessR hcubR

/-- Finiteness of the real inflection locus `realFlexSet C.F` under simple real flexes and
uninflected real node branches. -/
theorem NodalPlaneCurve.finite_realFlexSet (C : NodalPlaneCurve)
    (hflex_simple : ∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      eval v C.F = 0 → ¬ IsSingularPoint C.F v →
        eval v (firstPolar w C.F) = 0 → hessianQuad C.F v w = 0 → cubicDirDeriv C.F v w ≠ 0)
    (hnode_uninflected : ∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      IsSingularPoint C.F v → hessianQuad C.F v w = 0 → cubicDirDeriv C.F v w ≠ 0) :
    (_root_.AlgebraicGeometry.realFlexSet C.F).Finite := by
  let S : Set C.Normalization :=
    {y | ∃ pR ∈ _root_.AlgebraicGeometry.realFlexSet C.F,
      C.resolve y = Projectivization.embedReal pR}
  have hreal_closed : IsClosed (range (Projectivization.embedReal (σ := Fin 3))) := by
    rw [← Projectivization.isQuotientMap_mk'.isClosed_preimage]
    have hpre : Projectivization.mk' ℂ ⁻¹' range (Projectivization.embedReal (σ := Fin 3)) =
        ⋂ (j : Fin 3) (k : Fin 3),
          {v : {w : Fin 3 → ℂ // w ≠ 0} | conj (v.1 j) * v.1 k = v.1 j * conj (v.1 k)} := by
      ext ⟨v, hv⟩
      simp only [mem_preimage, Projectivization.mk'_eq_mk,
        ← Projectivization.conj_eq_self_iff_mem_range_embedReal, Projectivization.conj_mk,
        Projectivization.mk_eq_mk_iff', mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨c, hc⟩ j k
        have hj := congr_fun hc j
        have hk := congr_fun hc k
        simp only [Pi.smul_apply, smul_eq_mul, Projectivization.complexCoordConj_apply] at hj hk
        rw [← hj, ← hk]; ring
      · intro hjk
        obtain ⟨k, hk⟩ : ∃ k : Fin 3, v k ≠ 0 := by
          by_contra h; push Not at h; exact hv (funext h)
        refine ⟨Units.mk0 (conj (v k) / v k) (div_ne_zero (by simp [hk]) hk), funext fun j ↦ ?_⟩
        simp only [Units.val_mk0, Pi.smul_apply, smul_eq_mul,
          Projectivization.complexCoordConj_apply]
        rw [div_mul_eq_mul_div, div_eq_iff hk, mul_comm (conj (v j))]
        exact hjk k j
    rw [hpre]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ isClosed_eq ?_ ?_
    · exact (Complex.continuous_conj.comp ((continuous_apply j).comp continuous_subtype_val)).mul
        ((continuous_apply k).comp continuous_subtype_val)
    · exact ((continuous_apply j).comp continuous_subtype_val).mul
        (Complex.continuous_conj.comp ((continuous_apply k).comp continuous_subtype_val))
  -- First reduce finiteness of `realFlexSet C.F` to finiteness of `S`.
  suffices hS_fin : S.Finite by
    have himg : Projectivization.embedReal '' (_root_.AlgebraicGeometry.realFlexSet C.F) ⊆
        C.resolve '' S := by
      rintro _ ⟨pR, hpR, rfl⟩
      induction pR using Projectivization.ind with | h vR hvR =>
      have hflex := (_root_.AlgebraicGeometry.mem_realFlexSet_mk C.hF vR hvR).mp hpR
      have hvC_ne : Complex.ofRealHom ∘ vR ≠ 0 := fun h ↦ hvR (funext fun k ↦ by
        simpa using congr_fun h k)
      have hmemC : Projectivization.embedReal (Projectivization.mk ℝ vR hvR) ∈
          C.complexCurveSet := by
        rw [Projectivization.embedReal_mk, C.mem_complexCurveSet_mk _ hvC_ne,
          NodalPlaneCurve.FC_eq, eval_map_ofReal_comp, hflex.1, Complex.ofReal_zero]
      have hnsC : Projectivization.embedReal (Projectivization.mk ℝ vR hvR) ∉
          _root_.AlgebraicGeometry.projComplexSingularSet C.F := by
        rw [Projectivization.embedReal_mk,
          _root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF _ hvC_ne]
        intro hsC
        exact hflex.2.1 ⟨hflex.1, fun k ↦ Complex.ofReal_eq_zero.mp (by
          rw [← eval_map_ofReal_comp, ← pderiv_map]; exact hsC.2 k)⟩
      exact ⟨TauCeti.PunctureFilling.incl C.branchMap ⟨_, hmemC, hnsC⟩,
        ⟨_, hpR, C.resolve_incl _⟩, C.resolve_incl _⟩
    exact ((hS_fin.image C.resolve).subset himg).of_finite_image
      Projectivization.embedReal_injective.injOn
  -- By compactness of `C.Normalization`, it suffices to show each point has an open neighborhood
  -- meeting `S` in a finite set.
  suffices hloc : ∀ y : C.Normalization, ∃ U : Set C.Normalization,
      IsOpen U ∧ y ∈ U ∧ (U ∩ S).Finite by
    choose U hU_open hyU hU_fin using hloc
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open
      (fun y _ ↦ mem_iUnion.mpr ⟨y, hyU y⟩)
    refine (t.finite_toSet.biUnion fun y _ ↦ hU_fin y).subset fun z hz ↦ ?_
    obtain ⟨y, hy, hzU⟩ := mem_iUnion₂.mp (ht (mem_univ z))
    exact mem_biUnion hy ⟨hzU, hz⟩
  -- Wronskian vanishing at smooth flex points along any local immersion.
  have hwronskian_zero_of_flex : ∀ {y : C.Normalization} (L : C.LocalImmersion y),
      ∀ᶠ z in 𝓝 (0 : ℂ), L.φ.1.symm z ∈ S →
        det3C (L.γ z) (deriv L.γ z) (deriv (deriv L.γ) z) = 0 := by
    intro y L
    have hanal : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ L.γ w k) z :=
      Filter.eventually_all.mpr fun k ↦ (L.hγ_anal k).eventually_analyticAt
    have hzero_ev : ∀ᶠ z in 𝓝 (0 : ℂ), eval (L.γ z) C.FC = 0 := by
      filter_upwards [L.hγ_ev] with z ⟨_, hne, hres⟩
      exact (C.mem_complexCurveSet_mk (L.γ z) hne).mp (hres ▸ C.resolve_mem_complexCurveSet _)
    -- Linear independence of `![L.γ z, deriv L.γ z]` near `0` (via a nonvanishing 2×2 minor).
    have hli_ev : ∀ᶠ z in 𝓝 (0 : ℂ), LinearIndependent ℂ ![L.γ z, deriv L.γ z] := by
      have hcr_ne : ∃ a b : Fin 3, L.γ 0 a * deriv L.γ 0 b - L.γ 0 b * deriv L.γ 0 a ≠ 0 := by
        by_contra hall; push Not at hall
        have ha_ne : L.γ 0 ≠ 0 := L.hγ0_ne
        obtain ⟨a, ha⟩ : ∃ a : Fin 3, L.γ 0 a ≠ 0 := by
          by_contra h; push Not at h; exact ha_ne (funext h)
        have hcomb : deriv L.γ 0 a • L.γ 0 + (-L.γ 0 a) • deriv L.γ 0 = 0 := by
          ext b; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          linear_combination -(hall a b)
        have := Fintype.linearIndependent_iff.mp L.hγ_li ![deriv L.γ 0 a, -L.γ 0 a]
          (by simpa [Fin.sum_univ_two] using hcomb) 1
        exact ha (neg_eq_zero.mp (by simpa using this))
      obtain ⟨a, b, hab⟩ := hcr_ne
      have hda : AnalyticAt ℂ (fun w ↦ deriv L.γ w a) 0 := by
        refine ((L.hγ_anal a).deriv).congr ?_
        filter_upwards [hanal] with w hw
        exact (deriv_pi_apply (fun j ↦ (hw j).differentiableAt) a).symm
      have hdb : AnalyticAt ℂ (fun w ↦ deriv L.γ w b) 0 := by
        refine ((L.hγ_anal b).deriv).congr ?_
        filter_upwards [hanal] with w hw
        exact (deriv_pi_apply (fun j ↦ (hw j).differentiableAt) b).symm
      have hcont : ContinuousAt (fun z ↦ L.γ z a * deriv L.γ z b - L.γ z b * deriv L.γ z a) 0 :=
        ((L.hγ_anal a).continuousAt.mul hdb.continuousAt).sub
          ((L.hγ_anal b).continuousAt.mul hda.continuousAt)
      filter_upwards [hcont.eventually_ne hab] with z hz
      refine Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_
      have hca := congr_fun hc a
      have hcb := congr_fun hc b
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hca hcb
      have hc0 : c 0 = 0 := (mul_eq_zero.mp (show c 0 * (L.γ z a * deriv L.γ z b -
        L.γ z b * deriv L.γ z a) = 0 by
          linear_combination (deriv L.γ z b) * hca - (deriv L.γ z a) * hcb)).resolve_right hz
      have hc1 : c 1 = 0 := (mul_eq_zero.mp (show c 1 * (L.γ z a * deriv L.γ z b -
        L.γ z b * deriv L.γ z a) = 0 by
          linear_combination (L.γ z a) * hcb - (L.γ z b) * hca)).resolve_right hz
      fin_cases m
      · exact hc0
      · exact hc1
    -- First and second derivative identities on a neighborhood of `0`.
    have hident_ev : ∀ᶠ z in 𝓝 (0 : ℂ),
        eval (L.γ z) (firstPolar (deriv L.γ z) C.FC) = 0 ∧
        eval (L.γ z) (firstPolar (deriv (deriv L.γ) z) C.FC) +
          hessianQuad C.FC (L.γ z) (deriv L.γ z) = 0 := by
      filter_upwards [hanal.eventually_nhds, hzero_ev.eventually_nhds] with z hza hzz
      have hshift : ∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ L.γ (z + w) k) 0 := fun k ↦ by
        have h1 : AnalyticAt ℂ (fun u ↦ L.γ u k) (z + (0 : ℂ)) := by
          rw [add_zero]; exact hza.self_of_nhds k
        exact AnalyticAt.comp (g := fun u ↦ L.γ u k) (f := fun w : ℂ ↦ z + w) h1
          (analyticAt_const.add analyticAt_id)
      have hzshift : ∀ᶠ w in 𝓝 (0 : ℂ), eval (L.γ (z + w)) C.FC = 0 := by
        have hcont : ContinuousAt (fun w : ℂ ↦ z + w) 0 :=
          continuousAt_const.add continuousAt_id
        exact hcont.eventually (by rw [show (fun w : ℂ ↦ z + w) 0 = z from add_zero z]; exact hzz)
      have ⟨h1, h2, _⟩ := curve_deriv_identities hshift hzshift
      have hderiv_ev : ∀ᶠ w in 𝓝 (0 : ℂ), deriv (fun u ↦ L.γ (z + u)) w = deriv L.γ (z + w) := by
        have hcont : ContinuousAt (fun w : ℂ ↦ z + w) 0 :=
          continuousAt_const.add continuousAt_id
        filter_upwards [hcont.eventually
          (by rw [show (fun w : ℂ ↦ z + w) 0 = z from add_zero z]; exact hza)] with w hw
        ext k
        have hcomp : ∀ j : Fin 3, HasDerivAt (fun u ↦ L.γ (z + u) j)
            (deriv (fun u ↦ L.γ u j) (z + w)) w := fun j ↦ by
          have hd := (hw j).differentiableAt.hasDerivAt
          have hc := HasDerivAt.comp w hd ((hasDerivAt_id w).const_add z)
          simpa only [Function.comp_def, mul_one] using hc
        rw [deriv_pi_apply fun j ↦ (hcomp j).differentiableAt, (hcomp k).deriv,
          deriv_pi_apply fun j ↦ (hw j).differentiableAt]
      have hd1 : deriv (fun u ↦ L.γ (z + u)) 0 = deriv L.γ z := by
        simpa using hderiv_ev.self_of_nhds
      have hd2 : deriv (deriv (fun u ↦ L.γ (z + u))) 0 = deriv (deriv L.γ) z := by
        rw [Filter.EventuallyEq.deriv_eq hderiv_ev]
        have hda1 : ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ deriv L.γ u k) z := fun k ↦ by
          refine ((hza.self_of_nhds k).deriv).congr ?_
          filter_upwards [hza] with u hu
          exact (deriv_pi_apply (fun j ↦ (hu j).differentiableAt) k).symm
        ext k
        have hcomp : ∀ j : Fin 3, HasDerivAt (fun u ↦ deriv L.γ (z + u) j)
            (deriv (fun u ↦ deriv L.γ u j) z) 0 := fun j ↦ by
          have hd : HasDerivAt (fun u ↦ deriv L.γ u j)
              (deriv (fun u ↦ deriv L.γ u j) z) (z + (0 : ℂ)) := by
            rw [add_zero]; exact (hda1 j).differentiableAt.hasDerivAt
          have hc := HasDerivAt.comp (0 : ℂ) hd ((hasDerivAt_id (0 : ℂ)).const_add z)
          simpa only [Function.comp_def, mul_one] using hc
        rw [deriv_pi_apply fun j ↦ (hcomp j).differentiableAt, (hcomp k).deriv,
          deriv_pi_apply fun j ↦ (hda1 j).differentiableAt]
      simpa [hd1, hd2] using And.intro h1 h2
    filter_upwards [L.hγ_ev, hzero_ev, hli_ev, hident_ev] with z ⟨_, hne, hres⟩ hF0 hli
      ⟨h1, h2⟩ hmemS
    obtain ⟨pR, hpR, hresR⟩ := hmemS
    induction pR using Projectivization.ind with | h vR hvR =>
    have hflex := (_root_.AlgebraicGeometry.mem_realFlexSet_mk C.hF vR hvR).mp hpR
    obtain ⟨wR, hliR, hpolR, hhessR⟩ := hflex.2.2
    have hvC_ne : Complex.ofRealHom ∘ vR ≠ 0 := fun h ↦ hvR (funext fun k ↦ by
      simpa using congr_fun h k)
    have hmk_eq : Projectivization.mk ℂ (L.γ z) hne =
        Projectivization.mk ℂ (Complex.ofRealHom ∘ vR) hvC_ne := by
      rw [← hres, hresR, Projectivization.embedReal_mk]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk_eq
    have hc_ne : c ≠ 0 := fun h0 ↦ hne (by rw [← hc, h0, zero_smul])
    let wC : Fin 3 → ℂ := Complex.ofRealHom ∘ wR
    let g : Fin 3 → ℂ := fun k ↦ eval (L.γ z) (pderiv k C.FC)
    have hg_ne : g ≠ 0 := by
      intro hg0
      have hsingR : IsSingularPoint C.F vR := ⟨hflex.1, fun k ↦ by
        have hk : eval (L.γ z) (pderiv k C.FC) = 0 := congr_fun hg0 k
        rw [← hc, isHomogeneous_eval_smul C.hFC.pderiv, NodalPlaneCurve.FC_eq, pderiv_map,
          eval_map_ofReal_comp] at hk
        exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left (pow_ne_zero _ hc_ne))⟩
      exact hflex.2.1 hsingR
    have hdot_v : ∑ k : Fin 3, L.γ z k * g k = 0 := by
      have heul := eval_firstPolar_self C.hFC (L.γ z)
      rw [hF0, smul_zero, eval_firstPolar] at heul
      exact heul
    have hdot_d1 : ∑ k : Fin 3, deriv L.γ z k * g k = 0 := by
      simpa [eval_firstPolar, g] using h1
    have hdot_w : ∑ k : Fin 3, wC k * g k = 0 := by
      have hp : eval (L.γ z) (firstPolar wC C.FC) = 0 := by
        rw [← hc, isHomogeneous_eval_smul (isHomogeneous_firstPolar C.hFC wC),
          NodalPlaneCurve.FC_eq]
        change c ^ (C.d - 1) *
          eval (Complex.ofRealHom ∘ vR)
            (firstPolar (algebraMap ℝ ℂ ∘ wR) (MvPolynomial.map (algebraMap ℝ ℂ) C.F)) = 0
        rw [← map_firstPolar, eval_map_ofReal_comp, hpolR, Complex.ofReal_zero, mul_zero]
      simpa [eval_firstPolar, g] using hp
    -- Since `L.γ z`, `deriv L.γ z`, `wC` are all orthogonal to `g ≠ 0` and `![L.γ z, deriv L.γ z]`
    -- is linearly independent, `wC = α • L.γ z + β • deriv L.γ z` with `β ≠ 0`.
    have hdet_w : det3C (L.γ z) (deriv L.γ z) wC = 0 :=
      det3C_eq_zero_of_orthogonal hg_ne hdot_v hdot_d1 hdot_w
    obtain ⟨α, β, hwC⟩ := (det3C_eq_zero_iff_mem_span hli).mp hdet_w
    have hβ_ne : β ≠ 0 := by
      intro hβ0
      rw [hβ0, zero_smul, add_zero, ← hc, smul_smul] at hwC
      have hliC : LinearIndependent ℂ ![Complex.ofRealHom ∘ vR, wC] := by
        refine Fintype.linearIndependent_iff.mpr fun f hf m ↦ ?_
        have hre : ∑ j : Fin 2, (f j).re • (![vR, wR] j) = 0 := by
          ext k; have hk := congrArg Complex.re (congr_fun hf k)
          simpa [Fin.sum_univ_two, wC] using hk
        have him : ∑ j : Fin 2, (f j).im • (![vR, wR] j) = 0 := by
          ext k; have hk := congrArg Complex.im (congr_fun hf k)
          simpa [Fin.sum_univ_two, wC] using hk
        exact Complex.ext (Fintype.linearIndependent_iff.mp hliR _ hre m)
          (Fintype.linearIndependent_iff.mp hliR _ him m)
      have hsum : ∑ j : Fin 2, (![α * c, -1] j) • (![Complex.ofRealHom ∘ vR, wC] j) = 0 := by
        simp [Fin.sum_univ_two, hwC]
      exact neg_ne_zero.mpr (one_ne_zero (α := ℂ))
        (by simpa using Fintype.linearIndependent_iff.mp hliC ![α * c, -1] hsum 1)
    have hhess_wC : hessianQuad C.FC (L.γ z) wC = 0 := by
      rw [← hc, hessianQuad_smul_left C.hFC, hessianQuad_def, hessianBilin_def,
        NodalPlaneCurve.FC_eq]
      change c ^ (C.d - 2) *
        eval (Complex.ofRealHom ∘ vR)
          (firstPolar (algebraMap ℝ ℂ ∘ wR)
            (firstPolar (algebraMap ℝ ℂ ∘ wR) (MvPolynomial.map (algebraMap ℝ ℂ) C.F))) = 0
      rw [← map_firstPolar, ← map_firstPolar, eval_map_ofReal_comp]
      change c ^ (C.d - 2) * ((hessianQuad C.F vR wR : ℝ) : ℂ) = 0
      rw [hhessR, Complex.ofReal_zero, mul_zero]
    have hhess_d1 : hessianQuad C.FC (L.γ z) (deriv L.γ z) = 0 := by
      have hexp : hessianQuad C.FC (L.γ z) (α • L.γ z + β • deriv L.γ z) =
          α ^ 2 * hessianQuad C.FC (L.γ z) (L.γ z) +
          2 * α * β * hessianBilin C.FC (L.γ z) (L.γ z) (deriv L.γ z) +
          β ^ 2 * hessianQuad C.FC (L.γ z) (deriv L.γ z) := by
        simp only [hessianQuad_def, hessianBilin_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsym : ∑ j : Fin 3, ∑ k : Fin 3,
              deriv L.γ z j * L.γ z k * eval (L.γ z) (pderiv j (pderiv k C.FC)) =
            ∑ j : Fin 3, ∑ k : Fin 3,
              L.γ z j * deriv L.γ z k * eval (L.γ z) (pderiv j (pderiv k C.FC)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pderiv_comm]; ring
        have hsplit : ∑ j : Fin 3, ∑ k : Fin 3,
              (α * L.γ z j + β * deriv L.γ z j) * (α * L.γ z k + β * deriv L.γ z k) *
                eval (L.γ z) (pderiv j (pderiv k C.FC)) =
            α ^ 2 * (∑ j : Fin 3, ∑ k : Fin 3, L.γ z j * L.γ z k *
              eval (L.γ z) (pderiv j (pderiv k C.FC))) +
            α * β * (∑ j : Fin 3, ∑ k : Fin 3, L.γ z j * deriv L.γ z k *
              eval (L.γ z) (pderiv j (pderiv k C.FC))) +
            α * β * (∑ j : Fin 3, ∑ k : Fin 3, deriv L.γ z j * L.γ z k *
              eval (L.γ z) (pderiv j (pderiv k C.FC))) +
            β ^ 2 * (∑ j : Fin 3, ∑ k : Fin 3, deriv L.γ z j * deriv L.γ z k *
              eval (L.γ z) (pderiv j (pderiv k C.FC))) := by
          simp_rw [Finset.mul_sum]
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsplit, hsym]
        ring
      have hvv : hessianQuad C.FC (L.γ z) (L.γ z) = 0 := by
        rw [hessianQuad_def, hessianBilin_self_left C.hFC, eval_firstPolar_self C.hFC, hF0,
          smul_zero, smul_zero]
      have hvd : hessianBilin C.FC (L.γ z) (L.γ z) (deriv L.γ z) = 0 := by
        rw [hessianBilin_self_left C.hFC, h1, smul_zero]
      rw [hwC, hexp, hvv, hvd] at hhess_wC
      have hβ2 : β ^ 2 * hessianQuad C.FC (L.γ z) (deriv L.γ z) = 0 := by
        linear_combination hhess_wC
      exact (mul_eq_zero.mp hβ2).resolve_left (pow_ne_zero 2 hβ_ne)
    have hdot_d2 : ∑ k : Fin 3, deriv (deriv L.γ) z k * g k = 0 := by
      have hp2 : eval (L.γ z) (firstPolar (deriv (deriv L.γ) z) C.FC) = 0 := by
        linear_combination h2 - hhess_d1
      simpa [eval_firstPolar, g] using hp2
    exact det3C_eq_zero_of_orthogonal hg_ne hdot_v hdot_d1 hdot_d2
  -- Now prove local finiteness of `S` at every `y : C.Normalization`.
  intro y
  by_cases hyR : C.resolve y ∈ range (Projectivization.embedReal (σ := Fin 3))
  · obtain ⟨pR, hpR⟩ := hyR
    induction y using TauCeti.PunctureFilling.induction with
    | incl x =>
      have hx_real : x.1 = Projectivization.embedReal pR := by
        rw [← C.resolve_incl x, ← hpR]
      obtain ⟨L, hconj⟩ := C.exists_realLocalImmersion_smooth hx_real
      let W : ℂ → ℂ := fun z ↦ det3C (L.γ z) (deriv L.γ z) (deriv (deriv L.γ) z)
      have hW_anal : AnalyticAt ℂ W 0 := by
        have hda1 : ∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ deriv L.γ w k) 0 := fun k ↦ by
          refine ((L.hγ_anal k).deriv).congr ?_
          filter_upwards [Filter.eventually_all.mpr fun j ↦ (L.hγ_anal j).eventually_analyticAt]
            with w hw
          exact (deriv_pi_apply (fun j ↦ (hw j).differentiableAt) k).symm
        have hda2 : ∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ deriv (deriv L.γ) w k) 0 := fun k ↦ by
          refine ((hda1 k).deriv).congr ?_
          filter_upwards [Filter.eventually_all.mpr fun j ↦ (hda1 j).eventually_analyticAt]
            with w hw
          exact (deriv_pi_apply (fun j ↦ (hw j).differentiableAt) k).symm
        simp only [W, det3C_eq]
        exact (((L.hγ_anal 0).mul (((hda1 1).mul (hda2 2)).sub ((hda1 2).mul (hda2 1)))).sub
          ((L.hγ_anal 1).mul (((hda1 0).mul (hda2 2)).sub ((hda1 2).mul (hda2 0))))).add
          ((L.hγ_anal 2).mul (((hda1 0).mul (hda2 1)).sub ((hda1 1).mul (hda2 0))))
      have hW_ev : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → W z ≠ 0 := by
        by_cases hW0 : W 0 = 0
        · -- `W 0 = 0` ⇒ `deriv W 0 ≠ 0` by `hflex_simple`, so `z = 0` is an isolated zero of `W`!
          have hdW_ne : deriv W 0 ≠ 0 := by
            have hdW_eq : deriv W 0 = det3C (L.γ 0) (deriv L.γ 0) (deriv (deriv (deriv L.γ)) 0) :=
              (hasDerivAt_wronskian L.hγ_anal).deriv
            rw [hdW_eq]
            intro hdet3
            obtain ⟨α, β, hγ2⟩ := (det3C_eq_zero_iff_mem_span L.hγ_li).mp hW0
            obtain ⟨α', β', hγ3⟩ := (det3C_eq_zero_iff_mem_span L.hγ_li).mp hdet3
            have hzero_ev : ∀ᶠ z in 𝓝 (0 : ℂ), eval (L.γ z) C.FC = 0 := by
              filter_upwards [L.hγ_ev] with z ⟨_, hne, hres⟩
              exact (C.mem_complexCurveSet_mk (L.γ z) hne).mp
                (hres ▸ C.resolve_mem_complexCurveSet _)
            have ⟨h1, h2, h3⟩ := curve_deriv_identities L.hγ_anal hzero_ev
            have hF0 : eval (L.γ 0) C.FC = 0 := hzero_ev.self_of_nhds
            have hp0 : eval (L.γ 0) (firstPolar (L.γ 0) C.FC) = 0 := by
              rw [eval_firstPolar_self C.hFC, hF0, smul_zero]
            have hp_comb : ∀ a b : ℂ,
                eval (L.γ 0) (firstPolar (a • L.γ 0 + b • deriv L.γ 0) C.FC) = 0 := fun a b ↦ by
              simp only [eval_firstPolar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
                mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
              rw [show ∑ i : Fin 3, L.γ 0 i * eval (L.γ 0) (pderiv i C.FC) = 0 by
                    simpa [eval_firstPolar] using hp0,
                show ∑ i : Fin 3, deriv L.γ 0 i * eval (L.γ 0) (pderiv i C.FC) = 0 by
                    simpa [eval_firstPolar] using h1,
                mul_zero, mul_zero, add_zero]
            have hhess0 : hessianQuad C.FC (L.γ 0) (deriv L.γ 0) = 0 := by
              have hp2 : eval (L.γ 0) (firstPolar (deriv (deriv L.γ) 0) C.FC) = 0 := by
                rw [hγ2]; exact hp_comb α β
              linear_combination h2 - hp2
            have hbil0 : hessianBilin C.FC (L.γ 0) (deriv L.γ 0) (deriv (deriv L.γ) 0) = 0 := by
              rw [hγ2]
              have hlin : hessianBilin C.FC (L.γ 0) (deriv L.γ 0) (α • L.γ 0 + β • deriv L.γ 0) =
                  α * hessianBilin C.FC (L.γ 0) (deriv L.γ 0) (L.γ 0) +
                    β * hessianQuad C.FC (L.γ 0) (deriv L.γ 0) := by
                simp only [hessianQuad_def, hessianBilin_eq_sum, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib]
                congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
                  by ring
              rw [hlin, hhess0, mul_zero, add_zero, hessianBilin_symm, hessianBilin_self_left C.hFC,
                h1, smul_zero, mul_zero]
            have hcub0 : cubicDirDeriv C.FC (L.γ 0) (deriv L.γ 0) = 0 := by
              have hp3 : eval (L.γ 0) (firstPolar (deriv (deriv (deriv L.γ)) 0) C.FC) = 0 := by
                rw [hγ3]; exact hp_comb α' β'
              linear_combination h3 - hp3 - 3 * hbil0
            obtain ⟨hv, hw, hliR⟩ := real_pair_of_conj_symm L hconj
            set vR : Fin 3 → ℝ := fun k ↦ (L.γ 0 k).re
            set wR : Fin 3 → ℝ := fun k ↦ (deriv L.γ 0 k).re
            have hv0R : eval vR C.F = 0 := Complex.ofReal_eq_zero.mp (by
              rw [← eval_map_ofReal_comp, ← NodalPlaneCurve.FC_eq, hv]; exact hF0)
            have hnsR : ¬ IsSingularPoint C.F vR := fun hs ↦ by
              have hsingC : IsSingularPoint C.FC (L.γ 0) := by
                rw [← hv]
                refine ⟨by rw [NodalPlaneCurve.FC_eq, eval_map_ofReal_comp, hs.1,
                  Complex.ofReal_zero], fun k ↦ by
                  rw [NodalPlaneCurve.FC_eq, pderiv_map, eval_map_ofReal_comp, hs.2 k,
                    Complex.ofReal_zero]⟩
              have hmemS : x.1 ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F := by
                rw [← C.resolve_incl x, ← L.hγ0_eq,
                  _root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF _ L.hγ0_ne,
                  ← NodalPlaneCurve.FC_eq]
                exact hsingC
              exact x.2.2 hmemS
            have hcoe : (algebraMap ℝ ℂ : ℝ →+* ℂ) = Complex.ofRealHom := rfl
            have hpolR : eval vR (firstPolar wR C.F) = 0 := Complex.ofReal_eq_zero.mp (by
              rw [← eval_map_ofReal_comp, map_firstPolar, ← NodalPlaneCurve.FC_eq, hcoe, hv, hw]
              exact h1)
            have hhessR : hessianQuad C.F vR wR = 0 := Complex.ofReal_eq_zero.mp (by
              rw [hessianQuad_def, hessianBilin_def, ← eval_map_ofReal_comp, map_firstPolar,
                map_firstPolar, ← NodalPlaneCurve.FC_eq, hcoe, hv, hw]
              exact hhess0)
            have hcubR : cubicDirDeriv C.F vR wR = 0 := Complex.ofReal_eq_zero.mp (by
              rw [cubicDirDeriv_def, ← eval_map_ofReal_comp, map_firstPolar, map_firstPolar,
                map_firstPolar, ← NodalPlaneCurve.FC_eq, hcoe, hv, hw]
              exact hcub0)
            exact hflex_simple vR wR hliR hv0R hnsR hpolR hhessR hcubR
          have hslope : Tendsto (fun z : ℂ ↦ W z / z) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv W 0)) := by
            have h := hasDerivAt_iff_tendsto_slope.mp hW_anal.differentiableAt.hasDerivAt
            exact h.congr fun z ↦ by simp [slope, vsub_eq_sub, hW0, smul_eq_mul, div_eq_inv_mul]
          have hne_ev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), W z / z ≠ 0 :=
            hslope.eventually (isOpen_ne.mem_nhds hdW_ne)
          rw [eventually_nhdsWithin_iff] at hne_ev
          filter_upwards [hne_ev] with z hz hzne
          exact fun hWz ↦ hz hzne (by rw [hWz, zero_div])
        · filter_upwards [hW_anal.continuousAt.eventually_ne hW0] with z hz _
          exact hz
      have hcomb_ev : ∀ᶠ z in 𝓝 (0 : ℂ),
          z ∈ L.φ.1.target ∧ (z ≠ 0 → L.φ.1.symm z ∉ S) := by
        filter_upwards [L.hγ_ev, hwronskian_zero_of_flex L, hW_ev] with z hz1 hz2 hz3
        exact ⟨hz1.1, fun hzne hmemS ↦ hz3 hzne (hz2 hmemS)⟩
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hcomb_ev
      let U : Set C.Normalization := L.φ.1.source ∩ L.φ.1 ⁻¹' ball 0 r
      refine ⟨U, L.φ.1.continuousOn_toFun.isOpen_inter_preimage L.φ.1.open_source isOpen_ball,
        ⟨L.hy, by simp only [mem_preimage, L.hφy]; exact mem_ball_self hr⟩, ?_⟩
      refine (Set.finite_singleton (TauCeti.PunctureFilling.incl C.branchMap x)).subset ?_
      rintro w ⟨⟨hw_src, hw_ball⟩, hwS⟩
      by_cases hw0 : L.φ.1 w = 0
      · exact Set.mem_singleton_iff.mpr
          (L.φ.1.injOn hw_src L.hy (hw0.trans L.hφy.symm))
      · exfalso
        have hnot := (hball (L.φ.1 w) hw_ball).2 hw0
        rw [L.φ.1.left_inv hw_src] at hnot
        exact hnot hwS
    | center i =>
      have hi_real : i.1.1 = Projectivization.embedReal pR := by
        rw [← C.resolve_center i, ← hpR]
      obtain ⟨L, hhess, hnode_real⟩ := C.exists_nodeBranchImmersion i
      obtain ⟨hiso_branch, hcrunode_branch⟩ := hnode_real pR hi_real
      by_cases hiso : pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F
      · -- Real acnode branch: for small `z ≠ 0`, `[L.γ z] ∉ range embedReal`!
        have hli3 := hiso_branch hiso
        have hdet_lim : det3C (L.γ 0) (deriv L.γ 0)
            (Projectivization.complexCoordConj (deriv L.γ 0)) ≠ 0 :=
          det3C_ne_zero_of_linearIndependent hli3
        -- Since `[L.γ 0] = embedReal pR`, `conj (L.γ 0) = λ • L.γ 0` for some `λ : ℂ`.
        have hconj0 : ∃ c : ℂ, Projectivization.complexCoordConj (L.γ 0) = c • L.γ 0 := by
          induction pR using Projectivization.ind with | h vR hvR =>
          have hvC_ne : Complex.ofRealHom ∘ vR ≠ 0 := fun h ↦ hvR (funext fun k ↦ by
            simpa using congr_fun h k)
          have hmk : Projectivization.mk ℂ (L.γ 0) L.hγ0_ne =
              Projectivization.mk ℂ (Complex.ofRealHom ∘ vR) hvC_ne := by
            rw [L.hγ0_eq, C.resolve_center i, hi_real, Projectivization.embedReal_mk]
          obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
          have ha_ne : a ≠ 0 := fun h0 ↦ L.hγ0_ne (by rw [← ha, h0, zero_smul])
          refine ⟨conj a / a, funext fun k ↦ ?_⟩
          have hk : L.γ 0 k = a * (vR k : ℂ) := by simpa using congr_fun ha.symm k
          simp only [Projectivization.complexCoordConj_apply, Pi.smul_apply, smul_eq_mul, hk,
            map_mul, Complex.conj_ofReal]
          field_simp [ha_ne]
        obtain ⟨c₀, hc₀⟩ := hconj0
        let q : ℂ → Fin 3 → ℂ := fun z k ↦ (L.γ z k - L.γ 0 k) / z
        have hq_tend : ∀ k : Fin 3, Tendsto (fun z : ℂ ↦ q z k) (𝓝[≠] (0 : ℂ))
            (𝓝 (deriv L.γ 0 k)) := fun k ↦ by
          have hd := (L.hγ_anal k).differentiableAt.hasDerivAt
          rw [deriv_pi_apply fun j ↦ (L.hγ_anal j).differentiableAt]
          exact (hasDerivAt_iff_tendsto_slope.mp hd).congr fun z ↦ by
            simp [q, slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
        have hqc_tend : ∀ k : Fin 3, Tendsto (fun z : ℂ ↦ conj (q z k)) (𝓝[≠] (0 : ℂ))
            (𝓝 (conj (deriv L.γ 0 k))) := fun k ↦
          Complex.continuous_conj.continuousAt.tendsto.comp (hq_tend k)
        have hdet_tend : Tendsto (fun z : ℂ ↦ det3C (L.γ 0) (q z) (fun k ↦ conj (q z k)))
            (𝓝[≠] (0 : ℂ)) (𝓝 (det3C (L.γ 0) (deriv L.γ 0)
              (Projectivization.complexCoordConj (deriv L.γ 0)))) := by
          simp only [det3C_eq, Projectivization.complexCoordConj_apply]
          exact ((tendsto_const_nhds.mul (((hq_tend 1).mul (hqc_tend 2)).sub
            ((hq_tend 2).mul (hqc_tend 1)))).sub
            (tendsto_const_nhds.mul (((hq_tend 0).mul (hqc_tend 2)).sub
              ((hq_tend 2).mul (hqc_tend 0))))).add
            (tendsto_const_nhds.mul (((hq_tend 0).mul (hqc_tend 1)).sub
              ((hq_tend 1).mul (hqc_tend 0))))
        have hdet_ne_ev : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
            det3C (L.γ 0) (q z) (fun k ↦ conj (q z k)) ≠ 0 :=
          hdet_tend.eventually (isOpen_ne.mem_nhds hdet_lim)
        rw [eventually_nhdsWithin_iff] at hdet_ne_ev
        have hcomb_ev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ L.φ.1.target ∧ L.φ.1.symm z ∉ S := by
          filter_upwards [L.hγ_ev, hdet_ne_ev] with z ⟨hzt, hne, hres⟩ hqne
          refine ⟨hzt, fun hmemS ↦ ?_⟩
          by_cases hz0 : z = 0
          · subst hz0
            rw [← L.hφy, L.φ.1.left_inv L.hy] at hmemS
            obtain ⟨pR', hpR', hres'⟩ := hmemS
            induction pR' using Projectivization.ind with | h vR' hvR' =>
            have hflex := (_root_.AlgebraicGeometry.mem_realFlexSet_mk C.hF vR' hvR').mp hpR'
            rw [C.resolve_center i] at hres'
            have hs_vR' : Projectivization.embedReal (Projectivization.mk ℝ vR' hvR') ∈
                _root_.AlgebraicGeometry.projComplexSingularSet C.F := hres' ▸ i.1.2
            have hvC_ne : Complex.ofRealHom ∘ vR' ≠ 0 := fun h ↦ hvR' (funext fun k ↦ by
              simpa using congr_fun h k)
            rw [Projectivization.embedReal_mk,
              _root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF _ hvC_ne] at hs_vR'
            exact hflex.2.1 ⟨hflex.1, fun k ↦ Complex.ofReal_eq_zero.mp (by
              rw [← eval_map_ofReal_comp, ← pderiv_map]
              exact hs_vR'.2 k)⟩
          · obtain ⟨pR', _, hres'⟩ := hmemS
            induction pR' using Projectivization.ind with | h vR' hvR' =>
            have hvC_ne : Complex.ofRealHom ∘ vR' ≠ 0 := fun h ↦ hvR' (funext fun k ↦ by
              simpa using congr_fun h k)
            have hmk : Projectivization.mk ℂ (L.γ z) hne =
                Projectivization.mk ℂ (Complex.ofRealHom ∘ vR') hvC_ne := by
              rw [← hres, hres', Projectivization.embedReal_mk]
            obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
            have ha_ne : a ≠ 0 := fun h0 ↦ hne (by rw [← ha, h0, zero_smul])
            have hconj_z : (fun k ↦ conj (L.γ z k)) = (conj a / a) • L.γ z := by
              ext k
              have hk : L.γ z k = a * (vR' k : ℂ) := by simpa using congr_fun ha.symm k
              simp only [Pi.smul_apply, smul_eq_mul, hk, map_mul, Complex.conj_ofReal]
              field_simp [ha_ne]
            have hdet0 : det3C (L.γ 0) (L.γ z) (fun k ↦ conj (L.γ z k)) = 0 :=
              det3C_eq_zero_of_mem_span (α := 0) (β := conj a / a) (by simp [hconj_z])
            have hscale : det3C (L.γ 0) (L.γ z) (fun k ↦ conj (L.γ z k)) =
                z * conj z * det3C (L.γ 0) (q z) (fun k ↦ conj (q z k)) := by
              have hγz : ∀ k, L.γ z k = L.γ 0 k + z * q z k := fun k ↦ by
                simp only [q]; field_simp [hz0]; ring
              have hγzc : ∀ k, conj (L.γ z k) = c₀ * L.γ 0 k + conj z * conj (q z k) := fun k ↦ by
                have hc0k : conj (L.γ 0 k) = c₀ * L.γ 0 k := by
                  simpa [Projectivization.complexCoordConj_apply] using congr_fun hc₀ k
                rw [hγz k, map_add, map_mul, hc0k]
              rw [det3C_eq, det3C_eq, hγzc 0, hγzc 1, hγzc 2, hγz 0, hγz 1, hγz 2]
              ring
            rw [hscale] at hdet0
            have hzz : z * conj z ≠ 0 := mul_ne_zero hz0 ((map_ne_zero (starRingEnd ℂ)).mpr hz0)
            exact hqne hz0 ((mul_eq_zero.mp hdet0).resolve_left hzz)
        obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hcomb_ev
        let U : Set C.Normalization := L.φ.1.source ∩ L.φ.1 ⁻¹' ball 0 r
        refine ⟨U, L.φ.1.continuousOn_toFun.isOpen_inter_preimage L.φ.1.open_source isOpen_ball,
          ⟨L.hy, by simp only [mem_preimage, L.hφy]; exact mem_ball_self hr⟩, ?_⟩
        refine Set.finite_empty.subset ?_
        rintro w ⟨⟨hw_src, hw_ball⟩, hwS⟩
        have hnot := (hball (L.φ.1 w) hw_ball).2
        rw [L.φ.1.left_inv hw_src] at hnot
        exact hnot hwS
      · -- Real crunode branch: Wronskian is nonzero at `0`, so no flexes nearby!
        have hconj := hcrunode_branch hiso
        have hW0 : det3C (L.γ 0) (deriv L.γ 0) (deriv (deriv L.γ) 0) ≠ 0 :=
          C.crunode_wronskian_ne_zero L hhess hconj hnode_uninflected
        have hda1 : ∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ deriv L.γ w k) 0 := fun k ↦ by
          refine ((L.hγ_anal k).deriv).congr ?_
          filter_upwards [Filter.eventually_all.mpr fun j ↦ (L.hγ_anal j).eventually_analyticAt]
            with w hw
          exact (deriv_pi_apply (fun j ↦ (hw j).differentiableAt) k).symm
        have hda2 : ∀ k : Fin 3, AnalyticAt ℂ (fun w ↦ deriv (deriv L.γ) w k) 0 := fun k ↦ by
          refine ((hda1 k).deriv).congr ?_
          filter_upwards [Filter.eventually_all.mpr fun j ↦ (hda1 j).eventually_analyticAt]
            with w hw
          exact (deriv_pi_apply (fun j ↦ (hw j).differentiableAt) k).symm
        have hW_cont : ContinuousAt
            (fun z ↦ det3C (L.γ z) (deriv L.γ z) (deriv (deriv L.γ) z)) 0 := by
          simp only [det3C_eq]
          exact (((L.hγ_anal 0).continuousAt.mul
            (((hda1 1).continuousAt.mul (hda2 2).continuousAt).sub
              ((hda1 2).continuousAt.mul (hda2 1).continuousAt))).sub
            ((L.hγ_anal 1).continuousAt.mul (((hda1 0).continuousAt.mul (hda2 2).continuousAt).sub
              ((hda1 2).continuousAt.mul (hda2 0).continuousAt)))).add
            ((L.hγ_anal 2).continuousAt.mul (((hda1 0).continuousAt.mul (hda2 1).continuousAt).sub
              ((hda1 1).continuousAt.mul (hda2 0).continuousAt)))
        have hcomb_ev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ L.φ.1.target ∧ L.φ.1.symm z ∉ S := by
          filter_upwards [L.hγ_ev, hwronskian_zero_of_flex L, hW_cont.eventually_ne hW0]
            with z hz1 hz2 hz3
          exact ⟨hz1.1, fun hmemS ↦ hz3 (hz2 hmemS)⟩
        obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hcomb_ev
        let U : Set C.Normalization := L.φ.1.source ∩ L.φ.1 ⁻¹' ball 0 r
        refine ⟨U, L.φ.1.continuousOn_toFun.isOpen_inter_preimage L.φ.1.open_source isOpen_ball,
          ⟨L.hy, by simp only [mem_preimage, L.hφy]; exact mem_ball_self hr⟩, ?_⟩
        refine Set.finite_empty.subset ?_
        rintro w ⟨⟨hw_src, hw_ball⟩, hwS⟩
        have hnot := (hball (L.φ.1 w) hw_ball).2
        rw [L.φ.1.left_inv hw_src] at hnot
        exact hnot hwS
  · -- Non-real point: `U = C.resolve ⁻¹' (range embedReal)ᶜ` is open and disjoint from `S`.
    refine ⟨C.resolve ⁻¹' (range (Projectivization.embedReal (σ := Fin 3)))ᶜ,
      hreal_closed.isOpen_compl.preimage C.continuous_resolve, hyR, ?_⟩
    refine Set.finite_empty.subset ?_
    rintro w ⟨hwU, pR, _, hwR⟩
    exact hwU ⟨pR, hwR.symm⟩

end PaperLib.AlgebraicGeometry.Real.KleinSchuh
